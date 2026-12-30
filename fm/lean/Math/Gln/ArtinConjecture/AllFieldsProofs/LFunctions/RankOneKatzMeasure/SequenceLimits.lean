import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzMeasures
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Lemmas
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.TrivialRankOneSequence

open ArtinSoluble ArtinSoluble.Z Filter Ultra Topology Iwasawa System
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G]
  {B : Base p} {L : LimitField p} {π : ℕ → Form} {S T : Set (Place p)} {star : Bool}

structure RankOneKatzSequence (B : Base p) (L : LimitField p) (π : ℕ → Form) (S : Set (Place p)) : Prop where
  z : ArtinAllFieldsProofs.C.RankOneKatzMeasure B
  le_E : ∀ g ∈ L, toAbsoluteGalois p g ∈ B.E
  field : IsFieldSeq L.toSubgroup fun m => (π m).G
  level : IsLevel L S
  rank : ∀ᶠ m in NatHyperfilter, (π m).N = 1

namespace RankOneKatzSequence

variable {S' : ℕ → Set QPlace} {f k : L.toSubgroup → Ultra ℂ_[p]} {f' : ℕ → GQ → ℂ_[p]}

section
variable (h : RankOneKatzSequence B L π S)
include h

theorem of_level (hT : IsLevel L T) : RankOneKatzSequence B L π T := ⟨h.z, h.le_E, h.field, hT, h.rank⟩

theorem exists_set : ∃ S', IsSetSeq S S' := h.field.exists_setSeq h.level.toIsPrimeSet

theorem ae_le : ∀ᶠ m in NatHyperfilter, (π m).G ≤ B.E :=
  los_eventually_forall fun s hs => (toGQ_ofSeq_mem_iff_eventually _ s).1 (h.le_E _ ((h.field s).2 hs))

theorem modulus (star) (hS : IsSetSeq S S') : ∀ᶠ m in NatHyperfilter, B.IsModulus star (π m).G (S' m) (B.P star) := by
  have : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → v ∈ S' m := los_eventually_forall fun v hv =>
    (hS v).1 (h.level.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hv)))
  filter_upwards [this, h.ae_le, hS.isFinPl h.field h.level.toIsPrimeSet] with m a b c
  exact B.isModulus star b c a

theorem ae_bound (hS : IsSetSeq S S') (e : IsFnSeq f f') (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) {r : ℝ}
    (hr : ∀ g, ‖f g‖ < r) : ∀ᶠ m in NatHyperfilter, ‖B.katz star (π m) (S' m) (f' m)‖ ≤ r := by
  have : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, ‖f' m g‖ < r := los_eventually_forall fun s hs => (e s ((h.field s).2 hs)).eventually_lt (hr _)
  filter_upwards [this, h.ae_le, h.modulus star hS, hf, h.rank] with m a b c d n
  exact (h.z.isKatz _ _ _ _ n b c).bound _ d r fun g hg => (a g hg).le

theorem hasLim_of_hasKatz {z} (hz : B.HasKatz star π S f z) (hS : IsSetSeq S S') (e : IsFnSeq f f')
    (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) : HasLim (fun m => B.katz star (π m) (S' m) (f' m)) z := by
  obtain ⟨T', k', hT, e', hk, hz⟩ := hz
  refine .of_approx fun r hr => ⟨_, _, hz, by simp [hr.le], ?_⟩
  have := h.ae_bound (star := star) (f := f - f) (f' := f' - k') hS (fun s hs => (e s hs).sub (e' s hs))
    (by filter_upwards [hf, hk, hT.unique hS] with m a b c; exact a.comp₂ (c ▸ b) _ continuous_sub) (r := r) (by simp [hr])
  filter_upwards [this, hT.unique hS] with m a c
  simpa [c] using a

theorem hasLim (star) (hc : Continuous f) (hS : IsSetSeq S S') (e : IsFnSeq f f')
    (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) :
    HasLim (fun m => B.katz star (π m) (S' m) (f' m)) (B.lim star π S f) := by
  obtain ⟨r, -, hr⟩ := (isCompact_range hc).isBounded.exists_pos_norm_lt
  obtain ⟨z, hz⟩ := exists_hasLim (h.ae_bound (star := star) hS e hf fun g => hr _ ⟨g, rfl⟩)
  exact h.hasLim_of_hasKatz (Classical.epsilon_spec ⟨z, S', f', hS, e, hf, hz⟩) hS e hf

theorem hasKatz_iff (hf : IsLimFn S f) {z} : B.HasKatz star π S f z ↔ z = B.lim star π S f := by
  refine ⟨fun ⟨_, _, a, b, c, d⟩ => d.unique (h.hasLim star hf.cont a b c), ?_⟩
  rintro rfl
  obtain ⟨S', hS⟩ := h.exists_set
  obtain ⟨f', e, k⟩ := hf.exists_seq h.field hS
  exact ⟨S', f', hS, e, k, h.hasLim star hf.cont hS e k⟩

theorem add (hf : IsLimFn S f) (hk : IsLimFn S k) :
    B.lim star π S (fun g => f g + k g) = B.lim star π S f + B.lim star π S k := by
  obtain ⟨S', f', a, b, c, d⟩ := (h.hasKatz_iff (star := star) hf).2 rfl
  obtain ⟨k', b', c'⟩ := hk.exists_seq h.field a
  refine (h.hasLim star (f' := f' + k') (hf.cont.add hk.cont) a (fun s hs => (b s hs).add (b' s hs))
    ((c.and c').mono fun m h => h.1.comp₂ h.2 _ continuous_add)).unique ?_
  simpa using d.add (h.hasLim star hk.cont a b' c')

theorem smul (hf : IsLimFn S f) (z) : B.lim star π S (fun g => z * f g) = z * B.lim star π S f := by
  obtain ⟨S', f', a, b, c, d⟩ := (h.hasKatz_iff (star := star) hf).2 rfl
  obtain ⟨t, ht⟩ := Ultra.exists_seq z
  refine (h.hasLim star (f' := fun m => t m • f' m) (hf.cont.const_mul z) a (fun s hs => ht.mul (b s hs))
    (c.mono fun m h => h.comp₂ h (fun _ y => t m * y) (by fun_prop))).unique ?_
  simpa using ht.mul d

theorem sum {ι : Type} (s : Finset ι) (z : ι → Ultra ℂ_[p]) {f : ι → L.toSubgroup → Ultra ℂ_[p]}
    (hf : ∀ i, IsLimFn S (f i)) :
    B.lim star π S (fun g => ∑ i ∈ s, z i * f i g) = ∑ i ∈ s, z i * B.lim star π S (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using h.smul (.const 0) 0
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    rw [h.add ((IsLimFn.const _).mul (hf i)) (.sum s fun i => (IsLimFn.const _).mul (hf i)), ih, h.smul (hf i)]

theorem norm_rel {v : ℕ → QPlace} (hv : Place.ofSeq p v ∉ S)
    {H : ℕ → Ultra ℂ_[p]} (hH : ∀ i, HasLim (fun m => ((π m).H B.ι (v m)).coeff i) (H i))
    {φ : L.toSubgroup} (hφ : (Place.ofSeq p v).IsFrob L φ) {χ : L.toSubgroup →ₜ* Ultra ℂ_[p]} (hχ : UnrOut S χ) :
    B.lim star π (S ∪ (Place.ofSeq p v).prime L) χ =
      (∑ i ∈ Finset.range (1 + 1), H i * χ φ ^ i) * B.lim star π S χ := by
  obtain ⟨S', f', a, b, c, -⟩ := (h.hasKatz_iff (star := star) hχ.isLimFn).2 rfl
  obtain ⟨t, ht, ht'⟩ := h.field.exists_frob v
  have e : χ ⟨_, ht'.1⟩ = χ φ := by
    simpa using hχ.isLimFn.unr _ hv φ (φ⁻¹ * ⟨_, ht'.1⟩) (hφ.isFrob_iff.1 ht').1
  have l : ∀ i : ℕ, HasLim (fun m => B.katz star (π m) (S' m) fun g => f' m (t m ^ i * g))
      (χ φ ^ i * B.lim star π S χ) := fun i => by
    rw [← h.smul hχ.isLimFn]
    refine h.hasLim star (hχ.isLimFn.cont.const_mul _) a (fun s hs => ?_)
      ((c.and ht).mono fun m h => h.1.shift (pow_mem h.2.1 i))
    have := b.of_eq (t ^ i * s) (⟨_, ht'.1⟩ ^ i * ⟨_, hs⟩) (by simp)
    rwa [map_mul, map_pow, e] at this
  refine ((h.of_level (h.level.union (Place.isPrimeSet_prime _ _))).hasLim star hχ.isLimFn.cont
    (a.union (h.field.prime v)) b (c.mono fun m h => h.mono le_rfl Set.subset_union_left)).unique ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl fun i _ => mul_assoc (H i) _ _]
  refine (HasLim.sum _ fun i _ => (hH i).mul (l i)).congr ?_
  filter_upwards [h.ae_le, h.modulus star a, (a.not_mem v).1 hv, ht, c, h.rank] with m h1 h2 h3 h4 h5 h6
  have := h.z.norm _ _ _ h6 h1 h2 _ h3 _ h4 _ h5
  rw [h6] at this
  exact this.symm

theorem norm_eval [IsTopologicalGroup G] {w : Place p} {η : L.toSubgroup →ₜ* ℤ_[p]ˣ} {γ : L.toSubgroup →ₜ* G}
    (hw : w ∉ S) {v : ℕ → QPlace} (hv : Place.ofSeq p v ∈ w.prime L) {H : Polynomial (Ultra ℂ_[p])}
    (hH : ∀ i, HasLim (fun m => ((π m).H B.ι (v m)).coeff i) (H.coeff i)) {φ : L.toSubgroup} (hφ : w.IsFrob L φ)
    (hη : UnrOut S η) (hγ : UnrOut S γ) (ψ : FiniteOrderCharacter p G) :
    (B.lim star π (S ∪ w.prime L) fun g => ofZp p (η g) * ψ.u (γ g)) =
      H.eval (ofZp p (η φ) * ψ.u (γ φ)) * B.lim star π S fun g => ofZp p (η g) * ψ.u (γ g) := by
  let χ : L.toSubgroup →ₜ* Ultra ℂ_[p] :=
    { toFun g := ofZp p (η g) * ψ.u (γ g)
      map_one' := by simp
      map_mul' _ _ := by simp only [map_mul, Units.val_mul]; ring
      continuous_toFun := hη.isLimFn_padicInt_char.cont.mul
        (((isLocallyConstant_of_ker (adicCont_bot.1 ψ.adicCont)).comp Units.val).continuous.comp γ.continuous) }
  have hd : H.natDegree ≤ 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => (hH i).unique <|
    HasLim.zero.congr <| h.rank.mono fun m e =>
      (Polynomial.coeff_eq_zero_of_natDegree_lt ((h.z.natDegree _ _ e).trans_lt (e ▸ hi))).symm
  rw [← Place.prime_eq_of_mem hv, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  obtain ⟨g, hg, e⟩ := hv
  have := h.norm_rel (star := star) (by rwa [← e, h.level.stable.smul_mem_iff hg]) hH
    (φ := ⟨g, hg⟩ * φ * ⟨g, hg⟩⁻¹) (e ▸ hφ.smul hg) (χ := χ) fun w hw g hg => by
      change ofZp p (η g) * (ψ.u (γ g)).val = _; simp [hη w hw g hg, hγ w hw g hg]
  rwa [map_mul χ, mul_comm (χ _), ← map_mul, inv_mul_cancel_left] at this

end

section
variable [IsTopologicalGroup G] [CompactSpace G] {η : L.toSubgroup → Ultra ℂ_[p]} {γ : L.toSubgroup →ₜ* G}
  {x : A →+* Ultra ℂ_[p]} {Θ : Iwasawa A G}
  (h : RankOneKatzSequence B L π S) (hη : IsLimFn S η) (hγ : UnrOut S γ)
include h hη hγ

local instance (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) := .ofFinite _

omit [CompactSpace G] in
theorem isMeas_iff_coeff : B.IsMeas star π S x η γ Θ ↔ ∀ (U : OpenSubgroup G) c,
    x ((proj U Θ).coeff c) = B.lim star π S fun g => if (γ g : G ⧸ U.toSubgroup) = c then η g else 0 :=
  forall₂_congr fun U c => h.hasKatz_iff (hη.ite hγ U c)

theorem lim_eq_sum (U : OpenSubgroup G) (F : G ⧸ U.toSubgroup → Ultra ℂ_[p]) :
    (B.lim star π S fun g => η g * F (γ g)) =
      ∑ c, F c * B.lim star π S fun g => if (γ g : G ⧸ U.toSubgroup) = c then η g else 0 := by
  rw [← h.sum _ _ (hη.ite hγ U)]; simp [mul_comm]

theorem eval_eq (k : B.IsMeas star π S x η γ Θ) (χ : G →* (Ultra ℂ_[p])ˣ) (hχ : AdicCont ⊥ χ) :
    eval x ⊥ χ hχ Θ = B.lim star π S fun g => η g * χ (γ g) := by
  obtain ⟨U, hU⟩ := adicCont_bot.1 hχ
  let F (c) : Ultra ℂ_[p] := QuotientGroup.lift U.toSubgroup χ hU c
  rw [eval_eq_sum x χ hχ U F fun _ => rfl]
  simp only [(h.isMeas_iff_coeff hη hγ).1 k]
  exact (h.lim_eq_sum hη hγ U F).symm

theorem isMeas_iff :
    B.IsMeas star π S x η γ Θ ↔ ∀ ψ : FiniteOrderCharacter p G, ψ.ev x Θ = B.lim star π S fun g => η g * ψ.u (γ g) := by
  refine ⟨fun k ψ => h.eval_eq hη hγ k _ _, fun k => (h.isMeas_iff_coeff hη hγ).2 fun U => fourier_inj fun α => ?_⟩
  rw [← FiniteOrderCharacter.ev_ofQuot, k, ← h.lim_eq_sum hη hγ]; rfl

theorem exists_isMeas (hx : Function.Injective x)
    (k : ∀ (U : OpenSubgroup G) c, ∃ a, x a = B.lim star π S fun g => if (γ g : G ⧸ U.toSubgroup) = c then η g else 0) :
    ∃ Θ : Iwasawa A G, B.IsMeas star π S x η γ Θ := by
  choose a ha using k
  refine ⟨Iwasawa.mk (fun U => ∑ c, MonoidAlgebra.single c (a U c)) fun U V le => ?_,
    (h.isMeas_iff_coeff hη hγ).2 fun U c => by simpa [Finsupp.single_apply] using ha U c⟩
  let t := QuotientGroup.map U.toSubgroup V.toSubgroup (.id G) le
  have e : ∀ c r, transition A le (MonoidAlgebra.single c r) = MonoidAlgebra.single (t c) r := by
    rintro ⟨g⟩ r; exact transition_single A le g r
  ext d
  suffices ∑ c, (if t c = d then 1 else 0) * a U c = a V d by simpa [e, Finsupp.single_apply] using this
  apply hx
  simp only [map_sum, map_mul, ha]
  rw [← h.lim_eq_sum hη hγ]
  simp [show ∀ g : G, t g = g from fun _ => rfl]

end

end RankOneKatzSequence
end ArtinAllFieldsLemmas.TrivialRankOneSequence
