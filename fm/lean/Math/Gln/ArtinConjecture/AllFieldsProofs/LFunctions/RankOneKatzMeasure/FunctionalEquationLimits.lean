import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.KatzFunctionalEquation
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Lemmas
set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.KatzFunctionalEquation

open ArtinSoluble ArtinSoluble.Z Filter Ultra Topology Iwasawa
open ArtinAllFieldsProofs.C (Seq1 RankOneKatzMeasure)
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {π : ℕ → Form} {S T : Set (Place p)} {star : Bool}
  {S' : ℕ → Set QPlace} {f k : L.toSubgroup → Ultra ℂ_[p]} {f' : ℕ → GQ → ℂ_[p]}

theorem of_level (h : Seq1 B L π S) (hT : IsLevel L T) : Seq1 B L π T := ⟨h.le_E, h.field, hT, h.rank⟩

theorem exists_set (h : Seq1 B L π S) : ∃ S', IsSetSeq S S' := h.field.exists_setSeq h.level.toIsPrimeSet

theorem ae_le (h : Seq1 B L π S) : ∀ᶠ m in NatHyperfilter, (π m).G ≤ B.E :=
  los_eventually_forall fun s hs => (toGQ_ofSeq_mem_iff_eventually _ s).1 (h.le_E _ ((h.field s).2 hs))

theorem modulus (h : Seq1 B L π S) (star) (hS : IsSetSeq S S') :
    ∀ᶠ m in NatHyperfilter, B.IsModulus star (π m).G (S' m) (B.P star) := by
  have : ∀ᶠ m in NatHyperfilter, ∀ v : QPlace, v.char = p → v ∈ S' m := los_eventually_forall fun v hv =>
    (hS v).1 (h.level.pPlaces_subset ((Place.char_ofSeq v).trans (Germ.coe_eq.2 hv)))
  filter_upwards [this, ae_le h, hS.isFinPl h.field h.level.toIsPrimeSet] with m a b c
  exact B.isModulus star b c a

theorem ae_bound (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (hS : IsSetSeq S S') (e : IsFnSeq f f')
    (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) {r : ℝ} (hr : ∀ g, ‖f g‖ < r) :
    ∀ᶠ m in NatHyperfilter, ‖B.katz star (π m) (S' m) (f' m)‖ ≤ r := by
  have : ∀ᶠ m in NatHyperfilter, ∀ g ∈ (π m).G, ‖f' m g‖ < r := los_eventually_forall fun s hs => (e s ((h.field s).2 hs)).eventually_lt (hr _)
  filter_upwards [this, ae_le h, modulus h star hS, hf, h.rank] with m a b c d n
  exact (z.isKatz _ _ _ _ n b c).bound _ d r fun g hg => (a g hg).le

theorem hasLim_of_hasKatz (z : RankOneKatzMeasure B) (h : Seq1 B L π S) {y} (hy : B.HasKatz star π S f y) (hS : IsSetSeq S S')
    (e : IsFnSeq f f') (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) :
    HasLim (fun m => B.katz star (π m) (S' m) (f' m)) y := by
  obtain ⟨T', k', hT, e', hk, hy⟩ := hy
  refine .of_approx fun r hr => ⟨_, _, hy, by simp [hr.le], ?_⟩
  have := ae_bound z h (star := star) (f := f - f) (f' := f' - k') hS (fun s hs => (e s hs).sub (e' s hs))
    (by filter_upwards [hf, hk, hT.unique hS] with m a b c; exact a.comp₂ (c ▸ b) _ continuous_sub) (r := r) (by simp [hr])
  filter_upwards [this, hT.unique hS] with m a c
  simpa [c] using a

theorem hasLim (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (star) (hc : Continuous f) (hS : IsSetSeq S S') (e : IsFnSeq f f')
    (hf : ∀ᶠ m in NatHyperfilter, IsFn (π m).G (S' m) (f' m)) :
    HasLim (fun m => B.katz star (π m) (S' m) (f' m)) (B.lim star π S f) := by
  obtain ⟨r, -, hr⟩ := (isCompact_range hc).isBounded.exists_pos_norm_lt
  obtain ⟨y, hy⟩ := exists_hasLim (ae_bound z h (star := star) hS e hf fun g => hr _ ⟨g, rfl⟩)
  exact hasLim_of_hasKatz z h (Classical.epsilon_spec ⟨y, S', f', hS, e, hf, hy⟩) hS e hf

theorem hasKatz_iff (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (hf : IsLimFn S f) {y} :
    B.HasKatz star π S f y ↔ y = B.lim star π S f := by
  refine ⟨fun ⟨_, _, a, b, c, d⟩ => d.unique (hasLim z h star hf.cont a b c), ?_⟩
  rintro rfl
  obtain ⟨S', hS⟩ := exists_set h
  obtain ⟨f', e, k⟩ := hf.exists_seq h.field hS
  exact ⟨S', f', hS, e, k, hasLim z h star hf.cont hS e k⟩

theorem lim_add (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (hf : IsLimFn S f) (hk : IsLimFn S k) :
    B.lim star π S (fun g => f g + k g) = B.lim star π S f + B.lim star π S k := by
  obtain ⟨S', f', a, b, c, d⟩ := (hasKatz_iff z h (star := star) hf).2 rfl
  obtain ⟨k', b', c'⟩ := hk.exists_seq h.field a
  refine (hasLim z h star (f' := f' + k') (hf.cont.add hk.cont) a (fun s hs => (b s hs).add (b' s hs))
    ((c.and c').mono fun m h => h.1.comp₂ h.2 _ continuous_add)).unique ?_
  simpa using d.add (hasLim z h star hk.cont a b' c')

theorem lim_smul (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (hf : IsLimFn S f) (y) :
    B.lim star π S (fun g => y * f g) = y * B.lim star π S f := by
  obtain ⟨S', f', a, b, c, d⟩ := (hasKatz_iff z h (star := star) hf).2 rfl
  obtain ⟨t, ht⟩ := Ultra.exists_seq y
  refine (hasLim z h star (f' := fun m => t m • f' m) (hf.cont.const_mul y) a (fun s hs => ht.mul (b s hs))
    (c.mono fun m h => h.comp₂ h (fun _ w => t m * w) (by fun_prop))).unique ?_
  simpa using ht.mul d

theorem lim_sum (z : RankOneKatzMeasure B) (h : Seq1 B L π S) {ι : Type} (s : Finset ι) (y : ι → Ultra ℂ_[p])
    {f : ι → L.toSubgroup → Ultra ℂ_[p]} (hf : ∀ i, IsLimFn S (f i)) :
    B.lim star π S (fun g => ∑ i ∈ s, y i * f i g) = ∑ i ∈ s, y i * B.lim star π S (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using lim_smul z h (.const 0) 0
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    rw [lim_add z h ((IsLimFn.const _).mul (hf i)) (.sum s fun i => (IsLimFn.const _).mul (hf i)), ih,
      lim_smul z h (hf i)]

section Meas

variable {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  {η : L.toSubgroup → Ultra ℂ_[p]} {γ : L.toSubgroup →ₜ* G} {x : A →+* Ultra ℂ_[p]} {Θ : Iwasawa A G}

theorem isMeas_iff_coeff (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (hη : IsLimFn S η) (hγ : UnrOut S γ) :
    B.IsMeas star π S x η γ Θ ↔ ∀ (U : OpenSubgroup G) c,
      x ((proj U Θ).coeff c) = B.lim star π S fun g => if (γ g : G ⧸ U.toSubgroup) = c then η g else 0 :=
  forall₂_congr fun U c => hasKatz_iff z h (hη.ite hγ U c)

variable [CompactSpace G]

local instance instFintypeQuotientSubgroup_artinConjecture_1 (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) := .ofFinite _

theorem lim_eq_sum (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (hη : IsLimFn S η) (hγ : UnrOut S γ) (U : OpenSubgroup G)
    (F : G ⧸ U.toSubgroup → Ultra ℂ_[p]) :
    (B.lim star π S fun g => η g * F (γ g)) =
      ∑ c, F c * B.lim star π S fun g => if (γ g : G ⧸ U.toSubgroup) = c then η g else 0 := by
  rw [← lim_sum z h _ _ (hη.ite hγ U)]; simp [mul_comm]

theorem isMeas_iff (z : RankOneKatzMeasure B) (h : Seq1 B L π S) (hη : IsLimFn S η) (hγ : UnrOut S γ) :
    B.IsMeas star π S x η γ Θ ↔ ∀ ψ : FiniteOrderCharacter p G, ψ.ev x Θ = B.lim star π S fun g => η g * ψ.u (γ g) := by
  refine ⟨fun k ψ => ?_, fun k => (isMeas_iff_coeff z h hη hγ).2 fun U => fourier_inj fun α => ?_⟩
  · obtain ⟨U, hU⟩ := adicCont_bot.1 ψ.adicCont
    let F (c) : Ultra ℂ_[p] := QuotientGroup.lift U.toSubgroup ψ.u hU c
    rw [FiniteOrderCharacter.ev, eval_eq_sum x ψ.u ψ.adicCont U F fun _ => rfl]
    simp only [(isMeas_iff_coeff z h hη hγ).1 k]
    exact (lim_eq_sum z h hη hγ U F).symm
  · rw [← FiniteOrderCharacter.ev_ofQuot, k, ← lim_eq_sum z h hη hγ]; rfl

end Meas

end ArtinAllFieldsLemmas.KatzFunctionalEquation
