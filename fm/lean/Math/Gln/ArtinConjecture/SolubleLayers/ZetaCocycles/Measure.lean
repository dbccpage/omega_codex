import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.LimitKatzMeasure
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main

noncomputable section

namespace ArtinSoluble.Z

open Filter Ultra Topology Iwasawa
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {A A' G H : Type} [CommRing A] [CommRing A'] [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H]

theorem adicCont_bot {χ : G →* Aˣ} : AdicCont ⊥ χ ↔ ∃ U : OpenSubgroup G, ∀ g ∈ U, χ g = 1 :=
  ⟨fun h => by simpa [sub_eq_zero] using h 1, fun h _ => h.imp fun U h g hg => by simp [h g hg]⟩

variable (p G) in
structure FiniteOrderCharacter where
  hom : G →* ℂ_[p]ˣ
  ker : ∃ U : OpenSubgroup G, ∀ g ∈ U, hom g = 1

namespace FiniteOrderCharacter

variable (ψ : FiniteOrderCharacter p G) (x : A →+* Ultra ℂ_[p])

def u : G →* (Ultra ℂ_[p])ˣ := (Units.map (algebraMap ℂ_[p] (Ultra ℂ_[p])).toMonoidHom).comp ψ.hom

theorem coe_u (g : G) : (ψ.u g : Ultra ℂ_[p]) = algebraMap ℂ_[p] _ (ψ.hom g) := rfl

theorem adicCont : AdicCont ⊥ ψ.u := adicCont_bot.2 <| ψ.ker.imp fun U h g hg => by simp [u, h g hg]

def ev : Iwasawa A G →+* Ultra ℂ_[p] := eval x ⊥ ψ.u ψ.adicCont

def comp (φ : H →ₜ* G) : FiniteOrderCharacter p H :=
  ⟨ψ.hom.comp φ.toMonoidHom, ψ.ker.elim fun U h => ⟨U.comap φ.toMonoidHom φ.continuous, fun _ hg => h _ hg⟩⟩

def ofQuot (U : OpenSubgroup G) (α : G ⧸ U.toSubgroup →* ℂ_[p]ˣ) : FiniteOrderCharacter p G :=
  ⟨α.comp (QuotientGroup.mk' _), U, fun g hg => by
    simp [show (g : G ⧸ U.toSubgroup) = 1 from (QuotientGroup.eq_one_iff g).2 hg]⟩

@[simp] theorem comp_u (φ : H →ₜ* G) (g : H) : (ψ.comp φ).u g = ψ.u (φ g) := rfl
@[simp] theorem ev_of (g : G) : ψ.ev x (of A g) = ψ.u g := eval_of ..
@[simp] theorem ev_algebraMap (a : A) : ψ.ev x (algebraMap A _ a) = x a := eval_algebraMap ..
theorem ev_push (φ : H →ₜ* G) (Θ) : ψ.ev x (push A φ Θ) = (ψ.comp φ).ev x Θ := eval_push ..
theorem ev_mapCoeff (f : A' →+* A) (Θ) : ψ.ev x (mapCoeff G f Θ) = ψ.ev (x.comp f) Θ := eval_mapCoeff ..

theorem ev_aeval (g : G) (P : Polynomial A) : ψ.ev x (Polynomial.aeval (of A g) P) = (P.map x).eval ↑(ψ.u g) := by
  induction P using Polynomial.induction_on' <;> simp_all

end FiniteOrderCharacter

variable [IsTopologicalGroup G]

theorem isLocallyConstant_of_ker {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Monoid M]
    {χ : G →* M} (h : ∃ U : OpenSubgroup G, ∀ g ∈ U, χ g = 1) :
    IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
  obtain ⟨U, h⟩ := h
  filter_upwards [(U.isOpen.preimage (f := (a⁻¹ * ·)) (by fun_prop)).mem_nhds (x := a) (by simp)] with b hb
  rw [← mul_inv_cancel_left a b, map_mul, h _ hb, mul_one]

theorem isLocallyConstant_mk (U : OpenSubgroup G) : IsLocallyConstant fun g : G => (g : G ⧸ U.toSubgroup) :=
  isLocallyConstant_of_ker (χ := QuotientGroup.mk' _) ⟨U, fun g => (QuotientGroup.eq_one_iff g).2⟩

theorem fourier_inj {Δ : Type} [CommGroup Δ] [Fintype Δ] {a b : Δ → Ultra ℂ_[p]}
    (h : ∀ α : Δ →* ℂ_[p]ˣ, ∑ c, algebraMap ℂ_[p] _ (α c) * a c = ∑ c, algebraMap ℂ_[p] _ (α c) * b c) (c) : a c = b c := by
  let e (c : Δ) : (Δ →* ℂ_[p]ˣ) →* Ultra ℂ_[p] :=
    ((algebraMap ℂ_[p] _).toMonoidHom.comp (Units.coeHom _)).comp (MonoidHom.eval c)
  have he : Function.Injective e := fun c d h => (CommGroup.forall_apply_eq_apply_iff Δ (M := ℂ_[p])).1 fun α =>
    Units.ext ((algebraMap ℂ_[p] (Ultra ℂ_[p])).injective (DFunLike.congr_fun h α))
  refine Fintype.linearIndependent_iffₛ.1 ((linearIndependent_monoidHom _ _).comp e he) a b (funext fun α => ?_) c
  simpa [e, mul_comm] using h α

variable {B : Base p} {L : LimitField p} {π : ℕ → Form} {S : Set (Place p)} {star : Bool}
  {η : L.toSubgroup → Ultra ℂ_[p]} {γ : L.toSubgroup →ₜ* G} {x : A →+* Ultra ℂ_[p]} {Θ Θ' : Iwasawa A G}

theorem IsLimFn.ite (hη : IsLimFn S η) (hγ : UnrOut S γ) (U : OpenSubgroup G) (c : G ⧸ U.toSubgroup) :
    IsLimFn S fun g => if (γ g : G ⧸ U.toSubgroup) = c then η g else 0 := by
  simpa using hη.mul (hγ.isLimFn.comp ((isLocallyConstant_mk U).comp
    fun d => if d = c then (1 : Ultra ℂ_[p]) else 0).continuous)

variable [CompactSpace G]

local instance instFintypeQuotientSubgroup_artinConjecture (U : OpenSubgroup G) : Fintype (G ⧸ U.toSubgroup) := .ofFinite _

theorem eval_eq_sum (x : A →+* Ultra ℂ_[p]) (χ : G →* (Ultra ℂ_[p])ˣ) (hχ : AdicCont ⊥ χ) (U : OpenSubgroup G)
    (F : G ⧸ U.toSubgroup → Ultra ℂ_[p]) (hF : ∀ g : G, χ g = F g) (Θ : Iwasawa A G) :
    eval x ⊥ χ hχ Θ = ∑ c, F c * x ((proj U Θ).coeff c) := by
  rw [eval_eq_evalLevel _ _ _ _ U fun g hg => Units.ext <| by
    rw [← χ.map_one, hF, hF, (QuotientGroup.eq_one_iff g).2 hg]; rfl]
  induction proj U Θ using Level.induction with
  | single g a => simp [Finsupp.single_apply, apply_ite x, hF, mul_comm]
  | add a b ha hb => simp [ha, hb, mul_add, Finset.sum_add_distrib]

theorem FiniteOrderCharacter.ev_ofQuot (x : A →+* Ultra ℂ_[p]) (U : OpenSubgroup G) (α) (Θ : Iwasawa A G) :
    (ofQuot U α).ev x Θ = ∑ c, algebraMap ℂ_[p] _ (α c) * x ((proj U Θ).coeff c) :=
  eval_eq_sum x _ _ U (fun c => algebraMap ℂ_[p] _ (α c)) (fun _ => rfl) Θ

theorem ext_of_ev {P : (A →+* Ultra ℂ_[p]) → Prop} (hP : ∀ a, (∀ x, P x → x a = 0) → a = 0)
    (h : ∀ x, P x → ∀ ψ : FiniteOrderCharacter p G, ψ.ev x Θ = ψ.ev x Θ') : Θ = Θ' := Iwasawa.ext fun U => by
  ext c
  refine sub_eq_zero.1 (hP _ fun x hx => ?_)
  rw [map_sub, sub_eq_zero]
  exact fourier_inj (a := fun c => x ((proj U Θ).coeff c)) (b := fun c => x ((proj U Θ').coeff c))
    (fun α => by simpa only [FiniteOrderCharacter.ev_ofQuot] using h x hx (.ofQuot U α)) c

namespace Seq

variable (h : Seq B L π S) (hη : IsLimFn S η) (hγ : UnrOut S γ)
include h hη hγ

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

theorem isMeas_iff : B.IsMeas star π S x η γ Θ ↔ ∀ ψ : FiniteOrderCharacter p G, ψ.ev x Θ = B.lim star π S fun g => η g * ψ.u (γ g) := by
  refine ⟨fun k ψ => h.eval_eq hη hγ k _ _, fun k => (h.isMeas_iff_coeff hη hγ).2 fun U => fourier_inj fun α => ?_⟩
  rw [← FiniteOrderCharacter.ev_ofQuot, k, ← h.lim_eq_sum hη hγ]; rfl

end Seq

theorem exists_isMeas {P : (A →+* Ultra ℂ_[p]) → Prop} (hP : ∀ a, (∀ x, P x → x a = 0) → a = 0)
    {π : (A →+* Ultra ℂ_[p]) → ℕ → Form} (h : ∀ x, P x → Seq B L (π x) S) (hη : IsLimFn S η) (hγ : UnrOut S γ)
    (k : ∀ (U : OpenSubgroup G) c, ∃ a, ∀ x, P x →
      x a = B.lim star (π x) S fun g => if (γ g : G ⧸ U.toSubgroup) = c then η g else 0) :
    ∃ Θ : Iwasawa A G, ∀ x, P x → B.IsMeas star (π x) S x η γ Θ := by
  choose a ha using k
  refine ⟨mk (fun U => ∑ c, MonoidAlgebra.single c (a U c)) fun U V le => ?_,
    fun x hx => ((h x hx).isMeas_iff_coeff hη hγ).2 fun U c => by simpa [Finsupp.single_apply] using ha U c x hx⟩
  let t := QuotientGroup.map U.toSubgroup V.toSubgroup (.id G) le
  have e : ∀ c r, transition A le (MonoidAlgebra.single c r) = MonoidAlgebra.single (t c) r := by
    rintro ⟨g⟩ r; exact transition_single A le g r
  ext d
  suffices ∑ c, (if t c = d then 1 else 0) * a U c = a V d by simpa [e, Finsupp.single_apply] using this
  refine sub_eq_zero.1 (hP _ fun x hx => ?_)
  simp only [map_sub, sub_eq_zero, map_sum, map_mul, ha _ _ x hx]
  rw [← (h x hx).lim_eq_sum hη hγ]
  simp [show ∀ g : G, t g = g from fun _ => rfl]

theorem continuous_ofPadicInt : Continuous (ofZp p) :=
  (continuous_algebraMap ℂ_[p] _).comp ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val)

theorem algebraMap_mem_wittSubring (a : ℤ_[p]) : algebraMap ℚ_[p] ℂ_[p] a ∈ WittSubring p :=
  PadicInt.denseRange_natCast.induction_on (p := fun a : ℤ_[p] => algebraMap ℚ_[p] ℂ_[p] a ∈ WittSubring p) a
    ((Subring.isClosed_topologicalClosure _).preimage ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val))
    (by simp)

theorem UnrOut.isLimFn_padicInt_char {η : L.toSubgroup →ₜ* ℤ_[p]ˣ} (h : UnrOut S η) : IsLimFn S fun g => ofZp p (η g) :=
  h.isLimFn.comp (continuous_ofPadicInt.comp Units.continuous_val)

omit [Fact p.Prime] in
theorem unrOut_toCl : UnrOut S (toCl L.toSubgroup S) := fun _ hw g hg => (cl_coe g).symm.trans (cl_eq_one_of_mem_I hw hg)

namespace Family

variable (X : Family B L A) {η : L.toSubgroup →ₜ* ℤ_[p]ˣ}

theorem nonempty : X.pts.Nonempty := by
  have := X.isLocalRing
  by_contra h
  exact one_ne_zero (X.dense 1 fun x hx => (h ⟨x, hx⟩).elim)

theorem seq (z : OneFormMeasureTheorem B) (hS : IsLevel L S) (hx : x ∈ X.pts) : Seq B L (X.π x) S := ⟨z, X.le_E, X.field x hx, hS⟩

structure At (S : Set (Place p)) : Prop where
  z : OneFormMeasureTheorem B
  level : IsLevel L S
  has : X.HasMeasuresAt S

variable {X}

theorem HasMeasures.at (h : X.HasMeasures) (z : OneFormMeasureTheorem B) (hS : IsLevel L S) (k : X.S₀ ⊆ S) : X.At S := ⟨z, hS, h S hS k⟩

theorem At.seq (h : X.At S) (hx : x ∈ X.pts) : Seq B L (X.π x) S := X.seq h.z h.level hx

theorem At.isMeas (h : X.At S) (hη : UnrOut S η) (hγ : UnrOut S γ) : X.IsMeas star S η γ (X.meas star S η γ) := by
  refine Classical.epsilon_spec (p := X.IsMeas star S η γ)
    (exists_isMeas (P := (· ∈ X.pts)) X.dense (fun _ => h.seq) hη.isLimFn_padicInt_char hγ fun U c => ?_)
  obtain ⟨y, hy⟩ := X.nonempty
  have s := h.seq hy
  obtain ⟨S', hS⟩ := s.exists_set
  obtain ⟨f, e, hf, hW⟩ := (hη.isLimFn_padicInt_char.ite hγ U c).exists_seq' s.field hS
    (fun g _ => algebraMap ℚ_[p] ℂ_[p] (if (γ g : G ⧸ U.toSubgroup) = c then η g else 0 : ℤ_[p])) fun g => by
      split_ifs
      · exact HasLim.const _
      · simpa using HasLim.zero
  obtain ⟨a, ha⟩ := h.has star _ S' (fun _ => B.P star) f s.field hS <| (s.modulus star hS).and <| hf.mono fun m k =>
    ⟨k, fun g _ => (hW m g).elim fun _ e => e ▸ algebraMap_mem_wittSubring _⟩
  exact ⟨a, fun x hx => (ha x hx).unique <| (h.seq hx).hasLim star (hη.isLimFn_padicInt_char.ite hγ U c).cont hS e <|
    (hf.and (s.field.unique (h.seq hx).field)).mono fun m k => k.2 ▸ k.1⟩

theorem At.ev (h : X.At S) (hη : UnrOut S η) (hγ : UnrOut S γ) (hx : x ∈ X.pts) (ψ : FiniteOrderCharacter p G) :
    ψ.ev x (X.meas star S η γ) = B.lim star (X.π x) S fun g => ofZp p (η g) * ψ.u (γ g) :=
  (h.seq hx).eval_eq hη.isLimFn_padicInt_char hγ (h.isMeas hη hγ x hx) _ _

theorem At.push [IsTopologicalGroup H] [CompactSpace H] (h : X.At S) (hη : UnrOut S η) (hγ : UnrOut S γ) (φ : G →ₜ* H) :
    push A φ (X.meas star S η γ) = X.meas star S η (φ.comp γ) :=
  ext_of_ev X.dense fun x hx ψ => by
    rw [FiniteOrderCharacter.ev_push, h.ev hη hγ hx, h.ev hη (fun w hw g hg => by simp [hγ w hw g hg]) hx]; rfl

theorem At.mapCoeff {X' : Family B L A'} (h : X.At S) (h' : X'.At S) (j : A →+* A')
    (hj : ∀ x ∈ X'.pts, x.comp j ∈ X.pts ∧ X.π (x.comp j) = X'.π x) (hη : UnrOut S η) (hγ : UnrOut S γ) :
    mapCoeff G j (X.meas star S η γ) = X'.meas star S η γ :=
  ext_of_ev X'.dense fun x hx ψ => by rw [FiniteOrderCharacter.ev_mapCoeff, h.ev hη hγ (hj x hx).1, h'.ev hη hγ hx, (hj x hx).2]

end Family

end ArtinSoluble.Z
