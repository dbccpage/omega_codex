import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.LogarithmicResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : CoordinatisedFunctionField k}

theorem ch1_mul {D D' : Dv k M.F} {f g : M.F} (hf : f ∈ RiemannRochSubspace₄ D) (hg : g ∈ RiemannRochSubspace₄ D') : f * g ∈ RiemannRochSubspace₄ (D + D') := by
  rw [mem_riemannRochSpace_iff₆] at hf hg ⊢
  by_cases f0 : f = 0
  · simp [f0]
  by_cases g0 : g = 0
  · simp [g0]
  refine Or.inr fun V => ?_
  have h1 := hf.resolve_left f0 V
  have h2 := hg.resolve_left g0 V
  rw [ord_mul V f0 g0, Finsupp.add_apply]
  omega

theorem dim_sections_eq_zero_iff (D : Dv k M.F) : dm k (LL D) = 0 ↔ ∀ f ∈ RiemannRochSubspace₄ D, f = 0 := by
  haveI := riemannRochSpace_finiteDimensional D
  rw [dim_eq_finrank_riemannRochSpace, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]

theorem ch1_drop (n : ℕ) : ∀ D : Dv k M.F, dm k (LL D) ≤ n → ∃ D' : Dv k M.F, deg D' = deg D - n ∧ dm k (LL D') = 0 := by
  induction n with
  | zero => exact fun D hD => ⟨D, by simp, by omega⟩
  | succ n ih =>
    intro D hD
    haveI : Infinite (Place k M.F) := infinite_places
    have key : ∃ P : Place k M.F, dm k (LL (D - Finsupp.single P 1)) ≤ n := by
      have hle : ∀ P : Place k M.F, D - Finsupp.single P 1 ≤ D := fun P =>
        sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one)
      by_cases h0 : dm k (LL D) = 0
      · obtain ⟨P⟩ : Nonempty (Place k M.F) := inferInstance
        exact ⟨P, by have := dim_riemannRoch_mono (hle P); omega⟩
      obtain ⟨f, f0, hf⟩ := (dim_riemannRoch_pos_iff D).mp (Nat.pos_of_ne_zero h0)
      obtain ⟨P, hP⟩ := Infinite.exists_notMem_finset (D + dv k f).support
      rw [Finsupp.notMem_support_iff, Finsupp.add_apply, principal_divisor_apply_eq_ord] at hP
      refine ⟨P, ?_⟩
      haveI := riemannRochSpace_finiteDimensional D
      have hlt : RiemannRochSubspace₄ (D - Finsupp.single P 1) < RiemannRochSubspace₄ D := by
        refine lt_of_le_of_ne (riemannRochSpace_mono₁₁ (hle P)) fun e => ?_
        have : f ∈ RiemannRochSubspace₄ (D - Finsupp.single P 1) := e ▸ (mem_riemannRochSpace_iff₆ D f).mpr (Or.inr hf)
        have := ((mem_riemannRochSpace_iff₆ _ _).mp this).resolve_left f0 P
        rw [Finsupp.sub_apply, Finsupp.single_eq_same] at this
        omega
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rw [dim_eq_finrank_riemannRochSpace] at hD ⊢
      omega
    obtain ⟨P, hP⟩ := key
    obtain ⟨D', h1, h2⟩ := ih _ hP
    refine ⟨D', ?_, h2⟩
    rw [h1, deg_sub, deg_single]
    push_cast
    ring

theorem ch1_gen (M : CoordinatisedFunctionField k) : ∃ E : Dv k M.F, (∀ f ∈ RiemannRochSubspace₄ E, f = 0) ∧
    ∀ (A : Dv k M.F), (∃ w ∈ RiemannRochSubspace₄ A, w ≠ 0) → (Module.finrank k (RiemannRochSubspace₄ (A + E)) : ℤ) = deg A := by
  obtain ⟨P⟩ : Nonempty (Place k M.F) := exists_place
  have h := (riemann_roch_of_large_deg (D := Finsupp.single P (2 * (gen k M.F : ℤ) - 1)) (by rw [deg_single])).2
  rw [deg_single] at h
  obtain ⟨E, h1, h2⟩ := ch1_drop (gen k M.F) (Finsupp.single P (2 * (gen k M.F : ℤ) - 1)) (by omega)
  rw [deg_single] at h1
  refine ⟨E, (dim_sections_eq_zero_iff E).mp h2, fun A ⟨w, hw, w0⟩ => ?_⟩
  have h3 := riemann_roch₂ E
  have h4 : dm k (WW E) = 0 := by omega
  rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, dim_sections_eq_zero_iff] at h4
  have h5 : dm k (WW (A + E)) = 0 := by
    rw [formsWithDivisorGe_eq_riemannRoch_canonical_sub, dim_sections_eq_zero_iff]
    intro f hf
    have := ch1_mul hw hf
    rw [show A + (dw k (1 : M.F) - (A + E)) = dw k (1 : M.F) - E by abel] at this
    exact (mul_eq_zero.mp (h4 _ this)).resolve_left w0
  have h6 := riemann_roch₂ (A + E)
  rw [h5, deg_add, dim_eq_finrank_riemannRochSpace] at h6
  omega

theorem ch1_zero {A : Dv k M.F} (hA : 1 ≤ deg A) {b : M.F} (hb : b ∈ RiemannRochSubspace₄ A) : ∃ P, b = 0 ∨ -A P < ord P b := by
  by_contra hc
  push Not at hc
  obtain ⟨P⟩ : Nonempty (Place k M.F) := exists_place
  have : dv k b ≤ -A := fun V => (hc V).2
  have := deg_mono this
  rw [deg_principal_divisor_eq_zero₂, deg_neg] at this
  omega

theorem ch1_van {A : Dv k M.F} {b : M.F} (hb : b ∈ RiemannRochSubspace₄ A) {P : M.FunctionFieldPlace} (h : b = 0 ∨ -A P < ord P b) :
    b ∈ RiemannRochSubspace₄ (A - Finsupp.single P 1) := by
  rw [mem_riemannRochSpace_iff₆] at hb ⊢
  by_cases b0 : b = 0
  · exact Or.inl b0
  refine Or.inr fun V => ?_
  have h1 := hb.resolve_left b0 V
  have h2 := h.resolve_left b0
  rw [Finsupp.sub_apply]
  by_cases e : V = P
  · subst e
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne e]
    omega

theorem ch1_common {A E : Dv k M.F} (hA : 1 ≤ deg A) (hE : ∀ f ∈ RiemannRochSubspace₄ E, f = 0)
    (hd : ∀ (A : Dv k M.F), (∃ w ∈ RiemannRochSubspace₄ A, w ≠ 0) → (Module.finrank k (RiemannRochSubspace₄ (A + E)) : ℤ) = deg A)
    (hw : ∃ w ∈ RiemannRochSubspace₄ A, w ≠ 0) {a b : M.F} (ha : a ∈ RiemannRochSubspace₄ A) (hb : b ∈ RiemannRochSubspace₄ A) :
    (∃ u ∈ RiemannRochSubspace₄ (A + E), ∃ v ∈ RiemannRochSubspace₄ (A + E), (u ≠ 0 ∨ v ≠ 0) ∧ a * u + b * v = 0) ↔
      ∃ P, (a = 0 ∨ -A P < ord P a) ∧ (b = 0 ∨ -A P < ord P b) := by
  have hne : ∀ B : Dv k M.F, 1 ≤ deg B → (∃ w ∈ RiemannRochSubspace₄ B, w ≠ 0) → ∃ t ∈ RiemannRochSubspace₄ (B + E), t ≠ 0 := by
    intro B hB hw
    by_contra hc
    push Not at hc
    have := hd B hw
    rw [← dim_eq_finrank_riemannRochSpace, (dim_sections_eq_zero_iff _).mpr hc] at this
    omega
  constructor
  · rintro ⟨u, hu, v, hv, huv, e⟩
    by_cases a0 : a = 0
    · obtain ⟨P, hP⟩ := ch1_zero hA hb
      exact ⟨P, Or.inl a0, hP⟩
    by_cases b0 : b = 0
    · obtain ⟨P, hP⟩ := ch1_zero hA ha
      exact ⟨P, hP, Or.inl b0⟩
    have u0 : u ≠ 0 := by
      rintro rfl
      simp [b0] at e huv
      exact huv e
    have v0 : v ≠ 0 := by
      rintro rfl
      simp [a0] at e huv
      exact huv e
    by_contra hc
    refine div_ne_zero u0 b0 (hE _ ((mem_riemannRochSpace_iff₆ _ _).mpr (Or.inr fun P => ?_)))
    have h1 := ((mem_riemannRochSpace_iff₆ _ _).mp hu).resolve_left u0 P
    have h2 := ((mem_riemannRochSpace_iff₆ _ _).mp hv).resolve_left v0 P
    have h3 : ord P (a * u) = ord P (b * v) := by rw [eq_neg_of_add_eq_zero_left e, ord_neg]
    rw [ord_mul P a0 u0, ord_mul P b0 v0] at h3
    rw [Finsupp.add_apply] at h1 h2
    rw [ord_div P u0 b0]
    by_contra h4
    exact hc ⟨P, Or.inr (by omega), Or.inr (by omega)⟩
  · rintro ⟨P, h1, h2⟩
    by_cases a0 : a = 0
    · obtain ⟨t, ht, t0⟩ := hne A hA hw
      exact ⟨t, ht, 0, zero_mem _, Or.inl t0, by simp [a0]⟩
    obtain ⟨t, ht, t0⟩ := hne (Finsupp.single P 1) (by rw [deg_single]) ⟨1, (mem_riemannRochSpace_iff₆ _ _).mpr (Or.inr fun V => by
      rw [ord_one, neg_nonpos]
      exact Finsupp.single_nonneg.mpr zero_le_one V), one_ne_zero⟩
    have h3 := ch1_mul (ch1_van ha h1) ht
    have h4 := ch1_mul (ch1_van hb h2) ht
    rw [show A - Finsupp.single P 1 + (Finsupp.single P 1 + E) = A + E by abel] at h3 h4
    exact ⟨_, h4, _, neg_mem h3, Or.inr (neg_ne_zero.mpr (mul_ne_zero a0 t0)), by ring⟩

theorem ch1_ord {A : Dv k M.F} {m : ℕ} (hA : deg A = m) {a : M.F} (ha : a ∈ RiemannRochSubspace₄ A) (a0 : a ≠ 0) {z : Fin m → M.FunctionFieldPlace}
    (hz : z.Injective) (h : ∀ l, -A (z l) < ord (z l) a) (l : Fin m) : ord (z l) a = -A (z l) + 1 := by
  have hs : ∀ l, (∑ i, Finsupp.single (z i) (1 : ℤ)) (z l) = 1 := by
    intro l
    simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hz.eq_iff]
  have hdeg : ∀ s : Finset (Fin m), deg (∑ i ∈ s, Finsupp.single (z i) (1 : ℤ) : Dv k M.F) = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [deg_zero]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, deg_add, ih, deg_single, Finset.card_insert_of_notMem hi]
      push_cast
      ring
  have hle : (∑ i, Finsupp.single (z i) (1 : ℤ) : Dv k M.F) ≤ dv k a + A := by
    intro V
    rw [Finsupp.add_apply, principal_divisor_apply_eq_ord]
    by_cases hV : ∃ i, z i = V
    · obtain ⟨i, rfl⟩ := hV
      have := h i
      rw [hs]
      omega
    · push Not at hV
      have := ((mem_riemannRochSpace_iff₆ _ _).mp ha).resolve_left a0 V
      simp [Finsupp.finset_sum_apply, Finsupp.single_apply, hV]
      omega
  have := DFunLike.congr_fun (eq_of_le_of_deg hle (by rw [hdeg, deg_add, deg_principal_divisor_eq_zero₂, hA]; simp)) (z l)
  rw [hs, Finsupp.add_apply, principal_divisor_apply_eq_ord] at this
  omega

theorem ch1_mem {D : Dv k M.F} {P : M.FunctionFieldPlace} {s f : M.F} (s0 : s ≠ 0) (hs : ord P s = D P) (hf : f ∈ RiemannRochSubspace₄ D) : s * f ∈ P.1 := by
  by_cases f0 : f = 0
  · simp [f0]
  have := ((mem_riemannRochSpace_iff₆ _ _).mp hf).resolve_left f0 P
  rw [mem_iff_ord, ord_mul P s0 f0]
  omega

def sectionValues₂ {m : ℕ} (D : Dv k M.F) (z : Fin m → M.FunctionFieldPlace) (s : Fin m → M.F) (s0 : ∀ l, s l ≠ 0)
    (hs : ∀ l, ord (z l) (s l) = D (z l)) : RiemannRochSubspace₄ D →ₗ[k] Fin m → k where
  toFun f l := CoordinatisedFunctionField.ev (z l) (s l * f)
  map_add' f g := by
    funext l
    rw [Submodule.coe_add, mul_add, place_ev_add₂ _ (ch1_mem (s0 l) (hs l) f.2) (ch1_mem (s0 l) (hs l) g.2)]
    rfl
  map_smul' c f := by
    funext l
    rw [Submodule.coe_smul, mul_smul_comm, place_ev_smul _ _ (ch1_mem (s0 l) (hs l) f.2)]
    rfl

theorem ch1_div {m : ℕ} {A D : Dv k M.F} {z : Fin m → M.FunctionFieldPlace} {s : Fin m → M.F} (s0 : ∀ l, s l ≠ 0)
    (hs : ∀ l, ord (z l) (s l) = (A + D) (z l)) {a : M.F} (a0 : a ≠ 0) (h1 : ∀ l, ord (z l) a = -A (z l) + 1)
    (h2 : ∀ P, P ∉ Set.range z → ord P a ≤ -A P) (t : RiemannRochSubspace₄ (A + D)) (ht : sectionValues₂ _ z s s0 hs t = 0) : t / a ∈ RiemannRochSubspace₄ D := by
  by_cases t0 : (t : M.F) = 0
  · simp [t0]
  refine (mem_riemannRochSpace_iff₆ _ _).mpr (Or.inr fun P => ?_)
  rw [ord_div P t0 a0]
  by_cases hP : P ∈ Set.range z
  · obtain ⟨l, rfl⟩ := hP
    have h3 : CoordinatisedFunctionField.ev (z l) (s l * t) = 0 := congrFun ht l
    rw [place_ev_eq_zero_iff _ (ch1_mem (s0 l) (hs l) t.2), val_lt_one_iff] at h3
    have h4 := h3.resolve_left (mul_ne_zero (s0 l) t0)
    rw [ord_mul _ (s0 l) t0, hs, Finsupp.add_apply] at h4
    have := h1 l
    omega
  · have h3 := ((mem_riemannRochSpace_iff₆ _ _).mp t.2).resolve_left t0 P
    rw [Finsupp.add_apply] at h3
    have := h2 P hP
    omega
end ProPGrothendieck.NodalCurveReduction
