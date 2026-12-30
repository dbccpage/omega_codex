import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem deg_eq_liftAddHom (D : Dv k F) :
    deg D = Finsupp.liftAddHom (fun _ : Place k F => AddMonoidHom.id ℤ) D := by
  unfold deg
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem divisor_deg_eq_finsum (D : Dv k F) : deg D = ∑ᶠ V : Place k F, D V := by
  unfold deg Finsupp.sum
  exact (finsum_eq_sum_of_support_subset (fun V => D V) (s := D.support)
    (fun V hV => by simpa using hV)).symm

theorem divisor_deg_zero₆ : deg (0 : Dv k F) = 0 := by rw [deg_eq_liftAddHom, map_zero]

theorem divisor_deg_add₂₁ (D E : Dv k F) : deg (D + E) = deg D + deg E := by
  rw [deg_eq_liftAddHom, map_add, ← deg_eq_liftAddHom, ← deg_eq_liftAddHom]

theorem divisor_deg_neg₆ (D : Dv k F) : deg (-D) = -deg D := by
  rw [deg_eq_liftAddHom, map_neg, ← deg_eq_liftAddHom]

theorem divisor_deg_sub₁₇ (D E : Dv k F) : deg (D - E) = deg D - deg E := by
  rw [deg_eq_liftAddHom, map_sub, ← deg_eq_liftAddHom, ← deg_eq_liftAddHom]

theorem divisor_deg_smul (n : ℤ) (D : Dv k F) : deg (n • D) = n * deg D := by
  rw [deg_eq_liftAddHom, map_zsmul, ← deg_eq_liftAddHom, smul_eq_mul]

theorem divisor_deg_single₁₂ (V : Place k F) (n : ℤ) : deg (Finsupp.single V n) = n := by
  unfold deg
  exact Finsupp.sum_single_index rfl

theorem divisor_deg_nonneg₃ {G : Dv k F} (h : ∀ V, 0 ≤ G V) : 0 ≤ deg G := by
  unfold deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ => h V

theorem divisor_deg_mono₃ {D E : Dv k F} (h : D ≤ E) : deg D ≤ deg E := by
  have := divisor_deg_nonneg₃ (G := E - D) (fun V => by simpa [sub_nonneg] using h V)
  rw [divisor_deg_sub₁₇] at this
  linarith

theorem divisor_eq_of_le_of_deg_le {D E : Dv k F} (h : D ≤ E) (hd : deg E ≤ deg D) : D = E := by
  have hn : ∀ V, 0 ≤ (E - D) V := fun V => by simpa [sub_nonneg] using h V
  have h0 : deg (E - D) = 0 := by
    have := divisor_deg_mono₃ h
    rw [divisor_deg_sub₁₇]
    omega
  unfold deg Finsupp.sum at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun V _ => hn V] at h0
  ext V
  have : (E - D) V = 0 := by
    by_contra hne
    exact hne (h0 V (Finsupp.mem_support_iff.mpr hne))
  rw [Finsupp.sub_apply] at this
  omega

def riemannRochSubmodule₄ (D : Dv k F) : Submodule k F where
  carrier := LL D
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro f g hf hg
    have hf0 : f = 0 ∨ ∀ V : Place k F, -D V ≤ ord V f := hf
    have hg0 : g = 0 ∨ ∀ V : Place k F, -D V ≤ ord V g := hg
    show f + g = 0 ∨ ∀ V : Place k F, -D V ≤ ord V (f + g)
    by_cases h : f + g = 0
    · exact Or.inl h
    right
    intro V
    have hf' : f = 0 ∨ -D V ≤ ord V f := Or.imp id (fun h => h V) hf0
    have hg' : g = 0 ∨ -D V ≤ ord V g := Or.imp id (fun h => h V) hg0
    exact (ord_add_ge V hf' hg').resolve_left h
  smul_mem' := by
    intro c f hf
    have hf0 : f = 0 ∨ ∀ V : Place k F, -D V ≤ ord V f := hf
    show c • f = 0 ∨ ∀ V : Place k F, -D V ≤ ord V (c • f)
    by_cases hc : c = 0
    · left
      simp [hc]
    rcases hf0 with hf0 | hf0
    · left
      simp [hf0]
    · right
      intro V
      rw [ord_smul V hc]
      exact hf0 V

theorem coe_span_riemannRoch (D : Dv k F) : (Submodule.span k (LL D) : Set F) = LL D := by
  have h : Submodule.span k (LL D) = riemannRochSubmodule₄ D := Submodule.span_eq (riemannRochSubmodule₄ D)
  rw [h]
  rfl

theorem mem_span_riemannRoch_iff (D : Dv k F) (f : F) :
    f ∈ Submodule.span k (LL D) ↔ f = 0 ∨ ∀ V : Place k F, -D V ≤ ord V f := by
  rw [← SetLike.mem_coe, coe_span_riemannRoch]
  rfl

theorem WW_eq_LL_of_eq_ordw_one_sub (D E : Dv k F) (hE : ∀ V, E V = formOrder₂ V (1 : F) - D V) : WW D = LL E := by
  ext f
  by_cases hf : f = 0
  · simp [WW, LL, hf]
  simp only [WW, LL, Set.mem_setOf_eq, hf, false_or]
  refine forall_congr' fun V => ?_
  rw [hE V, ordw_eq_ord_add_ordw_one V hf]
  constructor <;> intro h <;> linarith

theorem span_riemannRoch_mono {D E : Dv k F} (h : D ≤ E) :
    Submodule.span k (LL D) ≤ Submodule.span k (LL E) := by
  intro f hf
  rw [mem_span_riemannRoch_iff] at hf ⊢
  exact Or.imp id (fun h' V => le_trans (neg_le_neg (h V)) (h' V)) hf

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
