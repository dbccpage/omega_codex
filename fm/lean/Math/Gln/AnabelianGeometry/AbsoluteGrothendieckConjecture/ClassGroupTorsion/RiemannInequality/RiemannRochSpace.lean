import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Order

namespace AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg LL dm Dv IsRiemannGenus)
open scoped IntermediateField 
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]


theorem deg_eq_liftAddHom₂ (D : Dv k F) :
    deg D = Finsupp.liftAddHom (fun _ : Place k F => AddMonoidHom.id ℤ) D := by
  unfold deg
  rw [Finsupp.liftAddHom_apply]
  rfl

theorem divisor_deg_eq_finsum₂ (D : Dv k F) : deg D = ∑ᶠ V : Place k F, D V := by
  unfold deg Finsupp.sum
  exact (finsum_eq_sum_of_support_subset (fun V => D V) (s := D.support)
    (fun V hV => by simpa using hV)).symm

theorem divisor_deg_zero₇ : deg (0 : Dv k F) = 0 := by rw [deg_eq_liftAddHom₂, map_zero]

theorem divisor_deg_add₂₂ (D E : Dv k F) : deg (D + E) = deg D + deg E := by
  rw [deg_eq_liftAddHom₂, map_add, ← deg_eq_liftAddHom₂, ← deg_eq_liftAddHom₂]

theorem divisor_deg_neg₇ (D : Dv k F) : deg (-D) = -deg D := by
  rw [deg_eq_liftAddHom₂, map_neg, ← deg_eq_liftAddHom₂]

theorem divisor_deg_sub₁₈ (D E : Dv k F) : deg (D - E) = deg D - deg E := by
  rw [deg_eq_liftAddHom₂, map_sub, ← deg_eq_liftAddHom₂, ← deg_eq_liftAddHom₂]

theorem divisor_deg_zsmul₉ (n : ℤ) (D : Dv k F) : deg (n • D) = n * deg D := by
  rw [deg_eq_liftAddHom₂, map_zsmul, ← deg_eq_liftAddHom₂, smul_eq_mul]

theorem divisor_deg_single₁₃ (V : Place k F) (n : ℤ) : deg (Finsupp.single V n) = n := by
  unfold deg
  exact Finsupp.sum_single_index rfl

theorem divisor_deg_nonneg_of_forall_nonneg {G : Dv k F} (h : ∀ V, 0 ≤ G V) : 0 ≤ deg G := by
  unfold deg Finsupp.sum
  exact Finset.sum_nonneg fun V _ => h V

theorem divisor_deg_mono₄ {D E : Dv k F} (h : D ≤ E) : deg D ≤ deg E := by
  have := divisor_deg_nonneg_of_forall_nonneg (G := E - D) (fun V => by simpa [sub_nonneg] using h V)
  rw [divisor_deg_sub₁₈] at this
  linarith

theorem divisor_eq_of_le_of_deg_le₂ {D E : Dv k F} (h : D ≤ E) (hd : deg E ≤ deg D) : D = E := by
  have hn : ∀ V, 0 ≤ (E - D) V := fun V => by simpa [sub_nonneg] using h V
  have h0 : deg (E - D) = 0 := by
    have := divisor_deg_mono₄ h
    rw [divisor_deg_sub₁₈]
    omega
  unfold deg Finsupp.sum at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun V _ => hn V] at h0
  ext V
  have : (E - D) V = 0 := by
    by_contra hne
    exact hne (h0 V (Finsupp.mem_support_iff.mpr hne))
  rw [Finsupp.sub_apply] at this
  omega

def riemannRochSubspace₃ (D : Dv k F) : Submodule k F where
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

theorem coe_span_riemannRochSpace (D : Dv k F) : (Submodule.span k (LL D) : Set F) = LL D := by
  have h : Submodule.span k (LL D) = riemannRochSubspace₃ D := Submodule.span_eq (riemannRochSubspace₃ D)
  rw [h]
  rfl

theorem mem_span_riemannRochSpace_iff (D : Dv k F) (f : F) :
    f ∈ Submodule.span k (LL D) ↔ f = 0 ∨ ∀ V : Place k F, -D V ≤ ord V f := by
  rw [← SetLike.mem_coe, coe_span_riemannRochSpace]
  rfl

theorem span_riemannRochSpace_mono {D E : Dv k F} (h : D ≤ E) :
    Submodule.span k (LL D) ≤ Submodule.span k (LL E) := by
  intro f hf
  rw [mem_span_riemannRochSpace_iff] at hf ⊢
  exact Or.imp id (fun h' V => le_trans (neg_le_neg (h V)) (h' V)) hf


end
end AbsoluteGrothendieck.ClassGroupPTorsion.C
