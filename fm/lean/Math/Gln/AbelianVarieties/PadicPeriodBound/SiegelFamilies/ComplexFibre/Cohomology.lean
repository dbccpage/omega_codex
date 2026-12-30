import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.Charts

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace J
open Raw ThetaSystemData
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {z : Fin n → ℂ}
  {A : Subring (Tot Φ {z} → ℂ)} {X : Dat A 0 g Φ.ι} (M : Model Φ {z} Set.univ Fin.elim0 A X) (T : ThetaSystemData ((4 : ℂ) • Φ.P z) (Φ.θ · z))
  (H : ∀ i, Φ.θ i z ∈ Th Φ z 1) (L : AH.Leg ((2 * Real.pi * I : ℂ) • Φ.per z))
include M H L
theorem real_pt : ∃ (pt : ∀ v ∈ U (Φ.θ · z), Tot Φ {z}) (r : A → (Fin g → ℂ) → ℂ) (β : Mat ℂ g), (∀ v t, Φ.P z *ᵥ (pt v t).1.2 = v) ∧
    (∀ x v t, r x v = x.1 (pt v t)) ∧ β.det ≠ 0 ∧ (∀ i k, r (X.ph i k) ∈ T.Pl i i) ∧ (∀ i k l, ∀ v ∈ U (Φ.θ · z), dbar l (r (X.ph i k)) v = β k l) ∧
    ∀ s i j, s ⊆ {i, j} → ∀ x ∈ X.B s, ∀ φ, (∀ v t, φ v = x.1 (pt v t)) → φ ∈ T.Pl i j ∧ Hol (Φ.θ · z) φ := by
  obtain ⟨s, β, a, b, c⟩ := exists_section_and_invertible_matrix T H L
  let pt : ∀ v ∈ U (Φ.θ · z), Tot Φ {z} := fun v t => ⟨(z, s v), rfl, fun i => psi_ne.2 ((a v).symm ▸ t i)⟩
  have e : ∀ (x : A) v t, tot Φ x.1 (z, s v) = x.1 (pt v t) := fun x v t => Subtype.val_injective.extend_apply x.1 0 (pt v t)
  have p : ∀ i k, Set.EqOn (fun v => tot Φ (X.ph i k).1 (z, s v)) (fun v => pd k (Φ.θ i z) v / Φ.θ i z v - (Φ.η z *ᵥ s v) k) (U (Φ.θ · z)) :=
    fun i k v t => (e _ v t).trans ((phi_apply_eq_partialDeriv_div_sub M T i k _).trans (by simp only [pt, a]))
  refine ⟨pt, fun x v => tot Φ x.1 (z, s v), β, fun v _ => a v, e, b, fun i k => congr (c i k).1 (p i k),
    fun i k l v t => (dbar_congr₂ (T.ev (p i k) t)).trans ((c i k).2 l v t), fun s' i j h x hx φ q => ?_⟩
  obtain ⟨ψ, u, v, w⟩ := b_le M T h hx
  have y : Set.EqOn φ ψ (U (Φ.θ · z)) := fun v t => (q v t).trans ((w _).trans (congrArg ψ (a v)))
  exact ⟨congr u y, fun x t k => (dbar_congr₂ (T.ev y t)).trans (v x t k)⟩
include T
theorem hc1 (S : ∀ r, Th Φ z (2 ^ r) = frm Φ z '' {F | F.IsHomogeneous (2 ^ r)}) : H0 X.L X.B ∧ H1 X.L X.B X.ph := by
  obtain ⟨pt, r, β, a, b, c, p, q, d⟩ := real_pt M T H L
  have fl : ∀ s i j, s ⊆ {i, j} → ∀ x ∈ X.B s, ∀ w, x.1 w = x.1 (pt _ (tot_u w)) := fun s i j h x hx w => by
    obtain ⟨ψ, -, -, e⟩ := b_le M T h hx
    rw [e, e, a]
  refine ⟨fun x h => ?_, fun v h => ?_⟩
  · have y := fun i => d {i} i i (by simp) x (h i) _ (b x)
    obtain ⟨c, hc⟩ := h0 (fun i => (y i).1) (y Φ.o).2
    obtain ⟨u, hu⟩ := cst_l M c
    have : x = u.1 := Subtype.ext (funext fun w => by rw [hu, fl _ Φ.o Φ.o (by simp) x (h Φ.o), ← b, hc _ (tot_u w)])
    exact this ▸ u.2
  · obtain ⟨s, e, he⟩ := h1 p q c (v := fun i => r (v i)) fun i j => d _ i j subset_rfl _ (h i j) _ fun x t => by simp [b _ x t]
    choose y y1 y2 using fun i => b_of M T H S (he i).1 (he i).2
    choose u hu using fun k => cst_l M (s k)
    refine ⟨u, v Φ.o - ∑ k, u k * X.ph Φ.o k - y Φ.o, fun i => ?_⟩
    convert y1 i
    refine Subtype.ext (funext fun w => ?_)
    have f := fl _ i Φ.o subset_rfl _ (h i Φ.o) w
    have k : ∑ k, s k * ((X.ph i k).1 w - (X.ph Φ.o k).1 w) = ∑ k, s k * ((X.ph i k).1 (pt _ (tot_u w)) - (X.ph Φ.o k).1 (pt _ (tot_u w))) :=
      Finset.sum_congr rfl fun k _ => by simp only [phi_apply_eq_partialDeriv_div_sub M T, a, sub_sub_sub_cancel_right]
    simp only [mul_sub, Finset.sum_sub_distrib] at k
    simp only [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, Pi.sub_apply, Finset.sum_apply, Pi.mul_apply,
      hu, y2, b _ _ (tot_u w), Pi.smul_apply, smul_eq_mul] at f ⊢
    linear_combination f - k
theorem hc2 : I1 X.L X.B X.ph ∧ I2 X.L X.B X.ph := by
  obtain ⟨pt, r, β, -, b, c, p, q, d⟩ := real_pt M T H L
  choose v hv using fun x : X.L => l_cst M x.2
  have z0 : ∀ x, v x = 0 → x = 0 := fun x h => Subtype.ext (Subtype.ext (funext fun w => (hv x w).trans h))
  refine ⟨fun a e h => funext fun k => z0 _ (congrFun (i1 p q c (φ := r e) (fun k => v (a k)) fun i =>
    d _ i i (by simp) _ (h i) _ fun x t => by simp [b _ x t, hv]) k), fun N u s h => ?_⟩
  by_cases o : (U (Φ.θ · z)).Nonempty
  · obtain ⟨x, t⟩ := o
    have := i2 p q c (N.map v) (Matrix.ext fun k l => by
      have := congrFun (congrFun s k) l
      simp only [transpose_apply, Matrix.neg_apply, map_apply, ← hv _ (pt x t)] at this ⊢
      rw [this]; rfl) (v := fun i => r (u i)) fun i j => d _ i j subset_rfl _ (h i j) _ fun x t => by
        rw [Finset.sum_comm]
        simp [b _ x t, hv, Finset.sum_mul, mul_assoc]
    exact Matrix.ext fun k l => z0 _ (congrFun (congrFun this k) l)
  · exact Matrix.ext fun k l => Subtype.ext (Subtype.ext (funext fun w => (o ⟨_, tot_u w⟩).elim))
end J

theorem hc1Row_of (hS : Stk) (hP : PreRow) (hH : HeatRow) (hN : SpanRow) : SiegelFamiliesDef1 := fun K n g Φ Z c l _ s h z t _ _ M =>
  have H := (hH K n g Φ Z c l s h).1 z t
  J.hc1 M (J.td (hS.facts g).toFacts s h t H) H ((hP K n g Φ Z c l s h).1.dom.2.2 z t).2 (hN K n g Φ Z c l s h z t)
theorem hc2Row_of (hS : Stk) (hP : PreRow) (hH : HeatRow) : SiegelFamiliesDef2 := fun K n g Φ Z c l _ s h z t _ _ M =>
  have H := (hH K n g Φ Z c l s h).1 z t
  J.hc2 M (J.td (hS.facts g).toFacts s h t H) H ((hP K n g Φ Z c l s h).1.dom.2.2 z t).2

end MumfordTateTateForms.LG.LevelRing
