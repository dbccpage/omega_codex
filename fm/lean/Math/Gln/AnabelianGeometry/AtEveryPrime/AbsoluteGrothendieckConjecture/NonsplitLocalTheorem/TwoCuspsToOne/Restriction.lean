import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.TwoCuspsToOne.Restriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections

namespace AbsoluteGrothendieck.CrossedProductExtension.TwoCuspsToOne
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.GM Topology Filter
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem splitA_of_splitA_restriction_atEveryPrime {X Y : CtxAtEveryPrime p} (A : L0.ArithAtEveryPrime X) (B : L0.ArithAtEveryPrime Y) (ι : Y.F →* X.F) (hι : Continuous ι)
    (hi : Function.Injective ι) (hG : B.G1 ≤ A.G1)
    (hρ : ∀ (τ : B.G1) (v : Y.F), ι (B.ρ1 τ v) = A.ρ1 (Subgroup.inclusion hG τ) (ι v))
    (hco : ∀ s t : B.G1, ι (B.co s t) = A.co (Subgroup.inclusion hG s) (Subgroup.inclusion hG t))
    (hC : ∀ y ∈ Cusp Y.x, ι y ∈ Cusp X.x) (h : SplitAAtEveryPrime p B) : SplitAAtEveryPrime p A := by
  obtain ⟨G4, s, y, h1, h2, h3, h4, h5, h6⟩ := h
  let φ : CrossedProductTowers.GroupCrossedProductAtEveryPrime B →* CrossedProductTowers.GroupCrossedProductAtEveryPrime A := MonoidHom.mk' (fun a => ⟨ι a.left, Subgroup.inclusion hG a.right⟩) fun a b =>
    CrossedProductTowers.GroupCrossedProductAtEveryPrime.ext (by simp only [CrossedProductTowers.GroupCrossedProductAtEveryPrime.mul_left, map_mul, hρ, hco]) (by simp only [CrossedProductTowers.GroupCrossedProductAtEveryPrime.mul_right, map_mul])
  have hφ : Continuous φ := continuous_induced_rng.2 ((hι.comp CrossedProductTowers.GroupCrossedProductAtEveryPrime.continuous_left).prodMk
    ((continuous_subtype_val.comp CrossedProductTowers.GroupCrossedProductAtEveryPrime.continuous_right).subtype_mk _))
  have hl : ∀ v : Y.F, φ (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v) = CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (ι v) := fun v => rfl
  refine ⟨G4, φ.comp s, ι y, h1, hφ.comp h2, h3, fun e => h4 (hi (e.trans (map_one ι).symm)), hC y h5, fun σ => ?_⟩
  obtain ⟨y', a1, a2⟩ := h6 σ
  refine ⟨ι y', map_mem_cyc_of_continuous₄ ι hι a1, ?_⟩
  rw [← hl, ← hl, a2, map_mul, map_mul, map_inv]
  rfl
variable {X : CtxAtEveryPrime p} (A : L0.ArithAtEveryPrime X) (V : Subgroup X.F) {G3 : Subgroup (padicAbsGaloisGroup p)} (hG : G3 ≤ A.G1)
  (hk : ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ G3 → ∀ v ∈ V, A.ρ1 σ v ∈ V)
  (hc : ∀ s t : A.G1, (s : padicAbsGaloisGroup p) ∈ G3 → (t : padicAbsGaloisGroup p) ∈ G3 → A.co s t ∈ V)

include hk hc in
theorem action_symm_mem_of_mem_atEveryPrime (s : A.G1) (hs : (s : padicAbsGaloisGroup p) ∈ G3) (v : X.F) (hv : v ∈ V) : (A.ρ1 s).symm v ∈ V := by
  have hs' : ((s⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ G3 := G3.inv_mem hs
  have h1 : (A.ρ1 s).symm v = A.ρ1 s⁻¹ ((A.co s s⁻¹)⁻¹ * v * A.co s s⁻¹) := by
    rw [MulEquiv.symm_apply_eq, A.ρ_ρ_inv]
    group
  rw [h1]
  exact hk _ hs' _ (V.mul_mem (V.mul_mem (V.inv_mem (hc _ _ hs hs')) hv) (hc _ _ hs hs'))

def restrictedAction₃AtEveryPrime (σ : G3) : MulAut V where
  toFun v := ⟨A.ρ1 (Subgroup.inclusion hG σ) v, hk _ σ.2 _ v.2⟩
  invFun v := ⟨(A.ρ1 (Subgroup.inclusion hG σ)).symm v, action_symm_mem_of_mem_atEveryPrime A V hk hc _ σ.2 _ v.2⟩
  left_inv _ := Subtype.ext (MulEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (MulEquiv.apply_symm_apply _ _)
  map_mul' v w := Subtype.ext (map_mul (A.ρ1 (Subgroup.inclusion hG σ)) (v : X.F) (w : X.F))

theorem coe_restrictedAction₂_atEveryPrime (σ : G3) (v : V) :
    ((restrictedAction₃AtEveryPrime A V hG hk hc σ v : V) : X.F) = A.ρ1 (Subgroup.inclusion hG σ) v := rfl

def restrictedFactorSystem₂AtEveryPrime (s t : G3) : V := ⟨A.co (Subgroup.inclusion hG s) (Subgroup.inclusion hG t), hc _ _ s.2 t.2⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.TwoCuspsToOne
