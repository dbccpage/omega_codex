import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.TwoCuspsToOne.StableCuspClass

namespace AbsoluteGrothendieck.CrossedProductExtension.TwoCuspsToOne
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.GM Topology Filter
open AbsoluteGrothendieck.L0 (Ctx chi)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem map_mem_cyc_of_continuous₄ {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F']
    [TopologicalSpace F'] [IsTopologicalGroup F'] (ι : F →* F') (hι : Continuous ι) {x z : F} (hz : z ∈ Cyc x) :
    ι z ∈ Cyc (ι x) :=
  procyclic_le_of_isClosed₂ (W := (Cyc (ι x)).comap ι) ((cyc_closed (ι x)).preimage hι) (mem_procyclic_self₃ (ι x)) hz

theorem splitA_of_splitA_restriction {X Y : Ctx p} (A : L0.Arith X) (B : L0.Arith Y) (ι : Y.F →* X.F) (hι : Continuous ι)
    (hi : Function.Injective ι) (hG : B.G1 ≤ A.G1)
    (hρ : ∀ (τ : B.G1) (v : Y.F), ι (B.ρ1 τ v) = A.ρ1 (Subgroup.inclusion hG τ) (ι v))
    (hco : ∀ s t : B.G1, ι (B.co s t) = A.co (Subgroup.inclusion hG s) (Subgroup.inclusion hG t))
    (hC : ∀ y ∈ Cusp Y.x, ι y ∈ Cusp X.x) (h : SplitA p B) : SplitA p A := by
  obtain ⟨G4, s, y, h1, h2, h3, h4, h5, h6⟩ := h
  let φ : CrossedProductTowers.GroupCrossedProduct B →* CrossedProductTowers.GroupCrossedProduct A := MonoidHom.mk' (fun a => ⟨ι a.left, Subgroup.inclusion hG a.right⟩) fun a b =>
    CrossedProductTowers.GroupCrossedProduct.ext (by simp only [CrossedProductTowers.GroupCrossedProduct.mul_left, map_mul, hρ, hco]) (by simp only [CrossedProductTowers.GroupCrossedProduct.mul_right, map_mul])
  have hφ : Continuous φ := continuous_induced_rng.2 ((hι.comp CrossedProductTowers.GroupCrossedProduct.continuous_left).prodMk
    ((continuous_subtype_val.comp CrossedProductTowers.GroupCrossedProduct.continuous_right).subtype_mk _))
  have hl : ∀ v : Y.F, φ (CrossedProductTowers.GroupCrossedProduct.inl v) = CrossedProductTowers.GroupCrossedProduct.inl (ι v) := fun v => rfl
  refine ⟨G4, φ.comp s, ι y, h1, hφ.comp h2, h3, fun e => h4 (hi (e.trans (map_one ι).symm)), hC y h5, fun σ => ?_⟩
  obtain ⟨y', a1, a2⟩ := h6 σ
  refine ⟨ι y', map_mem_cyc_of_continuous₄ ι hι a1, ?_⟩
  rw [← hl, ← hl, a2, map_mul, map_mul, map_inv]
  rfl

theorem cusp_sub {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n n' : ℕ} {x : Fin n → F}
    {V : Subgroup F} {y : Fin n' → V} (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf x V y) (d : V) (hd : d ∈ Cusp y) :
    V.subtype d ∈ Cusp x := by
  obtain ⟨e, t, ht⟩ := hd
  obtain ⟨c, r, hr⟩ := hC.1 e
  have h1 : (y e : F) ∈ Cyc (r * x c * r⁻¹) := by
    have h0 := mem_procyclic_self₃ (y e : F)
    rw [hr] at h0
    exact h0.1
  have h2 := cyc_conj_mem (t : F) h1
  have h3 : (d : F) ∈ Cyc ((t * y e * t⁻¹ : V) : F) := (AbsoluteGrothendieck.ProPCurveIsomorphisms.StableOpenSubgroup.mem_cyc_iff_coe_mem_cyc₂ _ _).1 ht
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at h3
  have h4 := procyclic_le_of_isClosed₂ (cyc_closed _) h2 h3
  rw [show (t : F) * (r * x c * r⁻¹) * (t : F)⁻¹ = (t : F) * r * x c * ((t : F) * r)⁻¹ by group] at h4
  exact ⟨c, (t : F) * r, h4⟩

variable {X : Ctx p} (A : L0.Arith X) (V : Subgroup X.F) {G3 : Subgroup (padicAbsGaloisGroup p)} (hG : G3 ≤ A.G1)
  (hk : ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ G3 → ∀ v ∈ V, A.ρ1 σ v ∈ V)
  (hc : ∀ s t : A.G1, (s : padicAbsGaloisGroup p) ∈ G3 → (t : padicAbsGaloisGroup p) ∈ G3 → A.co s t ∈ V)

include hk hc in
theorem action_symm_mem_of_mem (s : A.G1) (hs : (s : padicAbsGaloisGroup p) ∈ G3) (v : X.F) (hv : v ∈ V) : (A.ρ1 s).symm v ∈ V := by
  have hs' : ((s⁻¹ : A.G1) : padicAbsGaloisGroup p) ∈ G3 := G3.inv_mem hs
  have h1 : (A.ρ1 s).symm v = A.ρ1 s⁻¹ ((A.co s s⁻¹)⁻¹ * v * A.co s s⁻¹) := by
    rw [MulEquiv.symm_apply_eq, A.ρ_ρ_inv]
    group
  rw [h1]
  exact hk _ hs' _ (V.mul_mem (V.mul_mem (V.inv_mem (hc _ _ hs hs')) hv) (hc _ _ hs hs'))

def restrictedAction₃ (σ : G3) : MulAut V where
  toFun v := ⟨A.ρ1 (Subgroup.inclusion hG σ) v, hk _ σ.2 _ v.2⟩
  invFun v := ⟨(A.ρ1 (Subgroup.inclusion hG σ)).symm v, action_symm_mem_of_mem A V hk hc _ σ.2 _ v.2⟩
  left_inv _ := Subtype.ext (MulEquiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (MulEquiv.apply_symm_apply _ _)
  map_mul' v w := Subtype.ext (map_mul (A.ρ1 (Subgroup.inclusion hG σ)) (v : X.F) (w : X.F))

theorem coe_restrictedAction₂ (σ : G3) (v : V) :
    ((restrictedAction₃ A V hG hk hc σ v : V) : X.F) = A.ρ1 (Subgroup.inclusion hG σ) v := rfl

def restrictedFactorSystem₂ (s t : G3) : V := ⟨A.co (Subgroup.inclusion hG s) (Subgroup.inclusion hG t), hc _ _ s.2 t.2⟩

end
end AbsoluteGrothendieck.CrossedProductExtension.TwoCuspsToOne
