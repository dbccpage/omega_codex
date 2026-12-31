import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.EdgeComparison
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ThicknessEdgeAgreement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → (⊤ : Subgroup π'.ker)}
  {G' : CuspidalGraphOfGroups π'.ker k' 0}
  {ε : ℕ → Qb p} {C : Cvs G} {h0 h : Fin (G.r + 1) → ℤ_[p]ˣ} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem padicPow_conjNormal_inv_mul (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
    {b : GraphFlag k 0} {γ : E} (hγ : γ ∈ St G b) {m : ℤ_[p]} {c : π.ker} (hc : IsPadicPower₄ p (G.y b) m c) :
    IsPadicPower₄ p (G.y b) (-((chE π γ - 1) * m)) (MulAut.conjNormal γ c⁻¹ * c) := by
  have h1 := ((hS hp Γ E π g α β k G hH hG hN).2.2.2.2.2.2.1 b).2.2.2.2.2.1 γ hγ
  have h2 := padicPower_map ((MulAut.conjNormal γ : MulAut π.ker) : π.ker →* π.ker) (ClosedSurfaceGroups.InertiaExtension.continuous_conjNormal_ker p π γ) (padicPower_neg₂ hc)
  have h3 := padicPower_add₂ (padicPower_trans h1 h2) hc
  rwa [show chE π γ * -m + m = -((chE π γ - 1) * m) by ring] at h3

theorem as_b2 (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h0) (hC' : HasCurveVertexStabilisers C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : IsFlagLocalIso C C' b1 b1' ψ1 Θ1) (L2 : IsFlagLocalIso C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs1 : (C v).Par b1 s1) (hs2 : (C w).Par b2 s2) {θ : E → ℤ_[p]}
    (hθ : IsThicknessCharacter C ε h b1 b2 t s1 s2 θ)
    (H : ∀ θ' : E' → ℤ_[p], IsThicknessCharacter C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ' → ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1,
      ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chE π γ - 1) * m) :
    ∃ s : π'.ker, ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t →
      (Θ1 γ : E') = s * Θ2 η * (s : E')⁻¹ := by
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  obtain ⟨θ', a1, a2⟩ := edge_comparison_of_local_isos hK hS hp hH hG hN hH' hG' hN' hε hC hC' hE hE' L1 L2 h1 h2 hs2 hθ
  obtain ⟨m, hm⟩ := H θ' a1
  obtain ⟨c, hc⟩ := exists_padicPower hH'.2.2.2.1 (G'.y b1'.1) m
  obtain ⟨_, _, -, -, p1, -⟩ := L1
  refine ⟨c * t', fun γ η hγ hη => ?_⟩
  obtain ⟨g1, a, j, ha, ej, e⟩ := a2 γ η hγ hη
  have q := padicPow_conjNormal_inv_mul hS hp hH' hG' hN' g1 hc
  rw [chE_eq_of_map_eq (p1 γ), ← hm γ hγ _ g1 (p1 γ).symm, e, neg_neg] at q
  rw [padicPower_unique ha q, Subgroup.coe_mul, MulAut.conjNormal_apply, Subgroup.coe_inv] at ej
  rw [Subgroup.coe_mul]
  generalize (Θ1 γ : E') = A at ej
  calc A = c * ((A * (c : E')⁻¹ * A⁻¹ * c)⁻¹ * A) * (c : E')⁻¹ := by group
    _ = _ := by
      rw [inv_mul_eq_iff_eq_mul.2 ej]
      group

theorem as_b1 (hT : EdgeThicknessClass p) (hK : KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h0) (hC' : HasCurveVertexStabilisers C' ε h') {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)}
    {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {b1' : FlagAtVertex G' v'} {b2' : FlagAtVertex G' w'} {t' : π'.ker}
    (hE : Edge G b1.1 b2.1 t) (hE' : Edge G' b1'.1 b2'.1 t') {ψ1 : (C v).M ≃+* (C' v').M}
    {ψ2 : (C w).M ≃+* (C' w').M} {Θ1 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v'} {Θ2 : VertexStabiliser₂ G w ≃* VertexStabiliser₂ G' w'}
    (L1 : IsFlagLocalIso C C' b1 b1' ψ1 Θ1) (L2 : IsFlagLocalIso C C' b2 b2' ψ2 Θ2) (h1 : h' v' = h v) (h2 : h' w' = h w)
    {s1 : (C v).M} {s2 : (C w).M} (hs1 : (C v).Par b1 s1) (hs2 : (C w).Par b2 s2) {θ : E → ℤ_[p]}
    (hθ : IsThicknessCharacter C ε h b1 b2 t s1 s2 θ)
    (s : π'.ker) (H : ∀ (γ : VertexStabiliser₂ G v) (η : VertexStabiliser₂ G w), (γ : E) ∈ St G b1.1 → (η : E) = (t : E)⁻¹ * γ * t →
      (Θ1 γ : E') = s * Θ2 η * (s : E')⁻¹) {θ' : E' → ℤ_[p]} (hθ' : IsThicknessCharacter C' ε h' b1' b2' t' (ψ1 s1) (ψ2 s2) θ') :
    ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G' b1'.1, π γ = π' γ' → θ' γ' - θ γ = (chE π γ - 1) * m := by
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  obtain ⟨θ2, a1, a2⟩ := edge_comparison_of_local_isos hK hS hp hH hG hN hH' hG' hN' hε hC hC' hE hE' L1 L2 h1 h2 hs2 hθ
  obtain ⟨T1, φ1, l1, -, p1, c1, d1⟩ := L1
  obtain ⟨T2, φ2, l2, -, -, c2, -⟩ := L2
  have T0 := hT hp Γ E' π' g' α' β' k' G' ε C' h' hH' hG' hN' hε hC' v' w' b1' b2' t' hE'
  have T3 := (T0.2.2.2.2.2 _ _ (as_par (hC v) (hC' v') l1 c1 hs1) (as_par (hC w) (hC' w') l2 c2 hs2)).2 θ2 a1
  obtain ⟨m0, hm0⟩ := T3.2.2.2 θ' hθ'
  have S := (hS hp Γ E π g α β k G hH hG hN).2.2.2.2.2.2
  have hmax := ((hS hp Γ E' π' g' α' β' k' G' hH' hG' hN').2.2.2.2.2.2.1 b1'.1).2.2.2.2.1
  have hη : ∀ γ ∈ St G b1.1, (t : E)⁻¹ * γ * t ∈ VertexStabiliser₂ G w := fun γ hγ =>
    as_StEv hS hp hH hG hN b2 (((S.2 _ _ _ hE).2 γ).1 hγ)
  have hc : s * t'⁻¹ ∈ Cyc (G'.y b1'.1) := by
    have hy : ((inc G v (yAt G v b1) : VertexStabiliser₂ G v) : E) ∈ St G b1.1 :=
      (Subgroup.mem_inf.1 (((S.1 b1.1).2.2.2.1).symm ▸ ⟨G.y b1.1, grp_self _, rfl⟩ :
        _ ∈ St G b1.1 ⊓ π.ker)).1
    obtain ⟨-, a, j, ha, ej, -⟩ := a2 _ ⟨_, hη _ hy⟩ hy rfl
    have e2 := H _ ⟨_, hη _ hy⟩ hy rfl
    rw [l1.2.2, as_inc_val] at ej e2
    have hu := (as_cyc_D hH' hG' b1' _).1 ((d1 _).1 (grp_self _))
    have hne : (φ1 (yAt G v b1) : π'.ker) ≠ 1 := fun h0 => (S.1 b1.1).2.2.2.2.1.1
      (congrArg Subtype.val (φ1.injective ((Subtype.ext h0).trans (map_one φ1).symm)))
    generalize (φ1 (yAt G v b1) : π'.ker) = u at ej e2 hu hne
    have e3 : s * t'⁻¹ * (j⁻¹ * u) * (s * t'⁻¹)⁻¹ = u := Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [inv_mul_eq_iff_eq_mul.2 ej, e2]
      group)
    refine (malnormal_main p _ g' α' β' hH'.2.2.2.1 hH'.2.2.2.2.1).2.1 _ _ (j⁻¹ * u) hmax
      (fun h0 => hne (by rw [← e3, h0]; group)) (mul_mem (inv_mem (power_mem_aux ha)) hu) (e3.symm ▸ hu)
  obtain ⟨m, hm⟩ := exists_padicPower_of_mem_cyc hH'.2.2.2.1 hc
  refine ⟨m0 + m, fun γ hγ γ' hγ' e => ?_⟩
  obtain ⟨g1, a, j, ha, ej, e1⟩ := a2 ⟨γ, as_StEv hS hp hH hG hN b1 hγ⟩ ⟨_, hη γ hγ⟩ hγ rfl
  have e2 := H ⟨γ, as_StEv hS hp hH hG hN b1 hγ⟩ ⟨_, hη γ hγ⟩ hγ rfl
  have e4 := p1 ⟨γ, as_StEv hS hp hH hG hN b1 hγ⟩
  have q := padicPow_conjNormal_inv_mul hS hp hH' hG' hN' g1 hm
  rw [chE_eq_of_map_eq e4] at q
  generalize (Θ1 ⟨γ, as_StEv hS hp hH hG hN b1 hγ⟩ : E') = A at g1 ej e1 e2 e4 q
  have e5 : MulAut.conjNormal A (s * t'⁻¹)⁻¹ * (s * t'⁻¹) = j := Subtype.ext (by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    rw [eq_mul_inv_of_mul_eq ej.symm, e2]
    group)
  rw [e5] at q
  have e6 := padicPow_exponent_unique hH'.2.2.2.1 hH'.2.2.2.2.1 hmax.1 ha q
  have g4 : γ' * A⁻¹ ∈ St G' b1'.1 ⊓ π'.ker := Subgroup.mem_inf.2
    ⟨(St G' b1'.1).mul_mem hγ' ((St G' b1'.1).inv_mem g1), by
      rw [MonoidHom.mem_ker, map_mul, map_inv, e4, ← e, mul_inv_cancel]⟩
  have g5 := T3.2.1 _ (Subgroup.mem_inf.1 g4).1 A g1
  rw [T0.2.2.2.1] at g4
  obtain ⟨i, hi, ei⟩ := g4
  rw [Subgroup.subtype_apply] at ei
  rw [inv_mul_cancel_right, ← ei, T3.2.2.1 i hi, chE_coe_ker_eq_one] at g5
  have g6 := hm0 γ' hγ'
  rw [chE_eq_of_map_eq e.symm] at g6
  change θ2 A - θ γ = -a at e1
  change a = -((chE π γ - 1) * m) at e6
  linear_combination g6 + g5 + e1 - e6

end
end AbsoluteGrothendieck.NodalSurfaceGroup
