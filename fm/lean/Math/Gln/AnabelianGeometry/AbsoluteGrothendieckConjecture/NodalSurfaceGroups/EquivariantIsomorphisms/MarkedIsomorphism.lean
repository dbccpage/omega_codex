import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.EquivariantIsomorphisms.GraphFixingSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.MarkedIsomorphism

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → (⊤ : Subgroup π'.ker)}
  {G' : CuspidalGraphOfGroups π'.ker k' 0} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem vertexData_compatible_of_flag_powers (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g)
    (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (hC' : HasCurveVertexStabilisers C' ε h') 
    (Θ : E ≃* E') (hE : ∀ e : E, e ∈ E1 G ↔ Θ e ∈ E1 G') (hΘ : IsContinuousIsoOver π π' Θ) (u : ℤ_[p]ˣ)
    (φ : π.ker ≃* π'.ker) (hφ : ∀ y : π.ker, (φ y : E') = Θ y)
    (I : CuspidalGraphOfGroups.Iso G G') (f : Fin (G.r + 1) → π'.ker)
    (h01 : ∀ (v : Fin (G.r + 1)) (d : π.ker), d ∈ G.D v ↔ (f v)⁻¹ * φ d * f v ∈ G'.D (I.σ v))
    (h02 : ∀ b : GraphFlag k 0, ∃ d ∈ G'.D (I.σ (G.vx b)), IsPadicPower₄ p (G'.y (I.τ b)) (u : ℤ_[p])
      ((f (G.vx b) * d)⁻¹ * φ (G.y b) * (f (G.vx b) * d))) (v : Fin (G.r + 1)) :
    isVertexDataIsomorphism C C' (fun v : Fin (G.r + 1) => u * h v) h' Θ I f v := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hφc := as_cont Θ φ hΘ.1 hφ
  have b1 : Continuous (Θ.trans (MulAut.conj ((f v : E')⁻¹))) := (continuous_const.mul hΘ.1).mul continuous_const
  have b0 : ∀ y : π.ker, (φ.trans (MulAut.conj (f v)⁻¹)) y = (f v)⁻¹ * φ y * f v := fun y => by
    rw [MulEquiv.trans_apply, MulAut.conj_apply, inv_inv]
  have b2 : ∀ y : π.ker, ((φ.trans (MulAut.conj (f v)⁻¹)) y : E') = (Θ.trans (MulAut.conj ((f v : E')⁻¹))) y :=
    fun y => by rw [b0, trans_conj_inv_apply, Subgroup.coe_mul, Subgroup.coe_mul, hφ, Subgroup.coe_inv]
  have b6 : ∀ e : E, π' ((f v : E')⁻¹ * Θ e * f v) = π e := fun e => by
    have q : π' (f v) = 1 := (f v).2
    rw [map_mul, map_mul, map_inv, q, hΘ.2, inv_one, one_mul, mul_one]
  have b3 : ∀ e : E, (π' ((Θ.trans (MulAut.conj ((f v : E')⁻¹))) e) : padicAbsGaloisGroup p) = 1 * π e * 1⁻¹ := fun e => by
    rw [trans_conj_inv_apply, b6, inv_one, one_mul, mul_one]
  have b4 : ∀ d : π.ker, d ∈ G.D v ↔ (φ.trans (MulAut.conj (f v)⁻¹)) d ∈ G'.D (I.σ v) := fun d => by
    rw [b0]; exact h01 v d
  have b5 : ∀ b : FlagAtVertex G v, ∃ d ∈ G'.D (I.σ v), IsPadicPower₄ p (G'.y (as_tau I v b).1) (u : ℤ_[p])
      (d⁻¹ * (φ.trans (MulAut.conj (f v)⁻¹)) (G.y b.1) * d) := fun b => by
    rw [b0]
    obtain ⟨b, rfl⟩ := b
    refine (h02 b).imp fun d hd => ⟨hd.1, ?_⟩
    have := hd.2
    rwa [show (f (G.vx b) * d)⁻¹ * φ (G.y b) * (f (G.vx b) * d) =
      d⁻¹ * ((f (G.vx b))⁻¹ * φ (G.y b) * f (G.vx b)) * d by group] at this
  have k0 := mem_vertexStabiliser_iff_and_unit_relation hI hIs hS hp hH hG hN hH' hG' hN' hε hC hC' _ _ b1 b2 1 b3
    (fun e => by
      rw [trans_conj_inv_apply, hE]
      exact ⟨as_E1_sat ((b6 e).trans (hΘ.2 e).symm), as_E1_sat ((hΘ.2 e).trans (b6 e).symm)⟩) b4 (as_tau I v) _ b5
  have a0 := k0.1
  have a2 := k0.2.1
  refine k0.2.2.elim fun ψ k1 => k1.elim fun T k2 => ?_
  have c1 : ∀ γ : VertexStabiliser₂ G v, (C v).ConjugatesAction (C' (I.σ v)) T γ (as_res _ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' (I.σ v)) a0 γ) := fun γ =>
    k2.2.2.1 γ _ (as_res_val _ _ _ a0 γ)
  have c2 : ∀ d : G.D v, as_res _ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' (I.σ v)) a0 (inc G v d) =
      inc G' (I.σ v) (as_res _ (G.D v) (G'.D (I.σ v)) b4 d) :=
    fun d => Subtype.ext (by rw [as_res_val, as_inc_val, as_inc_val, as_res_val, b2])
  refine ⟨?_, fun γ => by rw [← trans_conj_inv_apply]; exact a0 γ, ψ, T, as_res _ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' (I.σ v)) a0,
    fun γ => by rw [as_res_val, trans_conj_inv_apply], k2.1, k2.2.1, c1, fun b => ⟨T, as_res _ (G.D v) (G'.D (I.σ v)) b4,
      ⟨k2.2.1, c1, c2⟩, k2.1, fun γ => by rw [as_res_val, trans_conj_inv_apply, b6], k2.2.2.2.1 b, ?_, ?_⟩,
    fun T1 a1 a3 => k2.2.2.2.2 T1 a1 fun d d' e => ?_⟩
  · unfold chG at a2
    rw [map_one, Units.val_one, mul_one, mul_comm] at a2
    exact Units.ext a2.symm
  · exact (((continuous_const.mul hφc).mul continuous_const).comp continuous_subtype_val).subtype_mk _
  · obtain ⟨d, hd, hb⟩ := b5 b
    have := compactSpace_vertexGroup hH' hG' (I.σ v)
    refine ⟨(⟨d, hd⟩ : G'.D (I.σ v))⁻¹, cyc_eq_of_padicPower_unit (u := u) (padicPow_in_vertexGroup hH' hG' ?_)⟩
    rw [inv_inv, Subgroup.coe_mul, Subgroup.coe_mul, as_res_val]
    exact hb
  · rw [show inc G' (I.σ v) d' = as_res _ (VertexStabiliser₂ G v) (VertexStabiliser₂ G' (I.σ v)) a0 (inc G v d) from
      Subtype.ext (by rw [as_res_val, as_inc_val, as_inc_val, e])]
    exact a3 _

theorem exists_graphIso_vertexData_compatible (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hF : TreeFunctorialityCommonUnit p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β)
    (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c) (hH' : IsCyclotomicSurfaceExtension p π' α' β') (hG' : G'.Good p (nl π'.ker) g') (hN' : Nodes π' (nl π'.ker) G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (hC' : HasCurveVertexStabilisers C' ε h')
    (Θ : E ≃* E') (hΘ : IsContinuousIsoOver π π' Θ) : ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G') (f : Fin (G.r + 1) → π'.ker),
    ∀ v : Fin (G.r + 1), isVertexDataIsomorphism C C' (fun v : Fin (G.r + 1) => u * h v) h' Θ I f v :=
  (exists_graphIso_of_markedIso hF hp hH hG hN hH' hG' hN' Θ hΘ).elim fun φ a => a.2.elim fun u c => c.elim fun I hI0 =>
    hI0.elim fun f h0 => ⟨u, I, f, vertexData_compatible_of_flag_powers hI hIs hS hp hH hG hN hH' hG' hN' hε hC hC' Θ
      (markedIso_mem_graphFixing_iff hF hp hH hG hN hH' hG' hN' Θ hΘ) hΘ u φ a.1 I f h0.1 h0.2⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup
