import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisAction.ThicknessClass
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisAction.FlagGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisAction.Vertices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GaloisActionStatement

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

theorem ac_act (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hT : EdgeThicknessClass p) (hp : p ≠ 2)
    (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (s : Γ) :
    ∃ (I : CuspidalGraphOfGroups.Iso G G) (A : ∀ v : Fin (G.r + 1), (C v).M ≃+* (C (I.σ v)).M),
      (∀ e : E, π e = s → G.NatBy p G (MulAut.conjNormal e) (chE π e) I) ∧ Legs I ∧
      (∀ v : Fin (G.r + 1), h (I.σ v) = h v ∧ (∃ e : E, π e = s ∧ CarriesVertexGroupInducing C e v (I.σ v) (A v)) ∧
        (∀ (e : E) (w : Fin (G.r + 1)) (B : (C v).M ≃+* (C w).M), π e = s → CarriesVertexGroupInducing C e v w B → w = I.σ v ∧ HEq B (A v)) ∧
        ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G (I.σ v)), b'.1 = I.τ b.1 → ∀ z : (C v).M,
          z ∈ ((C v).b b).1 ↔ A v z ∈ ((C (I.σ v)).b b').1) ∧
      ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G (I.σ v))
        (b2' : FlagAtVertex G (I.σ w)) (t' : π.ker) (s1 : (C v).M) (s2 : (C w).M) (θ θ' : E → ℤ_[p]),
        Edge G b1.1 b2.1 t → Edge G b1'.1 b2'.1 t' → b1'.1 = I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
        IsThicknessCharacter C ε h b1 b2 t s1 s2 θ → IsThicknessCharacter C ε h b1' b2' t' (A v s1) (A w s2) θ' →
        ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G b1'.1, π γ' = s * π γ * s⁻¹ →
          θ' γ' - chG p s * θ γ = (chE π γ - 1) * m := by
  refine (ac_dat hI hIs hS hp hH hG hN hε hC s).elim fun I q => q.elim fun a q => ?_
  have S := hS hp Γ E π g α β k G hH hG hN
  have ha := q.2.2.1
  have hy := q.2.2.2.1
  have hh := fun v => (q.2.2.2.2 v).1
  have k2 := fun v => (q.2.2.2.2 v).2
  choose A hM hb hu using k2
  refine ⟨I, A, q.1, q.2.1, fun v => ⟨hh v, ⟨a v, ha v, ac_mu_mv (hM v)⟩, fun e w B he hB => ?_, fun b b' e => ?_⟩, ?_⟩
  · have q1 := vertex_eq_and_exists_mul_of_same_image S.1 (he.trans (ha v).symm) (hM v).1 hB.1
    have q2 := q1.1
    subst q2
    refine q1.2.elim fun c hc => ⟨rfl, heq_of_eq (hu v B ?_)⟩
    exact hc.2.symm ▸ ac_mv_mul hC hB hc.1
  · have e1 : b' = as_tau I v b := Subtype.ext e
    rw [e1]
    exact hb v b
  · intro v w b1 b2 t b1' b2' t' s1 s2 θ θ' hE hE' e p1 p2 hθ hθ'
    have e1 : b1' = as_tau I v b1 := Subtype.ext e
    have e2 : b2' = as_tau I w b2 := Subtype.ext (((as_flip hE').trans (congrArg MarkedGraphOfGroups.flip e)).trans
      ((I.hfl _).symm.trans (congrArg I.τ (as_flip hE).symm)))
    subst e1 e2
    refine (hy v b1).elim fun d1 r1 => (hy w b2).elim fun d2 r2 => ?_
    have c1 := mem_procyclic_iff_conjNormal_of_padicPow hH r1.2
    have c3 := mem_procyclic_iff_conjNormal_across_edge hH (S.2.2.2.2.2.2.2 _ _ _ hE).1 (S.2.2.2.2.2.2.2 _ _ _ hE').1 c1
    have e3 : π (((d1⁻¹ : π.ker) : E) * a v) = s := (ac_pi_mul _ _).trans (ha v)
    have e4 : π ((t' : E)⁻¹ * (((d1⁻¹ : π.ker) : E) * a v) * t) = π (((d2⁻¹ : π.ker) : E) * a w) := by
      rw [ac_pi_mul, map_mul, map_mul, map_inv, e3, ha, show π t = 1 from t.2, show π t' = 1 from t'.2, inv_one,
        one_mul, mul_one]
    refine (ac_same hH e4 (S.2.2.2.2.2.2.1 _).2.2.2.2.1 (mem_procyclic_iff_conjNormal_of_padicPow hH r2.2) c3).elim fun j hj => ?_
    have hjD : j ∈ G.D (I.σ w) := Subgroup.topologicalClosure_minimal _
      (Subgroup.zpowers_le.2 (yAt G _ (as_tau I w b2)).2) (hG.1.1 _).1 hj.1
    have M2 := ac_mu_mul hC (ac_mu_mul hC (hM w) (inv_mem r2.1)) hjD
    have R := ac_th hT hS hp hH hG hN hε hC hE hE' (ac_mu_mul hC (hM v) (inv_mem r1.1)) (hj.2.symm ▸ M2)
      (hb v b1) (hb w b2) c1 c3 (hh v) (hh w) p1 p2 hθ hθ'
    refine R.imp fun m hm γ hγ γ' hγ' e5 => ?_
    have e6 := hm γ hγ γ' hγ' (e3.symm ▸ e5)
    have e7 : chE π (((d1⁻¹ : π.ker) : E) * a v) = chG p s := by unfold chE chG; rw [e3]
    rwa [e7] at e6

theorem act_of (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (_hK : KummerCocycleProperties p) (hT : EdgeThicknessClass p) :
    ActionOnNodalDatum p := by
  intro hp Γ E _ _ _ _ _ _ π g α β k G ε C h hH hG hN hε hC s
  exact (ac_act hI hIs hS hT hp hH hG hN hε hC s).imp fun I q => q.imp fun A q => q.2.2

end
end AbsoluteGrothendieck.NodalSurfaceGroup
