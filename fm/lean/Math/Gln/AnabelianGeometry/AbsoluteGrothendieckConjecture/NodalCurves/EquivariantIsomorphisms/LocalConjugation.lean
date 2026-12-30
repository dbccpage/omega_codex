import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.CurveTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

section
variable {F1 A1 J1 F2 A2 J2 F3 A3 J3 : Type} [Group F1] [Group A1] [Group F2] [Group A2] [Group F3] [Group A3]
  {C1 : Cv p F1 A1 J1} {C2 : Cv p F2 A2 J2} {C3 : Cv p F3 A3 J3}
  {T1 : Fx C1.π ≃+* Fx C2.π} {T2 : Fx C2.π ≃+* Fx C3.π}

theorem tower_over_trans {ψ1 : C1.M ≃+* C2.M} {ψ2 : C2.M ≃+* C3.M} {ψ : C1.M ≃+* C3.M} (a1 : C1.OverT C2 ψ1 T1)
    (a2 : C2.OverT C3 ψ2 T2) (a : ∀ z : C1.M, ψ z = ψ2 (ψ1 z)) : C1.OverT C3 ψ (T1.trans T2) := fun z => by
  rw [RingEquiv.trans_apply, a1, a2, a]

theorem tower_conj_trans {e1 : A1} {e2 : A2} {e3 : A3} (a1 : C1.ConjugatesAction C2 T1 e1 e2) (a2 : C2.ConjugatesAction C3 T2 e2 e3) :
    C1.ConjugatesAction C3 (T1.trans T2) e1 e3 := fun z => by
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, a1, a2]
end

theorem exists_lift_local_conj (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (hH' : Hyp p π' α' β' x') (hG' : G'.Good p x' g') (hN' : Nodes π' x' G'.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (hC' : HasCurveVertexStabilisers C' ε h') {δ : GraphFieldBijection C C'} (hq : δ.Eqv) (hk : π.ker ≤ E1 G)
    (T : ∀ v : Fin (G.r + 1), Fx (C v).π ≃+* Fx (C' (δ.I.σ v)).π) (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' (δ.I.σ v))
    (ho : ∀ v : Fin (G.r + 1), (C v).OverT (C' (δ.I.σ v)) (δ.ψ v) (T v))
    (hc : ∀ (v : Fin (G.r + 1)) (e : VertexStabiliser₂ G v), (C v).ConjugatesAction (C' (δ.I.σ v)) (T v) e (Θ v e))
    (Ψ : E1 G ≃* E1 G') (q : Fin (G.r + 1) → π'.ker) (hπ : ∀ e : E1 G, π' (Ψ e) = π e)
    (hΨ : ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v) (e : E1 G), (e : E) = γ → (Ψ e : E') = q v * Θ v γ * (q v : E')⁻¹)
    (s : E) (v : Fin (G.r + 1)) : ∃ y : E', π' y = π s ∧ ∀ γ γ1 : E1 G, (γ : E) ∈ VertexStabiliser₂ G v →
      (γ1 : E) = s * γ * s⁻¹ → (Ψ γ1 : E') = y * Ψ γ * y⁻¹ := by
  refine (exists_curve_transport hI hIs hS hp hH hG hN hε hC s v).elim fun a c => c.elim fun w c => c.elim fun A c0 => ?_
  have m := movesVertexCurveData_of_moves hI hIs hS hp hH hG hN hε hC c0.2
  refine (hq a v w A c0.2).elim fun e' c => c.elim fun A' c1 => ?_
  have m' := movesVertexCurveData_of_moves hI hIs hS hp hH' hG' hN' hε hC' c1.2.1
  refine m.2.1.elim fun TA tA => m'.2.1.elim fun TB tB => ?_
  have o1 : (C v).OverT (C' (δ.I.σ w)) (A.trans (δ.ψ w)) (TA.trans (T w)) :=
    tower_over_trans tA.1 (ho w) fun z => RingEquiv.trans_apply _ _ z
  have o2 : (C v).OverT (C' (δ.I.σ w)) (A.trans (δ.ψ w)) ((T v).trans TB) :=
    tower_over_trans (ho v) tB.1 fun z => (RingEquiv.trans_apply _ _ z).trans (c1.2.2 z)
  refine (as_gal (hC' _) o2 o1).elim fun c hc1 => ?_
  have q1 : π' c = 1 := Subtype.ext hc1.1
  have q2 : π' (q v) = 1 := (q v).2
  have q3 : π' (q w) = 1 := (q w).2
  have q4 : s * a⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, c0.1, mul_inv_cancel]
  have q5 : π' (Ψ ⟨_, hk q4⟩) = 1 := (hπ _).trans q4
  refine ⟨Ψ ⟨_, hk q4⟩ * (q w * c * e' * (q v : E')⁻¹), ?_, fun γ γ1 hγ h1 => ?_⟩
  · simp only [map_mul, map_inv, q1, q2, q3, q5, c1.1, c0.1, one_mul, inv_one, mul_one]
  · have n1 := (m.1 γ).1 hγ
    have n2 := (m'.1 _).1 (Θ v ⟨γ, hγ⟩).2
    have e1 := congrArg Subtype.val (hc1.2 ⟨γ, hγ⟩ (Θ w ⟨_, n1⟩) ⟨_, n2⟩
      (tower_conj_trans (tA.2 ⟨γ, hγ⟩ ⟨_, n1⟩ rfl) (hc w _)) (tower_conj_trans (hc v _) (tB.2 _ ⟨_, n2⟩ rfl)))
    change _ = (c : E') * (e' * Θ v ⟨γ, hγ⟩ * e'⁻¹) * (c : E')⁻¹ at e1
    have e2 : γ1 = ⟨_, hk q4⟩ * ⟨_, n1.1⟩ * ⟨_, hk q4⟩⁻¹ := Subtype.ext (by
      rw [h1]
      change _ = s * a⁻¹ * (a * γ * a⁻¹) * (s * a⁻¹)⁻¹
      group)
    rw [e2, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      hΨ w ⟨_, n1⟩ ⟨_, n1.1⟩ rfl, hΨ v ⟨γ, hγ⟩ γ rfl, e1]
    group

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
