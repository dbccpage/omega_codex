import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GaloisAction.ActionOnFlagGroups

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (towerIsoInducesGroupIsos as_lt tower_semilinear_of_semilinear_of_over as_cyc_iff as_tau as_res as_res_val as_flip ac_Mu conjNormal_coe_ker_apply₂ ac_inc ac_D_mul ac_pi_mul ac_mu_mv ac_NE cj_trans_of_conj ac_g_eq)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem exists_unique_vertex_field_iso (hIs : ExtensionIsoFromTowers p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x)
    (hG : Nod p π x g G) (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (a : E) {v w : Fin (G.r + 1)}
    (hD : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal a d ∈ G.D w) (τ : FlagAtVertex G v ≃ FlagAtVertex G w)
    (hy : ∀ b : FlagAtVertex G v, ∃ d ∈ G.D w, PwA (G.y (τ b).1) (chF π a) (d⁻¹ * MulAut.conjNormal a (G.y b.1) * d)) :
    h w = h v ∧ ∃ A : (C v).M ≃+* (C w).M, ac_Mu C a v w A ∧
      (∀ (b : FlagAtVertex G v) (z : (C v).M), z ∈ ((C v).b b).1 ↔ A z ∈ ((C w).b (τ b)).1) ∧
      ∀ B : (C v).M ≃+* (C w).M, CarriesVertexGroupInducing C a v w B → B = A := by
  have hn := (hS hp Γ E π g n α β x k G (hyperbolic_isAffineMarkedExtension hH) hG).2.2.2.2.1
  have b1 : Continuous (MulAut.conj a : E ≃* E) := (continuous_const.mul continuous_id).mul continuous_const
  have b2 : ∀ y : π.ker, (((MulAut.conjNormal a : MulAut π.ker) y : π.ker) : E) = (MulAut.conj a : E ≃* E) y :=
    fun y => by rw [MulAut.conjNormal_apply, MulAut.conj_apply]
  have b3 : ∀ e : E, (π ((MulAut.conj a : E ≃* E) e) : padicAbsGaloisGroup p) = (π a : padicAbsGaloisGroup p) * π e * (π a : padicAbsGaloisGroup p)⁻¹ :=
    fun e => by rw [MulAut.conj_apply, map_mul, map_mul, map_inv]; rfl
  have b4 : ∀ e : E, e ∈ E1 G ↔ (MulAut.conj a : E ≃* E) e ∈ E1 G := fun e =>
    ⟨fun he => hn.conj_mem e he a, fun he => by simpa [mul_assoc] using hn.conj_mem _ he a⁻¹⟩
  have key := vertex_stabilizer_map_and_exponent hIs hS hp hH hG hH hG hε hC hC (MulAut.conj a) (MulAut.conjNormal a) b1 b2 (π a) b3 b4
    hD τ (chF π a) hy
  have a2 := key.2.1
  refine key.2.2.elim fun ψ k1 => k1.elim fun T k2 => ?_
  have a7 : (h v : ProfiniteInt₂) * profiniteCyclotomicUnit (π a : padicAbsGaloisGroup p) = h w * profiniteCyclotomicUnit (π a : padicAbsGaloisGroup p) := a2
  refine ⟨Units.ext ((Units.mul_left_inj _).1 a7).symm, ψ, ⟨hD, k2.1, T, k2.2.1,
    fun γ γ' h5 => k2.2.2.1 γ γ' (by rw [MulAut.conj_apply, h5])⟩, k2.2.2.2.1, fun B hB => ?_⟩
  refine hB.2.elim fun T1 c => ?_
  have e := k2.2.2.2.2 T1 c.1 fun d d' h5 => c.2.2 d d' (by rw [h5, MulAut.conj_apply])
  exact ac_g_eq (e ▸ c.2.1) k2.2.1

theorem ad_loc (hS : Stab_Cut p) (hp : p ≠ 2) (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hG : Nod p π x g G)
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) {a : E} {v w : Fin (G.r + 1)} {A : (C v).M ≃+* (C w).M}
    (H : ac_Mu C a v w A) {b : FlagAtVertex G v} {b' : FlagAtVertex G w}
    (hb : ∀ z : (C v).M, z ∈ ((C v).b b).1 ↔ A z ∈ ((C w).b b').1)
    (hc : ∀ d : π.ker, d ∈ Cyc (G.y b.1) ↔ MulAut.conjNormal a d ∈ Cyc (G.y b'.1))
    {s : (C v).M} (hs : (C v).Par b s) {O : ValuationSubring (Fx (C v).π)}
    (hO : (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O) {κ : VertexStabiliser₂ G v → ProfiniteInt₂} (hκ : IsKummerCocycleAt (C v) ε O s κ) :
    (C w).Par b' (A s) ∧ ∃ (O' : ValuationSubring (Fx (C w).π)) (κ' : VertexStabiliser₂ G w → ProfiniteInt₂),
      (C w).IsPlaceWithCyclicStabiliser (inc G w) b' (yAt G w b') O' ∧ IsKummerCocycleAt (C w) ε O' (A s) κ' ∧ ∀ γ' : VertexStabiliser₂ G w, ∃ γ : VertexStabiliser₂ G v,
        (γ : E) = a⁻¹ * γ' * a ∧ κ' γ' = chF π a * κ γ := by
  have hn := (hS hp Γ E π g n α β x k G (hyperbolic_isAffineMarkedExtension hH) hG).2.2.2.2.1
  have hEv : ∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (MulAut.conj a : E ≃* E) γ ∈ VertexStabiliser₂ G w := ac_NE a hn H.1
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G w, ∀ γ : VertexStabiliser₂ G v, (Θ γ : E) = a * γ * a⁻¹ :=
    ⟨as_res _ _ _ hEv, fun γ => (as_res_val _ _ _ hEv γ).trans (MulAut.conj_apply _ _)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : G.D v ≃* G.D w, ∀ d : G.D v, (φ d : π.ker) = MulAut.conjNormal a (d : π.ker) :=
    ⟨as_res _ _ _ H.1, as_res_val _ _ _ H.1⟩
  have h3 : ∀ d : G.D v, Θ (inc G v d) = inc G w (φ d) := fun d => Subtype.ext (by
    rw [hΘ, ac_inc, ac_inc, hφ, MulAut.conjNormal_apply])
  have hw : ∀ d : G.D v, d ∈ Cyc (yAt G v b) ↔ φ d ∈ Cyc (yAt G w b') := fun d => by
    rw [mem_procyclic_flagAtVertex_iff hH hG, mem_procyclic_flagAtVertex_iff hH hG, hφ, hc]
  have h4 : ∀ γ' : VertexStabiliser₂ G w, (Θ.symm γ' : E) = a⁻¹ * γ' * a := fun γ' => by
    have e := hΘ (Θ.symm γ')
    rw [MulEquiv.apply_symm_apply] at e
    rw [e]
    group
  refine H.2.2.elim fun T hT => ?_
  have hL : towerIsoInducesGroupIsos (C v) (C w) (inc G v) (inc G w) A T Θ φ := ⟨hT.1, fun γ => hT.2 γ _ (hΘ γ), h3⟩
  exact ⟨fixed_parameter_map (hC v) (hC w) hL hb hs, (ad_tr hε H.2.1 hL hb hw hO).elim fun O' q =>
    ⟨O', _, q.1, q.2 s κ hκ, fun γ' => ⟨_, h4 γ', rfl⟩⟩⟩

theorem ad_dat (hIs : ExtensionIsoFromTowers p) (hS : Stab_Cut p) (hp : p ≠ 2)
    (hH : MarkedSurfaceExtensionHypotheses p π α β x) (hG : Nod p π x g G) (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (s : Γ) :
    ∃ (I : CuspidalGraphOfGroups.Iso G G) (a : Fin (G.r + 1) → E),
      (∀ e : E, π e = s → PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) (chF π e) I) ∧ Legs I ∧
      (∀ v : Fin (G.r + 1), π (a v) = s) ∧
      (∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v), ∃ d ∈ G.D (I.σ v),
        PwA (G.y (as_tau I v b).1) (chF π (a v)) (d⁻¹ * MulAut.conjNormal (a v) (G.y b.1) * d)) ∧
      ∀ v : Fin (G.r + 1), h (I.σ v) = h v ∧ ∃ A : (C v).M ≃+* (C (I.σ v)).M, ac_Mu C (a v) v (I.σ v) A ∧
        (∀ (b : FlagAtVertex G v) (z : (C v).M), z ∈ ((C v).b b).1 ↔ A z ∈ ((C (I.σ v)).b (as_tau I v b)).1) ∧
        ∀ B : (C v).M ≃+* (C (I.σ v)).M, CarriesVertexGroupInducing C (a v) v (I.σ v) B → B = A := by
  refine (hH.2.2.1 s).elim fun e0 he0 => ?_
  refine ((hS hp Γ E π g n α β x k G (hyperbolic_isAffineMarkedExtension hH) hG).2.2.1 e0).elim fun I hI0 => ?_
  refine hI0.2.1.elim fun f h0 => ?_
  have e2 : ∀ c z : π.ker, (MulAut.conjNormal (((c⁻¹ : π.ker) : E) * e0) : MulAut π.ker) z =
      c⁻¹ * (MulAut.conjNormal e0 : MulAut π.ker) z * c := fun c z => by
    rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, inv_inv]
  have hy : ∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v), ∃ d ∈ G.D (I.σ v), PwA (G.y (as_tau I v b).1)
      (chF π ((((f v)⁻¹ : π.ker) : E) * e0))
      (d⁻¹ * MulAut.conjNormal ((((f v)⁻¹ : π.ker) : E) * e0) (G.y b.1) * d) := fun v b => by
    obtain ⟨b, rfl⟩ := b
    refine (h0.2 b).imp fun d hd => ⟨hd.1, ?_⟩
    have e1 : chF π ((((f (G.vx b))⁻¹ : π.ker) : E) * e0) = chF π e0 := by unfold chF; rw [ac_pi_mul]
    have := hd.2
    rw [mul_inv_rev, mul_assoc d⁻¹, ← mul_assoc _ (f (G.vx b)) d, mul_assoc d⁻¹] at this
    rw [e1, e2]
    exact this
  refine ⟨I, fun v => (((f v)⁻¹ : π.ker) : E) * e0, fun e he => ad_nat (he.trans he0.symm) hI0.2.1, hI0.1,
    fun v => (ac_pi_mul _ _).trans he0, hy, fun v => ?_⟩
  exact exists_unique_vertex_field_iso hIs hS hp hH hG hε hC _ (fun d => (h0.1 v d).trans (by rw [e2])) (as_tau I v) (hy v)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
