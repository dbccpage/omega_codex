import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.LocalIsomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.LocalTransport

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g k : ℕ} {α β : Fin g → (⊤ : Subgroup π.ker)}
  {G : CuspidalGraphOfGroups π.ker k 0} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

theorem exists_unique_vertex_field_equiv (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β)
    (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (a : E) {v w : Fin (G.r + 1)}
    (hD : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal a d ∈ G.D w) (τ : FlagAtVertex G v ≃ FlagAtVertex G w)
    (hy : ∀ b : FlagAtVertex G v, ∃ d ∈ G.D w, IsPadicPower₄ p (G.y (τ b).1) (chE π a) (d⁻¹ * MulAut.conjNormal a (G.y b.1) * d)) :
    h w = h v ∧ ∃ A : (C v).M ≃+* (C w).M, ac_Mu C a v w A ∧
      (∀ (b : FlagAtVertex G v) (z : (C v).M), z ∈ ((C v).b b).1 ↔ A z ∈ ((C w).b (τ b)).1) ∧
      ∀ B : (C v).M ≃+* (C w).M, CarriesVertexGroupInducing C a v w B → B = A := by
  have hn := (hS hp Γ E π g α β k G hH hG hN).2.2.2.1
  have b1 : Continuous (MulAut.conj a : E ≃* E) := (continuous_const.mul continuous_id).mul continuous_const
  have b2 : ∀ y : π.ker, (((MulAut.conjNormal a : MulAut π.ker) y : π.ker) : E) = (MulAut.conj a : E ≃* E) y :=
    fun y => by rw [MulAut.conjNormal_apply, MulAut.conj_apply]
  have b3 : ∀ e : E, (π ((MulAut.conj a : E ≃* E) e) : padicAbsGaloisGroup p) = (π a : padicAbsGaloisGroup p) * π e * (π a : padicAbsGaloisGroup p)⁻¹ :=
    fun e => by rw [MulAut.conj_apply, map_mul, map_mul, map_inv]; rfl
  have b4 : ∀ e : E, e ∈ E1 G ↔ (MulAut.conj a : E ≃* E) e ∈ E1 G := fun e =>
    ⟨fun he => hn.conj_mem e he a, fun he => by simpa [mul_assoc] using hn.conj_mem _ he a⁻¹⟩
  have key := mem_vertexStabiliser_iff_and_unit_relation hI hIs hS hp hH hG hN hH hG hN hε hC hC (MulAut.conj a) (MulAut.conjNormal a) b1 b2 (π a) b3 b4
    hD τ (chE π a) hy
  have a2 := key.2.1
  refine key.2.2.elim fun ψ k1 => k1.elim fun T k2 => ?_
  have a7 : (h v : ℤ_[p]) * (padicCyclotomicChar (π a : padicAbsGaloisGroup p) : ℤ_[p]ˣ) = h w * (padicCyclotomicChar (π a : padicAbsGaloisGroup p) : ℤ_[p]ˣ) := by
    unfold chE chG at a2; exact a2
  refine ⟨Units.ext (mul_right_cancel₀ (Units.ne_zero _) a7).symm, ψ, ⟨hD, k2.1, T, k2.2.1,
    fun γ γ' h5 => k2.2.2.1 γ γ' (by rw [MulAut.conj_apply, h5])⟩, k2.2.2.2.1, fun B hB => ?_⟩
  refine hB.2.elim fun T1 c => ?_
  have e := k2.2.2.2.2 T1 c.1 fun d d' h5 => c.2.2 d d' (by rw [h5, MulAut.conj_apply])
  exact ac_g_eq (e ▸ c.2.1) k2.2.1

theorem ac_loc (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsCyclotomicSurfaceExtension p π α β) (hG : G.Good p (nl π.ker) g) (hN : Nodes π (nl π.ker) G.c)
    (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) {a : E} {v w : Fin (G.r + 1)} {A : (C v).M ≃+* (C w).M}
    (H : ac_Mu C a v w A) {b : FlagAtVertex G v} {b' : FlagAtVertex G w}
    (hb : ∀ z : (C v).M, z ∈ ((C v).b b).1 ↔ A z ∈ ((C w).b b').1)
    (hc : ∀ d : π.ker, d ∈ Cyc (G.y b.1) ↔ MulAut.conjNormal a d ∈ Cyc (G.y b'.1))
    {s : (C v).M} (hs : (C v).Par b s) {O : ValuationSubring (Fx (C v).π)}
    (hO : (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O) {κ : VertexStabiliser₂ G v → ℤ_[p]} (hκ : (C v).Kap ε O s κ) :
    (C w).Par b' (A s) ∧ ∃ (O' : ValuationSubring (Fx (C w).π)) (κ' : VertexStabiliser₂ G w → ℤ_[p]),
      (C w).IsPlaceWithCyclicStabiliser (inc G w) b' (yAt G w b') O' ∧ (C w).Kap ε O' (A s) κ' ∧ ∀ γ' : VertexStabiliser₂ G w, ∃ γ : VertexStabiliser₂ G v,
        (γ : E) = a⁻¹ * γ' * a ∧ κ' γ' = chE π a * κ γ := by
  have hn := (hS hp Γ E π g α β k G hH hG hN).2.2.2.1
  have hEv : ∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (MulAut.conj a : E ≃* E) γ ∈ VertexStabiliser₂ G w := ac_NE a hn H.1
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G w, ∀ γ : VertexStabiliser₂ G v, (Θ γ : E) = a * γ * a⁻¹ :=
    ⟨as_res _ _ _ hEv, fun γ => (as_res_val _ _ _ hEv γ).trans (MulAut.conj_apply _ _)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : G.D v ≃* G.D w, ∀ d : G.D v, (φ d : π.ker) = MulAut.conjNormal a (d : π.ker) :=
    ⟨as_res _ _ _ H.1, as_res_val _ _ _ H.1⟩
  have h3 : ∀ d : G.D v, Θ (inc G v d) = inc G w (φ d) := fun d => Subtype.ext (by
    rw [hΘ, ac_inc, ac_inc, hφ, MulAut.conjNormal_apply])
  have hw : ∀ d : G.D v, d ∈ Cyc (yAt G v b) ↔ φ d ∈ Cyc (yAt G w b') := fun d => by
    rw [as_cyc_D hH hG, as_cyc_D hH hG, hφ, hc]
  have h4 : ∀ γ' : VertexStabiliser₂ G w, (Θ.symm γ' : E) = a⁻¹ * γ' * a := fun γ' => by
    have e := hΘ (Θ.symm γ')
    rw [MulEquiv.apply_symm_apply] at e
    rw [e]
    group
  refine H.2.2.elim fun T hT => ?_
  have hL : towerIsoInducesGroupIsos (C v) (C w) (inc G v) (inc G w) A T Θ φ := ⟨hT.1, fun γ => hT.2 γ _ (hΘ γ), h3⟩
  exact ⟨as_par (hC v) (hC w) hL hb hs, (ac_tr hε H.2.1 hL hb hw hO).elim fun O' q =>
    ⟨O', _, q.1, q.2 s κ hκ, fun γ' => ⟨_, h4 γ', rfl⟩⟩⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup
