import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisActionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.LocalIsomorphismsConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleVertexEdges

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

def movesVertexCurveData (C : Cvs G) (e : E) (v w : Fin (G.r + 1)) (A : (C v).M ≃+* (C w).M) : Prop :=
  (∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ e * γ * e⁻¹ ∈ VertexStabiliser₂ G w) ∧ (∃ T : Fx (C v).π ≃+* Fx (C w).π, (C v).OverT (C w) A T ∧
    ∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = e * γ * e⁻¹ → (C v).ConjugatesAction (C w) T γ γ') ∧
  ∀ b : FlagAtVertex G v, ∃ b' : FlagAtVertex G w, as_C G e b.1 b'.1 ∧ ∀ z : (C v).M, z ∈ ((C v).b b).1 ↔ A z ∈ ((C w).b b').1

theorem tower_transport_existsUnique (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x)
    (hG : G.Good p x g) (hN : Nodes π x G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) {e : E} {v w : Fin (G.r + 1)}
    (hD : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) :
    (∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ e * γ * e⁻¹ ∈ VertexStabiliser₂ G w) ∧
    ∃ (ψ : (C v).M ≃+* (C w).M) (T : Fx (C v).π ≃+* Fx (C w).π), ProPCurveIsomorphisms.Semi p (π e) ψ ∧ (C v).OverT (C w) ψ T ∧
      (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = e * γ * e⁻¹ → (C v).ConjugatesAction (C w) T γ γ') ∧
      (∀ b : FlagAtVertex G v, ∃ b' : FlagAtVertex G w, as_C G e b.1 b'.1 ∧ ∀ z : (C v).M, z ∈ ((C v).b b).1 ↔ ψ z ∈ ((C w).b b').1) ∧
      ∀ T1 : Fx (C v).π ≃+* Fx (C w).π, (C v).SemiT (C w) (π e) T1 → (∀ (d : G.D v) (d' : G.D w),
        ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T1 (inc G v d) (inc G w d')) → T1 = T := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have hs := hS hp Γ E π g n α β x k G hH hG hN
  have hR := hs.1
  have hn := hs.2.2.2.1
  refine (hs.2.1 e).elim fun I hI0 => ?_
  have hc := as_C_nat (u := padicCyclotomicChar (π e : padicAbsGaloisGroup p)) hI0.2.1
  refine hI0.2.1.elim fun f h0 => ?_
  have h1 := h0.1
  have h2 := h0.2
  clear hs h0 hI0
  have hvf := hR.1 w (I.σ v) (f v) fun d hd => by
    obtain ⟨a, rfl⟩ := (MulAut.conjNormal e : MulAut π.ker).surjective d
    exact (h1 v a).1 ((hD a).2 hd)
  have hv := hvf.1
  have hf := hvf.2
  clear hvf
  subst hv
  have b1 : Continuous (MulAut.conj e : E ≃* E) := (continuous_const.mul continuous_id).mul continuous_const
  have b2 : ∀ y : π.ker, (((MulAut.conjNormal e : MulAut π.ker) y : π.ker) : E) = (MulAut.conj e : E ≃* E) y :=
    fun y => by rw [MulAut.conjNormal_apply, MulAut.conj_apply]
  have b3 : ∀ a : E, (π ((MulAut.conj e : E ≃* E) a) : padicAbsGaloisGroup p) = (π e : padicAbsGaloisGroup p) * π a * (π e : padicAbsGaloisGroup p)⁻¹ :=
    fun a => by rw [MulAut.conj_apply, map_mul, map_mul, map_inv]; rfl
  have b4 : ∀ a : E, a ∈ E1 G ↔ (MulAut.conj e : E ≃* E) a ∈ E1 G := fun a =>
    ⟨fun ha => hn.conj_mem a ha e, fun ha => by simpa [mul_assoc] using hn.conj_mem _ ha e⁻¹⟩
  have b5 : ∀ b : FlagAtVertex G v, ∃ d ∈ G.D (I.σ v), IsPadicPower₄ p (G.y (as_tau I v b).1) (chE π e)
      (d⁻¹ * (MulAut.conjNormal e : MulAut π.ker) (G.y b.1) * d) := fun b => by
    obtain ⟨b, rfl⟩ := b
    obtain ⟨d, hd, hb⟩ := h2 b
    exact ⟨_, mul_mem hf hd, hb⟩
  have key := vertex_stabiliser_iff_and_exponent_eq hI hIs hS hp hH hG hN hH hG hN hε hC hC (MulAut.conj e) (MulAut.conjNormal e) b1 b2 (π e) b3 b4
    hD (as_tau I v) (chE π e) b5
  refine ⟨fun γ => by rw [← MulAut.conj_apply]; exact key.1 γ, key.2.2.elim fun ψ k1 => k1.elim fun T k2 => ?_⟩
  have a3 := k2.1
  have a4 := k2.2.1
  have a5 := k2.2.2.1
  have a7 := k2.2.2.2.1
  have a6 := k2.2.2.2.2
  exact ⟨ψ, T, a3, a4, fun γ γ' h5 => a5 γ γ' (by rw [MulAut.conj_apply, h5]),
    fun b => ⟨as_tau I v b, hc b.1, a7 b⟩,
    fun T1 c1 c2 => a6 T1 c1 fun d d' h5 => c2 d d' (by rw [h5, MulAut.conj_apply])⟩

theorem exists_unique_curve_transport (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x)
    (hG : G.Good p x g) (hN : Nodes π x G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) {e : E} {v w : Fin (G.r + 1)}
    (hD : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) :
    ∃ A : (C v).M ≃+* (C w).M, CarriesVertexGroupInducing C e v w A ∧ movesVertexCurveData C e v w A ∧ ∀ B : (C v).M ≃+* (C w).M, CarriesVertexGroupInducing C e v w B → B = A := by
  have key := tower_transport_existsUnique hI hIs hS hp hH hG hN hε hC hD
  refine key.2.elim fun ψ k1 => k1.elim fun T k2 => ?_
  refine ⟨ψ, ⟨hD, T, tower_semilinear_of_semilinear_of_over k2.1 k2.2.1, k2.2.1, fun d d' h5 => k2.2.2.1 _ _ (by rw [as_inc_val, as_inc_val, h5])⟩,
    ⟨key.1, ⟨T, k2.2.1, k2.2.2.1⟩, k2.2.2.2.1⟩, fun B hB => ?_⟩
  refine hB.2.elim fun T1 c => RingEquiv.ext fun z => ?_
  have e1 : T1 = T := k2.2.2.2.2 T1 c.1 c.2.2
  apply (algebraMap (C w).M (Fx (C w).π)).injective
  exact (c.2.1 z).symm.trans (e1 ▸ k2.2.1 z)

theorem movesVertexCurveData_of_moves (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x)
    (hG : G.Good p x g) (hN : Nodes π x G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) {e : E} {v w : Fin (G.r + 1)}
    {A : (C v).M ≃+* (C w).M} (hA : CarriesVertexGroupInducing C e v w A) : movesVertexCurveData C e v w A :=
  (exists_unique_curve_transport hI hIs hS hp hH hG hN hε hC hA.1).elim fun _ a => a.2.2 A hA ▸ a.2.1

theorem exists_flag_image (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    (e : E) (b : GraphFlag k n) : ∃ b' : GraphFlag k n, as_C G e b b' := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  exact ((hS hp Γ E π g n α β x k G hH hG hN).2.1 e).elim fun I hI0 =>
    ⟨_, as_C_nat (u := padicCyclotomicChar (π e : padicAbsGaloisGroup p)) hI0.2.1 b⟩

theorem exists_curve_transport (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x)
    (hG : G.Good p x g) (hN : Nodes π x G.c) (hε : CurveSurfaceGroup.Eps p ε) (hC : HasCurveVertexStabilisers C ε h) (e : E) (v : Fin (G.r + 1)) :
    ∃ (a : E) (w : Fin (G.r + 1)) (A : (C v).M ≃+* (C w).M), π a = π e ∧ CarriesVertexGroupInducing C a v w A := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨b, rfl⟩ := Fn.fn_flag_at hG.2.2.1 hH.2.2.2.2.1.1 v
  obtain ⟨b', a, ha, h0⟩ := exists_flag_image hS hp hH hG hN e b
  exact (exists_unique_curve_transport hI hIs hS hp hH hG hN hε hC h0.1).elim fun A hA => ⟨a, _, A, ha, hA.1⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
