import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.PuncturedCurveTower.FullTower

namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_marked_group_punctured_curve (hp : p ≠ 2) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (n0 : ℕ) (S0 : Finset (Place (Qb p) M)) (B : Finset (AlgebraicClosure M)) (G2 : Subgroup (padicAbsGaloisGroup p)) (hG2 : IsOpen (G2 : Set (padicAbsGaloisGroup p))) :
    ∃ (Y : Ctx p) (A : Arith Y) (c0 : Fin Y.n) (b : Fin Y.n → Place (Qb p) M) (S : Finset (Place (Qb p) M))
      (π : GaM M →* Y.F) (ε : ℕ → Qb p) (s : A.G1 →* RingAut (AlgebraicClosure M)),
      AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p Y.ρ (Y.x c0) ∧ n0 ≤ Y.n ∧ Y.g = gen (Qb p) M ∧ IsCurve1 p A.ρ1 Y.x Y.g ∧ Grp p S π ∧
      Eps p ε ∧ IsCuspGeneratorFamily p ε S π b Y.x ∧ Sec p M s ∧ IsConjugationAction₂ p s π A.ρ1 ∧ S0 ⊆ S ∧ A.G1 ≤ G2 ∧ ∀ σ : A.G1, ∀ z ∈ B, s σ z = z := by
  classical
  have h := ProPCurveIsomorphisms.isomorphism_hypotheses_hold p
  have := infinite_places (k := Qb p) (F := M)
  let n := S0.card + n0 + 3
  let c0 : Fin n := ⟨0, by omega⟩
  obtain ⟨S, hS0, hc⟩ := Infinite.exists_superset_card_eq S0 n (by omega)
  let b : Fin n → Place (Qb p) M := fun c => (S.equivFinOfCardEq hc).symm c
  have hb : Function.Injective b := Subtype.val_injective.comp (S.equivFinOfCardEq hc).symm.injective
  have hS : ∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V := fun V =>
    ⟨fun h => ⟨S.equivFinOfCardEq hc ⟨V, h⟩, by simp [b]⟩, fun ⟨c, e⟩ => e ▸ ((S.equivFinOfCardEq hc).symm c).2⟩
  obtain ⟨⟨ε, hε⟩, ⟨F, _, _, _, _, _, _, π, hπ⟩, h3⟩ := h.grp (Qb p) M (AlgebraicClosure M) S
  obtain ⟨hP, h4⟩ := h3 F π hπ
  choose O hO using fun c : Fin n => (h.pow (Qb p) M (AlgebraicClosure M) ε (b c) hε).1
  choose γ hγ using fun c : Fin n => h4 ε hε (b c) (O c) (hO c)
  obtain ⟨G1, s, hG1, hle, hs, hf, hfB, hsO⟩ := h.sec M (AlgebraicClosure M) S B (b c0) (O c0) G2 (hO c0) hG2
  obtain ⟨H0, ρ1, ρ, ha, hj⟩ := h.rho M (AlgebraicClosure M) F π S G1 s hG1 hπ hs hf
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hsemi : ∀ (σ : G1) (c : Qb p), a σ (algebraMap (Qb p) M c) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c) :=
    fun σ c => hi (by rw [← hsa, hs.1])
  have hfx : ∀ (σ : G1) (c : Fin n) (z : M), z ∈ (b c).1 ↔ a σ z ∈ (b c).1 :=
    fun σ c z => hf (b c) ((hS _).2 ⟨c, rfl⟩) σ z _ (hsa σ z)
  have hX : IsCurve1 p ρ1 (fun c => π (γ c)) (gen (Qb p) M) := by
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, π, a, ε, rfl, hb, hS,
      hπ.1, hπ.2.1, fun δ => (hπ.2.2 δ).trans (fixesMaxProPUnramifiedOutside_iff₂ S δ).symm, fun z => ?_,
      fun σ => ⟨hsemi σ, hfx σ, s σ, hsa σ, hj σ⟩, hε,
      fun c => ⟨O c, γ c, (hγ c).1.1, (hγ c).1.2, IsConj.refl _, (hγ c).2⟩⟩
    obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap M (AlgebraicClosure M) z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, h σ hσ])⟩
  obtain ⟨α, β, y, hy, hc0, hM, hE, hH, hW, hX'⟩ := h.conv hp G1 H0 F ρ1 ρ _ n _ c0 (by omega) ha hX
  have hA : AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p ρ (y c0) := by
    rw [hc0]
    obtain ⟨e, he1, he2⟩ := h.zp F (π (γ c0)) hP
    refine ⟨e, he1, he2, fun τ => ?_⟩
    let σ : G1 := ⟨((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (ha.2.2.1 τ).1 τ.2⟩
    obtain ⟨γ', hγ'⟩ := as_conj (M := M) (s σ) (fun z => ⟨(a σ).symm z, by rw [hsa]; simp⟩) (γ c0)
    obtain ⟨t, ht, ht1⟩ := h.mk' M (AlgebraicClosure M) F π ε (b c0) (O c0) (γ c0) γ' σ (a σ) (s σ) e hP hπ.1 hε
      (hγ c0) (hsemi σ) (hfx σ c0) (hsa σ) hγ' he1 he2
    rw [ht1 (hsO σ), one_mul, inv_one, mul_one] at ht
    rw [← ha.2.2.2 τ σ rfl, ← hj σ _ _ hγ', ht]
    rfl
  exact ⟨_, ProPCurveIsomorphisms.ProPIsomorphismAssembly.cuspSectionArithAction h.w.w.ex hM hW hA hE hH, c0, b, S, π, ε, s, hA, (show n0 ≤ n by omega), rfl, hX', hπ, hε,
    ⟨hb, hS, fun c => ⟨γ c, ⟨O c, hγ c⟩, hy c⟩⟩, hs, hj, hS0, hle, hfB⟩

end
end ProPGrothendieck
