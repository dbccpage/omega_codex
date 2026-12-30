import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.FiniteExtensionRestriction
import Mathlib.FieldTheory.Galois.Profinite

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open scoped IntermediateField
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]

theorem as_ext {K : Type} [Field K] (f g : M →+* K) {y : M} (hy : (RatFunc (Qb p))⟮y⟯ = ⊤)
    (h1 : ∀ c : Qb p, f (algebraMap (Qb p) M c) = g (algebraMap (Qb p) M c))
    (h2 : f (algebraMap (RatFunc (Qb p)) M RatFunc.X) = g (algebraMap (RatFunc (Qb p)) M RatFunc.X))
    (h3 : f y = g y) (z : M) : f z = g z := by
  have hpoly : ∀ q : Polynomial (Qb p),
      f (algebraMap (RatFunc (Qb p)) M (algebraMap (Polynomial (Qb p)) (RatFunc (Qb p)) q)) =
      g (algebraMap (RatFunc (Qb p)) M (algebraMap (Polynomial (Qb p)) (RatFunc (Qb p)) q)) := by
    intro q
    induction q using Polynomial.induction_on with
    | C c =>
      have : algebraMap (Polynomial (Qb p)) (RatFunc (Qb p)) (Polynomial.C c) = algebraMap (Qb p) (RatFunc (Qb p)) c := by
        rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
      rw [this, ← IsScalarTower.algebraMap_apply, h1]
    | add q r hq hr => simp only [map_add, hq, hr]
    | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, map_mul g, h, RatFunc.algebraMap_X, h2]
  have hrat : ∀ r : RatFunc (Qb p), f (algebraMap (RatFunc (Qb p)) M r) = g (algebraMap (RatFunc (Qb p)) M r) := by
    intro r
    induction r using RatFunc.induction_on with
    | f q q' _ => simp only [map_div₀, hpoly]
  let E : IntermediateField (RatFunc (Qb p)) M := (f.eqLocusField g).toIntermediateField hrat
  have : (⊤ : IntermediateField (RatFunc (Qb p)) M) ≤ E := by
    rw [← hy]
    exact IntermediateField.adjoin_simple_le_iff.2 h3
  exact this IntermediateField.mem_top

theorem open_subgroup_weights_le_one (hB : as_B p) (hC : CoreStatement₂ p) (hp : p ≠ 2) {G1 : Subgroup (padicAbsGaloisGroup p)} {H0 : Subgroup (padicInertiaSubgroup p)}
    {ρ1 : G1 →* MulAut F} {ρ : H0 →* MulAut F} {π : (Ω ≃ₐ[M] Ω) →* F} {S : Finset (Place (Qb p) M)}
    (a : G1 →* RingAut M) (ha : Act p ρ1 ρ) (hπ : Grp p S π)
    (hcont : ∀ z : M, ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → a σ z = z)
    (hsemi : ∀ (σ : G1) (s : Qb p), a σ (algebraMap (Qb p) M s) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) s))
    (hfix : ∀ σ : G1, ∀ V ∈ S, ∀ z : M, z ∈ V.1 ↔ a σ z ∈ V.1)
    (hT : ∀ σ : G1, ∃ T : Ω ≃+* Ω, (∀ z : M, T (algebraMap M Ω z) = algebraMap M Ω (a σ z)) ∧
      ∀ γ γ' : Ω ≃ₐ[M] Ω, (∀ z : Ω, γ' (T z) = T (γ z)) → π γ' = ρ1 σ (π γ))
    (U : Subgroup F) (hU : IsOpen (U : Set F))
    (L : Type) [Field L] [Algebra M L] [FiniteDimensional M L] [Algebra (RatFunc (Qb p)) L]
    [FiniteDimensional (RatFunc (Qb p)) L] [Algebra (Qb p) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L]
    [IsScalarTower (Qb p) M L] [IsScalarTower (RatFunc (Qb p)) M L] [Algebra L Ω] [IsScalarTower M L Ω]
    [IsAlgClosure L Ω]
    (hL : ∀ γ : Ω ≃ₐ[M] Ω, π γ ∈ U ↔ ∀ z : L, γ (algebraMap L Ω z) = algebraMap L Ω z) : HasHodgeTateWeightsLeOne p ρ U := by
  classical
  have hP := ((hB.grp (Qb p) M Ω S).2.2 F π hπ).1
  obtain ⟨ε, hε⟩ := (hB.grp (Qb p) M Ω S).1
  have := infinite_places (k := Qb p) (F := L)
  obtain ⟨V0⟩ : Nonempty (Place (Qb p) L) := inferInstance
  obtain ⟨D, S', hS, hLay⟩ := (hB.lay (Qb p) L).1 (insert V0 (as_over_fin (L := L) S).toFinset)
  obtain ⟨F', _, _, _, _, _, _, π', hπ'⟩ := (hB.grp (Qb p) L Ω S').2.1
  let b : Fin S'.card → Place (Qb p) L := fun j => (S'.equivFin.symm j : Place (Qb p) L)
  choose γ0 hγ0 using fun j : Fin S'.card => as_nu (Ω := Ω) hB.grp hB.pow hε (b j)
  have hc : IsCuspGeneratorFamily p ε S' π' b (fun c => π' (γ0 c)) := by
    refine ⟨fun c c' h => S'.equivFin.symm.injective (Subtype.ext h), fun V => ⟨fun hV => ?_, ?_⟩,
      fun c => ⟨γ0 c, hγ0 c, IsConj.refl _⟩⟩
    · exact ⟨S'.equivFin ⟨V, hV⟩, by simp [b]⟩
    · rintro ⟨c, rfl⟩
      exact (S'.equivFin.symm c).2
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (RatFunc (Qb p)) M
  obtain ⟨Ux, hUx, hx⟩ := hcont (algebraMap (RatFunc (Qb p)) M RatFunc.X)
  obtain ⟨Uy, hUy, hy'⟩ := hcont y
  obtain ⟨O, hO⟩ := (hB.pow (Qb p) L Ω ε V0 hε).1
  obtain ⟨G, s, hG, hGle, hs, hf, hfx, -⟩ := hB.sec L Ω S'
    {algebraMap M Ω (algebraMap (RatFunc (Qb p)) M RatFunc.X), algebraMap M Ω y} V0 O (G1 ⊓ Ux ⊓ Uy) hO
    ((ha.1.inter hUx).inter hUy)
  have hG1 : G ≤ G1 := fun σ h => (hGle h).1.1
  have hML : ∀ z : M, algebraMap L Ω (algebraMap M L z) = algebraMap M Ω z :=
    fun z => (IsScalarTower.algebraMap_apply M L Ω z).symm
  have hsc : ∀ (σ : G) (c : Qb p), s σ (algebraMap M Ω (algebraMap (Qb p) M c)) =
      algebraMap M Ω (algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c)) := fun σ c => by
    have := hs.1 σ c
    rwa [IsScalarTower.algebraMap_apply (Qb p) M L, IsScalarTower.algebraMap_apply (Qb p) M L, hML, hML] at this
  have hsa : ∀ (σ : G) (z : M), s σ (algebraMap M Ω z) = algebraMap M Ω (a (Subgroup.inclusion hG1 σ) z) := by
    intro σ z
    refine as_ext ((s σ).toRingHom.comp (algebraMap M Ω))
      ((algebraMap M Ω).comp (a (Subgroup.inclusion hG1 σ)).toRingHom) hy (fun c => ?_) ?_ ?_ z
    · exact (hsc σ c).trans (congrArg _ (hsemi (Subgroup.inclusion hG1 σ) c).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hx (Subgroup.inclusion hG1 σ) (hGle σ.2).1.2).symm)
    · exact (hfx σ _ (by simp)).trans (congrArg _ (hy' (Subgroup.inclusion hG1 σ) (hGle σ.2).2).symm)
  have hsM : Sec p M s := ⟨hsc, fun σ z => ⟨_, hsa σ z⟩, hs.2.2⟩
  have hfM : ∀ V ∈ S, Fx p s V := fun V hV σ z z' h => by
    rw [hsa] at h
    rw [← (algebraMap M Ω).injective h]
    exact hfix _ V hV z
  obtain ⟨Hs, ρs1, ρs, has, hjs⟩ := hB.rho M Ω F π S G s hG hπ hsM hfM
  obtain ⟨H0', ρ1', ρ', ha', hj'⟩ := hB.rho L Ω F' π' S' G s hG hπ' hs hf
  have hle := (as_core hB hC hp hLay hπ' hε hc (Finset.card_pos.2 ⟨V0, hS (Finset.mem_insert_self _ _)⟩) ha' hs hf
    hj' (fun σ => by
      rw [IsScalarTower.algebraMap_apply (RatFunc (Qb p)) M L, hML]
      exact hfx σ _ (by simp))).2
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (Qb p) L).injective
  have : IsGalois L Ω := inferInstance
  obtain ⟨q, hq, hqπ⟩ := as_lift π' (π.comp (AlgEquiv.restrictScalarsHom M)) hπ'.1 hπ'.2.1 (hπ.1.comp as_res_cont)
    (fun γ h => as_kill hπ hP (fun W V hV h => hS (Finset.mem_insert_of_mem
      ((Set.Finite.mem_toFinset _).2 ⟨V, hV, h⟩))) γ ((hπ'.2.2 γ).1 h))
  have hrange : q.range = U := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨γ, rfl⟩ := hπ'.2.1 w
      rw [hqπ]
      exact (hL _).2 fun z => γ.commutes z
    · intro hv
      obtain ⟨γ, rfl⟩ := hπ.2.1 v
      exact ⟨π' (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) ((hL γ).1 hv)), (hqπ _).trans (congrArg π (by ext; rfl))⟩
  have hqe : ∀ (σ : G) (w : F'), q (ρ1' σ w) = ρs1 σ (q w) := by
    intro σ w
    obtain ⟨γ, rfl⟩ := hπ'.2.1 w
    obtain ⟨γ', hγ'⟩ := as_conj (M := L) (s σ) (fun z => by
      obtain ⟨z', hz'⟩ := hs.2.1 σ⁻¹ z
      exact ⟨z', by rw [← hz', ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl⟩) γ
    rw [← hj' σ γ γ' hγ', hqπ, hqπ]
    exact hjs σ _ _ hγ'
  have hinn : ∀ σ : G, ∃ u : F, ∀ w : F, ρs1 σ w = u * (ρ1.comp (Subgroup.inclusion hG1)) σ w * u⁻¹ := by
    intro σ
    obtain ⟨T, hT1, hT2⟩ := hT (Subgroup.inclusion hG1 σ)
    obtain ⟨δ, hδ⟩ := as_quot T (s σ) _ hT1 (hsa σ)
    refine ⟨π δ, fun w => ?_⟩
    obtain ⟨γ, rfl⟩ := hπ.2.1 w
    obtain ⟨γ', hγ'⟩ := as_conj (M := M) T (fun z => ⟨(a (Subgroup.inclusion hG1 σ)).symm z, by rw [hT1]; simp⟩) γ
    rw [MonoidHom.comp_apply, ← hT2 γ γ' hγ', ← map_inv, ← map_mul, ← map_mul]
    refine (hjs σ γ _ fun z => ?_).symm
    rw [← hδ, ← hδ, ← hγ']
    simp
  obtain ⟨H, hHo, hH⟩ := hB.inn G F _ ρs1 U
    (ha.2.1.comp (((continuous_inclusion (show (G : Set (padicAbsGaloisGroup p)) ⊆ G1 from hG1)).comp continuous_fst).prodMk continuous_snd)) has.2.1 hinn hU
  have hHo' : IsOpen ((H.map G.subtype : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
    hG.isOpenMap_subtype_val _ hHo
  refine hB.quo hp H0 H0' ((H.map G.subtype).comap (padicInertiaSubgroup p).subtype) F F' ρ ρ' U q hq hrange
    (hHo'.preimage continuous_subtype_val) ?_ ?_ ?_ hle
  · rintro τ ⟨σ, -, h⟩
    exact (ha.2.2.1 τ).2 (by rw [show (τ : padicAbsGaloisGroup p) = σ from h.symm]; exact hG1 σ.2)
  · rintro τ ⟨σ, -, h⟩
    exact (ha'.2.2.1 τ).2 (by rw [show (τ : padicAbsGaloisGroup p) = σ from h.symm]; exact σ.2)
  · rintro τ τ' hτ ⟨σ, hσ, h⟩
    obtain ⟨u, hu, hw⟩ := hH σ hσ
    refine ⟨u, hu, fun w => ?_⟩
    rw [← ha'.2.2.2 τ' σ (by rw [← hτ]; exact h), hqe, hw, ← ha.2.2.2 τ (Subgroup.inclusion hG1 σ) h]
    rfl

end
end AbsoluteGrothendieck.CurveSurfaceGroup
