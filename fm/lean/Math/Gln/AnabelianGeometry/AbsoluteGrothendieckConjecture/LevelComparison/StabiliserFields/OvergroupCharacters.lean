import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.StabiliserFields.UnramifiedCharacterCount
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.AbsoluteGaloisSurjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.FixedFieldInClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Freeness.EmbeddingProblems

namespace AbsoluteGrothendieck.LevelTreeComparison.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
set_option linter.style.haveILetI false

theorem exists_place_comap_eq_of_valuationSubring {k M KK Ω : Type} [Field k] [Field M] [Algebra k M] [Field KK] [Algebra k KK] [Field Ω] [Algebra M Ω]
    (j : M →ₐ[k] KK) (ι : KK →+* Ω) (h : ∀ a : M, ι (j a) = algebraMap M Ω a) {V : Place k M}
    {O : ValuationSubring Ω} (hO : O.comap (algebraMap M Ω) = V.1) :
    ∃ P : Place k KK, (∀ z : KK, z ∈ P.1 ↔ ι z ∈ O) ∧ P.1.comap (j : M →+* KK) = V.1 := by
  have hc : (O.comap ι).comap (j : M →+* KK) = V.1 := ValuationSubring.ext _ _ fun a => by
    show ι (j a) ∈ O ↔ a ∈ V.1
    rw [h, ← hO]; rfl
  refine ⟨⟨O.comap ι, fun c => ?_, fun ht => V.2.2 ?_⟩, fun _ => Iff.rfl, hc⟩
  · have h1 := V.2.1 c
    rw [← hc, ValuationSubring.mem_comap] at h1
    rw [← j.commutes c]; exact h1
  · rw [← hc, ht]
    exact ValuationSubring.ext _ _ fun x => ⟨fun _ => ValuationSubring.mem_top _, fun _ => ValuationSubring.mem_top _⟩

variable (p : ℕ) [Fact p.Prime]

theorem fd_kill {G : Type} [Group G] (ψ : G →* Multiplicative (ZMod p)) {f : G} {b : ℕ} (hb : Nat.Coprime p b)
    (h : ψ (f ^ b) = 1) : ψ f = 1 := by
  have h1 : ψ f ^ p = 1 := by
    have := pow_card_eq_one' (x := ψ f)
    rwa [ProLQuotients.gr_card_A] at this
  rw [map_pow] at h
  exact (pow_eq_one_iff_of_coprime hb).1 ⟨h1, h⟩

theorem fd_split {n : ℕ} (hn : n ≠ 0) : ∃ a b : ℕ, Nat.Coprime p b ∧ n = b * p ^ a := by
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p (Fact.out : p.Prime).ne_one
  exact ⟨a, b, (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hb, mul_comm _ _⟩

theorem fd_full (hI : fd_In p) (hp : p ≠ 2) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {af : G →* RingAut KK} (hLin : Lin (Qb p) af)
    {U : Subgroup G} (hU : IsOpen (U : Set G)) {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    {M1 : Type} [Field M1] [Algebra (RatFunc (Qb p)) M1] [FiniteDimensional (RatFunc (Qb p)) M1] [Algebra (Qb p) M1] [IsScalarTower (Qb p) (RatFunc (Qb p)) M1]
    [Algebra M M1] {j : M →ₐ[Qb p] KK} {j1 : M1 →ₐ[Qb p] KK} (hFix : Fix af j) (hF1 : Fix (af.comp U.subtype) j1)
    (hj : ∀ a : M, j1 (algebraMap M M1 a) = j a) {S : Finset (Place (Qb p) M)} {S' : Finset (Place (Qb p) M1)}
    (hS' : S'.Nonempty)
    (hcov : ∀ (W : Place (Qb p) M1) (V : Place (Qb p) M), V ∈ S → W.1.comap (algebraMap M M1) = V.1 → W ∈ S')
    (hG : ∀ f : G, (∀ a : M1, af f (j1 a) = j1 a) → f ∈ U)
    (hfree : ∀ (P : Place (Qb p) KK) (V : Place (Qb p) M), P.1.comap (j : M →+* KK) = V.1 → V ∉ S →
      ∀ u ∈ U, MapsPlaceTo af u P P → u = 1)
    (hrk : p ^ (2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M1 + S'.card - 1) ≤ Nat.card (LocallyConstantCharacterModP p U))
    (ι : KK →+* AlgebraicClosure M) (ρ : GaM M →* G) (hρ : Continuous ρ)
    (hι : ∀ a : M, ι (j a) = algebraMap M (AlgebraicClosure M) a)
    (hrel : ∀ (γ : GaM M) (z : KK), ι (af (ρ γ) z) = γ (ι z)) (hs : Function.Surjective ρ)
    (χ : GaM M →* Multiplicative (ZMod p)) (hχ : IsLocallyConstant χ) (hun : IsHomUnramifiedOutside S χ) (γ : GaM M)
    (hγ : ρ γ = 1) : χ γ = 1 := by
  letI : Algebra M1 (AlgebraicClosure M) := (ι.comp (j1 : M1 →+* KK)).toAlgebra
  have hι1 : ∀ a : M1, ι (j1 a) = algebraMap M1 (AlgebraicClosure M) a := fun _ => rfl
  haveI : IsScalarTower M M1 (AlgebraicClosure M) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [← hι1, hj, hι]
  haveI : Algebra.IsAlgebraic M1 (AlgebraicClosure M) := Algebra.IsAlgebraic.tower_top (K := M) _
  haveI : IsAlgClosure M1 (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  haveI : CharZero M1 := charZero_of_injective_algebraMap (algebraMap (Qb p) M1).injective
  haveI : IsSepClosure M1 (AlgebraicClosure M) := IsSepClosure.of_isAlgClosure_of_perfectField M1 _
  haveI : IsGalois M1 (AlgebraicClosure M) := inferInstance
  let r : (AlgebraicClosure M ≃ₐ[M1] AlgebraicClosure M) →* GaM M :=
    { toFun := fun δ => δ.restrictScalars M, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hr : Continuous r := CurveSurfaceGroup.fr_cont r fun x => CurveSurfaceGroup.stabilizer_mem_nhds_one (K := M1) x
  have hmem : ∀ δ, ρ (r δ) ∈ U := fun δ => hG _ fun a => ι.injective (by
    rw [hrel, hι1]; exact δ.commutes a)
  let ρ1 := (ρ.comp r).codRestrict U hmem
  have hρ1 : Continuous ρ1 := (hρ.comp hr).subtype_mk _
  have hlift : ∀ γ : GaM M, ρ γ ∈ U → ∃ δ, r δ = γ := fun γ h =>
    ⟨AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun a => by
      show γ (ι (j1 a)) = ι (j1 a)
      rw [← hrel]; exact congrArg ι ((hF1 _).2 ⟨a, rfl⟩ ⟨_, h⟩), AlgEquiv.ext fun _ => rfl⟩
  have hs1 : Function.Surjective ρ1 := fun u => by
    obtain ⟨γ, hγ⟩ := hs u
    obtain ⟨δ, rfl⟩ := hlift γ (hγ ▸ u.2)
    exact ⟨δ, Subtype.ext hγ⟩
  have hV : ∀ (W : Place (Qb p) M1) (O : ValuationSubring (AlgebraicClosure M)) (δ), W ∉ S' → CurveSurfaceGroup.Ine W O δ →
      ρ1 δ = 1 ∧ χ (r δ) = 1 := fun W O δ hW hδ => by
    obtain ⟨P, hP, hPW⟩ := exists_place_comap_eq_of_valuationSubring j1 ι hι1 hδ.1
    obtain ⟨V, hPV⟩ := (CompactGroupGalois.compact_group_place_orbits (Qb p) M G KK af j hLin hFix).2.1 P
    have hVS : V ∉ S := fun h => hW (hcov W V h (by
      rw [← hPW, ← hPV]; ext a
      show j1 (algebraMap M M1 a) ∈ P.1 ↔ j a ∈ P.1
      rw [hj]))
    refine ⟨Subtype.ext (hfree P V hPV hVS (ρ (r δ)) (hmem δ) fun z => by rw [hP, hP, hrel]; exact hδ.2 _),
      hun V O _ hVS ⟨?_, hδ.2⟩⟩
    rw [← hPV]; ext a
    show algebraMap M _ a ∈ O ↔ j a ∈ P.1
    rw [hP, hι]
  have c1 := fd_cnt p hI hp M1 (AlgebraicClosure M) S' hS'
  have c2 := fd_card_q p ρ1 hρ1 hs1 (fun φ => ∀ u, ρ1 u = 1 → φ u = 1) fun _ _ => Iff.rfl
  haveI := Nat.finite_of_card_ne_zero (c1.trans_ne (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
  let inc : {φ : _ →* Multiplicative (ZMod p) // IsLocallyConstant φ ∧ ∀ u, ρ1 u = 1 → φ u = 1} →
      {φ : _ →* Multiplicative (ZMod p) // IsLocallyConstant φ ∧ IsHomUnramifiedOutside S' φ} :=
    fun φ => ⟨φ.1, φ.2.1, fun W O δ hW hδ => φ.2.2 δ (hV W O δ hW hδ).1⟩
  have hb : Function.Bijective inc := Function.Injective.bijective_of_nat_card_le
    (fun a b h => Subtype.ext (congrArg (·.1) h)) (by rw [c1, c2]; exact hrk)
  obtain ⟨φ, hφ⟩ := hb.2 ⟨χ.comp r, hχ.comp_continuous hr, fun W O δ hW hδ => (hV W O δ hW hδ).2⟩
  obtain ⟨δ, rfl⟩ := hlift γ (hγ ▸ one_mem U)
  exact (DFunLike.congr_fun (congrArg (·.1) hφ) δ).symm.trans (φ.2.2 δ (Subtype.ext hγ))

end
end AbsoluteGrothendieck.LevelTreeComparison.Fd
