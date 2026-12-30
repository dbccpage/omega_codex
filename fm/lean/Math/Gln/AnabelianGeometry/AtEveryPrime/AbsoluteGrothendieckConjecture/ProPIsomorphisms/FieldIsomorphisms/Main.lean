import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.FieldIsomorphisms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly AbsoluteGrothendieck.ProPCurveIsomorphisms.PlaceStabilisers
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {n : ℕ} {x : Fin n → F} {b : Fin n → Place (Qb p) M} {S : Finset (Place (Qb p) M)} {π : GaM M →* F}
  {ε : ℕ → Qb p} {M' : Type} [Field M'] [Algebra (RatFunc (Qb p)) M'] [FiniteDimensional (RatFunc (Qb p)) M']
  [Algebra (Qb p) M'] [IsScalarTower (Qb p) (RatFunc (Qb p)) M'] {F' : Type} [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F']
  {n' : ℕ} {x' : Fin n' → F'} {b' : Fin n' → Place (Qb p) M'} {S' : Finset (Place (Qb p) M')} {π' : GaM M' →* F'}
  {ε' : ℕ → Qb p} {σ : padicAbsGaloisGroup p} {ψ : M ≃+* M'} {Ψ : AlgebraicClosure M ≃+* AlgebraicClosure M'} {φ : F ≃* F'}

theorem exists_mem_cyc_iff_map_mem_cyc_conj_atEveryPrime (h : ProPCurveIsomorphisms.InAtEveryPrime p) (hπ : Grp p S π) (hε : Eps p ε) (hC : IsCuspGeneratorFamily p ε S π b x) (hπ' : Grp p S' π')
    (hε' : Eps p ε') (hC' : IsCuspGeneratorFamily p ε' S' π' b' x') (hI : ProPCurveIsomorphisms.Ind π π' ψ Ψ φ) {c : Fin n} {c' : Fin n'}
    (hb : ∀ z : M, z ∈ (b c).1 ↔ ψ z ∈ (b' c').1) :
    ∃ t : F', ∀ y : F, y ∈ Cyc (x c) ↔ φ y ∈ Cyc (t * x' c' * t⁻¹) := by
  obtain ⟨O, hO⟩ := (h.pow (Qb p) M (AlgebraicClosure M) ε (b c) hε).1
  have hO' := comap_comap_symm_eq_place hI.1 hb hO
  obtain ⟨t, ht⟩ := exists_mem_cyc_conj_iff_exists_inertia h.pow hπ.1 ((h.grp (Qb p) M (AlgebraicClosure M) S).2.2 F π hπ).1 hε (hC.2.2 c) hO
  obtain ⟨t', ht'⟩ := exists_mem_cyc_conj_iff_exists_inertia h.pow hπ'.1 ((h.grp (Qb p) M' (AlgebraicClosure M') S').2.2 F' π' hπ').1 hε'
    (hC'.2.2 c') hO'
  have key : ∀ y : F, y ∈ Cyc (t * x c * t⁻¹) ↔ φ y ∈ Cyc (t' * x' c' * t'⁻¹) := fun y => by
    rw [ht, ht']
    constructor
    · rintro ⟨δ, h1, rfl⟩
      obtain ⟨δ', h2⟩ := exists_galois_conj_closureEquiv ψ Ψ hI.1 δ
      exact ⟨δ', ⟨hO', (stabilises_iff_stabilises_comap_symm O h2).1 h1.2⟩, hI.2 δ δ' h2⟩
    · rintro ⟨δ', h1, h3⟩
      obtain ⟨δ, h4⟩ := exists_galois_conj_closureEquiv ψ.symm Ψ.symm (symm_algebraMap_of_extends hI.1) δ'
      have h2 : ∀ z, δ' (Ψ z) = Ψ (δ z) := fun z => by
        have := h4 (Ψ z)
        rw [Ψ.symm_apply_apply] at this
        rw [this, Ψ.apply_symm_apply]
      exact ⟨δ, ⟨hO, (stabilises_iff_stabilises_comap_symm O h2).2 h1.2⟩, φ.injective ((hI.2 δ δ' h2).symm.trans h3)⟩
  refine ⟨(φ t)⁻¹ * t', fun y => ?_⟩
  have h1 := key (t * y * t⁻¹)
  rw [mem_cyc_conj_iff₄, mem_cyc_conj_iff₄] at h1
  rw [mem_cyc_conj_iff₄]
  simpa [mul_assoc] using h1

end

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.Fn
