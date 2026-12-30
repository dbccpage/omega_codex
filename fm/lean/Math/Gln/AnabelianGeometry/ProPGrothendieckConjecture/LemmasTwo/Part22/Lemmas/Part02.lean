import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedLine.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ClosureOfConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.CurveOverClosedSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily NuO Ine Eps FixesMaxProPUnramifiedExtension)
variable {p : ℕ} [Fact p.Prime] {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [CharZero K] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E]
omit [TopologicalSpace E] in
theorem conj_cusps_cupForm_cyclotomicCharacter {D : FunctionFieldGaloisData} [Algebra K D.Ω] {A : IntermediateField K D.Ω} [Algebra.IsAlgebraic A D.Ω] {j : P →* E} {π : E →* (Ω ≃ₐ[K] Ω)} (ji : Function.Injective j)
    (θ : Ω →ₐ[K] D.Ω) {h : ProPGrothendieck.Ge A →* P} {i : (D.Ω ≃ₐ[A] D.Ω) →* E} (hA : ∀ z, z ∈ A ↔ ∃ y, algebraMap D.L D.Ω y = z)
    {ψ : D.H ≃* ProPGrothendieck.Ge A} (ψ1 : ∀ γ x, (ψ γ).1 x = γ x) {S : Finset (Place D.k D.M)} {g n : ℕ} {b : Fin (n + 1) → Place D.k D.M} {ε : ℕ → D.k} {T : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P}
    (hε : Eps p ε) (hπ : Grp p S (h.comp ψ.toMonoidHom)) (hb : IsCuspGeneratorFamily p ε S (h.comp ψ.toMonoidHom) b fun c => T.c c (ofAdd 1)) (st : ∀ γ V V', carriesPlace₅ γ V V' → V ∈ S → V' ∈ S)
    (ij : ∀ s, j (h s) = i s.1) (iθ : ∀ s y, θ (π (i s) y) = s (θ y)) (s : D.Ω ≃ₐ[A] D.Ω) (σ : P → P) (hh : ∀ q, j (σ q) = i s * j q * (i s)⁻¹) :
    T.HasCuspExponent σ (cy p K Ω (π (i s))) := by
  have : IsAlgClosed D.Ω := IsAlgClosure.isAlgClosed (R := D.M)
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := K)
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨φ, -, -, φ1⟩ := AbsoluteGenusZero.exists_continuous_surjective_galois_hom hA
  set π' : D.H →* P := h.comp ψ.toMonoidHom with hπ'
  let γ := φ s
  have hχ : cy p K Ω (π (i s)) = cy p D.L D.Ω γ := mc_chi θ.toRingHom γ _ fun c => (iθ s c).trans (φ1 s _).symm
  rw [hχ]
  obtain ⟨c, cc, hc⟩ := exists_conj_geometricGaloisInclusion γ
  have hσ : ∀ δ, σ (π' δ) = π' (c δ) := fun δ => ji (by
    rw [hh]
    show i s * j (h (ψ δ)) * (i s)⁻¹ = j (h (ψ (c δ)))
    rw [ij, ij, ← map_inv, ← map_mul, ← map_mul]
    refine congrArg i (AlgEquiv.ext fun z => ?_)
    obtain ⟨w, rfl⟩ := s.surjective z
    rw [ψ1, ← φ1 s w, apply_apply_of_geometricGaloisInclusion_eq_conj (hc δ), φ1, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ψ1, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    exact (φ1 s _).symm)
  obtain ⟨τ, t1, t2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift π' (π'.comp c.toMonoidHom) hπ.1 hπ.2.1 (hπ.1.comp cc) fun u o => by
    refine (hσ u).symm.trans (ji ?_); rw [hh, o, map_one]; group
  obtain rfl : τ = σ := funext (hπ.2.1.forall.2 fun δ => (t2 δ).trans (hσ δ).symm)
  have : ∀ i, ∃ i', carriesPlace₅ γ (b i') (b i) := fun i => by
    obtain ⟨W, hW⟩ := exists_carriesPlace₂ γ⁻¹ (b i)
    obtain ⟨i', rfl⟩ := (hb.2.1 _).1 (st _ _ _ hW ((hb.2.1 _).2 ⟨i, rfl⟩))
    exact ⟨i', carriesPlace_inv hW⟩
  choose a ha using this
  have ai : Function.Injective a := fun i i' e => hb.1 (puncturedCurve_Tr_unique (ha i) (e ▸ ha i'))
  have as := Finite.surjective_of_injective ai
  have k : ∀ i, IsConj (T.c i (ofAdd (cy p D.L D.Ω γ : ℤ_[p]))) (τ (T.c (a i) (ofAdd 1))) := fun i => by
    obtain ⟨ν, h1, h2⟩ := hb.2.2 (a i)
    obtain ⟨ν', h3, h4⟩ := hb.2.2 i
    exact (isConj_cyclotomic_map_conj_inertia_generator T.pro hπ.1 hε h1 h3 (ha i) (hc ν) _ h4).trans (hσ ν ▸ τ.map_isConj h2)
  refine ⟨as.forall.2 fun i => ⟨i, k i⟩, fun l m hl hm => ?_⟩
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · simp [CuspidalExtension.ProPSurfaceGroup.om]
  obtain ⟨u, hu⟩ := surfaceGroups_EO_holds p g (n + 1) (n + 1) P P T T ⟨τ, t1⟩
  obtain ⟨h1, -, h2⟩ := hu (as.forall.2 fun i => mem_closure_normalClosure_of_isConj_cusp T (k i))
  rw [← h2 _ ⟨a, ai⟩ n.succ_pos g0 k fun i hi => absurd (as i) hi]
  exact h1 l m hl hm
end ProPGrothendieck.MotivicMarkedExtensions
