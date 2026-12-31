import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.SurjectivityAndKernel
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.QuotientRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Measures

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine IntermediateField
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {P : Type} [Group P] [TopologicalSpace P] (S : ProPSurfaceGroup p 0 n P)
theorem isProPPuncturedSphereGroup_cusps (hn : 3 ≤ n) : ProPGrothendieck.IsProPPuncturedSphereGroup p fun i => S.c i (ofAdd 1) :=
  ⟨hn, by simpa [rel] using S.one, fun D _ _ hD ξ r => (existsUnique_congr fun t => and_congr_right' ⟨fun u => funext u.2.2, fun u =>
    ⟨fun i => i.elim0, fun i => i.elim0, congrFun u⟩⟩).1 (S.univ D hD Fin.elim0 Fin.elim0 ξ (by simpa [rel] using r))⟩
theorem exists_markedExtension_conj_cusps_character [Pf P] (hn : 3 ≤ n) {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] {ζ : ℕ → Ω} {a : Fin n → K} (T : MarkedPuncturedLine p (fun i => S.c i (ofAdd 1)) ζ a)
    {χ : (Ω ≃ₐ[K] Ω) →* ℤ_[p]ˣ} (hχ : ∀ s, (χ s : ℤ_[p]) = ck p s) : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E) (N : Mx χ 0 n P E), N.S = S ∧
      (∀ e d, (∀ q, N.j (d q) = e * N.j q * e⁻¹) → T.IsGaloisActionOnMarkedLine (N.π e) d) ∧ ∀ e i, ∃ q, e * N.j (N.S.c i (ofAdd 1)) * e⁻¹ = N.j (q * N.S.c i (ofAdd (χ (N.π e) : ℤ_[p])) * q⁻¹) := by
  have hx := isProPPuncturedSphereGroup_cusps S hn
  obtain ⟨A, hA⟩ := markedLineOuterActionExists_holds p P n _ hx S.pro K Ω ζ _ T
  obtain ⟨E, _, _, _, _, _, j, π, j1, j2, p1, p2, hk, hT⟩ := exists_group_extension_of_markedLine_action T
  have hz := (markedLine_G1 p P n _ hx S.pro).1
  have td : TotallyDisconnectedSpace E := by
    rw [totallyDisconnectedSpace_iff_connectedComponent_one]
    have h1 : connectedComponent (1 : E) ⊆ Set.range j := fun e he => by
      have := p1.image_connectedComponent_subset 1 ⟨e, he, rfl⟩
      rw [connectedComponent_eq_singleton, map_one] at this
      exact hk.le this
    have h2 : IsTotallyDisconnected (Set.range j) := (j1.isClosedEmbedding j2).isEmbedding.isTotallyDisconnected_range.2 inferInstance
    exact (h2 _ h1 isPreconnected_connectedComponent).eq_singleton_of_mem mem_connectedComponent
  have hcj : ∀ e q, ∃ r, j r = e * j q * e⁻¹ := fun e q => hk.le (π.normal_ker.conj_mem _ (hk.ge ⟨q, rfl⟩) e)
  have key : ∀ e i, ∃ q, e * j (S.c i (ofAdd 1)) * e⁻¹ = j (q * S.c i (ofAdd (χ (π e) : ℤ_[p])) * q⁻¹) := fun e i => by
    choose d hd using hcj e
    obtain ⟨e', h1, h2⟩ := (hA _ _).1 ((hT (π e) d).1 ⟨e, rfl, hd⟩)
    obtain ⟨-, u, hu⟩ := A.st e'
    have h3 := (hz _ _).unique (hu i) ⟨(S.c i).toMonoidHom, (S.c i).continuous_toFun, rfl, rfl⟩
    rw [h1, h2] at h3
    refine ⟨u i, ?_⟩
    rw [hχ]
    change _ = j (u i * (S.c i).toMonoidHom (ofAdd (ck p (π e))) * (u i)⁻¹)
    rw [← h3, ← hd]
    congr 1
    group
  exact ⟨E, _, _, {}, ⟨S, ⟨j, j1⟩, ⟨π, p1⟩, j2, p2, fun e => ⟨fun h => hk.le h, fun h => hk.ge h⟩, fun e σ h => ⟨fun i => ⟨i, let ⟨q, o⟩ := key e i; isConj_iff.2 ⟨q, j2 (o.symm.trans (h _).symm)⟩⟩,
    fun _ _ _ _ => by simp [ProPSurfaceGroup.om]⟩⟩, rfl, fun e d h => (hT _ d).1 ⟨e, rfl, h⟩, key⟩
theorem exists_genus_zero_addedCusp (fc : FixedCuspFilling) (ds : CuspDescentAlongSurjection) (ki : KernelActsThroughProPGroup) (hE : EveryTypeOccurs) (cu : HyperbolicSurfaceCuspLemma) (k κ : Type) [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] (sp : IsSubPadic p k) (χ1 : Continuous (cy p k κ))
    (inf : ∃ s, ¬ IsOfFinOrder (cy p k κ s)) (hn : 3 ≤ n) : ∃ (F E P E' : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (_ : Group E) (_ : TopologicalSpace E) (_ : Pf E)
    (_ : Group P) (_ : TopologicalSpace P) (_ : Pf P) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (M : Mx (cy p k κ) 0 n F E), Nonempty (AddedCusp M (MonoidHom.id E) P E') := by
  have : Pf (κ ≃ₐ[k] κ) := {}
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  obtain ⟨Q, _, _, _, ⟨S0⟩⟩ := hE p 0 n
  obtain ⟨P, _, _, _, ⟨S1⟩⟩ := hE p 0 (n + 1)
  obtain ⟨b, hb⟩ : ∃ b : Fin n → k, Function.Injective b := ⟨fun i => ((i : ℕ) : k), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  obtain ⟨ξ, ⟨S⟩⟩ := ty_holds₂ p Q n _ (isProPPuncturedSphereGroup_cusps S0 hn) S0.pro k κ sp b hb
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic S.ag
  have : CharZero S.Ω := charZero_of_injective_algebraMap (algebraMap k S.Ω).injective
  have : Pf (S.Ω ≃ₐ[S.M] S.Ω) := {}
  obtain ⟨ρ, q1, q2, q3, q4⟩ := ac_pi S
  have q5 : ∀ s, s ∈ Ge S.M ↔ ρ s = 1 := fun s => ⟨fun u => AlgEquiv.ext fun y => S.θ.injective ((q3 _ y).trans ((hs_mem _).1 u _ ((Algebra.IsAlgebraic.isAlgebraic y).algHom S.θ))), fun u => q4 u⟩
  have q6 : ∀ s, (cy p k κ (ρ s) : ℤ_[p]) = ck p s := fun s => congrArg Units.val (CurvesBelowTowersStatements.chi_eq p S.θ.toRingHom (ρ s).toRingEquiv s.toRingEquiv (q3 s)).symm
  replace inf : ∃ s : S.Ω ≃ₐ[S.M] S.Ω, ¬ IsOfFinOrder (ck p s) := (q2.exists.1 inf).imp fun s h o => h (Units.isOfFinOrder_val.1 (q6 s ▸ o))
  obtain ⟨a, a1, a2⟩ : ∃ a : Fin (n + 1) → S.M, (∀ i, a i.castSucc = algebraMap k S.M (b i)) ∧ a (Fin.last n) = S.z := ⟨Fin.snoc (α := fun _ => S.M) (fun i => algebraMap k S.M (b i)) S.z, by simp, by simp⟩
  have mk := isProPPuncturedSphereGroup_cusps S1 (by omega)
  obtain ⟨ζ, ⟨T⟩⟩ := ty_holds₂ p P _ _ mk S1.pro S.M S.Ω (vs_holds₂ p _ _ (fg_top_iff.2 (essFiniteType_iff.2 (S.gen ▸ fg_adjoin_of_finite (Set.finite_singleton _)))) sp) a fun i j h => by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp only [a1, a2] at h
    exacts [rfl, (S.tr (h ▸ isAlgebraic_algebraMap _)).elim, (S.tr (h ▸ isAlgebraic_algebraMap _)).elim, congrArg _ (hb ((algebraMap k S.M).injective h))]
  obtain ⟨E', _, _, _, N, n1, n2, n3⟩ := exists_markedExtension_conj_cusps_character S1 (by omega) T (χ := (cy p k κ).comp ρ) q6
  obtain ⟨F, E, _, _, _, _, _, _, M, r, A, r1, r2, e1, e2, e3⟩ := fc p 0 n _ P E' _ N (by omega) (χ1.comp q1) fun e => n3 e _
  obtain ⟨S2, -, -, s2⟩ := quotientRelation_QS_holds p 0 n P F ⟨A.N.S, A.φ, by omega, A.onto, A.ker⟩
  have my := isProPPuncturedSphereGroup_cusps S2 hn
  obtain ⟨t, t1, t2, t3⟩ := exists_continuous_bijective_map_generators (isProPPuncturedSphereGroup_cusps S0 hn) S0.pro my S2.pro
  replace e1 := e1.trans n1
  have hy : ∀ i, A.φ (S1.c i.castSucc (ofAdd 1)) = S2.c i (ofAdd 1) := fun i => e1 ▸ (s2 i _).symm
  rw [← e2, ← e3] at n2
  obtain ⟨D, _, _, _, M', r', A', d1, d2, d3, d4, d5, d6⟩ := exists_quotient_extension q1 q2 M A r1 r2 (cu p 0 n F M.S (by omega)).1 fun s o =>
    Io_id_kernelConj (remarkedLine S t t1 t2 t3) inf T a1 a2 A r1 (fun s => by rw [r2]; exact q6 s) mk my (by rw [e1]) hy (fun e => n2 e _ (j_kernelConj _ e)) s ((q5 s).2 o)
  rw [← d4, ← d5] at n2
  obtain ⟨z1, z2⟩ := surjective_and_ker_le (remarkedLine S t t1 t2 t3) inf T a1 a2 A' d1 (fun s => by rw [d2]; exact q6 s) mk my (by rw [d3, e1]) (d6 ▸ hy) (fun e => n2 e _ (j_kernelConj _ e)) ki χ1
    (fun s => d2 s ▸ q5 s) fun s => (q2 s).imp fun u o => (d2 u).trans o
  obtain ⟨E'', _, _, _, h⟩ := ds p 0 n _ F D _ P E' _ M' r' A' (by omega) d1 z1 z2
  exact ⟨F, D, P, E'', _, _, ‹_›, _, _, ‹_›, _, _, ‹_›, _, _, ‹_›, M', h⟩
theorem movingCusp_MB_of_FC_DS_KI_everyTypeOccurs_CU : FixedCuspFilling → CuspDescentAlongSurjection → KernelActsThroughProPGroup → EveryTypeOccurs → HyperbolicSurfaceCuspLemma → ExistsExtensionWithMovingCusp := by
  intro fc ds ki hE cu p _ n
  have sp : IsSubPadic p ℚ := ⟨ℚ_[p], _, inferInstance, ⟨∅, Subsingleton.elim _ _⟩, ⟨algebraMap ℚ ℚ_[p]⟩⟩
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := by
    convert AlgebraicClosure.instIsAlgClosure ℚ
  have ar := places_lemma_one_holds p ℚ (AlgebraicClosure ℚ)
  obtain ⟨w, w1, w2⟩ := Ideal.exists_le_maximal (Ideal.span {(p : NumberField.RingOfIntegers (AlgebraicClosure ℚ))}) (by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro h
    exact (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)).not_isUnit ((isUnit_map_iff (algebraMap ℤ (NumberField.RingOfIntegers (AlgebraicClosure ℚ))) (p : ℤ)).1 (by simpa using h)))
  obtain ⟨s, -, h⟩ := ar.2.1 ⟨w, w1, w2 (Ideal.mem_span_singleton_self _)⟩
  exact exists_genus_zero_addedCusp fc ds ki hE cu ℚ _ sp ar.1 ⟨s, h⟩ (by omega)
end ProPGrothendieck.CuspidalExtension
