import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Part01

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q}
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem exists_ac_io_id_of_distinct_residues (cj : WeightOneConjugacyClasses) (ac : MarkedLineOuterActionExists) (kq : KummerClassesOfCrossRatios) (ty : MarkedLineExists) (ti : KummerCharactersInertiaOnLine) (ru : CompatibleRootsOfUnityExist₃) (mk : IsProPPuncturedSphereGroup p x) (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) {Ω : Type} [Field Ω] [Algebra ℚ_[p] Ω] [IsAlgClosed Ω]
    {t : Ω} (o : Transcendental ℚ_[p] t) [Algebra.IsAlgebraic ℚ_[p]⟮t⟯ Ω] {ζ : ℕ → Ω} {a : Fin n → ℚ_[p]⟮t⟯} (T : MarkedPuncturedLine p x ζ a) {U : ValuationSubring Ω} (u : IsPlaceTrivialOnConstants ℚ_[p] U) (m : t ∈ U) (b : ∀ i, (a i).1 ∈ U)
    (d : ∀ i j, U.valuation (a i - a j) < 1 → i = j) {s : Ω ≃ₐ[ℚ_[p]⟮t⟯] Ω} (i : FinitelyGeneratedFields.In U s) : ∃ c, T.IsGaloisActionOnMarkedLine s c ∧ DifferByInner id c := by
  have cv := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t o
  obtain ⟨K, _, c, l⟩ : ∃ K : IntermediateField ℚ_[p] Ω, FiniteDimensional ℚ_[p] K ∧ ∃ c : K, U.valuation (t - algebraMap K Ω c) < 1 := let ⟨c, l⟩ := (rationalPointDecomposition_holds _ Ω _ _ U cv).1 u t m
    ⟨_, adjoin.finiteDimensional (mem_algebraicClosure_iff.1 c.2).isIntegral, AdjoinSimple.gen _ c.1, l⟩
  obtain ⟨_, sp⟩ := charZero_and_subPadic_of_finiteDimensional p K
  have le : ℚ_[p]⟮t⟯ ≤ K⟮t⟯.restrictScalars ℚ_[p] := adjoin_simple_le_iff.2 (mem_adjoin_simple_self K t)
  have : Algebra.IsAlgebraic K⟮t⟯ Ω := (hs_alg le :)
  replace o : Transcendental K t := mt (isAlgebraic_iff_of_constantExtension ℚ_[p] K t).1 o
  replace u : IsPlaceTrivialOnConstants K U := ⟨u.1, fun y h => u.2 y ((isAlgebraic_iff_of_constantExtension ℚ_[p] K y).1 h)⟩
  have v : LiesOverRationalPointOutside K⟮t⟯ ∅ U := ⟨u, id, fun f => HigherDimensionalSources.exists_valuation_sub_algebraMap_lt_one₆ (fun c => u.2 _ (isAlgebraic_algebraMap c)) l o⟩
  let : Algebra ℚ_[p]⟮t⟯ K⟮t⟯ := (inclusion le).toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := ℚ_[p]⟮t⟯) (S := K⟮t⟯) (A := Ω) fun _ => rfl
  have := Algebra.IsAlgebraic.tower_bot ℚ_[p]⟮t⟯ K⟮t⟯ Ω
  obtain ⟨ζ, rfl⟩ : ∃ η : ℕ → algebraicClosure K Ω, ζ = fun m => (η m : Ω) := ⟨fun m => ⟨ζ m, mem_algebraicClosure_iff.2 (.of_pow (pow_pos (Fact.out : p.Prime).pos m)
    (by rw [(T.ep m).1.pow_eq_one]; exact isAlgebraic_one))⟩, rfl⟩
  obtain ⟨T', h⟩ := li_bc T K⟮t⟯
  choose β f using fun i => v.2.2 _ (le (a i).2) (b i)
  obtain ⟨ξ, ⟨S⟩⟩ := ty p Q n x mk hP K (algebraicClosure K Ω) sp β fun i j e => d i j (by simpa [e] using U.valuation.map_sub_lt (f i) (f j))
  obtain ⟨S', g⟩ := sz_c S ru mk hP (FinitelyGeneratedFields.Cv_adjoin_of_transcendental t o) (fun m => ⟨(T.ep m).1.of_map_of_injective (f := algebraMap _ Ω) Subtype.val_injective, Subtype.ext (T.ep m).2⟩) cj ac kq ti v (exists_fixing_not_isOfFinOrder_cyclotomic p K _) T' f
  have fx : ∀ y, IsAlgebraic K y → s y = y := fun y h => sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (i y (u.2 y h))).resolve_right (· (u.2 _
    (((isAlgebraic_iff_of_constantExtension ℚ_[p] K _).2 (isAlgebraic_algEquiv_apply₂ s ((isAlgebraic_iff_of_constantExtension ℚ_[p] K y).1 h))).sub h).inv)))
  let s' : Ω ≃ₐ[K⟮t⟯] Ω := .ofRingEquiv (f := s.toRingEquiv) fun y => ringEquiv_fixes_adjoin_of_fixes_generators s.toRingEquiv {t} (fun c => fx _ (isAlgebraic_algebraMap c))
    (by rintro _ rfl; exact s.commutes (AdjoinSimple.gen _ _)) y y.2
  obtain ⟨c, c1, c2⟩ := g s' 1 ⟨(((ti p K Ω K⟮t⟯ (AdjoinSimple.gen K t) _ rfl (fun h => o (isAlgebraic_iff.1 h :)) T.ep).2.1 U u).2 ⟨s', (hs_mem _).2 fx⟩).2 i,
    fun y => (fx y (mem_algebraicClosure_iff.1 y.2)).symm⟩
  obtain ⟨B, r⟩ := ac p Q n x mk hP K _ _ _ S'
  obtain ⟨e, e1, rfl⟩ := (r _ _).1 c2
  exact ⟨_, h _ _ c1, B.inn e e1⟩
end ProPGrothendieck.MarkedLine
