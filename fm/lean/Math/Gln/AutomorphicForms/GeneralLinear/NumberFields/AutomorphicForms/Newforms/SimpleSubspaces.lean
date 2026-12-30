import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.Operators

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF ex0 muM)
open GeneralLinearForms.LocalZetaFunction (LocalMatrixIntegral restrictToDetValuation TA ConjTransposeFourierTransform IsSimpleVector HasLevelAlong HasScalarZetaCoefficients Rep aJ Chr eulerPolynomial₃ qe)
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.EigenvectorFromZeros (row IsSmallerCompactInvariant)
open GeneralLinearForms.Proofs₂.WhittakerLevelInvariance
namespace Simple
open Ops

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {m : ℕ}

theorem row_kl {t : kv v} (t1 : ‖t‖ ≤ 1) {ρ : Fin m → kv v} (h : ∀ j, ‖ρ j‖ ≤ ‖t‖) : row ρ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t :=
  ⟨row_mem_maximalCompact adelic_analysis_basis_statement adelicAnalysis_aux_three_holds reductionTheory_matrix_holds fun j => (h j).trans t1, row_sub ρ (norm_nonneg _) h⟩

theorem split {t : kv v} (t0 : t ≠ 0) (t1 : ‖t‖ < 1) {κ : GL (Fin (m + 1)) (kv v)} (h : κ ∈ KO v (m + 1)) (h' : Row v t κ.val) :
    ∃ (x : Fin m → kv v) (A : GL (Fin m) (kv v)) (z : (kv v)ˣ) (ρ : Fin m → kv v), (∀ i, ‖x i‖ ≤ 1) ∧ A ∈ KO v m ∧ blockScalarDiagonal (m + 1) z ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t ∧
      (∀ j, ‖ρ j‖ ≤ ‖t‖) ∧ κ = RankinSelbergDefinitions.col m x * up m.le_succ A * (blockScalarDiagonal (m + 1) z * row ρ) := by
  obtain ⟨M, -, rfl⟩ := s_LocalZetaFunction_modulusWithGivenComponent k v t t0 t1.le
  obtain ⟨x, A, z, ρ, a, b, c, d, e, -⟩ := dec adelic_analysis_basis_statement adelicAnalysis_aux_three_holds reductionTheory_matrix_holds t1 ⟨h, fun b => by simpa only [Matrix.sub_apply, one_apply, eq_comm] using h' b⟩
  exact ⟨x, A, z, ρ, a, b, ⟨dia_mem_KO_of_norm_eq_one adelicAnalysis_aux_three_holds (norm_d adelic_analysis_basis_statement t1 c), norm_dia_sub_one_apply_le (norm_nonneg _) c⟩, d, e⟩

variable [AdeleTopologyProperties k]

open Semisimplicity₂ LocalFunctionalEquationCore LocalZetaSesquilinearForm LevelMeanOnSpan LocalZetaSimpleSpan in
theorem span_simple_vectors_eq_top {f : Form k} {φ M} (hCl : InCuspidalClass f φ) (hM1 : ‖pv v M.val‖ ≤ 1) : Submodule.span ℂ {x : emSub v M φ | IsSimpleVector v M x.1} = ⊤ := by
  have hpi := s_LocalZetaFunction_St_pi
  have hclsp := s_LocalZetaFunction_classClosedUnderSpan
  have hfd : FiniteDimensional ℂ (emSub v M φ) := by
    have h1 := s_WhittakerRays_St_adm1 k f φ {v} M hCl
    rwa [Finset.coe_singleton, show {ψ | ψ ∈ spn {v} φ ∧ Lev {v} M ψ} = (emSub v M φ : Set (G k f.n → ℂ)) from rfl, Submodule.span_eq] at h1
  obtain ⟨ω, hω, hAu⟩ := s_LocalZetaFunction_St_cau k f φ {v} hCl
  obtain ⟨p1, p2, -, -⟩ := matrixCoefficient_one_sesquilinear hpi f.pos ω hω (spn {v} φ) hAu
  let b : emSub v M φ → emSub v M φ →ₗ[ℂ] ℂ := fun y =>
    { toFun := fun x => TranslatedInnerProduct x.1 y.1 1, map_add' := fun x x' => p1 _ _ _ x.2.1 x'.2.1 y.2.1, map_smul' := fun c x => p2 c _ _ x.2.1 y.2.1 }
  by_contra hn
  obtain ⟨χ, h0, hχ⟩ := perp b (fun x y => by
    show conj (TranslatedInnerProduct y.1 x.1 1) = TranslatedInnerProduct x.1 y.1 1
    simpa using (hpi k f.n ω y.1 y.1 x.1 f.pos hω (hAu _ y.2.1) (hAu _ y.2.1) (hAu _ x.2.1)).2.2.1 1) _ hn
  obtain ⟨ψ, hψ, hψ0, hS⟩ := s_LocalZetaFunction_simpleVectorExists k v f χ.1 M (hclsp k f φ _ {v} hCl χ.2.1 fun e => h0 (Subtype.ext e)) χ.2.2
  have l1 : spn {v} χ.1 ≤ spn {v} φ := translateSpan_le_of_mem {v} φ _ χ.2.1
  have l2 : spn {v} ψ ≤ spn {v} φ := translateSpan_le_of_mem {v} φ _ (l1 hψ.1)
  have g0 : ∀ a ∈ spn {v} ψ, TranslatedInnerProduct χ.1 a 1 = 0 := fun a ha => by
    obtain ⟨a', ha', hP⟩ := s_LocalZetaFunction_St_eM k v f ψ M ω (hclsp k f φ _ {v} hCl (l1 hψ.1) hψ0) hM1 a ha
    rw [hP χ.1 (hAu _ χ.2.1) (hAu a (l2 ha)) hω χ.2.2]
    exact hχ ⟨a', l2 ha'.1, ha'.2⟩ (Submodule.subset_span (semisimple_of₂ hS ha'))
  refine hψ0 ((hpi k f.n ω ψ ψ ψ f.pos hω (hAu ψ (l1 hψ.1)) (hAu ψ (l1 hψ.1)) (hAu ψ (l1 hψ.1))).2.2.2.2.1
    (Submodule.span_induction (p := fun a _ => TranslatedInnerProduct a ψ 1 = 0) ?_ (by simp [TranslatedInnerProduct, per]) (fun a a' ha ha' e e' => ?_) (fun c a ha e => ?_) hψ.1))
  · rintro _ ⟨y, hy, rfl⟩
    have hb : (fun g => ψ (g * y⁻¹)) ∈ spn {v} ψ := Submodule.subset_span ⟨y⁻¹, ⟨by rw [map_inv, hy.1, inv_one], fun u hu => by rw [map_inv, hy.2 u hu, inv_one]⟩, rfl⟩
    have := (hpi k f.n ω χ.1 χ.1 (fun g => ψ (g * y⁻¹)) f.pos hω (hAu _ χ.2.1) (hAu _ χ.2.1) (hAu _ (l2 hb))).2.2.2.2.2 y 1
    simp only [mul_one, mul_inv_cancel, mul_inv_cancel_right] at this
    rw [this]; exact g0 _ hb
  · rw [p1 a a' ψ (l1 ha) (l1 ha') (l1 hψ.1), e, e', add_zero]
  · rw [p2 c a ψ (l1 ha) (l1 hψ.1), e, mul_zero]

variable {F : CuspEigenformOfRank k m} {L : Loc F v} (B : L.Base) (O : L.Ops)
include B
theorem lt1 {l : ℕ} (h : 0 < l) : ‖L.ϖ.val ^ l‖ < 1 := B.pow l ▸ inv_lt_one_of_one_lt₀ (one_lt_pow₀ B.q1 h.ne')
theorem lev {φ} (h : F.V φ) : ∃ M : (Ad k)ˣ, ‖pv v M.val‖ ≤ 1 ∧ Lev {v} M φ := by
  obtain ⟨l, a⟩ := (B.lev φ h).exists
  obtain ⟨M, -, e⟩ := s_LocalZetaFunction_modulusWithGivenComponent k v _ (p0 l) (p1 B l)
  exact ⟨M, e ▸ p1 B l, (s_LocalZetaFunction_levelIffLocalLevel ..).2 (e ▸ a)⟩
theorem aut {φ} (h : F.V φ) : Continuous φ ∧ IsInvariantRationalUnipotentFromRow (m + 1) φ := let ⟨_, _, a⟩ := B.au; ⟨(a φ h).1.1, (a φ h).2.1⟩

theorem span (U) (hU : F.Stable v U) (φ) (h : φ ∈ U) : φ ∈ Submodule.span ℂ {ψ | ∃ E ≤ U, F.Simple v E ∧ ψ ∈ E} := by
  obtain ⟨M, M1, l⟩ := lev B (hU φ h).1
  obtain rfl | c := (hU φ h).1
  · exact zero_mem _
  have := Submodule.mem_map_of_mem (f := Submodule.subtype _) ((span_simple_vectors_eq_top c M1).ge (Submodule.mem_top (x := ⟨φ, (B.local_span_stable φ (.inr c)).1, l⟩)))
  rw [Submodule.map_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨⟨x, hx⟩, s, rfl⟩
  have u := B.spanLeOfStable U hU φ h hx.1
  obtain rfl | c := (hU x u).1
  · exact zero_mem _
  exact Submodule.subset_span ⟨_, B.spanLeOfStable U hU x u, ⟨x, M, c, M1, s, rfl⟩, (B.local_span_stable x (.inr c)).1⟩

theorem point {φ} (h : InCuspidalClass F.f φ) : ∃ y x, gv v y = 1 ∧ co L.c 0 φ (y * finitePlaceEmbedding v x) ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 fun e => h.1.ne (B.eq_zero_of_whittaker_eq_zero _ L.un.1 φ (.inr h) e)
  exact ⟨g * finitePlaceEmbedding v (gv v g)⁻¹, gv v g, by rw [map_mul, ((adelicAnalysis_aux_three_holds k _).jF v _).2.1, mul_inv_cancel], by rwa [map_inv, inv_mul_cancel_right]⟩

include O
theorem e_mem (l) {U} (hU : F.Stable v U) {φ} (h : φ ∈ U) : L.e l φ ∈ U :=
  U.smul_mem _ (B.spanLeOfStable U hU φ h (O.lin _ (O.ft l).1 _ (O.ft l).1 φ φ 0 0 (hU φ h).1 (hU φ h).1).1)

theorem level {U} (hU : F.Stable v U) {φ} (h : φ ∈ U) {y} (hy : gv v y = 1) (ne : co L.c 0 φ y ≠ 0) : ∃ l, ∃ φ ∈ U, φ ≠ 0 ∧ Fix v l φ := by
  obtain ⟨M, -, l⟩ := lev B (hU φ h).1
  obtain ⟨ν, on, nf⟩ := s_LocalLevelBound_St_nf k v m L.c M L.ϖ L.un L.unif
  obtain ⟨⟨kh, -⟩, e⟩ := nf φ (aut B (hU φ h).1).1 (aut B (hU φ h).1).2 l
  have u : act ν φ ∈ U := B.spanLeOfStable U hU φ h (by
    rw [show act ν φ = ∑ y ∈ ν.support, ν y • fun g => φ (g * y) from funext fun g => by simp [act, Finsupp.sum]]
    exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, on y hy, rfl⟩))
  rw [← e y hy] at ne
  generalize act ν φ = ψ at *
  have V := (hU ψ u).1
  obtain ⟨l, a, l0⟩ := ((B.lev ψ V).and (eventually_gt_atTop 0)).exists
  obtain ⟨ν, s, o, e⟩ := O.mean l _ (p0 (L := L) l)
  refine ⟨l, _, e_mem B O l hU u, fun z => ne ?_, (O.proj l ψ).1⟩
  have : co L.c 0 (L.e l ψ) y = co L.c 0 ψ y := by
    rw [e ψ a, aJ, s_RecurrencesAndSeparation_St_coL k _ _ _ _ _ (aut B V).1, ← aJ, heckeAct_apply, ← one_mul (co L.c 0 ψ y), ← o, Finsupp.sum_mul]
    refine Finset.sum_congr rfl fun κ hκ => congrArg _ ?_
    obtain ⟨x, A, z, ρ, x1, hA, hz, hρ, rfl⟩ := split (p0 l) (lt1 B l0) (s κ hκ).1 (s κ hκ).2
    have : R v (up m.le_succ A * (blockScalarDiagonal (m + 1) z * row ρ)) ψ = ψ := funext fun g => by
      rw [R, map_mul, map_mul, ← mul_assoc, ← mul_assoc, a _ (row_kl (p1 B l) hρ), a _ hz, ← LocalRayVector.blockEmbed_localInclusion, kh A hA]
    have w := congrFun (B.whittaker_translate L.c (up m.le_succ A * (blockScalarDiagonal (m + 1) z * row ρ)) ψ) y
    rw [this] at w
    rw [mul_assoc, map_mul, ← mul_assoc, LocalLevelBoundColumnInvariance.eqv s_converseTheoremPreliminaries_St_base s_EisensteinSums_St_coC (aut B V).1 (aut B V).2 hy
      (LocalHeckeEigenvalue₂.uni_col reductionTheory_matrix_holds _ x), LocalLevelBoundColumnInvariance.psi_col s_converseTheoremPreliminaries_St_base L.un x1, one_mul, w, R]
  obtain ⟨W, hW⟩ := B.existsWhittakerLinearMap L.c
  rw [← this, z, ← hW 0 (.inl rfl), map_zero, Pi.zero_apply]
end Simple

open Ops Simple in
theorem s_simple (base : St_base) (ops : St_ops) : St_simple := fun k _ _ _ m F v L => by
  have B := base k m F v L
  have O := ops k m F v L
  refine ⟨⟨span B, fun E hE => ?_⟩, fun U hU l φ h fx => ?_⟩
  · have S := (B.simple E hE).2.1
    obtain ⟨φ, M, c, M1, s, rfl⟩ := hE
    obtain ⟨y₀, x₀, y1, ne⟩ := point B c
    obtain ⟨w, κ, f⟩ := s_LocalZetaFunction_St_fk1 k v F.f φ M c M1 s
    obtain ⟨w, κ, f, f'⟩ := s_LocalZetaFunction_factorizationUnderCharacterScaling k v _ L.c φ w κ L.un.1 (aut B (.inr c)).1 (aut B (.inr c)).2 f
    refine ⟨⟨y₀, fun y => κ y / κ y₀, y1, fun ψ h y x hy => ?_⟩, level B O S ((S φ (B.local_span_stable φ (.inr c)).1).2 x₀) y1 (by rwa [B.whittaker_translate])⟩
    obtain ⟨ν, rfl⟩ := (B.mem _ _).1 h
    rw [f, f'] at ne
    have := right_ne_zero_of_mul ne
    rw [aJ, s_RecurrencesAndSeparation_St_coL k _ _ _ _ _ (aut B (.inr c)).1, ← aJ, heckeAct_apply, heckeAct_apply, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [f, f', map_mul, hy, y1]
    field_simp
  · have u : Submodule.span ℂ {ψ | ∃ E ≤ U, F.Simple v E ∧ ψ ∈ E} ≤ U := Submodule.span_le.2 fun ψ ⟨_, a, _, b⟩ => a b
    have lin := fun φ φ' b h h' => (O.lin _ (O.ft l).1 _ (O.ft l).1 φ φ' 0 b h h').2.2
    have z : L.T (L.LevelIndicator₂ l) 0 0 = 0 := LocalGammaSpanEigenrelation.ioZ ..
    rw [← (O.proj l φ).2 fx]
    refine Submodule.span_induction (s := {ψ | ∃ E ≤ U, F.Simple v E ∧ ψ ∈ E}) (p := fun a _ => L.e l a ∈ Submodule.span ℂ {ψ | Fix v l ψ ∧ ∃ E ≤ U, F.Simple v E ∧ ψ ∈ E})
      (fun ψ ⟨E, a, b, c⟩ => Submodule.subset_span ⟨(O.proj l ψ).1, E, a, b, e_mem B O l (B.simple E b).2.1 c⟩)
      ?_ (fun a a' ha ha' e e' => ?_) (fun c a ha e => ?_) (span B U hU φ h)
    · rw [Loc.e, z, smul_zero]; exact zero_mem _
    · rw [Loc.e, ← one_smul ℂ a, lin _ _ _ (hU a (u ha)).1 (hU a' (u ha')).1, one_smul, smul_add]; exact add_mem e e'
    · rw [Loc.e, ← add_zero (c • a), lin _ _ _ (hU a (u ha)).1 (.inl rfl), z, add_zero, smul_comm]; exact Submodule.smul_mem _ _ e

end GeneralLinearForms.Newforms
