import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.PullbackForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.SplittingComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.LatticeConjugation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {π : M'.B →ₗ[ℤ_[p]] M.B}

theorem ab_pow_of_isHom_atEveryPrime {V : Subgroup X.F} {h : ℕ} {ab : X.F → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p V fun y => ab y i)
    {v : X.F} (hv : v ∈ V) (n : ℕ) : ab (v ^ n) = n • ab v := by
  induction n with
  | zero => simp [abelianization_coords_map_one hab]
  | succ n ih => rw [pow_succ, isHom_apply_mul hab (V.pow_mem hv n) hv, ih, succ_nsmul]

theorem linearIndependent_formPullback₃_atEveryPrime {k : ℕ} (hVk : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) (z : PtAtEveryPrime M) :
    LinearIndependent ℂ_[p] fun j => formPullback π (z.c j) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hc : ∑ j, g j • z.c j = 0 := by
    apply form_ext₂
    intro b
    rw [form_zero_left₂]
    obtain ⟨v, hv, rfl⟩ := (isHom_ab_and_ab_surjective_atEveryPrime M).2 b
    have hw : v ^ (p ^ k) ∈ M'.V := by
      rw [hVk]
      refine ⟨M.V.pow_mem hv _, fun i => ?_⟩
      rw [ab_pow_of_isHom_atEveryPrime (isHom_ab_and_ab_surjective_atEveryPrime M).1 hv, Pi.smul_apply, nsmul_eq_mul]
      push_cast
      exact dvd_mul_right _ _
    have e1 : form (∑ j, g j • z.c j) (π (M'.ab (v ^ (p ^ k)))) = 0 := by
      have : formPullback π (∑ j, g j • z.c j) = ∑ j, g j • formPullback π (z.c j) := by
        change (formPullbackLin π) _ = ∑ j, g j • (formPullbackLin π) (z.c j)
        rw [map_sum]
        simp only [map_smul]
      rw [← formPullback_form, this, hg, form_zero_left₂]
    rw [← hπ _ hw, ab_pow_of_isHom_atEveryPrime (isHom_ab_and_ab_surjective_atEveryPrime M).1 hv, ← Nat.cast_smul_eq_nsmul ℤ_[p], form_smul_right₂] at e1
    have hne : GaussFieldAbelConverse.zc p ((p ^ k : ℕ) : ℤ_[p]) ≠ 0 := by
      rw [map_natCast]
      exact_mod_cast pow_ne_zero k (Fact.out : p.Prime).ne_zero
    exact (mul_eq_zero.mp e1).resolve_left hne
  exact Fintype.linearIndependent_iff.mp z.c_ind g hc

theorem isAlgebraicFormOnOpen_formPullback₂_atEveryPrime {k : ℕ} (A : ArithAtEveryPrime X.toBaseAtEveryPrime) (hVk : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (z : PtAtEveryPrime M) (hz : z.Alg A) {U1 : Subgroup (padicAbsGaloisGroup p)} (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V) (j : Fin (M.d + 1)) :
    isAlgebraicFormOnOpenAtEveryPrime A M' U1 (formPullback π (z.c j)) := by
  obtain ⟨Uz, hUz, hUze⟩ := hz
  refine ⟨Uz ⊓ U1, hUz.inter hU1, inf_le_right, fun u hu v hv => ?_⟩
  have hv' := hU1m u (Subgroup.mem_inf.mp hu).2 v hv
  have hvM : v ∈ M.V := ((hVk v).mp hv).1
  rw [formPullback_form, formPullback_form, ← hπ _ hv', ← hπ _ hv]
  exact (hUze u (Subgroup.mem_inf.mp hu).1 v hvM).2 j

theorem conjQuotientFormAction_formPullback₂_atEveryPrime {k : ℕ} (hVk : M.IsModPowerKernel k M'.V) (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    {hsym : ∀ v ∈ M.V, ∃ y : SymAtEveryPrime M' M', y.Conj v} (hnorm : ∀ v ∈ M.V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V)
    [(M'.V.subgroupOf M.V).Normal] (z : PtAtEveryPrime M) (g : M.V ⧸ M'.V.subgroupOf M.V) (j : Fin (M.d + 1)) :
    conjQuotientFormActionAtEveryPrime hsym hnorm g (formPullback π (z.c j)) = formPullback π (z.c j) := by
  induction g using QuotientGroup.induction_on with
  | H v =>
    rw [conjQuotientFormAction_mk_atEveryPrime, formPullback_comp₂]
    congr 1
    apply LinearMap.ext
    intro a
    obtain ⟨x, hx, rfl⟩ := (isHom_ab_and_ab_surjective_atEveryPrime M').2 a
    have hxM : x ∈ M.V := ((hVk x).mp hx).1
    rw [LinearMap.comp_apply, conjLatticeMap_ab₂_atEveryPrime _ x hx, ← hπ _ ((hnorm _ (v⁻¹).2 x).mp hx), ← hπ x hx,
      isHom_apply_conj₂ (isHom_ab_and_ab_surjective_atEveryPrime M).1 (v⁻¹).2 hxM]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_common_open_form_equivariant_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} {M' : ModAtEveryPrime X} {U1 : Subgroup (padicAbsGaloisGroup p)}
    (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p))) {N : ℕ} (c : Fin N → Fin M'.h → ℂ_[p])
    (hc : ∀ l, isAlgebraicFormOnOpenAtEveryPrime A M' U1 (c l)) :
    ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U →
      ∀ v ∈ M'.V, ∀ l, form (c l) (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (c l) (M'.ab v) := by
  classical
  suffices H : ∀ s : Finset (Fin N), ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M'.V, ∀ l ∈ s,
        form (c l) (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (c l) (M'.ab v) by
    obtain ⟨U, hU, hUl, hUe⟩ := H Finset.univ
    exact ⟨U, hU, hUl, fun u hu v hv l => hUe u hu v hv l (Finset.mem_univ l)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨U1, hU1, le_rfl, fun u _ v _ l hl => absurd hl (Finset.notMem_empty l)⟩
  | insert a s ha ih =>
    obtain ⟨U, hU, hUl, hUe⟩ := ih
    obtain ⟨Ua, hUa, -, hUae⟩ := hc a
    refine ⟨U ⊓ Ua, hU.inter hUa, inf_le_left.trans hUl, fun u hu v hv l hl => ?_⟩
    rcases Finset.mem_insert.mp hl with rfl | hl
    · exact hUae u (Subgroup.mem_inf.mp hu).2 v hv
    · exact hUe u (Subgroup.mem_inf.mp hu).1 v hv l hl

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology

noncomputable section

theorem stepExistence_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : StepEx_Top_atEveryPrime p := by
  classical
  intro hEx hEmb hPairStatement X A M z hz k
  obtain ⟨homM, -⟩ := isHom_ab_and_ab_surjective_atEveryPrime M
  have hV'open : IsOpen (modPPowKernelSubgroup M.V M.ab homM k : Set X.F) := isOpen_pPowDivisibleSubgroup homM k M.ex.1
  obtain ⟨M', hM'V, hM'full⟩ := (hEx.2.2.2 X).1 _ hV'open
  have hVk : M.IsModPowerKernel k M'.V := fun v => by rw [hM'V]; exact mem_pPowDivisibleSubgroup homM k v
  have hle : M'.V ≤ M.V := by rw [hM'V]; exact pPowDivisibleSubgroup_le homM k
  obtain ⟨-, -, -, hπex, -⟩ := (hEx.2.2.2 X).2.2 M
  obtain ⟨π, hπ⟩ := hπex M' hle hM'full
  obtain ⟨-, -, hyp534, -, hspan⟩ := (hEx.2.2.2 X).2.2 M'
  obtain ⟨z1, hz1⟩ := hyp534 A hM'full
  obtain ⟨U1, hU1, hU1e⟩ := hz1
  have hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V :=
    fun u hu v hv => (hU1e u hu v hv).1
  have hnorm : ∀ v ∈ M.V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V := by
    intro v hv w; rw [hM'V]; exact mem_pPowDivisibleSubgroup_iff_conj_mem homM k hv w
  have hsym : ∀ v ∈ M.V, ∃ y : SymAtEveryPrime M' M', y.Conj v := fun v hv => (hPairStatement.2 X M').1 v hM'full (hnorm v hv)
  haveI hN : (M'.V.subgroupOf M.V).Normal :=
    ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact (hnorm g g.2 n).mp hn⟩
  haveI : Finite (M.V ⧸ M'.V.subgroupOf M.V) := by
    refine Subgroup.quotient_finite_of_isOpen' M.V _ M.ex.1 ?_
    rw [Subgroup.coe_subgroupOf]
    exact M'.ex.1.preimage continuous_subtype_val
  letI : Fintype (M.V ⧸ M'.V.subgroupOf M.V) := Fintype.ofFinite _
  have hC := isAlgebraicFormOnOpen_actionClosed_atEveryPrime (A := A) (hsym := hsym) hU1 hU1m hnorm
  have hzP : ∀ i, isAlgebraicFormOnOpenAtEveryPrime A M' U1 (z1.c i) := fun i => ⟨U1, hU1, le_rfl, fun u hu v hv => (hU1e u hu v hv).2 i⟩
  have hPW : ∀ x, isAlgebraicFormOnOpenAtEveryPrime A M' U1 x → x ∈ Submodule.span ℂ_[p] (Set.range z1.c) :=
    fun x hx => (hspan z1).1 x (weight_one_of_isAlgebraicFormOnOpen₂_atEveryPrime x hx)
  obtain ⟨c, ι, hcι, hcli, hcP, hcA⟩ := exists_stable_basis_block_matrices hC z1.c z1.c_ind hzP hPW (fun j => formPullback π (z.c j))
    (linearIndependent_formPullback₃_atEveryPrime hVk hπ z) (isAlgebraicFormOnOpen_formPullback₂_atEveryPrime A hVk hπ z hz hU1 hU1m) (fun g j => conjQuotientFormAction_formPullback₂_atEveryPrime (hsym := hsym) hVk hπ hnorm z g j)
  obtain ⟨G'⟩ := hEx.2.1 (M'.d + 1)
  obtain ⟨φ, hφn, hφio, hφθ⟩ := exists_gaussField_isometric_embedding hEmb z.G G' ι
  let z' : PtAtEveryPrime M' := ⟨c, fun l => weight_one_of_isAlgebraicFormOnOpen₂_atEveryPrime _ (hcP l), hcli, G'⟩
  let s : StepAtEveryPrime z z' :=
    { k := k, hV := hVk, π := π, hπ := hπ, ι := ι
      hc := fun j a => by
        show form (c (ι j)) a = _
        rw [hcι j, formPullback_form]
      φ := φ, φ_norm := hφn, mapCompEmbedding := hφio, φ_θ := hφθ }
  refine ⟨M', z', s, rfl, hM'full, ?_, fun _ => ?_⟩
  · obtain ⟨U, hU, hUl, hUe⟩ := exists_common_open_form_equivariant_atEveryPrime hU1 c hcP
    exact ⟨U, hU, fun u hu v hv => ⟨hU1m u (hUl hu) v hv, fun j => hUe u hu v hv j⟩⟩
  · intro v hv
    obtain ⟨y, hy⟩ := hsym v hv
    obtain ⟨A0, A0', h1, h2, h3, h4, hblk, heq⟩ := hcA (QuotientGroup.mk ((⟨v, hv⟩ : M.V)⁻¹))
    refine ⟨y, A0, hy, ⟨h1, ⟨A0', h2, h3, h4⟩, fun l a => ?_⟩, hblk⟩
    have e1 : ∀ x : ℂ_[p], (1 : padicAbsGaloisGroup p) • x = x := fun x => one_smul _ x
    show form (c l) (y.q a) = chi p y.σ * ∑ j, A0 l j * y.σ • form (c j) a
    rw [hy.1, chi_padicAbsGaloisGroup_one, one_mul, sym_q_eq_conjLatticeMap₂_atEveryPrime (hsym := hsym) ⟨v, hv⟩ y hy a]
    simp only [e1]
    have e2 := heq l
    rw [conjQuotientFormAction_mk_atEveryPrime, inv_inv] at e2
    rw [← formPullback_form, e2, form_sum_left₂]
    simp only [form_smul_left₂]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.W72.Sex

end
