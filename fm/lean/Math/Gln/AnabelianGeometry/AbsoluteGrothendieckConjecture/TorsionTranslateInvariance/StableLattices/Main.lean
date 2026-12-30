import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.StableLattices.AlgebraicStableLattices

namespace AbsoluteGrothendieck.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

theorem steps_exist_of_inputs (p : ℕ) [Fact p.Prime] : StepEx_Top p := by
  classical
  intro hEx hEmb hPairStatement X A M z hz k
  obtain ⟨homM, -⟩ := isHom_and_surjective_abelianisation M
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
  have hsym : ∀ v ∈ M.V, ∃ y : Sym M' M', y.Conj v := fun v hv => (hPairStatement.2 X M').1 v hM'full (hnorm v hv)
  haveI hN : (M'.V.subgroupOf M.V).Normal :=
    ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact (hnorm g g.2 n).mp hn⟩
  haveI : Finite (M.V ⧸ M'.V.subgroupOf M.V) := by
    refine Subgroup.quotient_finite_of_isOpen' M.V _ M.ex.1 ?_
    rw [Subgroup.coe_subgroupOf]
    exact M'.ex.1.preimage continuous_subtype_val
  letI : Fintype (M.V ⧸ M'.V.subgroupOf M.V) := Fintype.ofFinite _
  have hC := actionClosedPredicate_isAlgebraicFormOnOpen₆ (A := A) (hsym := hsym) hU1 hU1m hnorm
  have hzP : ∀ i, isAlgebraicFormOnOpen A M' U1 (z1.c i) := fun i => ⟨U1, hU1, le_rfl, fun u hu v hv => (hU1e u hu v hv).2 i⟩
  have hPW : ∀ x, isAlgebraicFormOnOpen A M' U1 x → x ∈ Submodule.span ℂ_[p] (Set.range z1.c) :=
    fun x hx => (hspan z1).1 x (weight_one_of_isAlgebraicFormOnOpen₆ x hx)
  obtain ⟨c, ι, hcι, hcli, hcP, hcA⟩ := exists_stable_basis_block_matrices hC z1.c z1.c_ind hzP hPW (fun j => formPullback π (z.c j))
    (linearIndependent_formPullback₄ hVk hπ z) (isAlgebraicFormOnOpen_formPullback₄ A hVk hπ z hz hU1 hU1m) (fun g j => conjQuotientFormAction_formPullback₃ (hsym := hsym) hVk hπ hnorm z g j)
  obtain ⟨G'⟩ := hEx.2.1 (M'.d + 1)
  obtain ⟨φ, hφn, hφio, hφθ⟩ := exists_gaussField_isometric_embedding hEmb z.G G' ι
  let z' : Pt M' := ⟨c, fun l => weight_one_of_isAlgebraicFormOnOpen₆ _ (hcP l), hcli, G'⟩
  let s : Step z z' :=
    { k := k, hV := hVk, π := π, hπ := hπ, ι := ι
      hc := fun j a => by
        show form (c (ι j)) a = _
        rw [hcι j, formPullback_form]
      φ := φ, φ_norm := hφn, mapCompEmbedding := hφio, φ_θ := hφθ }
  refine ⟨M', z', s, rfl, hM'full, ?_, fun _ => ?_⟩
  · obtain ⟨U, hU, hUl, hUe⟩ := exists_common_open_form_equivariant₂ hU1 c hcP
    exact ⟨U, hU, fun u hu v hv => ⟨hU1m u (hUl hu) v hv, fun j => hUe u hu v hv j⟩⟩
  · intro v hv
    obtain ⟨y, hy⟩ := hsym v hv
    obtain ⟨A0, A0', h1, h2, h3, h4, hblk, heq⟩ := hcA (QuotientGroup.mk ((⟨v, hv⟩ : M.V)⁻¹))
    refine ⟨y, A0, hy, ⟨h1, ⟨A0', h2, h3, h4⟩, fun l a => ?_⟩, hblk⟩
    have e1 : ∀ x : ℂ_[p], (1 : padicAbsGaloisGroup p) • x = x := fun x => one_smul _ x
    show form (c l) (y.q a) = chi p y.σ * ∑ j, A0 l j * y.σ • form (c j) a
    rw [hy.1, chi_padicAbsGaloisGroup_one, one_mul, symmetry_eq_conjLatticeMap (hsym := hsym) ⟨v, hv⟩ y hy a]
    simp only [e1]
    have e2 := heq l
    rw [conjQuotientFormAction_mk, inv_inv] at e2
    rw [← formPullback_form, e2, form_sum_left₂]
    simp only [form_smul_left₂]

end
end AbsoluteGrothendieck.W72.Sex
