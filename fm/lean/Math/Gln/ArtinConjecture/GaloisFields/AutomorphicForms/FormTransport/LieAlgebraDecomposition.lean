import Gln.ArtinConjecture.GaloisFields.Statements.HarmonicForms.Transport
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.Exponential
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGaloisProofs.CartanDecompositionInjectivity
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

theorem exp_inj {n : ℕ} {W H : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ t : ℝ, NormedSpace.exp (t • W) = NormedSpace.exp (t • H)) : W = H := by
  have h1 := hasDerivAt_exp_smul_const W (0 : ℝ)
  have h2 := hasDerivAt_exp_smul_const H (0 : ℝ)
  have h3 := h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => (h u).symm)
  simpa using h3.unique h2

theorem exp_conj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (t : ℝ) :
    (NormedSpace.exp (t • H)).map (starRingEnd ℂ) = NormedSpace.exp (t • Hᵀ) := by
  rw [← Matrix.transpose_smul, Matrix.exp_transpose]
  have : (NormedSpace.exp (t • H))ᴴ = NormedSpace.exp (t • H) := by
    rw [← Matrix.exp_conjTranspose]; simp [Matrix.conjTranspose_smul, hH]
  conv_rhs => rw [← this]
  ext a b
  simp [Matrix.conjTranspose_apply]

theorem span_range_Yv (n : ℕ) : Submodule.span ℂ (Set.range (Sy.HermitianBasisMatrix₂ (n := n))) = ⊤ := by
  refine eq_top_iff.2 fun M _ => ?_
  have herm : ∀ H : Matrix (Fin n) (Fin n) ℂ, Hᴴ = H → H ∈ Submodule.span ℂ (Set.range (Sy.HermitianBasisMatrix₂ (n := n))) := by
    intro H hH
    rw [← Sy.sum_ip_smul_Yv_of_hermitian hH]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [← Complex.coe_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hM : M = (2 : ℂ)⁻¹ • (M + Mᴴ) + (-(Complex.I / 2)) • (Complex.I • (M - Mᴴ)) := by
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    linear_combination ((1 : ℂ) / 2 * (M a b - Mᴴ a b)) * Complex.I_mul_I
  rw [hM]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (herm _ ?_)) (Submodule.smul_mem _ _ (herm _ ?_))
  · simp [add_comm]
  · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    simp [sub_eq_add_neg, add_comm]

variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ}
variable {j : DworkFamily.St.Qb →+* ℂ} {M : ArtinGalois.HarmonicCochainModel.CohomologyModelData D Uw S A}
  {ι : ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n × AutomorphicCohomology.GfN D.K M.n ≃* RamanujanSelberg.G D.K D.N} {Yf : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ComplexLieAlgebraCoordinates D}

variable (D) in
def E (ι0 : D.K →+* ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ →ₗ[ℂ] ComplexLieAlgebraCoordinates D :=
  LinearMap.single ℂ (fun _ => Matrix (Fin D.N) (Fin D.N) ℂ) ι0 -
    LinearMap.single ℂ (fun _ => Matrix (Fin D.N) (Fin D.N) ℂ) (cj D ι0)

theorem E_apply (ι0 κ : D.K →+* ℂ) (X : Matrix (Fin D.N) (Fin D.N) ℂ) :
    E D ι0 X κ = (if κ = ι0 then X else 0) - (if κ = cj D ι0 then X else 0) := by
  simp [E, Pi.single_apply]

theorem embedding_eq_of_place_eq {ι0 ι1 : D.K →+* ℂ} (h0 : Phi D j ι0) (h1 : Phi D j ι1) (h : plQ (D := D) ι1 = plQ (D := D) ι0) :
    ι1 = ι0 := by
  have h' : InfinitePlace.mk ι1 = InfinitePlace.mk ι0 := congrArg Subtype.val h
  rcases InfinitePlace.mk_eq_iff.1 h' with e | e
  · exact e
  · exfalso
    rw [← ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_eq_conjugate] at e
    exact (ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j ι1).1 h1 (by rw [e]; exact h0)

theorem conjTranspose_Yf_conj_eq_neg (hY : IsBasisVectorTransport j M ι Yf) (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) {ι' : D.K →+* ℂ} (hp : Phi D j ι') :
    (Yf i (cj D ι'))ᴴ = -(Yf i ι') := by
  have h := (hY i 0).2
  refine Matrix.ext fun a b => ?_
  have h' : Y2 D j (Yf i) ⟨ι', hp⟩ a b = 0 := by rw [h]; rfl
  simp only [Y2, Matrix.add_apply] at h'
  rw [Matrix.neg_apply]
  exact eq_neg_of_add_eq_zero_right ((div_eq_zero_iff.1 h').resolve_right (by simp))

theorem rl_smul_Y1_Yf_eq_smul_Yf (hY : IsBasisVectorTransport j M ι Yf) (i : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) (t : ℝ) {ι' : D.K →+* ℂ} (hp : Phi D j ι') :
    rl D j (t • Y1 D j (Yf i)) ι' = t • Yf i ι' := by
  refine Matrix.ext fun a b => ?_
  simp only [rl, dif_pos hp, Matrix.of_apply, Pi.smul_apply, Y1, conjTranspose_Yf_conj_eq_neg hY i hp, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.neg_apply]
  congr 1
  ring

def rd (n : ℕ) (s : Bool) : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  if s then LinearEquiv.refl ℂ _ else Matrix.transposeLinearEquiv (Fin n) (Fin n) ℂ ℂ

theorem exists_sign_Yf_apply_eq_ite (hY : IsBasisVectorTransport j M ι Yf) (hi : IsStandardIdentification j M ι) :
    ∃ sg : (D.K →+* ℂ) → Bool, ∀ (l : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I) (a : Sy.ιP (M.n + 1)) (ι' : D.K →+* ℂ),
      Phi D j ι' → Yf (toLex ⟨l, a⟩) ι' = if plQ (D := D) ι' = l
        then (Matrix.reindexLinearEquiv ℂ ℂ (finCongr M.hN) (finCongr M.hN)).symm (rd _ (sg ι') (Sy.HermitianBasisMatrix₂ a))
        else 0 := by
  obtain ⟨sg, hsg⟩ := hi.inf
  refine ⟨sg, fun l a ι' hp => ?_⟩
  let r : Matrix (Fin D.N) (Fin D.N) ℂ ≃ₐ[ℂ] Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ (finCongr M.hN)
  let H : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ := if plQ (D := D) ι' = l then rd _ (sg ι') (Sy.HermitianBasisMatrix₂ a) else 0
  have key : r (Yf (toLex ⟨l, a⟩) ι') = H := by
    refine exp_inj fun t => ?_
    have h1 := hsg ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)) t) ι' hp
    rw [(hY (toLex ⟨l, a⟩) t).1] at h1
    have h2 := congrArg (fun u : GL (Fin (M.n + 1)) ℂ => (u : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ)) h1
    have hs := (Classical.epsilon_spec (ArtinGaloisProofs.CochainHeckeDifferential.ex_exists D j (t • Y1 D j (Yf (toLex ⟨l, a⟩))))).2 ι'
    change r (twistedInfiniteCoordinate D j ι' (ex D j (t • Y1 D j (Yf (toLex ⟨l, a⟩)))) : Matrix (Fin D.N) (Fin D.N) ℂ) = _ at h2
    change (twistedInfiniteCoordinate D j ι' (ex D j (t • Y1 D j (Yf (toLex ⟨l, a⟩)))) : Matrix (Fin D.N) (Fin D.N) ℂ) = _ at hs
    replace hs := hs.trans (congrArg NormedSpace.exp (rl_smul_Y1_Yf_eq_smul_Yf hY (toLex ⟨l, a⟩) t hp))
    rw [hs] at h2
    have hc : Continuous r := r.toLinearMap.continuous_of_finiteDimensional
    have hm : r (NormedSpace.exp (t • Yf (toLex ⟨l, a⟩) ι')) = NormedSpace.exp (t • r (Yf (toLex ⟨l, a⟩) ι')) := by
      refine (NormedSpace.map_exp r hc _).trans (congrArg NormedSpace.exp ?_)
      exact r.toLinearMap.map_smul_of_tower t _
    rw [← hm, h2]
    let g1 : GL (Fin (M.n + 1)) ℂ := (complexGLSymmetricSpace (M.n + 1)).ex ((complexGLSymmetricSpace (M.n + 1)).Y a) t
    have hpi : (ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).ex ((ArtinGalois.ArchimedeanStandardDatum.SymmetricSpaceGL₂ D.K M.n).Y (toLex ⟨l, a⟩)) t (plQ (D := D) ι') =
        if plQ (D := D) ι' = l then g1 else 1 := by
      refine (congrFun (Sym.pi_ex_Y (fun _ : (ArtinGalois.ArchimedeanStandardDatum.A0 D.K M.n).I => complexGLSymmetricSpace (M.n + 1)) (-1) (Or.inr rfl)
        (UnitaryBaseChange.generalLinearSymmetricSpace_sign (M.n + 1) _) l a t) (plQ (D := D) ι')).trans ?_
      by_cases hl : plQ (D := D) ι' = l
      · subst hl; rw [if_pos rfl]; exact Pi.mulSingle_eq_same _ _
      · rw [if_neg hl]; exact Pi.mulSingle_eq_of_ne hl _
    have hv : (g1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ) = NormedSpace.exp (t • Sy.HermitianBasisMatrix₂ a) :=
      (complexGLSymmetricSpace (M.n + 1)).r_ex ((complexGLSymmetricSpace (M.n + 1)).Y a) t
    rw [hpi]
    simp only [H, rd]
    split_ifs
    · exact hv
    · simp [NormedSpace.exp_zero]
    · show (g1 : Matrix (Fin (M.n + 1)) (Fin (M.n + 1)) ℂ).map (starRingEnd ℂ) = _
      rw [hv, exp_conj (Sy.hermitian_conjTranspose_Yv a)]
      rfl
    · simp [NormedSpace.exp_zero]
  have key' : (Matrix.reindexLinearEquiv ℂ ℂ (finCongr M.hN) (finCongr M.hN)) (Yf (toLex ⟨l, a⟩) ι') = H := key
  rw [← (Matrix.reindexLinearEquiv ℂ ℂ (finCongr M.hN) (finCongr M.hN)).symm_apply_apply (Yf (toLex ⟨l, a⟩) ι'), key']
  simp only [H]
  split_ifs <;> simp

theorem hermitian_conjTranspose_rd_Yv {n : ℕ} (s : Bool) (a : Sy.ιP n) : (rd n s (Sy.HermitianBasisMatrix₂ a))ᴴ = rd n s (Sy.HermitianBasisMatrix₂ a) := by
  cases s
  · show ((Sy.HermitianBasisMatrix₂ a)ᵀ)ᴴ = (Sy.HermitianBasisMatrix₂ a)ᵀ
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, Sy.hermitian_conjTranspose_Yv]
  · exact Sy.hermitian_conjTranspose_Yv a

theorem E_mem (hY : IsBasisVectorTransport j M ι Yf) (hi : IsStandardIdentification j M ι) (ι0 : D.K →+* ℂ) (X : Matrix (Fin D.N) (Fin D.N) ℂ) :
    E D ι0 X ∈ Submodule.span ℂ (Set.range Yf) := by
  have hcc := ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_conjEmbedding₃ D
  have main : ∀ ι0, Phi D j ι0 → ∀ X, E D ι0 X ∈ Submodule.span ℂ (Set.range Yf) := by
    intro ι0 h0 X
    obtain ⟨sg, hsg⟩ := exists_sign_Yf_apply_eq_ite hY hi
    let f := (E D ι0).comp ((rd (M.n + 1) (sg ι0)).trans
      (Matrix.reindexLinearEquiv ℂ ℂ (finCongr M.hN) (finCongr M.hN)).symm).toLinearMap
    have hf : ∀ a, f (Sy.HermitianBasisMatrix₂ a) = Yf (toLex ⟨plQ (D := D) ι0, a⟩) := by
      intro a
      set W := (Matrix.reindexLinearEquiv ℂ ℂ (finCongr M.hN) (finCongr M.hN)).symm (rd _ (sg ι0) (Sy.HermitianBasisMatrix₂ a)) with hW
      have hWh : Wᴴ = W := by
        rw [hW]
        simp [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, hermitian_conjTranspose_rd_Yv]
      show E D ι0 W = _
      have hph : ∀ κ, Phi D j κ → E D ι0 W κ = Yf (toLex ⟨plQ (D := D) ι0, a⟩) κ := by
        intro κ hκ
        have hne : κ ≠ cj D ι0 := fun e => (ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j ι0).1 h0 (e ▸ hκ)
        erw [E_apply, hsg (plQ (D := D) ι0) a κ hκ]
        rw [if_neg hne, sub_zero]
        by_cases e : κ = ι0
        · subst e; rw [if_pos rfl, if_pos rfl]
        · rw [if_neg e, if_neg fun hh => e (embedding_eq_of_place_eq h0 hκ hh)]
      funext κ
      by_cases hκ : Phi D j κ
      · exact hph κ hκ
      · have hq : Phi D j (cj D κ) := not_not.1 ((ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j κ).not.1 hκ)
        have h2 := conjTranspose_Yf_conj_eq_neg hY (toLex ⟨plQ (D := D) ι0, a⟩) hq
        rw [hcc, ← hph _ hq] at h2
        rw [← Matrix.conjTranspose_conjTranspose (Yf _ κ), h2, E_apply, E_apply]
        have e1 : cj D κ = ι0 ↔ κ = cj D ι0 := ⟨fun e => by rw [← e, hcc], fun e => by rw [e, hcc]⟩
        have e2 : cj D κ = cj D ι0 ↔ κ = ι0 := ⟨fun e => by rw [← hcc κ, e, hcc], fun e => by rw [e]⟩
        simp only [e1, e2]
        split_ifs <;> simp [hWh]
    have hle : Submodule.span ℂ (Set.range (Sy.HermitianBasisMatrix₂ (n := M.n + 1))) ≤ (Submodule.span ℂ (Set.range Yf)).comap f := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      show f (Sy.HermitianBasisMatrix₂ a) ∈ Submodule.span ℂ (Set.range Yf)
      rw [hf]; exact Submodule.subset_span ⟨_, rfl⟩
    rw [span_range_Yv] at hle
    have := hle (Submodule.mem_top : ((rd (M.n + 1) (sg ι0)).trans
      (Matrix.reindexLinearEquiv ℂ ℂ (finCongr M.hN) (finCongr M.hN)).symm).symm X ∈ ⊤)
    rwa [Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
  by_cases h : Phi D j ι0
  · exact main ι0 h X
  · have hq : Phi D j (cj D ι0) := not_not.1 ((ArtinGaloisProofs.CochainHeckeDifferential.phi_xor D j ι0).not.1 h)
    have e : E D ι0 X = -E D (cj D ι0) X := by
      funext κ; rw [Pi.neg_apply, E_apply, E_apply, hcc]; abel
    rw [e]; exact Submodule.neg_mem _ (main _ hq X)

theorem decomp (hY : IsBasisVectorTransport j M ι Yf) (hi : IsStandardIdentification j M ι) (Z : ComplexLieAlgebraCoordinates D) : ∃ (Kp : ComplexLieAlgebraCoordinates D) (c : ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n → ℂ),
    (∀ κ, Kp (cj D κ) = Kp κ) ∧ Z = Kp + ∑ i, c i • Yf i := by
  have hcc := ArtinGaloisProofs.CochainHeckeDifferential.conjEmbedding_conjEmbedding₃ D
  let P : ComplexLieAlgebraCoordinates D := fun κ => (2 : ℂ)⁻¹ • (Z κ - Z (cj D κ))
  have hP : P = ∑ ι0, (2 : ℂ)⁻¹ • E D ι0 (Z ι0) := by
    funext κ
    have e : ∀ ι0, κ = cj D ι0 ↔ cj D κ = ι0 := fun ι0 => ⟨fun e => by rw [e, hcc], fun e => by rw [← e, hcc]⟩
    simp only [P, Finset.sum_apply, Pi.smul_apply, E_apply, e, ← Finset.smul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hm : P ∈ Submodule.span ℂ (Set.range Yf) := by
    rw [hP]; exact Submodule.sum_mem _ fun ι0 _ => Submodule.smul_mem _ _ (E_mem hY hi ι0 _)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hm
  refine ⟨Z - P, c, fun κ => ?_, by rw [hc, sub_add_cancel]⟩
  simp only [Pi.sub_apply, P, hcc]
  module

end ArtinGaloisProofs.CartanDecompositionInjectivity
