import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.BreuilKisinSubring
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BreuilKisinMatrixChain
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

def Θ : Ainf p →+* ℂ_[p] := (PadicComplexInt p).toSubring.subtype.comp (θ p)

theorem Θ_apply (y : Ainf p) : Θ y = ((θ p y : PadicComplexIntegers₃ p) : ℂ_[p]) := rfl

theorem galois_fixes_of_mem_wittSubring {K : PadicCoeffField p} {a : Ainf p} (ha : a ∈ WittResidueFieldSet K) {g : Γ p} (hg : g ∈ K.fixingSubgroup) :
    σA g a = a := WittVector.ext fun i => by
  show (WittVector.map (σF g) a).coeff i = a.coeff i
  rw [WittVector.map_coeff]
  exact (ha i).2 g hg

theorem theta_mem_of_mem_wittSubring (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {a : Ainf p} (ha : a ∈ WittResidueFieldSet K) :
    ∃ b : Qp p, b ∈ K ∧ Θ a = algebraMap (Qp p) ℂ_[p] b := by
  have fix : ∀ g ∈ K.fixingSubgroup, σC g (Θ a) = Θ a := fun g hg => by
    have := congrArg (fun y : PadicComplexIntegers₃ p => (y : ℂ_[p])) (θ_σA g a)
    rw [galois_fixes_of_mem_wittSubring ha hg] at this
    exact this.symm
  obtain ⟨b, hb, e⟩ := (tate K.fixingSubgroup K.fixingSubgroup_isOpen (Θ a)).1 fix
  refine ⟨b, ?_, e⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  exact (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => hb g hg

theorem theta_Sfr (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {π : Qp p} (hπ : π ∈ K) (hπ1 : ‖π‖ < 1)
    {u : Fl p} (hu : ((PreTilt.untilt u : PadicComplexIntegers₃ p) : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] π) {x : Ainf p}
    (hx : x ∈ Sfr K u) : ∃ b : Qp p, b ∈ K ∧ ‖b‖ ≤ 1 ∧ Θ x = algebraMap (Qp p) ℂ_[p] b := by
  obtain ⟨a, a1, a2⟩ := hx
  let f : K →ₗ[ℚ_[p]] ℂ_[p] :=
    (IsScalarTower.toAlgHom ℚ_[p] (Qp p) ℂ_[p]).toLinearMap ∘ₗ (IntermediateField.val K).toLinearMap
  have hc := (LinearMap.range f).closed_of_finiteDimensional
  choose b b1 b2 using fun i => theta_mem_of_mem_wittSubring K (a1 i)
  have hθt : Θ (tm u) = algebraMap (Qp p) ℂ_[p] π := by
    rw [Θ_apply, WittVector.fontaineTheta_teichmuller]; exact hu
  have mem : Θ x ∈ closure (LinearMap.range f : Set ℂ_[p]) := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hπ1
    obtain ⟨c, hc'⟩ := a2 N
    let s : K := ⟨∑ i ∈ Finset.range N, b i * π ^ i, sum_mem fun i _ => mul_mem (b1 i) (pow_mem hπ i)⟩
    refine ⟨f s, ⟨s, rfl⟩, ?_⟩
    have fs : f s = ∑ i ∈ Finset.range N, Θ (a i) * Θ (tm u) ^ i := by
      show algebraMap (Qp p) ℂ_[p] (∑ i ∈ Finset.range N, b i * π ^ i) = _
      simp only [map_sum, map_mul, map_pow, b2, hθt]
    have e : Θ x - f s = Θ (tm u) ^ N * Θ c := by
      have := congrArg Θ hc'
      simp only [map_sub, map_sum, map_mul, map_pow] at this
      rw [fs, this]
    rw [dist_eq_norm, e, norm_mul, norm_pow, hθt]
    have h1 : ‖algebraMap (Qp p) ℂ_[p] π‖ = ‖π‖ := PadicComplex.norm_extends _ _
    have h2 : ‖Θ c‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p c).2
    rw [h1]
    calc ‖π‖ ^ N * ‖Θ c‖ ≤ ‖π‖ ^ N * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ < ε := by rwa [mul_one]
  rw [hc.closure_eq] at mem
  obtain ⟨y, hy⟩ := mem
  refine ⟨y, y.2, ?_, hy.symm⟩
  have h1 : ‖algebraMap (Qp p) ℂ_[p] (y : Qp p)‖ = ‖(y : Qp p)‖ := PadicComplex.norm_extends _ _
  have h2 : ‖Θ x‖ ≤ 1 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p x).2
  rw [← h1]
  exact (congrArg norm hy).le.trans h2

def toE (E : PadicCoeffField p) : OE E →+* E where
  toFun a := ⟨a, a.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def sigO {E : PadicCoeffField p} (σ : Sg E) : OE E →+* ℂ_[p] :=
  (algebraMap (Qp p) ℂ_[p]).comp (σ.toRingHom.comp (toE E))

theorem embeddingIntegers_apply {E : PadicCoeffField p} (σ : Sg E) (a : OE E) :
    sigO σ a = algebraMap (Qp p) ℂ_[p] (σ ⟨a, a.2.1⟩) := rfl

theorem isTh_apply {E : PadicCoeffField p} {σ : Sg E} {f : IntegersTensorAinf E →+* ℂ_[p]} (hf : IsTh σ f) (a : OE E) (x : Ainf p) :
    f (a ⊗ₜ[ℤ_[p]] x) = sigO σ a * Θ x := hf a x

theorem isTh_const {E : PadicCoeffField p} {σ : Sg E} {f : IntegersTensorAinf E →+* ℂ_[p]} (hf : IsTh σ f) (a : OE E) :
    f (algebraMap (OE E) (IntegersTensorAinf E) a) = sigO σ a := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, isTh_apply hf,
    map_one, mul_one]

theorem th_breuilKisinCoeffSubmodule {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] {π : Qp p}
    (hπ : π ∈ K) (hπ1 : ‖π‖ < 1) {u : Fl p}
    (hu : ((PreTilt.untilt u : PadicComplexIntegers₃ p) : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] π) {σ : Sg E} {τ : SgK K E}
    (hl : Lies σ τ) {f : IntegersTensorAinf E →+* ℂ_[p]} (hf : IsTh σ f) {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule K E u) :
    ∃ a : OE E, f r = sigO σ a := by
  induction hr using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨b, bK, b1, hb⟩ := theta_Sfr K hπ hπ1 hu hx
    let c : E := τ ⟨b, bK⟩
    have hσc : σ c = b := hl ⟨b, bK⟩
    have nc : ‖(c : Qp p)‖ ≤ 1 := by rw [← norm_embedding_apply σ c, hσc]; exact b1
    refine ⟨⟨c, show (c : Qp p) ∈ OE E from ⟨c.2, nc⟩⟩, ?_⟩
    show f ((1 : OE E) ⊗ₜ[ℤ_[p]] x) = _
    rw [isTh_apply hf, map_one, one_mul, hb, embeddingIntegers_apply]
    show _ = algebraMap (Qp p) ℂ_[p] (σ c)
    rw [hσc]
  | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
  | add r s _ _ hr hs =>
    obtain ⟨a, ha⟩ := hr
    obtain ⟨a', ha'⟩ := hs
    exact ⟨a + a', by rw [map_add, ha, ha', map_add]⟩
  | smul o r _ hr =>
    obtain ⟨a, ha⟩ := hr
    exact ⟨o * a, by rw [Algebra.smul_def, map_mul, ha, isTh_const hf, map_mul]⟩

end ArtinAllFieldsProofs.BreuilKisinMatrixChain
