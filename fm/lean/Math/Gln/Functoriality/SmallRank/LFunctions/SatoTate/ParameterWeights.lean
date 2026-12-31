import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSatoTate
namespace Wt
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction SymmetricPowerDeduction.Loc
theorem parameterWeights_add (φ ψ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : wtP (φ + ψ) = wtP φ + wtP ψ := by
  simp [wtP, Multiset.add_bind]
theorem parameterWeights_cons (a) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : wtP (a ::ₘ φ) = wtP {a} + wtP φ := by
  rw [← parameterWeights_add]; rfl
theorem tensorParameter_cons (a) (φ ψ : locR.Par) : tenP (l := locR) (a ::ₘ φ) ψ = tenP (l := locR) {a} ψ + tenP (l := locR) φ ψ := by
  simp [tenP, Multiset.cons_bind]
theorem wtP_tenP (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (e e' : Bool) (τ : ℝ) :
    wtP (tenP (l := locR) φ {(.inl (e, τ), 0), (.inl (e', -τ), 0)}) = (wtP φ).map (· + τ) + (wtP φ).map (· - τ) := by
  induction φ using Multiset.induction_on with
  | empty => simp [wtP, tenP]
  | cons a φ ih =>
    rw [tensorParameter_cons, parameterWeights_add, ih, parameterWeights_cons a φ, Multiset.map_add, Multiset.map_add]
    have : wtP (tenP (l := locR) {a} {(.inl (e, τ), 0), (.inl (e', -τ), 0)}) = (wtP {a}).map (· + τ) + (wtP {a}).map (· - τ) := by
      obtain ⟨⟨x, t⟩ | ⟨k, t⟩, r⟩ := a
      · simp [wtP, tenP, locR, RI.realWeilTensorDecomposition, sub_eq_add_neg]
      · simp [wtP, tenP, locR, RI.realWeilTensorDecomposition, sub_eq_add_neg]
    rw [this]
    abel
theorem card_parameterWeights (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : (wtP φ).card = parameterDim (l := locR) φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [wtP, parameterDim]
  | cons a φ ih =>
    rw [parameterWeights_cons, Multiset.card_add, ih]
    obtain ⟨⟨x, t⟩ | ⟨k, t⟩, r⟩ := a <;> simp [wtP, parameterDim, locR, RI.dim]
section
variable {K : Type} [Field K] [NumberField K]
theorem one_parR' (w : RP K) : (Hecke.one K).cusp.parR w = {(.inl (false, 0), 0)} := by
  obtain ⟨h1, h2, -, -, h3⟩ := (LocalCoefficients.locInf K 1 (Hecke.one K).cusp).1 w
  have d := parR_dim ((h1 _).2 rfl)
  have h3 := h3 _ (Cusp.IsChar.isCentralCharacter_of_isChar rfl)
  rw [Hecke.one_dual] at h2
  generalize (Hecke.one K).cusp.parR w = φ at *
  induction φ using Multiset.induction_on with
  | empty => simp [parameterDim] at d
  | cons a φ =>
    have : ∀ a : RI, 1 ≤ a.dim := by rintro (a | a) <;> simp [RI.dim]
    obtain rfl : φ = 0 := by
      induction φ using Multiset.induction_on with
      | empty => rfl
      | cons b φ =>
        have h := this a.1; have h' := this b.1
        simp only [parameterDim, Multiset.map_cons, Multiset.sum_cons, locR] at d; omega
    obtain ⟨⟨e, t⟩ | a, x⟩ := a
    · simp only [dualP, locR, RI.dual, Multiset.cons_zero, Multiset.map_singleton, Multiset.singleton_inj,
        Prod.mk.injEq, Sum.map_inl, Sum.inl.injEq, true_and] at h2
      obtain rfl : t = 0 := by linarith [h2.1]
      obtain rfl : x = 0 := by linarith [h2.2]
      cases e
      · rfl
      · simp [Hecke.one, detSign, show (1 : ZMod 2).val = 1 from rfl] at h3; norm_num at h3
    · simp [parameterDim, locR, RI.dim] at d
end
variable {k : Fld} [NumberField k]
theorem card_par (A : UC k) (w) : (wtP (A.1.2.parR w)).card = A.1.1 := by
  rw [card_parameterWeights]; exact parR_dim (((LocalCoefficients.locInf k _ A.1.2).1 w).1 _ |>.2 rfl)
theorem wt_one (w) : wtP ((UC.one k).1.2.parR w) = {0} := by
  change wtP ((Hecke.one k).cusp.parR w) = {0}
  rw [one_parR']; simp [wtP]
theorem sa_one (G : BaseChangeAndInduction.Glob) (v : AutomorphicTensorProduct.Pl k) : sa (UC.one k) v = {1} := (AutomorphicTensorProduct.one_sat G v).2
theorem sa_card (G : BaseChangeAndInduction.Glob) (A : UC k) : ∀ᶠ v in cofinite, (sa A v).card = A.1.1 ∧ ∀ a ∈ sa A v, a ≠ 0 := by
  rcases isEmpty_or_nonempty (AutomorphicTensorProduct.Pl k) with h | ⟨⟨v₀⟩⟩
  · exact Eventually.of_forall fun v => isEmptyElim v
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hc⟩ := G k A.1.1 A.1.2 v₀ A.2.1
  filter_upwards [hc] with v hv
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := G k A.1.1 A.1.2 v A.2.1
  obtain ⟨⟨α, hα, e⟩, -⟩ := hs hv
  obtain ⟨-, z, -, hz⟩ := hα
  have hq : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by
    have := AutomorphicTensorProduct.one_lt_q v
    exact Complex.ofReal_ne_zero.2 (by linarith : (0:ℝ) < SymplecticTransfer.qv v).ne'
  change (AutomorphicTensorProduct.sat _).card = _ ∧ ∀ a ∈ AutomorphicTensorProduct.sat _, a ≠ 0
  rw [e]
  refine ⟨by simp, fun a ha => ?_⟩
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
  rw [hz, Complex.cpow_def_of_ne_zero hq]
  exact Complex.exp_ne_zero _
end Wt
end ArtinSatoTate
