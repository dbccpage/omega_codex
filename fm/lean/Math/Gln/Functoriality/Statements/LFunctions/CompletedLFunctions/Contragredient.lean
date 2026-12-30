import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredients
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.Conductors
import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.CharacterIndependence
import Gln.Functoriality.Statements.ArchimedeanParameters.Induction
import Gln.Functoriality.Statements.ArchimedeanParameters.Restriction
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSums
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Induction
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TransferCuspidality
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TensorProduct
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Gluing
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.SumsOfFamilies
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealGammaFactors
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.GammaProductConstants
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.StandardCharacterFactors
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.EulerProductNonvanishing
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Part01
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.LocalShape
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.HeckeProductFormula
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RealParameters
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.ArchimedeanComparison
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.AdditiveCharacters
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.FiniteFactors
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PolePolynomials
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RankinSelbergIsobaric
import Gln.Functoriality.Statements.LFunctions.InducedParameters.LocalFactors
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.InducedFamilies
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Twists
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.TransfersAdmissibleFields
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.GaloisFamilyUnique
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.AbsoluteValueCharacter
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CompletedLFunctionTheory.MatchedContragredients
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AutomorphicRepComparison (IsRepresentationOfModelCuspForm AutomorphicHypotheses)
open AutomorphicRepresentation (Rep)
open CompletedLFunctionResults (contra Contra IsAbs)
open RamanujanSelberg (satR)
section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K] {rec : LocalCorrespondence.Rec} {n n' : ℕ}
theorem ev_iff (σ : k ≃+* K) (P : RamanujanSelberg.Pl k → Prop) : (∀ᶠ v in cofinite, P (plE σ v)) ↔ ∀ᶠ w in cofinite, P w := by
  refine ⟨fun h => ?_, fun h => (plE σ).injective.tendsto_cofinite.eventually h⟩
  have := (plE σ).symm.injective.tendsto_cofinite.eventually h
  filter_upwards [this] with w hw
  simpa using hw
theorem con_at (σ : k ≃+* K) (t : ℝ) (a : RamanujanSelberg.Pl K → Multiset ℂ) (v : RamanujanSelberg.Pl K) :
    contra t a v = (a v).map fun z => ((SymplecticTransfer.qv (plE σ v) : ℝ) : ℂ) ^ ((t : ℂ) * I) / z := by
  rw [contra, q_eq σ v]
theorem fwd {σ : k ≃+* K} {ρ : Rep K n} {ρ' : Rep K n'} {π : Cusp k (Fin n)} {π' : Cusp k (Fin n')}
    (L : IsRepresentationOfModelCuspForm rec σ ρ π) (L' : IsRepresentationOfModelCuspForm rec σ ρ' π') {t : ℝ} (h : Contra ρ ρ' t) : RankinSelbergTheory.Du π π' t := by
  obtain ⟨a, ha, hb⟩ := h
  have : Infinite (RamanujanSelberg.Pl K) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  have hnn : n = n' := by
    obtain ⟨v, h1, h2⟩ := (ha.and hb).exists
    have c1 := h1.1
    have c2 := h2.1
    rw [contra, Multiset.card_map] at c2
    exact c1.symm.trans c2
  subst hnn
  refine ⟨rfl, (twist_eq_dual_iff_satake π π' L.cusp.1 t).2 ?_⟩
  refine (ev_iff σ (fun w => satR π' w = (satR π w).map fun z => ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ ((t : ℂ) * I) / z)).1 ?_
  filter_upwards [ha, hb] with v h1 h2
  rw [← sat_eq L h1, ← sat_eq L' h2, con_at σ]
theorem bwd {σ : k ≃+* K} {ρ : Rep K n} {ρ' : Rep K n'} {π : Cusp k (Fin n)} {π' : Cusp k (Fin n')}
    (L : IsRepresentationOfModelCuspForm rec σ ρ π) (L' : IsRepresentationOfModelCuspForm rec σ ρ' π') {t : ℝ} (h : RankinSelbergTheory.Du π π' t) : Contra ρ ρ' t := by
  obtain ⟨rfl, e⟩ := h
  refine ⟨_, sats L, ?_⟩
  have e1 := (ev_iff σ (fun w => satR π' w = (satR π w).map fun z => ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ ((t : ℂ) * I) / z)).2
    ((twist_eq_dual_iff_satake π π' L.cusp.1 t).1 e)
  filter_upwards [e1, sats L'] with v h1 h2
  rw [con_at σ, ← h1]
  exact h2
theorem abs_iff {σ : k ≃+* K} {ρ : Rep K n} {ρ' : Rep K n'} {π : Cusp k (Fin n)} {π' : Cusp k (Fin n')}
    (L : IsRepresentationOfModelCuspForm rec σ ρ π) (L' : IsRepresentationOfModelCuspForm rec σ ρ' π') {t : ℝ} (h1 : ρ'.HasSatakeFamily fun _ => {1}) : IsAbs ρ t ↔ Contra ρ ρ' t := by
  constructor
  · intro h
    refine ⟨_, h, ?_⟩
    filter_upwards [h1] with v hv
    have hq : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) ≠ 0 := q_ne v t
    have e : contra t (contra t fun _ => ({1} : Multiset ℂ)) v = {1} := by
      simp [contra, hq]
    rw [e]
    exact hv
  · rintro ⟨a, ha, hb⟩
    filter_upwards [ha, hb, h1] with v x y z
    have e : contra t a v = {1} := (sat_eq L' y).trans (sat_eq L' z).symm
    rw [contra, Multiset.map_eq_singleton] at e
    obtain ⟨c, hc, hc1⟩ := e
    have hq : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) ≠ 0 := q_ne v t
    have c0 : c ≠ 0 := by
      rintro rfl
      simp at hc1
    have : c = ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) := ((div_eq_one_iff_eq c0).1 hc1).symm
    have e2 : contra t (fun _ => ({1} : Multiset ℂ)) v = a v := by
      rw [hc, this]
      simp [contra]
    rw [e2]
    exact x
end
end CompletedLFunctionTheory.MatchedContragredients
namespace CompletedLFunctionTheory
theorem cD : ContragredientReduction := by
  intro kit a ε rec hL k _ K _ _ σ n n' ρ ρ' π π' L L' u u' t
  have m : CompletedLFunctionResults.Contra ρ ρ' t ↔ RankinSelbergTheory.Du π π' t := ⟨MatchedContragredients.fwd L L', MatchedContragredients.bwd L L'⟩
  exact ⟨m, fun h => (MatchedContragredients.abs_iff L L' h).trans m⟩
end CompletedLFunctionTheory
end
end
section
open Complex
open scoped Classical
noncomputable section
namespace CompletedLFunctionTheory.ContragredientOnModels
open ArchimedeanLanglandsParameter (complexQuasiCharacter realQuasiCharacter)
open ArchimedeanWeilGroup.WeilGroupStructure (toW)
section lin
variable {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V)
omit [Fintype ι] in
theorem fr (W : Submodule ℂ V) (S : Finset ι) (h : ∀ v, v ∈ W ↔ ∀ i, i ∉ S → b.repr v i = 0) :
    Module.finrank ℂ W = S.card := by
  have e : W = Submodule.span ℂ (Set.range fun i : S => b i.1) := by
    ext v
    rw [h, show (Set.range fun i : S => b i.1) = b '' (S : Set ι) by ext x; simp, Module.Basis.mem_span_image]
    constructor
    · intro H i hi
      by_contra c
      exact (Finsupp.mem_support_iff.1 hi) (H i c)
    · intro H i hi
      by_contra c
      exact hi (H (Finsupp.mem_support_iff.2 c))
  have := finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective : LinearIndependent ℂ fun i : S => b i.1)
  rw [e]
  exact this.trans (by simp)
theorem diag (f : V →ₗ[ℂ] V) (v : V) (μ : ι → ℂ) (h : ∀ k, b.repr v k ≠ 0 → f (b k) = μ k • b k) (i : ι) :
    b.repr (f v) i = μ i * b.repr v i := by
  have e : f v = ∑ k, (μ k * b.repr v k) • b k := by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases c : b.repr v k = 0
    · simp [c]
    · rw [map_smul, h k c, smul_smul, mul_comm]
  rw [e, b.repr_sum_self]
theorem eig (f : V →ₗ[ℂ] V) (v : V) (μ : ι → ℂ) (h : ∀ k, b.repr v k ≠ 0 → f (b k) = μ k • b k) (c : ℂ) :
    f v = c • v ↔ ∀ i, b.repr v i = 0 ∨ μ i = c := by
  constructor
  · intro H i
    have := diag b f v μ h i
    rw [H, map_smul, Finsupp.smul_apply, smul_eq_mul] at this
    by_cases z : b.repr v i = 0
    · exact .inl z
    · exact .inr (mul_right_cancel₀ z this).symm
  · intro H
    refine b.ext_elem fun i => ?_
    rw [diag b f v μ h i, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rcases H i with z | z
    · simp [z]
    · rw [z]
omit [Fintype ι] in
theorem fin_prod {P : Type} [DecidableEq P] (S : Finset ι) (g : ι → P) (h : P → ℂ) (d : P → ℕ)
    (hd : ∀ p, d p = (S.filter fun i => g i = p).card) : ∏ᶠ p, h p ^ d p = ∏ i ∈ S, h (g i) := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := S.image g)]
  · rw [Finset.prod_comp h g]
    exact Finset.prod_congr rfl fun p _ => by rw [hd]
  · intro p hp
    by_contra c
    have : (S.filter fun i => g i = p) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun i hi e => c ?_
      simpa using ⟨i, hi, e⟩
    exact hp (by simp [hd, this])
end lin
section rep
variable {F : Type} [Field F] {τ : F →+* ℂ} {n : ℕ} {a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)}
  {b : Module.Basis (Fin n) ℂ (Fin n → ℂ)} {l : Fin n → ℤ} {u : Fin n → ℂ}
theorem mem_wt (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) (l' : ℤ) (u' : ℂ) (v) :
    v ∈ CompletedLFunctionResults.wt a l' u' ↔ ∀ i, ¬(l i = l' ∧ u i = u') → b.repr v i = 0 := by
  have hh : ∀ (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ), x.1.val = z → ∀ k, b.repr v k ≠ 0 → a x (b k) = complexQuasiCharacter (l k) (u k) z • b k :=
    fun x z e k _ => h.1 x z k e
  simp only [CompletedLFunctionResults.wt, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  constructor
  · intro H i hi
    by_contra c
    refine hi ?_
    have : ∀ z : ℂˣ, complexQuasiCharacter (l i) (u i) z = complexQuasiCharacter l' u' z := fun z =>
      ((eig b _ v _ (hh (toW τ z) z rfl) _).1 (H (toW τ z) z rfl) i).resolve_left c
    have := AutomorphicRepresentationsGL.complexCharacter_injective this
    exact this
  · intro H x z e
    exact (eig b _ v _ (hh x z e) _).2 fun i => by
      by_cases c : l i = l' ∧ u i = u'
      · exact .inr (by rw [c.1, c.2])
      · exact .inl (H i c)
theorem mem_eigenspace_j_iff {j : ArchimedeanLanglandsParameter.W τ} (hj : j.1.val = ⟨0, 0, 1, 0⟩) (c : ℂ) (v) : v ∈ CompletedLFunctionResults.sg a c ↔ a j v = c • v := by
  simp only [CompletedLFunctionResults.sg, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]
  exact ⟨fun H => H j hj, fun H x e => by rwa [Subtype.ext (Units.ext (e.trans hj.symm))]⟩
theorem mem_wsg_of_wt (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) (e : Fin n → ℕ) {j : ArchimedeanLanglandsParameter.W τ} (hj : j.1.val = ⟨0, 0, 1, 0⟩)
    (he : ∀ i, l i = 0 → a j (b i) = (-1 : ℂ) ^ e i • b i) (u' c : ℂ) (v) :
    v ∈ CompletedLFunctionResults.wt a 0 u' ⊓ CompletedLFunctionResults.sg a c ↔ ∀ i, ¬(l i = 0 ∧ u i = u' ∧ (-1 : ℂ) ^ e i = c) → b.repr v i = 0 := by
  rw [Submodule.mem_inf, mem_wt h, mem_eigenspace_j_iff hj]
  constructor
  · rintro ⟨H, G⟩ i hi
    have hh : ∀ k, b.repr v k ≠ 0 → a j (b k) = (-1 : ℂ) ^ e k • b k := fun k c =>
      he k (by_contra fun d => c (H k fun q => d q.1))
    by_contra z
    have q : l i = 0 ∧ u i = u' := by_contra fun d => z (H i d)
    exact hi ⟨q.1, q.2, ((eig b _ v _ hh c).1 G i).resolve_left z⟩
  · intro H
    have H1 : ∀ i, ¬(l i = 0 ∧ u i = u') → b.repr v i = 0 := fun i d => H i fun q => d ⟨q.1, q.2.1⟩
    refine ⟨H1, ?_⟩
    have hh : ∀ k, b.repr v k ≠ 0 → a j (b k) = (-1 : ℂ) ^ e k • b k := fun k c =>
      he k (by_contra fun d => c (H1 k fun q => d q.1))
    refine (eig b _ v _ hh c).2 fun i => ?_
    by_cases q : l i = 0 ∧ u i = u' ∧ (-1 : ℂ) ^ e i = c
    · exact .inr q.2.2
    · exact .inl (H i q)
theorem fr_wt (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) (S : Finset (Fin n)) (l' : ℤ) (u' : ℂ)
    (hS : ∀ i, (l i = l' ∧ u i = u') → i ∈ S) :
    Module.finrank ℂ (CompletedLFunctionResults.wt a l' u') = (S.filter fun i => (l i, u i) = (l', u')).card := by
  refine fr b _ _ fun v => ?_
  rw [mem_wt h]
  refine forall_congr' fun i => imp_congr_left (not_congr ?_)
  simp only [Finset.mem_filter, Prod.mk.injEq]
  exact ⟨fun q => ⟨hS i q, q⟩, fun q => q.2⟩
theorem neg_pow (k : ℕ) (p : Fin 2) : (-1 : ℂ) ^ k = (-1) ^ p.val ↔ k % 2 = p.val := by
  rw [neg_one_pow_eq_pow_mod_two (n := k)]
  rcases Nat.mod_two_eq_zero_or_one k with c | c <;> rw [c] <;> fin_cases p <;> norm_num
theorem over_c (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) (f : ℕ → ℂ → ℂ) (g k : ℤ → ℂ → ℂ) :
    CompletedLFunctionResults.overIrr a False f g k = ∏ i, k (l i) (u i) := by
  rw [CompletedLFunctionResults.overIrr, if_neg not_false]
  exact fin_prod Finset.univ (fun i => (l i, u i)) (fun p => k p.1 p.2) _
    fun p => fr_wt h Finset.univ p.1 p.2 fun _ _ => Finset.mem_univ _
theorem over_r (h : ArchimedeanLanglandsParameter.IsOrderedWeightBasis (n := n) a b l u) (e : Fin n → ℕ) {j : ArchimedeanLanglandsParameter.W τ} (hj : j.1.val = ⟨0, 0, 1, 0⟩)
    (he : ∀ i, l i = 0 → a j (b i) = (-1 : ℂ) ^ e i • b i) (f : ℕ → ℂ → ℂ) (g k : ℤ → ℂ → ℂ) :
    CompletedLFunctionResults.overIrr a True f g k = (∏ i with l i = 0, f (e i % 2) (u i)) * ∏ i with 0 < l i, g (l i) (u i) := by
  rw [CompletedLFunctionResults.overIrr, if_pos trivial]
  congr 1
  · refine fin_prod (Finset.univ.filter fun i => l i = 0)
      (fun i => ((⟨e i % 2, Nat.mod_lt _ two_pos⟩ : Fin 2), u i)) (fun p => f p.1.val p.2) _ fun p => ?_
    refine fr b _ _ fun v => ?_
    rw [mem_wsg_of_wt h e hj he]
    refine forall_congr' fun i => imp_congr_left (not_congr ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff, Fin.ext_iff, neg_pow]
    tauto
  · have : ∀ p : ℤ × ℂ, ∏ᶠ (_ : 0 < p.1), g p.1 p.2 ^ Module.finrank ℂ (CompletedLFunctionResults.wt a p.1 p.2) =
        g p.1 p.2 ^ ((Finset.univ.filter fun i => 0 < l i).filter fun i => (l i, u i) = p).card := fun p => by
      rw [finprod_eq_if]
      split_ifs with c
      · rw [fr_wt h (Finset.univ.filter fun i => 0 < l i) p.1 p.2 fun i q => by simp [q.1, c]]
      · have : ((Finset.univ.filter fun i => 0 < l i).filter fun i => (l i, u i) = p) = ∅ := by
          refine Finset.filter_eq_empty_iff.2 fun i hi q => c ?_
          rw [← q]
          simpa using hi
        rw [this]
        simp
    simp_rw [this]
    exact fin_prod _ (fun i => (l i, u i)) (fun p => g p.1 p.2) _ fun _ => rfl
end rep
end CompletedLFunctionTheory.ContragredientOnModels
namespace CompletedLFunctionTheory
open CompletedLFunctionTheory.ContragredientOnModels
theorem coord : CompletedLFunctionResults.Coord := fun _ _ _ _ _ _ _ _ _ _ h =>
  ⟨⟨over_c h _ _ _, over_c h _ _ _⟩, fun e _ hj he => ⟨over_r h e hj he _ _ _, over_r h e hj he _ _ _⟩⟩
theorem coordW : CoordW := fun _ _ _ _ a b l u h l' u' => by
  constructor
  · intro H
    obtain ⟨v, hv, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot H
    by_contra c
    refine nz (b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => (mem_wt h _ _ v).1 hv i fun q => c ⟨i, q⟩))
  · rintro ⟨i, rfl, rfl⟩ e
    have m : b i ∈ CompletedLFunctionResults.wt a (l i) (u i) := (mem_wt h _ _ _).2 fun k hk => by
      rw [b.repr_self, Finsupp.single_apply, if_neg]
      rintro rfl
      exact hk ⟨rfl, rfl⟩
    rw [e] at m
    exact b.ne_zero i ((Submodule.mem_bot ℂ).1 m)
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.Cv
open AutomorphicRepresentationsGL (RP CP restrictRealParameterToComplex weilInductionComplexReal incl)
open InfinitePlace (mk)
open ComplexEmbedding (conjugate)
open AdmissibleField.In (atEm IndInf ResInf)
open ArchimedeanWeilGroup (Cls trR trC W5)
open ArchimedeanWeilGroup.IndInfty
open CharactersWithLocalConditions (Fld)

theorem cls_one {Γ : Subgroup (Quaternion ℝ)ˣ} {n : ℕ} {a : Representation ℂ Γ (Fin n → ℂ)} {c : (Quaternion ℝ)ˣ → ℂ}
    (h : Cls a c) : c 1 = n := by
  have := h.2 1
  rw [map_one] at this
  simpa using this.symm

section
variable {f k : Fld} [NumberField f] [NumberField k]

theorem card_par (h5 : W5) {Γ : Subgroup (Quaternion ℝ)ˣ} {n : ℕ} {a : Representation ℂ Γ (Fin n → ℂ)}
    {φ : TotallyRealAndCMFunctoriality.Fam k} {t : k →+* ℂ} (h : AutomorphicRepComparison.InfPar t a φ) : (atEm φ t).card = n := by
  have c1 := h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c2 := h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have c3 := h5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  by_cases r : (mk t).IsReal
  · have e := cls_one (h.1 r)
    rw [c1] at e
    rw [atEm, dif_pos r, c3]
    exact_mod_cast e
  · have e := cls_one (h.2 r)
    rw [c2] at e
    exact_mod_cast e

def dg (h : f ≤ k) : ℕ := letI := (incl h).toAlgebra; Module.finrank f k

theorem card_gen {E L : Type} [Field E] [Field L] [NumberField E] [NumberField L] [Algebra E L] (t : E →+* ℂ) :
    (Finset.univ.filter fun u : L →+* ℂ => u.comp (algebraMap E L) = t).card = Module.finrank E L := by
  letI a2 : Algebra E ℂ := t.toAlgebra
  have : IsScalarTower ℚ E L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : Module.Finite E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have e := AlgHom.card E L ℂ
  let q : (L →ₐ[E] ℂ) ≃ {u : L →+* ℂ // u.comp (algebraMap E L) = t} :=
    { toFun := fun g => ⟨g.toRingHom, RingHom.ext fun x => g.commutes x⟩
      invFun := fun u => { u.1 with commutes' := fun x => RingHom.congr_fun u.2 x }
      left_inv := fun g => by ext; rfl
      right_inv := fun u => by ext; rfl }
  rw [← e, Fintype.card_congr q, Fintype.card_subtype]

theorem card_emb (h : f ≤ k) (t : f →+* ℂ) :
    (Finset.univ.filter fun u : k →+* ℂ => u.comp (incl h) = t).card = dg h := by
  letI a1 : Algebra f k := (incl h).toAlgebra
  exact card_gen (E := f) (L := k) t

theorem finrank_eq_degree_of_equiv {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) :
    Module.finrank F K = dg h := by
  letI a1 : Algebra f k := (incl h).toAlgebra
  symm
  exact Algebra.finrank_eq_of_equiv_equiv s σ (RingHom.ext fun a => (c a).symm)

theorem card_finset_sum_multiset {ι : Type} (S : Finset ι) (g : ι → Multiset (ℤ × ℂ)) :
    (∑ i ∈ S, g i).card = ∑ i ∈ S, (g i).card := AutomorphicRepComparison.FormalSumTransport.card_sum S g

theorem card_restrict_placeParameter (h5 : W5) {φ : TotallyRealAndCMFunctoriality.Fam k} {n : ℕ} (hc : ∀ u, (atEm φ u).card = n) (w : InfinitePlace k) :
    (restrictRealParameterToComplex (plR φ w)).card = w.mult * n := by
  by_cases r : w.IsReal
  · have e := hc w.embedding
    have r' : (mk w.embedding).IsReal := by rwa [InfinitePlace.mk_embedding]
    rw [atEm, dif_pos r'] at e
    have q : (⟨mk w.embedding, r'⟩ : RP k) = ⟨w, r⟩ := Subtype.ext (InfinitePlace.mk_embedding w)
    rw [q] at e
    rw [plR, dif_pos r, e, InfinitePlace.mult, if_pos r, one_mul]
  · have e := hc w.embedding
    have r' : ¬ (mk w.embedding).IsReal := by rwa [InfinitePlace.mk_embedding]
    have q := atEm_pos φ w.embedding r' (by rw [InfinitePlace.mk_embedding])
    have q2 : (⟨mk w.embedding, InfinitePlace.not_isReal_iff_isComplex.1 r'⟩ : CP k) =
      ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 r⟩ := Subtype.ext (InfinitePlace.mk_embedding w)
    rw [q, q2] at e
    rw [plR, dif_neg r, h5.2.2.2.2.2.2.2.2.2.2.1, Multiset.card_add, show Multiset.card (ArchimedeanWeilGroup.cjC _) = _ from Multiset.card_map _ _, e,
      InfinitePlace.mult, if_neg r]
    ring

theorem card_over (h : f ≤ k) (t : f →+* ℂ) (r : (mk t).IsReal) :
    ∑ w : InfinitePlace k with w.comap (incl h) = mk t, w.mult = dg h := by
  rw [← card_emb h t]
  have e : (Finset.univ.filter fun u : k →+* ℂ => u.comp (incl h) = t) =
      Finset.univ.filter fun u : k →+* ℂ => (mk u).comap (incl h) = mk t := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [InfinitePlace.comap_mk]
    constructor
    · rintro rfl; rfl
    · intro q
      rcases InfinitePlace.mk_eq_iff.1 q with q | q
      · exact q
      · exact ((star_star _).symm.trans (congrArg conjugate q)).trans
          (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_mk_iff.1 r))
  rw [e, Finset.card_eq_sum_card_fiberwise (f := fun u : k →+* ℂ => InfinitePlace.mk u) (t := Finset.univ.filter fun w : InfinitePlace k => w.comap (incl h) = mk t)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [← InfinitePlace.card_filter_mk_eq w]
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    constructor
    · exact fun q => ⟨q ▸ hw, q⟩
    · exact fun q => q.2
  · intro u hu
    simpa using hu

theorem card_ind (h5 : W5) (h : f ≤ k) {φ : TotallyRealAndCMFunctoriality.Fam k} {ψ : TotallyRealAndCMFunctoriality.Fam f} (hI : IndInf h φ ψ) {n : ℕ}
    (hc : ∀ u, (atEm φ u).card = n) (t : f →+* ℂ) : (atEm ψ t).card = n * dg h := by
  by_cases r : (mk t).IsReal
  · rw [atEm, dif_pos r, hI.1 ⟨_, r⟩, sum_real_add_sum_weilInduction_eq, AutomorphicRepComparison.FormalSumTransport.restrictRealComplex_sum, card_finset_sum_multiset, Finset.sum_congr rfl fun w _ => card_restrict_placeParameter h5 hc w, ← Finset.sum_mul,
      card_over h t r, mul_comm]
  · rw [atEm_ind h φ ψ hI t r, card_finset_sum_multiset, Finset.sum_congr rfl fun u _ => hc u, Finset.sum_const, card_emb, smul_eq_mul, mul_comm]

theorem card_res (h5 : W5) (h : f ≤ k) {φ : TotallyRealAndCMFunctoriality.Fam f} {ψ : TotallyRealAndCMFunctoriality.Fam k} (hr : ResInf h φ ψ) {n : ℕ}
    (hc : ∀ u, (atEm φ u).card = n) (t : k →+* ℂ) : (atEm ψ t).card = n := by
  by_cases hn : (mk t).IsReal
  · have e : (mk t).comap (incl h) = mk (t.comp (incl h)) := InfinitePlace.comap_mk _ _
    have hn' : (mk (t.comp (incl h))).IsReal := e ▸ hn.comap _
    have := hc (t.comp (incl h))
    rw [atEm, dif_pos hn'] at this
    rw [atEm, dif_pos hn, hr.1 ⟨_, hn'⟩ ⟨_, hn⟩ e, this]
  · rw [ArchimedeanWeilGroup.ArchRestrictionDictionary.atEm_res h5 h hr hn, hc]
end
end CompletedLFunctionTheory.Cv
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm tenC IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsSymmetricPowerFamily IsRepresentationOfModelCuspForm ExtendsToCompletion AutomorphicHypotheses AdmissibleModelClauses)
open WeilDeligneDictionary (ForAllNumberFieldModels ForAllExtensionModels FinPar ptOf)
open AutomorphicRepresentation (Rep Fam)
open LocalCorrespondence (lf)
open SymmetricPowerDeduction.Loc (parameterDim)
namespace Cv
section
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]

theorem dim_of (kit : AutomorphicHypotheses) (σ : k ≃+* K) {n : ℕ} {φ : Fam K n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k} (hφ : FamPar σ φ φ₀) (u : AdelicSymplecticBasics.Pl k) :
    parameterDim (φ₀.fin u) = n := by
  obtain ⟨v, rfl⟩ := (plE σ).surjective u
  exact (((kit.df.ex k K σ v n).2 (φ.fin v)).2 _ (hφ.1 v)).1

theorem card_of (σ : k ≃+* K) {n : ℕ} {φ : Fam K n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k} (hφ : FamPar σ φ φ₀) (t : k →+* ℂ) :
    (atEm φ₀ t).card = n := by
  have e : (t.comp σ.symm.toRingHom).comp σ.toRingHom = t := by
    ext x
    simp
  have := card_par ArchimedeanWeilGroup.wAll.w5 (hφ.2 (t.comp σ.symm.toRingHom))
  rwa [e] at this

theorem ex_fam (kit : AutomorphicHypotheses) (σ : k ≃+* K) {n : ℕ} {ψ₀ : TotallyRealAndCMFunctoriality.Fam k} (hd : ∀ u, parameterDim (ψ₀.fin u) = n)
    (hc : ∀ t, (atEm ψ₀ t).card = n) : ∃ ψ : Fam K n, FamPar σ ψ ψ₀ := by
  have hf : ∀ v : RamanujanSelberg.Pl K, ∃ V : LocalCorrespondence.WD (lf v) n, FinPar σ v V (ψ₀.fin (plE σ v)) :=
    fun v => ((kit.df.ex k K σ v n).1 _ (hd _))
  have hi : ∀ τ : K →+* ℂ, ∃ a : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ), AutomorphicRepComparison.InfPar (τ.comp σ.toRingHom) a ψ₀ :=
    fun τ => (kit.di.ex k K τ (τ.comp σ.toRingHom) n ψ₀ (AutomorphicRepComparison.TransferCuspidality₂.real_comp σ τ)).1 (hc _)
  choose f hf using hf
  choose g hg using hi
  exact ⟨⟨f, g⟩, hf, hg⟩

theorem iso_refl (kit : AutomorphicHypotheses) (σ : k ≃+* K) {n : ℕ} {φ : Fam K n} {φ₀ : TotallyRealAndCMFunctoriality.Fam k} (h : FamPar σ φ φ₀) : AutomorphicRepresentation.Fam.Iso φ φ :=
  AutomorphicRepComparison.TransferCuspidality₂.iso_of kit σ h h
end
section
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K]

def inducedFamily₃ (h : f ≤ k) (φ₀ : TotallyRealAndCMFunctoriality.Fam k) : TotallyRealAndCMFunctoriality.Fam f :=
  ⟨indFin h φ₀.fin, fun v => ∑ w : RP k with w.1.comap (incl h) = v.1, φ₀.re w +
      ∑ w : CP k with w.1.comap (incl h) = v.1, weilInductionComplexReal (φ₀.co w),
    fun v => ∑ τ : k →+* ℂ with τ.comp (incl h) = v.1.embedding, atEm φ₀ τ⟩

theorem under_ex (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a))
    (w : AdelicSymplecticBasics.Pl k) : ∃ v, PlaceLiesOver₆ h v w := by
  obtain ⟨w', rfl⟩ := (plE σ).surjective w
  exact ⟨_, (WeilDeligneDictionary.GlobalInductionFinitePlace.under_iff h s σ c _ w').1 rfl⟩

def restrictedFamily (h : f ≤ k) (b : AdelicSymplecticBasics.Pl k → AdelicSymplecticBasics.Pl f) (φ₀ : TotallyRealAndCMFunctoriality.Fam f) : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun w => resP (WeilDeligneTheory.ptV f (b w)) (WeilDeligneTheory.ptV k w) (WeilDeligneTheory.mv (WeilDeligneTheory.ptV f (b w)) (WeilDeligneTheory.ptV k w)) (φ₀.fin (b w)),
    fun w => φ₀.re ⟨w.1.comap (incl h), w.2.comap _⟩, fun w => atEm φ₀ (w.1.embedding.comp (incl h))⟩

theorem over_uniq {h : f ≤ k} {v v' : AdelicSymplecticBasics.Pl f} {w : AdelicSymplecticBasics.Pl k} (o : PlaceLiesOver₆ h v w) (o' : PlaceLiesOver₆ h v' w) : v = v' :=
  IsDedekindDomain.HeightOneSpectrum.ext (o.symm.trans o')

theorem exists_induced_familyParameter (kit : AutomorphicHypotheses) (dd : DDc) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (n : ℕ) (φ : Fam K n) (φ₀ : TotallyRealAndCMFunctoriality.Fam k)
    (ψ : Fam F (n * Module.finrank F K)) (hφ : FamPar σ φ φ₀) (hi : φ.Ind ψ) :
    ∃ ψ₀, FamPar s ψ ψ₀ ∧ IndFin h φ₀ ψ₀ ∧ IndInf h φ₀ ψ₀ := by
  have hI : IndInf h φ₀ (inducedFamily₃ h φ₀) := ⟨fun _ => rfl, fun _ => rfl⟩
  have hF : IndFin h φ₀ (inducedFamily₃ h φ₀) := fun _ => rfl
  obtain ⟨ψ₁, h₁⟩ := ex_fam kit s (n := n * Module.finrank F K) (ψ₀ := inducedFamily₃ h φ₀)
    (fun u => (kit.df.dim.2.2 f k F K h s σ c).1 _ n u (dim_of kit σ hφ))
    (fun t => by rw [finrank_eq_degree_of_equiv h s σ c]; exact card_ind ArchimedeanWeilGroup.wAll.w5 h hI (card_of σ hφ) t)
  have R : φ.Ind ψ₁ := ⟨fun v _ e he => kit.df.ind f k F K h s σ c φ₀.fin v e n _ (fun w => φ.fin w.1) (ψ₁.fin v)
      (fun w => ⟨he w, hφ.1 w.1⟩) (h₁.1 v),
    kit.di.ind f k F K h s σ c n _ φ ψ₁ _ _ hφ h₁ hI⟩
  have E := ((AutomorphicRepComparison.relUnique F).2.2 K).2 _ _ _ _ _ _ (iso_refl kit σ hφ) R hi
  exact ⟨_, ((dd f F s _ ψ₁ _ h₁).2.1 ψ).1 E, hF, hI⟩

theorem exists_restricted_familyParameter (kit : AutomorphicHypotheses) (dd : DDc) (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K)
    (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a)) (n : ℕ) (φ : Fam F n) (φ₀ : TotallyRealAndCMFunctoriality.Fam f)
    (ψ : Fam K n) (hφ : FamPar s φ φ₀) (hr : φ.Res ψ) :
    ∃ ψ₀, FamPar σ ψ ψ₀ ∧ ResFin h φ₀ ψ₀ ∧ ResInf h φ₀ ψ₀ := by
  choose b hb using under_ex (K := K) h s σ c
  have hI : ResInf h φ₀ (restrictedFamily h b φ₀) :=
    ⟨fun v w e => congrArg φ₀.re (Subtype.ext e), fun _ => rfl⟩
  have hF : ResFin h φ₀ (restrictedFamily h b φ₀) := fun v w o => by
    obtain rfl := over_uniq o (hb w)
    rfl
  obtain ⟨ψ₁, h₁⟩ := ex_fam kit σ (n := n) (ψ₀ := restrictedFamily h b φ₀)
    (fun u => ((kit.df.dim.2.2 f k F K h s σ c).2 _ u _ (hb u)).trans (dim_of kit s hφ _))
    (card_res ArchimedeanWeilGroup.wAll.w5 h hI (card_of s hφ))
  have R : φ.Res ψ₁ := ⟨fun v w e he => kit.df.res f k F K h s σ c φ₀.fin (restrictedFamily h b φ₀).fin hF v w e n (φ.fin v) (ψ₁.fin w) he (hφ.1 v) (h₁.1 w),
    kit.di.res f k F K h s σ c n φ ψ₁ _ _ hφ h₁ hI⟩
  have E := ((AutomorphicRepComparison.relUnique F).2.2 K).1 _ _ _ _ _ (iso_refl kit s hφ) R hr
  exact ⟨_, ((dd k K σ _ ψ₁ _ h₁).2.1 ψ).1 E, hF, hI⟩
end
end Cv
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm tenC IndFin IndInf ResFin ResInf)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsSymmetricPowerFamily IsRepresentationOfModelCuspForm ExtendsToCompletion AutomorphicHypotheses AdmissibleModelClauses)
open WeilDeligneDictionary (ForAllNumberFieldModels ForAllExtensionModels FinPar ptOf)
open CompletedLFunctionResults
open AutomorphicRepresentation (Rep Fam)
open LocalCorrespondence (lf)
namespace Cv
section
variable {f k : Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K]

theorem prod_fin (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a))
    (v : RamanujanSelberg.Pl F) (g : AdelicSymplecticBasics.Pl k → ℂ) :
    ∏ᶠ (w : RamanujanSelberg.Pl K) (_ : w.under (𝓞 F) = v), g (plE σ w) = ∏ w ∈ (finite_placeLiesOver h (plE s v)).toFinset, g w := by
  have e : ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v ↔
      w ∈ (finite_placeLiesOver h (plE s v)).toFinset.map (plE σ).symm.toEmbedding := fun w => by
    rw [WeilDeligneDictionary.GlobalInductionFinitePlace.under_iff h s σ c v w, Finset.mem_map_equiv, Set.Finite.mem_toFinset]
    simp
  simp only [e]
  rw [finprod_mem_finset_eq_prod, Finset.prod_map]
  simp

theorem prod_inf (h : f ≤ k) (s : f ≃+* F) (σ : k ≃+* K) (c : ∀ a : f, σ (incl h a) = algebraMap F K (s a))
    (v : InfinitePlace F) (g : InfinitePlace k → ℂ) :
    ∏ w : InfinitePlace K with w.comap (algebraMap F K) = v, g (w.comap σ.toRingHom) =
      ∏ w : InfinitePlace k with w.comap (incl h) = v.comap s.toRingHom, g w := by
  have e : ∀ w : InfinitePlace K, w.comap (algebraMap F K) = v ↔
      (w.comap σ.toRingHom).comap (incl h) = v.comap s.toRingHom := fun w => by
    constructor
    · rintro rfl
      refine DFunLike.ext _ _ fun a => ?_
      change w (σ (incl h a)) = w (algebraMap F K (s a))
      rw [c]
    · intro q
      refine DFunLike.ext _ _ fun x => ?_
      obtain ⟨a, rfl⟩ := s.surjective x
      have := DFunLike.congr_fun q a
      change w (σ (incl h a)) = v (s a) at this
      rw [c] at this
      exact this
  refine Finset.prod_bij (fun w _ => w.comap σ.toRingHom) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact (e w).1 hw
  · intro a _ b _ q
    refine DFunLike.ext _ _ fun x => ?_
    obtain ⟨y, rfl⟩ := σ.surjective x
    exact DFunLike.congr_fun q y
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have q : (u.comap σ.symm.toRingHom).comap σ.toRingHom = u := by
      refine DFunLike.ext _ _ fun x => ?_
      change u (σ.symm (σ x)) = u x
      rw [σ.symm_apply_apply]
    refine ⟨u.comap σ.symm.toRingHom, ?_, q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [e, q]
    exact hu
  · intro w _
    rfl
end
end Cv
theorem conv : Conv := fun kit dd f k _ _ F K _ _ _ _ _ h s σ c =>
  ⟨Cv.exists_induced_familyParameter kit dd h s σ c, Cv.exists_restricted_familyParameter kit dd h s σ c⟩
theorem belowT : BelowT := by
  intro dfc dic fi1 fi2 a ε rec hL f k _ _ F K _ _ _ _ _ h s σ c n l χ χ' χ₀ χ₀' hχ hχ' hF hI A B z
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have e : ∀ w : RamanujanSelberg.Pl K, InverseLocalLFactor₂ B χ' (.inl w) z = LF χ₀' (plE σ w) z := fun w =>
      (dfc a ε rec hL k K σ B n χ' χ₀' hχ' w z).1
    simp only [e]
    rw [(dfc a ε rec hL f F s A l χ χ₀ hχ v z).1, Cv.prod_fin h s σ c v fun u => LF χ₀' u z]
    show SymmetricPowerDeduction.Loc.ParameterLFactorInv (χ₀.fin (plE s v)) z = _
    rw [hF]
    exact (fi1 f k h χ₀' (plE s v)).1 z
  · have e : ∀ w : InfinitePlace K, InverseLocalLFactor₂ B χ' (.inr w) z = InfinitePlaceLFactor χ₀' (w.comap σ.toRingHom) z := fun w =>
      ((dic k K σ n χ' χ₀' hχ').2.2.2 B z).1 w
    simp only [e]
    rw [((dic f F s l χ χ₀ hχ).2.2.2 A z).1 v, Cv.prod_inf h s σ c v fun u => InfinitePlaceLFactor χ₀' u z]
    exact ((fi2.1 f k h).1 χ₀' χ₀ hI).2.2.1 _ z
end CompletedLFunctionTheory
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV)
open SymmetricPowerDeduction.Loc (tenP dualP ParameterLFactorInv)
open AdmissibleField.In (ResFin)
theorem fI1 : InducedFiniteFactors := by
  intro f k _ _ h φ v
  have o : ∀ w ∈ (finite_placeLiesOver h v).toFinset, WeilDeligneTheory.Ov (ptV f v) (ptV k w) (WeilDeligneTheory.mv (ptV f v) (ptV k w)) :=
    fun w hw => AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := h) ((finite_placeLiesOver h v).mem_toFinset.1 hw)
  refine ⟨fun s => ?_, ?_, fun ψ ψ' hψ => ?_⟩
  · rw [indFin, SymmetricPowerDeduction.Loc.parameterLFactorInv_sum₂]
    exact Finset.prod_congr rfl fun w hw => WeilDeligneTheory.parameterLFactorInv_induceParameter WeilDeligneTheory.weil (o w hw) _ s
  · rw [indFin, indFin, SymmetricPowerDeduction.Loc.dualParameter_sum]
    exact Finset.sum_congr rfl fun w hw => (WeilDeligneTheory.induceParameter_dual WeilDeligneTheory.weil (o w hw) _).symm
  · rw [TotallyRealFunctoriality.tensorParameter_comm, indFin, indFin, SymmetricPowerDeduction.Loc.tensorParameter_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have e := hψ v w ((finite_placeLiesOver h v).mem_toFinset.1 hw)
    refine (WeilDeligneTheory.tensor_induceParameter WeilDeligneTheory.weil (o w hw) _ _).trans ?_
    show WeilDeligneTheory.induceParameter₂ _ _ _ _ = WeilDeligneTheory.induceParameter₂ _ _ _ (tenP (φ.fin w) (ψ'.fin w))
    rw [e, TotallyRealFunctoriality.tensorParameter_comm]
    rfl
end CompletedLFunctionTheory
end
end
section
namespace CompletedLFunctionTheory
open AutomorphicRepComparison (AdmissibleModelClauses)
theorem dIc : DIc := dI (dA coord coordW)
theorem nonVac : CompletedLFunctionResults.CompletedLDataExist := nV psiE
section
variable (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists)
include S
theorem pairC : RankinSelbergPairFunctionalEquation := pairI S archimedeanGammaFactorExact_holds infiniteLFactorGammaRealProduct_holds fe0 eul duD shape (indep indF S)
theorem sumsC : IsobaricSumPairProperties := isobaricSumPairReduction_holds S duD (pairC S) familySumProperties_holds
theorem dFc : DFc := dF S additiveCharacterUniqueness_holds
end
section
variable (k : AutomorphicRepComparison.AutomorphicHypotheses)
include k
theorem wKc : WKc := wK decay glue infiniteLFactorGammaRealProduct_holds (dFc k.sch) dIc (finiteFactors_statement_holds k)
theorem formal : ForallLocalLanglands fun ε rec => ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K],
    CompletedLFunctionResults.Formalism F ε rec K False ∧ (AdmissibleModelClauses → SolubleTowers.Admissible F → SolubleTowers.Admissible K → CompletedLFunctionResults.Formalism F ε rec K True) :=
  lFunctionFormalismReduction_holds k infiniteLFactorGammaRealProduct_holds duD (sumsC k.sch) (finiteFactors_statement_holds k) (wKc k) fI1 fI2 (conv k (finiteFactors_statement_holds k)) (belowT (dFc k.sch) dIc fI1 fI2) (inducedGlobalEpsilonReduction_holds infiniteLFactorGammaRealProduct_holds fI1 fI2)
theorem pairSums (n : ArchimedeanLanglandsParameter.NormRep) : ForallLocalLanglands fun ε rec => ∀ (F : Type) [Field F] [NumberField F], CompletedLFunctionResults.Pair F ε rec ∧ CompletedLFunctionResults.IsobaricSumLFunctions F ε rec :=
  h1a k n infiniteLFactorGammaRealProduct_holds duD (pairC k.sch) (sumsC k.sch) dIc (finiteFactors_statement_holds k) (wKc k) (cD k)
theorem hOne (n : ArchimedeanLanglandsParameter.NormRep) : CompletedLFunctionResults.H1 := fun a ε rec h F _ _ =>
  ⟨(pairSums k n a ε rec h F).1, (pairSums k n a ε rec h F).2, fun K _ _ _ => (formal k a ε rec h F K).1⟩
theorem tWc (d : AdmissibleModelClauses) (x : TransferCuspidality.CuspidalityInputs) : TwistedSumProperties := tW k d x infiniteLFactorGammaRealProduct_holds duD (sumsC k.sch) dIc (finiteFactors_statement_holds k) (wKc k) (cD k) fI2
theorem hTwo (n : ArchimedeanLanglandsParameter.NormRep) (d : AdmissibleModelClauses) (x : TransferCuspidality.CuspidalityInputs) (s : TransferCuspidality.SymCrit) (c : TransferCuspidality.SymChr) (l : AutomorphicRepresentation.SatLink) : CompletedLFunctionResults.H2 :=
  fun a ε rec h F _ _ hF =>
    have u := h2a k d x s c (finiteFactors_statement_holds k) fI2 (tWc k d x) a ε rec h F hF
    ⟨u.1, u.2.1, artinAdmissibleReduction_holds k d l galoisFamilyUniqueness_holds galAbs (fun a ε rec h F _ _ => (pairSums k n a ε rec h F).2) a ε rec h F hF,
      fun K _ _ _ hK => ⟨(u.2.2 K hK).1, (u.2.2 K hK).2, (formal k a ε rec h F K).2 d hF hK⟩⟩
end
end CompletedLFunctionTheory
end
