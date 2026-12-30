import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ArchimedeanMixedSignature
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.TateFactorIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.ComplexInductionParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants coI realParameterOfSum)
open TotallyRealFunctoriality.Ba (ArchimedeanContinuousParameter ArchimedeanDiscreteParameter mN multisetDenominatorProduct)
open TotallyRealFunctoriality.Rx (gW IsProportional₂)
open TotallyRealFunctoriality.RealPlaceInduction (IsQuotientOfEntire Dat tp gammaQuotient_G gammaQuotient_H meromorphicOrderAt_eq_of_isProportional)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters (φb bl bz T side_all)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
def IsPlaceBelow (w : CP k') : RP k ⊕ (CP k × Bool) → Prop
  | .inl v => φb h w = v.1.embedding
  | .inr (v, false) => φb h w = v.1.embedding
  | .inr (v, true) => φb h w = conjugation₂ v.1.embedding
theorem exists_isPlaceBelow (w : CP k') : ∃ x, IsPlaceBelow h w x := by
  rcases emb_tri (φb h w) with ⟨v, e⟩ | ⟨v, e⟩ | ⟨v, e⟩
  · exact ⟨.inl v, e⟩
  · exact ⟨.inr (v, false), e⟩
  · exact ⟨.inr (v, true), e⟩
def RealPlaceFactorProduct (g : CP k' → RP k ⊕ (CP k × Bool)) (P : CP k' → Multiset (ℤ × ℂ)) (v : RP k) (s : ℂ) : ℂ :=
  ∏ w with g w = .inl v, TotallyRealFunctoriality.RealPlaceInduction.H (P w) 0 s
def ComplexPlaceFactorProduct (g : CP k' → RP k ⊕ (CP k × Bool)) (P : CP k' → Multiset (ℤ × ℂ)) (L : ℤ) (v : CP k) (s : ℂ) : ℂ :=
  (∏ w with g w = .inr (v, false), TotallyRealFunctoriality.RealPlaceInduction.H (P w) L s) * ∏ w with g w = .inr (v, true), TotallyRealFunctoriality.RealPlaceInduction.H (P w) (-L) s
theorem Rr_satisfies_Rq (g : CP k' → RP k ⊕ (CP k × Bool)) (P : CP k' → Multiset (ℤ × ℂ)) (v : RP k) : IsQuotientOfEntire (RealPlaceFactorProduct g P v) :=
  IsQuotientOfEntire.prod _ fun w _ => gammaQuotient_H _ _
theorem rq_complexPlaceFactorProduct (g : CP k' → RP k ⊕ (CP k × Bool)) (P : CP k' → Multiset (ℤ × ℂ)) (L : ℤ) (v : CP k) : IsQuotientOfEntire (ComplexPlaceFactorProduct g P L v) :=
  (IsQuotientOfEntire.prod _ fun w _ => gammaQuotient_H _ _).mul (IsQuotientOfEntire.prod _ fun w _ => gammaQuotient_H _ _)
variable {h}
theorem fib {g : CP k' → RP k ⊕ (CP k × Bool)} (hg : ∀ w, IsPlaceBelow h w (g w)) (P : CP k' → Multiset (ℤ × ℂ)) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) :
    ∏ w, TotallyRealFunctoriality.RealPlaceInduction.H (P w) (bl h q w) (s + bz h p w) =
      (∏ v, RealPlaceFactorProduct g P v (s + p.1 v)) * ∏ v, ComplexPlaceFactorProduct g P (q.2 v) v (s + p.2 v) := by
  rw [← Finset.prod_fiberwise Finset.univ g, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w m => ?_
    have e : φb h w = v.1.embedding := by
      have := hg w
      rw [(Finset.mem_filter.1 m).2] at this
      exact this
    simp only [bl, bz, e, embeddingCases_real]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [ComplexPlaceFactorProduct, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun w m => ?_
      have e : φb h w = v.1.embedding := by
        have := hg w
        rw [(Finset.mem_filter.1 m).2] at this
        exact this
      simp only [bl, bz, e, embeddingCases_complex]
    · refine Finset.prod_congr rfl fun w m => ?_
      have e : φb h w = conjugation₂ v.1.embedding := by
        have := hg w
        rw [(Finset.mem_filter.1 m).2] at this
        exact this
      simp only [bl, bz, e, embeddingCases_conj]
theorem m_eq (D : Dat k) (X : Isob k) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) :
    mN X D.d q p s / multisetDenominatorProduct X D.d q p s = (X.map fun σ => TotallyRealFunctoriality.RealPlaceInduction.gD (D.d σ) (tp q p) s).prod := by
  have a := TotallyRealFunctoriality.Ba.swap X D.d (tp q p) s
  have b : (X.map fun σ => TotallyRealFunctoriality.RealPlaceInduction.gD (D.d σ) (tp q p) s) = X.map fun i => ∏ j, TotallyRealFunctoriality.Ba.gN (D.d i) (TotallyRealFunctoriality.Ba.qj (tp q p) j) (TotallyRealFunctoriality.Ba.pj (tp q p) j) s /
      TotallyRealFunctoriality.Ba.gD (D.d i) (TotallyRealFunctoriality.Ba.qj (tp q p) j) (TotallyRealFunctoriality.Ba.pj (tp q p) j) s := Multiset.map_congr rfl fun σ _ => TotallyRealFunctoriality.Ba.gammaPair_eq_prod_gammaNum_div_gammaDen _ _ s
  rw [b, a, Fin.prod_univ_one]
  rfl
variable [IsTotallyComplex k']
theorem T_fib {g : CP k' → RP k ⊕ (CP k × Bool)} (hg : ∀ w, IsPlaceBelow h w (g w)) {m : ℕ} (lT : CP k' → Fin m → ℤ) (zT : CP k' → Fin m → ℂ)
    (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : T h lT zT q p s =
      (∏ v, RealPlaceFactorProduct g (fun w => Finset.univ.val.map fun i => (lT w i, zT w i)) v (s + p.1 v)) *
        ∏ v, ComplexPlaceFactorProduct g (fun w => Finset.univ.val.map fun i => (lT w i, zT w i)) (q.2 v) v (s + p.2 v) := by
  rw [← fib hg]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [TotallyRealFunctoriality.RealPlaceInduction.H, Multiset.map_map, Function.comp_def, TotallyRealFunctoriality.RealPlaceInduction.complexGamma_add_shift]
  rfl
theorem sep_all (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) {τ : CF k'} {X : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c) (D : Dat k) (D' : Dat k')
    {g : CP k' → RP k ⊕ (CP k × Bool)} (hg : ∀ w, IsPlaceBelow h w (g w)) (q : ArchimedeanDiscreteParameter k) :
    (∀ v y, meromorphicOrderAt (TotallyRealFunctoriality.Rx.G (D.ch X v) (q.1 v)) y = meromorphicOrderAt (RealPlaceFactorProduct g τ.f.parC v) y) ∧
      ∀ v y, meromorphicOrderAt (TotallyRealFunctoriality.RealPlaceInduction.H (coI X v) (q.2 v)) y = meromorphicOrderAt (ComplexPlaceFactorProduct g τ.f.parC (q.2 v) v) y := by
  refine TotallyRealFunctoriality.RealPlaceInduction.meromorphicOrderAt_eq_of_separation hd q _ (RealPlaceFactorProduct g τ.f.parC) _ (fun v => ComplexPlaceFactorProduct g τ.f.parC (q.2 v) v) (fun v => gammaQuotient_G _ _) (Rr_satisfies_Rq g _) (fun v => gammaQuotient_H _ _)
    (fun v => rq_complexPlaceFactorProduct g _ _ v) fun t χ uχ iχ => ?_
  set p : ArchimedeanContinuousParameter k := (fun w => t.1 w * I, fun w => t.2 w * I) with hp
  have S := side_all hx hd hG (D'.ind τ) D.d D.ind q p
  refine ⟨∏ᶠ v, c v, BaseChangeAndInduction.Ar.finprod_ne hG.2.2.2.2.1, ?_⟩
  filter_upwards [S] with s e
  rw [m_eq, D.prod, T_fib hg] at e
  have P : (fun w => Finset.univ.val.map fun i => ((D'.d τ).l w i, (D'.d τ).z w i)) = τ.f.parC := funext fun w => D'.c τ w
  rw [P] at e
  exact e.symm
end
end CyclicBaseChange.C.ComplexInductionParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.ComplexInductionParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants coI realParameterOfSum)
open TotallyRealFunctoriality.Ba (ArchimedeanContinuousParameter ArchimedeanDiscreteParameter)
open TotallyRealFunctoriality.Rx (gW IsProportional₂)
open TotallyRealFunctoriality.RealPlaceInduction (IsQuotientOfEntire Dat gammaQuotient_G gammaQuotient_H meromorphicOrderAt_eq_of_isProportional shift_param_zero H_ind small_re small_co small_ind fin_re fin_co)
def ng (φ : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := φ.map fun a => (-a.1, a.2)
theorem H_add (a b : Multiset (ℤ × ℂ)) (l : ℤ) (s : ℂ) : TotallyRealFunctoriality.RealPlaceInduction.H (a + b) l s = TotallyRealFunctoriality.RealPlaceInduction.H a l s * TotallyRealFunctoriality.RealPlaceInduction.H b l s := by
  simp [TotallyRealFunctoriality.RealPlaceInduction.H]
theorem H_sum {ι : Type} (T : Finset ι) (f : ι → Multiset (ℤ × ℂ)) (l : ℤ) (s : ℂ) :
    TotallyRealFunctoriality.RealPlaceInduction.H (∑ i ∈ T, f i) l s = ∏ i ∈ T, TotallyRealFunctoriality.RealPlaceInduction.H (f i) l s := TotallyRealFunctoriality.RealPlaceInduction.H_bind T.val f l s
theorem pr_H_neg (P : Multiset (ℤ × ℂ)) (L : ℤ) : IsProportional₂ (TotallyRealFunctoriality.RealPlaceInduction.H P (-L)) (TotallyRealFunctoriality.RealPlaceInduction.H (ng P) L) := by
  refine (IsProportional₂.mprod P fun a _ => (TotallyRealFunctoriality.RealPlaceInduction.isProportional_complexGamma_Kc (a.1 + -L) a.2).trans ((IsProportional₂.of_eq fun s => ?_).trans
    (TotallyRealFunctoriality.RealPlaceInduction.IsProportional.symm (TotallyRealFunctoriality.RealPlaceInduction.isProportional_complexGamma_Kc (-a.1 + L) a.2)))).trans (IsProportional₂.of_eq fun s => ?_)
  · rw [show -a.1 + L = -(a.1 + -L) by ring, Int.natAbs_neg]
  · simp [TotallyRealFunctoriality.RealPlaceInduction.H, ng, Multiset.map_map]
theorem big (M : Multiset (ℤ × ℂ)) : ∃ L : ℤ, ∀ a ∈ M, 0 < a.1 + L := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons x M ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨max L (1 - x.1), fun a ha => ?_⟩
    rcases Multiset.mem_cons.1 ha with rfl | m
    · have := le_max_right L (1 - a.1)
      omega
    · have := le_max_left L (1 - x.1)
      have := hL a m
      omega
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k'] {h : k ≤ k'}
variable {g : CP k' → RP k ⊕ (CP k × Bool)}
theorem re_eq (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {τ : CF k'} {X : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c)
    (hg : ∀ w, IsPlaceBelow h w (g w)) (v : RP k) : realParameterOfSum X v = ∑ w with g w = .inl v, weilInductionComplexReal (τ.f.parC w) := by
  obtain ⟨D⟩ := TotallyRealFunctoriality.RealPlaceInduction.dat_ex k
  obtain ⟨D'⟩ := TotallyRealFunctoriality.RealPlaceInduction.dat_ex k'
  have sm : ∀ w, ∀ a ∈ τ.f.parC w, |a.2.re| < 1 / 2 := fun w a m =>
    (hm k' τ.rk τ.f τ.2 hG.1).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq τ.f w _).2 rfl) a m
  refine fin_re (small_re hm hG.2.1 v) (fun a ha => ?_) fun j x => ?_
  · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 ha
    exact small_ind (sm w) a m
  · have p1 : IsProportional₂ (TotallyRealFunctoriality.Rx.G (D.ch X v) j.toNat) (gW (realParameterOfSum X v) j) := by
      have := TotallyRealFunctoriality.Rx.one_M (D.bk X v) j
      rwa [D.expand_blocks_eq_characters, D.blocks_map_fst_eq_realParameterOfSum] at this
    have p2 : IsProportional₂ (RealPlaceFactorProduct g τ.f.parC v) (gW (∑ w with g w = .inl v, weilInductionComplexReal (τ.f.parC w)) j) := by
      refine (TotallyRealFunctoriality.RealPlaceInduction.IsProportional.finprod _ fun w _ => ?_).trans (IsProportional₂.of_eq fun s => (TotallyRealFunctoriality.RealPlaceInduction.gW_sum_eq_prod _ _ j s).symm)
      have := H_ind (τ.f.parC w) 0 j
      rwa [shift_param_zero] at this
    rw [meromorphicOrderAt_eq_of_isProportional (gammaQuotient_G _ _) p1, meromorphicOrderAt_eq_of_isProportional (Rr_satisfies_Rq g _ v) p2]
    exact (sep_all hx hd hG D D' hg (fun _ => j.toNat, 0)).1 v x
theorem co_eq (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {τ : CF k'} {X : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c)
    (hg : ∀ w, IsPlaceBelow h w (g w)) (v : CP k) : coI X v = (∑ w with g w = .inr (v, false), τ.f.parC w) +
      ∑ w with g w = .inr (v, true), ng (τ.f.parC w) := by
  obtain ⟨D⟩ := TotallyRealFunctoriality.RealPlaceInduction.dat_ex k
  obtain ⟨D'⟩ := TotallyRealFunctoriality.RealPlaceInduction.dat_ex k'
  have sm : ∀ w, ∀ a ∈ τ.f.parC w, |a.2.re| < 1 / 2 := fun w a m =>
    (hm k' τ.rk τ.f τ.2 hG.1).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq τ.f w _).2 rfl) a m
  set R := (∑ w with g w = .inr (v, false), τ.f.parC w) + ∑ w with g w = .inr (v, true), ng (τ.f.parC w) with hR
  obtain ⟨L, hL⟩ := big (coI X v + R)
  refine fin_co (small_co hm hG.2.1 v) (fun a ha => ?_) L (fun a m => hL a (Multiset.mem_add.2 (.inl m)))
    (fun a m => hL a (Multiset.mem_add.2 (.inr m))) fun x => ?_
  · rcases Multiset.mem_add.1 ha with m | m
    · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 m
      exact sm w a m
    · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 m
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
      exact sm w b hb
  · have p : IsProportional₂ (ComplexPlaceFactorProduct g τ.f.parC L v) (TotallyRealFunctoriality.RealPlaceInduction.H R L) := by
      refine ((TotallyRealFunctoriality.RealPlaceInduction.IsProportional.finprod _ fun w _ => IsProportional₂.of_eq fun s => rfl).mul (TotallyRealFunctoriality.RealPlaceInduction.IsProportional.finprod _ fun w _ => pr_H_neg (τ.f.parC w) L)).trans
        (IsProportional₂.of_eq fun s => ?_)
      rw [hR, H_add, H_sum, H_sum]
    rw [meromorphicOrderAt_eq_of_isProportional (rq_complexPlaceFactorProduct g _ L v) p]
    exact (sep_all hx hd hG D D' hg (0, fun _ => L)).2 v x
end
end CyclicBaseChange.C.ComplexInductionParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.ComplexInductionParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants coI realParameterOfSum)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters (φb ComplexPlaceParameter)
def EntireWithSameZeros (f g : ℂ → ℂ) : Prop := Differentiable ℂ f ∧ Differentiable ℂ g ∧ ∀ s, analyticOrderAt f s = analyticOrderAt g s
theorem EntireWithSameZeros.mul {f g f' g' : ℂ → ℂ} (a : EntireWithSameZeros f g) (b : EntireWithSameZeros f' g') : EntireWithSameZeros (fun s => f s * f' s) fun s => g s * g' s := by
  refine ⟨a.1.fun_mul b.1, a.2.1.fun_mul b.2.1, fun s => ?_⟩
  have e1 := analyticOrderAt_mul (a.1.analyticAt s) (b.1.analyticAt s)
  have e2 := analyticOrderAt_mul (a.2.1.analyticAt s) (b.2.1.analyticAt s)
  show analyticOrderAt (f * f') s = analyticOrderAt (g * g') s
  rw [e1, e2, a.2.2, b.2.2]
theorem EntireWithSameZeros.prod {ι : Type} (T : Finset ι) {f g : ι → ℂ → ℂ} (h : ∀ i ∈ T, EntireWithSameZeros (f i) (g i)) :
    EntireWithSameZeros (fun s => ∏ i ∈ T, f i s) fun s => ∏ i ∈ T, g i s := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact ⟨differentiable_const _, differentiable_const _, fun _ => rfl⟩
  | insert a T na ih =>
    simp only [Finset.prod_insert na]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i m => h i (Finset.mem_insert_of_mem m))
theorem EntireWithSameZeros.of_eq {f g : ℂ → ℂ} (d : Differentiable ℂ f) (e : f = g) : EntireWithSameZeros f g := e ▸ ⟨d, d, fun _ => rfl⟩
theorem invLComplex_zero_left (ψ : Multiset (ℤ × ℂ)) (s : ℂ) : iLC 0 ψ s = 1 := by simp [iLC]
theorem invLReal_zero_left (ψ : Multiset (RI × ℝ)) (s : ℂ) : iLR 0 ψ s = 1 := by
  simp [iLR, Loc.tenP, Loc.ParameterLFactorInv]
section
variable (hP : SmallParametersDetermined)
include hP
theorem invLComplex_bind_left {ι : Type} (A : Multiset ι) (f : ι → Multiset (ℤ × ℂ)) (ψ) (s : ℂ) :
    iLC (A.bind f) ψ s = (A.map fun a => iLC (f a) ψ s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [invLComplex_zero_left]
  | cons a A ih => rw [Multiset.cons_bind, (hP.2.1 _ _).2.2.2.2, ih]; simp
theorem invLReal_bind_left {ι : Type} (A : Multiset ι) (f : ι → Multiset (RI × ℝ)) (ψ) (s : ℂ) :
    iLR (A.bind f) ψ s = (A.map fun a => iLR (f a) ψ s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [invLReal_zero_left]
  | cons a A ih => rw [Multiset.cons_bind, (hP.2.2.1 _ _).2.2.2, ih]; simp
theorem invLComplex_bind_right {ι : Type} (A : Multiset ι) (f : ι → Multiset (ℤ × ℂ)) (φ) (s : ℂ) :
    iLC φ (A.bind f) s = (A.map fun a => iLC φ (f a) s).prod := by
  rw [(hP.2.1 _ _).2.2.1, invLComplex_bind_left hP]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => by rw [(hP.2.1 _ _).2.2.1])
theorem invLReal_bind_right {ι : Type} (A : Multiset ι) (f : ι → Multiset (RI × ℝ)) (φ) (s : ℂ) :
    iLR φ (A.bind f) s = (A.map fun a => iLR φ (f a) s).prod := by
  rw [(hP.2.2.1 _ _).2.2.1, invLReal_bind_left hP]
  exact congrArg _ (Multiset.map_congr rfl fun a _ => by rw [(hP.2.2.1 _ _).2.2.1])
theorem invLComplex_finset_sum {ι : Type} (T : Finset ι) (f : ι → Multiset (ℤ × ℂ)) (ψ) (s : ℂ) :
    iLC (∑ i ∈ T, f i) ψ s = ∏ i ∈ T, iLC (f i) ψ s := invLComplex_bind_left hP T.val f ψ s
theorem invLReal_finset_sum {ι : Type} (T : Finset ι) (f : ι → Multiset (RI × ℝ)) (ψ) (s : ℂ) :
    iLR (∑ i ∈ T, f i) ψ s = ∏ i ∈ T, iLR (f i) ψ s := invLReal_bind_left hP T.val f ψ s
theorem invLComplex_neg_left_eq_neg_right (φ ψ : Multiset (ℤ × ℂ)) : iLC (ng φ) ψ = iLC φ (ng ψ) := by
  have e := (hP.2.1 φ (ng ψ)).2.2.2.1
  have n : (ng ψ).map (fun x => (-x.1, x.2)) = ψ := by simp [ng, Multiset.map_map]
  rw [n] at e
  exact e
variable {k : Fld} [NumberField k]
theorem lhs (X A : Isob k) (s : ℂ) : (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod =
    (∏ v, iLR (realParameterOfSum X v) (realParameterOfSum A v) s) * ∏ v, iLC (coI X v) (coI A v) s := by
  simp only [invArchRankinSelbergL, invArchLFactorOfParameters, Multiset.prod_map_mul, TotallyRealFunctoriality.RealPlaceInduction.multiset_prod_map_prod_comm_complex]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [realParameterOfSum, invLReal_bind_left hP]
    refine congrArg _ (Multiset.map_congr rfl fun σ _ => ?_)
    rw [realParameterOfSum, invLReal_bind_right hP]
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [coI, invLComplex_bind_left hP]
    refine congrArg _ (Multiset.map_congr rfl fun σ _ => ?_)
    rw [coI, invLComplex_bind_right hP]
variable {k' : Fld} [NumberField k'] {h : k ≤ k'} {g : CP k' → RP k ⊕ (CP k × Bool)}
theorem rhs (hg : ∀ w, IsPlaceBelow h w (g w)) (f : CP k' → ℂ) : ∏ w, f w = (∏ v : RP k, ∏ w with g w = .inl v, f w) *
    ∏ v : CP k, (∏ w with g w = .inr (v, false), f w) * ∏ w with g w = .inr (v, true), f w := by
  rw [← Finset.prod_fiberwise Finset.univ g, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  congr 1
  exact Finset.prod_congr rfl fun v _ => mul_comm _ _
theorem dm_of_real_place_below (A : Isob k) {w : CP k'} {v : RP k} (hw : g w = .inl v) (hg : ∀ w, IsPlaceBelow h w (g w)) : ComplexPlaceParameter h A w = restrictRealParameterToComplex (realParameterOfSum A v) := by
  have e : φb h w = v.1.embedding := by
    have := hg w
    rw [hw] at this
    exact this
  simp only [ComplexPlaceParameter, e, embeddingCases_real]
theorem dm_of_complex_place_below (A : Isob k) {w : CP k'} {v : CP k} (hw : g w = .inr (v, false)) (hg : ∀ w, IsPlaceBelow h w (g w)) : ComplexPlaceParameter h A w = coI A v := by
  have e : φb h w = v.1.embedding := by
    have := hg w
    rw [hw] at this
    exact this
  simp only [ComplexPlaceParameter, e, embeddingCases_complex]
theorem Dm_eq_ng_coI_of_inr_true (A : Isob k) {w : CP k'} {v : CP k} (hw : g w = .inr (v, true)) (hg : ∀ w, IsPlaceBelow h w (g w)) : ComplexPlaceParameter h A w = ng (coI A v) := by
  have e : φb h w = conjugation₂ v.1.embedding := by
    have := hg w
    rw [hw] at this
    exact this
  simp only [ComplexPlaceParameter, e, embeddingCases_conj, ng]
variable [IsTotallyComplex k']
theorem ord_eq (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {τ : CF k'} {X : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c) (A : Isob k) (s : ℂ) :
    analyticOrderAt (fun s => (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod) s =
      analyticOrderAt (fun s => ∏ w, iLC (ComplexPlaceParameter h A w) (τ.f.parC w) s) s := by
  choose g hg using exists_isPlaceBelow (k := k) (k' := k') h
  have dC := fun φ ψ => (hP.2.1 φ ψ).1
  have dR := fun φ ψ => (hP.2.2.1 φ ψ).1
  rw [show (fun s => (X.map fun σ => (A.map fun π => invArchRankinSelbergL σ.f π.f s).prod).prod) = fun s =>
    (∏ v, iLR (realParameterOfSum X v) (realParameterOfSum A v) s) * ∏ v, iLC (coI X v) (coI A v) s from funext (lhs hP X A),
    show (fun s => ∏ w, iLC (ComplexPlaceParameter h A w) (τ.f.parC w) s) = fun s => (∏ v : RP k, ∏ w with g w = .inl v, iLC (ComplexPlaceParameter h A w) (τ.f.parC w) s) *
      ∏ v : CP k, (∏ w with g w = .inr (v, false), iLC (ComplexPlaceParameter h A w) (τ.f.parC w) s) *
        ∏ w with g w = .inr (v, true), iLC (ComplexPlaceParameter h A w) (τ.f.parC w) s from funext fun s => rhs hP hg _]
  refine ((EntireWithSameZeros.prod Finset.univ fun v _ => ?_).mul (EntireWithSameZeros.prod Finset.univ fun v _ => ?_)).2.2 s
  · have e : iLR (realParameterOfSum X v) (realParameterOfSum A v) = fun s => ∏ w with g w = .inl v, iLR (weilInductionComplexReal (τ.f.parC w)) (realParameterOfSum A v) s := funext fun s => by
      rw [re_eq hx hd hm hG hg v, invLReal_finset_sum hP]
    rw [e]
    refine EntireWithSameZeros.prod _ fun w m => ?_
    have hw := (Finset.mem_filter.1 m).2
    refine ⟨dR _ _, dC _ _, fun s => ?_⟩
    rw [hP.2.2.2, dm_of_real_place_below hP A hw hg, (hP.2.1 _ _).2.2.1]
  · refine EntireWithSameZeros.of_eq (dC _ _) (funext fun s => ?_)
    rw [co_eq hx hd hm hG hg v, (hP.2.1 _ _).2.2.2.2, invLComplex_finset_sum hP, invLComplex_finset_sum hP]
    congr 1
    · refine Finset.prod_congr rfl fun w m => ?_
      rw [dm_of_complex_place_below hP A (Finset.mem_filter.1 m).2 hg, (hP.2.1 _ _).2.2.1]
    · refine Finset.prod_congr rfl fun w m => ?_
      rw [Dm_eq_ng_coI_of_inr_true hP A (Finset.mem_filter.1 m).2 hg, invLComplex_neg_left_eq_neg_right hP, (hP.2.1 _ _).2.2.1]
end
end CyclicBaseChange.C.ComplexInductionParameters
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange (PairExponentFunction)
open BaseChangeAndInduction.LocalBaseChange₃ (omI)
open UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters (ComplexPlaceParameter card_archimedeanBaseChangeDatum abs_re_archimedeanBaseChangeDatum_lt_half pz_qz_Dm_eq_bA sum_fst_snd_eq_of_pq_eq heckeCharCompNorm_isobaricCentralCharacter G_eq re_empty bA)
namespace ComplexInductionParameters
theorem arch_at (hx : MbX) (hB : ArchimedeanBoundAllTwists) (hP : SmallParametersDetermined) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k']
    (h : k ≤ k') : ArchBAtX h := by
  intro A n hn uA hrk
  obtain ⟨D⟩ := TotallyRealFunctoriality.RealPlaceInduction.dat_ex k
  have hm : RankinSelbergTheory.ArchimedeanComponentProperty := RankinSelbergTheory.H.MS_holds
  have := re_empty (k' := k')
  choose b hb using fun w : CP k' => UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters.enum (ComplexPlaceParameter h A w) ((card_archimedeanBaseChangeDatum h A w).trans hrk)
  have sm : ∀ w i, |(b w i).2.re| < 1 / 2 := fun w i => abs_re_archimedeanBaseChangeDatum_lt_half h hm uA w _ (by
    rw [hb]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have uω : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)) := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.UH_nmH h (UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.unitary_isobaricCentralCharacter uA)
  have cc : ∀ w (y : ℂˣ), ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)).co w y : ℂ) = chC (∑ i, (b w i).1) (∑ i, (b w i).2) y := fun w y => by
    obtain ⟨p, q⟩ := pz_qz_Dm_eq_bA h D A w
    obtain ⟨f1, f2⟩ := sum_fst_snd_eq_of_pq_eq p q
    rw [heckeCharCompNorm_isobaricCentralCharacter h D, ← f1, ← f2, hb]
    simp only [Multiset.map_map, Function.comp_def]
    rfl
  obtain ⟨𝒲, fam, H⟩ := hB k' n 0 (fun w i => (b w i).1) 0 (0, fun w i => (b w i).2) (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)) hn uω
    (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun i => ⟨fun w => isEmptyElim w, fun w => sm w i⟩)
    (UnitaryWhittaker.ArchimedeanExponentAgreement.cen_of _ _ _ _ (fun w => isEmptyElim w) fun w x => cc w x)
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A), 𝒲, 1, uω, fam, one_ne_zero, fun w hg => UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.cc_good h A w hg, fun τ X c G hGI hG => ?_⟩
  obtain ⟨e', u', l', z', a, a', iI, eq, fa, ia, ord⟩ := H τ hGI.1
  refine ⟨a, a', fa, ia, fun s _ _ => le_of_eq ?_, ?_⟩
  · refine (ord s).trans (Eq.trans (congrArg (analyticOrderAt · s) (funext fun s => ?_)) (ord_eq hP hx hd hm hGI A s).symm)
    simp only [invArchLFactorOfParameters, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [hb]
    rfl
  · have e1 := G_eq h D hx hd hGI uA (lT := l') (zT := z') iI hG
    have e2 : MeromorphicEq (fun s => ∏ w, PairExponentFunction (bA h D A w) (Finset.univ.val.map fun i => (l' w i, z' w i)) s)
        fun s => ∏ w, ∏ i, ∏ j, gC ((b w i).1 + l' w j) ((b w i).2 + z' w j) s := by
      refine (MeromorphicEq.prod _ fun w _ => ?_)
      obtain ⟨p, q⟩ := pz_qz_Dm_eq_bA h D A w
      have := UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange.Ps_map (b w) fun i => (l' w i, z' w i)
      rw [← hb] at this
      refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) this.symm
      rw [PairExponentFunction, PairExponentFunction, p, q]
    have e3 : MeromorphicEq (fun s => a s / a' s) fun s => ∏ w, ∏ i, ∏ j, gC ((b w i).1 + l' w j) ((b w i).2 + z' w j) s :=
      eq.trans (MeromorphicEq.of_eq fun s => by simp [ArchimedeanWhittakerTheory.TateGammaProduct, ArchimedeanWhittakerTheory.R.bp])
    refine e1.trans ?_
    rw [hrk]
    refine (MeromorphicEq.mul MeromorphicEq.rfl (e2.trans e3.symm)).trans (MeromorphicEq.of_eq fun s => ?_)
    ring
end ComplexInductionParameters
theorem archBmX (hx : TotallyRealFunctoriality.MbX) (hB : ArchimedeanBoundAllTwists) (hP : SmallParametersDetermined) (I : AutomorphicTensorProduct.In) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : ArchBaseChangeComplexQuadratic := by
  intro k k' _ _ d s σ η C hp _ hT
  have := hT
  exact ComplexInductionParameters.arch_at hx hB hP hd C.le
end CyclicBaseChange.C
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.C.InductionArchimedeanParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants coI realParameterOfSum)
open ComplexInductionParameters
open UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters (φb)
open ComplexEmbedding (conjugate)
def resRealComplexAddHom : Multiset (RI × ℝ) →+ Multiset (ℤ × ℂ) where
  toFun := restrictRealParameterToComplex
  map_zero' := by simp [restrictRealParameterToComplex]
  map_add' a b := Multiset.add_bind ..
def conjParameterAddHom : Multiset (ℤ × ℂ) →+ Multiset (ℤ × ℂ) where
  toFun := ng
  map_zero' := by simp [ng]
  map_add' a b := by simp [ng]
def pzAddHom : Multiset (ℤ × ℂ) →+ Multiset ℂ where
  toFun := pz
  map_zero' := by simp [pz]
  map_add' a b := by simp [pz]
theorem ng_involutive₂ (P : Multiset (ℤ × ℂ)) : ng (ng P) = P := by
  simp [ng, Multiset.map_map]
theorem res_one (a : ℤ × ℂ) : restrictRealParameterToComplex ((RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) = {a, (-a.1, a.2)} := by
  obtain ⟨l, z⟩ := a
  have hz : ((z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
  by_cases h : l = 0
  · subst h
    simp [RI.D, restrictRealParameterToComplex, hz]
  · obtain ⟨n, rfl | rfl⟩ := l.eq_nat_or_neg
    · have hn : 0 < n := by omega
      simp [RI.D, restrictRealParameterToComplex, hn]
    · have hn : 0 < n := by omega
      simp [RI.D, restrictRealParameterToComplex, hn]
      exact Multiset.pair_comm ..
theorem res_ind (P : Multiset (ℤ × ℂ)) : restrictRealParameterToComplex (weilInductionComplexReal P) = P + ng P := by
  induction P using Multiset.induction_on with
  | empty => simp [weilInductionComplexReal, restrictRealParameterToComplex, ng]
  | cons a P ih =>
    have e : restrictRealParameterToComplex (weilInductionComplexReal (a ::ₘ P)) = restrictRealParameterToComplex ((RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) + restrictRealParameterToComplex (weilInductionComplexReal P) := by
      have : weilInductionComplexReal (a ::ₘ P) = ((RI.D a.1.natAbs a.2.im).map fun c => (c, a.2.re)) + weilInductionComplexReal P := by simp [weilInductionComplexReal]
      rw [this]
      exact Multiset.add_bind ..
    rw [e, res_one, ih]
    simp only [ng, Multiset.map_cons, Multiset.insert_eq_cons]
    simpa using Multiset.cons_swap _ _ _
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem conjEmbedding_conjEmbedding₇ (φ : k →+* ℂ) : conjugation₂ (conjugation₂ φ) = φ := RingHom.ext fun x => by simp
theorem conjugate_embedding_eq (φ : k →+* ℂ) : conjugate φ = conjugation₂ φ := RingHom.ext fun x => by simp [ComplexEmbedding.conjugate_coe_eq]
theorem infinitePlace_mk_conjugate (φ : k →+* ℂ) : InfinitePlace.mk (conjugation₂ φ) = InfinitePlace.mk φ := by
  rw [← conjugate_embedding_eq]; exact InfinitePlace.mk_conjugate_eq φ
theorem embedding_ne_conjugate (w : CP k) : w.1.embedding ≠ conjugation₂ w.1.embedding := fun e => by
  have r : ComplexEmbedding.IsReal w.1.embedding := by
    rw [ComplexEmbedding.isReal_iff, conjugate_embedding_eq]; exact e.symm
  exact (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (InfinitePlace.isReal_iff.2 r)
theorem sum_emb [IsTotallyComplex k'] {M : Type} [AddCommMonoid M] (f : (k' →+* ℂ) → M) :
    ∑ φ, f φ = ∑ w : CP k', (f w.1.embedding + f (conjugation₂ w.1.embedding)) := by
  have tc : ∀ φ : k' →+* ℂ, (InfinitePlace.mk φ).IsComplex := fun φ => IsTotallyComplex.isComplex _
  rw [← Finset.sum_fiberwise Finset.univ (fun φ => (⟨InfinitePlace.mk φ, tc φ⟩ : CP k')) f]
  refine Finset.sum_congr rfl fun w _ => ?_
  have ne := embedding_ne_conjugate w
  have : (Finset.univ.filter fun φ : k' →+* ℂ => (⟨InfinitePlace.mk φ, tc φ⟩ : CP k') = w) =
      {w.1.embedding, conjugation₂ w.1.embedding} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    constructor
    · intro e
      have := InfinitePlace.mk_eq_iff.1 (e.trans w.1.mk_embedding.symm)
      rcases this with e | e
      · exact .inl e
      · right
        rw [← e, conjugate_embedding_eq, conjEmbedding_conjEmbedding₇]
    · rintro (e | e)
      · rw [e]; exact w.1.mk_embedding
      · rw [e, infinitePlace_mk_conjugate]; exact w.1.mk_embedding
  rw [this, Finset.sum_pair ne]
def ex : RP k ⊕ (CP k × Bool) → (k →+* ℂ)
  | .inl v => v.1.embedding
  | .inr (v, false) => v.1.embedding
  | .inr (v, true) => conjugation₂ v.1.embedding
def pl : RP k ⊕ (CP k × Bool) → InfinitePlace k
  | .inl v => v.1
  | .inr (v, _) => v.1
theorem mk_ex (x : RP k ⊕ (CP k × Bool)) : InfinitePlace.mk (ex x) = pl x := by
  rcases x with v | ⟨v, _ | _⟩
  · exact v.1.mk_embedding
  · exact v.1.mk_embedding
  · exact (infinitePlace_mk_conjugate _).trans v.1.mk_embedding
theorem ex_inj {x y : RP k ⊕ (CP k × Bool)} (e : ex x = ex y) : x = y := by
  have p : pl x = pl y := by rw [← mk_ex, ← mk_ex, e]
  rcases x with v | ⟨v, b⟩ <;> rcases y with u | ⟨u, c⟩
  · exact congrArg _ (Subtype.ext p)
  · exact absurd u.2 (InfinitePlace.not_isComplex_iff_isReal.2 (show (pl (.inr (u, c))).IsReal from p ▸ v.2))
  · exact absurd v.2 (InfinitePlace.not_isComplex_iff_isReal.2 (show (pl (.inr (v, b))).IsReal from p ▸ u.2))
  · have : v = u := Subtype.ext p
    subst this
    cases b <;> cases c
    · rfl
    · exact absurd e (embedding_ne_conjugate v)
    · exact absurd e.symm (embedding_ne_conjugate v)
    · rfl
theorem conjugate_embedding_eq_iff {φ ψ : k →+* ℂ} : conjugation₂ φ = ψ ↔ φ = conjugation₂ ψ :=
  ⟨fun e => by rw [← e, conjEmbedding_conjEmbedding₇], fun e => by rw [e, conjEmbedding_conjEmbedding₇]⟩
variable {h : k ≤ k'}
theorem placeBelow_iff_embedding_eq (w : CP k') (x) : IsPlaceBelow h w x ↔ φb h w = ex x := by
  rcases x with v | ⟨v, _ | _⟩ <;> exact Iff.rfl
theorem g_iff {g : CP k' → RP k ⊕ (CP k × Bool)} (hg : ∀ w, IsPlaceBelow h w (g w)) (w : CP k') (x) : φb h w = ex x ↔ g w = x :=
  ⟨fun e => ex_inj (((placeBelow_iff_embedding_eq w _).1 (hg w)).symm.trans e), fun e => e ▸ (placeBelow_iff_embedding_eq w _).1 (hg w)⟩
theorem sel {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) (f : ι → M) :
    ∑ w, (if p w then f w else 0) = ∑ w with p w, f w := (Finset.sum_filter ..).symm
variable [IsTotallyComplex k']
theorem parameter_embedding_eq_complexParameter (τ : CF k') (w : CP k') : τ.f.parameterAtEmbedding w.1.embedding = τ.f.parC w := BaseChangeAndInduction.Ar.embeddingParam_embedding₂ _ _
theorem parameter_conjugate_embedding (τ : CF k') (w : CP k') : τ.f.parameterAtEmbedding (conjugation₂ w.1.embedding) = ng (τ.f.parC w) := by
  rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ _ _ w ((infinitePlace_mk_conjugate _).trans w.1.mk_embedding), if_neg (embedding_ne_conjugate w).symm]
  rfl
theorem sum_par (τ : CF k') (φ : k →+* ℂ) : ∑ φ' with φ'.comp (incl h) = φ, τ.f.parameterAtEmbedding φ' =
    ∑ w, ((if φb h w = φ then τ.f.parC w else 0) + if conjugation₂ (φb h w) = φ then ng (τ.f.parC w) else 0) := by
  rw [Finset.sum_filter, sum_emb]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [parameter_embedding_eq_complexParameter, parameter_conjugate_embedding]
  rfl
theorem pE_eq_sum_parE (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {τ : CF k'} {X : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c) (φ : k →+* ℂ) :
    pE X φ = ∑ φ' with φ'.comp (incl h) = φ, τ.f.parameterAtEmbedding φ' := by
  choose g hg using exists_isPlaceBelow (k := k) h
  rw [sum_par]
  rcases emb_tri φ with ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩
  · have l : pE X v.1.embedding = restrictRealParameterToComplex (realParameterOfSum X v) := by
      simp only [pE, TotallyRealFunctoriality.TemperednessDescent.embeddingParameter_eq_restrict_realParameter _ v v.1.mk_embedding, realParameterOfSum]
      exact Multiset.bind_assoc.symm
    have cv : conjugation₂ v.1.embedding = v.1.embedding := by
      rw [← conjugate_embedding_eq]
      exact ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 v.2)
    have a : ∀ w, φb h w = v.1.embedding ↔ g w = .inl v := fun w => g_iff hg w (.inl v)
    have b : ∀ w, conjugation₂ (φb h w) = v.1.embedding ↔ g w = .inl v := fun w => by
      rw [← a w]
      exact conjugate_embedding_eq_iff.trans (by rw [cv])
    rw [l, re_eq hx hd hm hG hg v]
    show resRealComplexAddHom _ = _
    simp only [map_sum, a, b, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [show ∀ Q, resRealComplexAddHom (weilInductionComplexReal Q) = Q + ng Q from res_ind, Finset.sum_add_distrib]
  · have l : pE X v.1.embedding = coI X v := by simp only [pE, BaseChangeAndInduction.Ar.embeddingParam_embedding₂, coI]
    have a : ∀ w, φb h w = v.1.embedding ↔ g w = .inr (v, false) := fun w => g_iff hg w (.inr (v, false))
    have b : ∀ w, conjugation₂ (φb h w) = v.1.embedding ↔ g w = .inr (v, true) := fun w =>
      conjugate_embedding_eq_iff.trans (g_iff hg w (.inr (v, true)))
    rw [l, co_eq hx hd hm hG hg v]
    simp only [a, b, Finset.sum_add_distrib, ← Finset.sum_filter]
  · have l : pE X (conjugation₂ v.1.embedding) = ng (coI X v) := by
      simp only [pE, coI, BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ _ _ v ((infinitePlace_mk_conjugate _).trans v.1.mk_embedding), if_neg (embedding_ne_conjugate v).symm]
      rw [ng, Multiset.map_bind]
      rfl
    have a : ∀ w, φb h w = conjugation₂ v.1.embedding ↔ g w = .inr (v, true) := fun w => g_iff hg w (.inr (v, true))
    have b : ∀ w, conjugation₂ (φb h w) = conjugation₂ v.1.embedding ↔ g w = .inr (v, false) := fun w =>
      (conjugate_embedding_eq_iff.trans (by rw [conjEmbedding_conjEmbedding₇]; exact Iff.rfl)).trans (g_iff hg w (.inr (v, false)))
    rw [l, co_eq hx hd hm hG hg v]
    show conjParameterAddHom _ = _
    simp only [map_add, map_sum, a, b, Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [show ∀ Q, conjParameterAddHom (ng Q) = Q from ng_involutive₂]
    exact add_comm _ _
theorem infChar_automorphicInduction (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {τ : CF k'} {X : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter X φ = ∑ φ' with φ'.comp (incl h) = φ, isobaricInfinitesimalCharacter {τ} φ' := by
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, pE_eq_sum_parE hx hd hm hG]
  show pzAddHom _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun φ' _ => ?_
  simp [isobaricInfinitesimalCharacter, BaseChangeAndInduction.Ar.infChar_eq_pPart_param]
  rfl
end
end CyclicBaseChange.C.InductionArchimedeanParameters
end
end
