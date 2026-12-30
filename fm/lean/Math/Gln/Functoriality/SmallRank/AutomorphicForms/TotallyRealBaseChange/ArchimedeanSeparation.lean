import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanData
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
section
open NumberField Filter Complex
open scoped Topology Classical
noncomputable section
namespace TotallyRealFunctoriality.RealPlaceInduction
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction SymmetricPowerDeduction AutomorphicTensorProduct WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement
open Rx (Ch G tn Ex Bk ex gW ComplexGammaRatio IsProportional₂)
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
theorem meromorphicOrderAt_eq_of_separation (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (q : Ba.ArchimedeanDiscreteParameter k) (Lr Rr : RP k → ℂ → ℂ) (Lc Rc : CP k → ℂ → ℂ)
    (a : ∀ w, IsQuotientOfEntire (Lr w)) (b : ∀ w, IsQuotientOfEntire (Rr w)) (a' : ∀ w, IsQuotientOfEntire (Lc w)) (b' : ∀ w, IsQuotientOfEntire (Rc w))
    (H : ∀ (t : (RP k → ℝ) × (CP k → ℝ)) (χ : Hecke k), ArchimedeanWhittakerTheory.UHe χ → ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q.1 (fun w => t.1 w * I) q.2 (fun w => t.2 w * I) →
      ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq (fun s => (∏ w, Lr w (s + t.1 w * I)) * ∏ w, Lc w (s + t.2 w * I))
        fun s => c * ((∏ w, Rr w (s + t.1 w * I)) * ∏ w, Rc w (s + t.2 w * I))) :
    (∀ w y, meromorphicOrderAt (Lr w) y = meromorphicOrderAt (Rr w) y) ∧
      ∀ w y, meromorphicOrderAt (Lc w) y = meromorphicOrderAt (Rc w) y := by
  have D := (hd k q.1 q.2).preimage (Homeomorph.sumArrowHomeomorphProdArrow (ι := RP k) (ι' := CP k) (X := ℝ)).isOpenMap
  have key := meromorphicOrderAt_eq_of_prod_shift_eq (Sum.elim Lr Lc) (Sum.elim Rr Rc) (fun x => by cases x <;> simp [a, a']) (fun x => by cases x <;> simp [b, b'])
    _ D (fun t ht => by
      obtain ⟨χ, u, i⟩ := ht
      obtain ⟨c, c0, e⟩ := H _ χ u i
      refine ⟨c, c0, ?_⟩
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
      exact e)
  exact ⟨fun w y => key (.inl w) y, fun w y => key (.inr w) y⟩
theorem fin_re {φ φ' : Multiset (RI × ℝ)} (s : ∀ a ∈ φ, |a.2| < 1 / 2) (s' : ∀ a ∈ φ', |a.2| < 1 / 2)
    (h : ∀ j x, meromorphicOrderAt (gW φ j) x = meromorphicOrderAt (gW φ' j) x) : φ = φ' :=
  toRealWeilRep_inj ((DirichletSeriesPositivity.lemma102 _ _ h).2 (smallExp s) (smallExp s'))
def shL (L : ℤ) (φ : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := φ.map fun a => (a.1 + L, a.2)
theorem H_ind (φ : Multiset (ℤ × ℂ)) (L : ℤ) (j : Bool) : IsProportional₂ (H φ L) (gW (weilInductionComplexReal (shL L φ)) j) := by
  refine (Rx.IsProportional₂.mprod φ fun a _ => isProportional_complexGamma_Kc (a.1 + L) a.2).trans (Rx.IsProportional₂.of_eq fun s => ?_)
  rw [weilInductionComplexReal, shL, Multiset.bind_map, Rx.gW_bind_eq_prod]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [Rx.gW_map_D_eq_Kc, Complex.re_add_im]
def unI (L : ℤ) (b : RI × ℝ) : ℤ × ℂ := match b.1 with
  | .inr c => (((c.1 : ℕ) : ℤ) - L, (b.2 : ℂ) + c.2 * I)
  | .inl _ => 0
theorem ind_cons (a : ℤ × ℂ) (ψ : Multiset (ℤ × ℂ)) : weilInductionComplexReal (a ::ₘ ψ) = (RI.D a.1.natAbs a.2.im).map (fun c => (c, a.2.re)) + weilInductionComplexReal ψ :=
  Multiset.cons_bind ..
theorem map_unI_weilInductionComplexReal_shift (φ : Multiset (ℤ × ℂ)) (L : ℤ) (h : ∀ a ∈ φ, 0 < a.1 + L) : (weilInductionComplexReal (shL L φ)).map (unI L) = φ := by
  induction φ using Multiset.induction_on with
  | empty => simp [weilInductionComplexReal, shL]
  | cons a φ ih =>
    have e := ih fun b m => h b (by simp [m])
    have pa := h a (by simp)
    rw [show shL L (a ::ₘ φ) = (a.1 + L, a.2) ::ₘ shL L φ from Multiset.map_cons .., ind_cons, Multiset.map_add, e]
    have p0 : 0 < (a.1 + L).natAbs := Int.natAbs_pos.2 pa.ne'
    simp only [RI.D, dif_pos p0, Multiset.map_singleton, Multiset.singleton_add]
    congr 1
    refine Prod.ext ?_ ?_
    · show (((a.1 + L).natAbs : ℤ)) - L = a.1
      rw [Int.natAbs_of_nonneg pa.le]; ring
    · exact Complex.re_add_im _
theorem fin_co {φ φ' : Multiset (ℤ × ℂ)} (s : ∀ a ∈ φ, |a.2.re| < 1 / 2) (s' : ∀ a ∈ φ', |a.2.re| < 1 / 2) (L : ℤ)
    (p : ∀ a ∈ φ, 0 < a.1 + L) (p' : ∀ a ∈ φ', 0 < a.1 + L)
    (h : ∀ x, meromorphicOrderAt (H φ L) x = meromorphicOrderAt (H φ' L) x) : φ = φ' := by
  have sm : ∀ ψ : Multiset (ℤ × ℂ), (∀ a ∈ ψ, |a.2.re| < 1 / 2) → ∀ b ∈ weilInductionComplexReal (shL L ψ), |b.2| < 1 / 2 := fun ψ hψ b hb => by
    obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb
    exact hψ a' ha'
  have e := fin_re (sm φ s) (sm φ' s') fun j x => by
    rw [meromorphicOrderAt_eq_of_isProportional (gammaQuotient_H _ _) (H_ind φ L j), meromorphicOrderAt_eq_of_isProportional (gammaQuotient_H _ _) (H_ind φ' L j), h]
  rw [← map_unI_weilInductionComplexReal_shift φ L p, ← map_unI_weilInductionComplexReal_shift φ' L p', e]
section nm
variable {F K : CharactersWithLocalConditions.Fld} [NumberField F] [NumberField K] [IsTotallyReal F] (h : F ≤ K)
def vr (w : RP K) : RP F := ⟨w.1.comap (incl h), IsTotallyReal.isReal _⟩
def vc (w : CP K) : RP F := ⟨w.1.comap (incl h), IsTotallyReal.isReal _⟩
theorem ind_of (χ : Hecke K) (e : RP K → ℕ) (u : RP K → ℂ) (l : CP K → ℤ) (z : CP K → ℂ)
    (hr : ∀ w (y : ℝˣ), (χ.re w y : ℂ) = chR (e w) (u w) y) (hc : ∀ w (y : ℂˣ), (χ.co w y : ℂ) = chC (l w) (z w) y) :
    RankinSelbergTheory.Ind χ.cusp (fun w _ => e w) (fun w _ => u w) (fun w _ => l w) fun w _ => z w := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · have := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.exists_quasiCharacter_det_realisation (j := jR w) (V := χ.cusp.1) (AutomorphicRepresentationsGL.Loc.realCharHom (e w) (u w)) (AutomorphicRepresentationsGL.Loc.contDiffOn_realCharHom _ _) (RankinSelbergTheory.CuspFormTwists.cH χ) (fun g => by
      rw [RankinSelbergTheory.CuspFormTwists.cH_jR, AutomorphicRepresentationsGL.Loc.realCharHom_apply]
      exact (congrArg Units.val rfl).trans (hr w _)) (Submodule.subset_span rfl)
    simpa only [show (⇑(AutomorphicRepresentationsGL.Loc.realCharHom (e w) (u w))) = chR (e w) (u w) from funext fun x => AutomorphicRepresentationsGL.Loc.realCharHom_apply _ _ _] using this
  · exact ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.exists_quasiCharacter_det_realisation (j := jC w) (V := χ.cusp.1) (AutomorphicRepresentationsGL.Loc.complexCharHom (l w) (z w)) (AutomorphicRepresentationsGL.Loc.contDiffOn_complexCharHom _ _) (RankinSelbergTheory.CuspFormTwists.cH χ) (fun g => by
      rw [RankinSelbergTheory.CuspFormTwists.cH_jC]
      exact hc w _) (Submodule.subset_span rfl)
theorem isInduced_heckeCharCompNorm (χ : Hecke F) (q : RP F → ℕ) (p : RP F → ℂ) (hr : ∀ v (y : ℝˣ), (χ.re v y : ℂ) = chR (q v) (p v) y) :
    IsInducedFromArchimedeanData (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp (tp (fun w => q (vr h w), 0) (fun w => p (vr h w), fun w => p (vc h w))) := by
  let _ := (incl h).toAlgebra
  refine ind_of _ _ _ _ _ (fun w y => ?_) fun w y => ?_
  · exact (congrArg (fun z => (χ.χ z : ℂ)) (AutomorphicRepresentationsGL.relativeIdeleNorm_realInclusion w (vr h w) rfl y)).trans (hr _ y)
  · have r : w.1.embedding.comp (incl h) = (vc h w).1.embedding := by
      have : InfinitePlace.mk (w.1.embedding.comp (incl h)) = (vc h w).1 := by
        show _ = w.1.comap (incl h)
        rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
      rw [← this]
      exact (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 (this ▸ (vc h w).2))).symm
    rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_complex_component₂, r, AutomorphicRepresentationsGL.iE, AutomorphicRepresentationsGL.embeddingCases_real, ← AutomorphicRepresentationsGL.re_eq, hr]
    exact LocalCoefficients.BaseChangeRankOne.chR_normSq_eq_chC _ _ y
end nm
structure Dat (k : Fld) [NumberField k] where
  d : ∀ σ : CF k, Ba.InducedArchimedeanData k σ.rk
  ind : ∀ σ : CF k, IsInducedFromArchimedeanData σ.f (d σ)
  M : ∀ σ : CF k, RP k → Bk
  m1 : ∀ (σ : CF k) w, (M σ w).map Prod.fst = σ.f.parR w
  m2 : ∀ (σ : CF k) w, Rx.chM (d σ) w = ex (M σ w)
  c : ∀ (σ : CF k) w, chK (d σ) w = σ.f.parC w
section dat
variable {k : Fld} [NumberField k]
theorem dat_ex (k : Fld) [NumberField k] : Nonempty (Dat k) := by
  choose d hi hM hc using fun σ : CF k => ind_all σ.f
  choose M m1 m2 using hM
  exact ⟨⟨d, hi, M, m1, m2, hc⟩⟩
def Dat.ch (D : Dat k) (A : Isob k) (w : RP k) : Ch := A.bind fun σ => Rx.chM (D.d σ) w
def Dat.bk (D : Dat k) (A : Isob k) (w : RP k) : Bk := A.bind fun σ => D.M σ w
theorem Dat.blocks_map_fst_eq_realParameterOfSum (D : Dat k) (A : Isob k) (w : RP k) : (D.bk A w).map Prod.fst = realParameterOfSum A w := by
  simp only [Dat.bk, Multiset.map_bind, D.m1]
  rfl
theorem Dat.expand_blocks_eq_characters (D : Dat k) (A : Isob k) (w : RP k) : ex (D.bk A w) = D.ch A w := by
  simp only [Dat.bk, Dat.ch, Rx.ex, Multiset.bind_assoc, D.m2]
theorem H_bind {ι : Type} (A : Multiset ι) (f : ι → Multiset (ℤ × ℂ)) (l s) : H (A.bind f) l s = (A.map fun a => H (f a) l s).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [H]
  | cons a A ih => simp only [Multiset.cons_bind, Multiset.map_cons, Multiset.prod_cons, ← ih]; simp [H]
theorem multiset_prod_map_prod_comm_complex {ι κ : Type} (A : Multiset ι) (T : Finset κ) (f : ι → κ → ℂ) :
    (A.map fun a => ∏ w ∈ T, f a w).prod = ∏ w ∈ T, (A.map fun a => f a w).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [ih, Finset.prod_mul_distrib]
theorem Dat.complexParam_sum_eq_bind (D : Dat k) (A : Isob k) (w : CP k) : coI A w = A.bind fun σ => chK (D.d σ) w := by
  simp only [D.c]
  rfl
theorem Dat.prod (D : Dat k) (A : Isob k) (q : Ba.ArchimedeanDiscreteParameter k) (p : Ba.ArchimedeanContinuousParameter k) (s : ℂ) :
    (A.map fun σ => gD (D.d σ) (tp q p) s).prod =
      (∏ w, G (D.ch A w) (q.1 w) (s + p.1 w)) * ∏ w, H (coI A w) (q.2 w) (s + p.2 w) := by
  simp only [gD_tp_eq_prod_G_mul_prod_H, Multiset.prod_map_mul, multiset_prod_map_prod_comm_complex, D.complexParam_sum_eq_bind, H_bind, Dat.ch, Rx.G_bind]
theorem small_re (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) (w : RP k) : ∀ a ∈ realParameterOfSum A w, |a.2| < 1 / 2 := fun a ha => by
  obtain ⟨σ, m, h⟩ := Multiset.mem_bind.1 ha
  exact (hm k σ.rk σ.f σ.2 (uA σ m)).1 w _ ((LocalHarmonicAnalysis.parR_iff σ.f w _).2 rfl) a h
theorem small_co (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) (w : CP k) : ∀ a ∈ coI A w, |a.2.re| < 1 / 2 := fun a ha => by
  obtain ⟨σ, m, h⟩ := Multiset.mem_bind.1 ha
  exact (hm k σ.rk σ.f σ.2 (uA σ m)).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq σ.f w _).2 rfl) a h
theorem small_ind {ψ : Multiset (ℤ × ℂ)} (h : ∀ a ∈ ψ, |a.2.re| < 1 / 2) : ∀ b ∈ weilInductionComplexReal ψ, |b.2| < 1 / 2 := fun b hb => by
  obtain ⟨a, ha, hb⟩ := Multiset.mem_bind.1 hb
  obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hb
  exact h a ha
theorem shift_param_zero (φ : Multiset (ℤ × ℂ)) : shL 0 φ = φ := by simp [shL]
theorem gW_sum_eq_prod {ι : Type} (T : Finset ι) (f : ι → Multiset (RI × ℝ)) (j s) : gW (∑ i ∈ T, f i) j s = ∏ i ∈ T, gW (f i) j s :=
  Rx.gW_bind_eq_prod T.val f j s
end dat
end TotallyRealFunctoriality.RealPlaceInduction
end
end
section
open NumberField Filter Complex
open scoped Topology Classical
noncomputable section
namespace TotallyRealFunctoriality.RealPlaceInduction
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction SymmetricPowerDeduction AutomorphicTensorProduct WeilDeligneTheory
open Rx (Ch G tn Ex Bk ex gW ComplexGammaRatio IsProportional₂)
def Q (k : ℕ) (U : ℂ) : Ch := (k + 1, U + (k : ℂ) / 2) ::ₘ {(0, U - (k : ℂ) / 2)}
theorem G_Q (a : ℕ × ℂ) (k U s) : G (tn {a} (Q k U)) 0 s =
    gR (a.1 + (k + 1) + 0) (a.2 + (U + (k : ℂ) / 2)) s * gR (a.1 + 0 + 0) (a.2 + (U - (k : ℂ) / 2)) s := by
  simp [tn, Q, Rx.G]
theorem isProportional_gamma_tensor_singleton (a : ℕ × ℂ) (k U) : IsProportional₂ (G (tn {a} (Q k U)) 0) (ComplexGammaRatio ((k : ℂ) / 2) (a.2 + U)) :=
  (Rx.IsProportional₂.of_eq (G_Q a k U)).trans (Rx.pair k _ _ _ (a.2 + U) (e₂ := a.1 + 0 + 0) (by omega) (by ring) (by ring))
theorem G_add (P P' : Ch) (q s) : G (P + P') q s = G P q s * G P' q s := by simp [Rx.G]
theorem tn_add_left_Ch (P P' R : Ch) : tn (P + P') R = tn P R + tn P' R := by simp [tn]
theorem isProportional_mul_complexGamma_pair (k κ : ℕ) (l : ℤ) (hk : k = l.natAbs) (Y : ℂ) :
    IsProportional₂ (fun s => ComplexGammaRatio ((k : ℂ) / 2 + (κ : ℂ) / 2) Y s * ComplexGammaRatio ((k : ℂ) / 2 - (κ : ℂ) / 2) Y s)
      (fun s => gC ((κ : ℤ) + l) Y s * gC (-(κ : ℤ) + l) Y s) := by
  have a1 := Pr_Kc_natAbs_half ((k : ℤ) + κ) Y
  have a2 := Pr_Kc_natAbs_half ((k : ℤ) - κ) Y
  have e1 : ((((k : ℤ) + κ : ℤ) : ℂ) / 2) = (k : ℂ) / 2 + (κ : ℂ) / 2 := by push_cast; ring
  have e2 : ((((k : ℤ) - κ : ℤ) : ℂ) / 2) = (k : ℂ) / 2 - (κ : ℂ) / 2 := by push_cast; ring
  rw [e1] at a1
  rw [e2] at a2
  refine (a1.mul a2).trans ?_
  rcases le_total 0 l with h | h
  · have n1 : ((k : ℤ) + κ).natAbs = ((κ : ℤ) + l).natAbs := by omega
    have n2 : ((k : ℤ) - κ).natAbs = (-(κ : ℤ) + l).natAbs := by omega
    rw [n1, n2]
    exact IsProportional.symm ((isProportional_complexGamma_Kc _ Y).mul (isProportional_complexGamma_Kc _ Y))
  · have n1 : ((k : ℤ) + κ).natAbs = (-(κ : ℤ) + l).natAbs := by omega
    have n2 : ((k : ℤ) - κ).natAbs = ((κ : ℤ) + l).natAbs := by omega
    rw [n1, n2]
    exact (IsProportional.symm ((isProportional_complexGamma_Kc _ Y).mul (isProportional_complexGamma_Kc _ Y))).trans (Rx.IsProportional₂.of_eq fun s => mul_comm _ _)
theorem blk (a : RI × ℝ) (ε : ℕ) (l : ℤ) (U : ℂ) :
    IsProportional₂ (G (tn (Ex a ε) (Q l.natAbs U)) 0) (fun s => H (AutomorphicRepresentationsGL.restrictRealParameterToComplex {a}) l (s + U)) := by
  obtain ⟨c | c, x⟩ := a
  · have e : AutomorphicRepresentationsGL.restrictRealParameterToComplex {(.inl c, x)} = {(0, (x : ℂ) + c.2 * I)} := by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
    rw [e, Rx.Ex_l]
    refine (isProportional_gamma_tensor_singleton _ _ U).trans (IsProportional.symm ?_)
    refine (Rx.IsProportional₂.of_eq fun s => ?_).trans (isProportional_complexGamma_Kc l ((x : ℂ) + c.2 * I + U))
    simp [H, complexGamma_add_shift]
  · have e : AutomorphicRepresentationsGL.restrictRealParameterToComplex {(.inr c, x)} = (((c.1 : ℕ) : ℤ), (x : ℂ) + c.2 * I) ::ₘ {(-((c.1 : ℕ) : ℤ), (x : ℂ) + c.2 * I)} := by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
    rw [e, Rx.Ex_r, ← Multiset.singleton_add, tn_add_left_Ch]
    set V : ℂ := (x : ℂ) + c.2 * I
    set κ : ℕ := (c.1 : ℕ)
    set k := l.natAbs with hk
    have p1 := isProportional_gamma_tensor_singleton (κ + 1 + ε, V + (κ : ℂ) / 2) k U
    have p2 := isProportional_gamma_tensor_singleton (ε, V - (κ : ℂ) / 2) k U
    refine (Rx.IsProportional₂.of_eq fun s => G_add _ _ _ _).trans ((p1.mul p2).trans ?_)
    refine (Rx.IsProportional₂.of_eq fun s => ?_).trans ((isProportional_mul_complexGamma_pair k κ l hk (V + U)).trans (Rx.IsProportional₂.of_eq fun s => ?_))
    · show ComplexGammaRatio _ (V + (κ : ℂ) / 2 + U) s * ComplexGammaRatio _ (V - (κ : ℂ) / 2 + U) s = _
      rw [show V + (κ : ℂ) / 2 + U = (V + U) + (κ : ℂ) / 2 by ring, show V - (κ : ℂ) / 2 + U = (V + U) - (κ : ℂ) / 2 by ring, Rx.Kc_add_mul_Kc_sub_swap]
    · simp [H, complexGamma_add_shift]
theorem restrictRealComplex_blocks_eq_bind (M : Bk) : AutomorphicRepresentationsGL.restrictRealParameterToComplex (M.map Prod.fst) = M.bind fun m => AutomorphicRepresentationsGL.restrictRealParameterToComplex {m.1} := by
  simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex, Multiset.bind_map]
theorem isProportional_gamma_tensor_blocks (M : Bk) (l : ℤ) (U : ℂ) : IsProportional₂ (G (tn (ex M) (Q l.natAbs U)) 0) (fun s => H (AutomorphicRepresentationsGL.restrictRealParameterToComplex (M.map Prod.fst)) l (s + U)) := by
  refine (Rx.IsProportional₂.of_eq fun s => ?_).trans ((Rx.IsProportional₂.mprod M fun m _ => blk m.1 m.2 l U).trans (Rx.IsProportional₂.of_eq fun s => ?_))
  · rw [ex, Rx.tn_bind_left, Rx.G_bind]
  · rw [restrictRealComplex_blocks_eq_bind, H_bind]
def bR (b : Bool) (t : ℝ) : Bk := {((.inl (b, t), 0), 0)}
def bC (l : ℤ) (t : ℝ) : Bk := (RI.D l.natAbs t).map fun c => ((c, 0), 0)
theorem blockCharacters_realBlock (b t) : ex (bR b t) = {(b.toNat, t * I)} := by
  simp [bR, ex, Rx.Ex_l]
theorem gamma_tensor_realBlock (P : Ch) (b t s) : G (tn P (ex (bR b t))) 0 s = G P b.toNat (s + t * I) := by
  rw [blockCharacters_realBlock, tn, Rx.G_bind, Rx.G]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp [Rx.G, realGamma_add_shift]
theorem blockCharacters_complexBlock (l : ℤ) (t : ℝ) : ex (bC l t) = Q l.natAbs (t * I) := by
  by_cases h : 0 < l.natAbs
  · simp [bC, ex, RI.D, h, Rx.Ex_r, Q]
  · obtain e : l.natAbs = 0 := by omega
    simp [bC, ex, RI.D, e, Rx.Ex_l, Q]
    exact Multiset.pair_comm _ _
end TotallyRealFunctoriality.RealPlaceInduction
end
end
