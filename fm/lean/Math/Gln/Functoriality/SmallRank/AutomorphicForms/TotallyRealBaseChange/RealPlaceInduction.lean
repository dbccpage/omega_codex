import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
open NumberField Filter Complex
open scoped Topology Classical
noncomputable section
namespace TotallyRealFunctoriality.RealPlaceInduction
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction SymmetricPowerDeduction AutomorphicTensorProduct WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction.Ar
open Rx (Ch G tn Ex Bk ex gW ComplexGammaRatio IsProportional₂)
variable {F K : Fld} [NumberField F] [NumberField K] [IsTotallyReal F] (h : F ≤ K)
def ArchimedeanFactorOver (D' : Dat K) (B : Isob K) (q : RP F → ℕ) (v : RP F) (s : ℂ) : ℂ :=
  (∏ w : RP K with vr h w = v, G (D'.ch B w) (q v) s) * ∏ w : CP K with vc h w = v, H (coI B w) 0 s
theorem Rq_holds_Rv (D' : Dat K) (B : Isob K) (q : RP F → ℕ) (v : RP F) : IsQuotientOfEntire (ArchimedeanFactorOver h D' B q v) :=
  (IsQuotientOfEntire.prod _ fun w _ => gammaQuotient_G _ _).mul (IsQuotientOfEntire.prod _ fun w _ => gammaQuotient_H _ _)
theorem prod_Rv_eq_prod_G_mul_prod_H (D' : Dat K) (B : Isob K) (q : RP F → ℕ) (p : RP F → ℂ) (s : ℂ) : ∏ v, ArchimedeanFactorOver h D' B q v (s + p v) =
    (∏ w, G (D'.ch B w) (q (vr h w)) (s + p (vr h w))) * ∏ w, H (coI B w) 0 (s + p (vc h w)) := by
  simp only [ArchimedeanFactorOver, Finset.prod_mul_distrib]
  congr 1
  · rw [← Finset.prod_fiberwise Finset.univ (vr h)]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w m => by rw [(Finset.mem_filter.1 m).2]
  · rw [← Finset.prod_fiberwise Finset.univ (vc h)]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w m => by rw [(Finset.mem_filter.1 m).2]
instance : IsEmpty (CP F) := ⟨fun w => absurd (IsTotallyReal.isReal w.1) (InfinitePlace.not_isReal_iff_isComplex.2 w.2)⟩
theorem ord_ind (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) {B : Isob K} {A : Isob F} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h B A)
    (D : Dat F) (D' : Dat K) (q : RP F → ℕ) (v : RP F) (y : ℂ) :
    meromorphicOrderAt (G (D.ch A v) (q v)) y = meromorphicOrderAt (ArchimedeanFactorOver h D' B q v) y := by
  refine (meromorphicOrderAt_eq_of_separation hd (q, 0) (fun v => G (D.ch A v) (q v)) (ArchimedeanFactorOver h D' B q) (fun _ _ => 1) (fun _ _ => 1)
    (fun _ => gammaQuotient_G _ _) (Rq_holds_Rv h D' B q) (fun _ => IsQuotientOfEntire.one) (fun _ => IsQuotientOfEntire.one) fun t χ uχ iχ => ?_).1 v y
  set p : Ba.ArchimedeanContinuousParameter F := (fun w => t.1 w * I, fun w => t.2 w * I) with hp
  have hr := fun v y => ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.re_eq iχ v y
  have E := isInduced_heckeCharCompNorm h χ q p.1 hr
  obtain ⟨c, c0, e⟩ := gl hx BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds (fam h B uB) (fam (le_refl F) A uA) (eulerFactor_eventually_eq_of_isWeakInduction BaseChangeAndInduction.Main.glob h uB uA W) χ uχ
    (fun i => D'.d (B.toList[i.1])) (fun _ => tp (fun w => q (vr h w), 0) (fun w => p.1 (vr h w), fun w => p.1 (vc h w)))
    (fun j => D.d (A.toList[j.1])) (fun _ => tp (q, 0) p) (fun i => D'.ind _)
    (fun i => by
      show IsInducedFromArchimedeanData ((Hecke.one K).cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ)) _
      rw [Hecke.one_tw]; exact E) (fun j => D.ind _)
    (fun j => by
      show IsInducedFromArchimedeanData ((Hecke.one F).cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl F) χ)) _
      rw [BaseChangeAndInduction.SupportCharacterSeparation.heckeCharCompNorm_refl, Hecke.one_tw]
      exact (ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd F χ _ _ _ _ uχ iχ).2)
  refine ⟨c⁻¹, inv_ne_zero c0, ?_⟩
  filter_upwards [e] with s e
  have e' : (B.map fun σ => gD (D'.d σ) (tp (fun w => q (vr h w), 0) (fun w => p.1 (vr h w), fun w => p.1 (vc h w))) s).prod =
      c * (A.map fun σ => gD (D.d σ) (tp (q, 0) p) s).prod := by
    rw [← prod_fam, ← prod_fam]
    exact e
  rw [D'.prod, D.prod] at e'
  have f := prod_Rv_eq_prod_G_mul_prod_H h D' B q p.1 s
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at e' ⊢
  rw [eq_inv_mul_iff_mul_eq₀ c0]
  exact e'.symm.trans f.symm
theorem realParameterOfSum_eq_induction (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) {B : Isob K} {A : Isob F} (uB : AutomorphicTensorProduct.Unit B) (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h B A) (v : RP F) :
    realParameterOfSum A v = ∑ w : RP K with vr h w = v, realParameterOfSum B w + ∑ w : CP K with vc h w = v, weilInductionComplexReal (coI B w) := by
  obtain ⟨D⟩ := dat_ex F
  obtain ⟨D'⟩ := dat_ex K
  refine fin_re (small_re hm uA v) (fun a ha => ?_) fun j x => ?_
  · rcases Multiset.mem_add.1 ha with a' | a'
    · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 a'
      exact small_re hm uB w a m
    · obtain ⟨w, -, m⟩ := Multiset.mem_sum.1 a'
      exact small_ind (small_co hm uB w) a m
  · have p1 : IsProportional₂ (G (D.ch A v) j.toNat) (gW (realParameterOfSum A v) j) := by
      have := Rx.one_M (D.bk A v) j
      rwa [D.expand_blocks_eq_characters, D.blocks_map_fst_eq_realParameterOfSum] at this
    have p2 : IsProportional₂ (ArchimedeanFactorOver h D' B (fun _ => j.toNat) v) (gW (∑ w : RP K with vr h w = v, realParameterOfSum B w + ∑ w : CP K with vc h w = v, weilInductionComplexReal (coI B w)) j) := by
      have a1 : IsProportional₂ (fun s => ∏ w : RP K with vr h w = v, G (D'.ch B w) j.toNat s) fun s => ∏ w : RP K with vr h w = v, gW (realParameterOfSum B w) j s :=
        IsProportional.finprod _ fun w _ => by
          have := Rx.one_M (D'.bk B w) j
          rwa [D'.expand_blocks_eq_characters, D'.blocks_map_fst_eq_realParameterOfSum] at this
      have a2 : IsProportional₂ (fun s => ∏ w : CP K with vc h w = v, H (coI B w) 0 s) fun s => ∏ w : CP K with vc h w = v, gW (weilInductionComplexReal (coI B w)) j s :=
        IsProportional.finprod _ fun w _ => by
          have := H_ind (coI B w) 0 j
          rwa [shift_param_zero] at this
      refine (a1.mul a2).trans (Rx.IsProportional₂.of_eq fun s => ?_)
      rw [Rx.gW_add_eq_mul, gW_sum_eq_prod, gW_sum_eq_prod]
    rw [meromorphicOrderAt_eq_of_isProportional (gammaQuotient_G _ _) p1, meromorphicOrderAt_eq_of_isProportional (Rq_holds_Rv h D' B _ v) p2]
    exact ord_ind h hx hd uB uA W D D' (fun _ => j.toNat) v x
end TotallyRealFunctoriality.RealPlaceInduction
namespace TotallyRealFunctoriality
theorem real_place_induction (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) : ReInd := by
  intro F K _ _ _ h B A uB uA W v
  have := RealPlaceInduction.realParameterOfSum_eq_induction h hx hd hm uB uA W v
  simp only [RealPlaceInduction.vr, RealPlaceInduction.vc, Subtype.ext_iff] at this
  exact this
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealFunctoriality.RealPlaceInduction
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction AutomorphicTensorProduct WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction.Ar
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem multiset_prod_map_prod_comm {M ι κ : Type} [CommMonoid M] (A : Multiset ι) (T : Finset κ) (f : ι → κ → M) :
    (A.map fun a => ∏ w ∈ T, f a w).prod = ∏ w ∈ T, (A.map fun a => f a w).prod := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [ih, Finset.prod_mul_distrib]
theorem eulerPoly_tensor_eq_prod_comp (S U : Multiset ℂ) : eulerPolynomial₂ (tens S U) = (S.map fun α => (eulerPolynomial₂ U).comp (C α * X)).prod := by
  rw [tens, eulerPoly_bind_map]
  refine congrArg _ (Multiset.map_congr rfl fun α _ => ?_)
  simp only [eulerPolynomial₂, Polynomial.multiset_prod_comp, Multiset.map_map, Function.comp_def]
  exact congrArg _ (Multiset.map_congr rfl fun x _ => by simp; ring)
theorem expand_comp (f : ℕ) (P : ℂ[X]) (α : ℂ) : (expand ℂ f P).comp (C α * X) = expand ℂ f (P.comp (C (α ^ f) * X)) := by
  rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, comp_assoc, comp_assoc]
  congr 1
  simp [mul_pow]
theorem eul_main {ι : Type} (T : Finset ι) (f : ι → ℕ) (S U : Multiset ℂ) (R : ι → Multiset ℂ)
    (e : eulerPolynomial₂ U = ∏ w ∈ T, expand ℂ (f w) (eulerPolynomial₂ (R w))) :
    ∏ w ∈ T, expand ℂ (f w) (eulerPolynomial₂ (tens (S.map (· ^ f w)) (R w))) = eulerPolynomial₂ (tens S U) := by
  rw [eulerPoly_tensor_eq_prod_comp S U, e]
  simp only [eulerPoly_tensor_eq_prod_comp, Multiset.map_map, Function.comp_def, Polynomial.prod_comp, expand_comp, map_multiset_prod]
  rw [← multiset_prod_map_prod_comm]
theorem tens_bind_l {ι : Type} (A : Multiset ι) (f : ι → Multiset ℂ) (T : Multiset ℂ) : tens (A.bind f) T = A.bind fun a => tens (f a) T := by
  simp only [tens, Multiset.bind_assoc]
theorem tens_bind_r {ι : Type} (A : Multiset ι) (f : ι → Multiset ℂ) (S : Multiset ℂ) : tens S (A.bind f) = A.bind fun a => tens S (f a) := by
  simp only [tens, Multiset.map_bind]
  exact Multiset.bind_bind _ _
variable {F K : Fld} [NumberField F] [NumberField K]
def pK (h : F ≤ K) (A' : Isob K) (μ : CF K) (uA : AutomorphicTensorProduct.Unit A') (uμ : μ.f.Unitary) (i : Fin A'.toList.length) : UnitaryCuspFormPair F where
  K := K
  le := h
  a := A'.toList[i.1]
  b := μ
  ua := uA _ (Multiset.mem_toList.1 (List.getElem_mem _))
  ub := uμ
def pF (A M : Isob F) (uA : AutomorphicTensorProduct.Unit A) (uM : AutomorphicTensorProduct.Unit M) (j : Fin A.toList.length × Fin M.toList.length) : UnitaryCuspFormPair F where
  K := F
  le := le_refl F
  a := A.toList[j.1.1]
  b := M.toList[j.2.1]
  ua := uA _ (Multiset.mem_toList.1 (List.getElem_mem _))
  ub := uM _ (Multiset.mem_toList.1 (List.getElem_mem _))
theorem prod_toList_prod_eq_map_prod {N : Type} [CommMonoid N] (A M : Isob F) (g : CF F → CF F → N) :
    ∏ j : Fin A.toList.length × Fin M.toList.length, g A.toList[j.1.1] M.toList[j.2.1] = (A.map fun a => (M.map fun m => g a m).prod).prod := by
  rw [Fintype.prod_prod_type, ← prod_fam A]
  exact Finset.prod_congr rfl fun i _ => prod_fam M (g A.toList[i.1])
theorem eventually_eulerFactor_baseChange_eq (h : F ≤ K) {A M : Isob F} {A' : Isob K} {μ : CF K} (uA : AutomorphicTensorProduct.Unit A) (uM : AutomorphicTensorProduct.Unit M) (uA' : AutomorphicTensorProduct.Unit A')
    (uμ : μ.f.Unitary) (W : WBC h A A') (WM : IsWeakAutomorphicInduction h {μ} M) :
    ∀ᶠ v in cofinite, ∏ i, (pK h A' μ uA' uμ i).eul v = ∏ j, (pF A M uA uM j).eul v := by
  filter_upwards [WM, (eventually_iff_forall_placesOver (h := h)).1 W] with v e1 e2
  have R : ∀ j, (pF A M uA uM j).eul v = eulerPolynomial₂ (tens (sat (A.toList[j.1.1].f.loc v)) (sat (M.toList[j.2.1].f.loc v))) := fun j => by
    show ∏ w ∈ ov (le_refl F) v, expand ℂ (fd (le_refl F) w) _ = _
    rw [placesOver_refl₃, Finset.prod_singleton, fd_refl, expand_one]
    rfl
  simp only [R]
  rw [prod_toList_prod_eq_map_prod A M fun a b => eulerPolynomial₂ (tens (sat (a.f.loc v)) (sat (b.f.loc v)))]
  have L : ∏ i, (pK h A' μ uA' uμ i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (satI A' w) (sat (μ.f.loc w)))) := by
    let g : CF K → ℂ[X] := fun a => ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (sat (a.f.loc w)) (sat (μ.f.loc w))))
    rw [show (∏ i, (pK h A' μ uA' uμ i).eul v) = ∏ i : Fin A'.toList.length, g A'.toList[i.1] from rfl, prod_fam A' g, multiset_prod_map_prod_comm]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [satI, tens_bind_l, eulerPoly_bind_map, map_multiset_prod, Multiset.map_map]
    rfl
  rw [L]
  have e1' : eulerPolynomial₂ (satI M v) = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (sat (μ.f.loc w))) := by
    rw [e1, ← finprod_mem_coe_finset]
    simp only [Finset.mem_coe, BaseChangeAndInduction.mem_placesOver₆]
    simp [satI]
  rw [← Finset.prod_congr rfl fun w m => by rw [e2 w m, BaseChangeAndInduction.mem_placesOver₆.1 m]]
  rw [eul_main _ _ _ _ _ e1', satI, tens_bind_l, eulerPoly_bind_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [satI, tens_bind_r, eulerPoly_bind_map]
end TotallyRealFunctoriality.RealPlaceInduction
end
end
section
open NumberField Filter Complex
open scoped Topology Classical
noncomputable section
namespace TotallyRealFunctoriality.RealPlaceInduction
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction SymmetricPowerDeduction AutomorphicTensorProduct WeilDeligneTheory AutomorphyLiftingStatement BaseChangeAndInduction.Ar
open CharactersWithLocalConditions hiding G
open Rx (Ch G tn Ex Bk ex gW ComplexGammaRatio IsProportional₂)
variable {F K : Fld} [NumberField F] [NumberField K] [IsTotallyReal F] (h : F ≤ K)
theorem gD_eq_prod_G_tn {n m : ℕ} (d : Ba.InducedArchimedeanData F n) (e : Ba.InducedArchimedeanData F m) (s : ℂ) : gD d e s = ∏ v, G (tn (Rx.chM d v) (Rx.chM e v)) 0 s := by
  simp only [gD, gP, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [tn, Rx.G_bind]
  simp only [Rx.chM, Multiset.map_map, Function.comp_def]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Rx.G, Multiset.map_map, Function.comp_def, add_zero]
  rfl
theorem gamma_prod_eq_prod_places (D : Dat F) (A M : Isob F) (s : ℂ) :
    (A.map fun a => (M.map fun m => gD (D.d a) (D.d m) s).prod).prod = ∏ v, G (tn (D.ch A v) (D.ch M v)) 0 s := by
  simp only [gD_eq_prod_G_tn, multiset_prod_map_prod_comm_complex]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Dat.ch, Rx.tn_bind_left, Rx.G_bind]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  rw [Dat.ch, Rx.tn_bind_right, Rx.G_bind]
def MBk (b : RP K → Bool) (l : CP K → ℤ) (t₁ : RP K → ℝ) (t₂ : CP K → ℝ) (v : RP F) : Bk :=
  ∑ w : RP K with vr h w = v, bR (b w) (t₁ w) + ∑ w : CP K with vc h w = v, bC (l w) (t₂ w)
theorem ex_add (M M' : Bk) : ex (M + M') = ex M + ex M' := Multiset.add_bind ..
theorem tn_add_right_Ch (P R R' : Ch) : tn P (R + R') = tn P R + tn P R' := by simp [tn]
theorem G_sum {ι : Type} (P : Ch) (T : Finset ι) (f : ι → Bk) (s : ℂ) : G (tn P (ex (∑ i ∈ T, f i))) 0 s = ∏ i ∈ T, G (tn P (ex (f i))) 0 s := by
  have e : ex (∑ i ∈ T, f i) = T.val.bind fun i => ex (f i) := Multiset.bind_assoc
  rw [e, Rx.tn_bind_right, Rx.G_bind]
  rfl
theorem mu_side (D : Dat F) (A : Isob F) (b : RP K → Bool) (l : CP K → ℤ) (t₁ : RP K → ℝ) (t₂ : CP K → ℝ) (v : RP F) :
    IsProportional₂ (G (tn (D.ch A v) (ex (MBk h b l t₁ t₂ v))) 0) fun s => (∏ w : RP K with vr h w = v, G (D.ch A v) (b w).toNat (s + t₁ w * I)) *
      ∏ w : CP K with vc h w = v, H (AutomorphicRepresentationsGL.restrictRealParameterToComplex (realParameterOfSum A v)) (l w) (s + t₂ w * I) := by
  have a2 : IsProportional₂ (fun s => ∏ w : CP K with vc h w = v, G (tn (D.ch A v) (ex (bC (l w) (t₂ w)))) 0 s)
      fun s => ∏ w : CP K with vc h w = v, H (AutomorphicRepresentationsGL.restrictRealParameterToComplex (realParameterOfSum A v)) (l w) (s + t₂ w * I) := IsProportional.finprod _ fun w _ => by
    have := isProportional_gamma_tensor_blocks (D.bk A v) (l w) (t₂ w * I)
    rwa [D.expand_blocks_eq_characters, D.blocks_map_fst_eq_realParameterOfSum, ← blockCharacters_complexBlock] at this
  have e : ∀ s, G (tn (D.ch A v) (ex (MBk h b l t₁ t₂ v))) 0 s = (∏ w : RP K with vr h w = v, G (D.ch A v) (b w).toNat (s + t₁ w * I)) *
      ∏ w : CP K with vc h w = v, G (tn (D.ch A v) (ex (bC (l w) (t₂ w)))) 0 s := fun s => by
    rw [MBk, ex_add, tn_add_right_Ch, G_add, G_sum, G_sum]
    simp only [gamma_tensor_realBlock]
  exact (Rx.IsProportional₂.of_eq e).trans ((Rx.IsProportional₂.of_eq (g := fun s => ∏ w : RP K with vr h w = v, G (D.ch A v) (b w).toNat (s + t₁ w * I)) fun s => rfl).mul a2)
theorem mu_fib (D : Dat F) (A : Isob F) (b : RP K → Bool) (l : CP K → ℤ) (t₁ : RP K → ℝ) (t₂ : CP K → ℝ) (s : ℂ) :
    ∏ v, ((∏ w : RP K with vr h w = v, G (D.ch A v) (b w).toNat (s + t₁ w * I)) *
      ∏ w : CP K with vc h w = v, H (AutomorphicRepresentationsGL.restrictRealParameterToComplex (realParameterOfSum A v)) (l w) (s + t₂ w * I)) =
    (∏ w, G (D.ch A (vr h w)) (b w).toNat (s + t₁ w * I)) * ∏ w, H (AutomorphicRepresentationsGL.restrictRealParameterToComplex (realParameterOfSum A (vc h w))) (l w) (s + t₂ w * I) := by
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← Finset.prod_fiberwise Finset.univ (vr h)]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w m => by rw [(Finset.mem_filter.1 m).2]
  · rw [← Finset.prod_fiberwise Finset.univ (vc h)]
    exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun w m => by rw [(Finset.mem_filter.1 m).2]
omit [IsTotallyReal F] in
theorem Pr_G_tn_ch_G_tn_ex (D : Dat F) (A M : Isob F) (v : RP F) (MB : Bk) (e : MB.map Prod.fst = realParameterOfSum M v) :
    IsProportional₂ (G (tn (D.ch A v) (D.ch M v)) 0) (G (tn (D.ch A v) (ex MB)) 0) := by
  have a := Rx.isProportional_tensor_signedBlocks (D.bk A v) (D.bk M v) false
  have b := Rx.isProportional_tensor_signedBlocks (D.bk A v) MB false
  rw [D.expand_blocks_eq_characters, D.expand_blocks_eq_characters] at a
  erw [D.blocks_map_fst_eq_realParameterOfSum, D.blocks_map_fst_eq_realParameterOfSum] at a
  rw [D.expand_blocks_eq_characters] at b
  erw [D.blocks_map_fst_eq_realParameterOfSum, e] at b
  exact a.trans (IsProportional.symm b)
theorem map_fst_finset_sum {ι : Type} (T : Finset ι) (f : ι → Bk) : (∑ i ∈ T, f i).map Prod.fst = ∑ i ∈ T, (f i).map Prod.fst :=
  map_sum (Multiset.mapAddMonoidHom Prod.fst) f T
theorem ord_res (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hA : WeakInductionRealOrCM) (hR : ReInd) (tk : IsTotallyRealOrCM₂ K) {A : Isob F} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A)
    (uA' : AutomorphicTensorProduct.Unit A') (W : WBC h A A') (D : Dat F) (D' : Dat K) (b : RP K → Bool) (l : CP K → ℤ) :
    (∀ w y, meromorphicOrderAt (G (D'.ch A' w) (b w).toNat) y = meromorphicOrderAt (G (D.ch A (vr h w)) (b w).toNat) y) ∧
    ∀ w y, meromorphicOrderAt (H (coI A' w) (l w)) y = meromorphicOrderAt (H (AutomorphicRepresentationsGL.restrictRealParameterToComplex (realParameterOfSum A (vc h w))) (l w)) y := by
  refine meromorphicOrderAt_eq_of_separation hd (fun w => (b w).toNat, l) (fun w => G (D'.ch A' w) (b w).toNat) (fun w => G (D.ch A (vr h w)) (b w).toNat)
    (fun w => H (coI A' w) (l w)) (fun w => H (AutomorphicRepresentationsGL.restrictRealParameterToComplex (realParameterOfSum A (vc h w))) (l w))
    (fun _ => gammaQuotient_G _ _) (fun _ => gammaQuotient_G _ _) (fun _ => gammaQuotient_H _ _) (fun _ => gammaQuotient_H _ _) fun t μ uμ iμ => ?_
  set p : Ba.ArchimedeanContinuousParameter K := (fun w => t.1 w * I, fun w => t.2 w * I) with hp
  set q : Ba.ArchimedeanDiscreteParameter K := (fun w => (b w).toNat, l) with hq
  have hI := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd K μ _ _ _ _ uμ iμ
  set μc : CF K := cf μ.cusp one_pos with hμc
  have uc : μc.f.Unitary := hI.1
  have uμc : AutomorphicTensorProduct.Unit {μc} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact uc
  obtain ⟨M, uM, WM⟩ := hA F K h (Or.inl inferInstance) tk {μc} uμc
  have B := (LocalHarmonicAnalysis.locAll.2.1 : T.LocInf)
  have rP : ∀ w, realParameterOfSum {μc} w = {(.inl (b w, t.1 w), 0)} := fun w => by
    have := Hecke.parR_cusp B μ w (b w) (t.1 w) 0 fun y => by simpa using ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.re_eq iμ w y
    simpa [realParameterOfSum] using this
  have cP : ∀ w, coI {μc} w = {(l w, t.2 w * I)} := fun w => by
    have := Hecke.complexParam_cusp_eq B μ w _ _ (ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.co_eq iμ w)
    simpa [coI] using this
  have hMB : ∀ v, (MBk h b l t.1 t.2 v).map Prod.fst = realParameterOfSum M v := fun v => by
    have RIh : realParameterOfSum M v = ∑ w : RP K with vr h w = v, realParameterOfSum {μc} w + ∑ w : CP K with vc h w = v, weilInductionComplexReal (coI {μc} w) := by
      have := hR F K h {μc} M uμc uM WM v
      simp only [vr, vc, Subtype.ext_iff]
      exact this
    rw [RIh, MBk, Multiset.map_add, map_fst_finset_sum, map_fst_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [rP]; simp [bR]
    · refine Finset.sum_congr rfl fun w _ => ?_
      rw [cP, show weilInductionComplexReal {(l w, (t.2 w : ℂ) * I)} = (RI.D (l w).natAbs (t.2 w)).map (fun c => (c, (0 : ℝ))) by simp [weilInductionComplexReal]]
      simp [bC, Multiset.map_map, Function.comp_def]
  have one1 : ∀ {n : ℕ} (π : Cusp K (Fin n)), π.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (Hecke.one F)) = π := fun π => by
    rw [AutomorphicTensorProduct.ComplexGammaQuotient.heckeCharCompNorm_one]; exact Cusp.tw_triv π fun _ => rfl
  have one2 : ∀ {n : ℕ} (π : Cusp F (Fin n)), π.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl F) (Hecke.one F)) = π := fun π => by
    rw [AutomorphicTensorProduct.ComplexGammaQuotient.heckeCharCompNorm_one]; exact Cusp.tw_triv π fun _ => rfl
  obtain ⟨c, c0, e⟩ := gl hx BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds (pK h A' μc uA' uc) (pF A M uA uM) (eventually_eulerFactor_baseChange_eq h uA uM uA' uc W WM) (Hecke.one F)
    ((Hecke.unitary_iff _).1 one_unitary) (fun i => D'.d (A'.toList[i.1])) (fun _ => tp q p)
    (fun j => D.d (A.toList[j.1.1])) (fun j => D.d (M.toList[j.2.1])) (fun i => D'.ind _)
    (fun i => by
      show IsInducedFromArchimedeanData (μ.cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (Hecke.one F))) _
      rw [one1]; exact hI.2) (fun j => D.ind _)
    (fun j => by
      show IsInducedFromArchimedeanData ((M.toList[j.2.1]).f.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl F) (Hecke.one F))) _
      rw [one2]; exact D.ind _)
  obtain ⟨c', c0', e'⟩ := IsProportional.finprod Finset.univ (fun v _ => (Pr_G_tn_ch_G_tn_ex D A M v _ (hMB v)).trans (mu_side h D A b l t.1 t.2 v))
  refine ⟨c * c', mul_ne_zero c0 c0', ?_⟩
  filter_upwards [e, e'] with s a b'
  have E1 := prod_fam A' fun σ => gD (D'.d σ) (tp q p) s
  have E2 := prod_toList_prod_eq_map_prod A M fun x m => gD (D.d x) (D.d m) s
  calc _ = (A'.map fun σ => gD (D'.d σ) (tp q p) s).prod := (D'.prod A' q p s).symm
    _ = c * ∏ j : Fin A.toList.length × Fin M.toList.length, gD (D.d A.toList[j.1.1]) (D.d M.toList[j.2.1]) s := E1.symm.trans a
    _ = _ := by
      rw [E2, gamma_prod_eq_prod_places, b', mu_fib]
      ring
theorem exL (φ : Multiset (ℤ × ℂ)) : ∃ L : ℤ, ∀ a ∈ φ, 0 < a.1 + L := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a φ ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨max L (1 - a.1), fun b hb => ?_⟩
    rcases Multiset.mem_cons.1 hb with rfl | m
    · have := le_max_right L (1 - b.1)
      omega
    · have := hL b m
      have := le_max_left L (1 - a.1)
      omega
theorem small_res {φ : Multiset (RI × ℝ)} (s : ∀ a ∈ φ, |a.2| < 1 / 2) : ∀ a ∈ AutomorphicRepresentationsGL.restrictRealParameterToComplex φ, |a.2.re| < 1 / 2 := fun a ha => by
  obtain ⟨b, hb, m⟩ := Multiset.mem_bind.1 ha
  have := s b hb
  obtain ⟨c | c, x⟩ := b
  · simp only [Multiset.mem_singleton] at m
    subst m
    simpa using this
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
    rcases m with rfl | rfl <;> simpa using this
end TotallyRealFunctoriality.RealPlaceInduction
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction AutomorphicTensorProduct WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement RealPlaceInduction
theorem real_place_restriction (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (hA : WeakInductionRealOrCM) (hR : ReInd) : ReRes := by
  intro F K _ _ _ h A A' tk uA uA' W
  obtain ⟨D⟩ := dat_ex F
  obtain ⟨D'⟩ := dat_ex K
  refine ⟨fun v w e => ?_, fun v w e => ?_⟩
  · obtain rfl : vr h w = v := Subtype.ext e
    refine fin_re (small_re hm uA' w) (small_re hm uA _) fun j x => ?_
    have p1 := Rx.one_M (D'.bk A' w) j
    have p2 := Rx.one_M (D.bk A (vr h w)) j
    rw [D'.expand_blocks_eq_characters, D'.blocks_map_fst_eq_realParameterOfSum] at p1
    rw [D.expand_blocks_eq_characters, D.blocks_map_fst_eq_realParameterOfSum] at p2
    rw [meromorphicOrderAt_eq_of_isProportional (gammaQuotient_G _ _) p1, meromorphicOrderAt_eq_of_isProportional (gammaQuotient_G _ _) p2]
    exact (ord_res h hx hd hA hR tk uA uA' W D D' (fun _ => j) 0).1 w x
  · obtain rfl : vc h w = v := Subtype.ext e
    obtain ⟨L, hL⟩ := exL (coI A' w + AutomorphicRepresentationsGL.restrictRealParameterToComplex (realParameterOfSum A (vc h w)))
    exact fin_co (small_co hm uA' w) (small_res (small_re hm uA _)) L (fun a m => hL a (Multiset.mem_add.2 (.inl m)))
      (fun a m => hL a (Multiset.mem_add.2 (.inr m))) ((ord_res h hx hd hA hR tk uA uA' W D D' (fun _ => false) fun _ => L).2 w)
end TotallyRealFunctoriality
end
end
