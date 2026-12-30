import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.SimpleSupercuspidalType
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.LieDerivative
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Transport
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
section
open Matrix
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace DedekindConjecture.WhittakerBoundedFamilies
open RamanujanSelberg RamanujanSelberg.CapelliOperatorCalculus AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
variable {n : ℕ}
open RamanujanSelberg.CapelliMultilinearExpansion UnitaryBaseChange.ChevalleyEilenbergAlgebra in
theorem central {A : Type} [Ring A] [Algebra ℂ A] {E : Fin n → Fin n → A} (hE : SatisfiesGLCommutationRelations E) (u : ℂ) (c d : Fin n) :
    E c d * RamanujanSelberg.capelliColumnDet E u = RamanujanSelberg.capelliColumnDet E u * E c d := by
  obtain ⟨e, ι, h0⟩ := exists_exterior_interior_matrices (σ := Fin n) (A := A)
  let s0 := u + ((n : ℂ) - 1) / 2
  have hx : ∀ y, algebraMap ℂ A (-s0) * y = y * algebraMap ℂ A (-s0) := fun y => Algebra.commutes _ y
  obtain ⟨C, hC⟩ := h0.exC hE hx 0
  have b := Md_sum_smul_Fm_eq_det_neg_smul h0 scal_hom hE s0 hC 1
  have c' : (fun k a => ∑ d, (1 : Matrix (Fin n) (Fin n) ℂ) k d • ShiftedColumnEntry E s0 k a d) = fun k a => ShiftedColumnEntry E s0 k a k := by
    funext k a; simp [Matrix.one_apply, ite_smul]
  rw [c'] at b
  rw [CapelliMultilinearExpansion.capelliColumnDet_eq_orderedColumnDet, b, mul_smul_comm, smul_mul_assoc, h0.central hE hx hC]
theorem columnDet_map {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ W) (h : ∀ a b v, L (E a b v) = E' a b (L v))
    (u : ℂ) (v : V) : L (RamanujanSelberg.capelliColumnDet E u v) = RamanujanSelberg.capelliColumnDet E' u (L v) := by
  simp only [RamanujanSelberg.capelliColumnDet, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  induction List.finRange n with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih, LinearMap.add_apply, map_add, h]
    split_ifs <;> simp [Module.algebraMap_end_apply]
theorem Q_val_eq_lD (X : Matrix (Fin n) (Fin n) ℝ) (f : Sm ℝ n) : (Q X f).1 = lD X f.1 := by rw [Q_0 rfl]; rfl
def wd (l : List (Fin n × Fin n)) : SmoothFunctionEnd ℝ n := (l.map fun p => (ElementaryMatrixOperator p.1 p.2 : SmoothFunctionEnd ℝ n)).prod
theorem wd_val (l : List (Fin n × Fin n)) (f : Sm ℝ n) : (wd l f).1 = dW l f.1 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show (ElementaryMatrixOperator p.1 p.2 (wd l f)).1 = elementaryLieDerivative _ p.1 p.2 (dW l f.1)
    rw [coe_Ee_eq_dE, ih]
def ch (σ : ℝ) (u : RealGeneralLinearGroup n) : ℂ := Complex.exp ((σ * SymplecticTransfer.supA u.val : ℝ) * Complex.I)
def BoundedWhittakerFamilies (n : ℕ) (ι : Type) (σ : ℝ) (lam : Multiset ℂ) : Submodule ℂ (ι → Sm ℝ n) where
  carrier := {w | (∀ a u, RamanujanSelberg.capelliColumnDet (ElementaryMatrixOperator : Fin n → Fin n → SmoothFunctionEnd ℝ n) u (w a) = (lam.map (u + ·)).prod • w a) ∧
    (∀ a u g, SymplecticTransfer.UniT u → (w a).1 (u * g) = ch σ u * (w a).1 g) ∧ ∀ l, ∃ C, ∀ a g, ‖(wd l (w a)).1 g‖ ≤ C}
  add_mem' := by
    rintro v w ⟨v1, v2, v3⟩ ⟨w1, w2, w3⟩
    refine ⟨fun a u => by rw [Pi.add_apply, map_add, v1, w1, smul_add], fun a u g hu => ?_, fun l => ?_⟩
    · show (v a).1 _ + (w a).1 _ = _ * ((v a).1 _ + (w a).1 _)
      rw [v2 a u g hu, w2 a u g hu, mul_add]
    · obtain ⟨C, hC⟩ := v3 l
      obtain ⟨D, hD⟩ := w3 l
      refine ⟨C + D, fun a g => ?_⟩
      rw [Pi.add_apply, map_add]
      exact (norm_add_le _ _).trans (add_le_add (hC a g) (hD a g))
  zero_mem' := ⟨fun a u => by simp, fun a u g _ => by simp, fun l => ⟨0, fun a g => by simp⟩⟩
  smul_mem' := by
    rintro c w ⟨w1, w2, w3⟩
    refine ⟨fun a u => by rw [Pi.smul_apply, map_smul, w1, smul_comm], fun a u g hu => ?_, fun l => ?_⟩
    · show c * (w a).1 _ = _ * (c * (w a).1 _)
      rw [w2 a u g hu, mul_left_comm]
    · obtain ⟨D, hD⟩ := w3 l
      refine ⟨‖c‖ * D, fun a g => ?_⟩
      rw [Pi.smul_apply, map_smul]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hD a g) (norm_nonneg _))
variable {ι : Type} {σ : ℝ} {lam : Multiset ℂ}
theorem Ee_compLeft_mem_VV (c d : Fin n) (w : ι → Sm ℝ n) (hw : w ∈ BoundedWhittakerFamilies n ι σ lam) :
    ((ElementaryMatrixOperator c d : SmoothFunctionEnd ℝ n).compLeft ι) w ∈ BoundedWhittakerFamilies n ι σ lam := by
  obtain ⟨w1, w2, w3⟩ := hw
  refine ⟨fun a u => ?_, fun a u g hu => ?_, fun l => ?_⟩
  · show RamanujanSelberg.capelliColumnDet ElementaryMatrixOperator u (ElementaryMatrixOperator c d (w a)) = _ • ElementaryMatrixOperator c d (w a)
    rw [← Module.End.mul_apply, ← central elementaryMatrixOperator_gl_relations, Module.End.mul_apply, w1, map_smul]
  · show (ElementaryMatrixOperator c d (w a)).1 _ = _ * (ElementaryMatrixOperator c d (w a)).1 _
    simp only [Q_val_eq_lD, lieDerivativeAlong, mul_assoc, w2 a u _ hu, deriv_const_mul_field']
  · obtain ⟨D, hD⟩ := w3 (l ++ [(c, d)])
    exact ⟨D, fun a g => by simpa [wd] using hD a g⟩
def WhittakerFamilyType (n : ℕ) (ι : Type) (σ : ℝ) (lam : Multiset ℂ) : Type := BoundedWhittakerFamilies n ι σ lam
instance : AddCommGroup (WhittakerFamilyType n ι σ lam) := (BoundedWhittakerFamilies n ι σ lam).addCommGroup
instance : Module ℂ (WhittakerFamilyType n ι σ lam) := (BoundedWhittakerFamilies n ι σ lam).module
def ElementaryMatrixActionOnFamilies (n : ℕ) (ι : Type) (σ : ℝ) (lam : Multiset ℂ) (c d : Fin n) : Module.End ℂ (WhittakerFamilyType n ι σ lam) :=
  ((ElementaryMatrixOperator c d : SmoothFunctionEnd ℝ n).compLeft ι).restrict (Ee_compLeft_mem_VV c d)
def pj (a : ι) : WhittakerFamilyType n ι σ lam →ₗ[ℂ] Sm ℝ n := (LinearMap.proj a).comp (BoundedWhittakerFamilies n ι σ lam).subtype
theorem pj_EV_eq_Ee_pj (a : ι) (c d : Fin n) (v : WhittakerFamilyType n ι σ lam) : pj a (ElementaryMatrixActionOnFamilies n ι σ lam c d v) = ElementaryMatrixOperator c d (pj a v) := rfl
theorem eq_of_forall_pj_eq {v w : WhittakerFamilyType n ι σ lam} (h : ∀ a, pj a v = pj a w) : v = w := Subtype.ext (funext h)
theorem gLr_EV_holds : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations (ElementaryMatrixActionOnFamilies n ι σ lam) := fun a b c d => LinearMap.ext fun v => eq_of_forall_pj_eq fun i => by
  have := LinearMap.congr_fun (elementaryMatrixOperator_gl_relations (𝕜 := ℝ) a b c d) (pj i v)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub, pj_EV_eq_Ee_pj] at this ⊢
  rw [this]
  split_ifs <;> simp [pj_EV_eq_Ee_pj]
theorem cdet_EV_eq_prod_smul (u : ℂ) (v : WhittakerFamilyType n ι σ lam) : RamanujanSelberg.capelliColumnDet (ElementaryMatrixActionOnFamilies n ι σ lam) u v = (lam.map (u + ·)).prod • v :=
  eq_of_forall_pj_eq fun i => by rw [columnDet_map (pj i) (ElementaryMatrixActionOnFamilies n ι σ lam) ElementaryMatrixOperator (pj_EV_eq_Ee_pj i), map_smul]; exact v.2.1 i u
def evV (n : ℕ) (ι : Type) (σ : ℝ) (lam : Multiset ℂ) : WhittakerFamilyType n ι σ lam →ₗ[ℂ] ι → (Fin n → ℝ) → ℂ where
  toFun v a x := (pj a v).1 (tor x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem tor_add (x h : Fin n → ℝ) (s : ℝ) : tor (x + s • h) = tor x * matrixExpGL (diagonal h) s := Units.ext (by
  rw [Units.val_mul, LocalHarmonicAnalysis.Lr.C.expG_diagonal_val]
  simp [tor, Real.exp_add, ← Real.exp_eq_exp_ℝ])
theorem pj_HH_eq_Q_diagonal (a : ι) (k : ℕ) (v : WhittakerFamilyType n ι σ lam) : pj a (PartialDiagonalOperatorSum (ElementaryMatrixActionOnFamilies n ι σ lam) k v) = Q (diagonal (hv n k)) (pj a v) := by
  have : diagonal (hv n k) = ∑ c : Fin n with c.val < k, single c c (1 : ℝ) := by
    ext p q
    simp only [Matrix.sum_apply, single_apply, diagonal_apply, hv, Finset.sum_filter]
    rw [Finset.sum_eq_single p (fun b _ hb => by simp [hb]) (by simp)]
    split_ifs <;> simp_all
  simp only [this, PartialDiagonalOperatorSum, map_sum, LinearMap.sum_apply, pj_EV_eq_Ee_pj]
theorem up_eq {f : RealGeneralLinearGroup n → ℂ} (hf : ∀ u g, SymplecticTransfer.UniT u → f (u * g) = ch σ u * f g) {c d : Fin n} (hcd : c < d) (x : Fin n → ℝ) :
    lD (single c d 1) f (tor x) =
      ((σ * if d.val = c.val + 1 then Real.exp (x c - x d) else 0 : ℝ) : ℂ) * Complex.I * f (tor x) := by
  generalize hκ : (if d.val = c.val + 1 then Real.exp (x c - x d) else 0 : ℝ) = κ
  have e : ∀ t : ℝ, f (tor x * matrixExpGL (single c d 1) t) = Complex.exp (((σ * κ : ℝ) : ℂ) * Complex.I * t) * f (tor x) := fun t => by
    let U : RealGeneralLinearGroup n := matrixExpGL (single c d (Real.exp (x c - x d))) t
    have hU : U.val = 1 + single c d (t * Real.exp (x c - x d)) := LocalHarmonicAnalysis.Lr.C.exp_n hcd.ne _ t
    have h1 : tor x * matrixExpGL (single c d 1) t = U * tor x := Units.ext (by
      rw [Units.val_mul, Units.val_mul, hU, LocalHarmonicAnalysis.Lr.C.exp_n hcd.ne]
      ext p q
      simp only [tor, diagonal_mul, mul_diagonal, Matrix.add_apply, one_apply, single_apply]
      split_ifs with h1 h2 h2
      · exact absurd (h2.1.trans (h1.trans h2.2.symm)) hcd.ne
      · simp [h1]
      · rw [← h2.1, ← h2.2, Real.exp_sub]; simp; field_simp
      · simp)
    have h2 : SymplecticTransfer.UniT U := fun p q hq => by
      rw [hU, Matrix.add_apply, single_apply, if_neg, add_zero]
      rintro ⟨rfl, rfl⟩; exact absurd hcd hq.not_gt
    have h3 : SymplecticTransfer.supA U.val = κ * t := by
      rw [SymplecticTransfer.superdiagonalSum_fin, hU, ← hκ, Finset.sum_eq_single c, Finset.sum_eq_single d]
      · simp [hcd.ne, mul_comm]
      · intro q _ hq
        split_ifs with h
        · have : c ≠ q := fun e => by subst e; omega
          simp [this, hq.symm]
        · rfl
      · simp
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with h
        · have : p ≠ q := fun e => by subst e; omega
          simp [this, hp.symm]
        · rfl
      · simp
    rw [h1, hf _ _ h2, ch, h3]
    congr 2; push_cast; ring
  refine lD_eq_of_hasDerivAt ?_
  simp only [e]
  simpa using (((Complex.ofRealCLM.hasDerivAt (x := 0)).const_mul (((σ * κ : ℝ) : ℂ) * Complex.I)).cexp).mul_const (f (tor x))
theorem dat : Dat (ElementaryMatrixActionOnFamilies n ι σ lam) (evV n ι σ lam) σ where
  bd v := by
    obtain ⟨C, hC⟩ := v.2.2.2 []
    exact ⟨max C 0, le_max_right _ _, fun a x => by rw [mul_one]; exact le_max_of_le_left (hC a (tor x))⟩
  der k v a x t := by
    show HasDerivAt (fun s : ℝ => (pj a v).1 (tor (x + s • hv n k))) ((pj a (PartialDiagonalOperatorSum _ k v)).1 (tor (x + t • hv n k))) t
    simp only [tor_add, pj_HH_eq_Q_diagonal, Q_val_eq_lD]
    exact LocalHarmonicAnalysis.Lr.F.hasDerivAt_mul_expG (pj a v).2 _ _ t
  up c d hcd v a x := by
    show ‖(ElementaryMatrixOperator c d (pj a v)).1 (tor x)‖ = if _ then _ * ‖(pj a v).1 (tor x)‖ else 0
    rw [Q_val_eq_lD, up_eq (σ := σ) (f := (pj a v).1) (v.2.2.1 a) hcd]
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    · simp
end DedekindConjecture.WhittakerBoundedFamilies
open DedekindConjecture.WhittakerBoundedFamilies RamanujanSelberg.CapelliOperatorCalculus in
theorem DedekindConjecture.gaugeL (hA : DedekindConjecture.GaugeA) (hO : DedekindConjecture.GaugeO) : DedekindConjecture.GaugeL := by
  intro n ι w σ lam hσ hl hI hN hB ε hε N
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a0⟩⟩
  · exact ⟨0, fun a => hι.elim a⟩
  have sm : ∀ a, AutomorphicRepresentationsGL.SmoothG (w a) := fun a => by
    obtain ⟨Φ, h1, h2⟩ := (hI a).2.1 1
    exact ⟨Φ, h1, fun g => by simpa using h2 g⟩
  let v : WhittakerFamilyType n ι σ lam := ⟨fun a => ⟨w a, sm a⟩, fun a u => Subtype.ext (by
    rw [capelliColumnDet_elementaryMatrixOperator_val]; exact funext ((hI a).2.2 u)), hN, fun l => by simpa only [wd_val] using hB l⟩
  obtain ⟨C, -, hC⟩ := (dat (n := n) (ι := ι) (σ := σ) (lam := lam)).main hσ hO
    (fun d => hA n d.val _ _ lam d.2.le gLr_EV_holds (hI a0).1 hl cdet_EV_eq_prod_smul) hε N v
  exact ⟨C, hC⟩
end
end
section
open Polynomial
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.WhittakerGaugeSums
theorem fld {K : Type} [Field K] (φ : ℂ →+* K) (lam : Multiset ℂ) (P : K[X]) (hP : P.Monic)
    (hd : P ∣ ((lam.map fun z => X + C z).prod).map φ) : ∃ I ≤ lam, P.nextCoeff = φ I.sum := by
  have e : ((lam.map fun z => X + C z).prod).map φ = ((lam.map fun z => -φ z).map fun a => X - C a).prod := by
    simp [Polynomial.map_multiset_prod, Multiset.map_map]
  rw [e] at hd
  have hm : ((lam.map fun z => -φ z).map fun a => (X - C a : K[X])).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hs : P.Splits := Splits.of_dvd (Splits.multisetProd (by
    intro f hf
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.1 hf
    exact Splits.X_sub_C a)) hm.ne_zero hd
  have hl := roots.le_of_dvd hm.ne_zero hd
  rw [roots_multiset_prod_X_sub_C] at hl
  obtain ⟨I, hI, h⟩ : ∃ I ≤ lam, I.map (fun z => -φ z) = P.roots := by
    have := Multiset.mem_powersetCard.2 ⟨hl, rfl⟩
    rw [Multiset.powersetCard_map] at this
    obtain ⟨I, h1, h2⟩ := Multiset.mem_map.1 this
    exact ⟨I, (Multiset.mem_powersetCard.1 h1).1, h2⟩
  refine ⟨I, hI, ?_⟩
  rw [hs.nextCoeff_eq_neg_sum_roots_of_monic hP, ← h, map_multiset_sum, Multiset.sum_map_neg]; simp
theorem isNilpotent_prod_nextCoeff_sub_subsetSum {R : Type} [CommRing R] (φ : ℂ →+* R) (lam : Multiset ℂ) (P : R[X]) (hP : P.Monic)
    (hd : P ∣ ((lam.map fun z => X + C z).prod).map φ) :
    IsNilpotent (lam.powerset.toList.map fun I => P.nextCoeff - φ I.sum).prod := by
  rw [nilpotent_iff_mem_prime]
  intro J hJ
  let ψ : R →+* FractionRing (R ⧸ J) := (algebraMap (R ⧸ J) _).comp (Ideal.Quotient.mk J)
  have h1 := Polynomial.map_dvd ψ hd
  rw [Polynomial.map_map] at h1
  obtain ⟨I, hI, h⟩ := fld (ψ.comp φ) lam _ (hP.map ψ) h1
  rw [nextCoeff_map_of_leadingCoeff_ne_zero _ (by simp [hP])] at h
  have h2 : P.nextCoeff - φ I.sum ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← IsFractionRing.to_map_eq_zero_iff (K := FractionRing (R ⧸ J))]
    show ψ _ = 0
    rw [map_sub, h]; simp
  obtain ⟨c, hc⟩ := List.dvd_prod (l := lam.powerset.toList.map fun I => P.nextCoeff - φ I.sum)
    (List.mem_map.2 ⟨I, by simpa using hI, rfl⟩)
  rw [hc]; exact J.mul_mem_right _ h2
variable {A : Type} [Ring A] [Algebra ℂ A]
theorem coeff_comm {x : A} {P : A[X]} (h : Commute (C x) P) (k : ℕ) : Commute x (P.coeff k) := by
  have := congrArg (coeff · k) h.eq
  show _ * _ = _ * _
  simpa using this
theorem comm_C {x : A} {P : A[X]} (h : ∀ k, Commute x (P.coeff k)) : Commute (C x) P := by
  ext k; simpa using (h k).eq
open scoped IsMulCommutative in
theorem nc (lam : Multiset ℂ) (hl : ∀ z ∈ lam, z.re = 0) (P Q : A[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hc : ∀ j k, Commute (P.coeff j) (Q.coeff k))
    (h : Q * P = ((lam.map fun z => X + C z).prod).map (algebraMap ℂ A)) :
    ∃ r : List ℂ, (∀ z ∈ r, z.re = 0) ∧ (r.map fun z => P.nextCoeff - algebraMap ℂ A z).prod = 0 := by
  have cen : ∀ x : A, Commute (C x) (Q * P) := fun x => comm_C fun k => by
    rw [h, coeff_map]; exact (Algebra.commutes _ _).symm
  have hPP : ∀ j k, Commute (P.coeff j) (P.coeff k) := fun j => coeff_comm (hQ.isRegular.left (by
    have a := (comm_C (hc j)).eq
    have b := (cen (P.coeff j)).eq
    show Q * _ = Q * _
    rw [← mul_assoc, ← a, mul_assoc, b, mul_assoc]))
  have hQQ : ∀ j k, Commute (Q.coeff j) (Q.coeff k) := fun j => coeff_comm (hP.isRegular.right (by
    have a := (comm_C fun k => (hc k j).symm).eq
    have b := (cen (Q.coeff j)).eq
    show _ * P = _ * P
    rw [mul_assoc, b, mul_assoc, ← a, mul_assoc]))
  let s : Set A := Set.range P.coeff ∪ Set.range Q.coeff
  have := Algebra.isMulCommutative_adjoin ℂ (s := s) (by
    rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩) y (⟨k, rfl⟩ | ⟨k, rfl⟩) -
    exacts [hPP j k, hc j k, (hc k j).symm, hQQ j k])
  let R := Algebra.adjoin ℂ s
  let ι : R →+* A := R.val.toRingHom
  have hι : Function.Injective ι := Subtype.val_injective
  obtain ⟨P', hP', -, mP⟩ := lifts_and_natDegree_eq_and_monic (f := ι) ((lifts_iff_coeff_lifts P).2 fun k =>
    ⟨⟨_, Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)⟩, rfl⟩) hP
  obtain ⟨Q', hQ', -, mQ⟩ := lifts_and_natDegree_eq_and_monic (f := ι) ((lifts_iff_coeff_lifts Q).2 fun k =>
    ⟨⟨_, Algebra.subset_adjoin (Or.inr ⟨k, rfl⟩)⟩, rfl⟩) hQ
  have e : Q' * P' = ((lam.map fun z => X + C z).prod).map (algebraMap ℂ R) := by
    apply Polynomial.map_injective ι hι
    rw [Polynomial.map_mul, hP', hQ', h, Polynomial.map_map]; rfl
  obtain ⟨m, hm⟩ := isNilpotent_prod_nextCoeff_sub_subsetSum (R := R) (algebraMap ℂ R) lam P' mP ⟨Q', by rw [← e, mul_comm]⟩
  refine ⟨(List.replicate m (lam.powerset.toList.map Multiset.sum)).flatten, ?_, ?_⟩
  · intro z hz
    obtain ⟨l, h1, h2⟩ := List.mem_flatten.1 hz
    rw [List.eq_of_mem_replicate h1] at h2
    obtain ⟨I, h3, rfl⟩ := List.mem_map.1 h2
    have h4 : I ≤ lam := by simpa using h3
    rw [show I.sum.re = Complex.reAddGroupHom I.sum from rfl, map_multiset_sum]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact hl y (Multiset.mem_of_le h4 hy)
  · have := congrArg ι hm
    rw [map_pow, map_list_prod, map_zero, List.map_map] at this
    rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate, List.prod_replicate,
      List.map_map, ← this, ← hP', nextCoeff_map hι]
    congr 3
def ev (u : ℂ) : A[X] →+* A := eval₂RingHom' (RingHom.id A) (algebraMap ℂ A u) fun a => (Algebra.commutes u a).symm
theorem ev_ap (u : ℂ) (P : A[X]) : ev u P = eval₂ (RingHom.id A) (algebraMap ℂ A u) P := rfl
theorem ev_C (u : ℂ) (a : A) : ev u (C a) = a := by simp [ev_ap]
theorem ev_X (u : ℂ) : ev u (X : A[X]) = algebraMap ℂ A u := by simp [ev_ap]
theorem ev_zero (P : A[X]) (h : ∀ u, ev u P = 0) : P = 0 := by
  ext k
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_
  let p : ℂ[X] := ∑ j ∈ P.support, monomial j (φ (P.coeff j))
  have hp : p = 0 := Polynomial.funext fun u => by
    have := congrArg φ (h u)
    simp only [ev_ap, eval₂_eq_sum, Polynomial.sum_def, map_sum, RingHom.id_apply, ← map_pow,
      ← Algebra.commutes, ← Algebra.smul_def, map_smul, map_zero] at this
    simp only [p, eval_finsetSum, eval_monomial, eval_zero, ← this, smul_eq_mul, mul_comm]
  have := congrArg (coeff · k) hp
  simp only [p, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', coeff_zero] at this
  by_cases hk : k ∈ P.support
  · simpa [hk] using this
  · simp [notMem_support_iff.1 hk]
theorem ev_lam (lam : Multiset ℂ) (u : ℂ) : ev u (((lam.map fun z => X + C z).prod).map (algebraMap ℂ A)) =
    algebraMap ℂ A (lam.map (u + ·)).prod := by
  induction lam using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, ev_C, ev_X]
end DedekindConjecture.WhittakerGaugeSums
end
end
section
open Polynomial Equiv
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.WhittakerGaugeSums
variable {α : Type} [Fintype α] [DecidableEq α] {A : Type} [Ring A] [Algebra ℂ A]
theorem split {M : Type} [AddCommMonoid M] (p : α → Prop) [DecidablePred p] (f : Perm α → M)
    (h : ∀ σ : Perm α, (∃ b, ¬p b ∧ p (σ b)) → f σ = 0) :
    ∑ σ, f σ = ∑ ρ : Perm {a // ¬p a}, ∑ τ : Perm {a // p a}, f (τ.subtypeCongr ρ) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (Perm.subtypeCongrHom p) (Perm.subtypeCongrHom_injective p) _ _ ?_ fun _ => rfl
  intro σ hσ
  refine h σ (by_contra fun hn => hσ ?_)
  have h1 : ∀ b, ¬p b → ¬p (σ b) := fun b hb hb' => hn ⟨b, hb, hb'⟩
  have h2 : ∀ b, ¬p (σ b) ↔ ¬p b := fun b =>
    ⟨fun hb => by simpa using Perm.perm_symm_on_of_perm_on_finite (p := fun b => ¬p b) h1 hb, h1 b⟩
  have h3 : ∀ b, p (σ b) ↔ p b := fun b => not_iff_not.1 (h2 b)
  refine ⟨(σ.subtypePerm h3, σ.subtypePerm h2), ?_⟩
  ext a
  by_cases ha : p a <;> simp [Perm.subtypeCongrHom, Perm.subtypeCongr.apply, ha]
def fc (E : α → α → A) (s : α → ℂ) (a c : α) : A[X] := C (E a c) + if a = c then X + C (algebraMap ℂ A (s c)) else 0
def BlockDeterminant₃ (E : α → α → A) (s : α → ℂ) (p : α → Prop) [DecidablePred p] (L : List α) : A[X] :=
  ∑ τ : Perm {a // p a}, (τ.sign : ℤ) • (L.map fun c => fc E s (Perm.ofSubtype τ c) c).prod
variable (E : α → α → A) (s : α → ℂ)
theorem diag [Nontrivial A] (L : List α) : (L.map fun c => fc E s c c).prod.Monic ∧
    (L.map fun c => fc E s c c).prod.natDegree = L.length ∧
    (L.map fun c => fc E s c c).prod.nextCoeff = (L.map fun c => E c c + algebraMap ℂ A (s c)).sum := by
  induction L with
  | nil => simp [nextCoeff]
  | cons c L ih =>
    have e : fc E s c c = X + C (E c c + algebraMap ℂ A (s c)) := by simp [fc]; abel
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, e]
    refine ⟨(monic_X_add_C _).mul h1, ?_, ?_⟩
    · rw [(monic_X_add_C _).natDegree_mul h1, h2, natDegree_X_add_C, add_comm]
    · rw [(monic_X_add_C _).nextCoeff_mul h1, h3, nextCoeff_X_add_C]
theorem natDegree_add_offDiagonal_le_length (σ : α → α) (L : List α) : (L.map fun c => fc E s (σ c) c).prod.natDegree +
    (L.filter fun c => σ c ≠ c).length ≤ L.length := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have a := natDegree_mul_le (p := fc E s (σ c) c) (q := (L.map fun c => fc E s (σ c) c).prod)
    by_cases h : σ c = c
    · have : (fc E s (σ c) c).natDegree ≤ 1 := by
        simp only [fc, h, if_true]; compute_degree
      rw [List.filter_cons_of_neg (by simpa using h)]; omega
    · have : (fc E s (σ c) c).natDegree = 0 := by simp [fc, h]
      rw [List.filter_cons_of_pos (by simpa using h), List.length_cons]; omega
variable (p : α → Prop) [DecidablePred p]
theorem PD_monic_and_nextCoeff [Nontrivial A] (L : List α) (hL : L.Nodup) (hp : ∀ a, p a → a ∈ L) : (BlockDeterminant₃ E s p L).Monic ∧
    (BlockDeterminant₃ E s p L).nextCoeff = (L.map fun c => E c c + algebraMap ℂ A (s c)).sum := by
  obtain ⟨h1, h2, h3⟩ := diag E s L
  rw [BlockDeterminant₃, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  simp only [Perm.sign_one, Units.val_one, one_smul, map_one, Perm.one_apply]
  set Q := ∑ τ ∈ (Finset.univ : Finset (Perm {a // p a})).erase 1,
    (τ.sign : ℤ) • (L.map fun c => fc E s (Perm.ofSubtype τ c) c).prod with hQ
  have hq : ∀ k, L.length ≤ k + 1 → Q.coeff k = 0 := by
    intro k hk
    rw [hQ, finsetSum_coeff]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have t1 : Perm.ofSubtype τ ≠ 1 := fun h => (Finset.mem_erase.1 hτ).1 (Perm.ofSubtype_injective (by simpa using h))
    have t2 := Perm.one_lt_card_support_of_ne_one t1
    have t3 : (Perm.ofSubtype τ).support ⊆ (L.filter fun c => Perm.ofSubtype τ c ≠ c).toFinset := by
      intro a ha
      have ha' := Perm.mem_support.1 ha
      have := hp a (by_contra fun hn => ha' (Perm.ofSubtype_apply_of_not_mem τ hn))
      simp [this, ha']
    have t4 := (Finset.card_le_card t3).trans (List.toFinset_card_le _)
    have t5 := natDegree_add_offDiagonal_le_length E s (Perm.ofSubtype τ) L
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt (by omega), smul_zero]
  have hd : Q.degree < (L.map fun c => fc E s c c).prod.degree := by
    rw [degree_eq_natDegree h1.ne_zero, h2, degree_lt_iff_coeff_zero]
    intro m hm; exact hq m (by omega)
  refine ⟨h1.add_of_left hd, ?_⟩
  rw [← h3, nextCoeff, nextCoeff, natDegree_add_eq_left_of_degree_lt hd, h2, coeff_add, hq _ (by omega), add_zero]
theorem commute_PD_coeff (L : List α) (hp : ∀ a ∈ L, p a) (x : A) (hx : ∀ a c, p a → p c → Commute x (E a c)) (k : ℕ) :
    Commute x ((BlockDeterminant₃ E s p L).coeff k) := by
  refine coeff_comm (Commute.sum_right _ _ _ fun τ _ => Commute.smul_right (Commute.list_prod_right _ _ ?_) _) k
  intro y hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
  refine Commute.add_right ((hx _ _ ((Perm.ofSubtype_apply_mem_iff_mem τ c).2 (hp c hc)) (hp c hc)).map C) ?_
  split_ifs
  · exact Commute.add_right (commute_X _).symm ((show Commute x _ from (Algebra.commutes _ _).symm).map C)
  · exact Commute.zero_right _
theorem eval_capelliFactor (u : ℂ) (a c : α) : ev u (fc E s a c) = E a c + if a = c then algebraMap ℂ A (u + s c) else 0 := by
  by_cases h : a = c <;> simp [fc, h, ev_C, ev_X]
theorem eval_block_columnDet (L1 L2 : List α) (h1 : ∀ a ∈ L1, p a) (h2 : ∀ a ∈ L2, ¬p a) (u : ℂ) :
    ev u (BlockDeterminant₃ E s (fun a => ¬p a) L2 * BlockDeterminant₃ E s p L1) = ∑ ρ : Perm {a // ¬p a}, ∑ τ : Perm {a // p a},
      ((τ.subtypeCongr ρ).sign : ℤ) • ((L2 ++ L1).map fun c => E (τ.subtypeCongr ρ c) c +
        if τ.subtypeCongr ρ c = c then algebraMap ℂ A (u + s c) else 0).prod := by
  simp only [BlockDeterminant₃, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [smul_mul_smul_comm, map_zsmul, Perm.sign_subtypeCongr, Units.val_mul, mul_comm, map_mul, map_list_prod,
    map_list_prod, List.map_map, List.map_map, List.map_append, List.prod_append]
  congr 3
  · refine List.map_congr_left fun c hc => ?_
    simp only [Function.comp, eval_capelliFactor, Perm.subtypeCongr.right_apply _ _ (h2 c hc),
      Perm.ofSubtype_apply_of_mem ρ (h2 c hc)]
  · refine List.map_congr_left fun c hc => ?_
    simp only [Function.comp, eval_capelliFactor, Perm.subtypeCongr.left_apply _ _ (h1 c hc),
      Perm.ofSubtype_apply_of_mem τ (h1 c hc)]
theorem blk (lam : Multiset ℂ) (hl : ∀ z ∈ lam, z.re = 0) (L1 L2 : List α) (h1 : ∀ a, a ∈ L1 ↔ p a)
    (h2 : ∀ a, a ∈ L2 ↔ ¬p a) (n1 : L1.Nodup) (n2 : L2.Nodup)
    (hc : ∀ a b c d, p a → p b → ¬p c → ¬p d → Commute (E a b) (E c d))
    (h : ∀ u, ∑ ρ : Perm {a // ¬p a}, ∑ τ : Perm {a // p a},
      ((τ.subtypeCongr ρ).sign : ℤ) • ((L2 ++ L1).map fun c => E (τ.subtypeCongr ρ c) c +
        if τ.subtypeCongr ρ c = c then algebraMap ℂ A (u + s c) else 0).prod = algebraMap ℂ A (lam.map (u + ·)).prod) :
    ∃ r : List ℂ, (∀ z ∈ r, z.re = 0) ∧
      (r.map fun z => ∑ c with p c, E c c - algebraMap ℂ A (z - ∑ c with p c, s c)).prod = 0 := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact ⟨[], by simp, Subsingleton.elim _ _⟩
  obtain ⟨m1, c1⟩ := PD_monic_and_nextCoeff E s p L1 n1 fun a => (h1 a).2
  obtain ⟨m2, -⟩ := PD_monic_and_nextCoeff E s (fun a => ¬p a) L2 n2 fun a => (h2 a).2
  obtain ⟨r, hr, e⟩ := nc lam hl _ _ m1 m2 (fun j k => (commute_PD_coeff E s p L1 (fun a => (h1 a).1) _ (fun a b ha hb =>
    (commute_PD_coeff E s (fun a => ¬p a) L2 (fun a => (h2 a).1) _ (fun c d => hc a b c d ha hb) k).symm) j).symm)
    (sub_eq_zero.1 (ev_zero _ fun u => by
      rw [map_sub, eval_block_columnDet E s p L1 L2 (fun a => (h1 a).1) (fun a => (h2 a).1), h, ev_lam, sub_self]))
  refine ⟨r, hr, ?_⟩
  have : L1.toFinset = Finset.univ.filter p := by ext a; simp [h1]
  rw [c1, ← List.sum_toFinset _ n1, this] at e
  rw [← e]; congr 2; funext z
  rw [Finset.sum_add_distrib, map_sub, map_sum]; abel
end DedekindConjecture.WhittakerGaugeSums
end
end
section
open Equiv
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.WhittakerGaugeSums
variable {V : Type} [AddCommGroup V] [Module ℂ V]
section rel
variable (N : Submodule ℂ V)
def Rel (T : Module.End ℂ V) (T' : Module.End ℂ (V ⧸ N)) : Prop := ∀ v, N.mkQ (T v) = T' (N.mkQ v)
open scoped Classical in
def bar (T : Module.End ℂ V) : Module.End ℂ (V ⧸ N) := if h : N ≤ N.comap T then N.mapQ N T h else 0
variable {N}
theorem rel_bar {T : Module.End ℂ V} (h : N ≤ N.comap T) : Rel N T (bar N T) := fun v => by
  rw [bar, dif_pos h]; rfl
theorem Rel.prod {ι : Type} (L : List ι) (f : ι → Module.End ℂ V) (g : ι → Module.End ℂ (V ⧸ N))
    (h : ∀ c ∈ L, Rel N (f c) (g c)) : Rel N (L.map f).prod (L.map g).prod := by
  induction L with
  | nil => intro v; simp
  | cons c L ih =>
    intro v
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [h c (by simp), ih (fun d hd => h d (by simp [hd]))]
theorem Rel.comm {T S : Module.End ℂ V} {T' S'} (h : Rel N T T') (k : Rel N S S') (c : T * S = S * T) :
    Commute T' S' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := N.mkQ_surjective x
  simp only [Module.End.mul_apply]
  rw [← k, ← h, ← h, ← k, ← Module.End.mul_apply, c]; rfl
theorem Rel.sh {T : Module.End ℂ V} {T'} (h : Rel N T T') (q : Prop) [Decidable q] (z : ℂ) :
    Rel N (T + if q then algebraMap ℂ _ z else 0) (T' + if q then algebraMap ℂ _ z else 0) := by
  intro v
  have := h v
  split_ifs <;> simp_all [Module.algebraMap_end_apply]
theorem into {ι : Type} (L M : List ι) (f : ι → Module.End ℂ V) (h : ∀ c ∈ L, N ≤ N.comap (f c))
    (k : ∃ c ∈ L, ∀ v, f c v ∈ N) (v : V) : ((L ++ M).map f).prod v ∈ N := by
  induction L with
  | nil => simp at k
  | cons c L ih =>
    simp only [List.cons_append, List.map_cons, List.prod_cons, Module.End.mul_apply]
    obtain ⟨d, hd, k⟩ := k
    rcases List.mem_cons.1 hd with rfl | hd
    · exact k _
    · exact h c (by simp) (ih (fun e he => h e (by simp [he])) ⟨d, hd, k⟩)
end rel
variable {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Module.End ℂ V) (p : α → Prop) [DecidablePred p]
def NN : Submodule ℂ V where
  carrier := {v | ∃ y : α → α → V, v = ∑ a with p a, ∑ b with ¬p b, E a b (y a b)}
  add_mem' := by
    rintro _ _ ⟨y, rfl⟩ ⟨y', rfl⟩
    exact ⟨y + y', by simp [Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c _ ⟨y, rfl⟩
    exact ⟨c • y, by simp [Finset.smul_sum]⟩
theorem mem_nilpotentImage {a b : α} (ha : p a) (hb : ¬p b) (v : V) : E a b v ∈ NN E p :=
  ⟨fun c d => if c = a then if d = b then v else 0 else 0, by
    simp only [apply_ite (E _ _), map_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq']
    simp [ha, hb]⟩
theorem stab (hE : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E) {c d : α} (h : p d → p c) : NN E p ≤ (NN E p).comap (E c d) := by
  rintro _ ⟨y, rfl⟩
  simp only [Submodule.mem_comap, map_sum]
  refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb => ?_
  have ha := (Finset.mem_filter.1 ha).2
  have hb := (Finset.mem_filter.1 hb).2
  have e := congrArg (· (y a b)) (sub_eq_iff_eq_add.1 (hE c d a b))
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply] at e
  rw [e]
  refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) (mem_nilpotentImage E p ha hb _)
  · split_ifs with t
    · exact mem_nilpotentImage E p (h (t ▸ ha)) hb _
    · simp
  · split_ifs with t
    · exact mem_nilpotentImage E p ha (fun u => hb (t ▸ h u)) _
    · simp
theorem gen (hE : UnitaryBaseChange.ChevalleyEilenbergAlgebra.SatisfiesGLCommutationRelations E) (s : α → ℂ) (lam : Multiset ℂ) (hl : ∀ z ∈ lam, z.re = 0) (L1 L2 : List α)
    (h1 : ∀ a, a ∈ L1 ↔ p a) (h2 : ∀ a, a ∈ L2 ↔ ¬p a) (n1 : L1.Nodup) (n2 : L2.Nodup)
    (h : ∀ u v, (∑ σ : Perm α, (σ.sign : ℤ) • ((L2 ++ L1).map fun c => E (σ c) c +
      if σ c = c then algebraMap ℂ _ (u + s c) else 0).prod) v = (lam.map (u + ·)).prod • v) :
    ∃ r : List ℂ, (∀ z ∈ r, z.re = 0) ∧ ∀ v,
      (r.map fun z => ∑ c with p c, E c c - (z - ∑ c with p c, s c) • (1 : Module.End ℂ V)).prod v ∈ NN E p := by
  have R : ∀ c d, (p d → p c) → Rel (NN E p) (E c d) (bar _ (E c d)) := fun c d t => rel_bar (stab E p hE t)
  obtain ⟨r, hr, e⟩ := blk (fun a b => bar (NN E p) (E a b)) s p lam hl L1 L2 h1 h2 n1 n2
    (fun a b c d ha hb hc hd => (R a b fun _ => ha).comm (R c d fun t => absurd t hd) (by
      have := hE a b c d
      rw [if_neg (fun t : b = c => hc (t ▸ hb)), if_neg (fun t : d = a => hd (t ▸ ha)), sub_self] at this
      exact sub_eq_zero.1 this)) (fun u => by
      refine LinearMap.ext fun x => ?_
      obtain ⟨v, rfl⟩ := (NN E p).mkQ_surjective x
      rw [Module.algebraMap_end_apply, ← map_smul, ← h u v, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, split p]
      · refine Finset.sum_congr rfl fun ρ _ => ?_
        rw [LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul]
        congr 1; symm
        refine Rel.prod _ _ _ (fun c _ => (R _ _ fun t => ?_).sh _ _) v
        rw [Perm.subtypeCongr.left_apply _ _ t]; exact (τ _).2
      · rintro σ ⟨b, hb, hb'⟩
        rw [LinearMap.smul_apply, map_zsmul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2, smul_zero]
        refine into _ _ _ (fun c hc x hx => ?_) ⟨b, (h2 b).2 hb, fun v => ?_⟩ v
        · have := stab E p hE (c := σ c) (fun t => absurd t ((h2 c).1 hc)) hx
          rw [Submodule.mem_comap, LinearMap.add_apply]
          refine Submodule.add_mem (NN E p) this ?_
          split_ifs
          · exact Submodule.smul_mem _ _ hx
          · simp
        · rw [if_neg (fun t : σ b = b => hb (t ▸ hb')), add_zero]; exact mem_nilpotentImage E p hb' hb v)
  refine ⟨r, hr, fun v => ?_⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, Rel.prod r _ (fun z => ∑ c with p c, bar _ (E c c) -
    algebraMap ℂ _ (z - ∑ c with p c, s c)) _ v, e, LinearMap.zero_apply]
  intro z _ v
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum, LinearMap.smul_apply, map_smul,
    Module.End.one_apply, Module.algebraMap_end_apply, R _ _ id v, sub_smul, Finset.sum_smul]
theorem sum_lt (n i : ℕ) (h : i ≤ n) (f : ℕ → ℂ) : ∑ c : Fin n with c.val < i, f c.val = ∑ c ∈ Finset.range i, f c := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun c => if c < i then f c else 0), ← Finset.sum_filter]
  congr 1; ext c; simp; omega
theorem sum_sh (x : ℂ) (i : ℕ) : ∑ c ∈ Finset.range i, ((c : ℂ) - x) = i * ((i : ℂ) - 1) / 2 - i * x := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
end DedekindConjecture.WhittakerGaugeSums
namespace DedekindConjecture
open DedekindConjecture.WhittakerGaugeSums in
theorem gaugeA : GaugeA := by
  intro n i V _ _ E lam hi hE _ hl h
  let L := (List.finRange n).map Fin.rev
  have hL : L.length = n := by simp [L]
  have gL : ∀ k (hk : k < L.length), (L[k]).val = n - (k + 1) := by intro k hk; simp [L]
  have nL : L.Nodup := (List.nodup_finRange n).map Fin.rev_injective
  have a1 : ∀ a ∈ L.drop (n - i), a.val < i := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.1 ha
    rw [gL]; omega
  have a2 : ∀ a ∈ L.take (n - i), ¬a.val < i := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.1 ha
    rw [gL]; omega
  have a3 : ∀ a, a ∈ L.take (n - i) ∨ a ∈ L.drop (n - i) := fun a => by
    rw [← List.mem_append, List.take_append_drop]; exact List.mem_map.2 ⟨a.rev, by simp, by simp⟩
  obtain ⟨r, hr, e⟩ := gen E (fun a => a.val < i) hE (fun c => (c.val : ℂ) - ((n : ℂ) - 1) / 2) lam hl
    (L.drop (n - i)) (L.take (n - i)) (fun a => ⟨a1 a, fun t => (a3 a).resolve_left fun u => a2 a u t⟩)
    (fun a => ⟨a2 a, fun t => (a3 a).resolve_right fun u => t (a1 a u)⟩) (nL.sublist (List.drop_sublist _ _))
    (nL.sublist (List.take_sublist _ _)) (fun u v => by
      rw [← h u v, (RamanujanSelberg.capAlg n _ E u hE).1, RamanujanSelberg.capelliReversedDet, List.take_append_drop]
      simp only [L, List.map_map, Function.comp_def]
      congr 2; funext σ; congr 3; funext b; congr 3
      rw [Fin.val_rev, Nat.cast_sub b.2]; push_cast; ring)
  rw [sum_lt n i hi (fun c => (c : ℂ) - ((n : ℂ) - 1) / 2), sum_sh] at e
  refine ⟨r.map fun z => z - (i * ((i : ℂ) - 1) / 2 - i * (((n : ℂ) - 1) / 2)), ?_, fun v => ?_⟩
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    have : (i * ((i : ℂ) - 1) / 2 - i * (((n : ℂ) - 1) / 2)) = ((-((i : ℝ) * ((n : ℝ) - i) / 2) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.sub_re, hr w hw, Complex.ofReal_re]; ring
  · obtain ⟨y, hy⟩ := e v
    refine ⟨y, ?_⟩
    simp only [List.map_map, Function.comp_def]
    simpa only [not_lt] using hy
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set NormedSpace
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.WhittakerGaugeGlobal
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1 RankinSelbergTheory.S1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
open RamanujanSelberg.CapelliAlongHomomorphism (op)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ ψ : G K n → ℂ}
def iX (w : RP K) (X : Matrix (Fin n) (Fin n) ℝ) : ArchimedeanMatrixAlgebra₂ K n := (Pi.single w X, 0)
theorem realEmbed_exp (w : RP K) (X : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (jR (ι := Fin n) w (Matrix.isUnit_exp ((t : ℝ) • X)).unit) = ((eX (iX (K := K) w X) t, 1) : G K n) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext v
    apply Units.ext
    by_cases h : v = w
    · subst h
      simp [jR, eX, iX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
    · simp [jR, eX, iX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, h]
  · funext v
    apply Units.ext
    simp [jR, eX, iX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
theorem lie_zero (w : RP K) (f : G K n → ℂ) (g : G K n) : RamanujanSelberg.lie (jR (ι := Fin n) w) (0 : Matrix (Fin n) (Fin n) ℝ) f g = 0 := by
  unfold RamanujanSelberg.lie
  have : (fun t : ℝ => f (g * jR w (Matrix.isUnit_exp ((t : ℝ) • (0 : Matrix (Fin n) (Fin n) ℝ))).unit)) = fun _ => f g := by
    funext t
    have : (Matrix.isUnit_exp ((t : ℝ) • (0 : Matrix (Fin n) (Fin n) ℝ))).unit = 1 := Units.ext (by simp)
    rw [this, map_one, mul_one]
  rw [this]; simp
theorem lie_realEmbed_eq_deriv (hs : Sm φ) (w : RP K) (X : Matrix (Fin n) (Fin n) ℝ) (g : G K n) :
    RamanujanSelberg.lie (jR (ι := Fin n) w) X φ g = dX (iX w X) φ g := by
  have := (hasDerivAt_lieDerivative hs (iX w X) g 0).deriv
  rw [eX_zero] at this
  have e : (g * ((1 : ArchimedeanGL₃ K n), (1 : GF K n))) = g := by
    exact mul_one g
  rw [e] at this
  rw [← this]
  unfold RamanujanSelberg.lie
  simp only [RCLike.ofReal_real_eq_id, id, realEmbed_exp]
theorem dE_jR_and_dX_of_smooth (hs : Sm φ) (w : RP K) (a b : Fin n) :
    RamanujanSelberg.elementaryLieDerivative (jR (ι := Fin n) w) a b φ = dX (iX w (single a b 1)) φ := funext fun g => by
  simp only [RamanujanSelberg.elementaryLieDerivative]
  rw [lie_realEmbed_eq_deriv hs, show (single a b (RCLike.I : ℝ) : Matrix (Fin n) (Fin n) ℝ) = 0 by simp, lie_zero]
  simp
structure Cl (U : Subgroup (GF K n)) (φ : G K n → ℂ) : Prop where
  sb : A1.SmoothBoundedFamily φ
  fix : Fix U φ
theorem smooth_add_const_mul₂ {f₁ f₂ : G K n → ℂ} (h₁ : Sm f₁) (h₂ : Sm f₂) (c : ℂ) : Sm fun x => f₁ x + c * f₂ x := fun g => by
  have e : lc (fun x => f₁ x + c * f₂ x) g = fun M => lc f₁ g M + c • lc f₂ g M := rfl
  rw [e]
  exact (h₁ g).add ((h₂ g).const_smul c)
theorem seminormBound_add_const_mul {f₁ f₂ : G K n → ℂ} (h₁ : Sm f₁) (h₂ : Sm f₂) {k : ℕ} {B₁ B₂ : ℝ} (b₁ : RightDerivativesBounded₂ k B₁ f₁) (b₂ : RightDerivativesBounded₂ k B₂ f₂) (c : ℂ) :
    RightDerivativesBounded₂ k (B₁ + ‖c‖ * B₂) fun x => f₁ x + c * f₂ x := fun i hi g => by
  have e : lc (fun x => f₁ x + c * f₂ x) g = lc f₁ g + fun y => c • lc f₂ g y := rfl
  have a₁ : ContDiffAt ℝ i (lc f₁ g) 1 := ((Sm.at h₁ g 1).of_le (le_inf i)) |> fun h => by simpa using h
  have a₂ : ContDiffAt ℝ i (lc f₂ g) 1 := ((Sm.at h₂ g 1).of_le (le_inf i)) |> fun h => by simpa using h
  rw [e, iteratedFDeriv_add_apply a₁ (a₂.const_smul c)]
  change ‖iteratedFDeriv ℝ i (lc f₁ g) 1 + iteratedFDeriv ℝ i (c • lc f₂ g) 1‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply a₂]
  refine (norm_add_le _ _).trans (add_le_add (b₁ i hi g) ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (b₂ i hi g) (norm_nonneg _)
theorem Cl.lin {U : Subgroup (GF K n)} {f₁ f₂ : G K n → ℂ} (h₁ : Cl U f₁) (h₂ : Cl U f₂) (c : ℂ) : Cl U fun x => f₁ x + c * f₂ x where
  sb := ⟨h₁.sb.cont.add (continuous_const.mul h₂.sb.cont), smooth_add_const_mul₂ h₁.sb.sm h₂.sb.sm c, fun k => by
    obtain ⟨B₁, b₁⟩ := h₁.sb.bd k
    obtain ⟨B₂, b₂⟩ := h₂.sb.bd k
    exact ⟨_, seminormBound_add_const_mul h₁.sb.sm h₂.sb.sm b₁ b₂ c⟩⟩
  fix u hu g := by simp only [h₁.fix u hu g, h₂.fix u hu g]
theorem Cl.dX {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (h : Cl U φ) (X : ArchimedeanMatrixAlgebra₂ K n) : Cl U (dX X φ) where
  sb := ⟨continuous_dX h.sb.sm hU h.fix X, smooth_lieDerivative h.sb.sm X, fun k => by
    obtain ⟨B, b⟩ := h.sb.bd (k + 1)
    exact ⟨_, sem_dX_of_sem_succ h.sb.sm b X⟩⟩
  fix := fix_dX h.fix X
variable {χ : AddChar (AdeleRingProduct K) ℂ}
theorem integrable_whittaker_integrand₂ (hχ : IsNondegenerateAdeleCharacter χ) (h : A1.SmoothBoundedFamily φ) (j : ℕ) (g : G K n) :
    Integrable (fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K j => φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)))
      ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K j).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K j)) := by
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) j).prob
  obtain ⟨B, b⟩ := h.bd 0
  refine Integrable.of_bound (continuous_whittakerIntegrand₂ hχ h.cont j g).aestronglyMeasurable B (.of_forall fun u => ?_)
  rw [norm_mul, RCLike.norm_conj, hχ.nrm, mul_one]
  exact RightDerivativesBounded.norm b _
theorem whittaker_add_const_mul (hχ : IsNondegenerateAdeleCharacter χ) {f₁ f₂ : G K n → ℂ} (h₁ : A1.SmoothBoundedFamily f₁) (h₂ : A1.SmoothBoundedFamily f₂) (c : ℂ) (j : ℕ) (g : G K n) :
    PartialWhittakerCoefficient χ j (fun x => f₁ x + c * f₂ x) g = PartialWhittakerCoefficient χ j f₁ g + c * PartialWhittakerCoefficient χ j f₂ g := by
  simp only [PartialWhittakerCoefficient, add_mul, mul_assoc]
  rw [integral_add (integrable_whittaker_integrand₂ hχ h₁ j g) ((integrable_whittaker_integrand₂ hχ h₂ j g).const_mul c), integral_const_mul]
theorem whittaker_sum₂ (hχ : IsNondegenerateAdeleCharacter χ) {ι : Type} (s : Finset ι) (f : ι → G K n → ℂ) (c : ι → ℂ) (h : ∀ i ∈ s, A1.SmoothBoundedFamily (f i)) (j : ℕ) (g : G K n) :
    PartialWhittakerCoefficient χ j (fun x => ∑ i ∈ s, c i * f i x) g = ∑ i ∈ s, c i * PartialWhittakerCoefficient χ j (f i) g := by
  simp only [PartialWhittakerCoefficient, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i hi => (integrable_whittaker_integrand₂ hχ (h i hi) j g).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
theorem dX_WK_comm (hχ : IsNondegenerateAdeleCharacter χ) (h : A1.SmoothBoundedFamily φ) (X : ArchimedeanMatrixAlgebra₂ K n) (j : ℕ) : dX X (PartialWhittakerCoefficient χ j φ) = PartialWhittakerCoefficient χ j (dX X φ) := funext fun g => by
  have := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) j).prob
  have hs := h.sm
  have a : ∀ k B, RightDerivativesBounded₂ k B φ → ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K j, RightDerivativesBounded₂ k B fun g => φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) :=
    fun k B e u => by simpa [hχ.nrm] using sem_mul_left_mul_const hs e (conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))) u.1.1
  have b : ∀ k, ∃ b, Integrable b ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K j).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K j)) ∧ ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K j,
      RightDerivativesBounded₂ k (b u) fun g => φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) := fun k =>
    let ⟨B, e⟩ := h.bd k; ⟨_, integrable_const B, a k B e⟩
  have c := fun g => (continuous_whittakerIntegrand₂ hχ h.cont j g).aestronglyMeasurable (μ := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K j).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K j))
  obtain ⟨i1, i2⟩ := (iteratedFDeriv_integral_family c (fun u => smoothFunction_leftTranslate_mul hs _ _) b).2 1 g
  have hcs : ContinuousSMul ℝ (ArchimedeanMatrixAlgebra₂ K n) := inferInstance
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => ArchimedeanMatrixAlgebra₂ K n) ℂ (fun _ => X)
  have e := (congrArg L i2).trans (ContinuousLinearMap.integral_comp_comm L i1).symm
  have e1 : ∀ (f : ArchimedeanMatrixAlgebra₂ K n → ℂ), L (iteratedFDeriv ℝ 1 f 1) = fderiv ℝ f 1 X := fun f => by
    show iteratedFDeriv ℝ 1 f 1 (fun _ => X) = _
    rw [iteratedFDeriv_one_apply]; try rfl
  rw [show dX X (PartialWhittakerCoefficient χ j φ) g = L (iteratedFDeriv ℝ 1 (lc (PartialWhittakerCoefficient χ j φ) g) 1) from (e1 _).symm]
  refine e.trans (integral_congr_ae (.of_forall fun u => ?_))
  show L _ = _
  rw [e1]
  show fderiv ℝ (lc (fun g => φ (u.1.1 * g) * conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1))) g) 1 X = fderiv ℝ (lc φ (u.1.1 * g)) 1 X * _
  rw [lc_lt]
  show fderiv ℝ (fun y => conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)) • lc φ (u.1.1 * g) y) 1 X = _
  have d := (Sm.at hs (u.1.1 * g) 1).differentiableAt one_le_inf
  rw [map_one] at d
  refine (congrArg (fun L : ArchimedeanMatrixAlgebra₂ K n →L[ℝ] ℂ => L X) (d.hasFDerivAt.const_smul (conj (χ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA u.1)))).fderiv).trans ?_
  exact mul_comm _ _
theorem op_eq (hs : Sm φ) (w : RP K) (σ : Equiv.Perm (Fin n)) (u : ℂ) (b : Fin n) :
    RamanujanSelberg.CapelliAlongHomomorphism.op (jR w) σ u b φ = fun x => dX (iX w (single (σ b) b 1)) φ x +
      (if σ b = b then u + ((n : ℂ) - 1) / 2 - b.val else 0) * φ x := funext fun x => by
  simp only [RamanujanSelberg.CapelliAlongHomomorphism.op, dE_jR_and_dX_of_smooth hs, ite_mul, zero_mul]
theorem Cl.fold {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (h : Cl U φ) (hχ : IsNondegenerateAdeleCharacter χ) (w : RP K)
    (σ : Equiv.Perm (Fin n)) (u : ℂ) (j : ℕ) (L : List (Fin n)) :
    Cl U (L.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op (jR w) σ u) φ) ∧ PartialWhittakerCoefficient χ j (L.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op (jR w) σ u) φ) = L.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op (jR w) σ u) (PartialWhittakerCoefficient χ j φ) := by
  induction L with
  | nil => exact ⟨h, rfl⟩
  | cons b L ih =>
    obtain ⟨i1, i2⟩ := ih
    simp only [List.foldr_cons]
    have sW : Sm (PartialWhittakerCoefficient χ j (L.foldr (RamanujanSelberg.CapelliAlongHomomorphism.op (jR w) σ u) φ)) := (i1.sb.wk hχ j).sm
    rw [← i2, op_eq i1.sb.sm, op_eq sW]
    refine ⟨(i1.dX hU _).lin i1 _, funext fun x => ?_⟩
    rw [whittaker_add_const_mul hχ (i1.dX hU _).sb i1.sb, dX_WK_comm hχ i1.sb]
theorem capelli_whittaker {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) (h : Cl U φ) (hχ : IsNondegenerateAdeleCharacter χ) (w : RP K) (u : ℂ) (j : ℕ) (g : G K n) :
    RamanujanSelberg.capelli (jR w) u (PartialWhittakerCoefficient χ j φ) g = PartialWhittakerCoefficient χ j (RamanujanSelberg.capelli (jR w) u φ) g := by
  have : RamanujanSelberg.capelli (jR w) u φ = fun x => ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * (List.finRange n).foldr (RamanujanSelberg.CapelliAlongHomomorphism.op (jR w) σ u) φ x :=
    funext fun x => RamanujanSelberg.CapelliAlongHomomorphism.cap_eq _ _ _ _
  rw [this, whittaker_sum₂ hχ _ _ _ fun σ _ => (h.fold hU hχ w σ u j _).1.sb, RamanujanSelberg.CapelliAlongHomomorphism.cap_eq]
  exact Finset.sum_congr rfl fun σ _ => by rw [(h.fold hU hχ w σ u j _).2]
end DedekindConjecture.WhittakerGaugeGlobal
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.WhittakerGaugeGlobal
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1 RankinSelbergTheory.S1
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def iM (w : RP K) (x : Fin n → Fin n → ℝ) : ArchimedeanMatrixAlgebra₂ K n := (fun v => if v = w then Matrix.of x else 1, 1)
theorem contDiff_realMatrixEmbed (w : RP K) : ContDiff ℝ ∞ (iM (K := K) (n := n) w) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun v => ?_) contDiff_const
  by_cases h : v = w
  · simp only [h, if_true]
    let L : (Fin n → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := (Matrix.ofLinearEquiv ℝ).toLinearMap
    exact (LinearMap.toContinuousLinearMap L).contDiff
  · simp only [h, if_false]; exact contDiff_const
theorem rI_apply_jR (w : RP K) (h : GL (Fin n) ℝ) : rI (jR (ι := Fin n) w h).1 = iM w h.val := by
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · by_cases e : v = w
    · subst e; simp [rI, iM, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]; rfl
    · simp [rI, iM, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, e]
  · simp [rI, iM, jR, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
theorem realEmbed_eq (w : RP K) (h : GL (Fin n) ℝ) : jR (ι := Fin n) w h = (((jR (ι := Fin n) w h).1, 1) : G K n) :=
  Prod.ext rfl rfl
theorem smoothAt_realEmbed {F : G K n → ℂ} (hs : Sm F) (w : RP K) : RamanujanSelberg.SmoothAt (jR (ι := Fin n) w) F := fun g => by
  refine ⟨fun x => lc F g (iM w x), ((hs g).comp (contDiff_realMatrixEmbed w).contDiffOn fun x hx => ?_), fun h => ?_⟩
  · obtain ⟨u, hu⟩ : IsUnit (Matrix.of x) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)
    refine ⟨(jR (ι := Fin n) w u).1, ?_⟩
    rw [rI_apply_jR, hu]; rfl
  · show F (g * jR w h) = lc F g (iM w h.val)
    rw [← rI_apply_jR, localChart_matrixRealisation, ← realEmbed_eq]
theorem sa_R {H : Type} [Group H] {j : RamanujanSelberg.GLFin n ℝ →* H} {F : H → ℂ} (h : RamanujanSelberg.SmoothAt j F) (g₀ : H) :
    RamanujanSelberg.SmoothAt (.id _) fun x => F (g₀ * j x) := fun g => by
  obtain ⟨Φ, a, b⟩ := h (g₀ * j g)
  exact ⟨Φ, a, fun x => by simp only [MonoidHom.id_apply, map_mul, ← mul_assoc, b]⟩
theorem columnDet_map_comm {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (L : V →ₗ[ℂ] W)
    (E : Fin n → Fin n → Module.End ℂ V) (E' : Fin n → Fin n → Module.End ℂ W) (h : ∀ a b v, L (E a b v) = E' a b (L v))
    (u : ℂ) (v : V) : L (RamanujanSelberg.capelliColumnDet E u v) = RamanujanSelberg.capelliColumnDet E' u (L v) := by
  simp only [RamanujanSelberg.capelliColumnDet, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_zsmul]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
  induction List.finRange n with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ← ih, LinearMap.add_apply, map_add, h]
    split_ifs <;> simp [Module.algebraMap_end_apply]
theorem capelli_rightTranslate {f : RamanujanSelberg.GLFin n ℝ → ℂ} (hf : SmoothG f) (κ : RamanujanSelberg.GLFin n ℝ) (u : ℂ) (g : RamanujanSelberg.GLFin n ℝ) :
    RamanujanSelberg.capelli (.id _) u (rt κ f) g = RamanujanSelberg.capelli (.id _) u f (g * κ) := by
  obtain ⟨W, E, θ, hW, hE, elementaryMatrixOperator_gl_relations, hc, hrt, hcomm⟩ := RamanujanSelberg.capCalc ℝ n
  let R : W →ₗ[ℂ] W := { toFun := fun v => ⟨rt κ v.1, hrt κ v.1 v.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let E' : Fin n → Fin n → Module.End ℂ W := fun a b => ∑ c, ∑ d, (θ (κ.val c a) * θ (κ⁻¹.val b d)) • E c d
  have hR : ∀ a b v, R (E a b v) = E' a b (R v) := fun a b v => Subtype.ext (by
    show rt κ (E a b v).1 = _
    rw [hE, hcomm κ a b v.1 v.2]
    have e0 : E' a b (R v) = ∑ c, ∑ d, (θ (κ.val c a) * θ (κ⁻¹.val b d)) • E c d (R v) := by
      simp only [E', LinearMap.sum_apply, LinearMap.smul_apply]
    rw [e0]
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, hE]
    rfl)
  let fW : W := ⟨f, (hW f).2 hf⟩
  have e1 := columnDet_map_comm R E E' hR u fW
  have e2 := (RamanujanSelberg.capAlg n (Module.End ℂ W) E u elementaryMatrixOperator_gl_relations).2 (GeneralLinearGroup.map θ κ)
  have e3 : (fun a b => ∑ c, ∑ d, ((GeneralLinearGroup.map θ κ).val c a * (GeneralLinearGroup.map θ κ)⁻¹.val b d) • E c d) = E' := by
    funext a b; simp [E', ← map_inv]
  rw [e3] at e2
  rw [e2] at e1
  have := congrArg (fun v : W => v.1 g) e1
  rw [hc] at this
  refine this.symm.trans ?_
  show rt κ (RamanujanSelberg.capelliColumnDet E u fW).1 g = _
  rw [hc]; rfl
end DedekindConjecture.WhittakerGaugeGlobal
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.WhittakerGaugeGlobal
open AutomorphicRepresentationsGL RankinSelbergTheory RankinSelbergTheory.A1 RankinSelbergTheory.S1
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def dw (w : RP K) (l : List (Fin n × Fin n)) (F : G K n → ℂ) : G K n → ℂ :=
  l.foldr (fun p f => dX (iX w (single p.1 p.2 1)) f) F
theorem sm_dw_of_sm (w : RP K) (l : List (Fin n × Fin n)) {F : G K n → ℂ} (hs : Sm F) : Sm (dw w l F) := by
  induction l with
  | nil => exact hs
  | cons p l ih => exact smooth_lieDerivative ih _
theorem exists_sem_dw_bound (w : RP K) (l : List (Fin n × Fin n)) (k : ℕ) :
    ∃ c : ℝ, ∀ (F : G K n → ℂ) (B : ℝ), Sm F → RightDerivativesBounded₂ (k + l.length) B F → RightDerivativesBounded₂ k (c * B) (dw w l F) := by
  induction l generalizing k with
  | nil => exact ⟨1, fun F B _ h => by simpa [dw] using h⟩
  | cons p l ih =>
    obtain ⟨c, hc⟩ := ih (k + 1)
    refine ⟨2 ^ k * ‖iX (K := K) w (single p.1 p.2 (1 : ℝ))‖ * c, fun F B hs h => ?_⟩
    have h' : RightDerivativesBounded₂ (k + 1 + l.length) B F := by
      rw [List.length_cons] at h
      rwa [show k + 1 + l.length = k + (l.length + 1) by omega]
    have := sem_dX_of_sem_succ (sm_dw_of_sm w l hs) (hc F B hs h') (iX w (single p.1 p.2 1))
    show RightDerivativesBounded₂ k _ (dX _ (dw w l F))
    rwa [mul_assoc (_ * _) c B]
theorem dW_translate_jR_eq_dw (w : RP K) (g₀ : G K n) {F : G K n → ℂ} (hs : Sm F) (l : List (Fin n × Fin n)) :
    dW l (fun h : RealGeneralLinearGroup n => F (g₀ * jR w h)) = fun h => dw w l F (g₀ * jR w h) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    show RamanujanSelberg.elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (dW l _) = _
    rw [ih, RamanujanSelberg.CapelliAlongHomomorphism.elementaryLieDerivative_comp_leftTranslate (jR w) g₀ (dw w l F) p.1 p.2, dE_jR_and_dX_of_smooth (sm_dw_of_sm w l hs)]
    rfl
theorem exists_bound_realEmbed_orthogonal (w : RP K) : ∃ D : ℝ, 1 ≤ D ∧ ∀ κ ∈ UnitaryMaximalCompact ℝ (Fin n),
    ‖rI (jR (K := K) (ι := Fin n) w κ).1⁻¹‖ * ‖rI (jR (K := K) (ι := Fin n) w κ).1‖ ≤ D := by
  have hc : Continuous fun κ : GL (Fin n) ℝ => ‖rI (jR (K := K) (ι := Fin n) w κ).1‖ :=
    (isEmbedding_rI.continuous.comp (continuous_fst.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w))).norm
  obtain ⟨C, hC⟩ := (AutomorphicRepresentationsGL.Loc.isCompact_unitaryMaximalCompact (𝕜 := ℝ) (ι := Fin n)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 1 (C * C), le_max_left _ _, fun κ hκ => le_max_of_le_right ?_⟩
  have a := hC κ hκ
  have b := hC κ⁻¹ (inv_mem hκ)
  simp only [Real.norm_eq_abs, abs_norm] at a b
  have e : (jR (K := K) (ι := Fin n) w κ).1⁻¹ = (jR (K := K) (ι := Fin n) w κ⁻¹).1 := by rw [map_inv]; rfl
  rw [e]
  exact mul_le_mul b a (norm_nonneg _) ((norm_nonneg _).trans b)
theorem realEmbed_mem_unipotent (w : RP K) {u : GL (Fin n) ℝ} (hu : SymplecticTransfer.UniT u) : IsArchimedeanUnitriangular (jR (K := K) (ι := Fin n) w u).1 := by
  refine ⟨fun v => ?_, fun v i j _ => ?_⟩
  · by_cases e : v = w
    · subst e; simpa [jR] using hu
    · intro i j _
      simp [jR, Pi.mulSingle_eq_of_ne e]
  · simp [jR]
theorem cb_apply_jR {w : RP K} (hw : DedekindConjecture.One w) (b : Bool) (u : GL (Fin n) ℝ) :
    cb b (jR (K := K) (ι := Fin n) w u).1 =
      Complex.exp ((((if b then 2 * Real.pi else -(2 * Real.pi)) * SymplecticTransfer.supA u.val : ℝ) : ℂ) * Complex.I) := by
  have := hw.2
  have e : genericUnipotentCharacter (jR (K := K) (ι := Fin n) w u).1 = Circle.exp (2 * Real.pi * SymplecticTransfer.supA u.val) := by
    simp only [genericUnipotentCharacter]
    congr 3
    rw [Finset.sum_eq_single w (fun v _ h => absurd (hw.1 v) h) (by simp), Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    simp [jR]
  cases b
  · simp only [cb, e, Circle.coe_exp, ← Complex.exp_conj]
    simp [map_ofNat]
  · simp only [cb, e, Circle.coe_exp]
    simp
end DedekindConjecture.WhittakerGaugeGlobal
open DedekindConjecture.WhittakerGaugeGlobal RankinSelbergTheory RankinSelbergTheory.A1 in
theorem DedekindConjecture.gaugeG (h : DedekindConjecture.GaugeL) : DedekindConjecture.GaugeG := by
  intro K _ _ n w φ lam b y hw hφ hI hl
  have hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter (χb K b) := RankinSelbergTheory.L2.ps_χb b
  obtain ⟨U, hU, hfix⟩ := hφ.lev
  have cl : Cl U φ := ⟨sb0 hφ, hfix⟩
  have sΨ : SmoothBoundedFamily (PartialWhittakerCoefficient (χb K b) 1 φ) := cl.sb.wk hχ 1
  have capΨ : ∀ u g, RamanujanSelberg.capelli (AutomorphicRepresentationsGL.jR w) u (PartialWhittakerCoefficient (χb K b) 1 φ) g = (lam.map (u + ·)).prod * PartialWhittakerCoefficient (χb K b) 1 φ g := fun u g => by
    rw [capelli_whittaker hU cl hχ w u 1 g]
    have : RamanujanSelberg.capelli (AutomorphicRepresentationsGL.jR w) u φ = (lam.map (u + ·)).prod • φ := funext fun x => hI.2.2 u x
    rw [this]
    simp only [PartialWhittakerCoefficient, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G K n, g₀ = (1, y) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : RealGeneralLinearGroup n → ℂ, A = fun h => PartialWhittakerCoefficient (χb K b) 1 φ (g₀ * AutomorphicRepresentationsGL.jR w h) := ⟨_, rfl⟩
  have hA : ∀ h, PartialWhittakerCoefficient (χb K b) 1 φ ((AutomorphicRepresentationsGL.jR w h).1, y) = A h := fun h => by
    rw [hAdef, hg₀]
    exact congrArg _ (Prod.ext (one_mul _).symm (mul_one y).symm)
  have saA : RamanujanSelberg.SmoothAt (.id _) A := hAdef ▸ sa_R (smoothAt_realEmbed sΨ.sm w) g₀
  have smA : AutomorphicRepresentationsGL.SmoothG A := by simpa using RamanujanSelberg.CapelliAlongHomomorphism.smooth_translate_of_smoothAt saA 1
  have eκ : ∀ κ : RealGeneralLinearGroup n, (fun g => A (g * κ)) = fun g => SymplecticTransfer.rt (AutomorphicRepresentationsGL.jR w κ) (PartialWhittakerCoefficient (χb K b) 1 φ) (g₀ * AutomorphicRepresentationsGL.jR w g) := fun κ =>
    funext fun g => by simp [hAdef, SymplecticTransfer.rt, mul_assoc]
  obtain ⟨D, hD1, hD⟩ := exists_bound_realEmbed_orthogonal (K := K) (n := n) w
  have key := h n (AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin n)) (fun κ g => A (g * κ.1)) (if b then 2 * Real.pi else -(2 * Real.pi)) lam
    (by cases b <;> simp [Real.pi_ne_zero]) hl ?_ ?_ ?_
  · intro ε hε N
    obtain ⟨C, hC⟩ := key ε hε N
    exact ⟨C, fun x k hk => (congrArg norm (hA _)).le.trans (hC ⟨k, hk⟩ x)⟩
  · intro κ
    refine ⟨hI.1, ?_, fun u g => ?_⟩
    · rw [eκ]
      exact sa_R (smoothAt_realEmbed (smoothFunction_rightTranslate sΨ.sm _) w) g₀
    · show RamanujanSelberg.capelli (.id _) u (SymplecticTransfer.rt κ.1 A) g = _
      rw [capelli_rightTranslate smA, hAdef, RamanujanSelberg.CapelliAlongHomomorphism.cap_R, capΨ]
  · intro κ u g hu
    have cm : g₀ * AutomorphicRepresentationsGL.jR w u = AutomorphicRepresentationsGL.jR w u * g₀ := by
      rw [hg₀]; exact Prod.ext (by simp [AutomorphicRepresentationsGL.jR]) (by simp [AutomorphicRepresentationsGL.jR])
    have e : g₀ * AutomorphicRepresentationsGL.jR w (u * g * κ.1) = (((AutomorphicRepresentationsGL.jR w u).1, 1) : G K n) * (g₀ * AutomorphicRepresentationsGL.jR w (g * κ.1)) := by
      rw [← realEmbed_eq, show u * g * κ.1 = u * (g * κ.1) by group, map_mul, ← mul_assoc, cm, mul_assoc]
    simp only [hAdef]
    rw [e, RankinSelbergTheory.LocalIntegrandEulerProduct.whittakerCoeff_archimedean_unipotent_mul b hφ (realEmbed_mem_unipotent w hu), cb_apply_jR hw]
  · intro l
    obtain ⟨c, hc⟩ := exists_sem_dw_bound w l 0
    obtain ⟨B, hB⟩ := sΨ.bd l.length
    refine ⟨c * (B * D ^ l.length), fun κ g => ?_⟩
    have hs := sem_rt_mul_pow sΨ.sm hB (AutomorphicRepresentationsGL.jR w κ.1) hD1 (hD κ.1 κ.2)
    show ‖dW l (fun g => A (g * κ.1)) g‖ ≤ _
    rw [eκ, dW_translate_jR_eq_dw w g₀ (smoothFunction_rightTranslate sΨ.sm _)]
    exact RightDerivativesBounded.norm (hc _ _ (smoothFunction_rightTranslate sΨ.sm _) (by simpa using hs)) _
end
end
