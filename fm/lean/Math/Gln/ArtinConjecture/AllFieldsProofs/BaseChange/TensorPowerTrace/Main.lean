import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.TensorDefs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.TensorHomotopy
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.ExtraDegeneracy
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.CyclicShiftTrace
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.ScalarExtension
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.FieldSplitting
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.HomotopyInvariance
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.DoldKanTraces
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TensorPowerTrace.GammaHomotopy

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory AlgebraicTopology Opposite Simplicial ArtinAllFields.Tr
open scoped TensorProduct


section DK
variable {W : Type} [CommRing W]

abbrev doldKanModuleEquiv : SimplicialObject (ModuleCat.{0} W) ≌ ChainComplex (ModuleCat.{0} W) ℕ :=
  CategoryTheory.Abelian.DoldKan.equivalence

def doldKanMap (M : SimplicialObject (ModuleCat.{0} W)) {P : ChainComplex (ModuleCat.{0} W) ℕ}
    (φ : doldKanModuleEquiv.functor.obj M ⟶ P) : M ⟶ doldKanModuleEquiv.inverse.obj P :=
  doldKanModuleEquiv.unit.app M ≫ doldKanModuleEquiv.inverse.map φ

theorem doldKanMap_N (M : SimplicialObject (ModuleCat.{0} W)) {P : ChainComplex (ModuleCat.{0} W) ℕ}
    (φ : doldKanModuleEquiv.functor.obj M ⟶ P) : doldKanModuleEquiv.functor.map (doldKanMap M φ) ≫ doldKanModuleEquiv.counit.app P = φ := by
  have h1 : doldKanModuleEquiv.functor.map (doldKanModuleEquiv.inverse.map φ) ≫ doldKanModuleEquiv.counit.app P = doldKanModuleEquiv.counit.app (doldKanModuleEquiv.functor.obj M) ≫ φ :=
    doldKanModuleEquiv.counit.naturality φ
  have h2 := doldKanModuleEquiv.functor_unit_comp M
  rw [doldKanMap, Functor.map_comp, Category.assoc, h1, ← Category.assoc, h2, Category.id_comp]

theorem doldKanMap_naturality (M : SimplicialObject (ModuleCat.{0} W)) {P : ChainComplex (ModuleCat.{0} W) ℕ}
    (φ : doldKanModuleEquiv.functor.obj M ⟶ P) (f : M ⟶ M) :
    f ≫ doldKanMap M φ = doldKanModuleEquiv.unit.app M ≫ doldKanModuleEquiv.inverse.map (doldKanModuleEquiv.functor.map f ≫ φ) := by
  have h : f ≫ doldKanModuleEquiv.unit.app M = doldKanModuleEquiv.unit.app M ≫ doldKanModuleEquiv.inverse.map (doldKanModuleEquiv.functor.map f) := doldKanModuleEquiv.unit.naturality f
  rw [doldKanMap, ← Category.assoc, h, Category.assoc, Functor.map_comp]

theorem doldKanMap_comp (M : SimplicialObject (ModuleCat.{0} W)) {P P' : ChainComplex (ModuleCat.{0} W) ℕ}
    (φ : doldKanModuleEquiv.functor.obj M ⟶ P) (g : P ⟶ P') :
    doldKanMap M φ ≫ doldKanModuleEquiv.inverse.map g = doldKanModuleEquiv.unit.app M ≫ doldKanModuleEquiv.inverse.map (φ ≫ g) := by
  rw [doldKanMap, Category.assoc, Functor.map_comp]

theorem cohIso_incl (X : SimplicialObject (ModuleCat.{0} W)) : CohIso (inclusionOfMooreComplexMap X) :=
  cohIso_of_homotopy_inverse _ _
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)).homotopyHomInvId
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)).homotopyInvHomId

abbrev ιN (X : SimplicialObject (ModuleCat.{0} W)) : doldKanModuleEquiv.functor.obj X ⟶ (alternatingFaceMapComplex _).obj X :=
  inclusionOfMooreComplexMap X

theorem ιN_naturality {X Y : SimplicialObject (ModuleCat.{0} W)} (f : X ⟶ Y) :
    doldKanModuleEquiv.functor.map f ≫ ιN Y = ιN X ≫ (alternatingFaceMapComplex _).map f :=
  (inclusionOfMooreComplex (ModuleCat.{0} W)).naturality f

theorem cohIso_doldKanMap (M : SimplicialObject (ModuleCat.{0} W)) {P : ChainComplex (ModuleCat.{0} W) ℕ}
    (u : (alternatingFaceMapComplex _).obj M ⟶ P) (hu : CohIso u) :
    CohIso ((alternatingFaceMapComplex _).map (doldKanMap M (ιN M ≫ u))) := by
  set v := doldKanMap M (ιN M ≫ u)
  have hN : doldKanModuleEquiv.functor.map v = (ιN M ≫ u) ≫ inv (doldKanModuleEquiv.counit.app P) := by
    rw [← doldKanMap_N M (ιN M ≫ u), Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hι := ιN_naturality v
  let π : (alternatingFaceMapComplex _).obj M ⟶ doldKanModuleEquiv.functor.obj M := DoldKan.PInftyToNormalizedMooreComplex M
  have hπ : Homotopy (π ≫ ιN M) (𝟙 _) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := M)).homotopyInvHomId
  have h1 : CohIso ((π ≫ ιN M) ≫ (u ≫ inv (doldKanModuleEquiv.counit.app P) ≫ ιN _)) :=
    cohIso_comp (cohIso_of_homotopy hπ.symm (cohIso_of_isIso _))
      (cohIso_comp hu (cohIso_comp (cohIso_of_isIso _) (cohIso_incl _)))
  have h2 : (π ≫ ιN M) ≫ (u ≫ inv (doldKanModuleEquiv.counit.app P) ≫ ιN _) =
      (π ≫ ιN M) ≫ (alternatingFaceMapComplex _).map v := by
    rw [Category.assoc, Category.assoc, ← hι, hN]
    simp only [Category.assoc]
  rw [h2] at h1
  exact cohIso_of_homotopy ((hπ.compRight _).trans (Homotopy.ofEq (Category.id_comp _))) h1

end DK


instance extAdd {W k : Type} [CommRing W] [CommRing k] (ρ : W →+* k) : (ModuleCat.extendScalars.{0,0,0} ρ).Additive where
  map_add {X Y f g} := by
    ext x
    simp [ModuleCat.extendScalars, ModuleCat.ExtendScalars.map']
    rfl

def hCongr {C : Type*} [Category C] {X Y : SimplicialObject C} {f g f' g' : X ⟶ Y} (H : SimplicialObject.Homotopy f g)
    (hf : f = f') (hg : g = g') : SimplicialObject.Homotopy f' g' := hf ▸ hg ▸ H

section Field
variable {k : Type} [Field k]

theorem quasiIso_N_of_quasiIso {X Y : SimplicialObject (ModuleCat.{0} k)} (w : X ⟶ Y)
    [QuasiIso ((alternatingFaceMapComplex _).map w)] : QuasiIso (doldKanModuleEquiv.functor.map w) := by
  have e1 : QuasiIso (ιN X) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)).quasiIso_hom
  have e2 : QuasiIso (ιN Y) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := Y)).quasiIso_hom
  have h3 : QuasiIso (ιN X ≫ (alternatingFaceMapComplex _).map w) := quasiIso_comp _ _
  rw [← ιN_naturality] at h3
  exact (quasiIso_iff_comp_right _ _).1 h3

theorem simplicialHomotopyEquiv_of_quasiIso {X Y : SimplicialObject (ModuleCat.{0} k)} (w : X ⟶ Y)
    [QuasiIso ((alternatingFaceMapComplex _).map w)] :
    ∃ w' : Y ⟶ X, Nonempty (SimplicialObject.Homotopy (w ≫ w') (𝟙 X)) ∧
      Nonempty (SimplicialObject.Homotopy (w' ≫ w) (𝟙 Y)) := by
  have := quasiIso_N_of_quasiIso w
  obtain ⟨b, ⟨h₁⟩, ⟨h₂⟩⟩ := exists_homotopy_inverse_of_quasiIso (doldKanModuleEquiv.functor.map w)
  refine ⟨doldKanModuleEquiv.unit.app Y ≫ doldKanModuleEquiv.inverse.map b ≫ doldKanModuleEquiv.unitInv.app X, ⟨?_⟩, ⟨?_⟩⟩
  · have H : SimplicialObject.Homotopy (doldKanModuleEquiv.inverse.map (doldKanModuleEquiv.functor.map w ≫ b)) (doldKanModuleEquiv.inverse.map (𝟙 _)) :=
      gammaHomotopy h₁
    refine hCongr ((H.precomp (doldKanModuleEquiv.unit.app X)).postcomp (doldKanModuleEquiv.unitInv.app X)) ?_ ?_
    · have hn : w ≫ doldKanModuleEquiv.unit.app Y = doldKanModuleEquiv.unit.app X ≫ doldKanModuleEquiv.inverse.map (doldKanModuleEquiv.functor.map w) := doldKanModuleEquiv.unit.naturality w
      rw [Functor.map_comp, ← Category.assoc w, hn]
      simp only [Category.assoc]
    · simp
  · have H : SimplicialObject.Homotopy (doldKanModuleEquiv.inverse.map (b ≫ doldKanModuleEquiv.functor.map w)) (doldKanModuleEquiv.inverse.map (𝟙 _)) :=
      gammaHomotopy h₂
    refine hCongr ((H.precomp (doldKanModuleEquiv.unit.app Y)).postcomp (doldKanModuleEquiv.unitInv.app Y)) ?_ ?_
    · have hn : doldKanModuleEquiv.unitInv.app X ≫ w = doldKanModuleEquiv.inverse.map (doldKanModuleEquiv.functor.map w) ≫ doldKanModuleEquiv.unitInv.app Y :=
        (doldKanModuleEquiv.unitInv.naturality w).symm
      rw [Functor.map_comp]
      simp only [Category.assoc, hn]
    · simp

end Field

def tensChainHomotopy {R : Type} [CommRing R] {n : ℕ} {X Y : Fin n → SimplicialObject (ModuleCat.{0} R)}
    (f g : ∀ i, X i ⟶ Y i) (H : ∀ i, SimplicialObject.Homotopy (f i) (g i)) :
    Homotopy ((alternatingFaceMapComplex _).map (tensMap f)) ((alternatingFaceMapComplex _).map (tensMap g)) := by
  let mix : ℕ → ∀ i, X i ⟶ Y i := fun j i => if (i : ℕ) < j then g i else f i
  have step : ∀ j, Homotopy ((alternatingFaceMapComplex _).map (tensMap (mix j)))
      ((alternatingFaceMapComplex _).map (tensMap (mix (j + 1)))) := by
    intro j
    by_cases hj : j < n
    · refine SimplicialObject.Homotopy.toChainHomotopy
        (tensHomotopy (mix j) (mix (j + 1)) ⟨j, hj⟩ ?_ ?_)
      · intro i hi
        have : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
        simp only [mix]
        by_cases h1 : (i : ℕ) < j
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
      · simp only [mix, lt_irrefl, if_false, lt_add_one, if_true]
        exact H ⟨j, hj⟩
    · refine Homotopy.ofEq ?_
      congr 2
      funext i
      simp only [mix]
      rw [if_pos (by omega), if_pos (by omega)]
  have chain : ∀ j, Homotopy ((alternatingFaceMapComplex _).map (tensMap (mix 0)))
      ((alternatingFaceMapComplex _).map (tensMap (mix j))) := by
    intro j
    induction j with
    | zero => exact Homotopy.refl _
    | succ j ih => exact ih.trans (step j)
  have h0 : mix 0 = f := by funext i; simp [mix]
  have hn : mix n = g := by funext i; simp [mix, i.isLt]
  exact (Homotopy.ofEq (by rw [h0])).trans ((chain n).trans (Homotopy.ofEq (by rw [hn])))


section Tensor
variable {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [IsAdicComplete (IsLocalRing.maximalIdeal W) W]

abbrev residueFieldReduction₂ : SimplicialObject (ModuleCat.{0} W) ⥤ SimplicialObject (ModuleCat.{0} (IsLocalRing.ResidueField W)) :=
  (SimplicialObject.whiskering _ _).obj (ModuleCat.extendScalars.{0, 0, 0} (IsLocalRing.residue W))

omit [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
theorem residue_surjective' : Function.Surjective (IsLocalRing.residue W) :=
  Ideal.Quotient.mk_surjective

omit [IsAdicComplete (IsLocalRing.maximalIdeal W) W] in
theorem red_quasiIso_iff {X Y : SimplicialObject (ModuleCat.{0} W)} (v : X ⟶ Y) :
    QuasiIso ((red (IsLocalRing.residue W)).map ((alternatingFaceMapComplex _).map v)) ↔
      QuasiIso ((alternatingFaceMapComplex _).map (residueFieldReduction₂.map v)) := by
  have h := map_alternatingFaceMapComplex (C := ModuleCat.{0} W) (ModuleCat.extendScalars.{0, 0, 0} (IsLocalRing.residue W))
  have e := Functor.congr_hom h v
  simp only [Functor.comp_map] at e
  rw [e, quasiIso_iff_comp_left, quasiIso_iff_comp_right]

instance freeAlt (X : SimplicialObject (ModuleCat.{0} W)) [∀ m, Module.Free W (X.obj m)] (i : ℕ) :
    Module.Free W (((alternatingFaceMapComplex _).obj X).X i) :=
  inferInstanceAs (Module.Free W (X.obj (op ⦋i⦌)))

instance freeTens {n : ℕ} (X : Fin n → SimplicialObject (ModuleCat.{0} W)) [∀ i m, Module.Free W ((X i).obj m)]
    (m : SimplexCategoryᵒᵖ) : Module.Free W ((tens X).obj m) :=
  inferInstanceAs (Module.Free W (⨂[W] i, (X i).obj m))

theorem cohIso_tensMap {n : ℕ} {M Q : SimplicialObject (ModuleCat.{0} W)} [∀ m, Module.Free W (M.obj m)]
    [∀ m, Module.Free W (Q.obj m)] (v : M ⟶ Q) (hv : CohIso ((alternatingFaceMapComplex _).map v)) :
    CohIso ((alternatingFaceMapComplex _).map (tensMap (fun _ : Fin n => v))) := by
  have hr := residue_surjective' (W := W)
  have q1 : QuasiIso ((alternatingFaceMapComplex _).map (residueFieldReduction₂.map v)) :=
    (red_quasiIso_iff v).1 ((cohIso_iff hr _).1 hv)
  obtain ⟨w', ⟨H₁⟩, ⟨H₂⟩⟩ := simplicialHomotopyEquiv_of_quasiIso (residueFieldReduction₂.map v)
  have c1 := tensChainHomotopy (n := n) (fun _ => residueFieldReduction₂.map v ≫ w') (fun _ => 𝟙 _) (fun _ => H₁)
  have c2 := tensChainHomotopy (n := n) (fun _ => w' ≫ residueFieldReduction₂.map v) (fun _ => 𝟙 _) (fun _ => H₂)
  rw [← tensMap_comp, tensMap_id, Functor.map_comp, CategoryTheory.Functor.map_id] at c1 c2
  have q2 := quasiIso_of_homotopy_inverse _ _ c1 c2
  have e : residueFieldReduction₂.map (tensMap (fun _ : Fin n => v)) =
      (redTensIso (IsLocalRing.residue W) (fun _ : Fin n => M)).hom ≫ tensMap (fun _ => residueFieldReduction₂.map v) ≫
        (redTensIso (IsLocalRing.residue W) (fun _ : Fin n => Q)).inv := by
    rw [← Category.assoc, ← redTensIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have q3 : QuasiIso ((alternatingFaceMapComplex _).map (residueFieldReduction₂.map (tensMap (fun _ : Fin n => v)))) := by
    rw [e, Functor.map_comp, Functor.map_comp, quasiIso_iff_comp_left, quasiIso_iff_comp_right]
    exact q2
  exact (cohIso_iff hr _).2 ((red_quasiIso_iff _).2 q3)

end Tensor


section Alg

theorem binom_inv {A : Type*} [CommRing A] {x y : ℕ → A}
    (h : ∀ m, ∑ k ∈ Finset.range (m + 1), (m.choose k : A) * x k = ∑ k ∈ Finset.range (m + 1), (m.choose k : A) * y k) :
    x = y := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, one_mul] at hm
    have : ∑ k ∈ Finset.range m, (m.choose k : A) * x k = ∑ k ∈ Finset.range m, (m.choose k : A) * y k :=
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.1 hk)]
    rw [this] at hm
    exact add_left_cancel hm

noncomputable def binomPoly (j : ℕ) : Polynomial ℚ := Polynomial.C ((j.factorial : ℚ)⁻¹) * descPochhammer ℚ j

theorem binomPoly_eval (j m : ℕ) : (binomPoly j).eval (m : ℚ) = (m.choose j : ℚ) := by
  rw [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  field_simp

theorem binomPoly_natDegree (j : ℕ) : (binomPoly j).natDegree ≤ j := by
  rw [binomPoly]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [descPochhammer_natDegree]

theorem binom_power_vanish (a t : ℕ → ℕ) (d r : ℕ) (ha : ∀ j, d ≤ j → a j = 0)
    (h : ∀ m, ∑ j ∈ Finset.range (m + 1), m.choose j * t j = (∑ j ∈ Finset.range (m + 1), m.choose j * a j) ^ (r + 1))
    (j : ℕ) (hj : (r + 1) * d ≤ j) (hd : 0 < d) : t j = 0 := by
  let p : Polynomial ℚ := ∑ i ∈ Finset.range d, (a i : ℚ) • binomPoly i
  have hp : ∀ m : ℕ, p.eval (m : ℚ) = ((∑ i ∈ Finset.range (m + 1), m.choose i * a i : ℕ) : ℚ) := by
    intro m
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_smul, binomPoly_eval, smul_eq_mul]
    push_cast
    have key : ∀ n, ∑ i ∈ Finset.range n, (a i : ℚ) * (m.choose i : ℚ) =
        ∑ i ∈ Finset.range n, (m.choose i : ℚ) * (a i : ℚ) := fun n =>
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [key]
    have e1 : ∀ n, d ≤ n → ∑ i ∈ Finset.range n, (m.choose i : ℚ) * (a i : ℚ) =
        ∑ i ∈ Finset.range d, (m.choose i : ℚ) * (a i : ℚ) := by
      intro n hn
      rw [← Finset.sum_range_add_sum_Ico _ hn]
      rw [Finset.sum_eq_zero (s := Finset.Ico d n), add_zero]
      intro i hi
      rw [ha i (Finset.mem_Ico.1 hi).1]
      simp
    have e2 : ∀ n, m + 1 ≤ n → ∑ i ∈ Finset.range n, (m.choose i : ℚ) * (a i : ℚ) =
        ∑ i ∈ Finset.range (m + 1), (m.choose i : ℚ) * (a i : ℚ) := by
      intro n hn
      rw [← Finset.sum_range_add_sum_Ico _ hn]
      rw [Finset.sum_eq_zero (s := Finset.Ico (m + 1) n), add_zero]
      intro i hi
      rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Ico.1 hi).1; omega)]
      simp
    rw [← e1 (max d (m + 1)) (le_max_left _ _), e2 _ (le_max_right _ _)]
  let P : Polynomial ℚ := p ^ (r + 1)
  have hdeg : P.natDegree < j := by
    have h1 : p.natDegree ≤ d - 1 := by
      refine (Polynomial.natDegree_sum_le_of_forall_le _ _ ?_)
      intro i hi
      refine (Polynomial.natDegree_smul_le _ _).trans ((binomPoly_natDegree i).trans ?_)
      have := Finset.mem_range.1 hi
      omega
    have h2 : P.natDegree ≤ (r + 1) * (d - 1) := (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ h1)
    have h3 : (r + 1) * (d - 1) < (r + 1) * d := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  let f : ℚ → ℚ := fun x => P.eval x
  have newton : ∀ m : ℕ, f m = ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * ((fwdDiff 1)^[k] f 0) := by
    intro m
    have := shift_eq_sum_fwdDiff_iter (1 : ℚ) f m 0
    simp only [zero_add, nsmul_eq_mul, mul_one] at this
    rw [this]
  have ht : (fun k => (t k : ℚ)) = fun k => (fwdDiff 1)^[k] f 0 := by
    apply binom_inv
    intro m
    rw [← newton m]
    have := congrArg (fun n : ℕ => (n : ℚ)) (h m)
    simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow] at this
    rw [this]
    simp only [f, P, Polynomial.eval_pow]
    rw [hp m]
    push_cast
    rfl
  have hz : (fwdDiff 1)^[j] f = 0 := Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg
  have := congrFun ht j
  simp only [hz, Pi.zero_apply] at this
  exact_mod_cast this

end Alg


section Lef
variable {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]

instance freeN (X : SimplicialObject (ModuleCat.{0} W)) [∀ n, Module.Free W (X.obj n)]
    [∀ n, Module.Finite W (X.obj n)] (j : ℕ) : Module.Free W ((doldKanModuleEquiv.functor.obj X).X j) :=
  normalized_free X j

instance finiteN (X : SimplicialObject (ModuleCat.{0} W)) [∀ n, Module.Free W (X.obj n)]
    [∀ n, Module.Finite W (X.obj n)] (j : ℕ) : Module.Finite W ((doldKanModuleEquiv.functor.obj X).X j) :=
  normalized_finite X j

theorem finiteFree_N (X : SimplicialObject (ModuleCat.{0} W)) [∀ n, Module.Free W (X.obj n)]
    [∀ n, Module.Finite W (X.obj n)] (hb : ∃ d, ∀ j, d ≤ j → Subsingleton ((doldKanModuleEquiv.functor.obj X).X j)) :
    FiniteFree (doldKanModuleEquiv.functor.obj X) where
  free j := normalized_free X j
  finite j := normalized_finite X j
  bounded := hb

theorem lefschetz_eq_finsum_trace_doldKan (X : SimplicialObject (ModuleCat.{0} W)) [∀ n, Module.Free W (X.obj n)]
    [∀ n, Module.Finite W (X.obj n)] (hb : ∃ d, ∀ j, d ≤ j → Subsingleton ((doldKanModuleEquiv.functor.obj X).X j)) (Φ : X ⟶ X) :
    lefschetzNumber ((alternatingFaceMapComplex _).map Φ) =
      ∑ᶠ j : ℕ, (-1) ^ j * LinearMap.trace W _ ((doldKanModuleEquiv.functor.map Φ).f j).hom := by
  rw [← (finiteFree_N X hb).lefschetzNumber_eq_alternating_trace]
  exact (CohIso.lefschetzNumber_eq_of_homotopy (cohIso_incl X) (Homotopy.ofEq (ιN_naturality Φ))).symm

theorem finiteCoh_of_bounded (X : SimplicialObject (ModuleCat.{0} W)) [∀ n, Module.Free W (X.obj n)]
    [∀ n, Module.Finite W (X.obj n)] (hb : ∃ d, ∀ j, d ≤ j → Subsingleton ((doldKanModuleEquiv.functor.obj X).X j)) :
    FiniteCoh ((alternatingFaceMapComplex _).obj X) :=
  (CohIso.finiteCoh (cohIso_incl X)).1 (finiteFree_N X hb).finiteCoh

theorem N_trace_eq {X Y : SimplicialObject (ModuleCat.{0} W)} [∀ n, Module.Free W (X.obj n)]
    [∀ n, Module.Finite W (X.obj n)] [∀ n, Module.Free W (Y.obj n)] [∀ n, Module.Finite W (Y.obj n)]
    (Φ : X ⟶ X) (Ψ : Y ⟶ Y)
    (h : ∀ m : ℕ, LinearMap.trace W _ (Φ.app (op ⦋m⦌)).hom = LinearMap.trace W _ (Ψ.app (op ⦋m⦌)).hom) (j : ℕ) :
    LinearMap.trace W _ ((doldKanModuleEquiv.functor.map Φ).f j).hom = LinearMap.trace W _ ((doldKanModuleEquiv.functor.map Ψ).f j).hom := by
  have := binom_inv (x := fun j => LinearMap.trace W _ ((doldKanModuleEquiv.functor.map Φ).f j).hom)
    (y := fun j => LinearMap.trace W _ ((doldKanModuleEquiv.functor.map Ψ).f j).hom) (fun m => by
      have h1 := trace_app_eq_sum X Φ m
      have h2 := trace_app_eq_sum Y Ψ m
      rw [h m] at h1
      exact h1.symm.trans h2)
  exact congrFun this j

theorem finrank_eq_zero_subsingleton {V : Type} [AddCommGroup V] [Module W V] [Module.Free W V] [Module.Finite W V]
    (h : Module.finrank W V = 0) : Subsingleton V := by
  rw [Module.finrank_zero_iff] at h
  exact h

variable [CharZero W]

theorem rank_formula (X : SimplicialObject (ModuleCat.{0} W)) [∀ n, Module.Free W (X.obj n)]
    [∀ n, Module.Finite W (X.obj n)] (m : ℕ) :
    Module.finrank W (X.obj (op ⦋m⦌)) =
      ∑ j ∈ Finset.range (m + 1), m.choose j * Module.finrank W ((doldKanModuleEquiv.functor.obj X).X j) := by
  have h := trace_app_eq_sum X (𝟙 X) m
  have := fun j => normalized_free X j
  have := fun j => normalized_finite X j
  simp only [NatTrans.id_app, ModuleCat.hom_id, LinearMap.trace_id, CategoryTheory.Functor.map_id,
    HomologicalComplex.id_f] at h
  exact_mod_cast h

theorem bounded_tens (Q : SimplicialObject (ModuleCat.{0} W)) [∀ n, Module.Free W (Q.obj n)]
    [∀ n, Module.Finite W (Q.obj n)] (r : ℕ) (hb : ∃ d, ∀ j, d ≤ j → Subsingleton ((doldKanModuleEquiv.functor.obj Q).X j)) :
    ∃ d, ∀ j, d ≤ j → Subsingleton ((doldKanModuleEquiv.functor.obj (tens (fun _ : Fin (r + 1) => Q))).X j) := by
  obtain ⟨d₀, hd₀⟩ := hb
  set d := d₀ + 1
  refine ⟨(r + 1) * d, fun j hj => ?_⟩
  refine finrank_eq_zero_subsingleton (W := W) ?_
  refine binom_power_vanish (fun j => Module.finrank W ((doldKanModuleEquiv.functor.obj Q).X j))
    (fun j => Module.finrank W ((doldKanModuleEquiv.functor.obj (tens (fun _ : Fin (r + 1) => Q))).X j)) d r ?_ ?_ j hj (by omega)
  · intro j hj
    have := hd₀ j (by omega)
    exact Module.finrank_zero_of_subsingleton
  · intro m
    rw [← rank_formula, ← rank_formula]
    exact finrank_piTensorProduct_const (V := Q.obj (op ⦋m⦌)) r

end Lef


section Final
open IsLocalRing

def tensIsoOf {W : Type} [CommRing W] {M N : SimplicialObject (ModuleCat.{0} W)} {r : ℕ}
    (e : ∀ m, (⨂[W] _ : Fin (r + 1), M.obj m) ≃ₗ[W] N.obj m)
    (he : ∀ m m' (φ : m ⟶ m') (x : Fin (r + 1) → M.obj m), N.map φ (e m (⨂ₜ[W] i, x i)) = e m' (⨂ₜ[W] i, M.map φ (x i))) :
    tens (fun _ : Fin (r + 1) => M) ≅ N :=
  NatIso.ofComponents (fun m => (e m).toModuleIso) (fun {m m'} φ => by
    apply tens_hom_ext
    intro x
    change (e m') (((tens (fun _ : Fin (r + 1) => M)).map φ).hom (⨂ₜ[W] i, x i)) = N.map φ (e m (⨂ₜ[W] i, x i))
    rw [tens_map_tprod, he])

theorem finiteCoh_and_lefschetz_shift_eq {W : Type} [CommRing W] [IsDomain W] [CharZero W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    {M N : SimplicialObject (ModuleCat.{0} W)} [∀ m, Module.Free W (M.obj m)] (hM : FiniteCoh ((alternatingFaceMapComplex _).obj M))
    {r : ℕ} (e : ∀ m, (⨂[W] _ : Fin (r + 1), M.obj m) ≃ₗ[W] N.obj m)
    (he : ∀ m m' (φ : m ⟶ m') (x : Fin (r + 1) → M.obj m), N.map φ (e m (⨂ₜ[W] i, x i)) = e m' (⨂ₜ[W] i, M.map φ (x i)))
    (f : M ⟶ M) (F : N ⟶ N) (hF : ∀ m (x : Fin (r + 1) → M.obj m),
      F.app m (e m (⨂ₜ[W] i, x i)) = e m (⨂ₜ[W] i, if i = Fin.last r then f.app m (x 0) else x (i + 1))) :
    FiniteCoh ((alternatingFaceMapComplex _).obj N) ∧
      lefschetzNumber ((alternatingFaceMapComplex _).map F) = lefschetzNumber ((alternatingFaceMapComplex _).map f) := by
  obtain ⟨P, u, hPf, hu, hg⟩ := hM.exists_model
  obtain ⟨g, ⟨hgh⟩⟩ := hg ((alternatingFaceMapComplex _).map f)
  have := hPf.free
  have := hPf.finite
  set Q := doldKanModuleEquiv.inverse.obj P with hQ
  set v : M ⟶ Q := doldKanMap M (ιN M ≫ u) with hv_def
  have hQfree : ∀ m, Module.Free W (Q.obj m) := fun m => by
    induction m using Opposite.rec with | op m => exact gamma_free (K := P) m.len
  have hQfin : ∀ m, Module.Finite W (Q.obj m) := fun m => by
    induction m using Opposite.rec with | op m => exact gamma_finite (K := P) m.len
  have hv : CohIso ((alternatingFaceMapComplex _).map v) := cohIso_doldKanMap M u hu
  have H3 : SimplicialObject.Homotopy (f ≫ v) (v ≫ doldKanModuleEquiv.inverse.map g) := by
    have c : Homotopy (doldKanModuleEquiv.functor.map f ≫ (ιN M ≫ u)) ((ιN M ≫ u) ≫ g) := by
      rw [← Category.assoc, ιN_naturality, Category.assoc]
      exact (hgh.compLeft (ιN M)).trans (Homotopy.ofEq (Category.assoc _ _ _).symm)
    have H : SimplicialObject.Homotopy (doldKanModuleEquiv.inverse.map (doldKanModuleEquiv.functor.map f ≫ (ιN M ≫ u)))
        (doldKanModuleEquiv.inverse.map ((ιN M ≫ u) ≫ g)) := gammaHomotopy c
    exact hCongr (H.precomp (doldKanModuleEquiv.unit.app M)) (doldKanMap_naturality M _ f).symm (doldKanMap_comp M _ g).symm
  have hbQ : ∃ d, ∀ j, d ≤ j → Subsingleton ((doldKanModuleEquiv.functor.obj Q).X j) := by
    obtain ⟨d, hd⟩ := hPf.bounded
    refine ⟨d, fun j hj => ?_⟩
    exact (((HomologicalComplex.eval _ _ j).mapIso (doldKanModuleEquiv.counitIso.app P) :
      (doldKanModuleEquiv.functor.obj Q).X j ≅ P.X j).toLinearEquiv).subsingleton_congr.2 (hd j hj)
  have hbT := bounded_tens Q r hbQ
  set eN := tensIsoOf e he
  set T := tens (fun _ : Fin (r + 1) => Q)
  set G : T ⟶ T := tensShift r Q ≫ tensMap (Function.update (fun _ => 𝟙 Q) (Fin.last r) (doldKanModuleEquiv.inverse.map g))
  set V : N ⟶ T := eN.inv ≫ tensMap (fun _ => v)
  have hFdec : F = eN.inv ≫ tensShift r M ≫ tensMap (Function.update (fun _ => 𝟙 M) (Fin.last r) f) ≫ eN.hom := by
    refine (Iso.eq_inv_comp eN).2 ?_
    apply tens_ext
    intro m x
    change F.app m (e m (⨂ₜ[W] i, x i)) = (e m) (((tensMap (Function.update (fun _ => 𝟙 M) (Fin.last r) f)).app m).hom
      (((tensShift r M).app m).hom (⨂ₜ[W] i, x i)))
    rw [hF, tensShift_app_tprod, tensMap_app_tprod]
    congr 2
    funext i
    by_cases hi : i = Fin.last r
    · subst hi
      simp only [Function.update_self, if_true]
      rw [show (Fin.last r + 1 : Fin (r + 1)) = 0 from Fin.last_add_one r]
    · simp [hi]
  have hHom : Homotopy ((alternatingFaceMapComplex _).map F ≫ (alternatingFaceMapComplex _).map V)
      ((alternatingFaceMapComplex _).map V ≫ (alternatingFaceMapComplex _).map G) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    have e1 : F ≫ V = eN.inv ≫ tensShift r M ≫
        tensMap (fun i => Function.update (fun _ => 𝟙 M) (Fin.last r) f i ≫ v) := by
      rw [hFdec]
      simp only [V, Category.assoc, Iso.hom_inv_id_assoc, tensMap_comp]
    have e2 : V ≫ G = eN.inv ≫ tensShift r M ≫
        tensMap (fun i => v ≫ Function.update (fun _ => 𝟙 Q) (Fin.last r) (doldKanModuleEquiv.inverse.map g) i) := by
      simp only [V, G, Category.assoc]
      rw [← Category.assoc (tensMap _) (tensShift r Q), ← tensShift_naturality, Category.assoc, tensMap_comp]
    rw [e1, e2]
    let a : ∀ i : Fin (r + 1), M ⟶ Q := fun i => Function.update (fun _ => 𝟙 M) (Fin.last r) f i ≫ v
    let b : ∀ i : Fin (r + 1), M ⟶ Q := fun i => v ≫ Function.update (fun _ => 𝟙 Q) (Fin.last r) (doldKanModuleEquiv.inverse.map g) i
    have hab : ∀ i, i ≠ Fin.last r → a i = b i := by
      intro i hi
      simp [a, b, hi]
    have Hl : SimplicialObject.Homotopy (a (Fin.last r)) (b (Fin.last r)) :=
      hCongr H3 (by simp [a]) (by simp [b])
    exact SimplicialObject.Homotopy.toChainHomotopy
      (hCongr ((tensHomotopy a b (Fin.last r) hab Hl).precomp (eN.inv ≫ tensShift r M))
        (Category.assoc _ _ _) (Category.assoc _ _ _))
  have hV : CohIso ((alternatingFaceMapComplex _).map V) := by
    rw [Functor.map_comp]
    exact cohIso_comp (cohIso_of_isIso _) (cohIso_tensMap v hv)
  have hT : FiniteCoh ((alternatingFaceMapComplex _).obj T) := finiteCoh_of_bounded T hbT
  refine ⟨(CohIso.finiteCoh hV).2 hT, ?_⟩
  rw [CohIso.lefschetzNumber_eq_of_homotopy hV hHom, CohIso.lefschetzNumber_eq_of_homotopy hv (SimplicialObject.Homotopy.toChainHomotopy H3 |> fun h =>
      (Homotopy.ofEq (Functor.map_comp _ _ _).symm).trans (h.trans (Homotopy.ofEq (Functor.map_comp _ _ _)))),
    lefschetz_eq_finsum_trace_doldKan T hbT, lefschetz_eq_finsum_trace_doldKan Q hbQ]
  refine finsum_congr fun j => ?_
  congr 1
  refine N_trace_eq G (doldKanModuleEquiv.inverse.map g) (fun m => ?_) j
  refine trace_shift r _ _ (fun x => ?_)
  change ((tensMap _).app _).hom (((tensShift r Q).app _).hom (⨂ₜ[W] i, x i)) = _
  rw [tensShift_app_tprod, tensMap_app_tprod]
  congr 1
  funext i
  by_cases hi : i = Fin.last r
  · subst hi
    simp [Fin.last_add_one]
  · simp [hi]

end Final

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
