import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.InertPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.DifferentRanks
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.TwistChoiceAlgebra
open AdelicSymplecticBasics (Pl Fv toV)
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne)
theorem prod_fold {n : ℕ} (g : Fin n → Fin n → ℂ) :
    ∏ i, ∏ j, g i j = (∏ i, g i i) * ∏ i, ∏ j ∈ Finset.Ioi i, (g i j * g j i) := by
  have h1 : ∀ i, ∏ j, g i j = g i i * ((∏ j ∈ Finset.Ioi i, g i j) * ∏ j ∈ Finset.Iio i, g i j) := fun i => by
    have e : (Finset.univ : Finset (Fin n)) = insert i (Finset.Ioi i ∪ Finset.Iio i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio, true_iff]
      rcases lt_trichotomy j i with h | h | h <;> simp [h]
    have d : Disjoint (Finset.Ioi i) (Finset.Iio i) := Finset.disjoint_left.2 fun j a b =>
      lt_asymm (Finset.mem_Ioi.1 a) (Finset.mem_Iio.1 b)
    rw [e, Finset.prod_insert (by simp), Finset.prod_union d]
  have h2 : ∏ i, ∏ j ∈ Finset.Iio i, g i j = ∏ i, ∏ j ∈ Finset.Ioi i, g j i :=
    Finset.prod_comm' (by simp)
  simp only [h1, Finset.prod_mul_distrib, h2]
def rt (x : ℂ) : ℂ := x ^ (((2 : ℕ) : ℂ)⁻¹)
theorem complexSqrt_sq (x : ℂ) : rt x ^ 2 = x := Complex.cpow_nat_inv_pow x two_ne_zero
theorem norm_complexSqrt {x : ℂ} (h : ‖x‖ = 1) : ‖rt x‖ = 1 := by
  have : ‖rt x‖ ^ 2 = 1 := by rw [← norm_pow, complexSqrt_sq, h]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
theorem cq {Q s : ℝ} (hQ : 0 < Q) : (Q : ℂ) ^ (s : ℂ) = ((Q ^ s : ℝ) : ℂ) := by
  rw [Complex.ofReal_cpow hQ.le]
theorem e_split {Q : ℝ} (s : ℝ) (hQ : 0 < Q) :
    (Q : ℂ) ^ (-(s : ℂ)) * (Q : ℂ) ^ (-(s : ℂ)) / (Q : ℂ) = (Q : ℂ) ^ (-((1 + 2 * s : ℝ) : ℂ)) := by
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, cq hQ, cq hQ, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  rw [← Real.rpow_add hQ, ← Real.rpow_sub_one hQ.ne']
  congr 1
  ring
theorem sq_cpow_neg_mul_cpow_neg_half {Q : ℝ} (s : ℝ) (hQ : 0 < Q) :
    ((Q ^ 2 : ℝ) : ℂ) ^ (-(s : ℂ)) * ((Q ^ 2 : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = (Q : ℂ) ^ (-((1 + 2 * s : ℝ) : ℂ)) := by
  have h2 : (0 : ℝ) < Q ^ 2 := by positivity
  have e : (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [e, ← Complex.ofReal_neg, ← Complex.ofReal_neg, cq h2, cq h2, cq hQ, ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_add h2, ← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  ring
theorem sq_cpow_neg_mul_self_div {Q : ℝ} (s : ℝ) (hQ : 0 < Q) :
    ((Q ^ 2 : ℝ) : ℂ) ^ (-(s : ℂ)) * ((Q ^ 2 : ℝ) : ℂ) ^ (-(s : ℂ)) / ((Q ^ 2 : ℝ) : ℂ) =
      ((Q : ℂ) ^ (-((1 + 2 * s : ℝ) : ℂ))) ^ 2 := by
  have h2 : (0 : ℝ) < Q ^ 2 := by positivity
  rw [e_split s h2, ← Complex.ofReal_neg, cq h2, cq hQ, ← Complex.ofReal_pow]
  congr 1
  rw [← Real.rpow_natCast Q 2, ← Real.rpow_mul hQ.le, ← Real.rpow_natCast (Q ^ (-(1 + 2 * s))) 2, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  ring
theorem tprod_tr {A W : Type} (val : A → W) (hv : Function.Injective val) (T : Finset A) (T' : Finset W)
    (f : A → ℂ) (g : W → ℂ) (hs : ∀ v ∉ T', ∃ a, a ∉ T ∧ val a = v)
    (e : ∀ a, a ∉ T → val a ∉ T' → f a = g (val a)) (hg : Multipliable fun v : {v // v ∉ T'} => g v.1) :
    ∏' a : {a // a ∉ T}, f a.1 = (∏' v : {v // v ∉ T'}, g v.1) *
      ∏ a ∈ T'.preimage (fun a : {a // a ∉ T} => val a.1) (fun _ _ _ _ h => Subtype.ext (hv h)), f a.1 := by
  set F := T'.preimage (fun a : {a // a ∉ T} => val a.1) (fun _ _ _ _ h => Subtype.ext (hv h))
  have mF : ∀ a, a ∈ F ↔ val a.1 ∈ T' := fun a => Finset.mem_preimage
  let E : {a // a ∉ F} → {v // v ∉ T'} := fun b => ⟨val b.1.1, fun h => b.2 ((mF _).2 h)⟩
  have bE : Function.Bijective E := by
    refine ⟨fun a b h => Subtype.ext (Subtype.ext (hv (congrArg Subtype.val h))), fun v => ?_⟩
    obtain ⟨a, ha, e⟩ := hs v.1 v.2
    exact ⟨⟨⟨a, ha⟩, fun h => v.2 (e ▸ (mF _).1 h)⟩, Subtype.ext e⟩
  have h1 : HasProd (fun b : {a // a ∉ F} => f b.1.1) (∏' v : {v // v ∉ T'}, g v.1) := by
    have := ((Equiv.ofBijective E bE).hasProd_iff (f := fun v : {v // v ∉ T'} => g v.1)).2 hg.hasProd
    convert this using 2 with b
    exact e _ b.1.2 (E b).2
  exact (UnitaryConverseTheorem.N.B.hasProd_of_compl F (x := fun a : {a // a ∉ T} => f a.1) h1).tprod_eq
theorem multipliable_inv_prod_one_sub {W D : Type} [Fintype D] (q : W → ℝ) (a : W → D → ℂ) {s : ℝ} (hs : 1 < s) (hq : ∀ v, 2 ≤ q v)
    (ha : ∀ v i, ‖a v i‖ ≤ q v ^ (-s)) (hsum : Summable fun v => q v ^ (-s)) :
    Multipliable fun v => (∏ i, (1 - a v i))⁻¹ := by
  simp only [← Finset.prod_inv_distrib]
  refine multipliable_prod fun i _ => ?_
  have h2 : ∀ v, q v ^ (-s) ≤ 1 / 2 := fun v => by
    have q1 : 1 ≤ q v := by linarith [hq v]
    calc q v ^ (-s) ≤ q v ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le q1 (by linarith)
      _ = (q v)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le two_pos (hq v)
  exact (SymplecticTransfer.AbstractUnfolding.hasProd_inv (hsum.mul_left 2) (fun v => (UnitaryConverseTheorem.UnitaryConverseAssembly.fac_near (ha v i) (h2 v)).2)
    fun v => inv_ne_zero (UnitaryConverseTheorem.UnitaryConverseAssembly.fac_near (ha v i) (h2 v)).1).1
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem fac_le {x : ℂ} (h : ‖x‖ ≤ 1) : ‖1 - x‖ ≤ 2 := by
  have := norm_sub_le (1 : ℂ) x
  rw [norm_one] at this
  linarith
theorem prod_le2 {ι : Type} (s : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ s, ‖f i‖ ≤ 2) : ‖∏ i ∈ s, f i‖ ≤ 2 ^ s.card := by
  rw [norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) h
theorem iAs_bd {v : V E} {y : Ov v → Fin n → ℂ} (hy : ∀ w i, ‖y w i‖ ≤ 1) : ‖invAsaiLValueAtOne y‖ ≤ 2 ^ (n * n + n) := by
  have q1 : 1 ≤ residueCardAbove v := UnitaryConverseTheorem.UnitaryConverseAssembly.one_le_residueCardAbove v
  have q0 : 0 < residueCardAbove v := by linarith
  have yy : ∀ w w' i j, ‖y w i * y w' j / (residueCardAbove v : ℂ)‖ ≤ 1 := fun w w' i j => by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg q0.le, div_le_one q0]
    nlinarith [hy w i, hy w' j, norm_nonneg (y w i), norm_nonneg (y w' j)]
  have y1 : ∀ w i, ‖y w i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)‖ ≤ 1 := fun w i => by
    have e : ‖(residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]
      refine Real.rpow_le_one_of_one_le_of_nonpos q1 ?_
      norm_num
    rw [norm_mul]
    nlinarith [hy w i, norm_nonneg (y w i), norm_nonneg ((residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ))]
  have nest : ∀ (t : Fin n → Finset (Fin n)) (x : Fin n → Fin n → ℂ), (∀ i j, ‖x i j‖ ≤ 1) →
      ‖∏ i, ∏ j ∈ t i, (1 - x i j)‖ ≤ 2 ^ (n * n) := fun t x hx => by
    rw [norm_prod]
    calc ∏ i, ‖∏ j ∈ t i, (1 - x i j)‖ ≤ ∏ i : Fin n, (2 : ℝ) ^ n := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          fun i _ => (prod_le2 _ _ fun j _ => fac_le (hx i j)).trans (pow_le_pow_right₀ one_le_two
            ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)))
      _ = 2 ^ (n * n) := by simp [pow_mul]
  by_cases hv : Split v
  · simp only [invAsaiLValueAtOne, if_pos hv]
    exact (nest (fun _ => Finset.univ) _ fun i j => yy _ _ i j).trans
      (pow_le_pow_right₀ one_le_two (by omega))
  · simp only [invAsaiLValueAtOne, if_neg hv]
    rw [norm_mul, pow_add, mul_comm]
    refine mul_le_mul (nest _ _ fun i j => yy _ _ i j) ?_ (norm_nonneg _) (by positivity)
    refine (prod_le2 _ _ fun i _ => fac_le (y1 _ i)).trans_eq ?_
    simp
end UnitaryConverseTheorem.TwistChoiceAlgebra
end
end
section
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.TwistChoiceAlgebra
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
open UnitaryConverseTheorem.N
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc RealSubfieldPlacesOutside ZZ ofIsobaricDatum)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)}
  {φ : AutomorphicTensorProduct.Datum S n 0} {c : ∀ v : SymplecticTransfer.Pf k S, Fin n → Chr (ptV k v.1)}
theorem characterDatum_apply (hφ : IsUnitaryCharacterDatum φ c) (w : SymplecticTransfer.Pf k S) (a : Fin n) (g : GL ((φ.fam w).β.B ((φ.fam w).β.blk a)) (AdelicSymplecticBasics.Fv k w.1))
    (u : (AdelicSymplecticBasics.Fv k w.1)ˣ) (e : g.val.det = u.val) (y) :
    ((φ.fam w).δ ((φ.fam w).β.blk a)).π g y = (c w a u : ℂ) • y := by
  have dg : GeneralLinearGroup.det g = u := Units.ext (by rw [GeneralLinearGroup.val_det_apply]; exact e)
  subst dg
  exact (hφ w).2.2 a g y
theorem sat_eq (hφ : IsUnitaryCharacterDatum φ c) {w : SymplecticTransfer.Pf k S} {x} (h : (φ.fam w).IsSat x) (a : Fin n) :
    x ((φ.fam w).β.blk a) = (c w a (SymplecticTransfer.unif w.1) : ℂ) := by
  have inj := (hφ w).2.1
  have card : Fintype.card ((φ.fam w).β.B ((φ.fam w).β.blk a)) = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨a, rfl⟩, fun y => Subtype.ext (inj y.2)⟩
  let u : (AdelicSymplecticBasics.Fv k w.1)ˣ := SymplecticTransfer.unif w.1
  let g : GL ((φ.fam w).β.B ((φ.fam w).β.blk a)) (AdelicSymplecticBasics.Fv k w.1) :=
    ⟨diagonal fun _ => u.val, diagonal fun _ => (u⁻¹).val, by simp, by simp⟩
  have hd : g.val.det = u.val := by
    show (diagonal fun _ => u.val).det = _
    rw [det_diagonal, Finset.prod_const, Finset.card_univ, card, pow_one]
  have e1 := h _ g hd
  have : Nontrivial ((φ.fam w).δ ((φ.fam w).β.blk a)).V := ((φ.fam w).δ _).irr.1
  obtain ⟨y, hy⟩ := exists_ne (0 : ((φ.fam w).δ ((φ.fam w).β.blk a)).V)
  have e3 := characterDatum_apply hφ w a g u hd y
  rw [e1] at e3
  have e4 : x ((φ.fam w).β.blk a) • y = (c w a u : ℂ) • y := e3
  exact smul_left_injective ℂ hy e4
theorem unr_of (hφ : IsUnitaryCharacterDatum φ c) (w : SymplecticTransfer.Pf k S) (h : ∀ a (x : (AdelicSymplecticBasics.Fv k w.1)ˣ), ‖x.val‖ = 1 → c w a x = 1) :
    (φ.fam w).Unr := by
  refine ⟨(hφ w).2.1, fun i g hg => ?_⟩
  obtain ⟨a, rfl⟩ := (φ.fam w).β.surj i
  refine LinearMap.ext fun y => ?_
  have d : ‖(GeneralLinearGroup.det g).val‖ = 1 := by
    rw [GeneralLinearGroup.val_det_apply]; exact SymplecticTransfer.norm_det_integralGLSubgroup hg
  refine (characterDatum_apply hφ w a g (GeneralLinearGroup.det g) (by rw [GeneralLinearGroup.val_det_apply]) y).trans ?_
  rw [h a _ d, Units.val_one, one_smul]
  rfl
def sv (φ : AutomorphicTensorProduct.Datum S n 0) (c : ∀ v : SymplecticTransfer.Pf k S, Fin n → Chr (ptV k v.1)) (w : SymplecticTransfer.Pf k S)
    (i : Fin (φ.fam w).β.r) : ℂ := (c w ((φ.fam w).β.surj i).choose (SymplecticTransfer.unif w.1) : ℂ)
theorem sv_blk_eq_character_unif (hφ : IsUnitaryCharacterDatum φ c) (w : SymplecticTransfer.Pf k S) (a : Fin n) :
    sv φ c w ((φ.fam w).β.blk a) = (c w a (SymplecticTransfer.unif w.1) : ℂ) := by
  unfold sv
  rw [(hφ w).2.1 ((φ.fam w).β.surj ((φ.fam w).β.blk a)).choose_spec]
theorem sat_of (hφ : IsUnitaryCharacterDatum φ c) (w : SymplecticTransfer.Pf k S) : (φ.fam w).IsSat (sv φ c w) := fun i g hg => by
  obtain ⟨a, rfl⟩ := (φ.fam w).β.surj i
  refine LinearMap.ext fun y => ?_
  refine (characterDatum_apply hφ w a g _ hg y).trans ?_
  rw [sv_blk_eq_character_unif hφ]
  rfl
theorem yV_shift_eq_character_mul_cpow (hφ : IsUnitaryCharacterDatum φ c) {v : RealSubfieldPlacesOutside S} {x : ZZ ((ofIsobaricDatum φ).F v)} (hx : UnitaryLift.IsSat ((ofIsobaricDatum φ).F v) x) (s : ℂ) (w : Ov v.1)
    (a : Fin n) : yV ((ofIsobaricDatum φ).F v) x (fun j => (ofIsobaricDatum φ).Z v j + s) w a =
      (c (v.pf w) a (SymplecticTransfer.unif w.1) : ℂ) * (residueCardAbove v.1 : ℂ) ^ (-s) := by
  have h1 := sat_eq hφ (w := v.pf w) (hx w) a
  have h0 : φ.z (v.pf w) = 0 := (hφ _).1
  show zc x w ((φ.fam (v.pf w)).β.blk a) * (SymplecticTransfer.qv w.1 : ℂ) ^ (-(φ.z (v.pf w) ((φ.fam (v.pf w)).β.blk a) + s)) = _
  rw [h0, UnitaryConverseTheorem.UnitaryConverseAssembly.qv_eq_qE_of_over, Pi.zero_apply, zero_add]
  exact congrArg (· * _) h1
theorem yV_eq_character_unif (hφ : IsUnitaryCharacterDatum φ c) {v : RealSubfieldPlacesOutside S} {x : ZZ ((ofIsobaricDatum φ).F v)} (hx : UnitaryLift.IsSat ((ofIsobaricDatum φ).F v) x) (w : Ov v.1)
    (a : Fin n) : yV ((ofIsobaricDatum φ).F v) x ((ofIsobaricDatum φ).Z v) w a = (c (v.pf w) a (SymplecticTransfer.unif w.1) : ℂ) := by
  have := yV_shift_eq_character_mul_cpow hφ hx 0 w a
  simpa using this
def satakeVectorAt (φ : AutomorphicTensorProduct.Datum S n 0) (c : ∀ v : SymplecticTransfer.Pf k S, Fin n → Chr (ptV k v.1)) (v : RealSubfieldPlacesOutside S) : ZZ ((ofIsobaricDatum φ).F v) :=
  fun j => sv φ c (v.pf j.1) j.2
theorem isSatake_satakeVectorAt (hφ : IsUnitaryCharacterDatum φ c) (v : RealSubfieldPlacesOutside S) : UnitaryLift.IsSat ((ofIsobaricDatum φ).F v) (satakeVectorAt φ c v) := fun w => sat_of hφ (v.pf w)
theorem unramified_ofIsobaricDatum (hφ : IsUnitaryCharacterDatum φ c) (v : RealSubfieldPlacesOutside S) (h : ∀ (w : Ov v.1) a (x : (AdelicSymplecticBasics.Fv k w.1)ˣ), ‖x.val‖ = 1 → c (v.pf w) a x = 1) :
    UnitaryLift.IsUnramifiedFamily ((ofIsobaricDatum φ).F v) := fun w => unr_of hφ (v.pf w) (h w)
theorem sat_norm (hφ : IsUnitaryCharacterDatum φ c) (hu : ∀ v i x, ‖(c v i x : ℂ)‖ = 1) {v : RealSubfieldPlacesOutside S} {x : ZZ ((ofIsobaricDatum φ).F v)}
    (hx : UnitaryLift.IsSat ((ofIsobaricDatum φ).F v) x) (j) : ‖x j‖ = 1 := by
  obtain ⟨w, i⟩ := j
  obtain ⟨a, rfl⟩ := (φ.fam (v.pf w)).β.surj i
  have := sat_eq hφ (w := v.pf w) (hx w) a
  exact (congrArg (fun t : ℂ => ‖t‖) this).trans (hu _ _ _)
end UnitaryConverseTheorem.TwistChoiceAlgebra
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.TwistChoiceAlgebra
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
open UnitaryConverseTheorem.N
open UnitaryLift (V Ov cO cP chosenPlaceAbove₂ Split residueCardAbove invAsaiLValueAtOne yV zc RealSubfieldPlacesOutside ZZ ofIsobaricDatum)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} {S : Finset (AutomorphicTensorProduct.Pl k)}
def al (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ) (w : AutomorphicTensorProduct.Pl k) (i : Fin n) : ℂ :=
  if h : w ∉ S then (nu (ptV k w) (ζ ⟨w, h⟩ i) (SymplecticTransfer.unif w) : ℂ) else 1
theorem norm_unramifiedParameter_eq_one {ζ : SymplecticTransfer.Pf k S → Fin n → ℂ} (hζ : ∀ v i, (ζ v i).re = 0) (w : AutomorphicTensorProduct.Pl k) (i : Fin n) : ‖al ζ w i‖ = 1 := by
  by_cases h : w ∉ S
  · have e := QuadraticCharacterInduction.nu_unif (x := ptV k w) (ζ ⟨w, h⟩ i)
    have e0 : al ζ w i = (nu (ptV k w) (ζ ⟨w, h⟩ i) (SymplecticTransfer.unif w) : ℂ) := dif_pos h
    rw [e0]
    refine (congrArg (fun t : ℂ => ‖t‖) e).trans ?_
    show ‖((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-ζ ⟨w, h⟩ i)‖ = 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]
    simp [hζ]
  · have e0 : al ζ w i = 1 := dif_neg h
    rw [e0, norm_one]
theorem cz_pow_unif (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ) (ξ : Hecke k) (r : ℕ) (u : SymplecticTransfer.Pf k S) (i : Fin n) :
    (cz (ξ.pow r) ζ u i (SymplecticTransfer.unif u.1) : ℂ) = al ζ u.1 i * (lch ξ u.1 (SymplecticTransfer.unif u.1) : ℂ) ^ r := by
  have e : al ζ u.1 i = (nu (ptV k u.1) (ζ u i) (SymplecticTransfer.unif u.1) : ℂ) := dif_pos u.2
  have gen : ∀ x : (ptV k u.1).Kˣ, ((cz (ξ.pow r) ζ u i x : ℂˣ) : ℂ) = (nu (ptV k u.1) (ζ u i) x : ℂ) * (lch ξ u.1 x : ℂ) ^ r := fun x => by
    rw [cz, MonoidHom.mul_apply, Units.val_mul, localCharacter_npow, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  rw [e]
  exact gen _
def yy (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ) (v : V k) (p : Fin n × Fin n) : ℂ :=
  if Split v then al ζ (chosenPlaceAbove₂ v).1 p.1 * al ζ (cO (chosenPlaceAbove₂ v)).1 p.2
  else if p.1 = p.2 then al ζ (chosenPlaceAbove₂ v).1 p.1
  else if p.1 < p.2 then rt (al ζ (chosenPlaceAbove₂ v).1 p.1 * al ζ (chosenPlaceAbove₂ v).1 p.2)
  else -rt (al ζ (chosenPlaceAbove₂ v).1 p.2 * al ζ (chosenPlaceAbove₂ v).1 p.1)
theorem norm_yy_eq_one {ζ : SymplecticTransfer.Pf k S → Fin n → ℂ} (hζ : ∀ v i, (ζ v i).re = 0) (v : V k) (p : Fin n × Fin n) : ‖yy ζ v p‖ = 1 := by
  unfold yy
  split_ifs
  · rw [norm_mul, norm_unramifiedParameter_eq_one hζ, norm_unramifiedParameter_eq_one hζ, one_mul]
  · exact norm_unramifiedParameter_eq_one hζ _ _
  · exact norm_complexSqrt (by rw [norm_mul, norm_unramifiedParameter_eq_one hζ, norm_unramifiedParameter_eq_one hζ, one_mul])
  · rw [norm_neg]; exact norm_complexSqrt (by rw [norm_mul, norm_unramifiedParameter_eq_one hζ, norm_unramifiedParameter_eq_one hζ, one_mul])
theorem prod_placesAbove_of_split {v : V k} (hv : Split v) (f : Ov v → ℂ) : ∏ w, f w = f (chosenPlaceAbove₂ v) * f (cO (chosenPlaceAbove₂ v)) := by
  have ne : chosenPlaceAbove₂ v ≠ cO (chosenPlaceAbove₂ v) := fun h => hv (chosenPlaceAbove₂ v) (congrArg Subtype.val h).symm
  have e : (Finset.univ : Finset (Ov v)) = {chosenPlaceAbove₂ v, cO (chosenPlaceAbove₂ v)} := by
    refine (Finset.eq_univ_iff_forall.2 fun w => ?_).symm
    have h : w.1 ∈ ({(chosenPlaceAbove₂ v).1, cP (chosenPlaceAbove₂ v).1} : Finset _) := UnitaryConverseTheorem.UnitaryConverseAssembly.mem_orb (chosenPlaceAbove₂ v) ▸ w.2
    rcases Finset.mem_insert.1 h with h | h
    · exact Finset.mem_insert.2 (.inl (Subtype.ext h))
    · exact Finset.mem_insert.2 (.inr (Finset.mem_singleton.2 (Subtype.ext (Finset.mem_singleton.1 h))))
  rw [e, Finset.prod_pair ne]
theorem prod_placesAbove_of_not_split {v : V k} (hv : ¬ Split v) (f : Ov v → ℂ) : ∏ w, f w = f (chosenPlaceAbove₂ v) := by
  refine Fintype.prod_eq_single _ fun w hw => absurd (Subtype.ext ?_) hw
  have h : w.1 ∈ ({(chosenPlaceAbove₂ v).1, cP (chosenPlaceAbove₂ v).1} : Finset _) := UnitaryConverseTheorem.UnitaryConverseAssembly.mem_orb (chosenPlaceAbove₂ v) ▸ w.2
  rcases Finset.mem_insert.1 h with h | h
  · exact h
  · rw [Finset.mem_singleton.1 h, UnitaryConverseTheorem.UnitaryConverseAssembly.conj_chosenPlaceAbove_of_not_split hv]
theorem residueCardAbove_pos (v : V k) : 0 < residueCardAbove v := by linarith [UnitaryConverseTheorem.UnitaryConverseAssembly.one_le_residueCardAbove v]
theorem iAs_eq (ζ : SymplecticTransfer.Pf k S → Fin n → ℂ) {v : V k} (C : Ov v → Fin n → ℂ) (L : Ov v → ℂ) (r : ℕ) (zz : ℂ)
    (hC : ∀ w i, C w i = al ζ w.1 i * L w ^ r) (hz : ∏ w, L w = zz ^ 2) (s : ℝ) :
    invAsaiLValueAtOne (fun w i => C w i * (residueCardAbove v : ℂ) ^ (-(s : ℂ))) =
      ∏ p : Fin n × Fin n, (1 - zz ^ (2 * r) * yy ζ v p * (qF v : ℂ) ^ (-((1 + 2 * s : ℝ) : ℂ))) := by
  have q0 := residueCardAbove_pos v
  rw [Fintype.prod_prod_type]
  by_cases hv : Split v
  · have hF : qF v = residueCardAbove v := if_pos hv
    have e := e_split s q0
    rw [prod_placesAbove_of_split hv] at hz
    have hZ : zz ^ (2 * r) = L (chosenPlaceAbove₂ v) ^ r * L (cO (chosenPlaceAbove₂ v)) ^ r := by rw [pow_mul, ← hz, mul_pow]
    simp only [invAsaiLValueAtOne, if_pos hv, hF]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [yy, if_pos hv, hC, hZ]
    rw [← e]
    ring
  · have hF : qF v = √(residueCardAbove v) := if_neg hv
    have Q0 : 0 < qF v := by rw [hF]; exact Real.sqrt_pos.2 q0
    have hq : residueCardAbove v = qF v ^ 2 := by rw [hF, Real.sq_sqrt q0.le]
    have e1 := sq_cpow_neg_mul_cpow_neg_half s Q0
    have e2 := sq_cpow_neg_mul_self_div s Q0
    rw [← hq] at e1 e2
    rw [prod_placesAbove_of_not_split hv] at hz
    have hZ : zz ^ (2 * r) = L (chosenPlaceAbove₂ v) ^ r := by rw [pow_mul, ← hz]
    set t := (qF v : ℂ) ^ (-((1 + 2 * s : ℝ) : ℂ))
    rw [prod_fold]
    simp only [invAsaiLValueAtOne, if_neg hv]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [yy, if_neg hv, if_true, hC, hZ]
      rw [← e1]
      ring
    · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
      have hij : i < j := Finset.mem_Ioi.1 hj
      have hb := complexSqrt_sq (al ζ (chosenPlaceAbove₂ v).1 i * al ζ (chosenPlaceAbove₂ v).1 j)
      simp only [yy, if_neg hv, if_neg hij.ne, if_neg hij.ne', if_pos hij, if_neg (lt_asymm hij), hC, hZ]
      linear_combination (-(al ζ (chosenPlaceAbove₂ v).1 i * al ζ (chosenPlaceAbove₂ v).1 j * (L (chosenPlaceAbove₂ v) ^ r) ^ 2)) * e2 + ((L (chosenPlaceAbove₂ v) ^ r) ^ 2 * t ^ 2) * hb
end UnitaryConverseTheorem.TwistChoiceAlgebra
end
end
