import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Gln.Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
section
open Complex
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open DirichletSeriesPositivity
def yv (x : ℤ × ℂ) : ℂ := x.2 + (x.1.natAbs : ℂ) / 2
def gR (X : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (X.map fun x => RankinSelbergTheory.iC x.1 (s + x.2) / RankinSelbergTheory.iC x.1 (1 - s - x.2)).prod
theorem hO_inv (a b t : ℂ) (ha : a ≠ 0) : HasOrd (fun s => (Gammaℂ (a * s + b))⁻¹) t (pole (a * t + b)) := by
  simpa using HasOrd.aff (f := fun s => (Gammaℂ s)⁻¹) ha (hasOrd_GammaC (a * t + b)).inv
theorem hasOrd_invGammaComplex_add (l : ℤ) (z t : ℂ) : HasOrd (fun s => RankinSelbergTheory.iC l (s + z)) t (pole (t + yv (l, z))) := by
  have e : (fun s => RankinSelbergTheory.iC l (s + z)) = fun s => (Gammaℂ (1 * s + yv (l, z)))⁻¹ := funext fun s => by
    simp only [RankinSelbergTheory.iC, yv, one_mul]; ring_nf
  rw [e]; simpa using hO_inv 1 (yv (l, z)) t one_ne_zero
theorem hasOrd_invGammaComplex_one_sub (l : ℤ) (z t : ℂ) : HasOrd (fun s => RankinSelbergTheory.iC l (1 - s - z)) t
    (pole (1 - t - z + (l.natAbs : ℂ) / 2)) := by
  have e : (fun s => RankinSelbergTheory.iC l (1 - s - z)) = fun s => (Gammaℂ ((-1) * s + (1 - z + (l.natAbs : ℂ) / 2)))⁻¹ :=
    funext fun s => by simp only [RankinSelbergTheory.iC]; ring_nf
  rw [e]
  have := hO_inv (-1) (1 - z + (l.natAbs : ℂ) / 2) t (by norm_num)
  convert this using 2; ring
theorem hasOrd_gammaQuotient (X : Multiset (ℤ × ℂ)) (t : ℂ) : HasOrd (gR X) t
    (X.map fun x => pole (t + yv x) - pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)).sum :=
  HasOrd.prod X (fun x s => RankinSelbergTheory.iC x.1 (s + x.2) / RankinSelbergTheory.iC x.1 (1 - s - x.2)) _ t fun x =>
    (hasOrd_invGammaComplex_add x.1 x.2 t).div (hasOrd_invGammaComplex_one_sub x.1 x.2 t)
def P (X : Multiset (ℤ × ℂ)) (t : ℂ) : ℤ := (X.map fun x => pole (t + yv x)).sum
theorem ord_eq_P {X : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) {t : ℂ} (ht : t.re < 1 / 2) :
    (X.map fun x => pole (t + yv x) - pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)).sum = P X t := by
  unfold P
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x hx => ?_)
  have b := abs_lt.1 (hX x hx)
  have : pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2) = 0 := pole_of_pos (by
    simp; linarith [(Nat.cast_nonneg x.1.natAbs : (0 : ℝ) ≤ x.1.natAbs), abs_nonneg (x.1 : ℝ)])
  rw [this, sub_zero]
theorem P_eq_zero {X : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) {t : ℂ} (ht : 1 / 2 ≤ t.re) :
    P X t = 0 := by
  unfold P
  refine Multiset.sum_eq_zero fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  have b := abs_lt.1 (hX x hx)
  exact pole_of_pos (by simp [yv]; linarith [(Nat.cast_nonneg x.1.natAbs : (0 : ℝ) ≤ x.1.natAbs), abs_nonneg (x.1 : ℝ)])
theorem sum_ite_count (M : Multiset ℂ) (t : ℂ) :
    (M.map fun y => if t + y = 0 then (1 : ℤ) else 0).sum = M.count (-t) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.count_cons]
    by_cases h : t + a = 0
    · rw [if_pos h, if_pos (by linear_combination -h)]; push_cast; ring
    · rw [if_neg h, if_neg (fun e => h (by rw [← e]; ring))]; simp
theorem P_succ (X : Multiset (ℤ × ℂ)) (t : ℂ) : P X t = P X (t + 1) + (X.map yv).count (-t) := by
  rw [← sum_ite_count, Multiset.map_map]
  unfold P
  rw [← Multiset.sum_map_add]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp]
  rw [pole_succ (t + yv x)]; ring_nf
theorem core {X Y : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) (hY : ∀ x ∈ Y, |x.2.re| < 1 / 2)
    {C : ℂ} (hC : C ≠ 0) (e : MeromorphicEq (gR X) fun s => C * gR Y s) : X.map yv = Y.map yv := by
  have hP : ∀ t, P X t = P Y t := fun t => by
    by_cases ht : t.re < 1 / 2
    · have o1 := (hasOrd_gammaQuotient X t).2
      have o2 := ((hasOrd_zero (f := fun _ => C) analyticAt_const hC).mul (hasOrd_gammaQuotient Y t)).2
      rw [e.order t] at o1
      rw [o1, zero_add] at o2
      have := WithTop.coe_injective o2
      rwa [ord_eq_P hX ht, ord_eq_P hY ht] at this
    · rw [P_eq_zero hX (not_lt.1 ht), P_eq_zero hY (not_lt.1 ht)]
  ext y
  have a := P_succ X (-y)
  have b := P_succ Y (-y)
  rw [neg_neg, hP, hP] at a
  rw [neg_neg] at b
  have : ((X.map yv).count y : ℤ) = (Y.map yv).count y := by linarith
  exact_mod_cast this
end BaseChangeAndInduction.Ar
end
end
section
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL
variable {ι : Type} [Fintype ι]
def sh (a : ι → ℤ) (X : ι → Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) :=
  ∑ i, (X i).map fun x => (x.1 + 2 * a i, x.2)
theorem gammaShift_add_two_mul₂ (x : ℤ × ℂ) (c : ℕ) (h : x.1.natAbs ≤ 2 * c) :
    yv (x.1 + 2 * (c : ℤ), x.2) = x.2 + (x.1 : ℂ) / 2 + c := by
  have : 0 ≤ x.1 + 2 * (c : ℤ) := by omega
  have e : (((x.1 + 2 * (c : ℤ)).natAbs : ℕ) : ℂ) = ((x.1 + 2 * (c : ℤ) : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg this]
  simp only [yv, e]; push_cast; ring
theorem gammaShift_sub_two_mul₂ (x : ℤ × ℂ) (c : ℕ) (h : x.1.natAbs ≤ 2 * c) :
    yv (x.1 + 2 * (-(c : ℤ)), x.2) = x.2 - (x.1 : ℂ) / 2 + c := by
  have : x.1 + 2 * (-(c : ℤ)) ≤ 0 := by omega
  have e : (((x.1 + 2 * (-(c : ℤ))).natAbs : ℕ) : ℂ) = ((-(x.1 + 2 * (-(c : ℤ))) : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos this]
  simp only [yv, e]; push_cast; ring
theorem filt (F : ι → Multiset ℂ) (c : ι → ℝ) (R : ℝ) (hF : ∀ i, ∀ y ∈ F i, |y.re - c i| < R)
    (hc : ∀ i j, i ≠ j → 2 * R ≤ |c i - c j|) (i : ι) :
    (∑ j, F j).filter (fun y => |y.re - c i| < R) = F i := by
  ext y
  rw [Multiset.count_filter, Multiset.count_sum']
  split_ifs with h
  · rw [Finset.sum_eq_single i (fun j _ hj => Multiset.count_eq_zero.2 fun hy => by
      have := hF j y hy
      have := hc i j (Ne.symm hj)
      have := abs_sub_le (c i) y.re (c j)
      rw [abs_sub_comm] at h
      linarith) (by simp)]
  · exact (Multiset.count_eq_zero.2 fun hy => h (hF i y hy)).symm
theorem map_add_inj {M N : Multiset ℂ} (c : ℂ) (h : M.map (· + c) = N.map (· + c)) : M = N := by
  have := congrArg (Multiset.map (· - c)) h
  simpa [Multiset.map_map, Function.comp] using this
def gammaWeightBound (X Y : ι → Multiset (ℤ × ℂ)) : ℕ := ∑ i, ((X i + Y i).map fun x => x.1.natAbs).sum
theorem natAbs_weight_le_bound {X Y : ι → Multiset (ℤ × ℂ)} {i x} (h : x ∈ X i ∨ x ∈ Y i) : x.1.natAbs ≤ gammaWeightBound X Y := by
  have h1 : x.1.natAbs ≤ ((X i + Y i).map fun x => x.1.natAbs).sum :=
    Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun x : ℤ × ℂ => x.1.natAbs) (Multiset.mem_add.2 h))
  exact h1.trans (Finset.single_le_sum (f := fun i => ((X i + Y i).map fun x => x.1.natAbs).sum)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

theorem map_sh {a : ι → ℤ} {c : ι → ℝ} {f : ℤ × ℂ → ℂ} (Z : ι → Multiset (ℤ × ℂ))
    (hZ : ∀ j, ∀ x ∈ Z j, yv (x.1 + 2 * a j, x.2) = f x + c j) :
    (sh a Z).map yv = ∑ j, (Z j).map fun x => f x + (c j : ℂ) := by
  simp only [sh]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map]
  exact Multiset.map_congr rfl fun x hx => hZ j x hx
theorem helper {X Y : ι → Multiset (ℤ × ℂ)} (a : ι → ℤ) (c : ι → ℝ) (f : ℤ × ℂ → ℂ) (R : ℝ)
    (hyv : ∀ j x, x ∈ X j ∨ x ∈ Y j → yv (x.1 + 2 * a j, x.2) = f x + c j)
    (hR : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(f x).re| < R) (hc : ∀ i j, i ≠ j → 2 * R ≤ |c i - c j|)
    (H : (sh a X).map yv = (sh a Y).map yv) (i : ι) : (X i).map f = (Y i).map f := by
  rw [map_sh X fun j x hx => hyv j x (.inl hx), map_sh Y fun j x hx => hyv j x (.inr hx)] at H
  have w : ∀ Z : ι → Multiset (ℤ × ℂ), (∀ j x, x ∈ Z j → x ∈ X j ∨ x ∈ Y j) →
      ∀ j, ∀ y ∈ (Z j).map (fun x => f x + (c j : ℂ)), |y.re - c j| < R := fun Z hZ j y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    simpa using hR j x (hZ j x hx)
  have := congrArg (Multiset.filter fun y => |y.re - c i| < R) H
  rw [filt _ c R (w X fun _ _ h => .inl h) hc, filt _ c R (w Y fun _ _ h => .inr h) hc] at this
  exact map_add_inj (c i) (by simpa [Multiset.map_map, Function.comp] using this)
theorem sep (X Y : ι → Multiset (ℤ × ℂ)) (hX : ∀ i, ∀ x ∈ X i, |x.2.re| < 1 / 2)
    (hY : ∀ i, ∀ x ∈ Y i, |x.2.re| < 1 / 2) (H : ∀ a : ι → ℤ, (sh a X).map yv = (sh a Y).map yv) (i : ι) :
    pz (X i) = pz (Y i) ∧ antiholomorphicExponents (X i) = antiholomorphicExponents (Y i) := by
  set L := gammaWeightBound X Y
  let e := Fintype.equivFin ι
  let c : ι → ℕ := fun j => (L + 2) * ((e j : ℕ) + 1)
  have hL : ∀ j x, x ∈ X j ∨ x ∈ Y j → x.1.natAbs ≤ 2 * c j := fun j x h => by
    have := natAbs_weight_le_bound (i := j) h
    have : L + 2 ≤ c j := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hz : ∀ j x, x ∈ X j ∨ x ∈ Y j → |x.2.re| < 1 / 2 := fun j x h => h.elim (hX j x) (hY j x)
  have hl : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(x.1 : ℝ)| ≤ L := fun j x h => by
    have h1 := natAbs_weight_le_bound (i := j) h
    have : |x.1| ≤ (L : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have hc : ∀ i j, i ≠ j → 2 * (((L : ℝ) + 1) / 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := fun i j hij => by
    have d : ((e i : ℕ) : ℤ) - (e j : ℕ) ≠ 0 := fun h => hij (e.injective (Fin.ext (by omega)))
    have h1 := Int.one_le_abs d
    have h2 : ((L : ℤ) + 2) ≤ |((c i : ℕ) : ℤ) - (c j : ℕ)| := by
      rw [show ((c i : ℕ) : ℤ) - (c j : ℕ) = ((L : ℤ) + 2) * (((e i : ℕ) : ℤ) - (e j : ℕ)) by
        simp only [c]; push_cast; ring, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < L + 2)]
      nlinarith
    have h3 : ((L : ℝ) + 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := by exact_mod_cast h2
    linarith
  refine ⟨helper (fun j => (c j : ℤ)) (fun j => (c j : ℝ)) (fun x => x.2 + (x.1 : ℂ) / 2) (((L : ℝ) + 1) / 2)
    (fun j x h => by simpa using gammaShift_add_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc (H _) i,
    helper (fun j => -(c j : ℤ)) (fun j => (c j : ℝ)) (fun x => x.2 - (x.1 : ℂ) / 2) (((L : ℝ) + 1) / 2)
    (fun j x h => by simpa using gammaShift_sub_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc (H _) i⟩
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions
def Xpc {k : Type} [Field k] [NumberField k] {n : ℕ} (π : Cusp k (Fin n)) (χ : Cusp k (Fin 1)) : Multiset (ℤ × ℂ) :=
  ∑ w : CP k, (π.parC w).bind fun x => (χ.parC w).map fun y => (x.1 + y.1, x.2 + y.2)
theorem ex_ind {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {n : ℕ} (I : T.LocInf) (π : Cusp k (Fin n)) :
    ∃ A : CP k → Fin n → ℤ × ℂ, RankinSelbergTheory.Ind π 0 0 (fun w i => (A w i).1) (fun w i => (A w i).2) ∧
      ∀ w, π.parC w = Finset.univ.val.map (A w) := by
  have h := fun w => (((I k n π).2 w).1 (π.parC w)).2 rfl
  choose A _ hA hM using h
  exact ⟨A, ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)),
    fun w => ⟨_, le_rfl, Loc.isGK_span_prin, hM w⟩⟩, hA⟩
theorem prod_sum_map {α : Type} (s : Finset α) (M : α → Multiset (ℤ × ℂ)) (F : ℤ × ℂ → ℂ) :
    ((∑ w ∈ s, M w).map F).prod = ∏ w ∈ s, ((M w).map F).prod := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Multiset.map_add, Multiset.prod_add, ih, Finset.prod_insert ha]
def F1 (X : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (X.map fun x => RankinSelbergTheory.iC x.1 (s + x.2)).prod
def F2 (X : Multiset (ℤ × ℂ)) (s : ℂ) : ℂ := (X.map fun x => RankinSelbergTheory.iC x.1 (1 - s - x.2)).prod
theorem meromorphic_gammaQuotient_denom (X : Multiset (ℤ × ℂ)) : IsMeromorphicNowhereLocallyZero (F2 X) := by
  have ho := fun t => DirichletSeriesPositivity.HasOrd.prod X (fun x s => RankinSelbergTheory.iC x.1 (1 - s - x.2)) _ t fun x => hasOrd_invGammaComplex_one_sub x.1 x.2 t
  exact ⟨fun t _ => (ho t).1, fun t => by unfold F2; rw [(ho t).2]; exact WithTop.coe_ne_top⟩
theorem gammaQuotient_eq_div (X : Multiset (ℤ × ℂ)) (s : ℂ) : gR X s = F1 X s / F2 X s := by
  rw [gR, F1, F2, Multiset.prod_map_div]
theorem gammaFactor_eq_const_mul_gammaQuotient (I : T.LocInf) (G : RankinSelbergTheory.GodementJacquetGammaFactor) {k : Fld} [NumberField k] [IsTotallyComplex k] {n : ℕ}
    (π : Cusp k (Fin n)) (χ : Cusp k (Fin 1)) (hn : 0 < n) (u : π.Unitary) (uχ : χ.Unitary) {a b : ℂ → ℂ}
    (h : RankinSelbergTheory.Gam π χ a b) : ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq (fun s => a s / b s) fun s => C * gR (Xpc π χ) s := by
  obtain ⟨A, hA, eA⟩ := ex_ind I π
  obtain ⟨B, hB, eB⟩ := ex_ind I χ
  obtain ⟨c, hc, hs⟩ := G k n π χ 0 0 _ _ 0 0 _ _ a b hn u uχ hA hB h
  have : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hs
  have eX : Xpc π χ = ∑ w, Finset.univ.val.map fun i => ((A w i).1 + (B w 0).1, (A w i).2 + (B w 0).2) := by
    unfold Xpc
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [eA w, eB w]
    simp [Multiset.bind_singleton]
    exact List.Perm.refl _
  have e1 : ∀ s, F1 (Xpc π χ) s = ∏ w, ∏ i, RankinSelbergTheory.iC ((A w i).1 + (B w 0).1) (s + ((A w i).2 + (B w 0).2)) :=
    fun s => by
      rw [F1, eX, prod_sum_map]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  have e2 : ∀ s, F2 (Xpc π χ) s = ∏ w, ∏ i, RankinSelbergTheory.iC ((A w i).1 + (B w 0).1) (1 - s - ((A w i).2 + (B w 0).2)) :=
    fun s => by
      rw [F2, eX, prod_sum_map]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h.2.2.2.1
  refine ⟨c, hc, ?_⟩
  show ∀ᶠ s in codiscrete ℂ, a s / b s = c * gR (Xpc π χ) s
  filter_upwards [(isMeromorphicNowhereLocallyZero_of_entire h.2.1 hz).ne, (meromorphic_gammaQuotient_denom (Xpc π χ)).ne] with s h1 h2
  have := hs s
  rw [← e1, ← e2] at this
  rw [gammaQuotient_eq_div, div_eq_iff h1]
  field_simp
  linear_combination this
end BaseChangeAndInduction.Ar
end
end
