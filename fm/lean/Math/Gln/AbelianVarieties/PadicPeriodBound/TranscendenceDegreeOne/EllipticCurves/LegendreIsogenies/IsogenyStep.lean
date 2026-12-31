import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.IntegralSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.VeluCoordinates

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
variable {p : ℕ} [Fact p.Prime] {j : ℂ →+* ℂ_[p]} {τ : Pt} {F G : Fn 1} {x : Fin 1 → ℂ_[p]} {π : Equiv.Perm (Fin 4)} {h : ℕ} {g : M2 ℤ} {m : Fin 2 → ℤ}
theorem levelThree_val_congr (y : τ ∈ Φ₃.T) (e : ∀ y ∈ Φ₃.T, F y = G y) : Φ₃.val j τ x F = Φ₃.val j τ x G := by rw [val_eq, val_eq, levelThree_isFamily.ser_congr y e]
theorem levelThree_admissible_congr (y : τ ∈ Φ₃.T) (e : ∀ y ∈ Φ₃.T, F y = G y) (a : G ∈ Φ₃.SlowGrowthSubring j τ) : F ∈ Φ₃.SlowGrowthSubring j τ :=
  mem_admissible_iff.2 ⟨AnalyticAt.congr (mem_admissible_iff.1 a).1 ((levelThree_isFamily.sec_mem y).mono fun _ q => (e _ q).symm), levelThree_isFamily.ser_congr y e ▸ (mem_admissible_iff.1 a).2⟩
def evS (S : Subring (Fn 1)) (y : Pt) : S →+* ℂ := (Pi.evalRingHom _ y).comp S.subtype
theorem norm_eq_one_of_norm_sub_lt_one₅ {a b : ℂ_[p]} (e : ‖a - b‖ < 1) (u : ‖b‖ = 1) : ‖a‖ = 1 := by
  rw [← sub_add_cancel a b, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [u]; exact e.ne), u, max_eq_right e.le]
theorem Gd.msNear {a b : ℂ_[p]} (u : Gd b) (e : ‖a - b‖ < 1) : Gd a := ⟨norm_eq_one_of_norm_sub_lt_one₅ e u.1, norm_eq_one_of_norm_sub_lt_one₅ (by rwa [sub_sub_sub_cancel_right]) u.2⟩

theorem isogeny_torsion_coordinates_proportional (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) (W : ValStmt) (T : LegendreTransportLemma) (p3 : 3 < p) (y : τ ∈ Φ₃.T) (gd : Gd (tj j τ)) (n : Φ₃.Near j τ x) (hh : h ≤ 1)
    (z : π 0 = 0) (pm : Prim 3 m) (k : Ker (2 * h + 1) g m) (q : Prm g π) : ∃ (x' : Fin 1 → ℂ_[p]) (A : M2 ℂ_[p]), Gd (tj j (moebiusAction₄ g τ)) ∧ Φ₃.Near j (moebiusAction₄ g τ) x' ∧
      ((PeriodChangeMatrix g · 0 0) ∈ Φ₃.SlowGrowthSubring j τ ∧ A 0 0 = Φ₃.val j τ x (PeriodChangeMatrix g · 0 0)) ∧ A 0 1 = 0 ∧ A 0 0 * A 1 1 = g.det ∧
      TransportMatrix₃ (tj j (moebiusAction₄ g τ)) (x' 0) * (PeriodChangeMatrix g τ).map j = A * TransportMatrix₃ (tj j τ) (x 0) ∧ VeluCoordinateRelation π h (x 0) (x' 0) (A 0 0) (A 1 0) (fun i => Φ₃.val j τ x (Φ₃.Y 3 m i)) ∧
      ∀ a m' L R, L = msL π h (x 0) (fun i => Φ₃.val j τ x (Φ₃.Y 3 m i)) (fun i => Φ₃.val j (moebiusAction₄ g τ) x' (Φ₃.Y (3 ^ a) (g *ᵥ m') i)) →
        R = msR h (x 0) (A 0 0) (fun i => Φ₃.val j τ x (Φ₃.Y 3 m i)) (fun i => Φ₃.val j τ x (Φ₃.Y (3 ^ a) m' i)) → ∀ i i', L i * R i' = L i' * R i := by
  have mg := M.2.2.1 g (by rw [k.1]; positivity)
  have ve := fun y (a : y ∈ Φ₃.T) => velu_torsion_coordinates_proportional M V hh pm k q a
  obtain ⟨y', an, -⟩ := mg τ y
  obtain ⟨-, tY, -⟩ := (T τ y).2.2 p j p3 gd
  have iw : ∀ i, IsIntegralAt₃ j τ (Φ₃.Y 3 m i) := (tY 1 m).1
  have nw := (tY 1 m).2.2 pm
  have gd' : Gd (tj j (moebiusAction₄ g τ)) := ((ve τ y).1.map j).gd nw z gd
  have it : IsIntegralAt₃ j τ fun y => thT (moebiusAction₄ g y 0) := by
    let f := (MvPowerSeries.map j).comp (Φ₃.serHom τ)
    let S := (IntegralSeriesSubring₂ p).comap f
    let t : S := ⟨⟨_, (mem_admissible_iff.1 (levelThree_isFamily.coord_mem_admissible (io := j) y 0)).1⟩, by
      change MvPowerSeries.map j (Φ₃.ser _ _) ∈ IntegralSeriesSubring₂ p
      rw [levelThree_isFamily.ser_y y, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
      exact add_mem (IS_C gd.1.le) fun d => by rw [MvPowerSeries.coeff_X]; split_ifs <;> simp⟩
    let w : Fin 4 → S := fun i => ⟨⟨_, (iw i).1⟩, (iw i).2⟩
    let t' : Φ₃.AnalyticSubring τ := ⟨fun y => thT (moebiusAction₄ g y 0), levelThree_isFamily.mem_analyticSubring_of_analyticAt y ((analyticAt_pi_iff.1 (levelThree_isFamily.chart.1 _ y') 0).comp an)⟩
    let D := msW h w (π.symm 1) (π.symm 3) * msU h t w (π.symm 1) (π.symm 2) (π.symm 3)
    let N := msU h t w (π.symm 1) (π.symm 3) (π.symm 2) * msW h w (π.symm 1) (π.symm 2)
    let e := fun y => (evS _ y).comp S.subtype
    refine ⟨t'.2, IS_div (g := f t') D.2 ?_ ?_⟩
    · refine (congrArg norm (constantCoeff_map_levelThree_series y _)).trans ?_
      change ‖(j.comp (e τ)) D‖ = 1
      rw [map_mul, map_veluWeight, map_veluUnit, norm_mul]
      exact (congrArg₂ _ (norm_veluWeight_eq_one nw _ _) (norm_veluUnit_eq_one nw gd (nodup_perm_symm_fin_four z (by decide)))).trans (one_mul _)
    · rw [← map_mul]
      refine (congrArg (MvPowerSeries.map j) (levelThree_isFamily.ser_congr y (G := N.1.1) fun u a => ?_)).symm ▸ N.2
      obtain ⟨b, c, -⟩ := VeluCoordinateRelation.three (t := e u t) (w := fun i => e u (w i)) (ve u a).1 z
      change thT (moebiusAction₄ g u 0) * e u D = e u N
      rw [map_mul, map_mul, map_veluWeight, map_veluWeight, map_veluUnit, map_veluUnit, ← b, ← c]; ring
  obtain ⟨n', ch⟩ := legendre_integral_series_statement_holds p j (moebiusAction₄ g) x (fun _ => Φ₃.val j τ x fun y => thT (moebiusAction₄ g y 0)) τ y y' an it n rfl
  obtain ⟨-, tY', -⟩ := (T _ y').2.2 p j p3 gd'
  have pe := ((W p j τ y (by omega) gd).2 x n).1
  have pe' := ((W p j _ y' (by omega) gd').2 _ n').1
  let v := valHom n
  have vc : ∀ E E' : Φ₃.SlowGrowthSubring j τ, (∀ u ∈ Φ₃.T, evS _ u E = evS _ u E') → v E = v E' := fun _ _ => levelThree_val_congr y
  let P : M2 (Φ₃.SlowGrowthSubring j τ) := fun a b => ⟨_, (pe a b).1⟩
  let P' : M2 (Φ₃.SlowGrowthSubring j τ) := fun a b => ⟨_, (ch _ (pe' a b).1).1⟩
  let A : M2 (Φ₃.SlowGrowthSubring j τ) := P' * g.map (↑) * ((⟨_, const_mem_admissible (-(2 * Real.pi * I))⟩ : Φ₃.SlowGrowthSubring j τ) • P.adjugate)
  have gm : ∀ {S : Type} [CommRing S] (f : Φ₃.SlowGrowthSubring j τ →+* S), (g.map (↑)).map f = g.map (↑) := fun f => by ext; simp
  have eA : ∀ u ∈ Φ₃.T, A.map (evS _ u) = PeriodChangeMatrix g u := fun u a => by
    rw [Matrix.map_mul, Matrix.map_mul, gm, Matrix.map_smul' _ _ _ (map_mul _), ← RingHom.mapMatrix_apply _ (adjugate _), RingHom.map_adjugate,
      PeriodChangeMatrix, Matrix.inv_def, det_levelThree_periodMatrix a, Ring.inverse_eq_inv', inv_neg, inv_inv]
    rfl
  have eA' : ∀ u ∈ Φ₃.T, ∀ a b, evS _ u (A a b) = PeriodChangeMatrix g u a b := fun u a _ _ => congrFun (congrFun (eA u a) _) _
  let t : Φ₃.SlowGrowthSubring j τ := ⟨_, levelThree_isFamily.coord_mem_admissible y 0⟩
  have vt : x 0 = v t := (levelThree_isFamily.val_y y n 0).symm
  let w : Fin 4 → Φ₃.SlowGrowthSubring j τ := fun i => ⟨_, (iw i).levelThree_admissible_of_integral⟩
  refine ⟨_, A.map v, gd', n', ⟨levelThree_admissible_congr y (fun u a => (eA' u a 0 0).symm) (A 0 0).2, levelThree_val_congr y fun u a => eA' u a 0 0⟩,
    (vc _ 0 fun u a => by rw [eA' u a, map_zero, (mg u a).2.2.2.1]).trans (map_zero _),
    (map_mul v _ _).symm.trans ((vc _ g.det fun u a => by rw [map_mul, eA' u a, eA' u a, map_intCast, (mg u a).2.2.2.2.1]).trans (map_intCast _ _)),
    ?_, ⟨fun i b => ?_, fun i i' i'' b => ?_⟩, ?_⟩
  · have a : (A * P).map v = (P' * g.map (↑) : M2 (Φ₃.SlowGrowthSubring j τ)).map v := Matrix.ext fun a b => vc _ _ fun u c => by
      change ((A * P).map (evS _ u)) a b = ((P' * g.map (↑) : M2 (Φ₃.SlowGrowthSubring j τ)).map (evS _ u)) a b
      rw [Matrix.map_mul, eA u c, Matrix.map_mul, gm]; exact congrFun (congrFun (automorphy_mul_periodMatrix g c) a) b
    rw [Matrix.map_mul, Matrix.map_mul (L := P'), gm, show P.map v = _ from Matrix.ext fun a b => (pe a b).2,
      show P'.map v = _ from Matrix.ext fun a b => (ch _ (pe' a b).1).2.trans (pe' a b).2] at a
    have b := congrArg (Matrix.map · j) (automorphy_mul_periodMatrix g y)
    simp only [Matrix.map_mul] at b
    refine (((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_legendre_period_matrix y)).map j.mapMatrix).mul_right_cancel ?_
    rw [RingHom.mapMatrix_apply, mul_assoc, mul_assoc, a, b, mul_assoc]
    congr 2; ext; simp
  · rw [vt]
    exact (map_veluFirstRelation π h t ⟨_, it.levelThree_admissible_of_integral⟩ (A 0 0) (A 1 0) w i v).symm.trans ((vc _ 0 fun u a => by
      rw [map_veluFirstRelation, eA' u a, eA' u a, map_zero]; exact (ve u a).1.1 i b).trans (map_zero _))
  · rw [vt]
    exact (map_veluSecondRelation π h t ⟨_, it.levelThree_admissible_of_integral⟩ (A 0 0) w i i' i'' v).symm.trans ((vc _ 0 fun u a => by
      rw [map_veluSecondRelation, eA' u a, map_zero]; exact (ve u a).1.2 _ _ _ b).trans (map_zero _))
  intro a m' L R hL hR i i'
  let u : Fin 4 → Φ₃.SlowGrowthSubring j τ := fun i => ⟨_, ((tY a m').1 i).levelThree_admissible_of_integral⟩
  let u' : Fin 4 → Φ₃.SlowGrowthSubring j τ := fun i => ⟨_, (ch _ ((tY' a (g *ᵥ m')).1 i).levelThree_admissible_of_integral).1⟩
  have eL : ∀ i, L i = v (msL π h t w u' i) := fun i => by
    rw [hL, map_veluLeftSide, vt]; exact congrArg (msL π h _ _ · i) (funext fun i => (ch _ ((tY' a (g *ᵥ m')).1 i).levelThree_admissible_of_integral).2.symm)
  have eR : ∀ i, R i = v (msR h t (A 0 0) w u i) := fun i => by rw [hR, map_veluRightSide, vt]; rfl
  rw [eL, eL, eR, eR, ← map_mul, ← map_mul]
  refine vc _ _ fun s b => ?_
  obtain ⟨c, -, e⟩ := (ve s b).2 (3 ^ a) m'
  replace e : ∀ i, evS _ s (msL π h t w u' i) = c * evS _ s (msR h t (A 0 0) w u i) := fun i => by rw [map_veluLeftSide, map_veluRightSide, eA' s b]; exact e i
  rw [map_mul, map_mul, e, e]; ring

theorem exists_int_lift_mulVec_mod_three_pow (a : ℕ) (γ : M2 ℤ_[3]) (m : Fin 2 → ℤ) : ∃ m' : Fin 2 → ℤ,
    (fun i => (m' i : ZMod (3 ^ a))) = γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (3 ^ a)) :=
  ⟨fun i => ZMod.cast _, funext fun _ => ZMod.intCast_zmod_cast _⟩
theorem exists_val_torsion_coordinates_proportional (T : LegendreTransportLemma) (p3 : 3 < p) (y : τ ∈ Φ₃.T) (gd : Gd (tj j τ)) {τ' γ} (t : Tr j τ τ' γ) {a} {m m' : Fin 2 → ℤ}
    (e : (fun i => (m' i : ZMod (3 ^ a))) = γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (3 ^ a))) :
    ∃ c ≠ 0, (fun i : Fin 4 => Φ₃.val j τ (j ∘ Φ₃.y τ') (Φ₃.Y (3 ^ a) m i)) = fun i => c * j (Φ₃.Y (3 ^ a) m' i τ') := by
  obtain ⟨c, f⟩ := t.2 a m m' e
  obtain ⟨b, ⟨i, d⟩, -⟩ := ((T τ y).2.2 p j p3 gd).2.1 a m
  refine ⟨c, fun k => ?_, funext f⟩
  have := norm_eq_one_of_norm_sub_lt_one₅ ((b i).msNear (x := j ∘ Φ₃.y τ') y fun _ => t.1) d
  rw [f i, k, zero_mul, norm_zero] at this; exact zero_ne_one this
theorem intCast_mulVec_zmod (N : ℕ) (g : M2 ℤ) (m : Fin 2 → ℤ) : (fun i => ((g *ᵥ m) i : ZMod N)) = g.map (↑) *ᵥ fun i => (m i : ZMod N) :=
  funext fun i => RingHom.map_mulVec (Int.castRingHom _) g m i

theorem ms_key {F : Type} [CommRing F] [IsDomain F] {t μ c c₁ c₂ c₃ : F} {w u u₀ v : Fin 4 → F} (nw : ∀ i, w i ≠ 0) (c0 : c ≠ 0) (c1 : c₁ ≠ 0) (c2 : c₂ ≠ 0)
    (a : ∀ i, msL π h t w u₀ i = c₃ * msR h t μ w v i) {i i'} (b : msL π h t (c * w ·) (c₂ * u ·) i * msR h t μ (c * w ·) (c₁ * v ·) i' =
      msL π h t (c * w ·) (c₂ * u ·) i' * msR h t μ (c * w ·) (c₁ * v ·) i) : u (π i) * u₀ (π i') = u (π i') * u₀ (π i) := by
  have a1 := a i; have a2 := a i'
  have N : ∀ i : Fin 4, (![-1, 1, 1, 1] i * w i ^ 2) ^ h ≠ 0 := fun i => pow_ne_zero _ (mul_ne_zero (by fin_cases i <;> simp) (pow_ne_zero _ (nw i)))
  have e : ∀ i : Fin 4, (![-1, 1, 1, 1] i * (c * w i) ^ 2) ^ h = (c ^ 2) ^ h * (![-1, 1, 1, 1] i * w i ^ 2) ^ h := fun i => by rw [← mul_pow (c ^ 2)]; congr 1; ring
  rw [veluLeftSide_eq] at a1 a2
  rw [veluRightSide_smul, veluRightSide_smul, veluLeftSide_eq, veluLeftSide_eq, e, e] at b
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (N i) (N i')) (show (c ^ 2) ^ h * c₂ * (c₁ * ((c₁ * c) ^ 2) ^ h) ≠ 0 by simp [c0, c1, c2])) ?_
  generalize ((c₁ * c) ^ 2) ^ h = α, (c ^ 2) ^ h = β at b ⊢
  set ν := (![-1, 1, 1, 1] i * w i ^ 2) ^ h
  set ν' := (![-1, 1, 1, 1] i' * w i' ^ 2) ^ h
  linear_combination c₃ * b + β * ν * c₂ * c₁ * α * u (π i) * a2 - β * ν' * c₂ * c₁ * α * u (π i') * a1
theorem isogeny_matrix_neg (M : LegendreMoebiusStatement) (d : 0 < g.det) (y : τ ∈ Φ₃.T) : PeriodChangeMatrix (-g) τ = -PeriodChangeMatrix g τ := by
  rw [PeriodChangeMatrix, (M.2.2.1 g d τ y).2.2.1, Matrix.map_neg _ Int.cast_neg, Matrix.mul_neg, Matrix.neg_mul, PeriodChangeMatrix]

theorem basePoint_mem_levelThree_domain : z₀ ∈ Φ₃.T := show 0 < I.im by simp
theorem parameter_basePoint_eq_neg_one : tj j z₀ = -1 := by rw [tj, z₀, th_I.1, map_neg, map_one]
theorem good_parameter_basePoint (p3 : 3 < p) : Gd (tj j z₀) := by
    rw [parameter_basePoint_eq_neg_one]; refine ⟨by simp, ?_⟩
    rw [show (-1 - 1 : ℂ_[p]) = -algebraMap ℚ_[p] _ ((2 : ℕ) : ℚ_[p]) by rw [map_natCast]; norm_num, norm_neg, norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega)
theorem exists_primitive_preimage_mod_three (M : LegendreMoebiusStatement) {g₀ : M2 ℤ} (d : g₀.det = 1 ∨ g₀.det = 3) {γ : M2 ℤ_[3]} (u : IsUnit γ) : ∃ h m₀ π m, h ≤ 1 ∧ Prim 3 m₀ ∧ Ker (2 * h + 1) g₀ m₀ ∧
    π 0 = 0 ∧ Prm g₀ π ∧ Prim 3 m ∧ (fun i => (m₀ i : ZMod (3 ^ 1))) = γ.map (PadicInt.toZModPow 1) *ᵥ fun i => (m i : ZMod (3 ^ 1)) := by
  obtain ⟨h, m₀, hh, pm₀, k₀⟩ : ∃ h m, h ≤ 1 ∧ Prim 3 m ∧ Ker (2 * h + 1) g₀ m := by
    rcases d with d | d
    · exact ⟨0, 1, zero_le_one, fun a => absurd (a 0) (by decide), d, fun _ => one_dvd _⟩
    · obtain ⟨m, a⟩ := M.2.2.2.2.1 3 g₀ (by norm_num) d; exact ⟨1, m, le_rfl, a⟩
  obtain ⟨π, z, q₀⟩ := M.2.2.2.1 g₀ (by rcases d with d | d <;> rw [d] <;> decide)
  obtain ⟨γ, rfl⟩ := u
  obtain ⟨m, e⟩ := exists_int_lift_mulVec_mod_three_pow 1 γ⁻¹.1 m₀
  have e' : (fun i => (m₀ i : ZMod (3 ^ 1))) = γ.1.map (PadicInt.toZModPow 1) *ᵥ fun i => (m i : ZMod (3 ^ 1)) := by
    rw [e, mulVec_mulVec, ← Matrix.map_mul, γ.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  have pm : Prim 3 m := fun a => pm₀ fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ 1)).1 ((congrFun e' i).trans (by
    rw [show (fun i => (m i : ZMod (3 ^ 1))) = 0 from funext fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ (3 ^ 1)).2 (a i), mulVec_zero]; rfl))
  exact ⟨h, m₀, π, m, hh, pm₀, k₀, z, q₀, pm, e'⟩
theorem padic_matrix_mul_eq_of_torsion_compatible {g₀ : M2 ℤ} {γ γ' : M2 ℤ_[3]} (H : ∀ a (m m' m'' : Fin 2 → ℤ),
    ((fun i => (m' i : ZMod (3 ^ a))) = γ.map (PadicInt.toZModPow a) *ᵥ fun i => (m i : ZMod (3 ^ a))) →
    ((fun i => (m'' i : ZMod (3 ^ a))) = γ'.map (PadicInt.toZModPow a) *ᵥ fun i => ((g *ᵥ m) i : ZMod (3 ^ a))) →
    ∀ s, (m'' s : ZMod (3 ^ a)) = (g₀ *ᵥ m') s) : γ' * g.map (↑) = g₀.map (↑) * γ := Matrix.ext fun i i' => PadicInt.ext_of_toZModPow.1 fun a => by
    obtain ⟨m', f⟩ := exists_int_lift_mulVec_mod_three_pow a γ (Pi.single i' 1)
    obtain ⟨m'', f'⟩ := exists_int_lift_mulVec_mod_three_pow a γ' (g *ᵥ Pi.single i' 1)
    have key := H a _ _ _ f f'
    have := f'.symm.trans ((funext key).trans (intCast_mulVec_zmod _ _ _))
    rw [intCast_mulVec_zmod, f, mulVec_mulVec, mulVec_mulVec, show (fun s => ((Pi.single i' 1 : Fin 2 → ℤ) s : ZMod (3 ^ a))) = Pi.single i' 1 from
      funext fun s => by simp [Pi.single_apply], mulVec_single_one, mulVec_single_one] at this
    simpa [Matrix.mul_apply] using congrFun this i

theorem kernel_and_permutation_neg {N} (k : Ker N g m) (q : Prm g π) : Ker N (-g) m ∧ Prm (-g) π :=
  ⟨⟨by rw [Matrix.det_neg, k.1]; simp, fun a => by rw [neg_mulVec]; exact (k.2 a).neg_right⟩, fun i =>
    (congrArg (· *ᵥ hv i) (Matrix.ext fun _ _ => by simp)).trans (q i)⟩
theorem two_mul_add_one_mem_one_three (a : h ≤ 1) : 2 * h + 1 ∈ [1, 3] := by interval_cases h <;> simp
theorem Ker.det_pos_of_kernel (k : Ker (2 * h + 1) g m) : 0 < g.det := by rw [k.1]; positivity
theorem levelThree_val_neg (y : τ ∈ Φ₃.T) (n : Φ₃.Near j τ x) (a : F ∈ Φ₃.SlowGrowthSubring j τ) (e : ∀ u ∈ Φ₃.T, G u = -F u) : Φ₃.val j τ x G = -Φ₃.val j τ x F :=
  (levelThree_val_congr (G := (fun _ => -1) * F) y fun u f => (e u f).trans (neg_one_mul _).symm).trans <| by
    have := (valHom n).map_mul ⟨_, const_mem_admissible (-1)⟩ ⟨F, a⟩
    change Φ₃.val j τ x ((fun _ => -1) * F) = Φ₃.val j τ x (fun _ => -1) * Φ₃.val j τ x F at this
    rw [this, val_const, j.map_neg, j.map_one, neg_one_mul]
theorem two_by_two_matrix_eq_of_entry_relations {F : Type} [CommRing F] [IsDomain F] {A B : M2 F} (n : B 0 0 ≠ 0) (a : A 0 0 = B 0 0) (b : A 0 1 = B 0 1) (c : A 1 0 * A 0 0 = B 1 0 * B 0 0)
    (d : A 0 0 * A 1 1 = B 0 0 * B 1 1) : A = B := by
  rw [a] at c d
  ext i i'; fin_cases i <;> fin_cases i'
  exacts [a, b, mul_right_cancel₀ n c, mul_left_cancel₀ n d]
theorem congr_of_torsion_coordinates_proportional (T : LegendreTransportLemma) (p3 : 3 < p) (y : τ ∈ Φ₃.T) (gd : Gd (tj j τ)) {a} {m m' : Fin 2 → ℤ} (H : ∀ i i', j (Φ₃.Y (3 ^ a) m (π i) τ) * j (Φ₃.Y (3 ^ a) m' (π i') τ) =
    j (Φ₃.Y (3 ^ a) m (π i') τ) * j (Φ₃.Y (3 ^ a) m' (π i) τ)) : ∀ s, (m s : ZMod (3 ^ a)) = m' s := by
  obtain ⟨i₀, u₀⟩ := (((T _ y).2.2 p j p3 gd).2.1 a m').2.1
  have u0 := (map_ne_zero j).1 (norm_ne_zero_iff.1 (u₀.trans_ne one_ne_zero))
  obtain ⟨i₀, rfl⟩ := π.surjective i₀
  refine (T _ y).1 a m m' (Φ₃.Y (3 ^ a) m (π i₀) τ / Φ₃.Y (3 ^ a) m' (π i₀) τ) fun s => ?_
  obtain ⟨s, rfl⟩ := π.surjective s
  have := H s i₀
  rw [← map_mul, ← map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff u0]
  exact j.injective this

theorem exists_isogeny_matrix_with_multiplier (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) (W : ValStmt) (T : LegendreTransportLemma) (p3 : 3 < p) (y : τ ∈ Φ₃.T) (gd : Gd (tj j τ)) (n : Φ₃.Near j τ x) (hh : h ≤ 1)
    (z : π 0 = 0) (pm : Prim 3 m) {μ₀} (un : ∀ {t μ κ}, VeluCoordinateRelation π h (x 0) t μ κ (fun i => Φ₃.val j τ x (Φ₃.Y 3 m i)) → μ = μ₀ ∨ μ = -μ₀) :
    ∃ g, Ker (2 * h + 1) g m ∧ Prm g π ∧ Φ₃.val j τ x (PeriodChangeMatrix g · 0 0) = μ₀ := by
  obtain ⟨g, k, q⟩ := M.2.2.2.2.2 (2 * h + 1) (two_mul_add_one_mem_one_three hh) m π z
  obtain ⟨x', A, -, -, ⟨a, b⟩, -, -, -, r, -⟩ := isogeny_torsion_coordinates_proportional M V W T p3 y gd n hh z pm k q
  rcases un r with s | s
  · exact ⟨g, k, q, b.symm.trans s⟩
  have e := levelThree_val_neg (G := (PeriodChangeMatrix (-g) · 0 0)) y n a fun u f => by rw [isogeny_matrix_neg M k.det_pos_of_kernel f, Matrix.neg_apply]
  rw [← b, s, neg_neg] at e
  exact ⟨-g, (kernel_and_permutation_neg k q).1, (kernel_and_permutation_neg k q).2, e⟩
theorem isogeny_matrix_commutes_with_transport (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) (W : ValStmt) (T : LegendreTransportLemma) {g₀ : M2 ℤ} {γ σ} (y : τ ∈ Φ₃.T) (y₀ : σ ∈ Φ₃.T) (gd₀ : Gd (tj j σ)) (p3 : 3 < p)
    (d : g₀.det = 1 ∨ g₀.det = 3) (tr : Tr j τ σ γ) : ∃ (g : M2 ℤ) (γ' : M2 ℤ_[3]), g.det = g₀.det ∧ Tr j (moebiusAction₄ g τ) (moebiusAction₄ g₀ σ) γ' ∧ γ' * g.map (↑) = g₀.map (↑) * γ ∧
      TransportMatrix₃ (tj j (moebiusAction₄ g τ)) (tj j (moebiusAction₄ g₀ σ)) * (PeriodChangeMatrix g τ).map j = (PeriodChangeMatrix g₀ σ).map j * TransportMatrix₃ (tj j τ) (tj j σ) := by
  have gd : Gd (tj j τ) := gd₀.msNear ((norm_sub_rev _ _).trans_lt tr.1)
  obtain ⟨h, m₀, π, m, hh, pm₀, k₀, z, q₀, pm, e'⟩ := exists_primitive_preimage_mod_three M d ((((T τ y).2.2 p j p3 gd).2.2 _ y₀).2 γ tr).1
  obtain ⟨c, c0, ew⟩ := exists_val_torsion_coordinates_proportional T p3 y gd tr e'
  rw [pow_one] at ew
  have n : Φ₃.Near j τ (j ∘ Φ₃.y σ) := fun _ => tr.1
  have x0 : ∀ u, (j ∘ Φ₃.y u) 0 = j (thT (u 0)) := fun _ => rfl
  have pos : ∀ {g m}, Ker (2 * h + 1) g m → 0 < g.det := Ker.det_pos_of_kernel
  obtain ⟨r₀, v₀⟩ := velu_torsion_coordinates_proportional M V hh pm₀ k₀ q₀ y₀
  have nw' := (((T _ y₀).2.2 p j p3 gd₀).2.1 1 m₀).2.2 pm₀
  have nw : ∀ i : Fin 4, j (Φ₃.Y 3 m₀ i σ) ≠ 0 := fun i => norm_ne_zero_iff.1 ((nw' i).trans_ne one_ne_zero)
  obtain ⟨y₀', -, -, a01, a11, -⟩ := M.2.2.1 g₀ (pos k₀) _ y₀
  have μ0 : j (PeriodChangeMatrix g₀ σ 0 0) ≠ 0 := (map_ne_zero j).2 (left_ne_zero_of_mul (a11.trans_ne (Int.cast_ne_zero.2 (pos k₀).ne')))
  have un := fun {t μ κ} r => ((r₀.map j).smul c).uniq (t'' := t) (μ' := μ) (κ' := κ) r z (fun i => mul_ne_zero c0 (nw i)) μ0
  obtain ⟨g, k, q, s⟩ : ∃ g, Ker (2 * h + 1) g m ∧ Prm g π ∧ Φ₃.val j τ (j ∘ Φ₃.y σ) (PeriodChangeMatrix g · 0 0) = j (PeriodChangeMatrix g₀ σ 0 0) := by
    exact exists_isogeny_matrix_with_multiplier M V W T p3 y gd n hh z pm fun r => (un (by rwa [ew, x0] at r)).1
  obtain ⟨x', A, gd', n', ⟨-, b⟩, b01, b11, J, r, cr⟩ := isogeny_torsion_coordinates_proportional M V W T p3 y gd n hh z pm k q
  rw [ew, x0] at r cr
  obtain ⟨-, ex, eκ⟩ := un r
  obtain rfl : x' = j ∘ Φ₃.y (moebiusAction₄ g₀ σ) := funext fun i => by rw [Subsingleton.elim i 0, x0]; exact ex
  rw [s] at b
  have y' := (M.2.2.1 g (pos k) _ y).1
  obtain ⟨γ', tr'⟩ := (((T _ y').2.2 p j p3 gd').2.2 _ y₀').1 (n' 0)
  have dd := k.1.trans k₀.1.symm
  have eA : A = (PeriodChangeMatrix g₀ σ).map j := two_by_two_matrix_eq_of_entry_relations μ0 b (by rw [b01, Matrix.map_apply, a01, map_zero]) eκ
    (by rw [b11, Matrix.map_apply, Matrix.map_apply, ← map_mul, a11, map_intCast, dd])
  refine ⟨g, γ', dd, tr', padic_matrix_mul_eq_of_torsion_compatible fun a m₁ m' m'' f f' => congr_of_torsion_coordinates_proportional (π := π) T p3 y₀' ((r₀.map j).gd nw' z gd₀) fun i i' => ?_, by rw [← eA]; exact J⟩
  obtain ⟨c₁, c1, e1⟩ := exists_val_torsion_coordinates_proportional T p3 y gd tr f
  obtain ⟨c₂, c2, e2⟩ := exists_val_torsion_coordinates_proportional T p3 y' gd' tr' f'
  obtain ⟨c₃, -, e3⟩ := v₀ (3 ^ a) m'
  have cr := cr a m₁ _ _ (congrArg _ e2).symm (congrArg _ e1).symm i i'
  rw [b] at cr
  have a1 := fun i => congrArg j (e3 i)
  simp only [map_mul, map_veluLeftSide, map_veluRightSide] at a1
  have := ms_key (u := fun i => j (Φ₃.Y (3 ^ a) m'' i (moebiusAction₄ g₀ σ))) nw c0 c1 c2 a1 cr
  exact this
theorem isogeny_step_of_moebius_of_velu (M : LegendreMoebiusStatement) (V : VeluIsogenyStatement) (W : ValStmt) (T : LegendreTransportLemma) : StepStmt := fun p _ j _ _ _ y p3 d tr => by
  have := isogeny_matrix_commutes_with_transport M V W T y basePoint_mem_levelThree_domain (good_parameter_basePoint p3) p3 d tr
  rwa [parameter_basePoint_eq_neg_one] at this

end MumfordTateTateForms.LG.Sd
