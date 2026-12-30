import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.ManyRationalPoints
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.SmallValue
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.AuxiliaryFunction.RankSystem

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem eventually_mul_pow_lt_exp₂ (K : ℕ) {a : ℝ} (ha : 0 < a) (B : ℝ) :
    ∀ᶠ ν : ℕ in Filter.atTop, B * (ν : ℝ) ^ K < Real.exp (a * ν) := by
  have hc : (0 : ℝ) < 1 / (|B| + 1) := by positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop K ha).def hc
  have h2 := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h2] with ν hν
  simp only [Real.norm_eq_abs, abs_pow, Nat.abs_cast, Real.abs_exp] at hν
  have he := Real.exp_pos (a * ν)
  have hx : (0 : ℝ) ≤ (ν : ℝ) ^ K := by positivity
  have hB1 : |B| / (|B| + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  calc B * (ν : ℝ) ^ K ≤ |B| * (ν : ℝ) ^ K := mul_le_mul_of_nonneg_right (le_abs_self B) hx
    _ ≤ |B| * (1 / (|B| + 1) * Real.exp (a * ν)) := mul_le_mul_of_nonneg_left hν (abs_nonneg B)
    _ = (|B| / (|B| + 1)) * Real.exp (a * ν) := by ring
    _ < 1 * Real.exp (a * ν) := mul_lt_mul_of_pos_right hB1 he
    _ = Real.exp (a * ν) := one_mul _

theorem exists_integral_tensor_span_eq (W : Submodule ℚ (Ten ℚ J (g + g))) :
    ∃ (N : ℕ) (φ : Fin N → Ten ℤ J (g + g)),
      Submodule.span ℚ (Set.range fun t i => ((φ t i : ℤ) : ℚ)) = W := by
  classical
  let b := Module.finBasis ℚ W
  let D : Fin (Module.finrank ℚ W) → ℕ := fun t => ∏ i, ((b t : Ten ℚ J (g + g)) i).den
  have key : ∀ (D : ℕ) (x : ℚ), x.den ∣ D → ((((D / x.den : ℕ) : ℤ) : ℚ) * (x.num : ℚ)) = (D : ℚ) * x := by
    intro D x h
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
    rw [Int.cast_natCast, Nat.cast_div h hd]
    conv_rhs => rw [← Rat.num_div_den x]
    field_simp
  refine ⟨Module.finrank ℚ W, fun t i => ((D t / ((b t : Ten ℚ J (g + g)) i).den : ℕ) : ℤ) *
    ((b t : Ten ℚ J (g + g)) i).num, ?_⟩
  have hφ : ∀ t, (fun i => (((((D t / ((b t : Ten ℚ J (g + g)) i).den : ℕ) : ℤ) *
      ((b t : Ten ℚ J (g + g)) i).num) : ℤ) : ℚ)) = (D t : ℚ) • (b t : Ten ℚ J (g + g)) := by
    intro t; funext i
    rw [Int.cast_mul, key (D t) _ (Finset.dvd_prod_of_mem (fun i => ((b t : Ten ℚ J (g + g)) i).den)
      (Finset.mem_univ i))]
    rfl
  have hD0 : ∀ t, (D t : ℚ) ≠ 0 := by
    intro t
    have : D t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => Rat.den_nz _
    exact_mod_cast this
  suffices hmain : Submodule.span ℚ (Set.range fun t => (D t : ℚ) • (b t : Ten ℚ J (g + g))) = W by
    convert hmain using 3
    all_goals first | exact funext hφ | exact hφ _ | (funext t; exact hφ t)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact W.smul_mem _ (b t).2
  · intro w hw
    have h1 : (⟨w, hw⟩ : W) ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := W.subtype) h1
    rw [Submodule.map_span] at h2
    refine (Submodule.span_le.mpr ?_) h2
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    have : (W.subtype (b t)) = (D t : ℚ)⁻¹ • ((D t : ℚ) • (b t : Ten ℚ J (g + g))) := by
      simp only [smul_smul, inv_mul_cancel₀ (hD0 t), one_smul, Submodule.subtype_apply]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem siegel_I_smul_one₂ : Sieg (I • (1 : Mat ℂ g)) := by
  have h1 : InU (1 : Mat ℂ (g + g)) := by
    have : cx (1 : Mat ℝ (g + g)) = 1 := by simp [cx]
    unfold InU
    exact ⟨1, isSymplectic_one, by rw [this]; exact Sim.refl _⟩
  have := h1.sieg
  rwa [per_one] at this

theorem ev_smul_left {S : Type} [CommRing S] (a : S) (w : Ten S J n) (T : Mat S n) :
    ev (a • w) T = a • ev w T := by
  funext I
  simp only [ev, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem map_transpose_mul_symplecticForm_mul {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Mat R (g + g)) :
    (Mᵀ * StandardAlternatingMatrix₂ R g * M).map f = (M.map f)ᵀ * StandardAlternatingMatrix₂ S g * M.map f := by
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, symplecticForm_map]

theorem map_smul_symplecticForm {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : R) :
    (c • StandardAlternatingMatrix₂ R g).map f = f c • StandardAlternatingMatrix₂ S g := by
  rw [← symplecticForm_map f (g := g)]
  ext a b
  simp

theorem integral_similitude_of_smul_symplectic {q : ℕ} {β : Mat ℚ (g + g)} {M : Mat ℤ (g + g)} (hβ : IsSymplecticMatrix β)
    (hM : zq M = (q : ℚ) • β) : Mᵀ * StandardAlternatingMatrix₂ ℤ g * M = ((q : ℤ) ^ 2) • StandardAlternatingMatrix₂ ℤ g := by
  apply Matrix.map_injective (f := (Int.castRingHom ℚ)) Int.cast_injective
  show (Mᵀ * StandardAlternatingMatrix₂ ℤ g * M).map (Int.castRingHom ℚ) = (((q : ℤ) ^ 2) • StandardAlternatingMatrix₂ ℤ g).map (Int.castRingHom ℚ)
  rw [map_transpose_mul_symplecticForm_mul, map_smul_symplecticForm]
  have hz : M.map (Int.castRingHom ℚ) = (q : ℚ) • β := hM
  rw [hz, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show βᵀ * StandardAlternatingMatrix₂ ℚ g * β = StandardAlternatingMatrix₂ ℚ g from hβ]
  simp [sq]

theorem Pt.stable (hF : Facts g) (hg : 0 < g) (P : Pt g) {j : ℕ}
    {W : Submodule ℚ (Ten ℚ J (g + g))} (hW : TateAll P.X j W) : Stable (stabL (bc ℝ W)) P.k := by
  classical
  by_contra hS
  obtain ⟨P', hPk, hP'⟩ := P.exists_allFix hW
  obtain ⟨N, φZ, hspan⟩ := exists_integral_tensor_span_eq W
  obtain ⟨r₀, hr₀, hcore⟩ := core_small hF hg J
  obtain ⟨ε, c, hε, hc, hang⟩ := exists_angle hF (siegel_I_smul_one₂ (g := g)) (p := 3) (by norm_num)
  obtain ⟨c', C', hc', hmany⟩ := exists_many hF hg hspan P.sp hS (p := 3) (by norm_num) hr₀ hε
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ, ∀ t i, |((φZ t i : ℤ) : ℝ)| ≤ Φ := by
    refine ⟨∑ t, ∑ i, (φZ t i).natAbs, fun t i => ?_⟩
    have h1 : (φZ t i).natAbs ≤ ∑ t, ∑ i, (φZ t i).natAbs :=
      le_trans (Finset.single_le_sum (f := fun i => (φZ t i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) (Finset.single_le_sum (f := fun t => ∑ i, (φZ t i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
    have h2 : |φZ t i| ≤ ((∑ t, ∑ i, (φZ t i).natAbs : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    have h3 : ((|φZ t i| : ℤ) : ℝ) ≤ (((∑ t, ∑ i, (φZ t i).natAbs : ℕ) : ℤ) : ℝ) := by
      exact_mod_cast h2
    rw [Int.cast_abs, Int.cast_natCast] at h3
    exact h3
  obtain ⟨C, hC⟩ := hcore P' j W hP' (Fin N) 3 (C' * Fintype.card J + C' + 1)
  obtain ⟨ν₀, hν₀⟩ := exists_sys (T := Fin N) (J := J) (p := 3) hg (by norm_num) hc
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 * (C' + 1) * (Fintype.card J + 1) := ⟨_, rfl⟩
  have hDpos : 0 < D := by rw [hD]; positivity
  have hD2 : 2 ≤ D := by rw [hD]; have := Nat.zero_le (C' * Fintype.card J); nlinarith
  have hDC : C' ≤ D := by rw [hD]; nlinarith
  have hDJ : 2 * (Fintype.card J * C') ≤ D := by rw [hD]; nlinarith
  have hlog : (0 : ℝ) < Real.log 3 - 1 / 2 := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  obtain ⟨ν, hνge, hE2, hE3⟩ := ((Filter.eventually_ge_atTop (ν₀ + C + D * C' + Φ + 1)).and
    ((eventually_mul_pow_lt_exp₂ C (a := c' / D) (div_pos hc' (by exact_mod_cast hDpos)) (Real.exp c')).and
     (eventually_mul_pow_lt_exp₂ (C' * Fintype.card J) hlog (2 * Φ)))).exists
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ν / D := ⟨_, rfl⟩
  have hν1 : 1 ≤ ν := by omega
  have hνν₀ : ν₀ ≤ ν := by omega
  have hνC : C ≤ ν := by omega
  have hνΦ : Φ ≤ ν := by omega
  have hdm := Nat.div_add_mod ν D
  have hmod := Nat.mod_lt ν hDpos
  rw [← hm] at hdm
  have hDm : D * m ≤ ν := by omega
  have hνlt : ν < D * (m + 1) := by rw [mul_add, mul_one]; omega
  have hmC : C' ≤ m := by
    rw [hm]; exact (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; omega)
  have hm1 : m + 1 ≤ ν := by
    have : m < ν := by rw [hm]; exact Nat.div_lt_self (by omega) (by omega)
    omega
  obtain ⟨q, B, hq3, hqm, hBcard, hinj, hB⟩ := hmany m hmC
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq3
  have hqν : q ≤ ν ^ C' := hqm.trans (Nat.pow_le_pow_left (by omega) C')
  have hcard : ν ^ C ≤ B.card := by
    have h1 : (ν : ℝ) / D ≤ m + 1 := by
      rw [div_le_iff₀ (by exact_mod_cast hDpos)]
      have : (ν : ℝ) < D * (m + 1) := by exact_mod_cast hνlt
      linarith
    have h2 : c' / D * ν ≤ c' * m + c' := by
      have h3 : c' / D * ν = c' * (ν / D) := by ring
      have h4 := mul_le_mul_of_nonneg_left h1 hc'.le
      rw [h3]; linarith
    have h3 : Real.exp (c' / D * ν) ≤ Real.exp (c' * m) * Real.exp c' := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr h2
    have h5 : Real.exp c' * (ν : ℝ) ^ C < Real.exp c' * Real.exp (c' * m) := by
      have := mul_comm (Real.exp (c' * m)) (Real.exp c')
      linarith
    have h6 : (ν : ℝ) ^ C < Real.exp (c' * m) := lt_of_mul_lt_mul_left h5 (Real.exp_pos c').le
    have h7 : ((ν ^ C : ℕ) : ℝ) < B.card := by push_cast; exact h6.trans_le hBcard
    exact_mod_cast h7.le
  have hB' : ∀ β : B, ∃ k : Mat ℝ (g + g), IsSymplecticMatrix β.1 ∧ Den q β.1 ∧
      nm (qr β.1) ≤ Real.exp (C' * m) ∧ Reach (bc ℝ W) r₀ (m + 1) P.k k ∧
      nm (per (cx (k * qr β.1)) - I • 1) ≤ ε := by
    rintro ⟨β, hβ⟩
    obtain ⟨h1, h2, h3, k, h4, h5⟩ := hB β hβ
    exact ⟨k, h1, h2, h3, h4, h5⟩
  choose kf hkf using hB'
  choose Mf hMf using fun β : B => (hkf β).2.1.2
  set emb : Fin (ν ^ C) → B := fun i => B.equivFin.symm (Fin.castLE hcard i) with hemb
  have hembi : Function.Injective emb :=
    B.equivFin.symm.injective.comp (Fin.castLE_injective hcard)
  set wZ : Fin N → Ten ℤ J (g + g) := fun t I => (q : ℤ) ^ Fintype.card J * φZ t I with hwZ
  set w : Fin N → Ten ℚ J (g + g) := fun t I => ((wZ t I : ℤ) : ℚ) with hw
  set ψI : Fin (ν ^ C) → Fin N → Ten ℤ J (g + g) := fun i t => ev (φZ t) (Mf (emb i)) with hψI
  set ψ₀ : Fin N → Ten (ZMod (3 ^ ν)) J (g + g) := md (3 ^ ν) wZ with hψ₀
  set ψ : Fin (ν ^ C) → Fin N → Ten (ZMod (3 ^ ν)) J (g + g) := fun i => md (3 ^ ν) (ψI i)
    with hψ
  set X : Fin (ν ^ C) → Co g := fun i => X0 (per (cx (kf (emb i) * qr (emb i).1))) with hX
  have hwφ : ∀ t, w t = ((q : ℚ) ^ Fintype.card J) • (fun I => ((φZ t I : ℤ) : ℚ)) := by
    intro t; funext I; simp [hw, hwZ]
  have hev : ∀ i t, ev (w t) (emb i).1 = fun I => ((ψI i t I : ℤ) : ℚ) := by
    intro i t
    have h1 : (fun I => ((ψI i t I : ℤ) : ℚ)) =
        ev (fun I => ((φZ t I : ℤ) : ℚ)) (zq (Mf (emb i))) :=
      ev_map (Int.castRingHom ℚ) (φZ t) (Mf (emb i))
    rw [h1, hMf, ev_smul_right, hwφ, ev_smul_left]
  have hspk : ∀ i, IsSymplecticMatrix (kf (emb i) * qr (emb i).1) := fun i =>
    ((hkf (emb i)).2.2.2.1.isSymplectic_of_reach P.sp).mul ((hkf (emb i)).1.map (Rat.castHom ℝ))
  have hsieg : ∀ i, Sieg (per (cx (kf (emb i) * qr (emb i).1))) := fun i =>
    InU.sieg (by unfold InU; exact ⟨_, hspk i, Sim.refl _⟩)
  have hangle : ∀ i i', Angle 3 c (X i) (X i') := fun i i' =>
    hang _ _ (hsieg i) (hsieg i') (hkf (emb i)).2.2.2.2 (hkf (emb i')).2.2.2.2
  have hC'm : (C' : ℝ) * m ≤ ν := by
    have : C' * m ≤ ν := le_trans (Nat.mul_le_mul_right _ hDC) hDm
    exact_mod_cast this
  have hsize : ∀ i t I, 2 * |((ψI i t I : ℤ) : ℝ)| < (3 : ℝ) ^ ν := by
    intro i t I
    have hmap : ((ψI i t I : ℤ) : ℝ) = ev (fun I => ((φZ t I : ℤ) : ℝ))
        ((Mf (emb i)).map (Int.castRingHom ℝ)) I :=
      congrFun (ev_map (Int.castRingHom ℝ) (φZ t) (Mf (emb i))) I
    have hMR : (Mf (emb i)).map (Int.castRingHom ℝ) = (q : ℝ) • qr (emb i).1 := by
      ext a b
      have h0 := congrFun (congrFun (hMf (emb i)) a) b
      simp only [zq, qr, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h0 ⊢
      have h1 := congrArg (fun x : ℚ => (x : ℝ)) h0
      push_cast at h1 ⊢
      exact h1
    have hφR : ‖(fun I => ((φZ t I : ℤ) : ℝ))‖ ≤ Φ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr
        (fun I => by rw [Real.norm_eq_abs]; exact hΦ t I)
    have hqR : (q : ℝ) ≤ (ν : ℝ) ^ C' := by exact_mod_cast hqν
    have hnmM : nm ((Mf (emb i)).map (Int.castRingHom ℝ)) ≤ (ν : ℝ) ^ C' * Real.exp (C' * m) := by
      rw [hMR]
      calc nm ((q : ℝ) • qr (emb i).1) ≤ ‖(q : ℝ)‖ * nm (qr (emb i).1) := nm_smul _ _
        _ = (q : ℝ) * nm (qr (emb i).1) := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        _ ≤ (ν : ℝ) ^ C' * Real.exp (C' * m) :=
          mul_le_mul hqR (hkf (emb i)).2.2.1 (matrixNorm_nonneg₅ _) (by positivity)
    have hexp : Real.exp (C' * m) ^ Fintype.card J ≤ Real.exp (ν / 2) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h1 : 2 * (Fintype.card J * (C' * m)) ≤ ν := by
        calc 2 * (Fintype.card J * (C' * m)) = 2 * (Fintype.card J * C') * m := by ring
          _ ≤ D * m := Nat.mul_le_mul_right _ hDJ
          _ ≤ ν := hDm
      have h2 : (2 : ℝ) * (Fintype.card J * (C' * m)) ≤ ν := by exact_mod_cast h1
      linarith
    have h1 : |ev (fun I => ((φZ t I : ℤ) : ℝ)) ((Mf (emb i)).map (Int.castRingHom ℝ)) I| ≤
        ‖ev (fun I => ((φZ t I : ℤ) : ℝ)) ((Mf (emb i)).map (Int.castRingHom ℝ))‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ I
    have h2 := norm_ev_le (fun I => ((φZ t I : ℤ) : ℝ)) ((Mf (emb i)).map (Int.castRingHom ℝ))
    have h3 : ‖(fun I => ((φZ t I : ℤ) : ℝ))‖ *
        nm ((Mf (emb i)).map (Int.castRingHom ℝ)) ^ Fintype.card J ≤
        Φ * ((ν : ℝ) ^ (C' * Fintype.card J) * Real.exp (ν / 2)) := by
      apply mul_le_mul hφR _ (pow_nonneg (matrixNorm_nonneg₅ _) _) (by positivity)
      calc nm ((Mf (emb i)).map (Int.castRingHom ℝ)) ^ Fintype.card J
          ≤ ((ν : ℝ) ^ C' * Real.exp (C' * m)) ^ Fintype.card J :=
            pow_le_pow_left₀ (matrixNorm_nonneg₅ _) hnmM _
        _ = (ν : ℝ) ^ (C' * Fintype.card J) * Real.exp (C' * m) ^ Fintype.card J := by
            rw [mul_pow, pow_mul]
        _ ≤ (ν : ℝ) ^ (C' * Fintype.card J) * Real.exp (ν / 2) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have h4 : 2 * (Φ : ℝ) * (ν : ℝ) ^ (C' * Fintype.card J) * Real.exp (ν / 2) < (3 : ℝ) ^ ν := by
      have h5 : (3 : ℝ) ^ ν = Real.exp ((Real.log 3 - 1 / 2) * ν) * Real.exp (ν / 2) := by
        rw [← Real.exp_add, show (Real.log 3 - 1 / 2) * (ν : ℝ) + ν / 2 = ν * Real.log 3 by ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      rw [h5]
      exact mul_lt_mul_of_pos_right hE3 (Real.exp_pos _)
    rw [hmap]
    linarith [h1, h2, h3, h4]
  have hinjψ : Function.Injective ψ := by
    intro i i' h
    have h1 : ∀ t I, ψI i t I = ψI i' t I := by
      intro t I
      have h2 : ((ψI i t I : ℤ) : ZMod (3 ^ ν)) = ((ψI i' t I : ℤ) : ZMod (3 ^ ν)) :=
        congrFun (congrFun h t) I
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
      have h3 := hsize i t I
      have h4 := hsize i' t I
      have hA := abs_lt.mp (show |((ψI i t I : ℤ) : ℝ)| < (3 : ℝ) ^ ν / 2 by linarith)
      have hB := abs_lt.mp (show |((ψI i' t I : ℤ) : ℝ)| < (3 : ℝ) ^ ν / 2 by linarith)
      have h7 : |((ψI i' t I - ψI i t I : ℤ) : ℝ)| < ((3 ^ ν : ℕ) : ℝ) := by
        push_cast; rw [abs_lt]; constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
      have h5 : |ψI i' t I - ψI i t I| < ((3 ^ ν : ℕ) : ℤ) := by exact_mod_cast h7
      have := Int.eq_zero_of_abs_lt_dvd h2 h5
      omega
    have h8 : ∀ t, ev (fun I => ((φZ t I : ℤ) : ℚ)) (emb i).1 =
        ev (fun I => ((φZ t I : ℤ) : ℚ)) (emb i').1 := by
      intro t
      have h9 : ev (w t) (emb i).1 = ev (w t) (emb i').1 := by
        rw [hev, hev]; funext I; rw [h1]
      rw [hwφ, ev_smul_left, ev_smul_left] at h9
      exact smul_right_injective _ (pow_ne_zero _ (by exact_mod_cast hq0)) h9
    have h10 := hinj (Finset.mem_coe.mpr (emb i).2) (Finset.mem_coe.mpr (emb i').2) (funext h8)
    exact hembi (Subtype.ext h10)
  have hcop : q.Coprime (3 ^ ν) := Nat.Coprime.pow_right ν hq3
  have hcarry : ∀ i, ∃ α, Carries j ψ₀ (ψ i) α := by
    intro i
    obtain ⟨Mb, hMb⟩ : ∃ Mb, Mb = (Mf (emb i)).map (Int.castRingHom (ZMod (3 ^ ν))) := ⟨_, rfl⟩
    let u := ZMod.unitOfCoprime q hcop
    have hqu : (q : ZMod (3 ^ ν)) = (u : ZMod (3 ^ ν)) := (ZMod.coe_unitOfCoprime q hcop).symm
    obtain ⟨γ, hγ⟩ : ∃ γ : Mat (ZMod (3 ^ ν)) (g + g),
      γ = ((u⁻¹ : (ZMod (3 ^ ν))ˣ) : ZMod (3 ^ ν)) • Mb := ⟨_, rfl⟩
    have hform : Mbᵀ * StandardAlternatingMatrix₂ (ZMod (3 ^ ν)) g * Mb =
        ((q : ZMod (3 ^ ν)) ^ 2) • StandardAlternatingMatrix₂ (ZMod (3 ^ ν)) g := by
      rw [hMb, ← map_transpose_mul_symplecticForm_mul, integral_similitude_of_smul_symplectic (hkf (emb i)).1 (hMf (emb i)),
        map_smul_symplecticForm]
      simp
    have huu : ((u⁻¹ : (ZMod (3 ^ ν))ˣ) : ZMod (3 ^ ν)) * (u : ZMod (3 ^ ν)) = 1 := Units.inv_mul u
    have hγsp : IsSymplecticMatrix γ := by
      show γᵀ * StandardAlternatingMatrix₂ (ZMod (3 ^ ν)) g * γ = StandardAlternatingMatrix₂ (ZMod (3 ^ ν)) g
      rw [hγ, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hform, smul_smul, hqu]
      have : ((u⁻¹ : (ZMod (3 ^ ν))ˣ) : ZMod (3 ^ ν)) * (u⁻¹ : (ZMod (3 ^ ν))ˣ) *
          (u : ZMod (3 ^ ν)) ^ 2 = 1 := by
        linear_combination (((u⁻¹ : (ZMod (3 ^ ν))ˣ) : ZMod (3 ^ ν)) * (u : ZMod (3 ^ ν)) + 1) * huu
      rw [this, one_smul]
    refine ⟨γ⁻¹, ?_⟩
    unfold Carries
    refine ⟨1, isUnit_one, by rw [one_smul]; exact hγsp.inv, fun t => ?_⟩
    have hunit : γ * γ⁻¹ = 1 :=
      Matrix.mul_nonsing_inv γ ((Matrix.isUnit_iff_isUnit_det γ).mp hγsp.isUnit)
    have hMbγ : Mb = (q : ZMod (3 ^ ν)) • γ := by
      rw [hγ, smul_smul, hqu, Units.mul_inv, one_smul]
    have hψt : ψ i t = ev (fun I => ((φZ t I : ℤ) : ZMod (3 ^ ν))) Mb := by
      rw [hMb]; exact ev_map (Int.castRingHom (ZMod (3 ^ ν))) (φZ t) (Mf (emb i))
    rw [hψt, ev_mul, hMbγ, Matrix.smul_mul, hunit, ev_smul_right, ev_one, one_pow, one_smul]
    funext I
    simp [hψ₀, hwZ, md]
  obtain ⟨S, hSok, hS1⟩ := hν₀ ν hνν₀ (ν ^ C) j X ψ₀ ψ hangle hinjψ hcarry
  obtain ⟨e, he0, he1, hbd⟩ := hC ν hνC S ψ₀ hSok
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
    by_contra hcon; push_neg at hcon; exact he0 (funext hcon)
  have hlow := hS1 e he1 i hi
  have hqA : q ≤ ν ^ (C' * Fintype.card J + C' + 1) :=
    hqν.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hnmν : nm (qr (emb i).1) ≤ Real.exp ν :=
    (hkf (emb i)).2.2.1.trans (Real.exp_le_exp.mpr hC'm)
  have hwW : ∀ t, w t ∈ W := by
    intro t
    have : (fun I => ((φZ t I : ℤ) : ℚ)) ∈ W := by
      rw [← hspan]; exact Submodule.subset_span ⟨t, rfl⟩
    rw [hwφ]; exact W.smul_mem _ this
  have hwA : ∀ t I, |((w t I : ℚ) : ℝ)| ≤ (ν : ℝ) ^ (C' * Fintype.card J + C' + 1) := by
    intro t I
    have h1 : ((w t I : ℚ) : ℝ) = (q : ℝ) ^ Fintype.card J * ((φZ t I : ℤ) : ℝ) := by
      simp [hw, hwZ]
    rw [h1, abs_mul, abs_pow, Nat.abs_cast]
    have hqR : (q : ℝ) ^ Fintype.card J ≤ (ν : ℝ) ^ (C' * Fintype.card J) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hqν) _
    have hΦν : (Φ : ℝ) ≤ ν := by exact_mod_cast hνΦ
    have hν1' : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
    calc (q : ℝ) ^ Fintype.card J * |((φZ t I : ℤ) : ℝ)| ≤ (ν : ℝ) ^ (C' * Fintype.card J) * ν :=
          mul_le_mul hqR ((hΦ t I).trans hΦν) (abs_nonneg _) (by positivity)
      _ = (ν : ℝ) ^ (C' * Fintype.card J + 1) := by rw [pow_succ]
      _ ≤ (ν : ℝ) ^ (C' * Fintype.card J + C' + 1) := pow_le_pow_right₀ hν1' (by omega)
  have hup := hbd (kf (emb i)) (emb i).1 q w (ψI i)
    (by rw [hPk]; exact (hkf (emb i)).2.2.2.1.mono P.sp hr₀.le hm1)
    (hkf (emb i)).1 (hkf (emb i)).2.1 hqA hnmν hwW hwA (hev i)
  have key := le_trans hlow hup
  rw [← Real.exp_zero] at key
  exact absurd (Real.exp_le_exp.mp key) (not_le.mpr (neg_neg_of_pos (Real.exp_pos _)))

end MumfordTateTateForms
