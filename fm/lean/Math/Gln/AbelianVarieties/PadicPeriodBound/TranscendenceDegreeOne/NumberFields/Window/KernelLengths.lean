import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.NumberFields.Window.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PP ValLat PeriodBoundConeSystems.Gw JetModuleSystems.Ww
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
open MumfordTateTateForms.LU (Fr Red)
open scoped ENNReal
namespace LowDistanceReduction
variable {A : Arith} {O ι κ μ : Type} [CommRing O] [Fintype ι] [Fintype κ] [Fintype μ] {P : Nat.Primes} {d : ℕ} {M : FiniteLengthSystem.{0} O} {α : FiniteLengthSystem.Act (GG Name) M}
omit [Fintype ι] in
theorem castMatrix_smul_one [DecidableEq ι] (R : Type) [CommRing R] (q : ℤ) : intCastMatrix₂ R (q • (1 : Matrix ι ι ℤ)) = (q : R) • 1 := by
  ext a c; rw [intCastMatrix₂, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
theorem image_smul_one [DecidableEq ι] {q : ℕ} (h : q ≠ 0) (S : A.M.Sub ι) : Arith.img ((q : ℤ) • (1 : Matrix ι ι ℤ)) S = S := by
  have e : intCastMatrix₂ ℚ ((q : ℤ) • (1 : Matrix ι ι ℤ)) = (q : ℚ) • 1 := castMatrix_smul_one _ _
  have k : ∀ c : ℚ, S.map (c • 1) ≤ S := fun c => (sub_map_smul_le _ _ _).trans (Sub.map_one _).le
  rw [Arith.img, e]
  refine le_antisymm (k _) (le_trans (le_of_eq ?_) (Sub.map_mono _ (k (q : ℚ)⁻¹)))
  rw [Sub.map_map, smul_mul_smul_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 h), one_smul, Matrix.mul_one, Sub.map_one]
theorem tauAt_smul_one [DecidableEq ι] (l : Nat.Primes) {q : ℕ} (h : q ≠ 0) (S : A.M.Sub ι) : A.tauAt l ((q : ℤ) • (1 : Matrix ι ι ℤ)) S = padicValNat l q * lg S := by
  rw [Arith.tauAt_eq, Arith.tauAtE_smul l (Int.natCast_ne_zero.2 h), Arith.tauAtE_split l (mul_one 1), zero_add,
    Arith.img, show intCastMatrix₂ ℚ (1 : Matrix ι _ ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, Sub.map_one, padicValInt.of_nat]
  exact ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (RkLat.val_nonneg S))
theorem cast_mul (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) : intCastMatrix₂ R (s * t) = intCastMatrix₂ R s * intCastMatrix₂ R t :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem tau_two (dg : Degree A) {u u' : Matrix ι ι ℤ} {q : ℕ} (h : q ≠ 0) (e : u * u' = (q : ℤ) • 1) {S : A.M.Sub ι} (w : A.Word S) (l : Nat.Primes) :
    lg (Arith.img u' S) = lg S ∧ A.tauAt l u (S.comap (intCastMatrix₂ ℚ u)) + A.tauAt l u' S = padicValNat l q * lg S := by
  have q0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
  have e₁ : intCastMatrix₂ ℚ u * ((q : ℚ)⁻¹ • intCastMatrix₂ ℚ u') = 1 := by
    rw [Matrix.mul_smul, ← cast_mul, e, castMatrix_smul_one, smul_smul, Int.cast_natCast, inv_mul_cancel₀ q0, one_smul]
  have i : Arith.img u (Arith.img u' S) = S := by rw [Arith.img, Arith.img, Sub.map_map, ← cast_mul, e]; exact image_smul_one h S
  have c : Arith.img u' S = S.comap (intCastMatrix₂ ℚ u) := le_antisymm (Sub.map_le_iff.1 i.le)
    ((Sub.map_eq_comap (mul_eq_one_comm.1 e₁) e₁ S).ge.trans (sub_map_smul_le _ _ _))
  have l₁ : lg (Arith.img u' S) = lg S := le_antisymm (length_map_le₆ _ _) ((congrArg lg i).ge.trans (length_map_le₆ _ _))
  have m := Arith.tauAtE_mul l u u' S
  have k : Arith.ker u (Arith.img u' S) = ⊥ := RkLat.eq_bot_of_val (by
    have := length_eq_map_add_ker (intCastMatrix₂ ℚ u) (Arith.img u' S)
    rw [show (Arith.img u' S).map _ = S from i] at this
    change lg _ ≤ 0
    linarith)
  rw [k, Arith.bar_bot, (A.pl l).T.rel_of_le bot_le, add_zero, e] at m
  refine ⟨l₁, ?_⟩
  rw [← tauAt_smul_one l h, ← c]
  simp only [Arith.tauAt_eq]
  rw [m, ENNReal.toReal_add (Arith.tauAtE_ne_top l (dg.summable _ _ (Arith.word_map _ w))) (Arith.tauAtE_ne_top l (dg.summable _ S w))]
theorem length_map_le_of_ker_le {c : ℝ} (rk : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (θ : Matrix κ ι O), lg ((⊤ : M.Sub ι).map θ : M.Sub κ) = Real.log (cr θ) / c)
    {a : Matrix κ ι O} {u : Matrix μ ι O} (h : ∀ y, a *ᵥ y = 0 → u *ᵥ y = 0) (X : M.Sub ι) : lg (X.map u : M.Sub μ) ≤ lg (X.map a : M.Sub κ) := by
  have e : cr (fromRows a u) = cr a := by
    rw [cr, cr, ← Nat.card_congr (LinearMap.quotKerEquivRange _).toEquiv, ← Nat.card_congr (LinearMap.quotKerEquivRange _).toEquiv,
      show LinearMap.ker (fromRows a u).mulVecLin = LinearMap.ker a.mulVecLin from Submodule.ext fun y => ?_]
    simp only [LinearMap.mem_ker, mulVecLin_apply, fromRows_mulVec]
    exact ⟨fun z => funext fun k => congrFun z (.inl k), fun z => by rw [h y z, z]; exact Sum.elim_zero_zero⟩
  have l : (Sub.comap (fromRows a u) ⊥ : M.Sub ι) ≤ Sub.comap a ⊥ ⊓ Sub.comap u ⊥ := fun y (z : act _ _ y = 0) =>
    ⟨funext fun k => congrFun z (.inl k), funext fun k => congrFun z (.inr k)⟩
  have a₁ := length_eq_map_add_ker (fromRows a u) (⊤ : M.Sub ι)
  have a₂ := length_eq_map_add_ker a (⊤ : M.Sub ι)
  rw [rk, top_inf_eq] at a₁ a₂
  rw [e] at a₁
  have := sub_length_mono (inf_le_inf_left X ((eq_of_le_of_val_le (l.trans inf_le_left) (show lg _ ≤ lg _ by linarith)).ge.trans (l.trans inf_le_right)))
  linarith [length_eq_map_add_ker a X, length_eq_map_add_ker u X]
theorem length_map_sub_le₂ {X Y : M.Sub ι} (h : Y ≤ X) (t : Matrix κ ι O) : lg (X.map t : M.Sub κ) - lg (Y.map t : M.Sub κ) ≤ lg X - lg Y := by
  linarith [length_eq_map_add_ker t X, length_eq_map_add_ker t Y, sub_length_mono (inf_le_inf_right (Sub.comap t ⊥) h)]
variable (w : W0 A P d α)
theorem z_top : w.z ι ⊤ = ⊤ := RkLat.eq_top_of_val (show lg ⊤ ≤ lg _ by rw [w.length_z, length_top_eq, length_top_eq, w.mass, A.mass])
theorem comp_mem_window_of_map_le (f : κ → ι) {S S'} (h : S.map (sel ℚ f) ≤ S') {x} (hx : x ∈ (w.z ι S).1) : x ∘ f ∈ (w.z κ S').1 := by
  have := w.z_map (sel ℤ f) S
  rw [Arith.img, show intCastMatrix₂ O (sel ℤ f) = sel O f from selectionMatrix_map₄ (Int.castRingHom O) f, show intCastMatrix₂ ℚ (sel ℤ f) = sel ℚ f from selectionMatrix_map₄ (Int.castRingHom ℚ) f] at this
  exact (this.trans ((w.z _).monotone h)) (Sub.mem_map_selection_iff.2 ⟨x, hx, rfl⟩)
theorem z_pow (U) : w.z ι (Sub.pow ι U) = (w.z _ U).pow ι := eq_of_le_of_val_le (fun _ hx => Sub.mem_pow.2 fun i =>
  comp_mem_window_of_map_le w (fun _ : Unit => i) ((Sub.map_pow_le _ _).trans (Sub.pow_unit _).le) hx) (show lg _ ≤ lg _ by rw [w.length_z, length_pow₃, length_pow₃, w.length_z])
theorem z_sup {S S' : A.M.Sub ι} (h : A.Word S) (h' : A.Word S') : d * (lg (S ⊔ S') - lg (w.z ι S ⊔ w.z ι S')) ≤
    A.tauAt P (fromCols (1 : Matrix ι ι ℤ) (-1 : Matrix ι ι ℤ)) (Arith.subDirectSum S S') := by
  refine le_trans ?_ (w.d_map _ _ (Arith.word_osum_of_word h h'))
  rw [Arith.img, cast_dif, map_dif]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (sub_length_mono ?_) _) (Nat.cast_nonneg _)
  rintro _ ⟨x, hx, rfl⟩
  refine mem_of_apply_eq₂ (sub_mem (Submodule.mem_sup_left (comp_mem_window_of_map_le w (S := S.oplus S') .inl (Sub.map_le_iff.2 fun y z => Sub.mem_comap_selection_iff.2 z.1) hx))
    (Submodule.mem_sup_right (comp_mem_window_of_map_le w (S := S.oplus S') .inr (Sub.map_le_iff.2 fun y z => Sub.mem_comap_selection_iff.2 z.2) hx))) fun i => ?_
  simp [act_apply, intCastMatrix₂, one_apply, ite_smul, sub_eq_add_neg]
section
variable {M : FiniteLengthSystem.{0} (ZMod (P.1 ^ d))} {α : FiniteLengthSystem.Act (GG Name) M} (w : W0 A P d α) (p : 0 < d)
theorem zmod_exists_unit_mul_prime_pow (x : ZMod (P.1 ^ d)) : ∃ n ≤ d, ∃ u : (ZMod (P.1 ^ d))ˣ, x = u * (P.1 : ZMod (P.1 ^ d)) ^ n := by
  haveI : NeZero (P.1 ^ d) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  by_cases z : x.val = 0
  · exact ⟨d, le_rfl, 1, by rw [← Nat.cast_pow, ZMod.natCast_self, mul_zero, (ZMod.val_eq_zero x).1 z]⟩
  obtain ⟨n, m, c, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd z _ P.2.ne_one
  refine ⟨n, (Nat.pow_le_pow_iff_right P.2.one_lt).1 ((Nat.le_of_dvd (Nat.pos_of_ne_zero z) ⟨m, e⟩).trans x.val_lt.le),
    ZMod.unitOfCoprime m ((P.2.coprime_iff_not_dvd.2 c).symm.pow_right d), ?_⟩
  rw [ZMod.coe_unitOfCoprime, ← Nat.cast_pow, ← Nat.cast_mul, mul_comm, ← e, ZMod.natCast_zmod_val]
include p
theorem length_map_prime_pow {U} (h : A.Word U) {n} (l : n ≤ d) : (⊤ : M.Sub Unit).map (s1 ((P.1 : ZMod _) ^ n)) ⊓ w.z _ U ≤ (w.z _ U).map (s1 ((P.1 : ZMod _) ^ n)) ∧
    d * lg ((w.z _ U).map (s1 ((P.1 : ZMod _) ^ n)) : M.Sub Unit) = (d - n : ℝ) * lg (w.z _ U) := by
  refine pure_of_length_lower_bounds (by rw [← Nat.cast_pow, ZMod.natCast_self]) (fun n _ => ?_) p l
  haveI := Fact.mk P.2
  have a := w.d_map (((P.1 ^ n : ℕ) : ℤ) • (1 : Matrix Unit Unit ℤ)) U h
  rw [image_smul_one (pow_ne_zero _ P.2.ne_zero), tauAt_smul_one _ (pow_ne_zero _ P.2.ne_zero), padicValNat.prime_pow,
    show intCastMatrix₂ _ _ = s1 ((P.1 : ZMod (P.1 ^ d)) ^ n) from by rw [castMatrix_smul_one]; ext; simp] at a
  rw [w.length_z]; linarith
theorem pure_of_word {U} (h : A.Word U) : Pur (w.z _ U) := pure_of_inf_le_map_pow zmod_exists_unit_mul_prime_pow fun _ l => (length_map_prime_pow w p h l).1
theorem length_map_top_eq_log_div (w : W0 A P d α) (θ : Matrix κ ι (ZMod (P.1 ^ d))) : lg ((⊤ : M.Sub ι).map θ : M.Sub κ) = Real.log (cr θ) / (d * Real.log P.1) := by
  haveI : NeZero (P.1 ^ d) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  refine length_map_eq_log_card_range_div zmod_exists_unit_mul_prime_pow (fun n l => ?_) θ
  have t := (length_map_prime_pow (A := A) (P := P) w p (U := ⊤) (Word.top _) l).2
  have q : 0 < Real.log P.1 := Real.log_pos (by exact_mod_cast P.2.one_lt)
  have p' : (0 : ℝ) < d := Nat.cast_pos.2 p
  rw [z_top, length_top_eq, w.mass] at t
  rw [show (Set.range fun y => (P.1 : ZMod (P.1 ^ d)) ^ n * y) = (AddSubgroup.zmultiples ((P.1 ^ n : ℕ) : ZMod (P.1 ^ d)) : Set _) from Set.ext fun x =>
      Iff.trans ⟨fun ⟨y, e⟩ => let ⟨z, e'⟩ := ZMod.intCast_surjective y; ⟨z, by simp [← e, ← e', mul_comm]⟩,
      fun ⟨z, e⟩ => ⟨z, by simp [← e, mul_comm]⟩⟩ AddSubgroup.mem_zmultiples_iff.symm,
    SetLike.coe_sort_coe, Nat.card_zmultiples, ZMod.addOrderOf_coe _ (NeZero.ne _), Nat.gcd_eq_right (pow_dvd_pow _ l), Nat.pow_div l P.2.pos,
    Nat.cast_pow, Real.log_pow, mul_div_mul_right _ _ q.ne', eq_div_iff p'.ne', mul_comm, t, Nat.cast_sub l]
  simp
end
end LowDistanceReduction

end TranscendenceDegreeOne.E
