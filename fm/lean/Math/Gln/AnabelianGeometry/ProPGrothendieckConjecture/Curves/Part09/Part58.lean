import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part57

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open PowerSeries Finset IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {R : Subalgebra (Qb p) K} {d : Derivation (Qb p) K K} {z : K → ℂ_[p]} {r : K}
theorem tlP.gam (h : tlP R d z r) (zr : ‖z r‖ < 1) : ∃ (k : Type) (_ : Field k) (_ : CharP k p) (Γ : Subring (K × k⟦X⟧)), (∀ G, (0, G) ∈ Γ → G = 0) ∧
    tlN p Γ {b | b ∈ R ∧ ∃ M, isBoundedOnDisc (3 / 2) M (seriesExpansionOfElement d z b)} ∧ (∀ c : Qb p, ‖c‖ ≤ 1 → ∃ γ, (algebraMap _ K c, .C γ) ∈ Γ ∧ (‖c‖ < 1 → γ = 0)) ∧
    (∀ γ, ∃ c : Qb p, ‖c‖ ≤ 1 ∧ (algebraMap _ K c, .C γ) ∈ Γ) ∧ (r, .X) ∈ Γ ∧ (∀ a ∈ R, (∀ n, ‖coeff n (seriesExpansionOfElement d z a)‖ ≤ 1) → ∃ G, (a, G) ∈ Γ) ∧
    (∀ a ∈ R, (∀ n, ‖coeff n (seriesExpansionOfElement d z a - X ^ 2)‖ < 1) → (a, X ^ 2) ∈ Γ) ∧
    ∀ (τ : RingAut K) (g : padicAbsGaloisGroup p), (∀ a ∈ R, τ a ∈ R) → (∀ c, τ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∀ a ∈ R, z (τ a) = g • z a) → (∀ c, ‖c‖ ≤ 1 → ‖g c - c‖ < 1) →
      ‖coeff 1 (seriesExpansionOfElement d z (τ r))‖ ≤ 1 → (∀ n ≥ 2, ‖coeff n (seriesExpansionOfElement d z (τ r))‖ < 1) → ∃ α, ∀ a G, (a, G) ∈ Γ → (τ a, rescale α G) ∈ Γ := by
  obtain ⟨k, _, _, Γ, g1, g2, g3, g4⟩ := exists_reduction_subring_powerSeries p
  have g5 : ∀ f G f', (f, G) ∈ Γ → (∀ n, ‖coeff n (f' - f)‖ < 1) → (f', G) ∈ Γ := fun f G f' m o => by
    obtain ⟨G', m'⟩ := g2 _ fun n => (o n).le
    obtain rfl : G' = 0 := PowerSeries.ext fun n => (g1 _ _ m' n).2.1.1 (o n)
    simpa using Γ.add_mem m m'
  have g6 : ∀ c c' γ, (C c, C γ) ∈ Γ → ‖c' - c‖ < 1 → (C c', C γ) ∈ Γ := fun c c' γ m o => g5 _ _ _ m fun n => by
    rw [← map_sub, coeff_C]; split_ifs <;> simp [o]
  have g7 : ∀ c, ‖c‖ ≤ 1 → ∃ γ, (C c, C γ) ∈ Γ ∧ (‖c‖ < 1 → γ = 0) := fun c o => by
    obtain ⟨G, m⟩ := g2 (C c) fun n => by rw [coeff_C]; split_ifs <;> simp [o]
    have := (g1 _ _ m 0).2
    rw [coeff_zero_C] at this
    exact ⟨_, this.2, this.1.1⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Subring (K × k⟦X⟧), ∀ a G, (a, G) ∈ Δ ↔ a ∈ R ∧ (seriesExpansionOfElement d z a, G) ∈ Γ :=
    ⟨(Γ.comap (h.hom.toRingHom.prodMap (RingHom.id _))).map (R.val.toRingHom.prodMap (RingHom.id _)), fun a G => ⟨by
      rintro ⟨⟨x, y⟩, m, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨x.2, m⟩, fun ⟨m, o⟩ => ⟨(⟨a, m⟩, G), by exact o, by rfl⟩⟩⟩
  refine ⟨k, inferInstance, inferInstance, Δ, fun G m => ?_, fun ι _ a ha a0 => ?_, fun c o => ?_, fun γ => ?_, ?_, fun a m o => ?_, fun a m o => ?_, fun τ g tR tc tz ig t1 t2 => ?_⟩
  · rw [hΔ, show seriesExpansionOfElement d z 0 = 0 from map_zero h.hom] at m
    exact PowerSeries.ext fun n => (g1 _ _ m.2 n).2.1.1 (by simp)
  · choose n hn using fun i => (ha i).2.choose_spec.mx
    obtain ⟨j, hj⟩ := Function.ne_iff.1 a0
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖coeff (n i) (seriesExpansionOfElement d z (a i))‖) ⟨j, mem_univ j⟩
    have mx : ∀ j m, ‖coeff m (seriesExpansionOfElement d z (a j))‖ ≤ ‖coeff (n i) (seriesExpansionOfElement d z (a i))‖ := fun j m => (hn j m).trans (hi j (mem_univ j))
    have x0 : coeff (n i) (seriesExpansionOfElement d z (a i)) ≠ 0 := fun e => h.inj (ha j).1 hj (PowerSeries.ext fun m => by simpa [e] using mx j m)
    obtain ⟨c, -, hc⟩ := exists_algebraic_norm_sub_lt_norm x0
    have c0 : 0 < ‖c‖ := hc ▸ norm_pos_iff.2 x0
    have nc : ∀ j m, ‖coeff m (seriesExpansionOfElement d z (c⁻¹ • a j))‖ = ‖coeff m (seriesExpansionOfElement d z (a j))‖ / ‖c‖ := fun j m => by
      rw [h.smul (ha j).1, coeff_C_mul, norm_mul, PadicComplex.norm_extends, norm_inv, inv_mul_eq_div]
    have : ∀ j, ∃ P : Polynomial k, (seriesExpansionOfElement d z (c⁻¹ • a j), (P : k⟦X⟧)) ∈ Γ := fun j => by
      obtain ⟨G, m⟩ := g2 (seriesExpansionOfElement d z (c⁻¹ • a j)) fun m => by rw [nc, div_le_one c0, hc]; exact mx j m
      obtain ⟨N, hN⟩ := (ha j).2.choose_spec.ev c0
      refine ⟨trunc N G, ?_⟩
      convert m using 2
      ext m'
      rw [Polynomial.coeff_coe, coeff_trunc]
      split_ifs with o
      · rfl
      · exact ((g1 _ _ m m').2.1.1 (by rw [nc, div_lt_one c0]; exact hN _ (not_lt.1 o))).symm
    choose P hP using this
    refine ⟨c⁻¹, inv_ne_zero (norm_pos_iff.1 c0), P, fun e => ?_, fun j => (hΔ _ _).2 ⟨R.smul_mem (ha j).1 _, hP j⟩⟩
    have := (g1 _ _ (hP i) (n i)).2.1.2 (by simp [e])
    rw [nc, ← hc, div_self c0.ne'] at this
    exact lt_irrefl _ this
  · simpa [hΔ, h.con] using g7 c (by simpa using o)
  · obtain ⟨c, m⟩ := g4 γ
    obtain ⟨c', o⟩ := exists_algebraic_norm_sub_lt c one_pos
    have m' := g6 _ c' _ m (by rwa [norm_sub_rev])
    exact ⟨c', by simpa using (g1 _ _ m' 0).1, (hΔ _ _).2 ⟨R.algebraMap_mem _, h.con c' ▸ m'⟩⟩
  · refine (hΔ _ _).2 ⟨h.rm, g5 _ _ _ g3 fun n => ?_⟩
    rw [h.par, add_sub_cancel_right, coeff_C]; split_ifs <;> simp [zr]
  · obtain ⟨G, m'⟩ := g2 _ o
    exact ⟨G, (hΔ _ _).2 ⟨m, m'⟩⟩
  · exact (hΔ _ _).2 ⟨m, g5 _ _ _ (Γ.pow_mem g3 2) o⟩
  obtain ⟨α, ha, -⟩ := g7 _ t1
  have ht : (seriesExpansionOfElement d z (τ r) - C (z (τ r)), C α * X) ∈ Γ := g5 _ _ _ (Γ.mul_mem ha g3) fun n => by
    rcases n with _ | _ | n
    · simp [constantCoeff_seriesExpansionOfElement]
    · simp [coeff_C]
    · simpa [coeff_C, coeff_X] using t2 (n + 1 + 1) (by omega)
  have ig' : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ‖g • x - x‖ < 1 := fun x o => by
    obtain ⟨c, hc⟩ := exists_algebraic_norm_sub_lt x one_pos
    have c1 : ‖c‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max x (-(x - c))
      rw [norm_neg, neg_sub, add_sub_cancel, PadicComplex.norm_extends] at this
      exact this.trans (max_le o hc.le)
    rw [show g • x - x = g • (x - c) + (((g c - c : Qb p) : ℂ_[p]) + -(x - c)) by rw [padicAbsGalois_smul_def, padicAbsGalois_smul_def, map_sub, galoisExtendCompletion_coe, UniformSpace.Completion.coe_sub]; ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_padicAbsGalois_smul]) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (by rw [PadicComplex.norm_extends]; exact ig c c1) (by rwa [norm_neg]))))
  refine ⟨α, fun a G m => ?_⟩
  obtain ⟨m, mG⟩ := (hΔ _ _).1 m
  have hS : ∀ n, (∑ j ∈ range (n + 1), C (g • coeff j (seriesExpansionOfElement d z a)) * (seriesExpansionOfElement d z (τ r) - C (z (τ r))) ^ j, ∑ j ∈ range (n + 1), C (coeff j G) * (C α * X) ^ j) ∈ Γ := fun n => by
    rw [prod_mk_sum]
    refine sum_mem fun j _ => ?_
    rw [← Prod.mk_mul_mk, ← Prod.pow_mk]
    exact Γ.mul_mem (g6 _ _ _ (g1 _ _ mG j).2.2 (ig' _ (g1 _ _ mG j).1)) (Γ.pow_mem ht j)
  obtain ⟨G', m'⟩ := g2 (seriesExpansionOfElement d z (τ a)) fun n => by rw [h.sb tR tc tz m]; exact (g1 _ _ (hS n) n).1
  refine (hΔ _ _).2 ⟨tR _ m, ?_⟩
  convert m' using 2
  ext n
  have := (g1 _ _ (Γ.sub_mem m' (hS n)) n).2.1.1 (by simp only [map_sub, h.sb tR tc tz m n]; simp)
  simp only [map_sub, sub_eq_zero] at this
  rw [this, coeff_rescale]
  simp [mul_pow, ← map_pow, coeff_X_pow, mul_comm]
theorem tlP.mid (h : tlP R d z r) (p2 : p ≠ 2) (zr : ‖z r‖ < 1) {Y : K} (mY : Y ∈ R) {l : Qb p} (l0 : l ≠ 0) (hl : (1 + l) ^ p = 1) {η : ℂ_[p]⟦X⟧} (hf : derivative (R := _) (seriesExpansionOfElement d z Y) = η * seriesExpansionOfElement d z Y)
    (f0 : ‖z Y - 1‖ < ‖(p : ℂ_[p]) * l‖) (h1 : ‖coeff 1 η + 2 * l‖ < ‖(l : ℂ_[p])‖) (hn : ∀ n ≠ 1, ‖coeff n η‖ * 3 ^ (n + 1) < ‖(l : ℂ_[p])‖) {L : IntermediateField (Qb p) K} (rL : r ∈ L)
    (hL : ∀ a ∈ R, a ∈ L → ∃ M, isBoundedOnDisc (3 / 2) M (seriesExpansionOfElement d z a)) {δ : RingAut K} (dL : ∀ a ∈ L, δ a = a) (dY : δ Y = (1 + algebraMap _ K l) * Y) {E : Set K}
    (hE : ∀ e ∈ E, ∃ (N : ℕ) (c : ℕ → K), (∀ j, c j ∈ L) ∧ e = ∑ j ∈ range N, c j * Y ^ j) {w : K} (hw : w = l⁻¹ • (Y - 1)) : ∃ U : ValuationSubring K,
    (∀ c : Qb p, (algebraMap _ K c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ K c) = 1)) ∧ w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ U.valuation (δ w - w - 1) < 1 ∧
    (∀ a ∈ E, a ∈ U → δ a ∈ U ∧ ∀ A, A = Subring.closure ({r, w} ∪ algebraMap (Qb p) K '' {c | ‖c‖ ≤ 1}) → ∃ b ∈ A, ∃ b' ∈ A, U.valuation b = 1 ∧ U.valuation (a * b - b') < 1) ∧
    ∀ (τ : RingAut K) (g : padicAbsGaloisGroup p) (M : ℝ), (∀ a ∈ R, τ a ∈ R) → (∀ c, τ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∀ a ∈ R, z (τ a) = g • z a) → (∀ c, ‖c‖ ≤ 1 → ‖g c - c‖ < 1) →
      (∀ n, ‖coeff 1 (seriesExpansionOfElement d z (τ^[n] r))‖ ≤ M) → (∀ n ≥ 2, ‖coeff n (seriesExpansionOfElement d z (τ r))‖ < 1) → g l = l → (∃ b ∈ L, τ Y = b * Y) → ∀ a ∈ E, a ∈ U → U.valuation (τ (τ a) - a) < 1 := by
  obtain ⟨k, _, _, Γ, fn, N, hc, hs, hr, gi, g2, gt⟩ := h.gam zr
  have l1 := AbsoluteGenusZero.N.norm_lt_one_of_one_add_pow_prime_eq_one hl
  have lc : (l : ℂ_[p]) ≠ 0 := (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 l0
  have lK : algebraMap _ K l ≠ 0 := (map_ne_zero _).2 l0
  have l1' : ‖(l : ℂ_[p])‖ < 1 := by rwa [PadicComplex.norm_extends]
  have hlK : (1 + algebraMap _ K l) ^ p = 1 := by simpa using congrArg (algebraMap _ K) hl
  obtain ⟨s1, s2, s3⟩ := series_estimate_of_derivative_eq p2 l1' (norm_pow_pred_eq_inv_of_one_add_pow_eq_one lc l1' (by simpa [PadicComplex.coe_eq] using congrArg (algebraMap _ ℂ_[p]) hl)) hf (by rwa [constantCoeff_seriesExpansionOfElement]) h1 hn
  have Yw : Y = 1 + algebraMap _ K l * w := by rw [hw, Algebra.smul_def, map_inv₀]; field_simp; ring
  have mw : w ∈ R := hw ▸ R.smul_mem (sub_mem mY (one_mem _)) _
  obtain ⟨W, hW⟩ := gi w mw fun n => by
    rw [hw, h.smul (sub_mem mY (one_mem _)), h.sub mY (one_mem _), h.one, coeff_C_mul, norm_mul, PadicComplex.norm_extends, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 l0)]
    simpa using s1 n
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have eW : W ^ p - W = X ^ 2 := by
    have m1 := sub_mem (one_mem _) (pow_mem mY p)
    have m := g2 _ (R.smul_mem m1 (p * l)⁻¹) fun n => by
      have o : (p : ℂ_[p]) * l ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hp.1.ne_zero) lc
      have := s3 n
      rw [← div_lt_one (norm_pos_iff.2 o), ← norm_div, ← norm_neg] at this
      refine (congrArg norm ?_).trans_lt this
      rw [h.smul m1, h.sub (one_mem _) (pow_mem mY p), h.one, h.pow mY, PadicComplex.coe_eq, map_inv₀, map_mul, map_natCast, ← PadicComplex.coe_eq]
      simp only [map_sub, map_add, coeff_C_mul]
      have := left_ne_zero_of_mul o
      field_simp
      ring
    obtain ⟨γ, ml, o⟩ := hc l l1.le
    rw [o l1, map_zero] at ml
    obtain ⟨q, hq⟩ := AbsoluteGenusZero.N.exists_one_add_mul_pow_prime_pow_eq₂ hp.1 (l := (⟨_, ml⟩ : Γ)) (Subtype.ext (Prod.ext (by simpa using hlK) (by simp))) ⟨_, hW⟩ 0
    replace hq := congrArg (fun x : Γ => x.1.1) hq
    simp at hq
    have := Γ.sub_mem (Γ.add_mem (Γ.sub_mem (Γ.pow_mem hW p) hW) (Γ.mul_mem ml q.2)) m
    refine sub_eq_zero.1 (fn _ ?_)
    convert this using 1
    refine Prod.ext ?_ (by simp)
    have : (p : K) ≠ 0 := by simpa using (map_ne_zero (algebraMap _ K)).2 p0
    simp [Yw, hq, Algebra.smul_def]
    field_simp
    ring
  let B : Subalgebra (Qb p) K :=
    { carrier := {b | (b ∈ R ∧ ∃ M, isBoundedOnDisc (3 / 2) M (seriesExpansionOfElement d z b)) ∧ δ b = b}
      mul_mem' := fun ⟨⟨m, _, o⟩, e⟩ ⟨⟨m', _, o'⟩, e'⟩ => ⟨⟨mul_mem m m', _, h.mul m m' ▸ o.mul (by norm_num) o'⟩, by rw [map_mul, e, e']⟩
      add_mem' := fun ⟨⟨m, _, o⟩, e⟩ ⟨⟨m', _, o'⟩, e'⟩ => ⟨⟨add_mem m m', _, h.add m m' ▸ (o.mono (le_max_left _ _)).add (by norm_num) (o'.mono (le_max_right _ _))⟩, by rw [map_add, e, e']⟩
      algebraMap_mem' := fun c => ⟨⟨R.algebraMap_mem c, _, h.con c ▸ isBoundedOnDisc_C _⟩, dL _ (L.algebraMap_mem c)⟩ }
  have LB : ∀ e ∈ L, ∃ b ∈ B, b ≠ 0 ∧ b * e ∈ B := fun e m => by
    obtain ⟨q, q0, hq⟩ := h.den e
    have qL : Polynomial.aeval r q ∈ L := Algebra.adjoin_le (S := L.toSubalgebra) (Set.singleton_subset_iff.2 rL) (Polynomial.aeval_mem_adjoin_singleton _ _)
    exact ⟨_, ⟨⟨(h.nz q0).1, hL _ (h.nz q0).1 qL⟩, dL _ qL⟩, fun o => (h.nz q0).2 (o ▸ map_zero h.hom), ⟨hq, hL _ hq (mul_mem qL m)⟩, dL _ (mul_mem qL m)⟩
  have YB : Y ^ p ∈ B := ⟨⟨pow_mem mY p, _, h.pow mY p ▸ s2⟩, by rw [map_pow, dY, mul_pow, hlK, one_mul]⟩
  obtain ⟨U, u1, u2, u3, u4, u5, u6⟩ := valuation_apply_apply_sub_lt_one (B := B) (E := E) (δ := δ) p2 fn (fun ι _ a ha => N ι a fun i => (ha i).1) hc hs hr hW eW l1 (fun e m => by
    obtain ⟨n, c, hc, rfl⟩ := hE e m
    let S := Submodule.span B (Set.range fun i : Fin p => w ^ i.1)
    have : ∃ b ∈ B, b ≠ 0 ∧ b * ∑ j ∈ range n, c j * Y ^ j ∈ S := by
      refine sum_induction _ (fun e => ∃ b ∈ B, b ≠ 0 ∧ b * e ∈ S) (fun x y ⟨b, m, o, e⟩ ⟨b', m', o', e'⟩ => ⟨_, mul_mem m m', mul_ne_zero o o', ?_⟩) ⟨1, one_mem _, one_ne_zero, by simp⟩ fun j _ => ?_
      · convert S.add_mem (S.smul_mem ⟨_, m'⟩ e) (S.smul_mem ⟨_, m⟩ e') using 1
        simp only [Subalgebra.smul_def, smul_eq_mul]; ring
      obtain ⟨b, m, o, e⟩ := LB _ (hc j)
      have : Y ^ (j % p) ∈ S := by
        rw [Yw, add_comm, add_pow]
        refine sum_mem fun i hi => ?_
        convert S.smul_mem (algebraMap _ B l ^ i * (j % p).choose i) (Submodule.subset_span ⟨⟨i, (Nat.lt_succ_iff.1 (mem_range.1 hi)).trans_lt (Nat.mod_lt _ hp.1.pos)⟩, rfl⟩) using 1
        simp [Subalgebra.smul_def]; ring
      refine ⟨b, m, o, ?_⟩
      convert S.smul_mem ⟨_, mul_mem e (pow_mem YB (j / p))⟩ this using 1
      simp only [Subalgebra.smul_def, smul_eq_mul]
      rw [mul_assoc (b * c j), ← pow_mul, ← pow_add, Nat.div_add_mod, mul_assoc]
    obtain ⟨b, m, o, e⟩ := this
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 e
    exact ⟨b, m, o, fun i => a i, fun i => (a i).2, ha.symm⟩) (fun c b m => (B.smul_mem m c).2) (by
    apply mul_left_cancel₀ lK
    rw [Yw, map_add, map_mul, map_one, dL _ (L.algebraMap_mem l)] at dY
    linear_combination dY)
  refine ⟨U, u1, u2, u3, u4, u5, fun τ g M tR tc tz ig t1 t2 gl ⟨b, bL, hb⟩ => ?_⟩
  obtain ⟨α, ha⟩ := gt τ g tR tc tz ig (h.t1 tR tc tz t1) t2
  refine u6 τ α ((b - 1) / algebraMap _ K l) ha (LB _ (div_mem (sub_mem bL (one_mem _)) (L.algebraMap_mem l))) ?_
  rw [Yw, map_add, map_mul, map_one, tc, gl] at hb
  field_simp
  linear_combination hb
end ProPGrothendieck.CurveTowers.O
