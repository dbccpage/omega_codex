import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.PowerSeries.CocycleBound

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions PowerSeries Filter Multiplicative
theorem exists_zc_of_character_ne_one {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {a b : Fin 1 → Q} (hP : ProP p Q) (f : SurfaceActionLimitTower.F2 p a b)
    {n : ℕ} (θ : Q →* ℂ_[p]) (ct : Continuous θ) (o : ∀ y, θ y ^ p ^ n = 1) {y} (ne : θ y ≠ 1) : ∃ c, IsLoopNormalizedCocycle a b n θ c := by
  have ex (v : Fin 1 ⊕ Fin 1 → ℂ_[p]) (hv : ∀ i, ‖v i‖ < 1) : ∃ c : Q → ℂ_[p], Continuous c ∧ (∀ y z, c (y * z) = c y + θ y * c z) ∧ c (a 0) = v (.inl 0) ∧ c (b 0) = v (.inr 0) := by
    obtain ⟨ρ, ⟨r1, r2⟩, -⟩ := r1_main hP (isFreeProPOn_sum_elim f) (σ := Empty) (fun i => !![θ (Sum.elim a b i), v i; 0, 1].map MvPowerSeries.C) fun i k l I => by
      have s := PadicSimpsonCocycles.kf_root (o (Sum.elim a b i))
      have s' : ‖θ (Sum.elim a b i)‖ ≤ 1 := by rw [← sub_add_cancel (θ _) 1]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le s.le norm_one.le)
      rw [Subsingleton.elim I 0, ← Matrix.map_one MvPowerSeries.C (map_zero _) (map_one _), ← Matrix.map_sub _ (map_sub _)]
      have e (x : ℂ_[p]) : (MvPowerSeries.C x : PS p Empty) 0 = x := MvPowerSeries.constantCoeff_C (σ := Empty) x
      rw [Matrix.map_apply, Matrix.map_apply, e, e]
      fin_cases k <;> fin_cases l <;> simp [s, s', hv i, (hv i).le]
    let R := (MvPowerSeries.constantCoeff (σ := Empty) (R := ℂ_[p])).mapMatrix.toMonoidHom.comp ρ
    have g (i) : R (Sum.elim a b i) = !![θ (Sum.elim a b i), v i; 0, 1] := Matrix.ext fun k l => (congrArg (fun M => MvPowerSeries.constantCoeff (M k l)) (congrFun r2 i)).trans (MvPowerSeries.constantCoeff_C (σ := Empty) _)
    have ga : R (a 0) = !![θ (a 0), _; 0, 1] := g (.inl 0)
    have gb : R (b 0) = !![θ (b 0), _; 0, 1] := g (.inr 0)
    have k := mem_of_isClosed_mul_mem_generators hP f {q | R q 0 0 = θ q ∧ R q 1 0 = 0 ∧ R q 1 1 = 1} ((isClosed_eq (r1 0 0 0).1 ct).inter ((isClosed_eq (r1 1 0 0).1 continuous_const).inter (isClosed_eq (r1 1 1 0).1 continuous_const)))
      (by simp) (fun x ⟨i1, i2, i3⟩ y ⟨j1, j2, j3⟩ => by simp [Matrix.mul_apply, i1, i2, i3, j1, j2, j3]) (by simp [ga]) (by simp [gb])
    exact ⟨fun q => R q 0 1, (r1 0 1 0).1, fun y z => by simp [Matrix.mul_apply, (k y).1, (k z).2.2, add_comm], by simp [ga], by simp [gb]⟩
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨c, c1, c2, c3⟩ : ∃ c : Q → ℂ_[p], Continuous c ∧ (∀ y z, c (y * z) = c y + θ y * c z) ∧ c (rel a b) ≠ 0 := by
    by_cases u : θ (a 0) = 1
    · obtain ⟨c, c1, c2, c3, -⟩ := ex (fun _ => p) fun _ => SurfaceGroupOuterActions.A.r1_p
      refine ⟨c, c1, c2, fun z => ne (mem_of_isClosed_mul_mem_generators hP f {q | θ q = 1} (isClosed_eq ct continuous_const) (by simp) (fun x i y j => by simp_all) u ?_ y)⟩
      simpa [cocycle_relator_eq a b θ c2, u, c3, p0, sub_eq_zero] using z
    · obtain ⟨c, c1, c2, c3, c4⟩ := ex (Sum.elim 0 fun _ => p) (by rintro (i | i); exacts [by simp, SurfaceGroupOuterActions.A.r1_p])
      exact ⟨c, c1, c2, by simp [cocycle_relator_eq a b θ c2, u, c3, c4, p0, sub_eq_zero]⟩
  exact ⟨fun q => (c (rel a b))⁻¹ * c q, ct, o, continuous_const.mul c1, inv_mul_cancel₀ c3, fun y z => by simp only [c2]; ring⟩
set_option maxHeartbeats 800000 in
theorem le_P1 : P1 := by
  intro p _ Q _ _ _ _ _ _ a b _ _ hP f _ _ G ch c hG op t h1 h2 h3 h4 h H g mg tg
  have hp := (Fact.out : p.Prime)
  have : CharZero ℂ_[p] := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  obtain ⟨l, m, e, cl, cm, ce, e1, ⟨l1, l2, -, -⟩, fm, mv⟩ := exists_acts_on_characters_by_congruent_matrix hP f
  obtain ⟨N, hN⟩ := mv G (fun g u => (hG g u).1) op
  clear mv op
  obtain ⟨A, ev, a1, a2, -⟩ := exists_evaluation_bounded_powerSeries (p := p)
  have bd := norm_character_cocycle_coeff_le_one₂ hP f t h1 h2 h3 h4 h
  let χ : Q →* A := ch.codRestrict A.toSubmonoid fun q => a1 _ 1 fun n => (bd q _).1
  let d (q) : A := ⟨c q, a1 _ 1 fun n => (bd q _).2⟩
  have cn (F : Q → A) (u : ∀ n, Continuous fun y => coeff n (F y).1) (v : ∀ y n, ‖coeff n (F y).1‖ ≤ 1) (w) (s : ‖w‖ < 1) : Continuous fun y => ev w (F y) :=
    (continuous_tsum (fun n => (u n).mul continuous_const) (summable_geometric_of_lt_one (norm_nonneg _) s) fun n y => by
      rw [Pi.mul_apply, norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (v y n)).congr fun y => (a2 w s _).tsum_eq
  let ψ (z : ℂ_[p]) : Q →* ℂ_[p] := (ev (z - 1) : A →* ℂ_[p]).comp χ
  have xa : ((χ (a 0) - 1 : A) : ℂ_[p]⟦X⟧) = X := (congrArg (· - 1) h1).trans (add_sub_cancel_left _ _)
  have zc (z n) (o : z ^ p ^ n = 1) : (ψ z (a 0) = z ∧ ψ z (b 0) = 1 ∧ Continuous (ψ z) ∧ ∀ y, ψ z y ^ p ^ n = 1) ∧ (z ≠ 1 → IsLoopNormalizedCocycle a b n (ψ z) fun q => (z - 1)⁻¹ * ev (z - 1) (d q)) := by
    have s := PadicSimpsonCocycles.kf_root o
    have u : ψ z (a 0) = z := by
      have := (a2 _ s (χ (a 0) - 1)).unique (by simpa [xa] using hasSum_single (f := fun n : ℕ => coeff n (X : ℂ_[p]⟦X⟧) * (z - 1) ^ n) 1 fun n h => by simp [coeff_X, h])
      rwa [map_sub, map_one, sub_left_inj] at this
    have v : ψ z (b 0) = 1 := (congrArg (ev _) (Subtype.ext h2)).trans (map_one _)
    have w : Continuous (ψ z) := cn χ (fun _ => (t _).1) (fun y _ => (bd y _).1) _ s
    have k := mem_of_isClosed_mul_mem_generators hP f {q | ψ z q ^ p ^ n = 1} (isClosed_eq (w.pow _) continuous_const) (by simp) (fun x i y j => by rw [Set.mem_setOf_eq, map_mul, mul_pow, i, j, one_mul]) (by simp [u, o]) (by simp [v])
    have q (y x) : ev (z - 1) (d (y * x)) = ev (z - 1) (d y) + ψ z y * ev (z - 1) (d x) := by rw [show d (y * x) = d y + χ y * d x from Subtype.ext (h y x), map_add, map_mul]; rfl
    refine ⟨⟨u, v, w, k⟩, fun n1 => ⟨w, k, continuous_const.mul (cn d (fun _ => (t _).2) (fun y _ => (bd y _).2) _ s), ?_, fun y x => by simp only [q]; ring⟩⟩
    simp [cocycle_relator_eq a b (ψ z) (c := fun y => ev (z - 1) (d y)) q, u, v, show d (b 0) = 1 from Subtype.ext h4, sub_ne_zero.2 n1]
  have key (z z' : ℂ_[p]) (k) (o : z ^ p ^ k = 1) (o' : z' ^ p ^ k = 1) (n1 : z ^ p ^ N ≠ 1) (n2 : z' ^ p ^ N ≠ 1) : ev (z - 1) (d (g (a 0))) * (z' - 1) ^ 2 = ev (z' - 1) (d (g (a 0))) * (z - 1) ^ 2 := by
    obtain ⟨y, j, cj, j1, hy⟩ := H (N + 1 + k)
    let S (y) := ∀ (ψ ψ' : Q →* ℂ_[p]) c c', IsLoopNormalizedCocycle a b (N + 1 + k) ψ c → IsLoopNormalizedCocycle a b (N + 1 + k) ψ' c' → ψ y = ψ' y → ψ y ≠ 1 → ∀ e ∈ G, Tr p e → ∀ z z', (c (e z) - c z) * (ψ' z' - 1) = (c' (e z') - c' z') * (ψ z - 1)
    have tr (y) (r) (mr : r ∈ G) (s : S y) : S (r y) := fun ψ ψ' c c' u u' v w e me te z z' => by
      have zz {ψ : Q →* ℂ_[p]} {c : Q → ℂ_[p]} (u : IsLoopNormalizedCocycle a b (N + 1 + k) ψ c) : IsLoopNormalizedCocycle a b (N + 1 + k) (ψ.comp r.toMonoidHom) (c ∘ r) := ⟨u.1.comp (hG r mr).1, fun _ => u.2.1 _, u.2.2.1.comp (hG r mr).1, 
        (congrArg c (hG r mr).2).trans u.2.2.2.1, fun y z => by simp [u.2.2.2.2]⟩
      simpa using s _ _ _ _ (zz u) (zz u') v w (r⁻¹ * e * r) (mul_mem (mul_mem (inv_mem mr) me) mr)
        (fun i ci q => by simpa using te (i.comp (r⁻¹ : MulAut Q).toMonoidHom) (ci.comp (hG _ (inv_mem mr)).1) (r q)) (r⁻¹ z) (r⁻¹ z')
    have dv {α : ℤ_[p]} (n : ¬ (p : ℤ_[p]) ^ (N + 1) ∣ α) : α ∣ p ^ N := by
      obtain ⟨i, -, u⟩ := (dvd_prime_pow PadicInt.prime_p _).1 ((ValuationRing.dvd_total _ _).resolve_left n)
      exact u.dvd.trans (pow_dvd_pow _ (by by_contra q; exact n ((pow_dvd_pow _ (by omega)).trans u.symm.dvd)))
    rw [fm j cj] at j1
    obtain ⟨y, u, v, sy, ny, uv⟩ : ∃ y u v, S y ∧ ¬ (p : ℤ_[p]) ^ (N + 1) ∣ (l y).toAdd ∧ u * (l y).toAdd + v * (m y).toAdd = 1 := by
      by_cases q : (p : ℤ_[p]) ^ (N + 1) ∣ (l y).toAdd
      · obtain ⟨r, mr, hr⟩ := hN 1 0 (p ^ N) 1 (by simp) (by simp) (by simp) dvd_rfl (by simp)
        refine ⟨r y, (j (a 0)).toAdd, (j (b 0)).toAdd - p ^ N * (j (a 0)).toAdd, tr y r mr hy, fun w => ?_, .trans (by rw [(hr y).1, (hr y).2]; ring) j1⟩
        rw [(hr y).1, one_mul, dvd_add_right q, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ PadicInt.prime_p.ne_zero)] at w
        exact PadicInt.prime_p.not_dvd_one (j1 ▸ dvd_add (((dvd_pow_self _ N.succ_ne_zero).trans q).mul_left _) (w.mul_left _))
      · exact ⟨y, _, _, hy, q, j1⟩
    have pd (x : ℤ_[p]) : (p : ℤ_[p]) ^ N ∣ p ^ (N + 1) * x := (pow_dvd_pow _ N.le_succ).mul_right x
    obtain ⟨r, mr, hr⟩ := hN (1 + p ^ (N + 1) * -(u * v)) (p ^ (N + 1) * u ^ 2) (p ^ (N + 1) * -v ^ 2) (1 + p ^ (N + 1) * (u * v)) (by ring) (by simpa using pd _) (pd _) (pd _) (by simpa using pd _)
    have r1 : (l (r y)).toAdd = (l y).toAdd + p ^ (N + 1) * -v := by rw [(hr y).1]; linear_combination (-p ^ (N + 1) * v : ℤ_[p]) * uv
    have r2 : (m (r y)).toAdd = (m y).toAdd + p ^ (N + 1) * u := by rw [(hr y).2]; linear_combination (p ^ (N + 1) * u : ℤ_[p]) * uv
    have : NeZero (p ^ (N + 1 + k)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (N + 1 + k))
    obtain ⟨⟨x1, -, x3, x4⟩, -⟩ := zc ξ _ hξ.pow_eq_one
    let E (s : ℤ_[p]) := ψ ξ (e (ofAdd s))
    have cE : Continuous E := x3.comp ce
    have En (s) (i : ℕ) : E (s * i) = E s ^ i := by simp only [E]; rw [mul_comm, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, map_pow]
    have ln (z) (o : z ^ p ^ k = 1) (n1 : z ^ p ^ N ≠ 1) : ∃ i : ℕ, (∀ q, ψ z q = E (p ^ (N + 1) * i * (l q).toAdd)) ∧ (∀ q, ¬ (p : ℤ_[p]) ^ (N + 1) ∣ (l q).toAdd → ψ z q ≠ 1) ∧ ψ z (a 0) = z ∧ z - 1 ≠ 0 ∧
        IsLoopNormalizedCocycle a b (N + 1 + k) (ψ z) fun q => (z - 1)⁻¹ * ev (z - 1) (d q) := by
      obtain ⟨i, -, hi⟩ := (hξ.pow (pow_pos hp.pos _) (pow_add _ _ _)).eq_pow_of_pow_eq_one o
      have z1 : z ≠ 1 := fun q => n1 (by rw [q, one_pow])
      obtain ⟨⟨y1, y2, y3, -⟩, y4⟩ := zc z (N + 1 + k) (by rw [pow_add, pow_mul', o, one_pow])
      have Ez : E (p ^ (N + 1) * i) = z := by rw [En, ← Nat.cast_pow, ← one_mul ((_ : ℕ) : ℤ_[p]), En, ← hi]; simp only [E, e1, x1]
      have w := mem_of_isClosed_mul_mem_generators hP f {q | ψ z q = E (p ^ (N + 1) * i * (l q).toAdd)} (isClosed_eq y3 (cE.comp (by fun_prop))) (by simp [E])
        (fun x i y j => by simp only [Set.mem_setOf_eq, map_mul, toAdd_mul, mul_add, E, ofAdd_add] at i j ⊢; rw [i, j]) (by simp [l1, y1, Ez]) (by simp [l2, y2, E])
      refine ⟨i, w, fun q s u => n1 ?_, y1, sub_ne_zero.2 z1, y4 z1⟩
      obtain ⟨x, hx⟩ := dv s
      rw [← Ez, ← En, Nat.cast_pow, hx, ← mul_assoc]
      exact PadicInt.denseRange_natCast.induction_on (p := fun x : ℤ_[p] => E (p ^ (N + 1) * i * (l q).toAdd * x) = 1) x (isClosed_eq (cE.comp (by fun_prop)) continuous_const) fun n => by rw [En, ← w q, u, one_pow]
    obtain ⟨i, i1, i2, i3, i4, i5⟩ := ln z o n1
    obtain ⟨i', k1, k2, k3, k4, k5⟩ := ln z' o' n2
    let θ : Q →* ℂ_[p] := ((ψ ξ).comp e).comp (.mk' (fun q => ofAdd ((u * (l q).toAdd + v * (m q).toAdd) * ((p : ℤ_[p]) ^ (N + 1) * (i : ℤ_[p]) * (l y).toAdd) +
      ((l y).toAdd * (m q).toAdd - (m y).toAdd * (l q).toAdd) * ((i' : ℤ_[p]) * (l (r y)).toAdd - (i : ℤ_[p]) * (l y).toAdd))) fun s t => by simp only [map_mul, toAdd_mul, ← ofAdd_add]; congr 1; ring)
    have t1 : ψ z y = θ y := (i1 y).trans (congrArg E (by rw [uv]; ring))
    have t2 : θ (r y) = ψ z' (r y) := ((k1 _).trans (congrArg E (by rw [r1, r2]; linear_combination (-p ^ (N + 1) * i' * ((l y).toAdd + p ^ (N + 1) * -v) : ℤ_[p]) * uv))).symm
    obtain ⟨γ, hγ⟩ := exists_zc_of_character_ne_one hP f θ (cE.comp (by fun_prop)) (fun _ => x4 _) (t1 ▸ i2 y ny)
    have q1 := sy _ _ _ _ i5 hγ t1 (i2 y ny) g mg tg (a 0) y
    have q2 := tr y r mr sy _ _ _ _ hγ k5 t2 (t2 ▸ k2 _ fun w => ny (by rwa [r1, dvd_add_left (dvd_mul_right _ _)] at w)) g mg tg y (a 0)
    simp only [i3, k3, show d (a 0) = 0 from Subtype.ext h3, map_zero, mul_zero, sub_zero] at q1 q2
    refine mul_left_cancel₀ (sub_ne_zero.2 (t1 ▸ i2 y ny : θ y ≠ 1)) ?_
    field_simp at q1 q2
    linear_combination (z' - 1) ^ 2 * q1 + (z - 1) ^ 2 * q2
  have : NeZero (p ^ (N + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (N + 1))
  have ζ1 := hζ.pow_ne_one_of_pos_of_lt (pow_ne_zero N hp.ne_zero) (Nat.pow_lt_pow_right hp.one_lt N.lt_succ_self)
  have ζ0 : ζ - 1 ≠ 0 := sub_ne_zero.2 fun q => ζ1 (by rw [q, one_pow])
  set κ := ev (ζ - 1) (d (g (a 0))) / (ζ - 1) ^ 2
  let Bd (x : A) := ∃ M, ∀ I, ‖(x.1 : PS p Unit) I‖ ≤ M
  have b1 {x y : A} : Bd x → Bd y → Bd (x * y) := fun ⟨_, u⟩ ⟨_, v⟩ => ⟨_, SurfaceGroupOuterActions.B.id_mul u v⟩
  have b2 {x y : A} : Bd x → Bd y → Bd (x - y) := fun ⟨_, u⟩ ⟨_, v⟩ => ⟨_, fun I => (norm_sub_le ((x.1 : PS p Unit) I) ((y.1 : PS p Unit) I)).trans (add_le_add (u I) (v I))⟩
  have b3 {x : A} : Bd x → Bd (κ • x) := fun ⟨_, u⟩ => ⟨_, fun I => (norm_mul κ ((x.1 : PS p Unit) I)).le.trans (mul_le_mul_of_nonneg_left (u I) (norm_nonneg _))⟩
  have b4 (q) : Bd (χ q) := ⟨1, fun I => (bd q I).1⟩
  have bs (q) : Bd (χ q - 1) := b2 (b4 q) (map_one χ ▸ b4 1)
  obtain ⟨W, hW⟩ : ∃ W, W = (χ (a 0 ^ p ^ N) - 1) * (d (g (a 0)) - κ • ((χ (a 0) - 1) * (χ (a 0) - 1))) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : Bd W := hW ▸ b1 (bs _) (b2 ⟨1, fun I => (bd _ I).2⟩ (b3 (b1 (bs _) (bs _))))
  have := bounded_powerSeries_eq_zero_of_roots_of_unity (g := W.1) (fun n => hM (.single () n)) fun z k o => by
    suffices ev (z - 1) W = 0 from this ▸ a2 _ (PadicSimpsonCocycles.kf_root o) W
    rw [hW]
    have u : ev (z - 1) (χ (a 0)) = z := (zc z k o).1.1
    simp only [map_mul, map_sub, map_smul, map_one, map_pow, u, smul_eq_mul]
    by_cases q : z ^ p ^ N = 1
    · rw [q, sub_self, zero_mul]
    · have := key z ζ (k + (N + 1)) (by rw [pow_add, pow_mul, o, one_pow]) (by rw [pow_add, pow_mul', hζ.pow_eq_one, one_pow]) q ζ1
      rw [mul_eq_zero]; right; simp only [κ]; field_simp; linear_combination this
  refine ⟨κ, ?_⟩
  rcases mul_eq_zero.1 (hW.symm.trans (Subtype.ext this)) with q | q
  · have := congrArg (ev (ζ - 1)) q
    rw [map_sub, map_pow, map_pow, show ev (ζ - 1) (χ (a 0)) = ζ from (zc ζ _ hζ.pow_eq_one).1.1, map_one, map_zero, sub_eq_zero] at this
    exact (ζ1 this).elim
  · exact (congrArg Subtype.val (sub_eq_zero.1 q)).trans (congrArg (κ • ·) ((congrArg₂ (· * ·) xa xa).trans (sq _).symm))
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
