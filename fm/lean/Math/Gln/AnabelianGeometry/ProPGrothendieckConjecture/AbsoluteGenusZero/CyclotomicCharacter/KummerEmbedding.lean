import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.GroupGenus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_norm_sub_nat_div_pow_le_one (x : ℚ_[p]) : ∃ n a : ℕ, ‖x - a / p ^ n‖ ≤ 1 := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ p1
  let z : ℤ_[p] := ⟨p ^ n * x, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hn.le⟩
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (z.appr_spec n)
  have : (p ^ n * x - z.appr n : ℚ_[p]) = p ^ n * t := by
    have := congrArg (fun a : ℤ_[p] => (a : ℚ_[p])) ht
    simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at this
    exact this
  refine ⟨n, z.appr n, ?_⟩
  rw [show x - z.appr n / p ^ n = t by field_simp; linear_combination this]
  exact t.2
theorem padic_eq_zero_of_forall_norm_mul_le_one {x : ℚ_[p]} (h : ∀ c, ‖c * x‖ ≤ 1) : x = 0 := by
  by_contra n
  have := h ((p : ℚ_[p])⁻¹ * x⁻¹)
  rw [mul_assoc, inv_mul_cancel₀ n, mul_one, norm_inv, Padic.norm_p, inv_inv] at this
  exact absurd (by exact_mod_cast this) hp.out.one_lt.not_ge
variable {K : Type} [Field K] {ξ : ℕ → K} (hξ : ∀ n, IsPrimitiveRoot (ξ n) (p ^ n) ∧ ξ (n + 1) ^ p = ξ n)
include hξ
theorem norm_sub_le_one_iff_root_pow_eq (n m a b : ℕ) : ‖(a / p ^ n - b / p ^ m : ℚ_[p])‖ ≤ 1 ↔ ξ n ^ a = ξ m ^ b := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have p1 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have up : ∀ n m, ξ (n + m) ^ p ^ m = ξ n := fun n m => by
    induction m with
    | zero => simp
    | succ m h => rw [pow_succ', pow_mul, ← add_assoc, (hξ _).2, h]
  have x0 : ξ (n + m) ≠ 0 := (hξ _).1.ne_zero (pow_ne_zero _ hp.out.ne_zero)
  rw [← up n m, ← up m n, add_comm m n, ← pow_mul, ← pow_mul, ← div_eq_one_iff_eq (pow_ne_zero _ x0), ← zpow_natCast (ξ _), ← zpow_natCast (ξ _), ← zpow_sub₀ x0,
    (hξ _).1.zpow_eq_one_iff_dvd, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd (p := p),
    show (a / p ^ n - b / p ^ m : ℚ_[p]) = (((p ^ m * a : ℕ) - (p ^ n * b : ℕ) : ℤ) : ℚ_[p]) / p ^ (n + m) by push_cast; field_simp; ring,
    norm_div, norm_pow, Padic.norm_p, div_le_one (by positivity), zpow_neg, zpow_natCast, inv_pow]
theorem exists_addChar_padic_ker_padicInt : ∃ ε : AddChar ℚ_[p] K, (∀ x, ε x = 1 ↔ ‖x‖ ≤ 1) ∧ ∀ n a : ℕ, ε (a / p ^ n) = ξ n ^ a := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  choose n a h using exists_norm_sub_nat_div_pow_le_one (p := p)
  have u : ∀ {x y : ℚ_[p]}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun s t => by
    rw [sub_eq_add_neg]; exact (Padic.nonarchimedean _ _).trans (max_le s (by rwa [norm_neg]))
  have s : ∀ (x : ℚ_[p]) (m b : ℕ), ‖x - b / p ^ m‖ ≤ 1 ↔ ξ (n x) ^ a x = ξ m ^ b := fun x m b => by
    rw [← norm_sub_le_one_iff_root_pow_eq hξ]
    exact ⟨fun o => by simpa using u o (h x), fun o => by convert u (h x) (norm_sub_rev (_ : ℚ_[p]) _ ▸ o) using 2; ring⟩
  refine ⟨⟨fun x => ξ (n x) ^ a x, ((s 0 0 0).1 (by simp)).trans (pow_zero _), fun x y => ?_⟩, fun x => ?_, fun m b => (s _ _ _).1 (by simp)⟩
  · rw [(s x (n x + n y) (a x * p ^ n y)).1 (by convert h x using 3; push_cast; field_simp; ring), (s y (n x + n y) (a y * p ^ n x)).1 (by convert h y using 3; push_cast; field_simp; ring), ← pow_add, ← s]
    convert u (h x) (norm_neg (_ : ℚ_[p]) ▸ h y) using 2
    push_cast; field_simp; ring
  · simpa using (s x 0 0).symm
theorem exists_addChar_eq_mulShift_of_trivial_on_padicInt {ε : AddChar ℚ_[p] K} (k : ∀ x, ε x = 1 ↔ ‖x‖ ≤ 1) (e : ∀ n a : ℕ, ε (a / p ^ n) = ξ n ^ a) (ψ : AddChar ℚ_[p] K) (h : ∀ x, ‖x‖ ≤ 1 → ψ x = 1) : ∃ m, ∀ c, ψ c = ε (c * m) := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have : ∀ n, ∃ a : ℕ, ψ (1 / p ^ n) = ε (a / p ^ n) := fun n => by
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨a, -, o⟩ := (hξ n).1.eq_pow_of_pow_eq_one (ξ := ψ (1 / p ^ n)) (by rw [← AddChar.map_nsmul_eq_pow]; exact h _ (by simp [p0]))
    exact ⟨a, by rw [e, o]⟩
  choose a ha using this
  have q : ∀ x y, ε x = ε y ↔ ‖x - y‖ ≤ 1 := fun x y => by
    rw [← k, AddChar.map_sub_eq_div, div_eq_one_iff_eq (ε.val_isUnit y).ne_zero]
  let S : ℕ → Set ℚ_[p] := fun n => {m | ε (m / p ^ n) = ψ (1 / p ^ n)}
  have c : ∀ n, IsClosed (S n) := fun n => by
    simp only [S, ha, q]
    exact isClosed_le (by fun_prop) continuous_const
  have z : S 0 = Metric.closedBall 0 1 := Set.ext fun m => by simp [S, h 1, k]
  obtain ⟨m, hm⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S (fun n m (o : _ = _) => by
    have := congrArg (· ^ p) o
    simp only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul] at this
    show _ = _
    convert this using 2 <;> field_simp <;> ring) (fun n => ⟨_, (ha n).symm⟩) (z ▸ isCompact_closedBall _ _) c
  have hm := Set.mem_iInter.1 hm
  refine ⟨m, fun x => ?_⟩
  obtain ⟨n, b, o⟩ := exists_norm_sub_nat_div_pow_le_one x
  have := congrArg (· ^ b) (show _ = _ from hm n)
  simp only [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul] at this
  rw [← sub_add_cancel x (b / p ^ n), add_mul, ψ.map_add_eq_mul, ε.map_add_eq_mul, h _ o, (k _).2 (by rw [norm_mul]; exact mul_le_one₀ o (norm_nonneg _) (by simpa [z] using hm 0))]
  convert congrArg (1 * ·) this.symm using 3 <;> ring
theorem exists_injective_kummer_embedding [CharZero K] [IsAlgClosed K] {F : Type} [Field F] [Algebra K F] [IsAlgClosed F] {C : IntermediateField K F} (cv : Cv C ∅) {w : ℕ} (R : (Fin w → ℚ_[p]) → F → Prop)
    (ex : ∀ v, ∃ y, R v y) (sb : ∀ v v' y y', R v y → R v' y' → R (v - v') (y / y')) (pw : ∀ v y, R v y → y ≠ 0 ∧ ∃ n, y ^ p ^ n ∈ C) (kr : ∀ v y, R v y → (y ∈ C ↔ ∀ i, ‖v i‖ ≤ 1))
    (ur : ∀ v y, R v y → ∀ V, IsPlaceTrivialOnConstants K V → ∃ t ∈ C, V.valuation (y * t) = 1) : ∃ E : (Fin w → ℚ_[p]) →ₗ[ℚ_[p]] PadicH1OfSubfield p C, Function.Injective E ∧
    ∀ v y n, R v y → y ^ p ^ n ∈ C → ∀ u, ∃ a : ℕ, ‖(E v).1 u - a / p ^ n‖ ≤ 1 ∧ u.1 y = ξ n ^ a • y := by
  have := cv.2.2.2.1
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap K C).injective
  have : IsAlgClosure C F := ⟨inferInstance, inferInstance⟩
  have : IsGalois C F := ⟨⟩
  obtain ⟨ε, k, e⟩ := exists_addChar_padic_ker_padicInt hξ
  have fx : ∀ (u : Ge C), ∀ z ∈ C, u.1 z = z := fun u z m => u.1.commutes ⟨z, m⟩
  have sm : ∀ (u : Ge C) (c : K) z, u.1 (c • z) = c • u.1 z := fun u c z => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, fx u _ (C.algebraMap_mem c)]
  have rt : ∀ (u : Ge C) y n, y ≠ 0 → y ^ p ^ n ∈ C → ∃ a : ℕ, u.1 y = ξ n ^ a • y := fun u y n y0 m => by
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    obtain ⟨a, -, o⟩ := ((hξ n).1.map_of_injective (algebraMap K F).injective).eq_pow_of_pow_eq_one (ξ := u.1 y / y) (by rw [div_pow, ← map_pow, fx u _ m, div_self (pow_ne_zero _ y0)])
    exact ⟨a, by rw [Algebra.smul_def, map_pow, o, div_mul_cancel₀ _ y0]⟩
  choose Y hY using ex
  have : ∀ (u : Ge C) v, ∃ c : K, ∀ y, R v y → u.1 y = c • y := fun u v => by
    obtain ⟨y0, n, m⟩ := pw _ _ (hY v)
    obtain ⟨a, o⟩ := rt u _ n y0 m
    refine ⟨ξ n ^ a, fun y r => ?_⟩
    rw [← div_mul_cancel₀ y y0, map_mul, o, fx u _ ((kr _ _ (sb _ _ _ _ r (hY v))).2 (by simp)), mul_smul_comm]
  choose χ hχ using this
  have un : ∀ u v c, u.1 (Y v) = c • Y v → χ u v = c := fun u v c o => smul_left_injective K (pw _ _ (hY v)).1 ((hχ u v _ (hY v)).symm.trans o)
  have k1 : ∀ u v, (∀ i, ‖v i‖ ≤ 1) → χ u v = 1 := fun u v o => un _ _ _ (by rw [one_smul, fx u _ ((kr _ _ (hY v)).2 o)])
  let X : Ge C → AddChar (Fin w → ℚ_[p]) K := fun u => ⟨χ u, k1 u 0 (by simp), fun a b => un _ _ _ (by
    have r := sb _ _ _ _ (hY (a + b)) (hY b)
    rw [add_sub_cancel_right] at r
    rw [← div_mul_cancel₀ (Y (a + b)) (pw _ _ (hY b)).1, map_mul, hχ u _ _ r, hχ u _ _ (hY b), smul_mul_smul_comm])⟩
  choose m hm using fun u i => exists_addChar_eq_mulShift_of_trivial_on_padicInt hξ k e ((X u).compAddMonoidHom (AddMonoidHom.single (fun _ => ℚ_[p]) i)) fun x o => k1 u _ fun j => by
    by_cases h : j = i <;> simp [h, o]
  let E : (Fin w → ℚ_[p]) →ₗ[ℚ_[p]] Ge C → ℚ_[p] := LinearMap.pi fun u => Fintype.linearCombination _ (m u)
  have hE : ∀ u v, ε (E v u) = χ u v := fun u v => by
    induction v using Pi.single_induction with
    | zero => simp [k1]
    | single i x => exact (congrArg ε (by simp [E])).trans (hm u i x).symm
    | add a b s t => rw [map_add, Pi.add_apply, ε.map_add_eq_mul, s, t]; exact ((X u).map_add_eq_mul a b).symm
  have hc : ∀ u v c, ‖c * E v u‖ ≤ 1 ↔ u.1 (Y (c • v)) = Y (c • v) := fun u v c => by
    rw [← k, show c * E v u = E (c • v) u by simp, hE]
    exact ⟨fun o => by rw [hχ u _ _ (hY _), o, one_smul], fun o => un _ _ _ (by rw [o, one_smul])⟩
  have mu : ∀ u u' v, χ (u * u') v = χ u v * χ u' v := fun u u' v => un _ _ _ (by
    show u.1 (u'.1 _) = _
    rw [hχ u' _ _ (hY v), sm, hχ u _ _ (hY v), smul_smul, mul_comm])
  have ad : ∀ v u u', E v (u * u') = E v u + E v u' := fun v u u' => sub_eq_zero.1 (padic_eq_zero_of_forall_norm_mul_le_one fun c => by
    rw [← k, show c * (E v (u * u') - (E v u + E v u')) = E (c • v) (u * u') - (E (c • v) u + E (c • v) u') by simp; ring, ε.map_sub_eq_div, hE, mu, ← hE, ← hE, ← ε.map_add_eq_mul]
    exact div_self (ε.val_isUnit _).ne_zero)
  have op : ∀ y : F, IsOpen {u : Ge C | u.1 y = y} := fun y => (stabilizer_isOpen_of_isIntegral y).preimage continuous_subtype_val
  have mem : ∀ v, E v ∈ PadicH1OfSubfield p C := fun v => h1_mem.2 ⟨continuous_iff_continuousAt.2 fun u => Metric.tendsto_nhds.2 fun δ δ0 => by
    obtain ⟨c, c0, lt⟩ := NormedField.exists_norm_lt ℚ_[p] δ0
    filter_upwards [((op (Y (c⁻¹ • v))).preimage (continuous_const_mul u⁻¹)).mem_nhds (show (u⁻¹ * u).1 _ = _ by simp)] with a o
    have := (hc _ v _).2 o
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ c0, mul_one] at this
    rw [← mul_inv_cancel_left u a, ad, dist_eq_norm, add_sub_cancel_left]
    exact this.trans_lt lt, ad v, fun u o => padic_eq_zero_of_forall_norm_mul_le_one fun c => (hc u v c).2 (by
    generalize c • v = v
    obtain ⟨y0, n, m⟩ := pw _ _ (hY v)
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    let φ : Ge C →* Kˣ := MonoidHom.toHomUnits ⟨⟨fun u => χ u v, un _ _ _ (by simp)⟩, fun a b => mu a b v⟩
    have ke : ∀ u, u ∈ φ.ker ↔ u.1 (Y v) = Y v := fun u => ⟨fun o => by rw [hχ u _ _ (hY _), show χ u v = 1 from congrArg Units.val o, one_smul], fun o => Units.ext (un _ _ _ (by simpa using o))⟩
    refine (ke u).1 (Subgroup.mem_sInf.1 o _ ⟨inferInstance, by convert op (Y v) using 1; exact Set.ext ke, ?_, fun V pl _ s hs => ?_⟩)
    · have : φ.range ≤ rootsOfUnity (p ^ n) K := by
        rintro _ ⟨s, rfl⟩
        obtain ⟨a, o⟩ := rt s _ n y0 m
        rw [mem_rootsOfUnity']
        show χ s v ^ _ = 1
        rw [un _ _ _ o, pow_right_comm, (hξ n).1.pow_eq_one, one_pow]
      have := Subgroup.card_dvd_of_le this
      rw [← Subgroup.index_ker, (hξ n).1.card_rootsOfUnity] at this
      obtain ⟨i, -, o⟩ := (Nat.dvd_prime_pow hp.out).1 this
      exact ⟨i, o⟩
    obtain ⟨t, tc, o⟩ := ur _ _ (hY v) V pl
    have := hs _ ((V.valuation_le_one_iff _).1 o.le)
    rw [map_mul, fx s t tc, hχ s _ _ (hY v), Algebra.smul_def, mul_assoc, ← sub_one_mul, map_mul, o, mul_one, ← map_one (algebraMap K F), ← map_sub] at this
    refine Units.ext (sub_eq_zero.1 (by_contra fun n : χ s v - 1 ≠ 0 => ?_))
    have b := (V.valuation_le_one_iff _).2 (pl.2 _ (isAlgebraic_algebraMap (χ s v - 1)⁻¹))
    rw [map_inv₀, map_inv₀, inv_le_one₀ (by simpa [zero_lt_iff, -map_sub] using n)] at b
    exact b.not_gt this)⟩
  refine ⟨E.codRestrict _ mem, (injective_iff_map_eq_zero _).2 fun v o => funext fun i => padic_eq_zero_of_forall_norm_mul_le_one fun c => ?_, fun v y n r m u => ?_⟩
  · obtain ⟨z, hz⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := C) (Y (c • v))).2 fun s => (hc ⟨s, algEquiv_mem_geometricGroup_of_isAlgClosed C s⟩ v c).1 (by
      rw [show E v = 0 from congrArg Subtype.val o]; simp)
    exact (kr _ _ (hY _)).1 ((show z.1 = _ from hz) ▸ z.2) i
  obtain ⟨a, o⟩ := rt u y n (pw _ _ r).1 m
  refine ⟨a, ?_, o⟩
  rw [← k, ε.map_sub_eq_div, e, ← smul_left_injective K (pw _ _ r).1 ((hχ u v y r).symm.trans o), ← hE]
  exact div_self (ε.val_isUnit _).ne_zero
end ProPGrothendieck.AbsoluteGenusZero.N
