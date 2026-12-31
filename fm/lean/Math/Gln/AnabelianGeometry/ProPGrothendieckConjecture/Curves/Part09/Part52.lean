import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.PointOverLargerField
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Polynomial Classical
section
variable {G R E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [CommRing R] [Field E] [CharZero E]
  {a : G → R →+* R} (am : ∀ s u x, a s (a u x) = a (s * u) x) (a1 : ∀ x, a 1 x = x) (op : ∀ x, IsOpen {s | a s x = x})
include am a1 op
omit [CompactSpace G] in
theorem pt_lc (x : R) : IsLocallyConstant fun s => a s x := (IsLocallyConstant.iff_exists_open _).2 fun s =>
  ⟨(fun u => s⁻¹ * u) ⁻¹' {s | a s x = x}, (op x).preimage (continuous_const.mul continuous_id), by simp [a1], fun u o => by
    have o : a (s⁻¹ * u) x = x := o
    conv_rhs => rw [← o, am, mul_inv_cancel_left]⟩
theorem pt_orb (x : R) : ∃ S : Finset R, (∀ y, y ∈ S ↔ ∃ s, a s x = y) ∧ ∀ s, (∏ y ∈ S, (X - C y)).map (a s) = ∏ y ∈ S, (X - C y) := by
  have fin := (pt_lc am a1 op x).range_finite
  refine ⟨fin.toFinset, fun y => fin.mem_toFinset, fun s => ?_⟩
  have st : ∀ s, ∀ y ∈ fin.toFinset, a s y ∈ fin.toFinset := fun s y m => by
    rw [Set.Finite.mem_toFinset] at m ⊢
    obtain ⟨u, rfl⟩ := m; exact ⟨s * u, (am ..).symm⟩
  simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  exact Finset.prod_nbij' (a s) (a s⁻¹) (st s) (st s⁻¹) (fun y _ => by rw [am, inv_mul_cancel, a1]) (fun y _ => by rw [am, mul_inv_cancel, a1]) fun _ _ => rfl
theorem exists_mem_eq_comp_act_of_eq_on_fixed (U : Subgroup G) (o : IsOpen (U : Set G)) (φ ψ : R →+* E) (h : ∀ x, (∀ s ∈ U, a s x = x) → ψ x = φ x) : ∃ s ∈ U, ∀ x, ψ x = φ (a s x) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen o).isCompact
  obtain ⟨s, e⟩ := OpenSubgroupCriterionThirdCase.exists_conj_of_eqOn_invariants (G := U) (fun s => a s) (fun s u => am s u) a1 (fun x => (op x).preimage continuous_subtype_val) φ ψ fun x b => h x fun s m => b ⟨s, m⟩
  exact ⟨s, s.2, e⟩
variable (φ : R →+* E) (fr : ∀ s, (∀ x, φ (a s x) = φ x) → s = 1)
include fr
theorem pt_in (U : Subgroup G) (o : IsOpen (U : Set G)) (d : G) (h : ∀ x, (∀ s ∈ U, a s x = x) → φ (a d x) = φ x) : d ∈ U := by
  obtain ⟨s, m, e⟩ := exists_mem_eq_comp_act_of_eq_on_fixed am a1 op U o φ (φ.comp (a d)) h
  rwa [mul_inv_eq_one.1 (fr (d * s⁻¹) fun x => by rw [← am]; exact (e _).trans (by rw [am, mul_inv_cancel, a1]))]
theorem exists_conjugates_distinct_values (x : R) : ∃ (g : R) (n : ℕ), ∀ y, y = g ∨ y = x + n * g → ∀ s, φ (a s y) = φ y → a s y = y := by
  have lc := pt_lc am a1 op
  have di : ∀ x y, ∃ n : ℕ, ∀ s, φ (a s (x + n * y)) = φ (x + n * y) → φ (a s x) = φ x ∧ φ (a s y) = φ y := fun x y => by
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := (Set.infinite_range_of_injective (Nat.cast_injective (R := E))).exists_notMem_finite
      ((lc x).range_finite.image2 (fun u v => -(φ u - φ x) / (φ v - φ y)) (lc y).range_finite)
    refine ⟨n, fun s m => ?_⟩
    simp only [map_add, map_mul, map_natCast] at m
    have o : φ (a s y) = φ y := by
      by_contra o
      refine hn ⟨_, ⟨s, rfl⟩, _, ⟨s, rfl⟩, ?_⟩
      simp only
      rw [div_eq_iff (sub_ne_zero.2 o)]; linear_combination -m
    rw [o] at m
    exact ⟨add_right_cancel m, o⟩
  let U : Subgroup G := ⟨⟨⟨{s | a s x = x}, fun {s u} (b : _ = _) (c : _ = _) => (am ..).symm.trans (by rw [c, b])⟩, a1 x⟩, fun {s} (b : _ = _) => show _ = _ by
    conv_lhs => rw [← b, am, inv_mul_cancel, a1]⟩
  let I := {y // ∀ s ∈ U, a s y = y}
  have : Nonempty I := ⟨⟨x, fun _ m => m⟩⟩
  have cl : ∀ y : I, IsClosed {s | φ (a s y) = φ y} := fun y => ⟨lc y {w | φ w = φ y}ᶜ⟩
  obtain ⟨g, hg⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact' (U := U) (V := fun y : I => {s | φ (a s y) = φ y}) (fun y w => let ⟨n, h⟩ := di y w
    ⟨⟨y + n * w, fun s m => by rw [map_add, map_mul, map_natCast, y.2 s m, w.2 s m]⟩, fun s m => (h s m).1, fun s m => (h s m).2⟩) (fun y => (cl y).isCompact) cl
    fun d m => (op x).mem_nhds (pt_in am a1 op φ fr U (op x) d fun y b => Set.mem_iInter.1 m ⟨y, b⟩)
  obtain ⟨n, h⟩ := di x g
  refine ⟨g, n, ?_⟩
  rintro _ (rfl | rfl) s e
  · exact g.2 s (hg e)
  · rw [map_add, map_mul, map_natCast, g.2 s (hg (h s e).2), show a s x = x from hg (h s e).2]
end
theorem pt_der {G k F E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Field k] [Field F] [Algebra k F] [Field E] [CharZero E] {R V : Subring F} (le : R ≤ V)
    {a : G → R →+* R} (am : ∀ s u x, a s (a u x) = a (s * u) x) (a1 : ∀ x, a 1 x = x) (op : ∀ x, IsOpen {s | a s x = x}) (φ : R →+* E) (fr : ∀ s, (∀ x, φ (a s x) = φ x) → s = 1)
    (iv : ∀ y : R, φ y ≠ 0 → y.1⁻¹ ∈ V) (δ : Derivation k F F) (h : ∀ y : R, (∀ s, a s y = y) → δ y ∈ V) (x : R) : δ x ∈ V := by
  have k1 : ∀ y : R, (∀ s, φ (a s y) = φ y → a s y = y) → δ y ∈ V := fun y g => by
    obtain ⟨S, m, i⟩ := pt_orb am a1 op y
    have e := Finset.mul_prod_erase S (fun y => X - C y) ((m y).2 ⟨1, a1 y⟩)
    have n : φ (eval y (∏ w ∈ S.erase y, (X - C w))) ≠ 0 := by
      rw [eval_prod, map_prod]
      refine Finset.prod_ne_zero_iff.2 fun w o => ?_
      obtain ⟨o, s, rfl⟩ := (Finset.mem_erase.1 o).imp_right (m w).1
      simpa [sub_eq_zero] using fun c => o (g s (Eq.symm c))
    generalize ∏ w ∈ S.erase y, (X - C w) = Q at e n
    generalize ∏ w ∈ S, (X - C w) = P at e i
    have b : δ (eval y P).1 - (eval y P.derivative).1 * δ y ∈ V := by
      rw [derivative_eval, eval_eq_sum, Polynomial.sum, Polynomial.sum, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine sum_mem fun j _ => ?_
      convert mul_mem (pow_mem (le y.2) j) (h (P.coeff j) fun s => by rw [← coeff_map, i]) using 1
      simp; ring
    have n0 : (eval y Q).1 ≠ 0 := fun c => n (by rw [show eval y Q = 0 from Subtype.ext c, map_zero])
    simp only [← e, derivative_mul, eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self, zero_mul, derivative_X_sub_C, one_mul, add_zero, ZeroMemClass.coe_zero, map_zero, zero_sub, neg_mem_iff] at b
    simpa [n0] using mul_mem (iv _ n) b
  obtain ⟨g, n, o⟩ := exists_conjugates_distinct_values am a1 op φ fr x
  simpa using sub_mem (k1 _ (o _ (.inr rfl))) (mul_mem (natCast_mem V n) (k1 _ (o _ (.inl rfl))))
section
variable {B F E : Type} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B] [Field F] [Algebra B F] [FaithfulSMul B F] [Algebra.IsAlgebraic B F] [Field E] {R : Subring F}
  (hR : ∀ w, (∀ U : ValuationSubring F, R ≤ U.toSubring → w ∈ U) → w ∈ R) (hB : ∀ c, algebraMap B F c ∈ R) (φ : R →+* E)
include hR hB
theorem exists_mul_mem_or_inv_mul_mem (w : F) : ∃ b : R, φ b ≠ 0 ∧ (w * b ∈ R ∨ w⁻¹ * b ∈ R) := by
  by_cases w0 : w = 0
  · exact ⟨1, by simp, .inl (by simp [w0])⟩
  obtain ⟨P, p0, e⟩ := Algebra.IsAlgebraic.isAlgebraic (R := B) w
  let _ : NormalizedGCDMonoid B := Nonempty.some inferInstance
  replace e := aeval_primPart_eq_zero p0 e
  have pr := P.isPrimitive_primPart
  generalize P.primPart = P at e pr
  let j := φ.comp ((algebraMap B F).codRestrict R hB)
  obtain ⟨i, hi⟩ : ∃ i, j (P.coeff i) ≠ 0 := by
    by_contra! c
    obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (RingHom.ker j)).principal
    have := pr g ((C_dvd_iff_dvd_coeff _ _).2 fun i => Ideal.mem_span_singleton.1 (hg.le (c i)))
    exact (this.map j).ne_zero (hg.ge (Ideal.mem_span_singleton_self g))
  have co : ∀ i n, (divX^[i] P).coeff n = P.coeff (n + i) := fun i => by
    induction i with
    | zero => simp
    | succ i c => intro n; rw [Function.iterate_succ_apply', coeff_divX, c]; congr 1; ring
  have st : ∀ i, w * aeval w (divX^[i + 1] P) = aeval w (divX^[i] P) - algebraMap B F (P.coeff i) := fun i => by
    conv_rhs => rw [← X_mul_divX_add (divX^[i] P), co, zero_add]
    simp [Function.iterate_succ_apply']
  have m : ∀ i, aeval w (divX^[i] P) ∈ R := fun i => by
    induction i with
    | zero => simp [e]
    | succ i c =>
      refine hR _ fun U l => (U.mem_or_inv_mem w).elim (fun o => ?_) fun o => ?_
      · rw [aeval_eq_sum_range]
        exact sum_mem fun n _ => by rw [Algebra.smul_def]; exact mul_mem (l (hB _)) (pow_mem o n)
      · rw [← inv_mul_cancel_left₀ w0 (aeval w _), st]
        exact mul_mem o (l (sub_mem c (hB _)))
  have m' : ∀ i, w * aeval w (divX^[i] P) ∈ R := fun i => by
    cases i with
    | zero => simp [e]
    | succ i => exact st i ▸ sub_mem (m i) (hB _)
  by_cases c : φ ⟨_, m i⟩ = 0
  · refine ⟨⟨_, m' (i + 1)⟩, fun o => hi ?_, .inr (by simpa [w0] using m (i + 1))⟩
    have : (⟨_, hB (P.coeff i)⟩ : R) = ⟨_, m i⟩ - ⟨_, m' (i + 1)⟩ := Subtype.ext (by simp only [st, AddSubgroupClass.coe_sub, sub_sub_cancel])
    exact (congrArg φ this).trans (by rw [map_sub, c, o, sub_zero])
  · exact ⟨_, c, .inl (m' i)⟩
theorem pt_fr (e : F ≃+* F) (h : ∀ y : R, ∃ m : e y ∈ R, φ ⟨_, m⟩ = φ y) (h' : ∀ y : R, ∃ m : e.symm y ∈ R, φ ⟨_, m⟩ = φ y) :
    (∀ w, e w = w) ∨ ∃ V : ValuationSubring F, V ≠ ⊤ ∧ R ≤ V.toSubring ∧ ∀ w, w ∈ V ↔ e w ∈ V := by
  let S : Subring F :=
    { carrier := {w | ∃ b : R, φ b ≠ 0 ∧ w * b ∈ R}
      one_mem' := ⟨1, by simp⟩
      zero_mem' := ⟨1, by simp⟩
      mul_mem' := fun ⟨c, c0, c1⟩ ⟨d, d0, d1⟩ => ⟨c * d, by simp [c0, d0], by convert mul_mem c1 d1 using 1; push_cast; ring⟩
      add_mem' := fun ⟨c, c0, c1⟩ ⟨d, d0, d1⟩ => ⟨c * d, by simp [c0, d0], by convert add_mem (mul_mem d.2 c1) (mul_mem c.2 d1) using 1; push_cast; ring⟩
      neg_mem' := fun ⟨c, c0, c1⟩ => ⟨c, c0, by simpa using c1⟩ }
  let V := ValuationSubring.ofSubring S fun w => let ⟨b, b0, o⟩ := exists_mul_mem_or_inv_mul_mem hR hB φ w; o.imp (⟨b, b0, ·⟩) (⟨b, b0, ·⟩)
  have k : ∀ e : F ≃+* F, (∀ y : R, ∃ m : e y ∈ R, φ ⟨_, m⟩ = φ y) → ∀ w ∈ V, e w ∈ V := fun e h w ⟨b, b0, o⟩ =>
    ⟨_, (h b).2 ▸ b0, map_mul e w b ▸ (h ⟨_, o⟩).1⟩
  refine (_root_.em (V = ⊤)).imp (fun t w => ?_) fun t => ⟨V, t, fun w m => ⟨1, by simp, by simpa using m⟩, fun w => ⟨k e h w, fun m => e.symm_apply_apply w ▸ k _ h' _ m⟩⟩
  have a : ∀ w : F, ∃ b : R, φ b ≠ 0 ∧ w * b ∈ R := fun w => (t.ge (ValuationSubring.mem_top w) :)
  have i : ∀ y : R, e y = y := fun y => by
    obtain ⟨m, c⟩ := h y
    obtain ⟨b, b0, o⟩ := a (e y - y)⁻¹
    by_contra n
    have : b = (⟨_, m⟩ - y) * ⟨_, o⟩ := Subtype.ext (mul_inv_cancel_left₀ (sub_ne_zero.2 n) _).symm
    exact b0 (by rw [this, map_mul, map_sub, c, sub_self, zero_mul])
  obtain ⟨b, b0, o⟩ := a w
  have := i ⟨_, o⟩
  rw [map_mul, i] at this
  exact mul_right_cancel₀ (fun c => b0 (by rw [show b = 0 from Subtype.ext c, map_zero])) this
end
end ProPGrothendieck.CurveTowers.O
