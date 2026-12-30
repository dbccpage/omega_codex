import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.CuspMatching.OpenKernel.Characters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology IntermediateField PadicInt
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {D A A₁ : CurveWithCusps X} {A' A₁' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)} {V W : X.ValuationRings} {e : X.Au → ℤ_[p]}
theorem exists_padic_kummer_exponent_of_fixed {s : X.Au} (g : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) {t : X.Ω} (t0 : t ≠ 0) (h : s t = t) : ∃ x : ℤ_[p], ∀ m y, y ^ p ^ m = t → s y = X.c (X.ζ m) ^ x.appr m * y := by
  have z := fun m => (X.ep m).1.map_of_injective X.c.injective
  have k : ∀ m (i j : ℕ), (i : ZMod (p ^ m)) = j → X.c (X.ζ m) ^ i = X.c (X.ζ m) ^ j := fun m i j e => by
    rw [pow_eq_pow_mod i (z m).pow_eq_one, pow_eq_pow_mod j (z m).pow_eq_one, (ZMod.natCast_eq_natCast_iff' _ _ _).1 e]
  let T : ℕ → Set ℤ_[p] := fun m => toZModPow m ⁻¹' {a | ∀ y, y ^ p ^ m = t → s y = X.c (X.ζ m) ^ a.val * y}
  have cl : ∀ m, IsClosed (T m) := fun m => ⟨by rw [← Set.preimage_compl]; exact MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m _⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T (fun m x o y e => by
    obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq y hp.out.pos
    rw [map_pow, o y (by rwa [pow_succ', pow_mul]), mul_pow, pow_right_comm, ← map_pow, (X.ep m).2, k m (toZModPow (m + 1) x).val (toZModPow m x).val (by rw [ZMod.natCast_zmod_val, ZMod.natCast_val, cast_toZModPow m _ m.le_succ])]) (fun m => by
    obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ m))
    have w0 : w ≠ 0 := fun o => t0 (by rw [← e, o, zero_pow (NeZero.ne _)])
    obtain ⟨i, -, a⟩ := (z m).eq_pow_of_pow_eq_one (ξ := s w / w) (by rw [div_pow, ← map_pow, e, h, div_self t0])
    refine ⟨i, fun y f => ?_⟩
    obtain ⟨j, -, b⟩ := (z m).eq_pow_of_pow_eq_one (ξ := y / w) (by rw [div_pow, e, f, div_self t0])
    rw [k m _ i (by rw [map_natCast, ZMod.natCast_zmod_val]), ← (eq_div_iff w0).1 b, map_mul, map_pow, mem_Fx_iff_forall_apply_eq.1 g _ ⟨_, rfl⟩, ← (eq_div_iff w0).1 a, mul_left_comm]) (cl 0).isCompact cl
  exact ⟨x, fun m y f => (Set.mem_iInter.1 hx m y f).trans (congrArg (· * y) (k m _ _ (ZMod.natCast_zmod_val _)))⟩
theorem exists_class_eq_mul_on_stabilizer (lv : LevelsRanksParameters) (l1 : L1) (p2 : p ≠ 2) (D : CurveWithCusps X) (v : IsPlaceTrivialOnConstants ℚ_[p] V) : ∃ x : X.Au → ℤ_[p], ∀ e, D.IsPadicClass p e → ∃ c, ∀ s ∈ D.J, s • V = V → e s = c * x s := by
  obtain ⟨t, ρ, b, sh⟩ := ((lv p X p2 D).2.2.2.1 V v).1
  choose! x hx using fun s (m : s ∈ D.J) => exists_padic_kummer_exponent_of_fixed ((go_geo D).1 m) (t := t) (fun o => sh.1 (o ▸ isAlgebraic_zero)) (mem_Fx_iff_forall_apply_eq.1 (sh.2.1 m) t rfl)
  refine ⟨x, fun e h => ?_⟩
  obtain ⟨⟨c, a⟩, d⟩ := (l1 p X p2 D t V ρ b sh).2 p X.ζ e X.ep h
  exact ⟨c, fun s m r => (d c _ a).2 s m _ r (hx s m)⟩
theorem Z0_iff_apply_eq_zero (lv : LevelsRanksParameters) (l1 : L1) (p2 : p ≠ 2) (v : IsPlaceTrivialOnConstants ℚ_[p] V) {s} (m : s ∈ D.J) (r : s • V = V) {f} (a : D.IsPadicClass p f) (b : f s ≠ 0) (h : D.IsPadicClass p e) : D.Z0 V e ↔ e s = 0 := by
  obtain ⟨x, k⟩ := exists_class_eq_mul_on_stabilizer lv l1 p2 D v
  obtain ⟨c, d⟩ := k e h
  obtain ⟨c', d'⟩ := k f a
  exact ⟨fun z => z s m r, fun z u i j => by rw [d u i j, (mul_eq_zero.1 ((d s m r).symm.trans z)).resolve_right (right_ne_zero_of_mul (d' s m r ▸ b)), zero_mul]⟩
theorem Hz_apply_eq_zero_of_mem_K (h : D.IsPadicClass p e) {s} (m : s ∈ D.K) : e s = 0 := by_contra fun o => (h.2.2 _ (isOpen_compl_singleton.mem_nhds (Ne.symm o))).elim fun H a => a.2 s (Subgroup.mem_sInf.1 m H a.1) rfl
theorem class_conj_eq (h : D.IsPadicClass p e) {u w} (a : u ∈ D.J) (b : w ∈ D.J) : e (u * w * u⁻¹) = e w := by
  have := h.1 _ (mul_mem (mul_mem a b) (inv_mem a)) u a
  rw [inv_mul_cancel_right, h.1 _ a _ b] at this
  linear_combination -this
def chF (D : CurveWithCusps X) (V : X.ValuationRings) : CurveWithCusps X := ⟨D.J, {W ∈ D.C | ∀ s ∈ D.J, s • V ≠ W}, D.lv, fun W w => ⟨(D.st W w.1).1, fun s m => ⟨(D.st W w.1).2 s m, fun u a b => w.2 _ (mul_mem (inv_mem m) a) (by rw [mul_smul, b, inv_smul_smul])⟩⟩,
  D.fin.imp fun _ h => ⟨h.1, fun W w => h.2 W w.1⟩⟩
theorem exists_Hz_stabilizer_apply_eq_one (eu : EulerRankExistsUnique) (p2 : p ≠ 2) (v : V ∈ D.C) (h : (chF D V).C.Nonempty) : ∃ e, D.IsPadicClass p e ∧ ∃ s ∈ D.J, s • V = V ∧ e s = 1 :=
  ((eu p X p2 _ h).2 D V rfl (fun o => o.2 1 (one_mem _) (one_smul _ _)) fun W => ⟨fun a => or_iff_not_imp_right.2 fun b => ⟨a, fun s m r => b ⟨s, m, r⟩⟩, fun a => a.elim (·.1) fun ⟨s, m, r⟩ => r ▸ (D.st V v).2 s m⟩).2 p
theorem chF_chF_C_nonempty_of_C4 (h : D.C4) (V W : X.ValuationRings) : (chF (chF D W) V).C.Nonempty := by
  obtain ⟨U, h⟩ := h
  by_contra o
  have k : ∀ Z : X.ValuationRings, ∀ i j, (∃ s ∈ D.J, s • Z = U i) → (∃ s ∈ D.J, s • Z = U j) → i = j := fun Z i j ⟨s, a, b⟩ ⟨u, c, d⟩ => (h i).2 j _ (mul_mem c (inv_mem a)) (by rw [mul_smul, ← b, inv_smul_smul, d])
  have : ∀ i, (∃ s ∈ D.J, s • V = U i) ∨ ∃ s ∈ D.J, s • W = U i := fun i => by_contra fun q => o ⟨U i, ⟨(h i).1, fun s a b => q (.inr ⟨s, a, b⟩)⟩, fun s a b => q (.inl ⟨s, a, b⟩)⟩
  rcases this 0 with a | a <;> rcases this 1 with b | b <;> rcases this 2 with c | c <;> first | exact absurd (k _ _ _ a b) (by decide) | exact absurd (k _ _ _ a c) (by decide) | exact absurd (k _ _ _ b c) (by decide)
theorem exists_mem_J_smul_eq_of_Z0_imp_Z0 (eu : EulerRankExistsUnique) (p2 : p ≠ 2) (h : D.C4) (v : V ∈ D.C) (w : W ∈ D.C) (z : ∀ e, D.IsPadicClass p e → D.Z0 W e → D.Z0 V e) : ∃ s ∈ D.J, s • W = V := by_contra fun o => by
  obtain ⟨e, a, s, m, r, b⟩ := exists_Hz_stabilizer_apply_eq_one (D := chF D W) eu p2 ⟨v, fun s m r => o ⟨s, m, r⟩⟩ (chF_chF_C_nonempty_of_C4 h V W)
  exact one_ne_zero (b.symm.trans (z e ⟨a.1, a.2.1, fun U u => (a.2.2 U u).imp fun H c => ⟨⟨c.1.1, c.1.2.1, fun Z d f => c.1.2.2 Z d fun g => f g.1⟩, c.2⟩⟩
    (fun u i j => Hz_apply_eq_zero_of_mem_K a (Subgroup.mem_sInf.2 fun H c => c.2.2 W (D.st W w).1 (fun g => g.2 1 (one_mem _) (one_smul _ _)) u i j)) s m r))
theorem mem_map_prodComm_iff {s s'} : (s', s) ∈ R.map MulEquiv.prodComm.toMonoidHom ↔ (s, s') ∈ R := Subgroup.mem_map_iff_mem (x := (s, s')) MulEquiv.prodComm.injective
theorem mem_geometric_iff_of_mem_graph (w : A.IsClosedIsomorphismGraph₂ A' n R) {s s'} (m : (s, s') ∈ R) : s ∈ A.J ↔ s' ∈ A'.J :=
  ⟨fun a => ((w.1.nm _ m).2 (res_eq_one_iff_fixes_Cs.2 ((go_geo A).1 a))).2, fun a => ((w.2.1.nm _ (mem_map_prodComm_iff.2 m)).2 (res_eq_one_iff_fixes_Cs.2 ((go_geo A').1 a))).2⟩
theorem exists_Pw_succ_of_Le_left (lv : LevelsRanksParameters) (sb : TransportAlongGraphCoverings) (p2 : p ≠ 2) (w : A.IsClosedIsomorphismGraph₂ A' n R) (l : A.IsCoveringWithSameCusps A₁) : ∃ A₁' R₁, A'.IsCoveringWithSameCusps A₁' ∧ A₁.IsClosedIsomorphismGraph₂ A₁' (n + 1) R₁ ∧ R₁ ≤ R ∧ (HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧ ∀ g ∈ R, g.1 ∈ A₁.J ∨ g.2 ∈ A₁'.J → g ∈ R₁ := by
  obtain ⟨A₁', R₁, a, b, c, z⟩ := (sb p X p2 A X' A' n R w).2.2.2.1 A₁ l
  refine ⟨A₁', R₁, a, b, c, z, fun ⟨s, s'⟩ m o => o.elim (fun o => ?_) fun o => ?_⟩
  · obtain ⟨u, d⟩ := b.1.su s o
    simpa using mul_mem (mem_map_prodComm_iff.1 ((b.2.1.k (s' * u⁻¹)).2 (((lv p X' p2 A').2.1 _ a).1.ge ((w.2.1.k _).1 (mem_map_prodComm_iff.2 (by simpa using mul_mem m (inv_mem (c d)))))))) d
  · obtain ⟨u, d⟩ := b.2.1.su s' o
    rw [mem_map_prodComm_iff] at d
    simpa using mul_mem ((b.1.k (s * u⁻¹)).2 (((lv p X p2 A).2.1 _ l).1.ge ((w.1.k _).1 (by simpa using mul_mem m (inv_mem (c d)))))) d
theorem exists_Pw_succ_of_Le_right (lv : LevelsRanksParameters) (sb : TransportAlongGraphCoverings) (p2 : p ≠ 2) (w : A.IsClosedIsomorphismGraph₂ A' n R) (l : A'.IsCoveringWithSameCusps A₁') : ∃ A₁ R₁, A.IsCoveringWithSameCusps A₁ ∧ A₁.IsClosedIsomorphismGraph₂ A₁' (n + 1) R₁ ∧ R₁ ≤ R ∧ (HyperbolicCurves.HoldsNearIdentity₃ X fun s => ∀ s', (s, s') ∈ R → (s, s') ∈ R₁) ∧ ∀ g ∈ R, g.1 ∈ A₁.J ∨ g.2 ∈ A₁'.J → g ∈ R₁ := by
  obtain ⟨A₁, a, j⟩ := (lv p X p2 A).1 _ ((sb p X p2 A X' A' n R w).2.2.2.2 A₁' l)
  obtain ⟨B, R₁, b, c, d, z, f⟩ := exists_Pw_succ_of_Le_left lv sb p2 w a
  have : B.J = A₁'.J := Subgroup.ext fun s' => ⟨fun m => by
    obtain ⟨s, o⟩ := c.2.1.su s' m
    rw [mem_map_prodComm_iff] at o
    obtain ⟨⟨_, u⟩, ⟨r, q⟩, rfl⟩ := j.le ((mem_geometric_iff_of_mem_graph c o).2 m)
    simpa using A₁'.J.mul_mem (Subgroup.mem_sInf.1 ((w.2.1.k (s' * u⁻¹)).1 (mem_map_prodComm_iff.2 (by simpa using mul_mem (d o) (R.inv_mem r)))) _ l.1) q, fun m => by
    obtain ⟨s, o⟩ := w.2.1.su s' (l.1.1 m)
    rw [mem_map_prodComm_iff] at o
    have := j.ge ⟨_, ⟨o, m⟩, rfl⟩
    exact (mem_geometric_iff_of_mem_graph c (f _ o (.inl this))).1 this⟩
  obtain rfl : B = A₁' := by
    have h := b.2.trans l.2.symm
    cases B; cases A₁'; congr
  exact ⟨A₁, R₁, a, c, d, z, f⟩
end ProPGrothendieck.CurvesOverTowers
