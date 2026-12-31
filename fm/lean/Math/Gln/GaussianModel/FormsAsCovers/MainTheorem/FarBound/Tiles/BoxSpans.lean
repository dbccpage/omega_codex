import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.BezoutGenerator

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule MulOpposite
open Filter (atTop)
open scoped ENNReal

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {A L : Set F} {a : F} {Γ : Grid K F} {𝔹 : Band K F} {m k T : ℕ} {r δ : ℝ}

namespace Space

variable {𝔸 : Space F} {Y Z : 𝔸.Sub} {γ : Module.End 𝔸.R 𝔸.N}

theorem gc (L) : GaloisConnection (𝔸.mul L) fun Z => ⨅ a ∈ L, Z.comap (𝔸.φ a) := fun _ _ => by simp [times, map_le_iff_le_comap]

theorem mul_mono (l : Y ≤ Z) : 𝔸.mul L Y ≤ 𝔸.mul L Z := (gc L).monotone_l l

theorem mul_sup : 𝔸.mul L (Y ⊔ Z) = 𝔸.mul L Y ⊔ 𝔸.mul L Z := (gc L).l_sup

theorem mul_map (h : ∀ a, Commute γ (𝔸.φ a)) : 𝔸.mul L (Z.map γ) = (𝔸.mul L Z).map γ := by simp only [times, Submodule.map_iSup, map_comm (h _)]

theorem map_le (m : a ∈ L) : Z.map (𝔸.φ a) ≤ 𝔸.mul L Z := le_biSup (Z.map <| 𝔸.φ ·) m

theorem mul_null (h : 𝔸.G Y Z = 0) (L) : 𝔸.G (𝔸.mul L Y) (𝔸.mul L Z) = 0 := 𝔸.G.iSup_eq_zero.2 fun _ => 𝔸.G.iSup_eq_zero.2 fun m => null_mono (null_map h _) (map_le m)

end Space

open Space

set_option maxHeartbeats 600000

namespace Free

section

variable {E : Free Γ} {γ γ' : Module.End E.R E.N}

theorem monic (E : Free Γ) : E.Monic (E.φ Γ.ξ) 1 := ⟨fun a => (Γ.central a).2.map _, fun _ _ => map_le_iff_le_comap.2 fun _ => E.keeps Γ.mem.2, E.step⟩

theorem Monic.pow (h : E.Monic γ m) (e : ℕ) : E.Monic (γ ^ e) (e * m) := by
  induction e with
  | zero => constructor <;> simp [Module.End.one_eq_id, Gauge.eq_zero]; exact fun _ => .one_left _
  | succ e k =>
    refine ⟨fun a => (h.comm a).pow_left _, fun T n => ?_, fun T n => ?_⟩ <;> rw [pow_succ', Module.End.mul_eq_comp, map_comp, Nat.succ_mul, ← add_assoc]
    · grw [k.le, h.le]
    exact E.G.zero_trans (h.lead ..) (null_sup (null_mono (null_map (k.lead T n) γ) (by grw [Submodule.map_sup, h.le T (n + _)])) (E.G.eq_zero le_sup_right))

theorem Monic.divide (h : E.Monic γ m) (T n) : E.G (E.row T (n + m)) (E.row T m ⊔ (E.row T n).map γ) = 0 := by
  induction n with
  | zero => simp [Gauge.eq_zero]
  | succ n k => exact Nat.add_right_comm .. ▸ E.G.zero_trans (h.lead T n) (null_sup (E.G.eq_zero le_sup_right) (null_mono k (sup_le_sup_left (map_mono (E.mono le_rfl n.le_succ)) _)))

theorem Monic.congr (h : E.Monic γ (m + 1)) (comm : ∀ a, Commute γ' (E.φ a)) (low : ∀ T n, (E.row T n).map (γ' - γ) ≤ E.row T (n + m)) : E.Monic γ' (m + 1) := by
  refine ⟨comm, fun T n => ?_, fun T n => null_mono (h.lead T n) (sup_le ?_ le_sup_right)⟩ <;> rintro _ ⟨v, k, rfl⟩
  · simpa using add_mem (E.mono le_rfl (show n + m ≤ n + (m + 1) by omega) (low T n ⟨v, k, rfl⟩)) (h.le T n ⟨v, k, rfl⟩)
  · simpa using sub_mem_sup (mem_map_of_mem (f := γ') k) (E.mono le_rfl (show n + 1 + m ≤ n + (m + 1) by omega) (low T _ ⟨v, k, rfl⟩))

theorem word_ne (E : Free Γ) (h : Γ.IsTame A) (t s Y) : E.G (E.mul A (E.row t s)) Y ≠ ∞ := let ⟨_, l⟩ := h.2 2 (by simp)
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (E.ne_top (times_le.2 fun _ m _ => E.keeps m) _)) ((E.G.anti_right bot_le).trans (l ..))

end

variable (E : Free 𝔹.toGrid)

theorem hi_stable : E.mul 𝔹.ring E.hi ≤ E.hi :=
  times_le.2 fun a p => show E.hi ≤ E.hi.comap (E.φ a) from times_le.2 fun _ q _ m => by simpa [hi] using mem_times (φ := E.φ) (𝔹.ring.mul_mem p q) m

theorem row_le (T n) : E.row T n ≤ E.hi := (le_iSup₂ (f := E.row) T n).trans (le_times 𝔹.ring.one_mem)

theorem central (k : ℕ) (a) : Commute (E.φ (𝔹.y ^ k)) (E.φ a) := ((𝔹.y_central a).pow_left k).map _

theorem word_anti (m : a ∈ 𝔹.ring) (c : ∀ b, Commute a b) : Antitone fun k : ℕ => (E.mul A E.hi).map (E.φ (a ^ k)) := by
  simpa only [map_pow] using map_pow_le ((mul_map fun b => (c b).map E.φ).ge.trans (mul_mono ((map_le m).trans E.hi_stable)))

variable {E}

theorem Grows.mono {r'} (h : E.Grows A k r) (l : r ≤ r') : E.Grows A k r' := fun S p q _ k => h S p q _ (l.trans_lt k)

theorem Grows.div {b} (h : E.Grows A b r) (pos : 0 < m) (l : m * k ≤ b) : E.Grows A k (r / m) := fun S sub fin r' lt => by
  let sh (n : ℕ) (S : E.Sub) := (Finset.range n).sup fun j => S.map (E.φ (𝔹.ξ ^ j))
  have anti := E.word_anti (A := A) 𝔹.y_mem 𝔹.y_central
  have key (j : ℕ) : ∃ S' ≤ E.mul A E.hi, E.G S' ⊥ ≠ ∞ ∧ ∀ n, j * E.G (sh n S) ((E.mul A E.hi).map (E.φ (𝔹.y ^ k))) ≤ E.G (sh n S') ((E.mul A E.hi).map (E.φ (𝔹.y ^ (j * k)))) := by
    induction j with
    | zero => exact ⟨⊥, by simp⟩
    | succ j h =>
      obtain ⟨S', a, b, c⟩ := h
      refine ⟨S' ⊔ S.map (E.φ (𝔹.y ^ (j * k))), sup_le a ((map_mono sub).trans (by simpa [Module.End.one_eq_id] using anti (j * k).zero_le)),
        ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨b, fin⟩) (by grw [E.G.sup_le_add, E.G.map_bot, E.G.anti_right (X := S) bot_le]), fun n => ?_⟩
      have le := anti (Nat.mul_le_mul_right k (j.le_add_right 1))
      dsimp only at le
      rw [← inf_of_le_right le, E.G.inf_right, Nat.cast_succ, add_one_mul]
      refine add_le_add ((c n).trans (E.G.mono_left (Finset.sup_mono_fun fun _ _ => map_mono le_sup_left))) ?_
      rw [← E.G.map_eq ((Module.End.isUnit_iff _).1 ((𝔹.y_unit.pow (j * k)).map E.φ)).1]
      refine E.G.mono (le_inf ?_ (map_mono (Finset.sup_le fun i _ => (map_mono sub).trans ?_))) (by simp only [Nat.succ_mul, pow_add, map_mul, ← map_comp]; rfl)
      · exact map_le_iff_le_comap.2 (Finset.sup_le fun i m => map_le_iff_le_comap.1 (Finset.le_sup_of_le m ((map_comm (E.central ..)).trans_le (map_mono le_sup_right))))
      · simpa [Module.End.one_eq_id] using E.word_anti (A := A) (𝔹.sec_le 𝔹.mem.2) (𝔹.central · |>.2) i.zero_le
  obtain ⟨S', a, b, c⟩ := key m
  filter_upwards [h S' a b (m * r') ((div_lt_iff₀' (by positivity)).1 lt)] with n le
  refine (ENNReal.mul_le_mul_iff_right (by positivity) (ENNReal.natCast_ne_top m)).1 ((c n).trans ((E.G.anti_right (anti l)).trans (le.trans_eq ?_)))
  simp [mul_assoc, ENNReal.ofReal_mul]

end Free

namespace Box

variable (B : Box 𝔹) {Z Z' : B.Sub}

theorem lo_anti {b b' e e'} (p : b ≤ b') (q : e ≤ e') : B.lo b' e' ≤ B.lo b e := sup_le_sup
  (map_pow_le ((mul_map B.monic.comm).ge.trans (mul_mono (by simp only [Submodule.map_iSup]; exact iSup₂_le fun _ _ => le_iSup₂_of_le _ _ (B.monic.le ..)))) q)
  (by simpa only [map_pow] using map_pow_le ((map_le 𝔹.y_mem).trans B.hi_stable) p)

theorem lo_le (b e) : B.lo b e ≤ B.hi := (B.lo_anti b.zero_le e.zero_le).trans (by simp [lo, Module.End.one_eq_id])

@[simp] theorem lo_zero (n) : B.lo n 0 = B.hi ∧ B.lo 0 n = B.hi := by constructor <;> exact (B.lo_le ..).antisymm (by simp [lo, Module.End.one_eq_id])

theorem word_lo (b e) : B.mul A (B.lo b e) = (B.mul A B.hi).map (B.γ ^ e) ⊔ (B.mul A B.hi).map (B.φ (𝔹.y ^ b)) := by
  rw [lo, Space.mul_sup, mul_map (B.monic.pow e).comm, mul_map (B.central b)]

theorem lat_lo (b e) : B.Lat (B.lo b e) := ⟨by grw [word_lo, B.hi_stable]; rfl, B.lo_le .., b, e, le_rfl⟩

theorem lat_hi : B.Lat B.hi := (B.lo_zero 0).1 ▸ B.lat_lo 0 0

theorem spans (k e) : B.G B.hi (B.row (𝔹.reach * k) (e * B.m) ⊔ B.lo k e) = 0 :=
  B.G.zero_trans (B.finite k) <| null_sup (B.G.iSup_eq_zero.2 fun n => B.G.zero_trans (B.G.eq_zero (B.mono le_rfl (n.le_add_right _))) <| null_mono ((B.monic.pow e).divide _ n)
    (sup_le_sup_left (le_sup_of_le_left (map_mono (B.row_le ..))) _)) (B.G.eq_zero (le_sup_of_le_right le_sup_right))

theorem map_lo (j k e) : (B.lo k e).map (B.φ (𝔹.y ^ j)) ≤ B.lo (j + k) e := by
  grw [lo, Submodule.map_sup, map_comm (B.central ..) (g := B.φ _), ← map_comm ((B.monic.pow e).comm _), lo, add_comm, pow_add, map_mul, Module.End.mul_eq_comp, map_comp]
  exact sup_le_sup_right (map_mono (le_sup_right.trans (B.lo_le j 0))) _

theorem length_le (b e) : B.G B.hi (B.lo b e) ≤ .ofReal (𝔹.reach * b * (e * B.m * B.u)) := by
  grw [le_of_null (B.spans b e), B.G.sup_self, B.G.anti_right bot_le, B.vol]; simp [mul_assoc]

namespace Lat

variable {B}

theorem map_le (h : B.Lat Z) (m : a ∈ 𝔹.ring) : Z.map (B.φ a) ≤ Z := (Space.map_le m).trans h.stable

theorem finite (h : B.Lat Z) (k : B.Lat Z') : B.G Z Z' ≠ ∞ := let ⟨b, e, l⟩ := k.lo; ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((B.G.mono h.le l).trans (B.length_le b e))

theorem sup (h : B.Lat Z) (k : B.Lat Z') : B.Lat (Z ⊔ Z') := ⟨Space.mul_sup.trans_le (sup_le_sup h.1 k.1), sup_le h.2 k.2, h.3.imp fun _ => .imp fun _ => le_sup_of_le_left⟩

theorem inf (h : B.Lat Z) (k : B.Lat Z') : B.Lat (Z ⊓ Z') := let ⟨b, e, p⟩ := h.lo; let ⟨c, f, q⟩ := k.lo
  ⟨((gc _).monotone_l.map_inf_le ..).trans (inf_le_inf h.1 k.1), inf_le_of_left_le h.2, b + c, e + f,
    le_inf ((B.lo_anti (by simp) (by simp)).trans p) ((B.lo_anti (by simp) (by simp)).trans q)⟩

theorem spans (h : B.Lat Z) {b e} (l : B.lo b e ≤ Z) : B.G (B.mul A Z) (B.mul A (Z ⊓ B.row (𝔹.reach * b) (e * B.m)) ⊔ B.mul A (B.lo b e)) = 0 := by
  rw [← Space.mul_sup, inf_sup_assoc_of_le _ l]; exact mul_null ((B.G.self_inf ..).trans (B.G.zero_trans (B.G.eq_zero h.le) (B.spans b e))) _

theorem word_ne (h : B.Lat Z) (k : B.Lat Z') (t : 𝔹.IsTame A) : B.G (B.mul A Z) (B.mul A Z') ≠ ∞ := let ⟨_, _, l⟩ := k.lo
  ne_top_of_le_ne_top (B.word_ne t _ _ _) ((B.G.mono (mul_mono h.le) (mul_mono l)).trans ((le_of_null (B.lat_hi.spans (B.lo_le ..))).trans
    ((B.G.sup_self ..).trans_le (B.G.mono_left (mul_mono inf_le_right)))))

end Lat

theorem grows (t : 𝔹.IsTame A) (b) {e} (pos : 0 < e * B.m) : B.Grows A b (B.G.real (B.mul A B.hi) (B.mul A (B.lo b e)) / (e * B.m * B.u)) := fun S sub fin r lt => by
  have u0 := B.pos; have monic := B.monic.pow e
  have box := (ENNReal.ofReal_toReal (B.lat_hi.word_ne (B.lat_lo b e) t)).ge
  rw [← Nat.cast_mul, gt_iff_lt, div_lt_iff₀ (by positivity), Gauge.real] at lt
  have s0 := (B.G (B.mul A B.hi) (B.mul A (B.lo b e))).toReal_nonneg
  generalize ENNReal.toReal _ = s, e * B.m = m at *
  have all := mul_null (B.finite b) A
  rw [Space.mul_sup, mul_map (B.central b), (gc _).l_iSup] at all; rw [word_lo] at box
  have keep {f : Module.End B.R B.N} (c : ∀ a, Commute f (B.φ a)) (l : B.hi.map f ≤ B.hi) : ((B.mul A B.hi).map (B.φ (𝔹.y ^ b))).map f ≤ (B.mul A B.hi).map (B.φ (𝔹.y ^ b)) :=
    (map_comm (c _)).trans_le (map_mono ((mul_map c).ge.trans (mul_mono l)))
  generalize (B.mul A B.hi).map (B.φ (𝔹.y ^ b)) = Y at *
  have own := keep monic.comm (le_sup_left.trans (B.lo_le 0 e))
  set R := fun n => B.mul A (B.row (𝔹.reach * b) n)
  have up : Monotone R := fun _ _ l => mul_mono (B.mono le_rfl l)
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) (m + 2)
  obtain ⟨n₀, step⟩ : ∃ n, B.G (R m) ((R n).map (B.γ ^ e) ⊔ Y) < .ofReal (s + ε) := by
    have mono : Monotone fun n => (R n).map (B.γ ^ e) ⊔ Y := fun _ _ l => sup_le_sup_right (map_mono (up l)) _
    rw [← iInf_lt_iff, ← B.G.iSup_right mono.directed_le (i := 0) (B.word_ne t _ _ _), ← iSup_sup, ← Submodule.map_iSup]
    refine ((B.G.triangle ..).trans (add_le_add ((B.G.mono_left (mul_mono (B.row_le ..))).trans box)
      (null_sup (null_mono (null_map all _) (by grw [Submodule.map_sup, own])) (B.G.eq_zero le_sup_right)).le)).trans_lt ?_
    simpa [ENNReal.ofReal_lt_ofReal_iff_of_nonneg s0]
  obtain ⟨c, near⟩ : ∃ c, B.G S (R c ⊔ Y) < .ofReal ε := by
    rw [← iInf_lt_iff, ← B.G.iSup_right (Y := (R · ⊔ Y)) (up.sup monotone_const).directed_le (i := 0) (ne_top_of_le_ne_top fin (B.G.anti_right bot_le)), ← iSup_sup,
      B.G.zero_trans (B.G.eq_zero sub) all]; simpa
  obtain ⟨C, hC⟩ := WithTop.ne_top_iff_exists.1 (B.word_ne t (𝔹.reach * b) n₀ Y)
  have rows (j : ℕ) : B.G (R (n₀ + j * m)) Y ≤ .ofReal (j * (s + ε) + C) := by
    induction j with
    | zero => simpa using! hC.ge
    | succ j h =>
      have := mul_null (monic.divide (𝔹.reach * b) (n₀ + j * m)) A
      rw [Space.mul_sup, mul_map monic.comm] at this
      rw [Nat.succ_mul, ← add_assoc, Nat.cast_succ, add_one_mul, add_comm _ (s + ε), add_assoc (s + ε), ENNReal.ofReal_add (by positivity) (by positivity)]
      refine (B.G.triangle _ ((R (n₀ + j * m)).map (B.γ ^ e) ⊔ Y) _).trans (add_le_add ?_ ((B.G.sup_self ..).trans_le ((B.G.anti_right own).trans ((B.G.map_le ..).trans h))))
      refine (le_of_null this).trans ((gauge_sup_le le_sup_left).trans (le_trans ?_ step.le))
      exact B.G.anti_right (sup_le_sup_right (map_mono (up (by simp))) _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (((c + m) * (s + ε) + m * C) / ε)] with n big
  refine (B.G.triangle _ (R (n₀ + ((c + n) / m + 1) * m) ⊔ Y) _).trans ?_
  grw [B.G.sup_self, rows, B.G.finsetSup_le, Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal ε), ← ENNReal.ofReal_nsmul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  · refine ENNReal.ofReal_le_ofReal ?_
    grw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ, Nat.cast_div_le]; rw [div_le_iff₀ ε0] at big
    field_simp; push_cast; linarith [mul_le_mul_of_nonneg_left small.le n.cast_nonneg]
  refine fun j mem => (B.G.anti_right ?_).trans ((B.G.map_le ..).trans near.le)
  have p := B.toFree.monic.pow j
  rw [← map_pow] at p; rw [Submodule.map_sup, ← mul_map p.comm]
  exact sup_le_sup (mul_mono ((p.le ..).trans (B.mono le_rfl (by linarith [Nat.lt_div_mul_add (a := c + n) pos, Finset.mem_range.1 mem]))))
    (keep p.comm (B.lat_hi.map_le (pow_mem (𝔹.sec_le 𝔹.mem.2) j)))

end Box

theorem Grid.IsTame.exists_fills (t : 𝔹.IsTame A) (pos : 0 < δ) : ∃ n : ℕ, ∀ ⦃B : Box 𝔹⦄ ⦃b e Z⦄, n ≤ b → n ≤ e * B.m → B.Lat Z → B.lo b e ≤ Z →
    B.G (B.mul A Z) (Z ⊔ B.mul A (B.lo b e)) ≤ .ofReal (δ * b * (e * B.m * B.u)) := by
  obtain ⟨ε, small, ε0 : 0 < ε⟩ := ((((by fun_prop : Continuous fun ε : ℝ => (1 + ε) * ((𝔹.reach + ε) * (1 + ε)) - 𝔹.reach).tendsto' 0 0 (by simp)).eventually_le_const
    pos).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨c, tame⟩ := t.2 (.ofReal (1 + ε)) (by simpa)
  refine ⟨⌈c / ε⌉₊, fun B b e Z p q h l => ?_⟩
  have u0 := B.pos
  refine (le_of_null (h.spans l)).trans ((gauge_sup_le le_sup_right).trans ?_)
  rw [← Nat.cast_mul]
  generalize e * B.m = m at *
  have sub := B.mono ((𝔹.reach * b).le_add_right c) (m.le_add_right c)
  have grow : B.mul (𝔹.sec c c) (Z ⊓ B.row (𝔹.reach * b) m) ≤ Z ⊓ B.row (𝔹.reach * b + c) (m + c) := times_le.2 fun a i v j => ⟨h.stable (mem_times (𝔹.sec_le i) j.1), B.keeps i j.2⟩
  have edge := B.G.inf_right (Z ⊓ B.row (𝔹.reach * b + c) (m + c)) (B.row (𝔹.reach * b) m) ⊥
  rw [inf_bot_eq, inf_assoc, inf_of_le_right sub] at edge
  have a := (B.G.add_of_le (le_times t.1) bot_le).trans_le ((tame B.toSpace _).trans (mul_le_mul' le_rfl (B.G.mono_left grow)))
  rw [add_comm 1 ε, ENNReal.ofReal_add ε0.le zero_le_one, add_mul, ENNReal.ofReal_one, one_mul] at a
  replace a := ENNReal.le_of_add_le_add_right (B.ne_top inf_le_right _) <| (a.trans (add_le_add (mul_le_mul' le_rfl ((B.G.mono_left inf_le_right).trans (B.vol ..).le))
    (edge.trans_le (add_le_add ((B.G.mono_left inf_le_right).trans (B.gauge_row (Nat.le_add_right ..) (Nat.le_add_right ..)).le) le_rfl)))).trans (add_assoc ..).ge
  refine (B.G.anti_right (le_sup_of_le_left inf_le_left)).trans (a.trans ?_)
  rw [Nat.ceil_le, div_le_iff₀ ε0] at p q
  rw [← ENNReal.ofReal_mul ε0.le, ← ENNReal.ofReal_add (by positivity) (mul_nonneg (sub_nonneg.2 (by gcongr <;> simp)) u0.le)]
  have z : (1 + ε) * ((𝔹.reach * b + c) * (m + c) * B.u) ≤ (1 + ε) * ((𝔹.reach * b + b * ε) * (m + m * ε) * B.u) := by gcongr
  exact ENNReal.ofReal_le_ofReal (by push_cast; linarith [mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ b * m * B.u)])

end FormsAsCovers.Summit.Far.Tiles
