import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Lengths

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule
open Filter (atTop)
open Tiles (gauge_sup_le)

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r : ℕ} {D₀ : S.Excess} {f D E G T U V : P → ℝ} {ε : ℝ}

namespace Chart
variable (C : Chart S)

def holo : AddSubmonoid (P → ℝ) where
  carrier := {E | ∃ t : ℕ, E ≤ t • C.A}
  zero_mem' := ⟨0, (zero_nsmul _).ge⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, (add_le_add p q).trans (add_nsmul ..).ge⟩

theorem poles_holo : C.A ∈ C.holo := ⟨1, (one_nsmul _).ge⟩

variable {C}

theorem holo_of_le (h : E ∈ C.holo) (l : D ≤ E := by exact le_of_eq (by module)) : D ∈ C.holo := h.imp fun _ => l.trans

theorem sup_holo : D ∈ C.holo → E ∈ C.holo → D ⊔ E ∈ C.holo
  | ⟨a, p⟩, ⟨b, q⟩ => ⟨a + b, sup_le (p.trans (C.more b)) (q.trans (C.more a))⟩

theorem holo_le {C' : Chart S} : C.A ∈ C'.holo → C.holo ≤ C'.holo := fun h _ ⟨t, l⟩ => holo_of_le (nsmul_mem h t) l

theorem loc_holo {B : Bundle S r D₀} (h : T ∈ C.holo) (l : D ≤ E + T := by exact le_of_eq (by module)) : B.loc C D ≤ B.loc C E :=
  let ⟨t, k⟩ := h; B.loc_le C t (l.trans (add_le_add le_rfl k))

theorem loc_chart {B : Bundle S r D₀} {C' : Chart S} (h : C.A ∈ C'.holo) : B.loc C D ≤ B.loc C' D :=
  iSup_le fun n => (B.row_le_loc C' (E := D + n • C.A) 0).trans (loc_holo (nsmul_mem h n))

variable (C r D₀) in
abbrev strip (B : Bundle S r D₀) (U V E : P → ℝ) (b k : ℕ) (G : P → ℝ) := B.loc C (G + k • E) ⊔ (B.loc C (G + b • U) ⊔ B.loc C (G + b • V))

variable (r D₀) in
theorem exists_strip (u : U ∈ S.cone ⊓ C.holo) (v : V ∈ S.cone ⊓ C.holo) (e : E ∈ S.cone ⊓ C.holo) (apart : ∀ p, U p < 0 → V p < 0 → C.A p ≤ 0) :
    ∃ c ≥ (0 : ℝ), ∀ n : ℕ, ∀ᶠ b in atTop, ∀ (B : Bundle S r D₀) (k : ℕ), b ≤ n * k → B.G (B.loc C 0) (C.strip r D₀ B U V E b k 0) ≤ .ofReal (c * (k * ((b + k) * B.u))) := by
  obtain ⟨t, le⟩ := e.2
  have plus {U} (m : U ∈ S.cone ⊓ C.holo) : U ⊔ 0 ∈ S.cone ⊓ C.holo := ⟨S.sup_mem m.1 (zero_mem _), sup_holo m.2 (zero_mem _)⟩
  obtain ⟨H, h, pos, eq⟩ : ∃ H ∈ S.cone ⊓ C.holo, 0 ≤ H ∧ (r + 1) ^ 2 • (C.A + (U ⊔ 0 + V ⊔ 0)) = H :=
    ⟨_, nsmul_mem (add_mem (show C.A ∈ S.cone ⊓ C.holo from ⟨C.mem, C.poles_holo⟩) (add_mem (plus u) (plus v))) _,
      nsmul_nonneg (add_nonneg C.nonneg (add_nonneg le_sup_right le_sup_right)) _, rfl⟩
  have a₁ := S.nonneg h.1 C.mem; have a₂ := S.nonneg C.mem C.mem
  refine ⟨t * S.dot H C.A + t ^ 2 * S.dot C.A C.A + 1, by positivity, fun N => ?_⟩
  filter_upwards [Filter.eventually_gt_atTop 0, Filter.eventually_forall_ge_atTop.2 (D₀.slow (add_mem h.1 (nsmul_mem C.mem t)) (N.one_div_pos_of_nat (α := ℝ)))] with b b0 slow B k wide
  have k0 := Nat.pos_of_mul_pos_left (b0.trans_le wide)
  replace slow : D₀.lower ((b + k) • H + (k * t) • C.A) ≤ k * (b + k) := by
    refine ((D₀.mono (add_mem (nsmul_mem h.1 _) (nsmul_mem C.mem _)) (S.congr (nsmul_mem C.mem (b * t)))).trans (slow (b + k) le_self_add)).trans ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; norm_cast; linear_combination (b + k) * wide
  have spans : B.loc C 0 ≤ B.row ((b + k) • H + (k * t) • C.A) ⊔ (B.loc C (0 + b • U) ⊔ B.loc C (0 + b • V)) := iSup_le fun n => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 k0
    have more {U V} (u : U ∈ S.cone ⊓ C.holo) (v : V ∈ S.cone ⊓ C.holo) :=
      add_mem (nsmul_mem (add_mem C.mem (plus v).1) (b + k + 1)) (add_mem (nsmul_mem (plus u).1 (k + 1)) (nsmul_mem u.1 b))
    have key := B.spans C (W := (b + (k + 1)) • (C.A + (U ⊔ 0 + V ⊔ 0))) (U := b • (U ⊔ 0 - U)) (V := b • (V ⊔ 0 - V)) (nsmul_mem C.mem ((k + 1) * t))
      (S.congr (add_mem (nsmul_mem C.mem (b + k)) (nsmul_mem (add_mem (plus u).1 (plus v).1) (b + k + 1)))) (S.congr (more u v)) (S.congr (more v u)) (funext fun p => by
        have a : 0 ≤ C.A p := C.nonneg p
        have x {x : ℝ} : 0 ≤ b • (max x 0 - x) ∧ (0 ≤ x → b • (max x 0 - x) = 0) := ⟨nsmul_nonneg (by simp) b, by simp +contextual⟩
        have := apart p; have := @x (U p); have := @x (V p)
        change min (C.A p) (min (b • (max (U p) 0 - U p)) (b • (max (V p) 0 - V p))) = 0
        generalize b • (max (U p) 0 - U p) = x, b • (max (V p) 0 - V p) = y at *
        grind only [= min_def]) n
    rw [smul_comm, eq] at key
    have holo := add_mem (nsmul_mem h.2 (b + k + 1)) (nsmul_mem C.poles_holo ((k + 1) * t + n))
    refine (B.mono (add_le_add (add_nonneg (nsmul_nonneg pos _) (nsmul_nonneg C.nonneg _)) le_rfl)).trans (key.trans (sup_le_sup_left (sup_le_sup ?_ ?_) _))
    · exact (B.row_le_loc C 0 (le_add_of_nonneg_right (nsmul_nonneg C.nonneg 0))).trans
        (loc_holo holo ((le_add_of_nonneg_right (nsmul_nonneg (le_sup_right (a := U)) b)).trans_eq (by module)))
    · exact (B.row_le_loc C 0 (le_add_of_nonneg_right (nsmul_nonneg C.nonneg 0))).trans
        (loc_holo holo ((le_add_of_nonneg_right (nsmul_nonneg (le_sup_right (a := V)) b)).trans_eq (by module)))
  have low : B.row ((b + k) • H + k • E) ≤ B.loc C (0 + k • E) := (B.row_le_loc C (E := (b + k) • H + k • E) 0).trans (loc_holo (nsmul_mem h.2 (b + k)))
  refine (B.G.mono_left spans).trans ((gauge_sup_le le_sup_right).trans ((B.G.anti_right (le_sup_of_le_left low)).trans
    ((B.gauge_rows (add_mem (nsmul_mem h.1 _) (nsmul_mem e.1 _)) (add_mem (nsmul_mem h.1 _) (nsmul_mem C.mem _))
      (add_le_add le_rfl ((nsmul_le_nsmul_right le k).trans (mul_smul ..).ge))).trans (ENNReal.ofReal_le_ofReal ?_))))
  have a₅ := S.nonneg h.1 e.1; have a₆ := S.nonneg e.1 e.1; have := B.pos
  grw [D₀.le, slow]
  simp only [map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, S.comm _ H]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 k0
  simp only [nsmul_eq_mul]; push_cast
  rw [← sub_nonneg]; ring_nf; positivity

theorem exists_gens (B : Bundle S r D₀) (flat : G ∈ C.flat) : ∃ x : Fin (r + 1) → Module.End B.R B.N, (∀ i a, Commute (x i) (B.φ a)) ∧
    (∀ i D, (B.loc C D).map (x i) ≤ B.loc C (G + D)) ∧ ∀ D ∈ S.cone, B.loc C (G + D) ≤ ⨆ i, (B.loc C D).map (x i) := by
  obtain ⟨t, dom⟩ := flat
  obtain ⟨x, -, central, keeps, onto⟩ := B.axes dom.1
  exact ⟨x, central, fun i D => (B.natural_loc _ (central i) (keeps i) D).trans (B.loc_le _ t), fun D m => iSup_le fun n => (B.mono (C.more t)).trans
    ((onto _ (nsmul_mem dom.2 (r + 1)) (C.more (2 * t * (r + 1))) _ (add_mem m (add_mem dom.1 (nsmul_mem C.mem n)))).trans
      (iSup_mono fun _ => map_mono (B.row_le_loc _ (n + 2 * t * (r + 1)))))⟩

end Chart

namespace Cross
open Chart
variable (X : Cross S f) {C : Chart S}

variable (r D₀) in
theorem exists_edge (e : E ∈ S.cone ⊓ X.holo) : ∃ c ≥ (0 : ℝ), ∀ n : ℕ, ∀ᶠ b in atTop, ∀ (B : Bundle S r D₀) (k : ℕ), b ≤ n * k → ∀ G ∈ X.flat,
    B.G (X.hi B G) (X.hi B (G + k • E) ⊔ X.lo B b b G) ≤ .ofReal (c * (k * ((b + k) * B.u))) := by
  have one := nsmul_mem X.poles_holo 1
  refine (exists_strip r D₀ ⟨X.band.2, holo_of_le one (sub_le_self _ X.U_nonneg)⟩ ⟨X.fibre.2, holo_of_le one (sub_le_self _ X.z_nonneg)⟩ e fun p => ?_).imp
    fun c => .imp_right fun h n => (h n).mono fun b h B k wide G flat => le_trans ?_ (h B k wide)
  · have := congrFun X.apart p
    rw [one_nsmul]; dsimp at this ⊢; grind only [= min_def]
  exact (twist_le B (((B.natural_loc _).add (k • E)).sup (X.natural_lo B)) (fun _ n => sup_le_sup (B.loc_le _ n) (X.lo_le_lo B n)) (fun _ => le_sup_right) flat).trans
    (B.G.anti_right (sup_le_sup_left (sup_le_sup (B.loc_le _ b) (B.loc_le _ b)) _))

theorem twisted_spans (B : Bundle S r D₀) (d : D ∈ S.cone) (k m : ℕ) : X.hi B D ≤ B.row (X.poles r k + (D + m • f)) ⊔ X.lo B k m D := by
  induction m with
  | zero => exact le_sup_of_le_right (le_sup_of_le_right (by simp))
  | succ m h =>
  have spans : X.Spans r k 1 (X.poles r k + (D + m • (f - X.z))) := .add (by simp [Spans, poles, -nsmul_eq_mul]) (add_mem d (nsmul_mem X.fast.2.1 m))
  have f0 := X.fast.2.2.1; have z0 := nsmul_nonneg X.z_nonneg m
  refine h.trans (sup_le (le_sup_of_le_left (B.mono (by grw [nsmul_le_nsmul_left f0 m.le_succ]))) (sup_le (le_sup_of_le_right le_sup_left)
    ((spans.down B ((r + 1) ^ 2 * (k + 1 + 1) + m) ?_ ?_).trans (sup_le_sup (B.mono ?_) (sup_le_sup (X.hi_mono B (by grw [← z0, sub_zero])) (B.loc_le _ 0))))))
  · exact (le_add_of_nonneg_right (add_nonneg (nsmul_nonneg f0 m) (nsmul_nonneg X.nonneg ((r + 1) ^ 2 * (k + 1 + 1))))).trans_eq (by unfold poles; module)
  · exact (le_add_of_nonneg_right (nsmul_nonneg (sub_nonneg.2 X.fast.2.2.2) m)).trans_eq (by unfold poles; module)
  exact (le_add_of_nonneg_right (add_nonneg z0 f0)).trans_eq (by module)

variable (r D₀) in
theorem eventually_nil (h : V ∈ X.holo) (nil : ∃ c : ℕ, ∀ p, 0 < X.U p → 0 < X.z p → min (X.U p) (X.z p) + c * V p ≤ 0) :
    ∀ᶠ c : ℕ in atTop, ∀ (B : Bundle S r D₀) ⦃a b : ℕ⦄, c * a ≤ b → X.hi B (b • V) ≤ X.lo B a a 0 := by
  obtain ⟨c, nil⟩ := nil
  have both : X.U ⊓ X.z + c • V ∈ X.holo := holo_of_le (sup_holo (nsmul_mem h c) (zero_mem _)) fun p => by
    have := nil p
    simp only [Pi.add_apply, Pi.inf_apply, Pi.sup_apply, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul c (V p)]; grind only [= min_def, = max_def]
  refine (Filter.eventually_ge_atTop ((r + 1) * c)).mono fun _ big B a b le => ?_
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.mul_le_mul_right a big).trans le)
  refine (loc_holo (E := -(((r + 1) * a) • (X.U ⊓ X.z))) (add_mem (nsmul_mem both ((r + 1) * a)) (nsmul_mem h b))).trans (iSup_le fun n => ?_)
  have key := B.skoda (nsmul_mem X.mem n) (nsmul_mem X.band.2 a) (nsmul_mem X.fibre.2 a)
  rw [show a • (1 • X.A - X.U) ⊔ a • (1 • X.A - X.z) = a • (1 • X.A - X.U ⊓ X.z) from sub_inf X.U .. ▸ funext fun _ => (nsmul_right_mono a).map_max.symm] at key
  have pos := nsmul_nonneg (le_inf X.U_nonneg X.z_nonneg) (r * a)
  refine (B.mono (X.more ((r + 1) * a))).trans (key.trans (sup_le_sup ?_ ?_)) <;> exact B.row_le_loc _ (n + (r + 1) * a) ((le_add_of_nonneg_right pos).trans_eq (by module))

variable (C) in
structure Upon : Prop where
  chart : C.A ∈ X.holo
  fast : f ∈ C.holo
  den : ∃ L ∈ S.cone, L + X.A ∈ C.holo

variable {X} (r D₀) in
theorem Upon.exists_cover (h : X.Upon C) (pos : 0 < ε) : ∃ n, ∀ᶠ a : ℕ in atTop, ∀ B : Bundle S r D₀, ∀ G ∈ X.flat, ∃ x : Fin n × Fin (r + 1) → Module.End B.R B.N,
    (∀ i s, Commute (x i) (B.φ s)) ∧ (∀ i, (X.lo B a a 0).map (x i) ≤ X.lo B a a G) ∧
      B.G (X.hi B G) ((⨆ i, (B.loc C 0).map (x i)) ⊔ X.lo B a a G) ≤ .ofReal (ε * (a * (a * B.u))) := by
  obtain ⟨L, convex, den⟩ := h.den
  have holo : L ∈ X.holo := holo_of_le (holo_le h.chart den) (le_add_of_nonneg_right X.nonneg)
  obtain ⟨c, c0, edge⟩ := X.exists_edge r D₀ ⟨convex, holo⟩
  obtain ⟨n, small, n0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (c * ((r + 1) ^ 2 * 2) * (1 + (r + 1) ^ 2 * 2))).eventually_le_const pos).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨n, ((Filter.eventually_ge_atTop (3 * n)).and (edge n)).mono fun a ⟨large, edge⟩ B G flat => ?_⟩
  obtain ⟨k, big, thin⟩ : ∃ k : ℕ, a ≤ n * k ∧ (k + 1 + 1 : ℝ) ≤ 2 * a / n :=
    ⟨_, (Nat.lt_mul_div_succ a n0).le, (le_div_iff₀ (by positivity)).2 (mod_cast by nlinarith only [Nat.div_mul_le_self a n, large])⟩
  obtain ⟨s, eq⟩ : ∃ s, (r + 1) ^ 2 * (k + 1 + 1) = s := ⟨_, rfl⟩
  choose x central keeps onto using fun j => exists_gens B (sub_mem flat (nsmul_mem (show X.U ∈ X.flat from ⟨1, X.band⟩) (j * k)))
  have down j : -(j • X.U) ∈ X.holo := holo_of_le (zero_mem _) (neg_nonpos.2 (nsmul_nonneg X.U_nonneg j))
  refine ⟨fun i => x i.1 i.2, fun _ => central _ _, fun i => (Submodule.map_sup ..).trans_le (sup_le_sup ((keeps ..).trans (loc_holo (down (i.1 * k))))
    ((keeps ..).trans (loc_holo (down (i.1 * k))))), (B.G.anti_right (sup_le ?_ le_sup_right)).trans 
      ((edge B s (big.trans (Nat.mul_le_mul_left n (eq ▸ le_mul_of_one_le_of_le (Nat.one_le_pow' ..) (by omega)))) G flat).trans (ENNReal.ofReal_le_ofReal ?_))⟩
  · refine (B.loc_le _ 0).trans (Nat.decreasingInduction (motive := fun j _ => X.hi B (G - (j * k) • X.U + s • L) ≤ _) (fun j lt next => ?_) ?_ n.zero_le)
    · refine (onto j _ (nsmul_mem convex s)).trans (iSup_le fun i => (map_mono (X.twisted_spans B (nsmul_mem convex s) k a)).trans ?_)
      simp only [lo, Submodule.map_sup, poles, eq]
      refine sup_le (le_sup_of_le_left (le_iSup_of_le (⟨j, lt⟩, i) (map_mono ?_))) (sup_le (((keeps ..).trans (B.loc_le _ 0)).trans next)
        (le_sup_of_le_right (le_sup_of_le_right ((keeps ..).trans (loc_holo (add_mem (down (j * k)) (nsmul_mem holo s)))))))
      exact (B.row_le_loc C (E := s • (L + X.A) + a • f) 0).trans (loc_holo (add_mem (nsmul_mem den s) (nsmul_mem h.fast a)))
    exact le_sup_of_le_right (le_sup_of_le_left (loc_holo (nsmul_mem holo s) (by grw [nsmul_le_nsmul_left X.U_nonneg big])))
  have := B.pos
  subst eq; push_cast
  calc _ ≤ c * ((r + 1) ^ 2 * (2 * a / n) * ((a + (r + 1) ^ 2 * (2 * a)) * B.u)) := by gcongr; exact thin.trans (div_le_self (by positivity) (mod_cast n0))
    _ = c * ((r + 1) ^ 2 * 2) * (1 + (r + 1) ^ 2 * 2) / n * (a * (a * B.u)) := by ring
    _ ≤ _ := by gcongr

end Cross
end FormsAsCovers.Summit.Far.Boxes
