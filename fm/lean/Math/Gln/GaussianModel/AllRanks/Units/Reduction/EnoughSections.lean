import Gln.GaussianModel.AllRanks.Units.Reduction.SubsheafSections
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace Grand.Reduce
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass Maass.Curve Maass.Roch

variable {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {C : Curve Ω G P} (v : C.Var) (T T' : Frame Ω G P) (E B B' : Divisor G P)

def carry (α : Profile G) (S : Ω.Sub ι) : Ω.Sub ι :=
  (S ⊓ (T'.K B').pow ι ⊓ (T.K (cut B α)).pow ι ⊔ (T'.D T α).pow ι) ⊓ (T'.K (B' + cut B α) ⊓ T.K 0).pow ι

structure Bridge (A : Ω.Sub ι) : Prop where
  mem : T' ∈ v.frames
  apart : Disjoint T'.sites T.sites
  pos : 0 < T.width
  mass : B.mass = T.width
  mass' : B'.mass + T.width = T'.width
  free : Disjoint (B' + B) E
  off : On T'.sitesᶜ A
  full : v.h0 A T'.width - v.h0 A (T'.width - E.mass) = E.mass * rk A

variable {v T T' E B B'} {A : Ω.Sub ι} {ε : ℝ}

theorem Bridge.thin_mass (b : Bridge v T T' E B B' A) : ∀ᶠ α in thin G, (B' + cut B α).mass + α.mass = T'.width :=
  (thin_cut (b.mass ▸ b.pos : 0 < B.mass)).mono fun α h => by rw [Divisor.mass_add, add_assoc, h, b.mass, b.mass']

variable (v) in
def Generated (A : Ω.Sub ι) : Prop := ∃ w c, ∀ w' ≥ w, v.h0 A w' = w' * rk A - c

theorem exists_generated [IsRich Ω] {R : Set Site} (a : v.field A) (o : On R A) (p : 0 < ε) :
    ∃ X, v.field X ∧ On R X ∧ Generated v X ∧ dist A X < ε := by
  obtain ⟨X, b, o, d⟩ := v.exists_subbundle_on a o p
  obtain ⟨w, h⟩ := (((tendsto_const_nhds (x := A)).dist (v.tendsto_step b)).eventually_lt_const d).exists
  exact ⟨_, (v.subbundle_step b.1 w).1, v.on_step b.1 o w, ⟨w, _, fun _ => v.h0_step_of_ge b.1⟩, h⟩

theorem Generated.exists_bridge (g : Generated v A) (p : 0 < T.width) : ∃ w, ∀ T' ∈ v.frames, w ≤ T'.width → Disjoint T'.sites T.sites → On T'.sitesᶜ A →
    ∀ (x : P) (F : Divisor G P), ∃ β β' : Profile G, ∀ E ≤ F, E.mass ≤ T.width → Bridge v T T' E (β.about x) (β'.about x) A := by
  obtain ⟨w, c, h⟩ := g
  refine ⟨max w 0 + T.width, fun T' m l d o x F => ?_⟩
  have := le_max_left w 0; have := le_max_right w 0
  obtain ⟨β, e, j⟩ := F.exists_disjoint x p.le
  obtain ⟨β', e', j'⟩ := F.exists_disjoint x (m := T'.width - T.width) (by linarith)
  refine ⟨β, β', fun E le q => ⟨m, d, p, by simpa, by simp [e'], (Divisor.disjoint_add_left.2 ⟨j', j⟩).mono_right le, o, ?_⟩⟩
  rw [h _ (by linarith), h _ (by linarith)]; ring

theorem exists_frame_apart (v : C.Var) (T : Frame Ω G P) (A : Ω.Sub ι) (w : ℝ) : ∃ T' ∈ v.frames, w ≤ T'.width ∧ Disjoint T'.sites T.sites ∧ On T'.sitesᶜ A := by
  obtain ⟨R, c, o⟩ := exists_on A
  obtain ⟨T', m, e, d⟩ := v.exists_frame w (T.countable.union c)
  exact ⟨T', m, e.ge, by sites, by sites⟩

theorem rk_Γ_sup [IsRich Ω] (m : T ∈ v.frames) (a : v.dom T A) (l : E.mass ≤ T.width) :
    rk (v.Γ T A ⊔ (T.K E).pow ι) = T.unit * (Nat.card ι * (T.width - E.mass) + (v.h0 A T.width - v.h0 A (T.width - E.mass))) := by
  have := rk_sup_add_inf (v.Γ T A) ((T.K E).pow ι)
  rw [v.rk_Γ_inf m a, v.rk_Γ m a, rk_pow, T.rk_K_of_le l] at this; linarith

theorem small_sq {c : ℝ} (n : 0 ≤ c) : Small fun α : Profile G => α.mass ^ 2 + c * ∫ g, α g ^ 2 := by
  refine .add (fun η p => (tendsto_mass_thin.eventually_le_const p).mono fun α h => ?_) (.mul (fun η p => (thin_le p).mono fun α h => ?_) n)
  · exact (sq _).trans_le (mul_le_mul_of_nonneg_right h α.mass_nonneg)
  · rw [Divisor.mass_eq_integral, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (α.integrable.const_mul η)
      (.of_forall fun g => (sq _).trans_le (mul_le_mul_of_nonneg_right (h g) (α.nonneg g)))

end

variable {L : Lin} [World L] [IsRich L] {C : Curve L G P} {v : C.Var} {T T' : Frame L G P} {E B B' : Divisor G P} {A X : L.Sub ι} {ε η : ℝ}

theorem thin_ex (W : v.IsFunctionFieldOf) {s : Set (Divisor G P)} (u : Divisor.Uniform s) (m : T ∈ v.frames) {F : Profile G → Divisor G P} (f : ∀ α, F α ∈ s)
    (d : ∀ α, v.Div (F α)) : Small fun α => ex (W.div (F α)) (T.K (F α)) (T.K (α.about v.pt)) := fun η p => by
  filter_upwards [Ideals.thin_vanishes W u (div_pos p T.unit_pos)] with α h
  obtain ⟨A, l, e, h⟩ := h _ (f α) (d α)
  have a := ex_le_add (W.div_nonneg A) (W.div_mono l) (T.K (F α)) (T.K (α.about v.pt))
  rw [ex.eq_1 (W.div A), Ideals.divisorDegree_mul_excess_red (W.div_nonneg A) (Ideals.bdl_kernel_of_div W m (d α)) (W.bdl_iff.2 (v.subbundle_kernel m α)), pow_unit,
    Sheaf.len_of_le ((h T m).trans (sup_le_sup_left inf_le_right _)), zero_add, W.divisorDegree_div (d α), W.divisorDegree_div ((d α).mono l)] at a
  have b := (T.excess_kernel_le (F α) (α.about v.pt)).trans (mul_le_mul_of_nonneg_left (Divisor.mass_mono tsub_le_self) T.unit_pos.le)
  refine a.trans ((mul_le_mul (sub_le_iff_le_add'.2 e) b (exc_nonneg ..) (div_pos p T.unit_pos).le).trans_eq ?_)
  have := T.unit_pos; rw [Divisor.mass_about]; field_simp

namespace Bridge
variable (b : Bridge v T T' E B B' A) (W : v.IsFunctionFieldOf) (c : Fits v T E) (d : v.Div (B' + B))
include b c d

theorem small_loss : Small fun α => E.mass * (T'.unit * α.mass) - ex (W.div E) (T'.K (B' + cut B α)) (T'.K (α.about v.pt)) := by
  have le (α) : B' + cut B α ≤ B' + B := add_le_add le_rfl (cut_le B α)
  have u := (Divisor.Uniform.of_finite (Set.finite_singleton B')).add ((Divisor.Uniform.of_finite (Set.finite_singleton B)).smul 1)
  refine ((thin_ex W u b.mem (F := fun α => B' + cut B α) (fun α => ⟨_, rfl, _, ⟨_, sub_le_self _ (div_nonneg α.mass_nonneg B.mass_nonneg), _, rfl, rfl⟩, rfl⟩)
    fun α => d.mono (le α)).add ((small_sq C.bound_nonneg).mul T'.unit_pos.le)).mono (b.thin_mass.mono fun α e => ?_)
  have r := d.mono (le α)
  have n := W.neutral_iff.2 (v.const_K b.mem r)
  have a := le_ex (add_nonneg (W.div_nonneg (B' + cut B α)) (W.div_nonneg E)) n.1 (W.bdl_iff.2 (v.subbundle_kernel b.mem α))
  have x : exc (T'.K (B' + cut B α)) (T'.K (α.about v.pt)) = T'.unit * α.mass := by
    rw [exc, sup_comm, Ideals.K_sup_K T' r e.le, Ideals.rk_jets T' (by linarith [(B' + cut B α).mass_nonneg])]
  rw [ex_add (by rw [← W.div_inf, (b.free.mono_left (le α)).eq_bot]; exact W.div.map_zero), ddeg.map_add, W.divisorDegree_div r, W.divisorDegree_div c.div, n.2, W.ht_eq, x] at a
  have h := v.ht_K_le b.mem (by linarith [b.mass', b.pos, B'.mass_nonneg]) α
  rw [← e] at h; linarith

theorem near_carry (o : On T.sitesᶜ A) (p : 0 < η) :
    ∀ᶠ α in thin G, Near W T E (red _ A) (carry T T' B B' α (v.Γ T' A ⊔ (T'.K E).pow ι)) (η * α.mass) := by
  have e₁ : Small fun α => exc (v.Γ T' A) (T'.mark (α.about v.pt) A) := fun η p => by
    filter_upwards [(v.tendsto_jets_Γ b.mem ⟨W.field A, b.off⟩).eventually_le_const (div_pos p T'.unit_pos), thin_mass_pos] with α h q
    rwa [Frame.jets, div_right_comm, div_le_div_iff_of_pos_right T'.unit_pos, div_le_iff₀ q] at h
  have e₂ := thin_ex W (.of_finite (Set.finite_singleton E)) b.mem (F := fun _ => E) (fun _ => rfl) fun _ => c.div
  have u := T.unit_pos
  filter_upwards [((e₁.mul (weight_nonneg T E)).add ((e₂.add (b.small_loss W c d)).mul (show 0 ≤ T.unit * Nat.card ι by positivity))) η p, b.thin_mass] with α h e
  have r := d.mono (add_le_add (le_refl B') (cut_le B α))
  have k (F) : On T.sitesᶜ (T'.K F) := On.compl (T'.on_K F) b.apart.symm
  have g : On T.sitesᶜ (v.Γ T' A) := by have := v.on_Γ T' o; have := b.apart; sites
  have const {X : L.Sub ι} (x : v.const X) (o : On T.sitesᶜ X) : Near W T E (red _ X) (X ⊓ (T.K 0).pow ι) 0 := v.Γ_const c.mem x o ▸ .of_Γ o
  have diag : Near W T E (red _ ((T'.K (α.about v.pt)).pow ι)) ((T'.D T α).pow ι) 0 := by
    rw [← v.Γ_K c.mem b.mem b.apart.symm, ← v.Γ_pow c.mem ⟨W.field _, k _⟩]; exact .of_Γ (Class.pow _ (k _))
  have n := (((const (v.const_Γ T' A) g).sup c.mem (const (Class.pow _ (v.const_K b.mem c.div)) (Class.pow _ (k E)))).sup c.mem diag).inf c.mem
    (const (Class.pow _ (v.const_K b.mem r)) (Class.pow _ (k _)))
  rw [← sup_inf_pow (indep_K g 0) (indep_K (Class.pow _ (k E)) 0), ← pow_inf] at n
  refine (n.mono le_rfl (S' := carry ..) (inf_le_inf_right _ (sup_le_sup_right (inf_le_inf inf_le_left (pow_mono (T.K_le _))) _)) le_rfl).move (le_trans ?_ h)
  set U := T'.K (B' + cut B α)
  set K := T'.K (α.about v.pt)
  set M := T'.mark (α.about v.pt) A
  set φ := red (W.div E)
  have km : φ (K.pow ι) ≤ φ M := φ.mono le_sup_left
  have z : K ⊓ U = ⊥ := by rw [← T'.K_add (v.disjoint_about r α), T'.K_eq_bot, Divisor.mass_add, Divisor.mass_about]; linarith
  have le : M ⊓ U.pow ι ≤ A := (inf_le_inf ((mark_eq ..).trans_le inf_le_left) le_sup_right).trans
    ((sup_pow_inf (indep_K b.off _) (indep_K b.off _)).symm.trans_le (by rw [z]; simp))
  have a₁ : exc ((φ (v.Γ T' A) ⊔ φ ((T'.K E).pow ι) ⊔ φ (K.pow ι)) ⊓ φ (U.pow ι)) (φ M ⊓ φ (U.pow ι)) ≤
      exc (v.Γ T' A) M + Nat.card ι * exc (φ (T'.K E)) (φ K) := by
    refine (excess_inf_right_le ..).trans ((excess_sup_le₂ ..).trans ?_)
    rw [excess_eq_zero₂.2 km, add_zero, ← excess_pow, ← Lax.map_pow, ← Lax.map_pow]
    exact (excess_sup_le₂ ..).trans (add_le_add (φ.excess_spec_le ..) (excess_mono₃ le_rfl km))
  have a₂ : exc (φ M ⊓ φ (U.pow ι)) (φ A) ≤ Nat.card ι * (T'.unit * α.mass - exc (φ U) (φ K)) := by
    refine (excess_mono₃ le_rfl (φ.mono le)).trans ?_
    rw [excess_of_ge₂ (φ.inf_le ..), φ.rk_eq, ← Ideals.rk_jets T' (ψ := α) (by linarith [(B' + cut B α).mass_nonneg]) v.pt, exc, φ.rk_eq]
    have x := rk_sup_add_inf (φ M) (φ (U.pow ι)); rw [φ.rk_eq, φ.rk_eq] at x
    have y := rk_mono (show (φ U ⊔ φ K).pow ι ≤ φ M ⊔ φ (U.pow ι) by rw [pow_sup, ← Lax.map_pow, ← Lax.map_pow, sup_comm]; gcongr)
    have t := rk_mono (show M ⊔ U.pow ι ≤ (T'.K 0).pow ι from sup_le ((mark_eq ..).trans_le inf_le_right) (pow_mono (T'.K_le _)))
    rw [rk_pow] at y t; linarith [rk_sup_add_inf M (U.pow ι)]
  have := mul_le_mul_of_nonneg_left ((excess_triangle₄ _ _ _).trans (add_le_add a₁ a₂)) (weight_nonneg T E)
  simp only [ex, W.divisorDegree_div c.div, excess_self₃]; linarith

include W in
theorem small_rk (o : On T.sitesᶜ A) : Small fun α => cap ι T E (rk A) * (T'.unit * α.mass) - rk (carry T T' B B' α (v.Γ T' A ⊔ (T'.K E).pow ι)) := by
  have w : (T'.sub B').width = T.width := by rw [Frame.sub_width, ← b.mass']; ring
  refine ((small_move v (v.sub_mem b.mem (d.mono le_self_add)) c.mem b.apart (b.mass ▸ b.pos : 0 < B.mass) (b.mass.trans w.symm) w.le 0 0).mul
    (Nat.cast_nonneg (Nat.card ι))).mono ((thin_cut (b.mass ▸ b.pos : 0 < B.mass)).mono fun α e => ?_)
  rw [b.mass] at e
  set R := v.Γ T' A ⊔ (T'.K E).pow ι
  have off : On T.sitesᶜ (R ⊓ (T'.K B').pow ι) := by have := v.on_Γ T' o; have := b.apart; have := T'.on_K E; have := T'.on_K B'; unfold R; sites
  have z : (T'.D T α).pow ι ⊓ (R ⊓ (T'.K B').pow ι ⊓ (T.K (cut B α)).pow ι) = ⊥ := by rw [inf_left_comm, ← pow_inf, Frame.D_inf_K b.apart e.ge]; simp
  have a := rk_le_rk_sup_inf z ((T'.K (B' + cut B α) ⊓ T.K 0).pow ι)
  rw [rk_inf_pow (indep_K off _), rk_K_cut e] at a
  have x : exc (R ⊓ (T'.K B').pow ι ⊓ (T.K (cut B α)).pow ι) ((T'.K (B' + cut B α) ⊓ T.K 0).pow ι ⊔ (T'.D T α).pow ι) ≤
      Nat.card ι * exc (T'.K B' ⊓ T.K (cut B α)) (T'.K (B' + cut B α) ⊓ T.K 0 ⊔ (T'.sub B').D T α) := by
    rw [← excess_pow, ← pow_sup]
    exact excess_mono₃ (by rw [pow_inf]; exact inf_le_inf_right _ inf_le_right)
      (pow_mono (sup_le_sup_left (by simpa using (T'.D_sub_le T B' 0 α).trans inf_le_left) _))
  have n := B'.mass_nonneg; have l := c.le; have m := b.mass'
  have y := rk_sup_add_inf R ((T'.K B').pow ι)
  have t := rk_mono (show R ⊔ (T'.K B').pow ι ≤ (T'.K 0).pow ι from sup_le (sup_le (v.Γ_le ..) (pow_mono (T'.K_le _))) (pow_mono (T'.K_le _)))
  rw [rk_pow, T'.rk_K_of_le (by rw [Divisor.mass_zero]; linarith [b.pos]), Divisor.mass_zero] at t
  rw [rk_Γ_sup b.mem ⟨W.field A, b.off⟩ (by linarith), b.full, rk_pow, T'.rk_K_of_le (by linarith [b.pos])] at y
  have r : T'.unit * (Nat.card ι * (T.width - E.mass) + E.mass * rk A) ≤ rk (R ⊓ (T'.K B').pow ι) := by rw [← m] at y t; linarith
  have := mul_le_mul_of_nonneg_right r (cell_nonneg T α)
  simp only [Frame.sub_K, add_zero, cap, carry]; linarith

end Bridge

theorem Near.amplify {W : v.IsFunctionFieldOf} {Q : L.Sub Unit} {R : Set Site} {t : ℝ} (h : Near W T E (red _ A) X η) (c : Fits v T E) (n : R.Countable) (s : T.sites ⊆ R)
    (a : On R A) (q : On Rᶜ Q) (l : X ≤ Q.pow ι) (r : t * rk Q ≤ rk X) (k : ℕ) :
    ∃ (Q' : L.Sub Unit) (X' : L.Sub ι), On Rᶜ Q' ∧ (1 - rk Q') * (1 + k * rk Q) ≤ 1 ∧ X' ≤ Q'.pow ι ∧ Near W T E (red _ A) X' (k * η) ∧ t * rk Q' ≤ rk X' := by
  induction k with
  | zero => exact ⟨⊥, ⊥, Class.bot _, by simp [rk_bot], bot_le, (Near.of_Γ (A := ⊥) (Class.bot _)).mono (by simp) bot_le (by simp), by simp [rk_bot]⟩
  | succ k ih =>
    obtain ⟨Q', X', o, e, l', h', r'⟩ := ih
    obtain ⟨S, cS, oX, oQ⟩ := Site.exists_large ((eventually_on X).and (eventually_on Q))
    obtain ⟨g, U, fix, -, d, d', oU⟩ := exists_perm_fresh n cS Q'
    have o' : On Rᶜ (perm g Q') := by simpa only [Equiv.image_compl, Site.image_of_fix fix] using On.image o g
    have u : On U (perm g Q') := On.mono (On.inter oU o') (by grind)
    have e' : rk (Q ⊔ perm g Q') = 1 - (1 - rk Q) * (1 - rk Q') := by rw [(On.indep oQ u d').rk_sup, Emb.rk_eq]
    have l'' : perm g X' ≤ (perm g Q').pow ι := by simpa using (perm g).mono l'
    have m := h'.perm c.div g
    rw [move_eq fun x i => fix x (s i), On.fixed a fix] at m
    refine ⟨Q ⊔ perm g Q', X ⊔ perm g X', Class.sup _ q o', ?_, by rw [pow_sup]; gcongr, (h.sup c.mem m).mono (by simp) le_rfl (by push_cast; linarith), ?_⟩
    · rw [e']; push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 (rk_le_one Q')) (show 0 ≤ (k + 1) * rk Q ^ 2 by positivity)]
    · have x := excess_mono₃ (le_refl X) l''
      rw [exc_pow_eq_rk_mul_one_sub (On.indep oX u d'), exc, Emb.rk_eq, Emb.rk_eq] at x
      rw [e']; linarith [mul_le_mul_of_nonneg_right r (sub_nonneg.2 (rk_le_one Q'))]

theorem cap_nonneg (l : E.mass ≤ T.width) (A : L.Sub ι) : 0 ≤ cap ι T E (rk A) := by
  have := T.unit_pos; have := sub_nonneg.2 l; have := E.mass_nonneg; have := rk_nonneg A; unfold cap; positivity

theorem Generated.exists_near (g : Generated v A) (W : v.IsFunctionFieldOf) (c : Fits v T E) (o : On T.sitesᶜ A) (p : 0 < ε) :
    ∃ X, Near W T E (red _ A) X ε ∧ cap ι T E (rk A) ≤ rk X + ε := by
  obtain z | pos := le_or_gt T.width 0
  · have e : E.mass = 0 := (c.le.trans z).antisymm E.mass_nonneg
    exact ⟨_, (Near.of_Γ o).below ε p, by rw [cap, e, z.antisymm (e ▸ c.le)]; linarith [rk_nonneg (v.Γ T A)]⟩
  obtain ⟨w, h⟩ := g.exists_bridge pos
  obtain ⟨S, cS, oS⟩ := exists_on A
  obtain ⟨T', m, e, j⟩ := v.exists_frame w (T.countable.union cS)
  obtain ⟨β, β', b⟩ := h T' m e.ge (by sites) (by sites) v.base E
  replace b := b E le_rfl c.le
  have d := (v.rational_base.div β').add (v.rational_base.div β)
  have n := cap_nonneg c.le A
  set r := cap ι T E (rk A)
  obtain ⟨M, hM, big⟩ : ∃ M ≥ 1, 2 * r ≤ M * ε := ⟨1 + 2 * r / ε, le_add_of_nonneg_right (by positivity), by rw [add_mul, div_mul_cancel₀ _ p.ne']; linarith⟩
  obtain ⟨η, q, rfl⟩ : ∃ η > 0, (M + 1) * η = ε := ⟨ε / (M + 1), by positivity, by field_simp⟩
  have u := T'.unit_pos
  obtain ⟨α, x, y, z, a⟩ := ((b.near_carry W c d o (mul_pos q u)).and ((b.small_rk W c d o _ (mul_pos q u)).and (b.thin_mass.and thin_mass_pos))).exists
  have k := rk_K_cut z
  have a := mul_pos u a
  obtain ⟨Q, X, -, e, -, x, y⟩ := x.amplify c (T.countable.union cS) Set.subset_union_left (On.inr oS) (On.compl (T'.on_K _) j.symm)
    (inf_le_right.trans (pow_mono inf_le_left)) (t := r - η) (by rw [k]; linarith) ⌈M / (T'.unit * α.mass)⌉₊
  have lo := (div_le_iff₀ a).1 (Nat.le_ceil (M / (T'.unit * α.mass)))
  have hi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (show 0 ≤ M / (T'.unit * α.mass) by positivity)).le a.le
  rw [add_mul, div_mul_cancel₀ _ a.ne'] at hi; rw [k] at e
  have one := k ▸ rk_le_one _
  have s := sub_nonneg.2 (rk_le_one Q)
  have e : (1 - rk Q) * M ≤ 1 := by nlinarith
  refine ⟨X, x.mono le_rfl le_rfl (by nlinarith), ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left big s, mul_le_mul_of_nonneg_right e p.le]

theorem exists_isRed (W : v.IsFunctionFieldOf) (c : Fits v T E) (o : On T.sitesᶜ A) : ∃ S, IsRed W T E (red _ A) S := exists_isRed_of_near c fun ε p => by
  have n := weight_nonneg T E
  obtain ⟨η, q, rfl⟩ : ∃ η > 0, (T.unit * E.mass + 1) * η = ε := ⟨ε / (T.unit * E.mass + 1), by positivity, by field_simp⟩
  obtain ⟨B, -, o, g, d⟩ := exists_generated (W.field A) o q
  obtain ⟨X, x, y⟩ := g.exists_near W c o q
  rw [dist_eq_excess_add_excess] at d
  have a := mul_le_mul_of_nonneg_left (show exc (red (W.div E) B) (red _ A) ≤ η by linarith [(red (W.div E)).excess_spec_le B A, exc_nonneg A B]) n
  have b := mul_le_mul_of_nonneg_left (show rk A ≤ rk B + η by linarith [rk_le_rk_add_excess A B, exc_nonneg B A]) n
  exact ⟨X, x.move (by rw [excess_self₃]; linarith), by rw [Spec.rk_eq]; unfold cap at *; linarith⟩

end Grand.Reduce
