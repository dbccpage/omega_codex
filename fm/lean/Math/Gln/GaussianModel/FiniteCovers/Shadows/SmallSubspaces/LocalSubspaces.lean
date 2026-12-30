import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.Layer
import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.LimitPlaces
import Gln.GaussianModel.FiniteCovers.Shadows.Degrees.Main
import Gln.GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace FiniteCoverTheory.Shadows.Probes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places GaussianFoundations.Motives Lin.Sub MeasureTheory Set Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {ε η : ℝ} (D : Probes L Z) (Ω : SubField L)

abbrev loc (ξ : Index L) : Lin := Loc ξ.v (ξ.t * order (D.P ξ.i).J ξ.v)

def value (F : ℕ → L.Sheaf ι) (ξ : Index L) : (D.loc ξ).Sub ι := (D.P ξ.i).layer ξ.t ξ.v (F ξ.i)

def Made (F : ℕ → L.Sheaf ι) : Prop := ∀ i, (D.P i).sheaves Ω (F i)

def Close (ε : ℝ) (X Y : ∀ ξ, (D.loc ξ).Sub ι) : Prop := D.HoldsForFewIndices ε fun ξ => ε < dist (X ξ) (Y ξ)

def Approx (X : ∀ ξ, (D.loc ξ).Sub ι) : Prop := ∀ ε > 0, ∃ F, D.Made Ω F ∧ D.Close ε X (D.value F)

theorem steady (F : ℕ → L.Sheaf ι) (e : 0 < ε) :
    ∃ s > 0, ∀ t > 0, ∀ᶠ i in D.𝒰, ∫ v, (D.P i).layerCorank 1 t (F i) v - (D.P i).above s (F i) v ∂(D.P i).μ ≤ ε := by
  have (t : ℝ) : ∃ a ∈ Icc 0 (D.C * Nat.card ι), Tendsto (fun i => ∫ v, (D.P i).above t (F i) v ∂(D.P i).μ) D.𝒰 (𝓝 a) :=
    isCompact_Icc.ultrafilter_le_nhds (D.𝒰.map _) <| tendsto_principal.2 <| .of_forall fun i =>
      ⟨integral_nonneg fun _ => (Probe.above_mem ..).1, (integral_mono (Probe.integrable_above ..) (integrable_const _) fun _ => (Probe.above_mem ..).2).trans (by
        grw [integral_const, smul_eq_mul, D.mass_le])⟩
  choose a b lim using this
  obtain ⟨s, hs⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ t : Ioi (0 : ℝ), a t) (half_pos e))
  refine ⟨s, s.2, fun t p => ?_⟩
  obtain ⟨c, l, c0, c1⟩ := ((((continuous_mul_const (Nat.card ι * D.C)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const (half_pos e)
    |>.and (Ioo_mem_nhdsGT one_pos)).exists
  have k : a (c * t) ≤ _ := le_ciSup (f := fun t : Ioi (0 : ℝ) => a t) ⟨_, forall_mem_range.2 fun _ => (b _).2⟩ ⟨_, mul_pos c0 p⟩
  filter_upwards [((lim (c * t)).sub (lim s)).eventually_le_const (u := ε / 2) (by linarith)] with i h
  have int := (D.P i).integrable_corank₂ zero_le_one p (F i) (D.P i).μ
  have k := integral_mono_ae int ((Probe.integrable_above ..).fun_add (integrable_const _)) ((D.P i).ae_good.mono fun _ g => g.corank_le_above_add p c0 c1 (F i))
  grw [integral_add (Probe.integrable_above ..) (integrable_const _), integral_const, smul_eq_mul, D.mass_le] at k
  rw [integral_sub int (Probe.integrable_above ..)]; linarith

theorem exists_few_corank_sub_above (F : ℕ → L.Sheaf ι) (e : 0 < ε) : ∃ s > 0, D.HoldsForFewIndices ε fun ξ => ε ≤ (D.P ξ.i).layerCorank 1 ξ.t (F ξ.i) ξ.v - (D.P ξ.i).above s (F ξ.i) ξ.v := by
  obtain ⟨s, p, h⟩ := D.steady F (mul_pos e e)
  refine ⟨s, p, few_of_integral_le e ?_⟩
  filter_upwards [Ioo_mem_nhdsGT p] with t m; filter_upwards [h t m.1] with i h
  exact ⟨_, (Probe.integrable_corank₂ _ zero_le_one m.1 ..).sub (Probe.integrable_above ..), h,
    (D.P i).ae_good.mono fun v g => ⟨sub_nonneg.2 ((Probe.above_anti _ m.2.le ..).trans (g.above_le_corank m.1 _)), id⟩⟩

theorem tendsto_above (F : ℕ → L.Sheaf ι) {c : ℝ} (l : 1 ≤ c) :
    Tendsto (fun ξ => (D.P ξ.i).layerCorank 1 ξ.t (F ξ.i) ξ.v - (D.P ξ.i).above (c * ξ.t) (F ξ.i) ξ.v) D.most (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε p => most_iff.2 fun η q => ?_
  obtain ⟨δ, d, m⟩ := exists_between (lt_min p q)
  obtain ⟨s, p, h⟩ := D.exists_few_corank_sub_above F d
  refine h.mono_most (lt_min_iff.1 m).2 ?_
  filter_upwards [D.most_good, D.tendsto_t (Ioo_mem_nhdsGT (by positivity : 0 < s / c))] with ξ ⟨g, t⟩ ⟨_, k⟩
  have := (D.P ξ.i).above_anti ((lt_div_iff₀' (by positivity)).1 k).le (F ξ.i) ξ.v
  have := (Probe.above_anti _ (le_mul_of_one_le_left t.le l) ..).trans (g.above_le_corank t (F ξ.i))
  rw [Real.dist_eq]; grind

variable {D Ω} {X Y W : ∀ ξ, (D.loc ξ).Sub ι} {F : ℕ → L.Sheaf ι}

theorem Close.trans (h : D.Close ε X Y) (k : D.Close η Y W) : D.Close (ε + η) X W :=
  (HoldsForFewIndices.or h k).mono le_rfl fun ξ => by have := dist_triangle (X ξ) (Y ξ) (W ξ); grind

theorem Made.approx (h : D.Made Ω F) (e : ∀ ξ, (D.P ξ.i).Good ξ.v → 0 < ξ.t → X ξ = D.value F ξ) : D.Approx Ω X :=
  fun ε p => ⟨F, h, (most_iff.1 D.most_good ε p).mono le_rfl fun ξ l g => by simp [e ξ g.1 g.2, p.not_gt] at l⟩

theorem Approx.of_close (h : ∀ ε > 0, ∃ Y, D.Approx Ω Y ∧ D.Close ε X Y) : D.Approx Ω X := fun ε e =>
  let ⟨_, y, a⟩ := h _ (half_pos e); let ⟨F, m, b⟩ := y _ (half_pos e); ⟨F, m, add_halves ε ▸ a.trans b⟩

theorem Made.inf_ideal (h : D.Made Ω F) : D.Made Ω fun i => F i ⊓ (ideal (D.P i).J).pow ι :=
  fun i => Class.inf _ (h i) (Class.pow _ (D.P i).isDiv_self.sheaves)

protected theorem Approx.map (h : D.Approx Ω X) (f : Mat ι κ) : D.Approx Ω fun ξ => (X ξ).map f := .of_close fun ε e =>
  let ⟨F, m, c⟩ := h ε e
  ⟨fun ξ => (D.value F ξ).map f, Made.approx (fun i => Class.map _ (f := f) (m.inf_ideal i)) fun ξ g p => by
    rw [value, value, g.layer_map p inf_le_right, g.layer_inf_ideal p], HoldsForFewIndices.mono c le_rfl fun _ l => l.trans_le (dist_map_le ..)⟩

protected theorem Approx.comap (h : D.Approx Ω X) (f : Mat κ ι) : D.Approx Ω fun ξ => (X ξ).comap f := .of_close fun ε e => by
  obtain ⟨F, m, c⟩ := h ε e
  refine ⟨fun ξ => (D.value F ξ).comap f, fun η q => ?_, HoldsForFewIndices.mono c le_rfl fun _ l => l.trans_le (dist_comap_le ..)⟩
  obtain ⟨s, p, k⟩ := D.exists_few_corank_sub_above (fun i => F i ⊓ (ideal (D.P i).J).pow ι ⊔ ((ideal (D.P i).J).pow κ).map f) (half_pos q)
  refine ⟨_, fun i => Class.comap _ (f := f) (Class.sup _ (m.inf_ideal i) (Class.pow _ ((D.P i).isDiv_self.smul (t := 1 + s) (by positivity)).sheaves)),
    k.mono_most (half_lt_self q) ?_⟩
  filter_upwards [D.most_good, D.tendsto_t (Ioo_mem_nhdsGT p)] with ξ ⟨g, t⟩ l d
  have := g.dist_comap_le t (inf_le_right (a := F ξ.i)) f l.2.le
  rw [g.layer_inf_ideal t] at this; unfold value at d; linarith

protected theorem Approx.prod {Y : ∀ ξ, (D.loc ξ).Sub κ} (h : D.Approx Ω X) (k : D.Approx Ω Y) : D.Approx Ω fun ξ => (X ξ).prod (Y ξ) := fun ε e =>
  let ⟨F, m, a⟩ := h _ (half_pos e); let ⟨G, n, b⟩ := k _ (half_pos e)
  ⟨_, fun i => Class.prod _ (m i) (n i), (HoldsForFewIndices.or a b).mono (by simp) fun ξ => by simp only [value, Lax.map_prod, dist_prod]; grind⟩

variable (D Ω) in
def locals : Families D.loc :=
  { Mem := D.Approx Ω
    top := Made.approx (fun _ => Class.top _) (by simp [value])
    inf {ι _ _ _} h k := by have := (h.prod k).comap (.pair (1 : Mat ι ι) 1); convert this using 2; ext; simp
    map h := h.map _
    comap h := h.comap _ } ⊓ .supported _

theorem value_move (g) (F : ℕ → L.Sheaf ι) (ξ) : D.value (fun i => move g (F i)) ξ = perm g (D.value F ξ) := Probe.layer_move ..

instance : (D.locals Ω).HasSites := Families.hasSites_inf fun g _ h ε e =>
  let ⟨_, m, c⟩ := h ε e; ⟨_, fun i => Probe.sheaves_move (m i) g, by simpa [Close, value_move] using c⟩

omit [Places L] in
theorem exists_lies (F : ℕ → L.Sheaf ι) : ∃ S : Set Site, S.Countable ∧ ∀ i, Lies S (F i) := by
  choose S c o using fun i => Sheaf.exists_lies (F i)
  exact ⟨_, countable_iUnion c, fun i => Lies.mono (o i) (subset_iUnion S i)⟩

theorem Made.locals (h : D.Made Ω F) : D.locals Ω (D.value F) :=
  ⟨h.approx fun _ _ _ => rfl, (exists_lies F).imp fun _ k => ⟨k.1, fun _ => Probe.on_layer _ (k.2 _)⟩⟩

theorem locals_top (h : D.locals Ω X) : D.locals ⊤ X :=
  ⟨fun ε e => (h.1 ε e).imp fun _ k => ⟨fun i Q q => k.1 i Q ⟨fun _ _ _ _ => q.1 trivial, q.2⟩, k.2⟩, h.2⟩

theorem locals_red {X : ℕ → L.Sub ι} (h : ∀ i, Ω (X i) ∧ Bdl (X i)) : D.locals Ω fun ξ => redAt _ _ (X ξ.i) :=
  ⟨Made.approx (fun i => Probe.sheaves_sheaf _ (h i).1) fun _ g p => (g.layer_sheaf p (h _).2).symm,
    Exists.imp (fun _ k => ⟨k.1, fun _ => on_redAt (k.2 _)⟩) (Families.supported_of_countable (L := fun _ => L) (X := X))⟩

def defect {K : Lin} [Ranked K] (X : K.Sub ι) (Y : K.Sub κ) : ℝ := rk (X.tens Y) - rk X * rk Y

theorem abs_defect_sub {K : Lin} [Ranked K] (X X' : K.Sub ι) (Y Y' : K.Sub κ) :
    |defect X Y - defect X' Y'| ≤ 2 * (Nat.card κ * dist X X' + Nat.card ι * dist Y Y') := by
  have h : |rk (X.tens Y) - rk (X'.tens Y')| ≤ _ := (abs_rk_sub_le ..).trans (dist_inf_inf ..)
  have a : |rk Y * (rk X - rk X')| ≤ Nat.card κ * dist X X' := by grw [abs_mul, abs_rk_sub_le, abs_of_nonneg (rk_nonneg _), rk_le_card]
  have b : |rk X' * (rk Y - rk Y')| ≤ Nat.card ι * dist Y Y' := by grw [abs_mul, abs_rk_sub_le, abs_of_nonneg (rk_nonneg _), rk_le_card]
  rw [dist_left, dist_right] at h; rw [abs_le] at *; unfold defect; constructor <;> linarith

variable (D) in
theorem tendsto_defect_value {G : ℕ → L.Sheaf κ} (h : ∀ i, Sheaf.Apart (F i) (G i)) : Tendsto (fun ξ => defect (D.value F ξ) (D.value G ξ)) D.most (𝓝 0) := by
  let F' i := F i ⊓ (ideal (D.P i).J).pow ι; let G' i := G i ⊓ (ideal (D.P i).J).pow κ
  have t := (D.tendsto_above (fun i => (F' i).left κ ⊔ (G' i).right ι) le_rfl).add
    (((D.tendsto_above F' le_rfl).const_mul (Nat.card κ : ℝ)).add ((D.tendsto_above G' le_rfl).const_mul (Nat.card ι : ℝ)))
  simp only [mul_zero, add_zero, one_mul] at t
  refine squeeze_zero_norm' (D.most_good.mono fun ⟨t, i, v⟩ ⟨g, p⟩ => ?_) t
  dsimp only at g p
  have e := g.rk_layer p ((F' i).left κ ⊔ (G' i).right ι)
  rw [g.layer_sup p fun x m => by simp_all [F'], Lax.map_left, Lax.map_right, eq_sub_of_add_eq (rk_sup_add_inf ..)] at e
  have m : (D.P i).above t _ v = (D.P i).above t (F' i) v * (D.P i).above t (G' i) v := tail_left_sup_right (by have := h i; unfold F' G'; apart) ..
  rw [value, value, ← g.layer_inf_ideal p (F _), ← g.layer_inf_ideal p (G _)]
  simp only [defect, tens, rk_left, rk_right, g.rk_layer p, Nat.card_prod, Nat.cast_mul, Real.norm_eq_abs, abs_le] at e ⊢
  have a := g.above_le_corank p (F' i); have b := g.above_le_corank p (G' i); have c := g.above_le_corank p ((F' i).left κ ⊔ (G' i).right ι)
  have := ((D.P i).above_mem t (F' i) v).1; have := (D.P i).above_mem t (G' i) v; have := ((D.P i).corank_mem_Icc zero_le_one p (F' i) v).2
  simp only [F', G', mem_Icc] at *; constructor <;> nlinarith

theorem tendsto_defect {Y : ∀ ξ, (D.loc ξ).Sub κ} {S} (h : D.locals Ω X) (k : D.locals Ω Y) (o : ∀ ξ, On S (X ξ) ∧ On Sᶜ (Y ξ)) :
    Tendsto (fun ξ => defect (X ξ) (Y ξ)) D.most (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε p => most_iff.2 fun η q => ?_
  obtain ⟨δ, d, m⟩ := exists_pos_mul_lt (lt_min p q) (2 * (Nat.card κ + Nat.card ι + 1))
  obtain ⟨m, n⟩ := lt_min_iff.1 m
  obtain ⟨F, -, a⟩ := h.1 δ d; obtain ⟨G, -, b⟩ := k.1 δ d
  obtain ⟨-, T, t, x⟩ := h; obtain ⟨-, T', t', y⟩ := k
  obtain ⟨A, c, f⟩ := exists_lies F; obtain ⟨B, c', f'⟩ := exists_lies G
  obtain ⟨g, g', e, e', j⟩ := Site.exists_move_apart (S := S ∩ T) (T := Sᶜ ∩ T') (t.mono inter_subset_right) (t'.mono inter_subset_right) c c' (by grind)
  have z := D.tendsto_defect_value (F := fun i => move g (F i)) (G := fun i => move g' (G i)) fun i =>
    ⟨_, Lies.image (f i) g, Lies.mono (Lies.image (f' i) g') j.subset_compl_left⟩
  refine (HoldsForFewIndices.or a b).mono_most (by nlinarith [(by positivity : (0 : ℝ) ≤ Nat.card κ + Nat.card ι)]) ((Metric.tendsto_nhds.1 z δ d).mono fun ξ z => ?_)
  contrapose!; rintro ⟨a, b⟩
  have := abs_defect_sub (perm g (X ξ)) (perm g (D.value F ξ)) (perm g' (Y ξ)) (perm g' (D.value G ξ))
  grw [Emb.dist_eq, Emb.dist_eq, a, b, On.fixed (On.inter (o ξ).1 (x ξ)) e, On.fixed (On.inter (o ξ).2 (y ξ)) e'] at this
  simp only [Real.dist_eq, value_move] at z ⊢; grind

theorem Pt.exists_field (x : D.Pt) : ∃ (K : Lin) (_ : Tensor K) (Λ : UltraOn x.filter (D.locals ⊤) K), Λ.Termwise := by
  obtain ⟨K, _, Λ, t⟩ := UltraOn.exists_sited x.filter (D.locals ⊤)
  refine ⟨K, { rk_tens := fun {ι κ _ _ S X Y} a b => ?_ }, Λ, t⟩
  obtain ⟨X, p, rfl⟩ := Λ.surjective X; obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
  obtain ⟨g, h, T, e, e', o⟩ := Λ.exists_apart p q a b
  have p := Families.perm_mem _ g p; have q := Families.perm_mem _ h q
  rw [← e, ← e', ← Λ.lim_tens p q, ← sub_eq_zero]
  exact tendsto_nhds_unique ((Λ.tendsto_rk (Families.tens _ p q)).sub ((Λ.tendsto_rk p).mul (Λ.tendsto_rk q))) ((tendsto_defect p q o).mono_left x.le)

@[irreducible] def Pt.K (x : D.Pt) : Lin := x.exists_field.choose

theorem Pt.spec (x : D.Pt) : ∃ (_ : Tensor x.K) (Λ : UltraOn x.filter (D.locals ⊤) x.K), Λ.Termwise := by unfold K; exact x.exists_field.choose_spec

instance (x : D.Pt) : Tensor x.K := x.spec.choose
def Pt.Λ (x : D.Pt) : UltraOn x.filter (D.locals ⊤) x.K := x.spec.choose_spec.choose
instance (x : D.Pt) : x.Λ.Termwise := x.spec.choose_spec.choose_spec

theorem Pt.tendsto_corank₂ (x : D.Pt) (h : D.Made Ω F) :
    Tendsto (fun ξ : Index L => (D.P ξ.i).layerCorank 1 ξ.t (F ξ.i) ξ.v) x.filter (𝓝 (Nat.card ι - rk (x.Λ.lim (D.value F)))) :=
  ((x.Λ.tendsto_rk (locals_top h.locals)).const_sub _).congr' (x.le (D.most_good.mono fun _ g => by simp [value, g.1.rk_layer g.2]))

theorem continuous_rk_lim (o : ∀ i, (D.P i).Over Ω) (h : D.locals Ω X) : Continuous fun x : D.Pt => rk (x.Λ.lim X) :=
  continuous_of_near (fun x => x.Λ.tendsto_rk (locals_top h)) fun ε e => by
    have q : 0 < ε / 3 := by positivity
    obtain ⟨F, m, c⟩ := h.1 _ q; obtain ⟨s, p, k⟩ := D.exists_few_corank_sub_above F q
    refine ⟨_, fun i => (Probe.Galois.const (Nat.card ι)).sub ((o i).galois_layerCorank (m i) (1 + s / 2) (s / 2)), (HoldsForFewIndices.or c k).mono_most (by linarith) ?_⟩
    filter_upwards [D.most_good, D.tendsto_t (Ioo_mem_nhdsGT (half_pos p))] with ξ ⟨g, t⟩ l
    have a := (D.P ξ.i).tail_le_corank (s := 1 + s / 2) (by positivity) (half_pos p) g.pos (F ξ.i)
    have b := ((D.P ξ.i).corank_le_tail (s := 1 + s / 2) (by positivity) (half_pos p) g.pos (F ξ.i)).trans
      ((Probe.above_anti _ l.2.le ..).trans (g.above_le_corank t _))
    have r : rk (D.value F ξ) = _ := g.rk_layer t _
    have := abs_rk_sub_le (X ξ) (D.value F ξ)
    rw [add_assoc, add_halves, ← Probe.above] at a; grind

end FiniteCoverTheory.Shadows.Probes
