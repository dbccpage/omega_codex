import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.ProductExactness

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Submodule (span map_le_iff_le_comap)
open Subquotient₃ (ScaledKernel)
open Seeds (raise)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {B : Diagonal.Base X} {D F U : P → ℝ} {l : Filter I} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t a₀ c α s : ℝ} (f : ScaledKernel κ t) (H : (convex P).Convex) {ε : ℝ≥0∞}

local notation "𝔽" => X.self.Fn

variable (a₀) in
structure IsSound : Prop where
  pos : 0 < t ∧ 0 < a₀
  large : IsLarge H.1
  shares : Shares B κ.S
  exact {a : ℝ} : a₀ ≤ a → gap Rk (generic f) (axis X H) (span _ (κ.S.lat (t • a • H.1))) (span _ (κ.S.lat (t • (a + 1) • H.1))) = 0

variable {f H}

theorem IsSound.exists_terms (k : IsSound a₀ f H) {h : (convex P).Convex} (m : F ∈ B.cone) (eq : h.1 = H.1 + F) (large : IsLarge U) {u z} (a : u ∈ secs X ((2 * d + 1) • H.1))
    (b : z ∈ secs X ((2 * d + 1) • h.1)) (central : u ∈ Subring.center 𝔽) : ∃ g ∈ secs X U, IsUnit g ∧ ∃ c : _ → κ.S.E,
      (∀ j, c j ∈ κ.S.poly (t • (0 + (2 * d) • h.1)) (U + t • (2 * d + 1) • H.1)) ∧ ∑ j, onLeft f (axis X h j) * c j = κ.S.x (f.φ u) * κ.S.y (g * f.φ z) := by
  obtain ⟨g, mem, unit, spans⟩ := k.shares _ (B.cone.smul_mem k.pos.1.le (nsmul_mem m (2 * d + 1))) large
  replace spans := spans (isConvex_smul (isConvex_nsmul H.2 (2 * d + 1)) t k.pos.1.le) (f.φ z) (sections_mono₂ (le_of_eq (by rw [eq]; module)) (f.flows.secs.2 b))
  refine ⟨g, mem, unit, ?_⟩
  generalize g * f.φ z = v at spans
  refine AddSubmonoid.closure_induction (Set.forall_mem_image2.2 fun b p n q => ?_) ⟨0, fun _ => zero_mem _, by simp⟩
    (fun _ _ _ _ ⟨v, a, x⟩ ⟨w, b, y⟩ => ⟨v + w, fun j => add_mem (a j) (b j), by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, map_add, x, y]⟩) spans
  obtain ⟨w, i, e⟩ := skoda_flow f h Wild.Base.convex_zero (sections_mono₂ (le_of_eq (by rw [eq]; module)) (mul_mem_sections₂ (f.flows.secs.2 a) p.1))
  exact ⟨fun j => κ.S.x (w j) * κ.S.y n, fun j => AddSubmonoid.subset_closure (Set.mem_image2_of_mem (i j) q), by simp only [← mul_assoc, ← Finset.sum_mul, e, map_mul, p.2]⟩

omit [NeZero d] in
theorem IsHull.poly_le {A : MatrixSequenceModule X} {W} (k : IsHull A W) {p b b' D' G} (m : p ∈ κ.S.poly F G) (x : D + F = D') (y : G = t • (b' - b)) (fin : 𝔤 (cover f A D (W b)) ⊥ ≠ ∞) :
    (cover f A D (W b)).map (joint f A p) ≤ (𝔤).closure (cover f A D' (W b')) := by
  refine AddSubmonoid.closure_induction (Set.forall_mem_image2.2 fun _ p _ q => ?_) (by rw [map_zero]; simp) (fun _ _ _ _ a b => ?_) m
  · exact x ▸ (f.scene A).base_le p q (f.full (k.full _)) (f.full (k.full _)) (f.times_le fun _ e => k.keeps (f.flows.secs.1 (y ▸ e)) (add_sub_cancel ..).le) fin
  rw [map_add]; exact (Submodule.map_add_le ..).trans (sup_le a b)

theorem gauge_divide {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {g : Module.End R V} (i : Function.Injective g) {U M} (fin : G M ⊥ ≠ ∞) :
    G U M ≤ G (Submodule.map g U) M + G (M.map g) M := by
  have e := G.swap (X := M) (Y := M.map g) bot_le bot_le
  rw [← Submodule.map_bot g, G.map_eq i, Submodule.map_bot, ENNReal.add_left_inj fin] at e
  rw [← G.map_eq i, ← e]; exact G.triangle ..

variable {A : I → MatrixSequenceModule X} (W : ∀ i, (P → ℝ) → (A i).Sub) (E : I → P → ℝ)

variable (f H l c) in
structure AreDeep : Prop where
  hull (i : I) : IsHull (A i) (W i)
  pos : 0 < c
  base (i : I) : E i ∈ B.cone ∧ 0 ≤ E i
  deep {s : ℝ} (r : ℕ) : c ≤ s → IsDeepInProduct l f fun i => W i (s • H.1 + r • E i)

variable (f H) in
def mixed (α : ℝ) (p : ℕ) (s : ℝ) (r : ℕ) (i : I) := cover f (A i) (t • α • H.1 + t • p • E i) (W i (s • H.1 + r • E i))

variable {W E} (k : IsSound a₀ f H) (w : AreDeep l c f H W E)
include k

omit [NeZero d] in
theorem IsSound.room (le : a₀ ≤ α) : HasRoom (t • α • H.1) H.1 := smul_smul t α H.1 ▸ hasRoom (mul_pos k.pos.1 (k.pos.2.trans_le le))

include w

theorem AreDeep.trade (x : a₀ ≤ α) (y : c ≤ s) (p r) : letI V i := cover f (A i) (t • α • H.1) (W i (s • H.1 + (r + p) • E i))
    TendsToZero l (fun i => 𝔤 (mixed f H W E α p s r i) (V i)) ∧ TendsToZero l fun i => 𝔤 (V i) (mixed f H W E α p s r i) := by
  simpa only [add_nsmul, add_assoc] using! tendsToZero_trade (f := f) (l := l) H.2 k.large (k.room x) w.hull k.shares k.pos.1 (b := fun i => s • H.1 + r • E i) (F := (p • E ·))
    (fun i => (hasRoom (w.pos.trans_le y)).add (isConvex_nsmul (B.convex (w.base i).1) r)) (fun i => (w.base i).imp (nsmul_mem · p) (nsmul_nonneg · p))
    (by simpa only [add_nsmul, add_assoc] using w.deep (r + p) y)

theorem AreDeep.finite (x : a₀ ≤ α) (y : c ≤ s) (p r) : ∀ᶠ i in l, 𝔤 (mixed f H W E α p s r i) ⊥ ≠ ∞ := by
  filter_upwards [(w.trade k x y p r).1.eventually_ne ENNReal.zero_ne_top, (w.deep (r + p) y).finite κ.free ((k.room x).convex H.2)] with i a b
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨a, b⟩) (Gauge.triangle ..)

theorem AreDeep.bounded (x : a₀ ≤ α) (n : ℕ) : ∃ m : ℝ≥0, ∀ᶠ i in l, 𝔤 (cover f (A i) (t • (α + n) • H.1 + t • n • E i) (W i (c • H.1))) ⊥ ≤ m := by
  replace x := le_add_of_le_of_nonneg x n.cast_nonneg; have cv := (k.room x).convex H.2; have deep := w.deep (0 + n) le_rfl
  obtain ⟨m, bound⟩ := deep.bounded
  refine ⟨1 + ((Rk (κ.S.gen (t • (α + n) • H.1)) ⊥).toNNReal * m + 1), ?_⟩
  filter_upwards [bound, Below.iff.1 (deep.below κ.free cv) 1 one_pos, Tendsto.eventually_le_const one_pos (w.trade k x le_rfl n 0).1] with i a b near
  rw [mixed, zero_smul, add_zero] at near; push_cast [ENNReal.coe_toNNReal (κ.free.finite cv)]
  exact (Gauge.triangle ..).trans (add_le_add near (b.trans (add_le_add_left (mul_le_mul_right a _) _)))

theorem AreDeep.margin (x : a₀ ≤ α) (y : c ≤ s) (r : ℕ) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ i in l,
    𝔤 (cover f (A i) (t • α • H.1) (W i ((s + θ) • H.1 + r • E i))) (cover f (A i) (t • α • H.1) (W i (s • H.1 + r • E i))) ≤ ε := by
  have cv := (k.room x).convex H.2; have rank := κ.free.finite cv; have s0 := w.pos.trans_le y
  obtain ⟨m, bound⟩ := (w.deep r y).bounded
  obtain ⟨n, n0, many⟩ := ENNReal.exists_nat_pos_mul_gt (ENNReal.half_pos pos.ne').ne' (show Rk (κ.S.gen (t • α • H.1)) ⊥ * ((d + 1) * m) ≠ ∞ by finiteness)
  filter_upwards [Ioo_mem_nhdsGT (show 0 < s / ((2 * d + 1) * n) by positivity)] with θ ⟨p, small⟩
  have deep := w.deep r (le_add_of_le_of_nonneg y p.le); have up := smul_nonneg p.le k.large.nonneg
  filter_upwards [bound, Below.iff.1 (deep.below κ.free cv) _ (ENNReal.half_pos pos.ne'), (w.deep r y).finite κ.free cv] with i bound size fin
  rw [lt_div_iff₀ (by positivity)] at small
  have gap := (w.hull i).gap_le 𝔤 (D := s • H.1 + r • E i) (n := n) (isConvex_smul H.2 θ) up (isConvex_congr (isConvex_add₂ (isConvex_nsmul (B.convex (w.base i).1) r) (isConvex_smul H.2 _ (sub_nonneg.2 small.le))))
  replace gap := (ENNReal.mul_le_mul_iff_right (mod_cast n0.ne') (by simp)).1
    ((mul_left_comm ..).trans_le ((mul_le_mul_right (gap.trans (mul_le_mul_right bound _)) _).trans many.le))
  rw [show (s + θ) • H.1 + r • E i = s • H.1 + r • E i + θ • H.1 by module] at size ⊢
  refine ENNReal.le_of_add_le_add_right fin ((Gauge.add_of_le _ (cover_mono f le_rfl ((w.hull i).mono (le_add_of_nonneg_right up))) bot_le).trans_le (size.trans ?_))
  refine (add_le_add_left ((mul_le_mul_right (Gauge.triangle 𝔤 _ (W i (s • H.1 + r • E i)) ⊥) _).trans ((mul_add ..).trans_le
    (add_le_add gap (le_cover (f := f) ((w.hull i).full _) le_rfl)))) _).trans_eq ?_
  rw [add_right_comm, ENNReal.add_halves]; rfl

theorem AreDeep.close (x : a₀ ≤ α) (y : c ≤ s) (p r p' r' : ℕ) (e : r' + p' = r + p) (pos : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ i in l, 𝔤 (mixed f H W E α p' (s + θ) r' i) (mixed f H W E α p s r i) ≤ ε := by
  have half := ENNReal.half_pos pos.ne'
  filter_upwards [w.margin k x y (r + p) half, self_mem_nhdsWithin] with θ small (θ0 : 0 < θ)
  filter_upwards [small, Tendsto.eventually_le_const half ((w.trade k x (le_add_of_le_of_nonneg y θ0.le) p' r').1.add (w.trade k x y p r).2)] with i a b
  rw [e] at b
  exact ((Gauge.triangle ..).trans (add_le_add_right (Gauge.triangle ..) _)).trans ((add_left_comm ..).trans_le ((add_le_add a b).trans_eq (ENNReal.add_halves _)))

set_option maxHeartbeats 800000 in
theorem AreDeep.fades {h : I → (convex P).Convex} (eq : ∀ i, (h i).1 = H.1 + E i) (x : a₀ ≤ α)
    (zero : ∀ (s r : ℕ) i, letI b := (c + s) • H.1 + r • E i; gap 𝔤 (A i).y (along raise (axis X (h i))) (W i b) (W i (b + h i)) = 0) {n : ℕ} (late : d + 1 ≤ n) :
    letI M (n : ℕ) i := cover f (A i) (t • (α • H.1 + n • (h i).1)) (W i (c • H.1)); TendsToZero l fun i => gap 𝔤 (native f (A i)).y (axis X (h i)) (M n i) (M (n + 1) i) := by
  let M (a : ℕ × ℕ × ℕ) := mixed f H W E (α + (a.1 + a.2.1 : ℕ)) a.1 (c + a.2.2) a.2.2
  have high (n : ℕ) : a₀ ≤ α + n := le_add_of_le_of_nonneg x n.cast_nonneg
  have more (n : ℕ) : c ≤ c + n := le_add_of_nonneg_right n.cast_nonneg
  have up i : 0 ≤ (h i).1 := eq i ▸ add_nonneg k.large.nonneg (w.base i).2
  have same {h i U V} : gap 𝔤 (joint f (A i)) (along κ.S.x (along f.φ (axis X h))) U V = gap 𝔤 (native f (A i)).y (axis X h) U V :=
    gap_congr fun j => congrArg (joint f (A i)) (onLeft_center f (axis X h j).2).symm
  have keeps {h : (convex P).Convex} {i D D' Z Z'} j (e : t • h.1 + D = D') (z : Z = Z') :
      cover f (A i) D Z ≤ (cover f (A i) D' Z').comap (joint f (A i) (along κ.S.x (along f.φ (axis X h)) j)) :=
    z ▸ (cover_keeps f (scalars_mem h.2 (axis_mem h j)) e.le).trans_eq (congrArg (Submodule.comap · _) (congrArg (joint f (A i)) (onLeft_center f (axis X h j).2)))
  let V (a : ℕ × ℕ × ℕ) i := cover f (A i) (t • (α + (a.1 + a.2.1 : ℕ)) • H.1) (W i ((c + a.2.2) • H.1 + (a.2.2 + a.1) • E i))
  have near {y : I → Fin (d + 1) → _} (a b : ℕ × ℕ × ℕ) (z : TendsToZero l fun i => gap 𝔤 (joint f (A i)) (y i) (V a i) (V b i)) : TendsToZero l fun i => gap 𝔤 (joint f (A i)) (y i) (M a i) (M b i) :=
    (((w.trade k (high (b.1 + b.2.1)) (more b.2.2) b.1 b.2.2).1.mul (2 ^ (d + 1))).add (z.add ((w.trade k (high (a.1 + a.2.1)) (more a.2.2) a.1 a.2.2).2.mul (2 ^ (d + 1))))).mono
      fun i => gap_near
  have left : IsExact l (fun _ => 𝔤) (joint f <| A ·) M (fun _ => along κ.S.x (along f.φ (axis X H))) (0, 1, 0) :=
    ⟨⟨fun _ => ((whole_axis k.large.nonneg).along _).along _, fun a i j => keeps j (by dsimp; module) rfl⟩, fun a => near _ _ <| ((w.deep (a.2.2 + a.1) (more a.2.2)).left
      (fun i => (w.hull i).full _) ((k.room (high (a.1 + (a.2.1 + 1)))).convex H.2) (le_of_eq (by module)) (by simpa [add_assoc] using k.exact (high (a.1 + a.2.1)))).mono fun _ => same.le⟩
  have right : IsExact l (fun _ => 𝔤) (joint f <| A ·) M (fun i => along κ.S.y (along f.φ (axis X (h i)))) (0, 0, 1) := by
    have keeps {i b b'} j (e : b + (h i).1 = b') := (w.hull i).keeps (scalars_mem (h i).2 (axis_mem (h i) j)) e.le
    refine ⟨⟨fun i => ((whole_axis (up i)).along _).along _, fun a i j => keeps_right (keeps j (by rw [eq]; dsimp; module))⟩, fun a => near _ _ ?_⟩
    exact (w.deep _ (more _)).right (fun i => ⟨(w.hull i).full _, (w.hull i).full _⟩) ((k.room (high _)).convex H.2) (fun i j => keeps j (by rw [eq]; dsimp; module))
      fun i => by convert zero a.2.2 (a.2.2 + a.1) i using 3; rw [eq]; dsimp; module
  have words (n : ℕ) : ∃ S, AreWords l (fun _ => 𝔤) (joint f <| A ·) M (0, n, n) S ∧ ∀ v ∈ S, ∀ i, ∃ u ∈ scalars X (n • H.1), ∃ z ∈ scalars X (n • (h i).1),
      κ.S.x (f.φ u) * κ.S.y (f.φ z) = v i := by
    induction n with
    | zero =>
      have one (D : P → ℝ) : 1 ∈ scalars X (0 • D) := ⟨1, X.self.all.one (zero_smul ℕ _).ge, map_one _⟩
      exact ⟨_, .nil, fun _ e i => ⟨1, one _, 1, one _, by simp [Set.mem_singleton_iff.1 e]⟩⟩
    | succ n ih =>
      obtain ⟨S, a, b⟩ := ih
      refine ⟨_, by simpa [add_comm] using (a.cons right).cons left, ?_⟩
      rintro _ ⟨_, ⟨v, m, _, ⟨p, rfl⟩, rfl⟩, _, ⟨q, rfl⟩, rfl⟩ i
      obtain ⟨u, x, z, y, e⟩ := b v m i
      refine ⟨_, succ_nsmul H.1 n ▸ scalars_mul x (axis_mem H q), _, succ_nsmul (h i).1 n ▸ scalars_mul y (axis_mem (h i) p), ?_⟩
      simp only [Pi.mul_apply, ← e, map_mul]
      exact (((along κ.S.x (along f.φ (axis X H)) q).2.comm _).right_comm _).trans (congrArg (· * _) (mul_assoc ..).symm)
  obtain ⟨⟨S, words, form⟩, n, rfl⟩ := And.intro (words (2 * d + 1)) (Nat.exists_eq_add_of_le' late)
  refine (words.fades (x := fun i => along κ.S.x (along f.φ (axis X (h i)))) (h := (1, 0, 0))
    ⟨fun i => ((whole_axis (up i)).along _).along _, fun a i j => keeps j (by rw [eq]; dsimp; module) rfl⟩ ?_ (n, 0, 0)).mono fun i => same.ge.trans_eq ?_
  swap; · congr 1 <;> refine congrArg₂ (cover f (A i) · <| W i ·) ?_ ?_ <;> simp only [eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] <;> module
  rintro v m ⟨p, q, r⟩ ε pos
  have close := w.close k (ε := ε / 2) (high (p + (q + (2 * d + 1)))) (more (r + (2 * d + 1))) p (r + (2 * d + 1))
  obtain ⟨θ, θ0, a, b⟩ := ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and
    ((close (p + (2 * d + 1)) r (by omega) (ENNReal.half_pos pos.ne')).and (close _ _ rfl (ENNReal.half_pos pos.ne')))).exists
  filter_upwards [a, b, w.finite k (high (p + 1 + q)) (more r) (p + 1) r, w.finite k (high (p + (q + (2 * d + 1)))) (more (r + (2 * d + 1))) p (r + (2 * d + 1))] with i a b first second
  obtain ⟨u, x, z, y, e⟩ := form v m i
  obtain ⟨g, mem, unit, c, poly, sum⟩ := k.exists_terms (w.base i).1 (eq i) (large_smul k.pos.1 (large_smul θ0 k.large)) (scalars_mem (isConvex_nsmul H.2 _) x)
    (scalars_mem (isConvex_nsmul (h i).2 _) y) (scalars_central x)
  obtain ⟨σ, val⟩ := unit.map κ.S.y
  refine ⟨(σ⁻¹ * c ·), (σ.mul_right_inj).1 ?_, fun j => (gauge_divide 𝔤 ((f.scene (A i)).T.injective_act σ) second).trans ((add_le_add ?_ ?_).trans_eq (ENNReal.add_halves _))⟩
  · rw [← e, ← ((PartialClassEmbedding.central_map κ.S.x (PartialClassEmbedding.central_map f.φ (scalars_central x))).comm _).left_comm, val, ← map_mul, ← sum, Finset.mul_sum, ← val]
    exact Finset.sum_congr rfl fun j _ => by rw [← ((along κ.S.x _ j).2.comm _).left_comm, σ.mul_inv_cancel_left, onLeft_center f (Subtype.prop _)]; rfl
  · refine (Gauge.mono_left _ (le_of_eq_of_le ?_ ((w.hull i).poly_le (poly j) ?_ ?_ first))).trans ((Gauge.closure_left ..).trans_le a)
    · exact (Submodule.map_comp ..).symm.trans (congrArg (Submodule.map · _) ((map_mul (joint f (A i)) ..).symm.trans (congrArg _ (σ.mul_inv_cancel_left _))))
    all_goals simp only [eq, zero_add, Nat.cast_add]; module
  refine (Gauge.mono_left _ ((w.hull i).poly_le (F := 0) (AddSubmonoid.subset_closure ⟨1, one_mem_secs_of_nonneg le_rfl, g, mem, by simp [val]⟩) (add_zero _) ?_ second)).trans
    ((Gauge.closure_left ..).trans_le b)
  module

end FormsAsCovers.Summit.Far.Second
