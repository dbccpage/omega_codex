import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.ProductRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Frame.KernelFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.CommonRegularSheaf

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

section
variable {A R V : Type} [Ring A] [Ring R] [AddCommGroup V] [Module R V] {m n K : ℕ} {G : Gauge R} {ρ : A →+* Module.End R V} {x : Fin n → Subring.center A}
  {y : Fin m → Subring.center A} {M M' U U' : Submodule R V} {N : ℕ → Submodule R V}

theorem gap_null (z : gap G ρ x M M' = 0) (a : G M U = 0) (b : G U' M' = 0) : gap G ρ x U U' = 0 := nonpos_iff_eq_zero.1 ((gap_near (M := M) (M' := M')).trans_eq (by simp [z, a, b]))

theorem IsWhole.gap_zero (h : IsWhole x) (z : ∀ k, Regular.koszulHomologyLength₂ G ρ (x · |>.1) (N <| k + ·) = 0) : gap G ρ x (N n) (N (n + 1)) = 0 := by
  refine nonpos_iff_eq_zero.1 (h.gap_le.trans (Finset.sum_nonpos fun p m => ?_))
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range.1 m).le
  rw [congrArg N e, congrArg (N <| · + 1) e]
  refine (G.anti_right ?_).trans ((G.self_inf ..).trans_le ((G.mono_left (inf_le_inf_right _ (Submodule.pi_mono fun T _ => by split <;> simp_all [add_assoc]))).trans (z k).le))
  rintro _ ⟨⟨a, -⟩, c, b, rfl⟩
  refine ⟨fun T => if T.card = p then c T else 0, fun T _ => by dsimp only; split; exacts [‹T.card = p› ▸ b T trivial, rfl], funext fun T => ?_⟩
  obtain e | e := eq_or_ne T.card (p + 1)
  · rw [delta_apply, Regular.matrix_koszul]; exact Finset.sum_congr rfl fun j i => by simp [i, e]
  rw [(mem_level.1 a).2 T e, delta_apply]
  exact Finset.sum_eq_zero fun j i => by simp [show (T.erase j).card ≠ p by have := Finset.card_erase_add_one i; omega]

theorem gap_change (sec : ℕ → Set A) (one : 1 ∈ sec 0) (mul : ∀ k, ∀ s ∈ sec k, ∀ j, s * y j ∈ sec (k + 1)) (keeps : ∀ a k, ∀ s ∈ sec k, N a ≤ (N (a + k)).comap (ρ s))
    (old : IsWhole y) (new : IsWhole x) (mem : ∀ j, (x j).1 ∈ sec 1) (skoda : ∀ s ∈ sec (K + 1), ∃ c : _ → A, (∀ j, c j ∈ sec K) ∧ ∑ j, x j * c j = s)
    (zero : ∀ k, gap G ρ y (N k) (N (k + 1)) = 0) : gap G ρ x (N n) (N (n + 1)) = 0 := by
  have words (k : ℕ) : ∃ S, AreWords (I := Unit) ⊤ (fun _ => G) (fun _ => ρ) (fun k _ => N k) k S ∧ ∀ w ∈ S, ∀ i, w i ∈ sec k := by
    induction k with
    | zero => exact ⟨_, .nil, fun _ e _ => e ▸ one⟩
    | succ k ih =>
      obtain ⟨S, a, b⟩ := ih
      refine ⟨_, add_comm 1 k ▸ a.cons (x := fun _ => y) ⟨⟨fun _ => old, fun a _ j => keeps a 1 _ (by simpa using mul 0 1 one j)⟩, fun k => .zero fun _ => zero k⟩, ?_⟩
      rintro _ ⟨w, m, _, ⟨j, rfl⟩, rfl⟩ i; exact mul _ _ (b w m i) j
  obtain ⟨S, a, b⟩ := words (K + 1)
  simpa using tendsto_const_nhds_iff.1 <| a.fades (x := fun _ => x) (h := 1) ⟨fun _ => new, fun a _ j => keeps a 1 _ (mem j)⟩ (fun w m a _ _ => .of_forall fun i =>
    (skoda _ (b w m i)).imp fun c k => ⟨k.2, fun j => (G.eq_zero (map_le_iff_le_comap.2 (add_comm 1 K ▸ add_assoc a 1 K ▸ keeps _ _ _ (k.1 j)))).trans_le bot_le⟩) 0

end

variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] [Fintype ι] {d d₀ n : ℕ} [NeZero d] {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {a b : P → ℝ} {ρ : ℝ}

local notation "𝔽" => X.self.Fn

def IsKoszul (A : Native X) (Γ : (P → ℝ) → A.Sub) : Prop := ∀ h : (convex P).Convex, 0 ≤ h.1 → ∃ x : Fin (d + 1) → Subring.center 𝔽, IsWhole x ∧
  (∀ j, (x j).1 ∈ X.self.secs h.1) ∧ ∀ ⦃a⦄, IsConvex a → gap 𝔤 A.y x (Γ (a + (d + 1) • h.1)) (Γ (a + (d + 1 + 1) • h.1)) = 0

theorem IsWhole.of_map {F G : Type} [OpField F] [OpField G] {x : Fin n → Subring.center F} (φ : F →ₒ G) (h : IsWhole (Second.along φ x)) : IsWhole x := by
  choose t e using fun j => OpField.regular (x j).1
  have key (s : Finset (Fin n)) : ∃ p : F, 1 - p ∈ Ideal.span (.range (x · |>.1)) ∧ ∀ j ∈ s, x j * p = 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp⟩
    | insert j s _ ih =>
      obtain ⟨p, m, z⟩ := ih
      refine ⟨p * (1 - t j * x j), ?_, (Finset.forall_mem_insert ..).2 ⟨?_, fun i k => by rw [← mul_assoc, z i k, zero_mul]⟩⟩
      · convert add_mem m (Ideal.mul_mem_left _ (p * t j) (Ideal.subset_span ⟨j, rfl⟩)) using 1; noncomm_ring
      rw [((x j).2.comm p).left_comm, mul_one_sub, ← mul_assoc _ (t j), e, sub_self, mul_zero]
  obtain ⟨⟨p, m, z⟩, w, sum⟩ := And.intro (key .univ) h
  obtain rfl : p = 0 := norm_eq_zero.1 <| by
    rw [← φ.rank_map, ← one_mul (φ p), ← sum]; simp [Finset.sum_mul, Second.along, mul_assoc, ← map_mul, z]
  exact Ideal.mem_span_range_iff_exists_fun.1 (by simpa using m)

omit [NeZero d] in
theorem isKoszul (Y : X.Over) (pos : 0 < ρ) : IsKoszul (Native.free Y pos) (Free.rows Y pos) := fun h up => by
  obtain ⟨y, chart, each⟩ := PartialClassEmbedding.exists_ground Y.flat h.2
  choose _ s mem e using each
  replace e j : PartialClassEmbedding.groundFn Y.flat (X.self.fn (s j)) = Y.flat.fn (y j) := (PartialClassEmbedding.fn_ground Y.flat _).symm.trans (congrArg _ (e j))
  let x j : Subring.center 𝔽 := ⟨X.self.fn (s j), Subring.mem_center_iff.2 fun g => sub_eq_zero.1 <| norm_eq_zero.1 <| by
    rw [← (PartialClassEmbedding.groundFn Y.flat).rank_map, map_sub, map_mul, map_mul, e]
    obtain ⟨g, eq⟩ : ∃ s, Y.flat.fn s = PartialClassEmbedding.groundFn Y.flat g := UltraPower.mk_surjective late _
    rw [← eq, (((y j).2.comm g).map _).eq, sub_self, norm_zero]⟩
  have whole : IsWhole x := .of_map (PartialClassEmbedding.groundFn Y.flat) <| by
    obtain ⟨b, -, eq⟩ := Summit.Model.Over.koszul_of_isChart chart Wild.Base.convex_zero (c := fun T => if T = .univ then 1 else 0)
      (fun T => by split; exacts [Y.flat.all.one (add_nonneg le_rfl (nsmul_nonneg up _)), zero_mem _])
      (funext fun T => Finset.sum_eq_zero fun i _ => by simp [show T.erase i ≠ .univ from fun e => T.notMem_erase i (e ▸ Finset.mem_univ i)])
    refine ⟨fun j => Y.flat.fn (RamanujanBound.Koszul.sign j .univ • b (Finset.univ.erase j)), .trans ?_ ((congrArg Y.flat.fn ((congrFun eq .univ).trans (ite_eq_left rfl))).trans (map_one _))⟩
    refine (Finset.sum_congr rfl fun j _ => (congrArg _ (e j)).trans ((map_mul ..).symm.trans (congrArg _ ?_))).trans (map_sum ..).symm
    rw [smul_mul_assoc, ← ((y j).2.comm _).eq]; rfl
  refine ⟨x, whole, fun j => ⟨_, mem j, rfl⟩, fun a cv => whole.gap_zero (N := fun k => Free.rows Y pos (a + k • h.1)) fun k => Gauge.eq_zero _ fun c m => ?_⟩
  obtain ⟨⟨L, z, l, par, rfl⟩, Q, q⟩ := And.intro chart (X.exists_near (isConvex_add₂ cv (isConvex_nsmul h.2 k)))
  have row (j : ℕ) : Free.rows Y pos (a + (k + j) • h.1) = _ := (congrArg _ (by module)).trans (Free.rows_eq (q.add (Tests.Tower.near_nsmul l j)))
  have val (c : _ → Free.FreeAmbientModule Y pos) S : delta (Native.free Y pos).y x c S = ∑ i ∈ S, RamanujanBound.Koszul.sign i S • Y.flat.fn (z · i) • c (S.erase i) :=
    (delta_apply ..).trans (Finset.sum_congr rfl fun j _ => congrArg (RamanujanBound.Koszul.sign j S • · • c _) (e j))
  obtain ⟨b, i, eq⟩ := Free.koszul_pads par l q (fun S => (row _).le (m.1 S trivial)) fun S => (val c S).symm.trans (congrFun m.2 S)
  exact ⟨b, fun S _ => (row _).ge (i S), funext fun S => (val b S).trans (eq S)⟩

def steady : 𝔽 →ₒ X.self.flat.Fn := (UltraPower.diag late).comp ((UltraPower.diag late).comp (UltraPower.diag late))

theorem steady_mem {h : (convex P).Convex} {s} (m : s ∈ X.self.secs h.1) : steady s ∈ X.self.wide.sec h.1 := by
  obtain ⟨z, i, rfl⟩ := m; exact Free.seq_mem (Y := X.self) (g := (convex P).polar h) (s := fun _ => z) (fun _ => i) h.2

theorem spent_lim {A : Native X} (L : A.Limit) [Boxes.Faithful L] (x : Fin n → Subring.center 𝔽) {U V} (full : A.Full U) (top : A.Full V) (fin : 𝔤 V ⊥ ≠ ∞)
    (keeps : ∀ j, U ≤ V.comap (A.y (x j))) : spent 𝔤 L.w (along steady x) (L.lim U) = spent 𝔤 A.y x U := by
  obtain ⟨e, u, -⟩ := Robustness.Bridge.exists_units_off (K := X.self.C) (Finset (Fin n)) Set.countable_empty
  have comm i j S T : Commute (emb _ 𝔽 (e i j)) (Regular.koszul (x · |>.1) S T) := .sum_right _ _ _ fun k _ => ((x k).2.comm _).symm.smul_right _
  rw [spent, spent, show delta L.w (along steady x) = delta (L.w.comp steady.toRingHom) x from LinearMap.ext fun c => funext fun T => by rw [delta_apply, delta_apply]; rfl, delta, delta,
    Regular.gauge_matrix _ (L.w.comp steady.toRingHom) (u.map (emb _ 𝔽).toRingHom) comm (fun _ _ _ => L.maps fun _ => full _) ∅,
    Regular.gauge_matrix _ A.y (u.map (emb _ 𝔽).toRingHom) comm (fun _ _ _ => full _) ∅, ← Boxes.Faithful.size (L := L) (iSup_le fun T => map_le_iff_le_comap.2 fun v m => ?_) top fin]
  · simp only [← Finset.sup_univ_eq_iSup, Finset.apply_sup_eq_sup_comp L.lim L.sup L.bot]; congr 3; exact funext fun _ => L.map ..
  simp only [Submodule.mem_comap, Regular.koszul, map_sum, map_mul, map_zsmul, LinearMap.sum_apply, Module.End.mul_apply]
  exact sum_mem fun S _ => sum_mem fun j _ => top _ (zsmul_mem (S := A.Sub) (K := V) (keeps j m) _)

set_option maxHeartbeats 600000 in
theorem IsKoszul.gap_hull {A : Native X} {Γ} (k : IsKoszul A Γ) (free : Boxes.IsFree A Γ ρ) (L : A.Limit) [Boxes.Faithful L] (cv : IsConvex a) (large : IsLarge a)
    {h : (convex P).Convex} (up : 0 ≤ h.1) (low : IsConvex (b - (d + 1) • h.1)) (room : IsConvex (a + b - (2 * d + 2) • h.1)) :
    gap 𝔤 L.host.y (along raise (axis X h)) (L.hull (Γ a) b) (L.hull (Γ a) (b + h)) = 0 := by
  obtain ⟨x, whole, mem, zero⟩ := k h up
  have maps {D D'} (e : h.1 + D = D') j : Γ D ≤ (Γ D').comap (A.y (x j)) := let ⟨_, m, eq⟩ := mem j; eq ▸ e ▸ free.maps m
  have fin {D} (c : IsConvex D) : 𝔤 (Γ D) ⊥ ≠ ∞ := (free.size c).trans_ne ENNReal.ofReal_ne_top
  have limit {D} (c : IsConvex (D - (d + 1) • h.1)) : gap 𝔤 L.w (along steady x) (L.lim (Γ D)) (L.lim (Γ (h.1 + D))) = 0 := by
    have next : IsConvex (h.1 + D) := isConvex_congr (isConvex_add₂ c (isConvex_nsmul h.2 (d + 2)))
    refine nonpos_iff_eq_zero.1 (gap_le_of (fun j => L.maps fun _ => maps rfl j) (ne_top_of_le_ne_top (fin next) (L.gauge_bot _)) ?_)
    grw [spent_lim L x (free.full _) (free.full _) (fin (isConvex_add₂ h.2 next)) (maps rfl), spent_lim L x (free.full _) (free.full _) (fin next) (maps rfl), L.gauge_bot,
      ← gap_add (maps rfl), show gap 𝔤 A.y x (Γ D) (Γ (h.1 + D)) = 0 by convert zero c using 3 <;> module, zero_add, add_zero]
  have back {D} (c : IsConvex D) : 𝔤 (L.lim (Γ (a + D))) (L.hull (Γ a) D) = 0 := by
    have e := Gauge.swap 𝔤 (X := L.lim (Γ (a + D))) (Y := L.hull (Γ a) D) bot_le bot_le
    rwa [free.size_hull L cv large c, free.size_lim L (isConvex_add₂ cv c), ENNReal.add_left_inj ENNReal.ofReal_ne_top, free.hull_le L cv c] at e
  have key := gap_change (G := 𝔤) (ρ := L.w) (N := fun k => L.hull (Γ a) (b - (d + 1) • h.1 + k • h.1)) (x := along (termwise X) (axis X h)) (y := along steady x) (K := 2 * d)
    (fun k => X.self.wide.sec (k • h.1)) (X.self.wide.one (zero_smul ℕ _).ge)
    (fun k s m j => wide_congr (X.self.wide.mul m (steady_mem (mem j))))
    (fun _ _ _ m => LatticeTranslates.spanned_keeps (wide_congr m)) (whole.along steady) ((whole_axis up).along _) (fun j => wide_congr (mem_sections_iff_termwise.1 (scalars_mem h.2 (axis_mem h j))))
    (fun s m => by simpa only [zero_add] using! skoda_wide h Wild.Base.convex_zero (wide_congr m)) fun k =>
      gap_null (limit (isConvex_congr (isConvex_add₂ room (isConvex_nsmul h.2 k)))) (back (isConvex_add₂ low (isConvex_nsmul h.2 k))) (by convert free.hull_le L cv (isConvex_add₂ low (isConvex_nsmul h.2 (k + 1))) using 4; module)
  rw [gap_congr (ρ := L.host.y) (x := along raise (axis X h)) (σ := L.w) (y := along (termwise X) (axis X h)) fun j => L.y_raise _]
  convert key using 3 <;> module

variable {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t c : ℝ}

theorem isSound [NeZero d₀] (f : ScaledKernel κ t) (t0 : 0 < t) (shares : Shares B κ.S) (π : Lined ι X₀ X) {H : (convex P).Convex} {H₀} (cv : IsConvex H₀) (old : IsLarge H₀) (large : IsLarge H.1)
    (c0 : 0 ≤ c) (near : H.1 ∈ Set.Icc (H₀ ∘ π.fst) (π.up H₀ c)) (full : {s : ℝ | IsConvex (0 + s • H₀) ∧ ¬π.IsFull κ.S (0 + s • H₀)}.Countable)
    (reg : ∀ ⦃L x D⦄, X₀.self.all.IsChart L x → IsConvex D → 0 ≤ L → 0 ≤ D → Regular.koszulHomologyLength₂ Rk ((Module.toModuleEnd κ.S.Φᵐᵒᵖ (S := κ.S.E) κ.S.U).comp (π.link.under κ.S).x.toRingHom)
      (X₀.self.fn <| x ·) (fun n => (π.link.under κ.S).gen (D + n • L)) = 0) : IsSound (d₀ + d + 2) f H := by
  have le {s : ℝ} (p : 0 ≤ s) {z} (m : z ∈ secs X₀ (s • H₀)) : π.link.fn z ∈ secs X (s • H.1) := sections_mono₂ (smul_le_smul_of_nonneg_left near.1 p) <| by
    obtain ⟨z, rfl⟩ := mk₂_surjective z
    exact (congrArg (· ∈ secs X ((s • H₀) ∘ π.fst)) (Seeds.twice_mk π.link.old z)).mpr ((mk_mem_secs_iff_tendsto (π.hom.isPull.convex (isConvex_smul cv s p))).2
      (((π.systems (isConvex_smul cv s p)).comp ((mk_mem_secs_iff_tendsto (isConvex_smul cv s p)).1 m)).congr fun _ => Set.image_singleton))
  have sub {s : ℝ} (p : 0 ≤ s) : (π.link.under κ.S).gen (s • H₀) ≤ κ.S.gen (s • H.1) :=
    Gauge.closure_mono _ (Submodule.span_mono (Set.forall_mem_image2.2 fun _ m _ k => Set.mem_image2_of_mem (le p m) k))
  have same {s : ℝ} (p : 0 < s) : Rk (κ.S.gen (s • H.1)) ((π.link.under κ.S).gen (s • H₀)) = 0 := by
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top (κ.free.finite (isConvex_smul H.2 s)) (Gauge.mono_left _ (sub p.le))) ?_)
    rw [Gauge.add_of_le _ (sub p.le) bot_le, zero_add]
    refine ENNReal.le_of_forall_pos_le_add fun ε pos _ => ?_
    obtain ⟨θ, rank, θ0, small⟩ := ((eventually_rank κ.free H.2 large (hasRoom p) (ENNReal.coe_pos.2 pos)).and (Ioo_mem_nhdsGT p)).exists
    obtain ⟨u, good, x, y⟩ := (full.dense_compl ℝ).exists_between (sub_lt_self s θ0)
    have u0 : 0 ≤ u := by linarith
    replace good : π.IsFull κ.S (u • H₀) := by simpa [isConvex_smul cv u u0] using good
    refine (rank_mono (le_add_of_nonneg_right (smul_nonneg θ0.le large.nonneg))).trans (rank.trans (add_le_add_left ((rank_mono ?_).trans
      ((good (u * c) (by positivity)).trans_le (rank_mono (smul_le_smul_of_nonneg_right y.le old.nonneg)))) _))
    rw [← sub_smul]; exact (smul_le_smul x.le near.2 (by linarith) (large.nonneg.trans near.2)).trans_eq (by rw [Lined.up, smul_add, smul_smul]; rfl)
  refine ⟨⟨t0, by positivity⟩, large, shares, fun {a} high => ?_⟩
  obtain ⟨a, a0, rfl⟩ := exists_nonneg_add_of_le high
  let h : (convex P₀).Convex := ⟨t • H₀, isConvex_smul cv t⟩; have up : 0 ≤ h.1 := smul_nonneg t0.le old.nonneg
  obtain ⟨z, chart, mem, e⟩ := (X₀.self.all.exists_params (g' := (convex P₀).polar h) h.2).choose_spec.2.1
  replace e : (axis X₀ h · |>.1) = (X₀.self.fn <| z ·) := funext fun j => congrArg X₀.self.fn ((congrArg _ (e j)).trans (Tests.Filtration.value_of (mem j)))
  have key := gap_change (G := Rk) (ρ := (Module.toModuleEnd κ.S.Φᵐᵒᵖ (S := κ.S.E) κ.S.U).comp κ.S.x.toRingHom) (x := along f.φ (axis X H)) (y := along π.link.fn (axis X₀ h))
    (N := fun k => span _ (κ.S.lat ((t * (a + k + d₀ + 1)) • H.1))) (K := 2 * d) (fun k => secs X (t • (0 + k • H.1))) (one_mem_secs_of_nonneg (by simp))
    (fun k s m j => sections_mono₂ (le_of_eq (by module)) (mul_mem_sections₂ m (le t0.le (scalars_mem h.2 (axis_mem h j))))) (fun _ _ _ m => (spanned_lat κ.S).keeps m (le_of_eq (by module)))
    ((whole_axis up).along _) ((whole_axis large.nonneg).along _) (fun j => f.flows.secs.2 (by simpa using scalars_mem H.2 (axis_mem (X := X) H j)))
    (f.flows.onto.forall.2 fun s m => let ⟨w, k, e⟩ := skoda H Wild.Base.convex_zero (f.flows.secs.1 m)
      ⟨(f.φ <| w ·), (f.flows.secs.2 <| k ·), by simpa only [map_sum, map_mul] using! congrArg f.φ e⟩) fun k => by
      refine gap_null ?_ ((Gauge.le_closure_iff _).1 (sub (by positivity))) ((Gauge.closure_left ..).symm.trans (same (by positivity)))
      refine (gap_congr (σ := (Module.toModuleEnd κ.S.Φᵐᵒᵖ (S := κ.S.E) κ.S.U).comp (π.link.under κ.S).x.toRingHom) (y := axis X₀ h) (by exact fun _ => rfl)).trans ?_
      convert (whole_axis (X := X₀) up).gap_zero (G := Rk) (N := fun n => (π.link.under κ.S).gen ((a + k) • h.1 + n • h.1)) fun n => by
        simpa only [e, add_nsmul, add_assoc] using! reg chart (isConvex_add₂ (isConvex_smul h.2 (a + k)) (isConvex_nsmul h.2 n)) up (by positivity) using 3 <;> simp only [h] <;> module
  rw [gap_congr (ρ := generic f) (x := axis X H) (σ := (Module.toModuleEnd κ.S.Φᵐᵒᵖ (S := κ.S.E) κ.S.U).comp κ.S.x.toRingHom) (y := along f.φ (axis X H)) fun j =>
    congrArg (Module.toModuleEnd κ.S.Φᵐᵒᵖ κ.S.U) (onLeft_center f (axis X H j).2)]
  convert key using 4 <;> module

end FormsAsCovers.Summit.Far.Second
