import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.ShortRepresentatives
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ThickPoint

noncomputable section

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model Pairing
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (Close)
open Submodule (span subset_span span_le mem_sup)
open scoped Pointwise ENNReal

local notation "I" => ℕ × ℕ × ℕ

namespace Seeds

variable {K L F R M : Type} [OpField K] [OpField L] [OpField F] [Consts K F] [Consts L F] [Ring R] [AddCommGroup M] [Module R M] (G : Gauge R) {V : Set F} {δ r : ℝ}

theorem HasFewFunctions.exists_basis [Serves K F] (le : range (emb K F) ⊆ range (emb L F)) (f : V.Finite) : HasFewFunctions L δ r V →
    ∃ T : Set F, T.Finite ∧ T ⊆ span Kᵐᵒᵖ V ∧ Rk (span Kᵐᵒᵖ T) ⊥ ≤ .ofReal r ∧ ∃ y : F, ‖y‖ ≤ δ ∧ span Lᵐᵒᵖ V ≤ span Lᵐᵒᵖ T ⊔ ideal L y := fun ⟨_, y, n, up⟩ => by
  obtain ⟨j, e⟩ := exists_lift (emb L F) (emb K F) fun a => le ⟨a, rfl⟩
  let _ : Consts K L := ⟨j⟩
  have : Serves K L := ⟨fun g T x c k => (Serves.out (K := K) g T (emb L F <| x ·) c k).imp fun _ h =>
    ⟨h.1, h.2.1, fun n => (emb L F).injective (by simpa [show emb K L = j from rfl, e, map_smul] using h.2.2 n)⟩⟩
  lift V to Finset F using f
  obtain ⟨c, sum, low⟩ := exists_complement (K := K) (F := L) (ideal L y).mkQ V
  have quot (A : Set F) : Rk (span Lᵐᵒᵖ ((ideal L y).mkQ '' A)) ⊥ = Rk (span Lᵐᵒᵖ A) (ideal L y) := by rw [← Submodule.map_span, Rk.map_bot, Submodule.ker_mkQ]
  rw [quot] at sum
  replace low := low.trans_eq (.trans (by simp only [image_image, ← e]; rfl) (quot ((fun a => a * emb K F (c a)) '' V)))
  have sub : (fun a => a * emb K F (c a)) '' V ⊆ span Kᵐᵒᵖ (V : Set F) := image_subset_iff.2 fun a m => Submodule.smul_mem _ (op (c a)) (subset_span m)
  obtain ⟨-, w, z, k⟩ := HasFewFunctions.biUnion (K := K) (δ := 0) V fun a _ => ⟨norm_nonneg _, 0, norm_zero.le, Rk_smul_le (c a) a _⟩
  obtain rfl : w = 0 := by simpa using z
  exact ⟨_, V.finite_toSet.image _, sub, le_trans (by rwa [sum, image_eq_iUnion, ← ideal_zero]) up, y, n, (Free.saturated_ideal y).sup_of_field (Submodule.fg_span (toFinite _))
    (Rk_eq_zero_of_le (span_le.2 fun _ m => span_tower le (sub m)) (by simp [sum]) (sum.trans_le low))⟩

theorem exists_finite_right {α : Type} {S : Set α} {Y : α → Submodule R M} {X r} (fin : G X ⊥ ≠ ∞) (h : G X (⨆ a ∈ S, Y a) < r) : ∃ A ⊆ S, A.Finite ∧ G X (⨆ a ∈ A, Y a) < r := by
  have mono : Monotone fun s : Finset S => ⨆ a ∈ s, Y a := fun _ _ l => biSup_mono fun _ m => l m
  rw [iSup_subtype', iSup_eq_iSup_finset, G.iSup_right (i := ∅) mono.directed_le (by simpa using fin)] at h
  obtain ⟨s, l⟩ := iInf_lt_iff.1 h
  exact ⟨_, Subtype.coe_image_subset S s, toFinite _, by rwa [iSup_image]⟩

theorem gauge_le_inside {X Y Z : Submodule R M} (a : X ≤ Z) (b : Y ≤ Z) (W) : G X Y ≤ G X (Y ⊔ W) + G (Z ⊓ W) ⊥ := by
  grw [G.triangle X ((Y ⊔ W) ⊓ Z), G.inf_le_add, G.eq_zero a, add_zero, sup_inf_assoc_of_le _ b, G.self_sup, inf_comm, G.anti_right (X := Z ⊓ W) bot_le]

theorem Ann.ker_le {q g : F} [Module F M] [SMulCommClass F R M] (h : Ann q g) : (DistribSMul.toLinearMap R M q).ker = g • ⊤ := le_antisymm
  (fun v (e : q • v = 0) => let ⟨a, b, o⟩ := h.one; ⟨b • v, trivial, by simpa [add_smul, mul_smul, e] using congr($o • v)⟩) fun _ ⟨v, _, e⟩ => by simp [← e, smul_smul, h.zero]

theorem Ann.lim {J : Type} [Countable J] {q g : J → F} (U : Ultrafilter J) (h : ∀ i, Ann (q i) (g i)) : Ann (UltraPower.mk U q) (.mk U g) := by
  choose a b o using (h · |>.one)
  exact ⟨by rw [← map_mul, show q * g = 0 from funext (h · |>.zero), map_zero], .mk U a, .mk U b, by
    rw [← map_mul, ← map_mul, ← map_add, show a * q + g * b = 1 from funext o, map_one]⟩

end Seeds

namespace Fibration.Seed

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (Z : B.Seed) (S : B.Square) {D : P → ℝ} {ε θ r : ℝ} {N N' : I → Set S.G} {𝒵 𝒵' : Set (ℕ × ℕ → S.G)}

abbrev of (N : I → Set S.G) : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S) := Ambient.of _ _ _ N

theorem of_le (h : ∀ q, N q ⊆ span X.Fᵐᵒᵖ (N' q)) : Z.of S N ≤ Z.of S N' := Ambient.lim_mono fun q => span_le.2 (image_subset_iff.2 fun _ m => ev_mem_span (h q m))

theorem smul_of (f : I → S.G) (N) : UltraPower.mk tripleUltrafilter f • Z.of S N = Z.of S fun q => (f q * ·) '' N q := by
  have e (q) : span X.Fᵐᵒᵖ (ev '' ((f q * ·) '' N q)) = (span X.Fᵐᵒᵖ (ev '' N q)).map (lmul X.F (ev (f q))) := by simp only [← span_lmul, image_image, map_mul]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩; exact ⟨_, fun q => (e q).ge ⟨_, m q, rfl⟩, (Ambient.mk_smul ..).symm⟩
  · rintro _ ⟨z, m, rfl⟩
    choose w i k using fun q => (e q).le (m q)
    exact ⟨_, ⟨w, i, rfl⟩, (Ambient.mk_smul ..).trans (congrArg _ (funext k))⟩

theorem of_union (N N' : I → Set S.G) : (Z.of S fun q => N q ∪ N' q) = Z.of S N ⊔ Z.of S N' := by simp only [of, Ambient.of, image_union, Submodule.span_union, Ambient.lim_sup]

theorem exists_eventually_few : ∃ s, ∀ η > 0, ∀ᶠ q : I in tripleUltrafilter, HasFewFunctions B.L η (s * Z.κ q.2.2) (Z.A q.2.2) := (Z.exists_eventually_few_tensor convex_zero).imp fun _ h η p =>
  let ⟨_, z, h⟩ := (hasBasis_systems 0).eventually_iff.1 (h η p)
  tendsto_pad₃ ((h (isSystem_one z)).mono fun m h => h.of (one_tens (T := Z.A m) ▸ .under_move_image odd (Z.finite m)))

theorem span_gens : span _ (Z.gens S) = Z.of S fun q => od '' (S.x '' Z.A q.2.2) := by
  have rest (s : X.F) := (Free.rest_spec s 0).1
  refine le_antisymm (span_le.2 (image_subset_iff.2 fun z m => S.mem_of.2 ⟨_, fun q => ?_, rfl⟩)) fun v mem => ?_
  · simpa only [image_image, rest, map_ev, map_oddEmbedding] using S.mem_span (span_tower B.ground_le (Free.rest_mem (m q)))
  obtain ⟨⟨s, few⟩, z, m, rfl⟩ := And.intro Z.exists_eventually_few (S.mem_of.1 mem)
  obtain ⟨n, n0, large⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop s)).exists
  obtain ⟨x, k⟩ := exists_diagonal_choice_eventually (p := fun k q (x : (Fin n → X.F) × (Fin n → X.k) × X.F) => (∀ j, x.1 j ∈ span X.kᵐᵒᵖ (ev '' Z.A q.2.2)) ∧ ‖x.2.2‖ ≤ 1 / (k + 1) ∧
      ∃ c, S.Solves ⟨(Free.rest <| x.1 ·), x.2.1, x.2.2, ∅⟩ (Z.κ q.2.2) (z q) c) fun j => (few _ (Nat.one_div_pos_of_nat (n := j))).mono fun q h => by
    obtain ⟨T, f, sub, rank, y, small, le⟩ := h.exists_basis B.ground_le (Z.finite _)
    obtain ⟨u, e, mu, -, gen⟩ := exists_sources (Y := fat X.k (Z.κ q.2.2) ∅ (0 : X.F)) (Submodule.fg_span (f.image ev))
      (by simpa only [fat, image_empty, Submodule.span_empty, bot_sup_eq] using (Free.saturated_ideal _).comap _) n0 (by
        have := Z.pos q.2.2
        grw [Rk_fat_le_inv_mul, Rk.anti_right bot_le, rank, ← ENNReal.ofReal_mul (by positivity), mul_comm, mul_inv_cancel_right₀ (by positivity)]; simpa)
    let x : B.Packing n := ⟨(Free.rest <| u ·), (Free.rest <| e ·), od y, ∅⟩
    refine ⟨(u, x.e, od y), fun k l => ⟨fun j => span_le.2 (image_subset_iff.2 fun _ m => ev_mem_span (sub m)) (mu j),
      (norm_hom ..).trans_le (small.trans (Nat.one_div_le_one_div l)), S.exists_solves (x := x) ?_ (m q)⟩⟩
    rintro _ ⟨_, ⟨_, ⟨a, i, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨b, i, d⟩ := mem_share.1 (le (subset_span i))
    refine (S.exists_solves (x := x) (κ := Z.κ q.2.2) ?_ (ev_mem_span (od_mem_span_image (S.mem_span i)))).imp fun c h => ?_
    · rintro _ ⟨_, ⟨_, ⟨a, i, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨_, m, w, d, eq⟩ := mem_sup.1 (gen (subset_span ⟨a, i, rfl⟩))
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
      replace d : cut X.k X.F (Z.κ q.2.2) * w = 0 := by simpa using Free.mem_fat_iff_cut_mul_dvd.1 d
      refine ⟨fun j => emb X.k X.F (Free.rest (c j).unop), dvd_zero _ |>.trans (Eq.dvd (.symm ?_))⟩
      simpa [x, eq_sub_of_add_eq' eq, rest, (Free.rest_spec _ (0 : X.F)).2.1, Free.rest_emb, S.x_emb, mul_assoc] using congr(S.x (Free.rest $d))
    · have := (map_dvd ev (map_dvd od (map_dvd S.x d))).mul_right (S.y (cut X.k X.F (Z.κ q.2.2)))
      rw [map_oddEmbedding, (commute_evenEmbedding_oddEmbedding ..).eq] at this
      simp only [Square.Solves, x, map_oddEmbedding] at h ⊢
      simpa only [map_sub, ← mul_add, sub_add_sub_cancel] using dvd_add this h
  obtain ⟨c, e⟩ := ((k 0).mono fun _ h => h.2.2).choice
  obtain ⟨u, same⟩ := (Filter.skolem (α := fun q : I => Fin n → span X.kᵐᵒᵖ (ev '' Z.A q.2.2)) (P := fun q u => (x q).1 = (u · |>.1))).1
    ((k 0).mono fun _ h => ⟨fun j => ⟨_, h.1 j⟩, rfl⟩)
  rw [S.vec_of_solves (x := fun q => ⟨(Free.rest <| u q ·), (x q).2.1, (x q).2.2, ∅⟩) (c := c) (Metric.tendsto_nhds.2 fun ε p =>
    let ⟨j, l⟩ := exists_nat_one_div_lt p; (k j).mono fun _ h => by simpa using h.2.1.trans_lt l) ((e.and same).mono fun _ h => by simpa only [h.2] using h.1)]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨_, fun q => (u q j).2, rfl⟩)

abbrev terms (𝒵 : Set (ℕ × ℕ → S.G)) (q : I) : Set S.G := tens ((· (outer q)) '' 𝒵) (S.x '' Z.A q.2.2)

def images (𝒵 : Set (ℕ × ℕ → S.G)) : Submodule (UltraPower X.F tripleUltrafilter)ᵐᵒᵖ (Z.AmbientModule₂ S) := ⨆ z ∈ 𝒵, mk₂ z • span _ (Z.gens S)

theorem of_terms (f : 𝒵.Finite) : Z.of S (Z.terms S 𝒵) = Z.images S 𝒵 := by
  induction 𝒵, f using Finite.induction_on with
  | empty => unfold terms; simp [images, Ambient.of_empty]
  | @insert z 𝒵 _ _ ih =>
    rw [images, iSup_insert, ← images, ← ih, span_gens]
    change _ = ev (raise (mk₂ z)) • Z.of S _ ⊔ _
    rw [raise_mk, ev_mk, smul_of, ← of_union]
    exact congrArg _ (funext fun q => by rw [← single_tens, terms, image_insert_eq, ← singleton_union, tens, image_union, union_mul]; rfl)

theorem exists_dimLe_terms (f : 𝒵.Finite) : ∃ s, DimLe X.F tripleUltrafilter (Z.κ ·.2.2) (Z.terms S 𝒵) (fun _ => ∅) s := by
  lift 𝒵 to Finset (ℕ × ℕ → S.G) using f
  obtain ⟨s, h⟩ := Z.exists_eventually_few
  refine ⟨𝒵.card * |s|, .of_near (by positivity) fun ε p => ?_⟩
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt p 𝒵.card
  filter_upwards [h η z] with q h
  simpa using (((HasFewFunctions.biUnion 𝒵 fun z _ => (S.hasFewFunctions_image h).of ((Under.lmul (ev (z (outer q))) _).left (.move odd ((Z.finite _).image _)))).of (A := Z.terms S 𝒵 q)
    (.of_subset (tens_subset.2 (forall_mem_image.2 fun z i a m => mem_iUnion₂.2 ⟨z, i, _, ⟨a, m, rfl⟩, rfl⟩)))).weaken (δ := ε) (r' := Z.κ q.2.2 * (𝒵.card * |s| + ε))
      (by simpa using small.le) (by grw [← p.le, ← le_abs_self]; simp; linarith)).2

theorem eventually_close (f : 𝒵.Finite) (g : 𝒵'.Finite) (h : Rk (Z.images S 𝒵) (Z.images S 𝒵') < .ofReal r) (p : 0 < θ) :
    ∀ᶠ q : I in tripleUltrafilter, Close X.F θ (Z.κ q.2.2 * r) (Z.terms S 𝒵 q) (Z.terms S 𝒵' q) := by
  obtain ⟨⟨t, t0, l, u⟩, s, dim⟩ := And.intro (ENNReal.lt_iff_exists_real_btwn.1 h) (Z.exists_dimLe_terms S f)
  obtain ⟨u, r0⟩ := ENNReal.ofReal_lt_ofReal_iff'.1 u
  have fin {𝒵} (f : Set.Finite 𝒵) (q) : (Z.terms S 𝒵 q).Finite := finite_tens (f.image _) ((Z.finite _).image _)
  rw [← Z.of_terms S f, ← Z.of_terms S g] at l
  have := Ambient.dimLe_of_Rk (K := X.F) (U := tripleUltrafilter) (κ := (Z.κ ·.2.2)) (A := Z.terms S 𝒵) (B := Z.terms S 𝒵') (fun q => Z.pos q.2.2) (fin f) (fin g) dim t0 l.le
  filter_upwards [this.near (lt_min p (sub_pos.2 u))] with q ⟨y, n, k⟩
  exact ⟨by positivity, y, n.trans (min_le_left ..), k.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by linarith [min_le_right θ (r - t)]) (Nat.cast_nonneg _)))⟩

theorem exists_share (z : 0 ≤ r) (h : ∀ᶠ q : I in tripleUltrafilter, Close X.F θ (Z.κ q.2.2 * r) (N q) (N' q)) :
    ∃ w : UltraPower S.G tripleUltrafilter, ‖w‖ ≤ θ ∧ Rk (Z.of S N) (Z.of S N' ⊔ w • ⊤) ≤ .ofReal r := by
  obtain ⟨y, k⟩ := (h.mono fun _ h => h.2).choice
  choose l ann using fun q => exists_ann (y q)
  refine ⟨.mk tripleUltrafilter y, le_of_tendsto (UltraPower.tendsto_rank ..) (k.mono fun _ h => h.1), ?_⟩
  rw [← (Ann.lim tripleUltrafilter ann).ker_le, ← Rk.map_map]
  change Rk (UltraPower.mk tripleUltrafilter l • Z.of S N) (UltraPower.mk tripleUltrafilter l • Z.of S N') ≤ _
  rw [smul_of, smul_of]
  exact Ambient.Rk_of_le (.of_near z fun ε p => k.mono fun q h => ⟨0, by simp [p.le], by
    grw [ideal_zero, sup_bot_eq, span_lmul, span_lmul, Rk.map_map, (ann q).ker, h.2, ← p.le, add_zero]⟩)

abbrev _root_.FormsAsCovers.Summit.Diagonal.Fibration.Square.xs (A : Set (ℕ × ℕ → X.F)) : Set (ℕ × ℕ → S.G) := (fun a q => S.x (a q)) '' A

theorem images_le {A} (h : ∀ a ∈ A, mk₂ a ∈ secs X D) : Z.images S (S.xs A) ≤ (Z.pairing S).gen D := iSup₂_le <| forall_mem_image.2 fun a m =>
  Submodule.map_le_iff_le_comap.2 <| span_le.2 fun v i => lat_subset (S := Z.pairing S) ⟨_, h a m, v, (Z.isPlain S).subset_seed i, congrArg (· • v) (twice_mk S.x a)⟩

theorem exists_images {good : Set (ℕ × ℕ → X.F)} (room : ∀ A : Set (ℕ × ℕ → X.F), A.Finite → ∃ γ : 𝔖, ∀ a ∈ A, γ • a ∈ good) (c : IsConvex D) {ε : ℝ≥0∞} (p : 0 < ε) :
    ∃ A ⊆ good, A.Finite ∧ (∀ a ∈ A, mk₂ a ∈ secs X D) ∧ Rk ((Z.pairing S).gen D) (Z.images S (S.xs A)) < ε := by
  choose z e using mk₂_surjective (R := X.F)
  obtain ⟨A, sub, f, l⟩ := exists_finite_right Rk (S := good ∩ mk₂ ⁻¹' secs X D) (Y := fun a => mk₂ (S.x <| a ·) • span _ (Z.gens S)) (Z.finite_gen S c)
    ((Rk.zero_trans ((Z.isPlain S).fresh (B := mk₂ '' good) (fun A f => (room _ (f.image z)).imp fun γ h a m =>
      ⟨_, h _ ⟨a, m, rfl⟩, (smul_mk₂ γ _).symm.trans (congrArg _ (e a))⟩) (Z.finite_gen S c)) (Rk.eq_zero (span_le.2 (by
        rintro _ ⟨_, ⟨m, a, i, rfl⟩, v, j, rfl⟩
        exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ⟨i, m⟩ ⟨v, subset_span j, congrArg (· • v) (twice_mk S.x a).symm⟩))))).trans_lt p)
  exact ⟨A, fun _ m => (sub m).1, f, fun _ m => (sub m).2, by rwa [images, iSup_image]⟩

theorem exists_modulus (c : IsConvex D) (p : 0 < ε) : ∃ δ > 0, ∀ w : UltraPower S.G tripleUltrafilter, ‖w‖ ≤ δ → Rk ((Z.pairing S).gen D ⊓ w • ⊤) ⊥ ≤ .ofReal ε := by
  obtain ⟨A, -, f, m, near⟩ := Z.exists_images S (good := univ) (by simp) c (ENNReal.ofReal_pos.2 (half_pos p))
  replace f : (S.xs A).Finite := f.image _
  have le := Z.images_le S m
  rw [← Z.of_terms S f] at near le
  set Y := Z.of S (Z.terms S (S.xs A))
  suffices ∃ δ > 0, ∀ w : UltraPower S.G tripleUltrafilter, ‖w‖ ≤ δ → Rk (Y ⊓ w • ⊤) ⊥ ≤ .ofReal (ε / 2) from this.imp fun δ h => ⟨h.1, fun w n => by
    grw [Rk.triangle _ (Y ⊓ w • ⊤), Rk.inf_inf, near, h.2 w n, Rk.self, add_zero, ← ENNReal.ofReal_add (half_pos p).le (half_pos p).le, add_halves]⟩
  by_contra! no
  have fin : Rk Y ⊥ ≠ ∞ := ne_top_of_le_ne_top (Z.finite_gen S c) (Rk.mono_left le)
  obtain ⟨⟨s, dim⟩, _, -, pos⟩ := And.intro (Z.exists_dimLe_terms S f) (no 1 one_pos)
  refine (ENNReal.sub_lt_self fin (pos.trans_le (Rk.mono_left inf_le_left)).ne_bot (ENNReal.ofReal_pos.2 (half_pos p)).ne').not_ge ?_
  have e := ENNReal.ofReal_toReal (ENNReal.sub_ne_top (b := .ofReal (ε / 2)) fin)
  refine (Rk.anti_right Ambient.of_empty.le).trans ((Ambient.Rk_of_le (.of_near ENNReal.toReal_nonneg fun η z => ?_)).trans e.le)
  obtain ⟨w, n, big⟩ := (UltraPower.mk_surjective _).exists.1 (no (η / 3) (by positivity))
  choose l ann using fun q => exists_ann (w q)
  filter_upwards [(Ambient.dimLe_of_Rk (A := fun q => (l q * ·) '' Z.terms S (S.xs A) q) (Z.pos ·.2.2) (fun _ => (finite_tens (f.image _) ((Z.finite _).image _)).image _)
    (fun _ => finite_empty) (fun Λ z ε p => (dim Λ z ε p).mono fun q => (mul_le_mul_of_nonneg_left (by simpa using excess_lmul (K := X.F) (l q) _ ∅) z.le).trans)
    ENNReal.toReal_nonneg (le_trans (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top (by
      grw [big, ← (Ann.lim tripleUltrafilter ann).ker_le, Ambient.of_empty]
      exact (congrArg (Rk · ⊥ + _) (Z.smul_of S l _).symm).trans_le (Rk.map_add_ker ..).le)) e.ge)).near (half_pos z),
    (UltraPower.tendsto_rank tripleUltrafilter w).eventually_le_const (show _ < η / 2 by linarith)] with q h n
  simpa using ((HasFewFunctions.under (δ := η / 2) (r := Z.κ q.2.2 * ((Rk Y ⊥ - .ofReal (ε / 2)).toReal + η / 2)) ⟨by positivity, by simpa using h⟩ ((ann q).under (K := X.F) (Z.terms S (S.xs A) q))).weaken
    (show _ ≤ η by linarith) (mul_le_mul_of_nonneg_left (add_le_add le_rfl (half_le_self z.le)) (Nat.cast_nonneg _))).2

end Fibration.Seed

end FormsAsCovers.Summit.Diagonal
