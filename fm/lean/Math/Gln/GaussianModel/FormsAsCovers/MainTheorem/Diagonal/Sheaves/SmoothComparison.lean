import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.FineSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.Defs

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology PartialClassEmbedding Robustness.RegularPairs
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P κ : Type} [Divisors P] {d N : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {r δ : ℝ} {pos : 0 < r} {h : (convex P).Convex} {v : Deg h}

theorem lattice_free (k) : (two Y pos).Lattice (free Y pos v k) := by
  refine ⟨fun a b s m _ ⟨x, o, e⟩ => ⟨groundFn Y.flat (X.self.fn s) • x, ?_, e ▸ Pi.single_smul (f := fun _ => Free.FreeAmbientModule Y pos) ..⟩, fun D => ?_⟩
  · simpa only [fn_ground, Submodule.coe_sub, sub_add_add_cancel, ← add_assoc, sub_add_cancel] using! Free.smul_mem_rows (ground_mem Y.flat m) o
  exact ne_top_of_le_ne_top ((Free.sheaf Y pos h).finite (D + v)) (((Gauge.map_bot ..).trans_le (Gauge.anti_right _ bot_le)).trans_eq (by simp; rfl))

theorem isOdd_free (k D) : IsOdd (Y := Y.flat) (Module.toModuleEnd _ _) (free Y pos v k D) := by
  refine ⟨(UltraPower.mk_surjective late).forall.2 fun c _ ⟨x, o, e⟩ => ⟨emb Y.flat.C Y.flat.Fn (UltraPower.mk late c) • x, ?_, e ▸ Pi.single_smul (f := fun _ => Free.FreeAmbientModule Y pos) ..⟩, Rk.eq_zero ?_⟩
  · simpa only [zero_add, Y.flat.fn_const] using! Free.smul_mem_rows (Free.const_mem Y.flat c) o
  obtain ⟨n, g, odd, top⟩ := (Free.isPlain (Y := Y) (pos := pos) (H := h)).exists_odd (D + v)
  refine Submodule.map_le_iff_le_comap.2 ((Submodule.map_subtype_top _).ge.trans (Submodule.map_le_iff_le_comap.2 (top.ge.trans (Submodule.span_le.2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨⟨_, (g j).2, rfl⟩, (UltraPower.mk_surjective late).forall.2 fun c => ?_⟩)))))
  rw [← map_smul]
  exact (Pi.single_smul (f := fun _ => Free.FreeAmbientModule Y pos) ..).symm.trans (congrArg (into Y pos k) (((Free.mul_module (Model.Over.const_mem_sub c _) (g j)).trans
    (congrArg (· • (g j).1) (Y.flat.fn_const c))).symm.trans (congrArg Subtype.val (odd j c))))

theorem extends_of_joins {U E T} {g : κ → _} {m η ζ ξ Z Φ} {x : Bool → ℝ} {K} (q : ∀ k, (two Y pos).Quotient T g N (5 * δ) m η ζ (free Y pos v k) (Z k) (x k))
    (j : ∀ k, Joins Y pos U E N ξ v Z Φ k) (eq : h.1 = U + E) (up : 0 ≤ h.1) (mono : Monotone Φ) (mem : δ ∈ Set.Ioc 0 5⁻¹) (far : K + 3 * d + 1 ≤ N) (k) :
    (two Y pos).Extends (∀ s : Y.flat.Fn, Commute · (Module.toModuleEnd _ _ s)) K δ (ξ + 2 * η) Φ (free Y pos v k) (Z k) (Z !k) := by
  obtain ⟨pδ, small⟩ := mem
  have le (k) {t : ℝ} (p : 0 ≤ t) := (j k).le (a := (t, t)) (D := (t + 3 * d) • (convex P).polar h) ⟨p, p⟩ (by rw [← smul_add, ← eq, ← add_smul]; rfl)
  have fix (k D x) (m : x ∈ Z k D) : side Y pos k x = x ∧ side Y pos (!k) x = 0 := by obtain ⟨y, -, rfl⟩ := (q k).le D m; simp
  refine ⟨⟨side Y pos k, fun s => LinearMap.ext fun x => Pi.single_smul (f := fun _ => Free.FreeAmbientModule Y pos) k s (x k), fun D => ⟨SetLike.coe_injective ((Set.image_congr (fix k D · · |>.1)).trans
    (Set.image_id' _)), LinearMap.le_ker_iff_map.1 fun x m => by simpa only [Bool.not_not] using! (fix _ D x m).2⟩, add_comm δ _ ▸ (le k pδ.le).2,
      le_trans (by simpa only [Nat.cast_zero, zero_add] using! (j k).onto 0 bot_le) (ENNReal.coe_le_coe.2 (le_self_add (a := ξ)))⟩, fun n o => ?_⟩
  have margin {V a} (t : (two Y pos).Tame T N (5 * δ) m η V a) : 𝔤 (V ((n + δ + 3 * d) • (convex P).polar h)) ⊥ ≤ η + 𝔤 (V ((n + 3 * d : ℝ) • (convex P).polar h)) ⊥ := by
    have e := t.margin (n + 3 * d) (Finset.mem_Icc.2 (by have := NeZero.pos d; omega))
    push_cast at e
    exact (Gauge.triangle ..).trans (add_le_add ((Gauge.mono_left _ (t.mono (smul_le_smul_of_nonneg_right (by linarith) up))).trans e) le_rfl)
  have inside (k) := (le k n.cast_nonneg).1.trans (mono (b := (n + δ, n + δ)) (by simp [pδ.le]))
  rw [sup_of_le_left (sup_le (inside k) (inside !k)), ← Gauge.map_add_ker _ (side Y pos k) (Φ _)]
  exact (add_le_add ((Gauge.mono_left _ (le k (by positivity)).2).trans (margin (q k).tame.choose_spec.1)) ((Gauge.triangle ..).trans (add_le_add ((j k).ker (n + δ)
    ⟨by positivity, (show n + δ ≤ n + 1 by linarith).trans (by norm_cast; omega)⟩) (margin (q !k).tame.choose_spec.2)))).trans_eq (by push_cast; ring)

open Robustness.Compare in
set_option maxHeartbeats 800000 in
theorem exists_decides {J} (links : SheafComparison.HasLinks d J) (pJ : 0 < J) (hregularPairs : ∀ N, ∃ K, ∀ᶠ w in atTop, HasRegularLatticePairs d N w K) : ∃ (N : ℕ) (w : ℝ) (K : ℝ≥0), 0 < N ∧
    ∀ {P P₀ I κ : Type} [Divisors P] [Divisors P₀] [Fintype κ] {d₀} {X : Model P d} {X₀ : Model P₀ d₀} {pull U} {f : X₀.Hom X pull} {l : Filter I} {L : I → Level X pull U} {B : Base X}
      (S : Scales κ B U l) (dom : ∀ i, (S.h i).1 ∈ Deg (L i).H) {𝔅 wide s a b}, IsConvex U → IsLarge U → (∀ i, (L i).Z.1 = S.E i) → (∀ᶠ i in l, ∀ j, (S.g i j).1 ∈ (L i).D) → B.Spans 𝔅 wide →
      (∀ᶠ i in l, ∀ e > (0 : ℝ), ∀ s ∈ 𝔅 (e • (L i).Z.1), IsPulled f (e • (L i).z.1) s) → S.IsSmall N → (∀ ε > 0, ∃ β F₀, HasKernels B wide β F₀ ∧ IsCell F₀ β ∧ S.IsSteady β ε s b) →
      1 ≤ s → b ∈ Set.Ioc 0 1 → a ∈ Set.Ioc 0 1 → Transport.Deep X l (H := S.h) (S.T · |>.lin) (fun i => Subtype.val '' Set.range (S.g i)) (fun i => (convex P).polar (S.h i)) a →
      ∀ {Y : I → X.Over} {E : ∀ i, Bool → (Y i).Cx (L i).H} {R} {ζ m : ℝ≥0}, 0 < ζ → (∀ k, IsSmooth l L w (E · k)) → Akin f l L w ζ (fun i k => Transport.Frame.rowsOf (E i k)) R →
        (∀ᶠ i in l, ∀ k, Transport.size (L i).p (E i k) ≤ m) → ∀ᶠ i in l, letI x (k) := testOf (S.T i) ((E i k).obj.chi <| down (dom i) ·)
          |x true - x false| ≤ K * (a * ζ + s * b * m) := by
  obtain ⟨N, C, far, decides⟩ := links.decides pJ
  obtain ⟨K, front⟩ := hregularPairs N
  obtain ⟨w, front⟩ := front.exists
  refine ⟨N, w, C * K + C + 1, by omega, ?_⟩
  intro P P₀ I κ _ _ _ d₀ X X₀ pull U f l L B S dom 𝔅 wide s a b cv large base kills spans pulled little cells ls lb la norm Y E R ζ m pζ smooth akin size
  have := Divisors.nonempty P; have := la.1; have := lb.1
  obtain ⟨η, pη, tiny⟩ := exists_pos_mul_lt (show 0 < a * ζ by positivity) (C * (1 + 3 * a + s))
  lift η to ℝ≥0 using pη.le
  obtain ⟨M, r, pos, front⟩ := front dom (T := S.T) (g := S.g) (𝔅 := 𝔅) large (fun i => ⟨(S.eq i).trans congr($((L i).fixed) + $(base i)).symm, base i ▸ S.up i, S.plain i⟩)
    ((kills.and little).mono fun _ k j => ⟨k.1 j, (k.2 j).1⟩) (pulled.mono fun _ k e p s m => ⟨spans.exact m, k e p s m⟩) smooth akin size η pη
  obtain ⟨δ, ⟨v, Z, Φ, slow, pairs⟩, pδ, one⟩ := (front.and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨δ, rfl⟩ : ∃ θ, 5 * θ = δ := ⟨δ / 5, by ring⟩
  have mem : δ ∈ Set.Ioc 0 5⁻¹ := ⟨by linarith only [pδ], by linarith only [one]⟩
  obtain ⟨ε, pε, decides⟩ := decides κ (X := X) cv large δ mem M η pη
  obtain ⟨β, F₀, kernels, cell, steady⟩ := cells ε pε
  simp only [base] at slow pairs
  refine (decides S kernels cell spans little steady ls lb la norm (Y := (Y · |>.flat)) (V := fun i => Bool → Free.FreeAmbientModule (Y i) (pos i)) (ρ := fun _ => Module.toModuleEnd _ _)
    (Γ := fun k i => free (Y i) (pos i) (v i) k) (Z := fun k i => Z i k) (x := fun k i => testOf (S.T i) ((E i k).obj.chi <| down (dom i) ·)) (ζ := K * m) (ξ := ζ + η + 2 * η)
    (fun k _ => ⟨lattice_free k, isOdd_free k⟩) slow (pairs.mono fun i ⟨_, _, p⟩ k => ⟨(p k).1,
      extends_of_joins (p · |>.1) (p · |>.2) (S.eq i) (S.eq i ▸ add_nonneg large.nonneg (S.up i)) (slow.mono i) mem (by omega) k⟩)).mono fun i k => k.trans ?_
  push_cast
  linarith only [tiny, show (0 : ℝ) ≤ C * K * (a * ζ) + (C + 1) * (s * b * m) by positivity]

end FormsAsCovers.Summit.Diagonal
