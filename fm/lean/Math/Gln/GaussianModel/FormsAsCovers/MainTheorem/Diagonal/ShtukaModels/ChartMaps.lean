import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.UniversalSystems
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ApproximateInclusion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

noncomputable section

namespace FormsAsCovers.Summit.Model

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set
open Submodule (span subset_span span_le)
open FormsAsCovers.Summit.Diagonal.True
open scoped Pointwise

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Model P d} {X' : Model P' d'} {D : P → ℝ} {ε δ t : ℝ} {N : Set X.F}

theorem IsSystem.absorb (h : X.IsSystem ε (D + δ • X.first) N) (p : 0 ≤ δ) : X.IsSystem (ε + δ) D N :=
  ⟨h.1, h.2.weaken (by linarith) (smul_le_smul_of_nonneg_right (by linarith) X.first_nonneg) (le_of_eq (by module))⟩

theorem IsSystem.div {σ} (f : N.Finite) (u : IsUnit σ) (z : 0 ≤ ε) : X.IsSystem ε D (tens N {σ}) → X.IsSystem ε 0 {σ} → X.IsSystem (3 * ε) D N := by
  rintro ⟨-, τ, m, y, big, small, h⟩ ⟨-, τ', m', y', big', small', k⟩
  obtain ⟨⟨g, assoc⟩, β, n, c, eq⟩ := And.intro exists_assoc (mem_sup_ideal.1 (k _ ⟨σ, rfl, rfl⟩))
  have mv (s) : X.self.embed (ev s) = ev (X.self.embed s) ∧ X.self.embed (od s) = od (X.self.embed s) := ⟨hom_move .., hom_move ..⟩
  have odd {V s} (m : s ∈ X.self.secs V) : od s ∈ X.self.secs V := by
    obtain ⟨γ, e : od s = _⟩ := exists_move_eq TestsBoundedBy.odd s
    simpa [mem_sup_ideal, sub_eq_zero, e] using Over.IsCleared.copy_mem (y := 0) γ (Submodule.mem_sup_left m)
  obtain ⟨w, a, b, l⟩ := exists_gcd (g • y) (od (od τ * y'))
  have le : ε • X.first + (0 + ε • X.first) ≤ (3 * ε) • X.first := fun p => by have := mul_nonneg z (X.first_nonneg p); simp; linarith
  refine ⟨f, Over.IsCleared.weaken le_rfl le (add_le_add le_rfl le) ⟨_, X.self.mul_mem_sections_add (odd m) n, w, ?_, ?_, forall_mem_image.2 fun s i => ?_⟩⟩
  · have := (norm_sub_norm_le ..).trans (eq ▸ rank_mul_le_left y' c)
    rw [rank_unit_mul ((u.map _).map _), norm_hom] at this
    linarith [rank_sylvester (od τ) β, norm_hom od τ]
  · rw [norm_hom, rank_smul] at l; linarith [rank_mul_le_right (od τ) y']
  obtain ⟨v, j, dvd⟩ := mem_sup_ideal.1 (Over.IsCleared.copy_mem g (h _ ⟨_, mul_mem_tens i rfl, rfl⟩))
  simp only [map_mul, mv, smul_mul', assoc] at dvd
  refine mem_sup_ideal.2 ⟨v * od (od τ'), by simpa [add_assoc] using X.self.mul_mem_sections_add j (odd (odd m')), ?_⟩
  convert (((Dvd.intro _ a).trans dvd).mul_right (od (od τ'))).sub ((Dvd.intro _ b).mul_right (od c * ev (X.self.embed s))) using 1
  rw [← mul_assoc (od _), ← map_mul od, mul_assoc _ y', ← eq, ← (commute_evenEmbedding_oddEmbedding ..).eq, mul_sub, ← (commute_evenEmbedding_oddEmbedding ..).left_comm]
  simp only [map_sub, map_mul]; noncomm_ring

variable (X X') in
structure Scales (φ : X.F →ₒ X'.F) (π : P' → P) (t : ℝ) : Prop where
  pos : 0 < t
  const (a) : φ (emb X.k _ a) ∈ range (emb X'.k X'.F)
  weak : ∃ C > 0, ∀ p, X.weak (π p) ≤ C * X'.weak p
  maps (k) : ∃ m f, (X.chart k).Maps (X'.chart m) φ f ∧ ∀ p ψ, X'.val m p (f ψ) = t * X.val k (π p) ψ

theorem _root_.FormsAsCovers.Summit.Chart.Maps.tendsto_image {n m} {φ : X.F →ₒ X'.F} {f} (h : (X.chart n).Maps (X'.chart m) φ f) (Q) :
    Tendsto (φ '' (X.chart n).variety.pad Q ·) late ((X'.chart m).variety.sections fun G => Q (G.comp f)) :=
  (Powers.tendsto_monomials (X := (X'.chart m).variety.toPads) (D := fun G => Q (G.comp f)) h.base (fun i => ((X.chart n).finite_grid i Q).image f) fun _ => forall_mem_image.2 fun _ m G => m.2 (G.comp _)).congr fun i => by
    rw [Pads.pad, image_mul, image_image, image_image]; exact congrArg (· * _) (image_congr fun _ _ => (h.x _).symm)

theorem Scales.systems {φ π D'} (h : X.Scales X' φ π t) (c : IsConvex D) (c' : IsConvex D') (le : ∀ p, t * D (π p) ≤ D' p) :
    Tendsto (φ '' ·) (X.systems D) (X'.systems D') := tendsto_systems.2 fun ε q => by
  have t0 := h.pos
  obtain ⟨δ, z, rfl⟩ : ∃ δ > 0, ε = 3 * (δ + δ + δ + δ) := ⟨ε / 12, by positivity, by ring⟩
  obtain ⟨⟨C, C0, weak⟩, M, M0, first⟩ := And.intro h.weak (X.exists_le_weak X.isConvex_first)
  have pad {D D'} (c : IsConvex D') (le : ∀ p, t * D (π p) ≤ D' p) : ∀ᶠ w : ℝ in 𝓝 0, 0 < w → ∀ {Q}, X.Near (D + w • X.first) Q →
      ∀ᶠ i in iteratedPairUltrafilter, X'.IsSystem δ D' (φ '' X.tailChartSectionSet Q i) := by
    obtain ⟨η, p, clear⟩ := X'.self.terms_cleared c (X'.isBig_first.smul z).1 (X'.isBig_first.smul z).3 z
    have o : 0 < η / (2 * t * C) := by positivity
    refine (eventually_le_nhds (div_pos o M0)).mono fun w small w0 Q near => Variety.eventually_pair_iff_eventually_eventually.2 ((near.3 _ o).mono fun n l => ?_)
    obtain ⟨m, f, maps, e⟩ := h.maps n
    refine (maps.tendsto_image (Q n)).eventually (self_sections (X := X') m _ ▸ ((X'.self.variety m).eventually_finite _).and (clear m _ ((near.2 n).comp f) fun x => ?_))
    have := X.weak_pos (π x)
    grw [show (X'.val m x).comp f = t • X.val n (π x) from AddMonoidHom.ext (e x), (near.2 n).map_smul t0.le, sub_le_iff_le_add'.1 (le_of_abs_le (l _)), ← le]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    grw [le_of_abs_le (first _), small, weak]; exact le_of_eq (by field_simp; ring)
  obtain ⟨w, w0, one, two⟩ := ((pad c' le).and (pad (D := 0) (Divisors.unit_mem (zero_mem _)) (by simp))).exists_gt
  have big := X.isBig_first.smul w0
  obtain ⟨⟨Q, a⟩, T, b⟩ := And.intro (X.exists_near c) (X.exists_near big.1)
  filter_upwards [systems_fraction a b big.3 z, systems_finite D] with N frac fin
  obtain ⟨i, ⟨σ, m, u, γ, y, l, frac⟩, a, b⟩ := (frac.and ((one w0 (a.add b)).and (two w0 ((zero_add (w • X.first)).symm ▸ b)))).exists
  obtain ⟨j, const⟩ := exists_lift (emb X'.k X'.F) (φ.comp (emb X.k _)) h.const
  have map {A s} (m : s ∈ span X.kᵐᵒᵖ A) : φ s ∈ span X'.kᵐᵒᵖ (φ '' A) := map_mem_span j.toRingHom φ.toRingHom.toAddMonoidHom (by simp [const]) m
  refine IsSystem.div (fin.image _) (u.map φ) (by positivity) (((a.copy γ).congr (finite_tens (fin.image _) (finite_singleton _)) ((φ.rank_map y).trans_le l)
    (tens_subset.2 (forall_mem_image.2 fun s k _ (e : _ = _) => ?_))).mono (by linarith)) (((b.union ((X'.chart 0).variety.one_mem_sections
      (sections_le_systems (X := X') (n := 0) .zero (eventually_isSystem _ z)))).of_span (finite_singleton _) (by simpa [image_union, singleton_one] using map m)).mono (by linarith))
  obtain ⟨v, k, dvd⟩ := mem_sup_ideal.1 (frac s k)
  exact mem_sup_ideal.2 ⟨φ v, by simpa only [image_image, map_smul] using map k, by simpa [e] using map_dvd φ dvd⟩

end FormsAsCovers.Summit.Model
