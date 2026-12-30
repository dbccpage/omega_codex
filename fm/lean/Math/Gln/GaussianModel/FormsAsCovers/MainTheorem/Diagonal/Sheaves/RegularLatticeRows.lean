import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.RegularLatticeScales

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding PartialClassEmbedding.Test Native
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I κ : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Base X} {H : P → ℝ} {l : Filter I} {N K : ℕ} {δ θ ε : ℝ}

namespace Scales
variable (S : Scales κ B H l) (β : Set (X.self.Fn →ₒ X.self.Fn)) [NeZero d] {A : I → Native X} (L : ∀ i, (A i).Limit)

structure IsLatticeEnlargement (K : ℕ) (δ θ σ : ℝ) (m η e : ℝ≥0) (i : I) (F : (Deg (S.h i) → (A i).Sub) → ℝ × ℝ → (L i).host.Sub) (U : P → ℝ) (Γ Z : Deg (S.h i) → (A i).Sub)
    (Γ' Z' : ℝ × ℝ → (L i).host.Sub) (x : ℝ) : Prop where
  top : (𝔤).closure (F Γ (δ, δ)) ≤ Γ' 0
  low : (L i).lim (Γ ((3 * d : ℝ) • (convex P).polar (S.h i))) ≤ Γ' 0
  bot : ∀ a ≥ 0, F Z a ≤ Z' a
  near : ∀ n ≤ K, ∀ t ∈ Set.Icc 0 (n + δ), letI D := (n + 3 * d : ℝ) • (convex P).polar (S.h i)
    𝔤 (Γ' (t, t)) ((L i).lim (Γ D)) ≤ ↑(η + η) ∧ 𝔤 (Z' (t, t)) ((L i).lim (Z D)) ≤ ↑(η + η)
  kills (j) : ∀ t ≥ (0 : ℝ), ∀ s ∈ secs X (t • (S.E i).1 - S.g i j), Γ' 0 ≤ (Z' (0, t)).comap ((L i).host.even.y (raise s))
  calm : ∃ a a', (L i).host.even.TranslatesApproximateTest (S.T i) H β K θ m e (Γ' 0) (lengths Γ) a ∧
    (L i).host.even.TranslatesApproximateTest (S.T i) H β K θ m e ((L i).hull (Z (d • (convex P).polar (S.h i))) (U + (2 * d : ℝ) • (S.E i).1)) (lengths Z) a' ∧ ∀ g ∈ β, |a g - a' g - x| ≤ σ

end Scales

variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_isLatticeEnlargement [NeZero d] (K : ℕ) : ∃ (N : ℕ) (C : ℝ≥0), 4 ≤ C ∧ K + 3 * d + 2 ≤ N ∧ ∀ {P : Type} (κ : Type) [Divisors P] [Fintype κ] {X : Model P d} {H} (cv : IsConvex H), IsLarge H →
    ∀ δ ∈ Set.Ioc (0 : ℝ) 5⁻¹, ∀ m, ∀ η > 0, ∃ θ ∈ Set.Ioc 0 (δ / 2), ∃ ε > 0, ∀ {I : Type} {B : Base X} {l : Filter I} {𝔅 wide β s a} (S : Scales κ B H l), B.Spans 𝔅 wide → S.IsSmall N →
      S.IsSteady β ε s a → 1 ≤ s → a ∈ Set.Ioc 0 1 → ∃ U, ∀ {A : I → Native X} (L : ∀ i, (A i).Limit) {Γ Z : ∀ i, Deg (S.h i) → _} {x : I → ℝ} {ζ M : ℝ≥0} {τ : ℝ},
        (∀ i, (A i).Lattice (Γ i)) → (∀ i, (A i).Lattice (Z i)) →
        (∀ᶠ i in l, (A i).Quotient (S.T i) (S.g i) N (5 * δ) m η ζ (Γ i) (Z i) (x i) ∧ ∀ D, (L i).Keeps (Γ i D)) → η + η + m ≤ M → τ + 5 ∈ Set.Icc (0 : ℝ) K → ∃ Γ' Z',
          (∀ W ∈ [Γ', Z'], (S.limit L).even.Rows wide τ M (2 * M / θ * ·) W) ∧
            ∀ᶠ i in l, S.IsLatticeEnlargement β L K δ θ (s * C * (η + a * ζ)) (m / η) η (C * η) i (S.fat L cv U i) U (Γ i) (Z i) (Γ' · i) (Z' · i) (x i) := by
  refine (exists_uniformLattices d K).imp fun N => .imp fun C ⟨four, far, calm⟩ => ⟨four, far, fun {P} κ _ _ X H cv large δ ⟨pδ, narrow⟩ m η pos => ?_⟩
  obtain ⟨θ, ⟨ε, pε, calm⟩, pθ, half⟩ := ((calm κ (X := X) cv large (5 * δ) ⟨by positivity, by linarith⟩ m η pos).and (Ioc_mem_nhdsGT (half_pos pδ))).exists
  refine ⟨θ, ⟨pθ, half⟩, ε, pε, fun {I B l 𝔅 wide β s a} S spans little steady ls la => (calm S little steady ls la).imp fun U ⟨_, _, calm⟩ {A} L Γ Z x ζ M τ u v q bound window => ?_⟩
  replace calm := calm L q
  have nonneg := large.nonneg
  have big (i) : X.IsBig (S.h i) := large.isBig (S.h i).2 (S.eq i ▸ le_add_of_nonneg_right (S.up i))
  have rows {Y : ∀ i, Deg (S.h i) → _} {c} (v : ∀ i, (A i).Lattice (Y i)) (mem : ∀ i, Y i ∈ [Γ i, Z i])
      (shift : c ∈ Set.Icc 0 (2 * δ)) :
      ∃ V, (S.limit L).even.Rows wide τ M (2 * M / θ * ·) V ∧ ∀ᶠ i in l, letI F := (L i).killed (S.g i) U (Γ i) (Y i) (S.fibre cv i) (S.base cv i)
        (∀ a ≥ 0, (𝔤).closure (F (a + (c, c))) ≤ V a i) ∧ V 0 i ≤ (𝔤).closure (F (δ + c, δ + c)) ∧
          ∀ n ≤ K, ∀ t ∈ Set.Icc 0 (n + δ), 𝔤 (V (t, t) i) ((L i).lim (Y i ((n + 3 * d : ℝ) • (convex P).polar (S.h i)))) ≤ ↑(η + η) := by
    have keeps (i) := ((L i).wide_enlargement (H := S.fibre cv i) (E := S.base cv i) (g := 0) (U := U) (big i) (v i)).sup
      (.iSup fun j => (L i).wide_enlargement (g := S.g i j) (U := U) (big i) (u i))
    have gap := calm.mono fun i k n t o => k.1 _ (mem i) n o t
    obtain ⟨n, top⟩ := spans.top
    refine ((spans.loose (τ := τ + 5) (m := M) large S.eq S.deep S.up (fun i => (keeps i).closure (c, c)) ((gap.and q).mono fun i ⟨k, q, _⟩ => ?_)).exists_rows (top.comp S.deep) M.coe_nonneg pθ
      (by linarith only [half, narrow])).imp fun V => .imp_right fun e => (e.and gap).mono fun i ⟨e, k⟩ => ⟨(e · · |>.1), ?_, fun n o t w => ?_⟩
    · obtain ⟨_, tame, -⟩ := q.tame
      have le : Y i ≤ Γ i := (List.mem_pair.1 (mem i)).elim (·.le) (·.trans_le q.le)
      rw [Gauge.closure_left, ENNReal.ofReal_coe_nnreal]
      exact (Gauge.triangle ..).trans ((add_le_add (k K (τ + 5 + c) le_rfl ⟨add_nonneg window.1 shift.1, by linarith only [window.2, shift.2, pδ]⟩) (((L i).gauge_bot _).trans
        ((Gauge.mono_left _ ((le _).trans (tame.mono (smul_le_smul_of_nonneg_right (by norm_cast; omega) (big i).nonneg)))).trans tame.bounded))).trans (ENNReal.coe_le_coe.2 bound))
    · exact (e 0 le_rfl).2.trans ((Gauge.closed_closure 𝔤 _ (Gauge.closure_self ..)).trans (Gauge.closure_mono _ ((keeps i).mono nonneg (S.up i)
        (by constructor <;> dsimp <;> linarith only [half, pδ]))))
    refine (Gauge.mono_left _ (e (t, t) ⟨w.1, w.1⟩).2).trans ?_
    rw [Gauge.closure_left, Gauge.closure_left]
    exact k n (t + θ + c) o ⟨by linarith only [w.1, pθ, shift.1], by linarith only [w.2, half, shift.2, pδ]⟩
  obtain ⟨⟨Γ', rΓ, sΓ⟩, Z', rZ, sZ⟩ := And.intro (rows u (by simp) ⟨pδ.le, by linarith only [pδ]⟩) (rows v (by simp) ⟨by positivity, le_rfl⟩)
  refine ⟨Γ', Z', by simpa using ⟨rΓ, rZ⟩, ?_⟩
  filter_upwards [little, sΓ, sZ, calm] with i little ⟨lowΓ, topΓ, nearΓ⟩ ⟨lowZ, _, nearZ⟩ ⟨_, b, close, calm⟩
  have first : (𝔤).closure (S.fat L cv U i (Γ i) (δ, δ)) ≤ Γ' 0 i := (Gauge.closure_mono _ le_sup_left).trans (zero_add (δ, δ) ▸ lowΓ 0 le_rfl)
  refine ⟨first, le_trans (le_trans (le_sup_of_le_left (by simpa using ((L i).isLimit (u i)).le_plus (big i) _))
    ((((L i).wide_enlargement (big i) (u i)).mono nonneg (S.up i) (a := 0) (Prod.mk_le_mk.2 ⟨pδ.le, pδ.le⟩)).trans (Gauge.le_closure ..))) first,
    fun a p => le_trans (le_trans (le_sup_of_le_left (((L i).wide_enlargement (big i) (v i)).mono nonneg (S.up i) (le_add_of_nonneg_right
    (Prod.mk_le_mk.2 ⟨by positivity, by positivity⟩)))) (Gauge.le_closure ..)) (lowZ a p), fun n o t w => ⟨nearΓ n o t w, nearZ n o t w⟩, fun j t p r o => ?_, ?_⟩
  · rw [show (L i).host.even.y (raise r) = (L i).w (termwise X (move TestsBoundedBy.even r)) from (congrArg _ (move_hom raise _ r)).trans ((L i).y_raise _)]
    refine topΓ.trans (le_trans ((Gauge.closure_mono _ ?_).trans (Gauge.closure_comap ..).le) (Submodule.comap_mono (lowZ (0, t) ⟨le_rfl, p⟩)))
    rw [← two_mul]; exact (L i).killed_le (big i) (u i) (little · |>.1) (smul_mem_sections₃ _ o)
  exact ⟨_, _, (calm true).even (S.plain i).1 (le_trans ((S.hull_le_enlargement L cv U i _).trans ((((L i).wide_enlargement (big i) (u i)).mono nonneg (S.up i)
    (Prod.mk_le_mk.2 ⟨pδ.le, pδ.le⟩)).trans (Gauge.le_closure ..))) first), (calm false).even (S.plain i).1 le_rfl, close⟩

end FormsAsCovers.Summit.Diagonal
