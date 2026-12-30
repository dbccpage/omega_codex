import Gln.GaussianModel.AllRanks.Variety.StructureModule
import Gln.GaussianModel.AllRanks.Variety.Pivot

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)

variable {K F Ω : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F]

structure IsAmbient {F K' : Type} [OpField F] [OpField K'] [Consts K F] (j : K →ₒ K') (ρ : F →+* K') (S : Set GaussianFoundations.Site) : Prop where
  countable : S.Countable
  subset : S ⊆ range odd
  const (a) : ρ (emb K F a) = ev (j a)
  smul {g h : 𝔖} : (∀ t, h (even t) = even (g t)) → (∀ t ∈ S, h t = t) → ∀ s, h • ρ s = ρ (g • s)
  lies {T s} : Lies T s → Lies (S ∪ even '' T) (ρ s)

theorem exists_oddEmbedding_eq {s : F} (h : Lies (range odd) s) : ∃ t, od t = s := by
  obtain ⟨T, sub, c, l⟩ := h.exists_countable
  obtain ⟨T, rfl⟩ := subset_range_iff_exists_image_eq.1 sub
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend (countable_of_injective_of_countable_image odd.injective.injOn c) odd.injective.injOn
  exact ⟨g⁻¹ • s, (move_eq odd ((l.image g⁻¹).mono (by rintro _ ⟨_, ⟨t, m, rfl⟩, rfl⟩; simpa [← e t m])) e).trans (by simp)⟩

theorem exists_sites_generators {α : Type} {Γ : α → Submodule Ωᵐᵒᵖ (ℕ → Ω)} {S : Set Site} (c : S.Countable) (f : ∀ D, (Γ D).FG)
    (h : ∀ D (g : 𝔖), (∀ t ∈ odd '' S, g t = t) → ∀ x ∈ Γ D, g • x ∈ Γ D) :
    ∃ Y : Set Site, Y.Countable ∧ odd '' S ⊆ Y ∧ Y ⊆ range odd ∧ ∀ D, ∃ s : Finset (ℕ → Ω), span Ωᵐᵒᵖ s = Γ D ∧ ∀ ξ ∈ s, Lies Y ξ := by
  classical
  choose n k using fun D => Submodule.fg_iff_exists_fin_generating_family.1 (f D)
  have inv (g : 𝔖) (fix : ∀ t ∈ odd '' S, g t = t) D (x : Fin (n D) → ℕ → Ω) (e : span Ωᵐᵒᵖ (range x) = Γ D) : span Ωᵐᵒᵖ (range (g • x)) = Γ D :=
    (span_le.2 (range_subset_iff.2 fun i => h D g fix _ (e.le (subset_span ⟨i, rfl⟩)))).antisymm fun y m => by
      simpa [← range_comp] using! map_mem_span (MulSemiringAction.toRingHom 𝔖 Ω g) (DistribSMul.toAddMonoidHom (ℕ → Ω) g) (fun _ _ => by ext; simp)
        (e.ge (h D g⁻¹ (fun t m => Equiv.Perm.inv_eq_iff_eq.2 (fix t m).symm) y m))
  obtain ⟨x, l, e⟩ := Family.choice_on (c.image odd) k inv
  obtain ⟨A, -, a, l⟩ := l.exists_countable
  obtain ⟨J, off⟩ := exists_sites_embedding c
  obtain ⟨g, hg⟩ := GaussianFoundations.Site.exists_extend (a.union (c.image odd)) <| show InjOn (fun t => if t ∈ odd '' S then t else odd (J (0, t))) _ from fun s _ t _ e => by
    dsimp only at e; split_ifs at e with u v v
    exacts [e, absurd (e ▸ u) (by simp [off]), absurd (e ▸ v) (by simp [off]), by simpa using e]
  have fix t (m : t ∈ odd '' S) : g t = t := (hg t (.inr m)).trans (ite_eq_left m)
  refine ⟨g '' (A ∪ odd '' S), (a.union (c.image _)).image _, fun t m => ⟨t, .inr m, fix t m⟩, image_subset_iff.2 fun t m => ?_, fun D =>
    ⟨.image (g • x D) .univ, by simpa using! inv g fix D _ (e D), Finset.forall_mem_image.2 fun i _ =>
      ((l.mono subset_union_left).of (y := x D i) fun _ e => congrFun₂ e D i).image g⟩⟩
  rw [mem_preimage, hg t m]; grind

variable (p : ℕ → F →ₒ Ω) {N : ℕ × ℕ → ℕ} {e : ℕ × ℕ → ℕ → Ω} (w : ∀ q, IsWeights (N q) (e q))

def IsMixture (ρ : UltraPower F late →+* Values Ω) : Prop := ∀ s, ρ (.mk late s) = .mk iteratedPairUltrafilter fun q => (w q).mix (p · (s q.1))

theorem exists_mixture : ∃ ρ, IsMixture p w ρ := by
  let r q : F →+* Ω := (w q).mix.comp (.pi fun l => (p l).toRingHom)
  refine ⟨RingHom.liftOfSurjective _ (UltraPower.mk_surjective late) ⟨(UltraPower.mk iteratedPairUltrafilter).comp (.pi fun q => (r q).comp (Pi.evalRingHom _ q.1)),
    fun s m => (UltraPower.mk_eq_zero _).2 ?_⟩, fun _ => RingHom.liftOfRightInverse_comp_apply ..⟩
  have := ((UltraPower.mk_eq_zero _).1 m).comp tendsto_fst_pairFilter
  rw [tendsto_zero_iff_norm_tendsto_zero] at this ⊢; simpa

namespace IsMixture

variable {p w} {ρ : UltraPower F late →+* Values Ω} (hρ : IsMixture p w ρ) {j : K →ₒ Ω} {Y : Set Site}
include hρ

theorem mk_eq (s) : ρ (.mk late s) = .mk iteratedPairUltrafilter fun q => ∑ l ∈ .range (N q), od (e q l) * ev (p l (s q.1)) := hρ s

theorem const (h : IsGeneric j p) (c) : ρ (emb _ _ (UltraPower.mk late c)) = .mk iteratedPairUltrafilter fun q => ev (j (c q.1)) := by
  simp [emb_mk, hρ.mk_eq, h.const, ← Finset.sum_mul, ← map_sum, (w _).sum]

theorem isAmbient (h : IsGeneric j p) (c : Y.Countable) (sub : Y ⊆ range odd) (lie : ∀ q l, Lies Y (od (e q l))) :
    IsAmbient ((UltraPower.reindex _ tendsto_fst_pairFilter).comp (UltraPower.map late j)) ρ Y := by
  refine ⟨c, sub, by simp [(UltraPower.mk_surjective late).forall, hρ.const h, ev_mk], fun {g g'} a b => ?_, fun {T s} ⟨T, sub, c, l⟩ => ?_⟩
  · have (s : Ω) : g' • ev s = ev (g • s) := (move_smul _ (fun t => (a t).symm) s).symm
    simp [(UltraPower.mk_surjective late).forall, hρ.mk_eq, Finset.smul_sum, this, (lie ..).fixed b]
  refine .mono ?_ (union_subset_union_right Y (image_mono sub))
  have k {A} (a : A.Countable) (d : Disjoint T A) : Lies (Y ∪ even '' Aᶜ) (ρ s) := by
    obtain ⟨x, rfl⟩ := UltraPower.mk_surjective late s
    obtain ⟨g, f, o⟩ := Lies.exists_copy ⟨T, d.subset_compl_right, c, l⟩ a (Nominal.lies x)
    rw [← f, UltraPower.smul_mk, hρ.mk_eq]
    exact UltraPower.lies_mk _ fun q => lies_sum fun l _ =>
      lies_mul ((lie q l).mono subset_union_left) ((lies_move even ((p l).lies_iff.2 (o.apply q.1))).mono subset_union_right)
  obtain ⟨A, -, a, o⟩ := (k countable_empty (by simp)).exists_countable
  exact (o.inter (k ((a.preimage even.injective).mono (sdiff_subset (t := T))) disjoint_sdiff_right)).mono (by grind)

theorem exists_pivot {z : Values Ω} (l : Lies (range odd) z) : ∃ e, e * e = e ∧ Lies (range odd) e ∧ ‖e‖ = ‖z‖ ∧ ‖e * z‖ = ‖z‖ ∧ ∀ s, Commute e (ρ s) := by
  obtain ⟨z, rfl⟩ := exists_oddEmbedding_eq l
  obtain ⟨z, rfl⟩ := UltraPower.mk_surjective iteratedPairUltrafilter z
  choose π idem n n' comm using fun q => (w q).exists_pivot (z q)
  have k {x : ℕ × ℕ → Ω} (n : ∀ q, ‖x q‖ = ‖z q‖) : ‖od (UltraPower.mk iteratedPairUltrafilter x)‖ = ‖od (UltraPower.mk iteratedPairUltrafilter z)‖ := by
    simpa only [norm_hom] using tendsto_nhds_unique ((UltraPower.tendsto_rank iteratedPairUltrafilter x).congr n) (UltraPower.tendsto_rank iteratedPairUltrafilter z)
  refine ⟨od (.mk iteratedPairUltrafilter π), by simp only [← map_mul, show π * π = π from funext idem], lies_range_odd_oddEmbedding _, k n, by simpa using k (x := π * z) n',
    (UltraPower.mk_surjective late).forall.2 fun s => ?_⟩
  rw [hρ, oddEmbedding_mk]; exact (Pi.commute_iff.2 fun q => comm q (p · (s q.1))).map _

theorem interpolates [Serves K F] (h : IsGeneric j p) (lie : ∀ q l, Lies Y (od (e q l))) (total : ∀ q, ∑ l ∈ .range (N q), ‖e q l‖ = 1) {r : ℕ × ℕ → ℝ}
    (light : ∀ q, ∀ l < N q, ‖e q l‖ ≤ r q) (null : Tendsto r iteratedPairUltrafilter (𝓝 0)) {κ : Type} [Fintype κ] (V : κ → F) {n : ℕ} (z : 0 < n) :
    ∃ q : κ → K, (∀ Λ > 0, excess K Λ (range V) ∅ ≤ ((n : ℝ)⁻¹ + Λ⁻¹) * ∑ a, ‖q a‖) ∧
      ∀ g : Fin n → 𝔖, (∀ k t, g k (even t) = even t) → Pairwise (Disjoint on fun k => g k '' Y) → ∀ x : κ → Values Ω,
        (∀ k, ∑ a, g k • ρ (UltraPower.diag late (V a * emb K F (q a))) * x a = 0) → ∀ a, ρ (UltraPower.diag late (emb K F (q a))) * x a = 0 := by
  classical
  obtain ⟨c, rk, solve⟩ := h.exists_interpolation V n
  refine ⟨c, fun Λ l => by simpa [rk] using h.le (B := .range n) (by simpa using z.ne') (finite_range V) l, fun g fix disj x zero a => ?_⟩
  choose L near using fun q => (w q).exists_combination (m := fun b l => p l (V b * emb K F (c b))) (abs_nonneg (r q))
    (fun l i => (light q l i).trans (le_abs_self _)) fix (fun k l n _ _ => ((lie ..).image _).apart ((lie ..).image _) (disj n)) (total q) (solve a)
  have this b : ∑ k, UltraPower.mk iteratedPairUltrafilter (L · k) * g k • ρ (UltraPower.diag late (V b * emb K F (c b))) =
      UltraPower.diag iteratedPairUltrafilter (ev (if a = b then j (c a) else 0)) := by
    simp only [← UltraPower.mk_const, hρ _, UltraPower.smul_mk, ← map_mul (UltraPower.mk iteratedPairUltrafilter), ← map_sum, UltraPower.mk_eq_mk, Finset.sum_apply]
    refine squeeze_zero (g := fun q => n ^ 2 * |r q|) (fun _ => norm_nonneg _) (fun q => ?_) (by simpa using null.abs.const_mul ((n : ℝ) ^ 2))
    simpa only [Pi.mul_apply, Pi.smul_apply] using near q b
  have k : ∑ k, UltraPower.mk iteratedPairUltrafilter (L · k) * _ = 0 := Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (zero k)
  simp only [Finset.mul_sum, ← mul_assoc] at k
  rw [Finset.sum_comm] at k
  simp only [← Finset.sum_mul, this] at k
  rw [← UltraPower.mk_const, ← emb_mk, hρ.const h]; simpa [apply_ite] using k

end IsMixture

end Grand.Variety
