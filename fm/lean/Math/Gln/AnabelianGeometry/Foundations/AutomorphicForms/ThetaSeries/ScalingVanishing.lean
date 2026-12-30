import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.RowVectorAction
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

def PowerFactorAtPlace (V₀ : P ka K) (t : K) (m : ℤ) (V : P ka K) : K := if V = V₀ then t ^ m else 1

theorem mv_f (V₀ : P ka K) (t : K) (m : ℤ) (M : P ka K → Matrix (Fin k) (Fin k) K) (y : Fin k → K) (i : Fin k) (V : P ka K) :
    (mv (fun V => PowerFactorAtPlace V₀ t m V • M V) (cV y) : PlaceIndexedVector ka K (Fin k)) i V = PowerFactorAtPlace V₀ t m V * (M V).mulVec y i := by
  simp only [mv, cV, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem adelic_mulVec_const_apply (M : P ka K → Matrix (Fin k) (Fin k) K) (y : Fin k → K) (i : Fin k) (V : P ka K) :
    (mv M (cV y) : PlaceIndexedVector ka K (Fin k)) i V = (M V).mulVec y i := by
  simp only [mv, cV, Matrix.mulVec, dotProduct]

theorem eq_zero_of_scaled_mulVec_mem_lattice (V₀ : P ka K) (t : K) (ht : B.IsUnif V₀ t)
    (hdiv : ∀ f : K, f ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K f D)
    (M : P ka K → Matrix (Fin k) (Fin k) K) (hM : ∀ y, (M V₀).mulVec y = 0 → y = 0) (D : B.HDiv ka K)
    (hfin : {y : Fin k → K | InV D (mv M (cV y) : PlaceIndexedVector ka K (Fin k))}.Finite) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, ∀ y, InV D (mv (fun V => PowerFactorAtPlace V₀ t m V • M V) (cV y) : PlaceIndexedVector ka K (Fin k)) → y = 0 := by
  have hv0 : V₀.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V₀ ht
  have hpos : 0 < V₀.1.valuation t := zero_lt_iff.2 hv0
  have hlt : V₀.1.valuation t < 1 := ht.1
  have hmono : ∀ m ≤ 0, ∀ y, InV D (mv (fun V => PowerFactorAtPlace V₀ t m V • M V) (cV y) : PlaceIndexedVector ka K (Fin k)) →
      InV D (mv M (cV y) : PlaceIndexedVector ka K (Fin k)) := by
    intro m hm y hy i
    have hyi := hy i
    show ∀ (V : P ka K) (t' : K), B.IsUnif V t' → V.1.valuation ((mv M (cV y) : PlaceIndexedVector ka K (Fin k)) i V) ≤ V.1.valuation t' ^ (-(D V))
    intro V t' ht'
    have h1 := hyi V t' ht'
    rw [mv_f] at h1
    rw [adelic_mulVec_const_apply]
    by_cases hV : V = V₀
    · subst hV
      rw [PowerFactorAtPlace, if_pos rfl, map_mul, map_zpow₀] at h1
      refine le_trans ?_ h1
      exact le_mul_of_one_le_left' (one_le_zpow_of_nonpos₀ hpos hlt.le hm)
    · rwa [PowerFactorAtPlace, if_neg hV, one_mul] at h1
  have hex : ∀ y : Fin k → K, y ≠ 0 → ∃ b : ℤ, ∀ m ≤ b,
      ¬ InV D (mv (fun V => PowerFactorAtPlace V₀ t m V • M V) (cV y) : PlaceIndexedVector ka K (Fin k)) := by
    intro y hy
    have hne : (M V₀).mulVec y ≠ 0 := fun h => hy (hM y h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    obtain ⟨Dc, hDc⟩ := hdiv _ hi
    refine ⟨-(D V₀) - Dc V₀ - 1, fun m hm hIn => ?_⟩
    have h1 := hIn i V₀ t ht
    rw [mv_f, PowerFactorAtPlace, if_pos rfl, map_mul, map_zpow₀, hDc V₀ t ht, ← zpow_add₀ hv0] at h1
    have : V₀.1.valuation t ^ (-(D V₀)) < V₀.1.valuation t ^ (m + Dc V₀) :=
      (zpow_lt_zpow_iff_right_of_lt_one₀ hpos hlt).2 (by omega)
    exact absurd h1 (not_le.2 this)
  have hall : ∀ y ∈ hfin.toFinset, ∀ᶠ m in Filter.atBot,
      y ≠ 0 → ¬ InV D (mv (fun V => PowerFactorAtPlace V₀ t m V • M V) (cV y) : PlaceIndexedVector ka K (Fin k)) := by
    intro y _
    by_cases hy : y = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hy h
    · obtain ⟨b, hb⟩ := hex y hy
      exact Filter.eventually_atBot.2 ⟨b, fun m hm _ => hb m hm⟩
  have h2 := (Filter.eventually_all_finset _).2 hall
  have h3 : ∀ᶠ m in Filter.atBot, m ≤ (0 : ℤ) := Filter.eventually_le_atBot 0
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atBot.1 (h2.and h3)
  refine ⟨m₀, fun m hm y hy => ?_⟩
  obtain ⟨h4, h5⟩ := hm₀ m hm
  by_contra hne
  have hmem : y ∈ hfin.toFinset := hfin.mem_toFinset.2 (hmono m h5 y hy)
  exact h4 y hmem hne hy
end PadicSections.G.FunctionFieldLanglands.B2
