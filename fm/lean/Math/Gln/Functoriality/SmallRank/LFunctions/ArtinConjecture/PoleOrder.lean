import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
namespace PoleOrder₂
theorem eul_eq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) :
    RankinSelbergTheory.eul α β x = ((AutomorphicTensorProduct.tens (ms α) (ms β)).map fun a => 1 - a * x).prod := by
  simp only [RankinSelbergTheory.eul, AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Function.comp_def]
  rfl
theorem q_eq {k : Fld} [NumberField k] (v : AutomorphicTensorProduct.Pl k) : ((SymplecticTransfer.qv v : ℝ) : ℂ) = (PlaceNorm₂ v : ℂ) := by
  simp [SymplecticTransfer.qv, PlaceNorm₂]
theorem lim_off {f L : ℂ → ℂ} {t : ℝ} (df : Differentiable ℂ f) (ht : t ≠ 0)
    (e : ∀ s : ℂ, 1 < s.re → f s = (s - 1 - t * Complex.I) * L s) :
    Tendsto (fun s : ℝ => L s) (𝓝[>] 1) (𝓝 (f 1 / (-(t * Complex.I)))) := by
  have h0 : (-(t * Complex.I) : ℂ) ≠ 0 := by simp [ht]
  have c : ContinuousAt (fun s : ℝ => f s / ((s : ℂ) - 1 - t * Complex.I)) 1 := by
    refine ContinuousAt.div ?_ (by fun_prop) (by simpa using h0)
    exact (df.continuous.comp Complex.continuous_ofReal).continuousAt
  have c' : Tendsto (fun s : ℝ => f s / ((s : ℂ) - 1 - t * Complex.I)) (𝓝[>] 1) (𝓝 (f 1 / (-(t * Complex.I)))) := by
    have := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa using this
  refine c'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) < s := hs
  have n0 : (s : ℂ) - 1 - t * Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [e s (by simpa using hs'), mul_div_cancel_left₀ _ n0]
theorem lim_on {f L : ℂ → ℂ} (df : Differentiable ℂ f)
    (e : ∀ s : ℂ, 1 < s.re → f s = (s - 1 - ((0 : ℝ) : ℂ) * Complex.I) * L s) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ 1 * L s) (𝓝[>] 1) (𝓝 (f 1)) := by
  have c : Tendsto (fun s : ℝ => f s) (𝓝[>] 1) (𝓝 (f 1)) := by
    have := ((df.continuous.comp Complex.continuous_ofReal).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
    simpa [Function.comp_def] using this
  refine c.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (1 : ℝ) < s := hs
  rw [e s (by simpa using hs')]
  simp
theorem lim_reg {L : ℂ → ℂ} (dL : Differentiable ℂ L) :
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ 0 * L s) (𝓝[>] 1) (𝓝 (L 1)) := by
  have := ((dL.continuous.comp Complex.continuous_ofReal).continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  simpa [Function.comp_def] using this
theorem data {k : Fld} [NumberField k] {n m : ℕ} (a : Cusp k (Fin n)) (b : Cusp k (Fin m)) (hm : 0 < m) (hb : b.Unitary) :
    ∃ (S₀ : Finset (AutomorphicTensorProduct.Pl k)) (α : AutomorphicTensorProduct.Pl k → Fin n → ℂ) (β : AutomorphicTensorProduct.Pl k → Fin m → ℂ), RankinSelbergTheory.Sat a S₀ α ∧ RankinSelbergTheory.Sat b.dual S₀ β ∧
      ∀ v ∉ S₀, AutomorphicTensorProduct.sat (a.loc v) = ms (α v) ∧ (AutomorphicTensorProduct.sat (b.loc v)).map (·⁻¹) = ms (β v) := by
  obtain ⟨S1, α, h1⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat a
  obtain ⟨S2, β₀, h2⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat b
  obtain ⟨S3, β, h3⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat b.dual
  refine ⟨S1 ∪ S2 ∪ S3, α, β, RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 (by intro x; simp; tauto), RankinSelbergTheory.GammaVerticalStrips.sat_mono h3 (by intro x; simp; tauto),
    fun v hv => ?_⟩
  simp only [Finset.mem_union, not_or] at hv
  refine ⟨AutomorphicTensorProduct.sat_of_hecke (h1 v hv.1.1), ?_⟩
  rw [← (BaseChangeAndInduction.UnitarityOfLifts.sat_dual AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds b hm hb v (h2 v hv.1.2).1).2]
  exact AutomorphicTensorProduct.sat_of_hecke (h3 v hv.2)
theorem heq_of_dual_dual_twist_zero {k : Fld} [NumberField k] {n m : ℕ} {a : Cusp k (Fin n)} {b : Cusp k (Fin m)}
    (h : RankinSelbergTheory.Du a b.dual 0) : HEq a b ∧ n = m := by
  obtain ⟨rfl, e⟩ := h
  simp only [Complex.ofReal_zero, zero_mul, RankinSelbergTheory.GammaVerticalStrips.tw_zero] at e
  have : a = b := by rw [← a.dual_dual, ← b.dual_dual, e]
  exact ⟨heq_of_eq this, rfl⟩
end PoleOrder₂
end ArtinSatoTate
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSatoTate
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
namespace PoleOrder₂
theorem prod_conv {k : Fld} [NumberField k] {n m : ℕ} {a : Cusp k (Fin n)} {b : Cusp k (Fin m)} {S : Finset (AutomorphicTensorProduct.Pl k)}
    {α : AutomorphicTensorProduct.Pl k → Fin n → ℂ} {β : AutomorphicTensorProduct.Pl k → Fin m → ℂ} {L : ℂ → ℂ}
    (H : ∀ v ∉ S, AutomorphicTensorProduct.sat (a.loc v) = ms (α v) ∧ (AutomorphicTensorProduct.sat (b.loc v)).map (·⁻¹) = ms (β v))
    (h : RankinSelbergTheory.IsPartialRankinSelbergL S α β L) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v : {v // v ∉ S} => ((AutomorphicTensorProduct.tens (AutomorphicTensorProduct.sat (a.loc v)) ((AutomorphicTensorProduct.sat (b.loc v)).map (·⁻¹))).map
      fun x => 1 - x * (PlaceNorm₂ v.1 : ℂ) ^ (-s)).prod⁻¹) (L s) := by
  convert h s hs using 2 with v
  rw [eul_eq, q_eq, (H v.1 v.2).1, (H v.1 v.2).2]
end PoleOrder₂
open PoleOrder₂
theorem poleOrd : PoleOrd := by
  intro k _ A B
  obtain ⟨⟨n, a⟩, hn, ha⟩ := A
  obtain ⟨⟨m, b⟩, hm, hb⟩ := B
  replace hn : 0 < n := hn
  replace hm : 0 < m := hm
  obtain ⟨S₀, α, β, h1, h2, H⟩ := data a b hm hb
  filter_upwards [eventually_ge_atTop S₀] with S hS
  have s1 := RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 hS
  have s2 := RankinSelbergTheory.GammaVerticalStrips.sat_mono h2 hS
  have H' : ∀ v ∉ S, AutomorphicTensorProduct.sat (a.loc v) = ms (α v) ∧ (AutomorphicTensorProduct.sat (b.loc v)).map (·⁻¹) = ms (β v) :=
    fun v hv => H v fun h => hv (hS h)
  have P := RankinSelbergTheory.Main.part k n m a b.dual S α β hn hm ha hb.dual s1 s2
  by_cases hAB : (⟨⟨n, a⟩, hn, ha⟩ : UC k) = ⟨⟨m, b⟩, hm, hb⟩
  · simp only [if_pos hAB]
    obtain ⟨e1, e2⟩ : n = m ∧ HEq a b := by
      have := congrArg Subtype.val hAB
      simp only [Sigma.mk.injEq] at this
      exact this
    subst e1
    obtain rfl := eq_of_heq e2
    obtain ⟨f, L, df, -, hL, nz, e⟩ := P.2 0 ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
    exact ⟨L, f 1, fun s hs => prod_conv H' hL s hs, nz 1 (by simp), lim_on df e⟩
  · simp only [if_neg hAB]
    by_cases hD : ∃ t, RankinSelbergTheory.Du a b.dual t
    · obtain ⟨t, ht⟩ := hD
      have t0 : t ≠ 0 := by
        rintro rfl
        obtain ⟨e2, rfl⟩ := heq_of_dual_dual_twist_zero ht
        obtain rfl := eq_of_heq e2
        exact hAB rfl
      obtain ⟨f, L, df, -, hL, nz, e⟩ := P.2 t ht
      refine ⟨L, f 1 / (-(t * Complex.I)), fun s hs => prod_conv H' hL s hs,
        div_ne_zero (nz 1 (by simp)) (by simp [t0]), ?_⟩
      simpa using lim_off df t0 e
    · obtain ⟨L, dL, -, hL, nz⟩ := P.1 fun t ht => hD ⟨t, ht⟩
      exact ⟨L, L 1, fun s hs => prod_conv H' hL s hs, nz 1 (by simp), lim_reg dL⟩
theorem std (h : PlQ) : Std := by
  intro A c h2 hc
  obtain ⟨⟨n, a⟩, hn, ha⟩ := A
  replace hn : 0 < n := hn
  replace h2 : 2 ≤ n := h2
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  obtain ⟨e, he⟩ := h
  obtain ⟨S1, α, h1⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat a
  have hc' := Filter.eventually_cofinite.1 hc
  let S : Finset (AutomorphicTensorProduct.Pl MaassForm.RatAsTotallyRealField.K) := S1 ∪ hc'.toFinset
  have s1 : RankinSelbergTheory.Sat a S α := RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 Finset.subset_union_left
  have s2 : RankinSelbergTheory.Sat (Hecke.one MaassForm.RatAsTotallyRealField.K).cusp S (fun _ _ => 1) := fun v _ => AutomorphicTensorProduct.one_hecke AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds v
  have nd : ∀ t, ¬ RankinSelbergTheory.Du a (Hecke.one MaassForm.RatAsTotallyRealField.K).cusp t := by
    rintro t ⟨rfl, -⟩
    omega
  obtain ⟨L, dL, -, hL, nz⟩ := (RankinSelbergTheory.Main.part _ n 1 a (Hecke.one MaassForm.RatAsTotallyRealField.K).cusp S α _ hn one_pos ha (UC.one _).2.2 s1 s2).1 nd
  refine ⟨S.image PlaceNorm₂, L, dL, nz, fun s hs => ?_⟩
  have p := (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ S})
    (f := fun v => (RankinSelbergTheory.eul (α v) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹)).1 (hL s hs)
  refine (e.hasProd_iff).1 ?_
  convert p using 1
  funext v
  have mem : ((e v : ℕ) ∈ S.image PlaceNorm₂) ↔ v ∈ S := by
    constructor
    · intro hh
      obtain ⟨u, hu, eu⟩ := Finset.mem_image.1 hh
      have : e u = e v := Subtype.ext ((he u).1.symm.trans eu)
      exact e.injective this ▸ hu
    · intro hv
      exact Finset.mem_image.2 ⟨v, hv, (he v).1⟩
  by_cases hv : v ∈ S
  · have : v ∉ ({v | v ∉ S} : Set _) := by simpa using hv
    rw [Set.mulIndicator_of_notMem this]
    simp only [Function.comp, if_pos (mem.2 hv)]
    simp
  · have : v ∈ ({v | v ∉ S} : Set _) := hv
    rw [Set.mulIndicator_of_mem this]
    have hS1 : v ∉ S1 := fun h => hv (Finset.mem_union_left _ h)
    have hS2 : sa (⟨⟨n, a⟩, hn, ha⟩ : UC _) v = c (PlaceNorm₂ v) := by
      by_contra hh
      exact hv (Finset.mem_union_right _ (hc'.mem_toFinset.2 hh))
    have e1 : c (e v : ℕ) = ms (α v) := by
      rw [← (he v).1, ← hS2]
      exact AutomorphicTensorProduct.sat_of_hecke (h1 v hS1)
    have q : ((SymplecticTransfer.qv v : ℝ) : ℂ) = ((e v : ℕ) : ℂ) := by
      rw [q_eq, (he v).1]
    simp only [Function.comp, if_neg (mt mem.1 hv), e1, q, RankinSelbergTheory.eul]
    congr 1
    simp only [Finset.univ_unique, Finset.prod_singleton, mul_one, Multiset.map_map, Function.comp_def]
    rfl
end ArtinSatoTate
end
end
