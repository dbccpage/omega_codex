import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PoleOrder
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace RankinSelbergAbstractForm
variable {k : Fld} [NumberField k]
theorem ne_den {t : ℝ} {s : ℂ} (hs : 1 < s.re) : s - 1 - t * Complex.I ≠ 0 := fun h => by
  have := congrArg Complex.re h
  simp at this
  linarith
theorem diffOn {f L : ℂ → ℂ} {t : ℝ} (df : Differentiable ℂ f)
    (e : ∀ s : ℂ, 1 < s.re → f s = (s - 1 - t * Complex.I) * L s) : DifferentiableOn ℂ L {s | 1 < s.re} := by
  have : DifferentiableOn ℂ (fun s => f s / (s - 1 - t * Complex.I)) {s | 1 < s.re} :=
    df.differentiableOn.div (by fun_prop) fun s hs => ne_den hs
  refine this.congr fun s hs => ?_
  show L s = _
  rw [e s hs, mul_div_cancel_left₀ _ (ne_den hs)]
theorem nz_of {f L : ℂ → ℂ} {t : ℝ} (nz : ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0)
    (e : ∀ s : ℂ, 1 < s.re → f s = (s - 1 - t * Complex.I) * L s) (s : ℝ) (hs : 1 < s) : L s ≠ 0 := fun h => by
  have hs' : 1 < (s : ℂ).re := by simpa using hs
  have := e s hs'
  rw [h, mul_zero] at this
  exact nz s hs'.le this
theorem good (I : In) (ρ ρ' : CF k) (u' : ρ'.f.Unitary) : ∃ (S₀ : Finset (AutomorphicTensorProduct.Pl k)) (α : AutomorphicTensorProduct.Pl k → Fin ρ.rk → ℂ)
    (β : AutomorphicTensorProduct.Pl k → Fin ρ'.rk → ℂ), RankinSelbergTheory.Sat ρ.f S₀ α ∧ RankinSelbergTheory.Sat ρ'.f.dual S₀ β ∧
      ∀ v ∉ S₀, tens (satI {ρ} v) (cj (satI {ρ'} v)) = tens (ms (α v)) (ms (β v)) := by
  obtain ⟨S₀, α, β, h1, h2, H⟩ := ArtinSatoTate.PoleOrder₂.data ρ.f ρ'.f ρ'.2 u'
  have sp := Filter.eventually_cofinite.1 (BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob ρ')
  refine ⟨S₀ ∪ sp.toFinset, α, β, RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 Finset.subset_union_left,
    RankinSelbergTheory.GammaVerticalStrips.sat_mono h2 Finset.subset_union_left, fun v hv => ?_⟩
  simp only [Finset.mem_union, not_or] at hv
  have s : (ρ'.f.loc v).Sph := by
    by_contra hh
    exact hv.2 (sp.mem_toFinset.2 hh)
  obtain ⟨e1, e2⟩ := H v hv.1
  rw [isobaric_satake_singleton, isobaric_satake_singleton, e1, ← e2, ← BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp ρ'.f ρ'.2 u' v s]
  rfl
theorem prod_of {S : Finset (AutomorphicTensorProduct.Pl k)} {n m : ℕ} {T : AutomorphicTensorProduct.Pl k → Multiset ℂ} {α : AutomorphicTensorProduct.Pl k → Fin n → ℂ} {β : AutomorphicTensorProduct.Pl k → Fin m → ℂ} {L : ℂ → ℂ}
    (H : ∀ v ∉ S, T v = tens (ms (α v)) (ms (β v))) (h : RankinSelbergTheory.IsPartialRankinSelbergL S α β L) (z : ℂ) (hz : 1 < z.re) :
    HasProd (fun v : {v // v ∉ S} => (eul (T v) ((qq k v : ℂ) ^ (-z)))⁻¹) (L z) := by
  convert h z hz using 2 with v
  rw [H v.1 v.2, ArtinSatoTate.PoleOrder₂.eul_eq]
  rfl
theorem core0 {n m : ℕ} {a : Cusp k (Fin n)} {b : Cusp k (Fin m)} {S : Finset (AutomorphicTensorProduct.Pl k)} {α : AutomorphicTensorProduct.Pl k → Fin n → ℂ}
    {β : AutomorphicTensorProduct.Pl k → Fin m → ℂ} (E : Prop) [Decidable E] (h1 : E → RankinSelbergTheory.Du a b 0) (h2 : RankinSelbergTheory.Du a b 0 → E)
    (P : ((∀ t, ¬ RankinSelbergTheory.Du a b t) → ∃ L, Differentiable ℂ L ∧ RankinSelbergTheory.Poly L ∧ RankinSelbergTheory.IsPartialRankinSelbergL S α β L ∧ ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) ∧
      ∀ t, RankinSelbergTheory.Du a b t → ∃ f L, Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ RankinSelbergTheory.IsPartialRankinSelbergL S α β L ∧ (∀ s : ℂ, 1 ≤ s.re → f s ≠ 0) ∧
        ∀ s : ℂ, 1 < s.re → f s = (s - 1 - t * Complex.I) * L s) :
    ∃ (L : ℂ → ℂ) (c : ℂ), RankinSelbergTheory.IsPartialRankinSelbergL S α β L ∧ DifferentiableOn ℂ L {s | 1 < s.re} ∧ (∀ s : ℝ, 1 < s → L s ≠ 0) ∧ c ≠ 0 ∧
      Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ) ^ (if E then 1 else 0) * L s) (𝓝[>] 1) (𝓝 c) := by
  by_cases hE : E
  · obtain ⟨f, L, df, -, hL, nz, e⟩ := P.2 0 (h1 hE)
    refine ⟨L, f 1, hL, diffOn df e, nz_of nz e, nz 1 (by simp), ?_⟩
    simpa [if_pos hE] using ArtinSatoTate.PoleOrder₂.lim_on df e
  · by_cases hD : ∃ t, RankinSelbergTheory.Du a b t
    · obtain ⟨t, ht⟩ := hD
      have t0 : t ≠ 0 := by
        rintro rfl
        exact hE (h2 ht)
      obtain ⟨f, L, df, -, hL, nz, e⟩ := P.2 t ht
      refine ⟨L, f 1 / (-(t * Complex.I)), hL, diffOn df e, nz_of nz e,
        div_ne_zero (nz 1 (by simp)) (by simp [t0]), ?_⟩
      simpa [if_neg hE] using ArtinSatoTate.PoleOrder₂.lim_off df t0 e
    · obtain ⟨L, dL, -, hL, nz⟩ := P.1 fun t ht => hD ⟨t, ht⟩
      refine ⟨L, L 1, hL, dL.differentiableOn, fun s hs => nz s (by simpa using hs.le), nz 1 (by simp), ?_⟩
      simpa [if_neg hE] using ArtinSatoTate.PoleOrder₂.lim_reg dL
end RankinSelbergAbstractForm
end CyclicBaseChange.RamanujanGL6
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace RankinSelbergAbstractForm
variable {k : Fld} [NumberField k]
theorem cuspForm_ext_of_heq {a b : CF k} (e : a.rk = b.rk) (h : HEq a.f b.f) : a = b := Subtype.ext (Sigma.ext e h)
theorem core (I : In) (ρ ρ' : CF k) (u : ρ.f.Unitary) (u' : ρ'.f.Unitary) : ∀ᶠ S : Finset (AutomorphicTensorProduct.Pl k) in atTop, ∃ (f : ℂ → ℂ) (c : ℂ),
    (∀ z : ℂ, 1 < z.re → HasProd (fun v : {v // v ∉ S} => (eul (tens (satI {ρ} v) (cj (satI {ρ'} v))) ((qq k v : ℂ) ^ (-z)))⁻¹) (f z)) ∧
    DifferentiableOn ℂ f {s | 1 < s.re} ∧ (∀ s : ℝ, 1 < s → f s ≠ 0) ∧ c ≠ 0 ∧
    Tendsto (fun s : ℝ => ((s - 1 : ℝ) : ℂ) ^ (if ρ = ρ' then 1 else 0) * f s) (𝓝[>] 1) (𝓝 c) := by
  obtain ⟨S₀, α, β, h1, h2, H⟩ := good I ρ ρ' u'
  filter_upwards [eventually_ge_atTop S₀] with S hS
  have H' : ∀ v ∉ S, tens (satI {ρ} v) (cj (satI {ρ'} v)) = tens (ms (α v)) (ms (β v)) := fun v hv => H v fun h => hv (hS h)
  have PR : ∀ L, RankinSelbergTheory.IsPartialRankinSelbergL S α β L → ∀ z : ℂ, 1 < z.re → HasProd (fun v : {v // v ∉ S} =>
      (eul (tens (satI {ρ} v) (cj (satI {ρ'} v))) ((qq k v : ℂ) ^ (-z)))⁻¹) (L z) :=
    fun L hL => prod_of (T := fun v => tens (satI {ρ} v) (cj (satI {ρ'} v))) H' hL
  have P := I.part k ρ.rk ρ'.rk ρ.f ρ'.f.dual S α β ρ.2 ρ'.2 u u'.dual (RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 hS) (RankinSelbergTheory.GammaVerticalStrips.sat_mono h2 hS)
  have D1 : ρ = ρ' → RankinSelbergTheory.Du ρ.f ρ'.f.dual 0 := by
    rintro rfl
    exact ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
  have D2 : RankinSelbergTheory.Du ρ.f ρ'.f.dual 0 → ρ = ρ' := fun ht => by
    obtain ⟨e2, e3⟩ := ArtinSatoTate.PoleOrder₂.heq_of_dual_dual_twist_zero ht
    exact cuspForm_ext_of_heq e3 e2
  obtain ⟨L, c, hL, r⟩ := core0 (ρ = ρ') D1 D2 P
  exact ⟨L, c, PR L hL, r⟩
theorem reg (I : In) (ρ ρ' : CF k) (u : ρ.f.Unitary) (u' : ρ'.f.Unitary) :
    Reg (qq k) (fun v => tens (satI {ρ} v) (cj (satI {ρ'} v))) (if ρ = ρ' then 1 else 0) := by
  refine ⟨?_, fun s₁ h₁ => ?_⟩
  · filter_upwards [core I ρ ρ' u u'] with S h
    obtain ⟨f, c, hp, df, -, c0, lim⟩ := h
    exact ⟨f, c, ⟨1, hp⟩, df, c0, lim⟩
  · filter_upwards [core I ρ ρ' u u'] with S h
    obtain ⟨f, c, hp, df, nz, -, -⟩ := h
    refine ⟨f, f s₁, ⟨1, hp⟩, df.mono fun s (hs : s₁ < s.re) => h₁.trans hs, nz s₁ h₁, ?_⟩
    have m : (s₁ : ℂ) ∈ {s : ℂ | 1 < s.re} := by simpa using h₁
    have hc : ContinuousAt f s₁ :=
      (df.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds m)).continuousAt
    have t : Tendsto (fun s : ℝ => f s) (𝓝 s₁) (𝓝 (f s₁)) :=
      hc.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto
    simpa using t.mono_left (nhdsWithin_le_nhds (s := Set.Ioi s₁))
theorem ent (I : In) (ρ : CF k) (u : ρ.f.Unitary) (h2 : 2 ≤ ρ.rk) : Ent (qq k) (satI {ρ}) := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  obtain ⟨S₁, α, h1⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat ρ.f
  filter_upwards [eventually_ge_atTop S₁] with S hS
  have s2 : RankinSelbergTheory.Sat (Hecke.one k).cusp S (fun _ _ => 1) := fun v _ => AutomorphicTensorProduct.one_hecke I.glob v
  have nd : ∀ t, ¬ RankinSelbergTheory.Du ρ.f (Hecke.one k).cusp t := by
    rintro t ⟨e, -⟩
    omega
  obtain ⟨L, dL, -, hL, -⟩ := (I.part k ρ.rk 1 ρ.f (Hecke.one k).cusp S α _ ρ.2 one_pos u AutomorphicTensorProduct.one_unit
    (RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 hS) s2).1 nd
  refine ⟨L, ⟨1, fun z hz => ?_⟩, dL⟩
  convert hL z hz using 2 with v
  rw [isobaric_satake_singleton, sat_of_hecke (h1 v.1 fun h => v.2 (hS h))]
  simp only [eul, RankinSelbergTheory.eul, Finset.univ_unique, Finset.prod_singleton, mul_one, Multiset.map_map, Function.comp_def]
  rfl
theorem placeNormCondition_residueCard (I : In) : PlaceNormCondition (qq k) := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  refine ⟨fun v => SymplecticTransfer.two_le_residueCard₃ v, fun s hs => ?_⟩
  have J := (I.js k 1 (Hecke.one k).cusp ∅ (fun _ _ => 1) one_pos one_unit (fun v _ => one_hecke I.glob v)).2 s hs
  have J1 := J.comp_injective (i := fun v : {v // v ∉ (∅ : Finset (AutomorphicTensorProduct.Pl k))} => ((v, 0) : {v // v ∉ (∅ : Finset (AutomorphicTensorProduct.Pl k))} × ℕ))
    (fun a b e => (Prod.mk.inj e).1)
  have J2 : Summable fun v : {v // v ∉ (∅ : Finset (AutomorphicTensorProduct.Pl k))} => qq k v.1 ^ (-s) := J1.congr fun v => by simp
  exact ((Equiv.subtypeUnivEquiv (by simp)).summable_iff).1 J2
end RankinSelbergAbstractForm
open RankinSelbergAbstractForm
theorem rankinSelbergRegularity_holds (I : AutomorphicTensorProduct.In) : RankinSelbergRegularity := fun k _ =>
  ⟨placeNormCondition_residueCard I, fun ρ ρ' u u' => ⟨reg I ρ ρ' u u', fun h => ent I ρ u h⟩⟩
end CyclicBaseChange.RamanujanGL6
end
end
