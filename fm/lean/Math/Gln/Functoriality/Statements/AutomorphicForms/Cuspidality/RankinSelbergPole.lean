import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.Defs
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.PoleOrder
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange Topology
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.RankinSelbergPairPole
open AutomorphicRepresentationsGL in
theorem dnS (K : Type) [Field K] [NumberField K] (f : RamanujanSelberg.Form K) (S : Finset (RamanujanSelberg.Pl K)) (a : RamanujanSelberg.Pl K → Multiset ℂ) (h : ∀ v ∉ S, RamanujanSelberg.Sat v f.φ (a v)) :
   ∃ (π : UC K) (α : RamanujanSelberg.Pl K → Fin π.1.1 → ℂ), RankinSelbergTheory.Sat π.1.2 S α ∧ ∀ v ∉ S, a v = ms (α v) := by
  obtain ⟨π, -, hs, -⟩ := RamanujanSelberg.dnF K f
  have key : ∀ v, ∃ α : Fin π.1.1 → ℂ, v ∉ S → HeckeM (π.1.2.loc v) α ∧ a v = ms α := fun v => by
    by_cases hv : v ∈ S
    · exact ⟨0, fun h => absurd hv h⟩
    · obtain ⟨s, e⟩ := hs v _ (h v hv)
      obtain ⟨-, -, h3, h4⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds K _ π.1.2 v
      obtain ⟨α, hα⟩ := h3.1 s
      exact ⟨α, fun _ => ⟨hα, e.symm.trans (h4 α hα)⟩⟩
  choose α hα using key
  exact ⟨π, α, fun v hv => (hα v hv).1, fun v hv => (hα v hv).2⟩
open AutomorphicRepresentationsGL in
theorem isTwistedDual_zero_of_eulerFactors_eq {K : Type} [Field K] [NumberField K] {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (π : AutomorphicRepresentationsGL.Cusp K (Fin n)) (ρ : AutomorphicRepresentationsGL.Cusp K (Fin m))
    (u : π.Unitary) (u' : ρ.Unitary) (S : Finset (Pl K)) (α : Pl K → Fin n → ℂ) (γ : Pl K → Fin m → ℂ) (δ : Pl K → Fin n → ℂ)
    (h1 : RankinSelbergTheory.Sat π S α) (h2 : RankinSelbergTheory.Sat ρ.dual S γ) (h3 : RankinSelbergTheory.Sat π.dual S δ)
    (e : ∀ v ∉ S, ∀ x, RankinSelbergTheory.eul (α v) (γ v) x = RankinSelbergTheory.eul (α v) (δ v) x) : RankinSelbergTheory.Du π ρ.dual 0 := by
  have P := RankinSelbergTheory.Main.part K n m π ρ.dual S α γ hn hm u u'.dual h1 h2
  have Q := RankinSelbergTheory.Main.part K n n π π.dual S α δ hn hn u u.dual h1 h3
  obtain ⟨f, L, df, -, hL, nz, e0⟩ := Q.2 0 ⟨rfl, by simp [RankinSelbergTheory.GammaVerticalStrips.tw_zero]⟩
  have T := ArtinSatoTate.PoleOrder₂.lim_on df e0
  have key : ∀ (L' : ℂ → ℂ) (c : ℂ), RankinSelbergTheory.IsPartialRankinSelbergL S α γ L' → Tendsto (fun s : ℝ => L' s) (𝓝[>] 1) (𝓝 c) → False := fun L' c hL' hc => by
    have eq : ∀ s : ℂ, 1 < s.re → L' s = L s := fun s hs => by
      refine (hL' s hs).unique ?_
      convert hL s hs using 3 with v
      exact e v.1 v.2 _
    have c0 : Tendsto (fun s : ℝ => ((s : ℂ) - 1)) (𝓝[>] 1) (𝓝 0) := by
      have : ContinuousAt (fun s : ℝ => ((s : ℂ) - 1)) 1 := by fun_prop
      simpa using this.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    have T' : Tendsto (fun s : ℝ => ((s : ℂ) - 1) ^ 1 * L s) (𝓝[>] 1) (𝓝 (0 * c)) := by
      refine ((c0.mul hc).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : (1 : ℝ) < s := hs
      rw [eq s (by simpa using hs'), pow_one]
    have z : f 1 = 0 * c := tendsto_nhds_unique T T'
    exact nz 1 (by simp) (by simpa using z)
  by_contra hD
  by_cases hE : ∃ t, RankinSelbergTheory.Du π ρ.dual t
  · obtain ⟨t, ht⟩ := hE
    have t0 : t ≠ 0 := by
      rintro rfl
      exact hD ht
    obtain ⟨f', L', df', -, hL', -, e'⟩ := P.2 t ht
    exact key L' _ hL' (ArtinSatoTate.PoleOrder₂.lim_off df' t0 e')
  · obtain ⟨L', dL, -, hL', -⟩ := P.1 fun t ht => hE ⟨t, ht⟩
    exact key L' (L' 1) hL' (by simpa using ArtinSatoTate.PoleOrder₂.lim_reg dL)
theorem eq_of_isTwistedDual_zero {K : Type} [Field K] [NumberField K] {n m : ℕ} {a : AutomorphicRepresentationsGL.Cusp K (Fin n)} {b : AutomorphicRepresentationsGL.Cusp K (Fin m)}
    (h : RankinSelbergTheory.Du a b.dual 0) : HEq a b ∧ n = m := by
  obtain ⟨rfl, e⟩ := h
  simp only [Complex.ofReal_zero, zero_mul, RankinSelbergTheory.GammaVerticalStrips.tw_zero] at e
  have : a = b := by rw [← a.dual_dual, ← b.dual_dual, e]
  exact ⟨heq_of_eq this, rfl⟩
open AutomorphicRepresentationsGL in
theorem rankinSelberg_pole_iff_iso (K : Type) [Field K] [NumberField K] (f g : Form K) (S : Finset (Pl K)) (a b : Fam K)
    (h : ∀ v ∉ S, Sat v f.φ (a v) ∧ Sat v g.φ (b v)) : ∃ (φ : ℂ → ℂ) (e : ℕ) (t : ℝ), Differentiable ℂ φ ∧ (∀ s : ℂ, 1 ≤ s.re → φ s ≠ 0) ∧
    e ≤ 1 ∧ Euler (fun v => inverseEulerFactor (hom a b v)) S 1 (fun s => φ s / (s - 1 - t * Complex.I) ^ e) ∧ (e = 1 ∧ t = 0 ↔ Iso a b) := by
  obtain ⟨⟨⟨n, π⟩, hn, u⟩, α, h1, e1⟩ := dnS K f S a fun v hv => (h v hv).1
  obtain ⟨⟨⟨m, ρ⟩, hm, u'⟩, β, h2, e2⟩ := dnS K g S b fun v hv => (h v hv).2
  replace hn : 0 < n := hn
  replace hm : 0 < m := hm
  obtain ⟨γ, h3, e3⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual h2
  obtain ⟨δ, h4, e4⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual h1
  have P := RankinSelbergTheory.Main.part K n m π ρ.dual S α γ hn hm u u'.dual h1 h3
  have ee : ∀ v ∉ S, ∀ x, inverseEulerFactor (hom a b v) x = RankinSelbergTheory.eul (α v) (γ v) x := fun v hv x => by
    rw [ArtinSatoTate.PoleOrder₂.eul_eq, e3 v hv, ← e1 v hv]
    simp only [inverseEulerFactor, hom, pairs, AutomorphicTensorProduct.tens, e2 v hv, ms, Multiset.map_map, Function.comp_def, div_eq_mul_inv, Pi.inv_apply]
  have fwd : RankinSelbergTheory.Du π ρ.dual 0 → Iso a b := fun hd => by
    obtain ⟨q, rfl⟩ := eq_of_isTwistedDual_zero hd
    obtain rfl := eq_of_heq q
    filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
    have hv' : v ∉ S := hv
    rw [e1 v hv', e2 v hv']
    exact RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (h1 v hv') (h2 v hv')
  have bwd : Iso a b → RankinSelbergTheory.Du π ρ.dual 0 := fun hi => by
    have fin := Filter.eventually_cofinite.1 hi
    have sub : S ⊆ S ∪ fin.toFinset := Finset.subset_union_left
    refine isTwistedDual_zero_of_eulerFactors_eq hn hm π ρ u u' (S ∪ fin.toFinset) α γ δ (RankinSelbergTheory.GammaVerticalStrips.sat_mono h1 sub) (RankinSelbergTheory.GammaVerticalStrips.sat_mono h3 sub) (RankinSelbergTheory.GammaVerticalStrips.sat_mono h4 sub) fun v hv x => ?_
    have hv1 : v ∉ S := fun z => hv (sub z)
    have hv2 : a v = b v := by
      by_contra z
      exact hv (Finset.mem_union_right _ (by simpa using z))
    have inv : ∀ {k : ℕ} (y : Fin k → ℂ), ms y⁻¹ = (ms y).map (·⁻¹) := fun y => by
      simp only [ms, Multiset.map_map, Function.comp_def, Pi.inv_apply]
    rw [ArtinSatoTate.PoleOrder₂.eul_eq, ArtinSatoTate.PoleOrder₂.eul_eq, e3 v hv1, e4 v hv1, inv, inv, ← e2 v hv1, ← e1 v hv1, hv2]
  by_cases h0 : RankinSelbergTheory.Du π ρ.dual 0
  · obtain ⟨φ, L, d, -, hL, nz, e⟩ := P.2 0 h0
    refine ⟨φ, 1, 0, d, nz, le_rfl, fun s hs => ?_, ⟨fun _ => fwd h0, fun _ => ⟨rfl, rfl⟩⟩⟩
    have ne : s - 1 - ((0 : ℝ) : ℂ) * Complex.I ≠ 0 := fun z => by
      have := congrArg Complex.re z
      simp at this; linarith
    have : φ s / (s - 1 - ((0 : ℝ) : ℂ) * Complex.I) ^ 1 = L s := by rw [e s hs]; field_simp
    simp only [this]
    convert hL s hs using 3 with v
    exact ee v.1 v.2 _
  · have no : ¬ Iso a b := fun z => h0 (bwd z)
    by_cases hD : ∃ t, RankinSelbergTheory.Du π ρ.dual t
    · obtain ⟨t, ht⟩ := hD
      obtain ⟨φ, L, d, -, hL, nz, e⟩ := P.2 t ht
      refine ⟨φ, 1, t, d, nz, le_rfl, fun s hs => ?_, ⟨fun z => absurd (z.2 ▸ ht) h0, fun z => absurd z no⟩⟩
      have ne : s - 1 - t * Complex.I ≠ 0 := fun z => by
        have := congrArg Complex.re z
        simp at this; linarith
      have : φ s / (s - 1 - t * Complex.I) ^ 1 = L s := by rw [e s hs]; field_simp
      simp only [this]
      convert hL s hs using 3 with v
      exact ee v.1 v.2 _
    · obtain ⟨L, d, -, hL, nz⟩ := P.1 fun t ht => hD ⟨t, ht⟩
      refine ⟨L, 0, 0, d, nz, zero_le_one, fun s hs => ?_, ⟨fun z => absurd z.1 (by simp), fun z => absurd z no⟩⟩
      simp only [pow_zero, div_one]
      convert hL s hs using 3 with v
      exact ee v.1 v.2 _
end TransferCuspidality.RankinSelbergPairPole
namespace TransferCuspidality
theorem rsf : RankinSelbergFacts := fun K _ _ f g S a b h => RankinSelbergPairPole.rankinSelberg_pole_iff_iso K f g S a b h
end TransferCuspidality
