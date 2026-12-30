import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.NodesWithLocalConstants
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.SignOfPole
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.e_orth
open ArtinGalois.Pair ArtinGalois.Aut
variable {F : Type} [Field F] [NumberField F]

theorem sat_spec {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} (h : ∃ a, RamanujanSelberg.Sat v φ a) : RamanujanSelberg.Sat v φ (sat φ v) := by
  rw [sat, dif_pos h]
  exact h.choose_spec

theorem sat_none {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} (h : ¬ ∃ a, RamanujanSelberg.Sat v φ a) : sat φ v = 0 := by
  rw [sat, dif_neg h]

theorem q_eq (v : RamanujanSelberg.Pl F) : (SymplecticTransfer.qv v : ℝ) = RamanujanSelberg.q v := rfl

theorem model (f : RamanujanSelberg.Form F) : ∃ (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)), 0 < n ∧ π.Unitary ∧
    ∀ v, (∃ a, RamanujanSelberg.Sat v f.φ a) → ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ AutomorphicRepresentationsGL.ms α = sat f.φ v ∧ RamanujanSelberg.satR π v = sat f.φ v := by
  obtain ⟨⟨⟨n, π⟩, hn, hu⟩, -, hs, -⟩ := RamanujanSelberg.dnF F f
  refine ⟨n, π, hn, hu, fun v h => ?_⟩
  obtain ⟨p, e⟩ := hs v _ (sat_spec h)
  obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F n π v
  obtain ⟨α, hα⟩ := h1.1 p
  exact ⟨α, hα, (h2 α hα).symm.trans e, e⟩

theorem exists_satake_conj_form {f : RamanujanSelberg.Form F} {v : RamanujanSelberg.Pl F} (h : ∃ a, RamanujanSelberg.Sat v f.φ a) : ∃ a, RamanujanSelberg.Sat v (CyclicBaseChange.ConjugateCuspForm.cForm f).φ a :=
  h.elim fun _ ha => ⟨_, CyclicBaseChange.ConjugateCuspForm.sat_conj ha⟩

theorem satake_conj_form_eq_map_conj {f : RamanujanSelberg.Form F} {v : RamanujanSelberg.Pl F} (h : ∃ a, RamanujanSelberg.Sat v f.φ a) :
    sat (CyclicBaseChange.ConjugateCuspForm.cForm f).φ v = (sat f.φ v).map conj :=
  ArtinGaloisProofs.WeakTransferDataEquality.sat_unique (CyclicBaseChange.ConjugateCuspForm.cForm f).cusp.ne (sat_spec (exists_satake_conj_form h)) (CyclicBaseChange.ConjugateCuspForm.sat_conj (sat_spec h))

theorem power_sum_multiset_eq_sum_pow {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : ps (AutomorphicRepresentationsGL.ms α) m = ∑ i, α i ^ m := by
  simp [ps, AutomorphicRepresentationsGL.ms, List.sum_ofFn]

theorem ps_conj (a : Multiset ℂ) (m : ℕ) : ps (a.map conj) m = conj (ps a m) := by
  simp [ps, Multiset.map_map, map_multiset_sum, map_pow]

theorem ps_zero (m : ℕ) : ps (0 : Multiset ℂ) m = 0 := by
  simp [ps]

def bad (f : RamanujanSelberg.Form F) (h : Sph f.φ) : Finset (RamanujanSelberg.Pl F) := (Filter.eventually_cofinite.1 h).toFinset

theorem mem_bad {f : RamanujanSelberg.Form F} {h : Sph f.φ} {v : RamanujanSelberg.Pl F} : v ∈ bad f h ↔ ¬ ∃ a, RamanujanSelberg.Sat v f.φ a := by
  simp [bad]

theorem pair_data (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ) :
    ∃ (n m : ℕ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (π' : AutomorphicRepresentationsGL.Cusp F (Fin m)) (α : RamanujanSelberg.Pl F → Fin n → ℂ) (β : RamanujanSelberg.Pl F → Fin m → ℂ),
      0 < n ∧ 0 < m ∧ π.Unitary ∧ π'.Unitary ∧ RankinSelbergTheory.Sat π (bad f hf ∪ bad g hg) α ∧ RankinSelbergTheory.Sat π' (bad f hf ∪ bad g hg) β ∧
      (∀ v ∉ bad f hf ∪ bad g hg, ∀ k, cuspFormDatum f v k = ∑ i, α v i ^ k ∧ star (cuspFormDatum g v k) = ∑ j, β v j ^ k) ∧
      (∀ v ∈ bad f hf ∪ bad g hg, ∀ k, cuspFormDatum f v k * star (cuspFormDatum g v k) = 0) ∧
      (RankinSelbergTheory.Du π π' 0 ↔ Near f g) := by
  obtain ⟨n, π, hn, hu, hπ⟩ := model f
  obtain ⟨m, π', hm, hu', hπ'⟩ := model (CyclicBaseChange.ConjugateCuspForm.cForm g)
  set S := bad f hf ∪ bad g hg with hS
  have sf : ∀ v ∉ S, ∃ a, RamanujanSelberg.Sat v f.φ a := fun v hv => by
    simp only [hS, Finset.mem_union, mem_bad, not_or, not_not] at hv
    exact hv.1
  have sg : ∀ v ∉ S, ∃ a, RamanujanSelberg.Sat v g.φ a := fun v hv => by
    simp only [hS, Finset.mem_union, mem_bad, not_or, not_not] at hv
    exact hv.2
  choose! α hα eα rα using fun v (hv : v ∉ S) => hπ v (sf v hv)
  choose! β hβ eβ rβ using fun v (hv : v ∉ S) => hπ' v (exists_satake_conj_form (sg v hv))
  refine ⟨n, m, π, π', α, β, hn, hm, hu, hu', hα, hβ, fun v hv k => ⟨?_, ?_⟩, fun v hv k => ?_, ?_⟩
  · rw [cuspFormDatum, ← eα v hv, power_sum_multiset_eq_sum_pow]
  · rw [← power_sum_multiset_eq_sum_pow, eβ v hv, satake_conj_form_eq_map_conj (sg v hv), ps_conj]
    rfl
  · simp only [hS, Finset.mem_union, mem_bad] at hv
    rcases hv with h | h <;> simp [cuspFormDatum, sat_none h, ps_zero]
  have inv : ∀ v ∉ S, (sat f.φ v).map conj = (sat f.φ v).map (·⁻¹) := fun v hv => by
    have e := RankinSelbergTheory.HeckeEigenvalueBound.sat_conj hu hα v hv
    rw [← eα v hv]
    simpa [AutomorphicRepresentationsGL.ms, Multiset.map_map, Function.comp_def] using e
  have ev : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
  have ci : Function.Injective (starRingEnd ℂ) := (starRingEnd ℂ).injective
  have key : (∀ᶠ v in cofinite, RamanujanSelberg.satR π' v = (RamanujanSelberg.satR π v).map fun z =>
      ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (((0 : ℝ) : ℂ) * I) / z) ↔ ∀ᶠ v in cofinite, sat g.φ v = sat f.φ v := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · filter_upwards [h, ev] with v h hv
      refine Multiset.map_injective ci ?_
      rw [rβ v hv, rα v hv, satake_conj_form_eq_map_conj (sg v hv)] at h
      rw [h, inv v hv]
      simp
    · filter_upwards [h, ev] with v h hv
      rw [rβ v hv, rα v hv, satake_conj_form_eq_map_conj (sg v hv), h, inv v hv]
      simp
  have nz : ∀ v ∉ S, (0 : ℂ) ∉ sat f.φ v ∧ (0 : ℂ) ∉ sat g.φ v := fun v hv => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← eα v hv] at h
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
      exact RankinSelbergTheory.hecke_ne (hα v hv) i hi
    · have h' : (0 : ℂ) ∈ AutomorphicRepresentationsGL.ms (β v) := by
        rw [eβ v hv, satake_conj_form_eq_map_conj (sg v hv)]
        exact Multiset.mem_map.2 ⟨0, h, map_zero _⟩
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h'
      exact RankinSelbergTheory.hecke_ne (hβ v hv) i hi
  have near : Near f g ↔ ∀ᶠ v in cofinite, sat g.φ v = sat f.φ v := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : ∀ᶠ v in cofinite, ∀ k, 0 < k → cuspFormDatum f v k = cuspFormDatum g v k := h
      filter_upwards [h', ev] with v h hv
      exact (ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (nz v hv).1 (nz v hv).2 h).symm
    · show ∀ᶠ v in cofinite, ∀ k, 0 < k → cuspFormDatum f v k = cuspFormDatum g v k
      filter_upwards [h] with v h k _
      simp [cuspFormDatum, h]
  have : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  constructor
  · rintro ⟨rfl, e⟩
    exact near.2 (key.1 ((CompletedLFunctionTheory.MatchedContragredients.twist_eq_dual_iff_satake π π' hn 0).1 e))
  · intro h
    have hnm : n = m := by
      obtain ⟨v, h1, h2⟩ := ((near.1 h).and ev).exists
      have a := congrArg Multiset.card (eα v h2)
      have b := congrArg Multiset.card (eβ v h2)
      simp [AutomorphicRepresentationsGL.ms, satake_conj_form_eq_map_conj (sg v h2), h1] at a b
      omega
    subst hnm
    exact ⟨rfl, (CompletedLFunctionTheory.MatchedContragredients.twist_eq_dual_iff_satake π π' hn 0).2 (key.2 (near.1 h))⟩

theorem conv (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : Conv (cuspFormDatum f) := by
  intro x hx
  obtain ⟨n, π, hn, hu, hπ⟩ := model f
  have sf : ∀ v ∉ bad f hf, ∃ a, RamanujanSelberg.Sat v f.φ a := fun v hv => not_not.1 fun h => hv (mem_bad.2 h)
  choose! α hα eα rα using fun v (hv : v ∉ bad f hf) => hπ v (sf v hv)
  have hs := (RankinSelbergTheory.Main.js F n π _ α hn hu hα).2 (1 + x) (by linarith)
  have inj : Function.Injective fun p : {v // v ∉ bad f hf} × ℕ => ((p.1.1, p.2) : RamanujanSelberg.Pl F × ℕ) := by
    rintro ⟨⟨a, _⟩, b⟩ ⟨⟨c, _⟩, d⟩ h
    simpa using h
  refine (inj.summable_iff ?_).1 (hs.congr fun p => ?_)
  · rintro ⟨v, k⟩ hv
    have hb : v ∈ bad f hf := by
      by_contra hb
      exact hv ⟨(⟨v, hb⟩, k), rfl⟩
    simp [term, cuspFormDatum, sat_none (mem_bad.1 hb), ps_zero]
  · obtain ⟨⟨v, hv⟩, k⟩ := p
    have q0 : (0 : ℝ) < RamanujanSelberg.q v := ArtinGaloisProofs.WeakTransferDataEquality.q_pos v
    have e : cuspFormDatum f v (k + 1) = ∑ i, α v i ^ (k + 1) := by rw [cuspFormDatum, ← eα v hv, power_sum_multiset_eq_sum_pow]
    simp only [Function.comp_apply, term, norm_div, norm_mul, norm_star, e]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, q_eq v, Real.rpow_neg q0.le]
    have a : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
      simp
    have b : (((k : ℂ) + 1) * (1 + (x : ℂ))).re = ((k : ℝ) + 1) * (1 + x) := by simp
    rw [a, b]
    field_simp

end ArtinGaloisProofs.e_orth
