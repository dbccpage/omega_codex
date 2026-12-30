import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergPairing.PowerSums
import Gln.ArtinConjecture.GaloisFields.NumberFields.Places.NormCount
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.i0
open ArtinGalois.Pair ArtinGalois.Aut
variable {F : Type} [Field F] [NumberField F]

theorem sat_spec {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} (h : ∃ a, RamanujanSelberg.Sat v φ a) : RamanujanSelberg.Sat v φ (sat φ v) := by
  rw [sat, dif_pos h]
  exact h.choose_spec

theorem sat_none {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} {v : RamanujanSelberg.Pl F} (h : ¬ ∃ a, RamanujanSelberg.Sat v φ a) : sat φ v = 0 := by
  rw [sat, dif_neg h]

theorem q_eq (v : RamanujanSelberg.Pl F) : (SymplecticTransfer.qv v : ℝ) = RamanujanSelberg.q v := rfl

theorem q_pos (v : RamanujanSelberg.Pl F) : (0 : ℝ) < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  have := ArtinGaloisProofs.PlaceNormCount.two_le_absNorm v
  exact_mod_cast (by omega : 0 < Ideal.absNorm v.asIdeal)

theorem model (f : RamanujanSelberg.Form F) : ∃ (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)), 0 < n ∧ π.Unitary ∧
    ∀ v, (∃ a, RamanujanSelberg.Sat v f.φ a) → ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ AutomorphicRepresentationsGL.ms α = sat f.φ v ∧ RamanujanSelberg.satR π v = sat f.φ v := by
  obtain ⟨⟨⟨n, π⟩, hn, hu⟩, -, hs, -⟩ := RamanujanSelberg.dnF F f
  refine ⟨n, π, hn, hu, fun v h => ?_⟩
  obtain ⟨p, e⟩ := hs v _ (sat_spec h)
  obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F n π v
  obtain ⟨α, hα⟩ := h1.1 p
  exact ⟨α, hα, (h2 α hα).symm.trans e, e⟩

theorem powerSum_eq_sum_pow {n : ℕ} (α : Fin n → ℂ) (m : ℕ) : ps (AutomorphicRepresentationsGL.ms α) m = ∑ i, α i ^ m := by
  simp [ps, AutomorphicRepresentationsGL.ms, List.sum_ofFn]

theorem ps_zero (m : ℕ) : ps (0 : Multiset ℂ) m = 0 := by
  simp [ps]

def bad (f : RamanujanSelberg.Form F) (h : Sph f.φ) : Finset (RamanujanSelberg.Pl F) := (Filter.eventually_cofinite.1 h).toFinset

theorem mem_bad {f : RamanujanSelberg.Form F} {h : Sph f.φ} {v : RamanujanSelberg.Pl F} : v ∈ bad f h ↔ ¬ ∃ a, RamanujanSelberg.Sat v f.φ a := by
  simp [bad]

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
    have q0 : (0 : ℝ) < RamanujanSelberg.q v := q_pos v
    have e : cuspFormDatum f v (k + 1) = ∑ i, α v i ^ (k + 1) := by rw [cuspFormDatum, ← eα v hv, powerSum_eq_sum_pow]
    simp only [Function.comp_apply, term, norm_div, norm_mul, norm_star, e]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, q_eq v, Real.rpow_neg q0.le]
    have a : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
      simp
    have b : (((k : ℂ) + 1) * (1 + (x : ℂ))).re = ((k : ℝ) + 1) * (1 + x) := by simp
    rw [a, b]
    field_simp

end ArtinGaloisProofs.i0
