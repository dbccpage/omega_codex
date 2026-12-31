import Gln.ArtinConjecture.GaloisFields.LFunctions.IsobaricSums.BoundedLogarithm
import Gln.Functoriality.SmallRank.Assembly.CuspForms.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TwistedRankinSelbergLog
variable {F : Type} [Field F] [NumberField F] {n m : ℕ}

theorem powerSum_eq_multiset_sum_map_pow (α : Fin n → ℂ) (r : ℕ) : ps α r = ((AutomorphicRepresentationsGL.ms α).map (· ^ r)).sum := by
  simp [ps, AutomorphicRepresentationsGL.ms, List.sum_ofFn]

theorem eulerFactor_congr_of_multiset_eq {k : ℕ} {α : Fin n → ℂ} {β : Fin m → ℂ} {β' : Fin k → ℂ} (h : AutomorphicRepresentationsGL.ms β = AutomorphicRepresentationsGL.ms β') (x : ℂ) :
    RankinSelbergTheory.eul α β x = RankinSelbergTheory.eul α β' x := by
  have e : ∀ {l : ℕ} (γ : Fin l → ℂ), ∀ i, ∏ j, (1 - α i * γ j * x) = ((AutomorphicRepresentationsGL.ms γ).map fun z => 1 - α i * z * x).prod :=
    fun γ i => by simp [AutomorphicRepresentationsGL.ms, List.prod_ofFn]
  simp only [RankinSelbergTheory.eul, e, h]

theorem model {N : ℕ} {φ : RamanujanSelberg.G F N → ℂ} (h0 : 0 < N) (hφ : RamanujanSelberg.IsCuspForm φ) {S : Finset (RamanujanSelberg.Pl F)}
    {a : RamanujanSelberg.Pl F → Multiset ℂ} (ha : ∀ v, v ∉ S → RamanujanSelberg.Sat v φ (a v)) :
    ∃ (n : ℕ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) (α γ : RamanujanSelberg.Pl F → Fin n → ℂ), 0 < n ∧ π.Unitary ∧ RankinSelbergTheory.Sat π S α ∧
      RankinSelbergTheory.Sat π.dual S γ ∧ ∀ v ∉ S, AutomorphicRepresentationsGL.ms (α v) = a v ∧ AutomorphicRepresentationsGL.ms (γ v) = (a v).map conj := by
  obtain ⟨⟨⟨n, π⟩, hn, hu⟩, -, hs, -⟩ := RamanujanSelberg.dnF F ⟨N, h0, φ, hφ⟩
  have key : ∀ v ∉ S, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ AutomorphicRepresentationsGL.ms α = a v := fun v hv => by
    obtain ⟨p, e⟩ := hs v _ (ha v hv)
    obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F n π v
    obtain ⟨α, hα⟩ := h1.1 p
    exact ⟨α, hα, (h2 α hα).symm.trans e⟩
  choose! α hα eα using key
  obtain ⟨γ, hγ, eγ⟩ := RankinSelbergTheory.HeckeEigenvalueBound.sat_dual (π := π) (S := S) (α := α) hα
  refine ⟨n, π, α, γ, hn, hu, hα, hγ, fun v hv => ⟨eα v hv, ?_⟩⟩
  rw [eγ v hv, ← RankinSelbergTheory.HeckeEigenvalueBound.sat_conj hu hα v hv, ← eα v hv]
  simp [AutomorphicRepresentationsGL.ms, Function.comp_def]

theorem part_reg (hP : RankinSelbergTheory.Part) {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {π' : AutomorphicRepresentationsGL.Cusp F (Fin m)} (hn : 0 < n) (hm : 0 < m)
    (hu : π.Unitary) (hu' : π'.Unitary) {S : Finset (RamanujanSelberg.Pl F)} {α : RamanujanSelberg.Pl F → Fin n → ℂ} {β : RamanujanSelberg.Pl F → Fin m → ℂ}
    (hα : RankinSelbergTheory.Sat π S α) (hβ : RankinSelbergTheory.Sat π' S β) (h0 : ¬ RankinSelbergTheory.Du π π' 0) :
    ∃ (L : ℂ → ℂ) (H : ℝ → ℂ), RankinSelbergTheory.IsPartialRankinSelbergL S α β L ∧ ContinuousOn H (Set.Icc 1 2) ∧ (∀ t ∈ Set.Icc (1 : ℝ) 2, H t ≠ 0) ∧
      ∀ t ∈ Set.Ioc (1 : ℝ) 2, L t = H t := by
  obtain ⟨p1, p2⟩ := hP F n m π π' S α β hn hm hu hu' hα hβ
  by_cases h : ∀ t, ¬ RankinSelbergTheory.Du π π' t
  · obtain ⟨L, hd, -, hL, hne⟩ := p1 h
    exact ⟨L, fun t => L t, hL, (hd.continuous.comp Complex.continuous_ofReal).continuousOn,
      fun t ht => hne _ (by simpa using ht.1), fun t _ => rfl⟩
  push Not at h
  obtain ⟨u, hu⟩ := h
  have u0 : u ≠ 0 := fun e => h0 (e ▸ hu)
  obtain ⟨f, L, hd, -, hL, hne, he⟩ := p2 u hu
  have den : ∀ t : ℝ, (t : ℂ) - 1 - u * I ≠ 0 := fun t e => u0 (by simpa using congrArg Complex.im e)
  refine ⟨L, fun t => f t / ((t : ℂ) - 1 - u * I), hL, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact ((hd.continuous.comp Complex.continuous_ofReal).div (by fun_prop) den).continuousOn
  · exact div_ne_zero (hne _ (by simpa using ht.1)) (den t)
  · show L t = f t / _
    rw [he t (by simpa using ht.1), mul_div_cancel_left₀ _ (den t)]

theorem bound_reg (hJ : RankinSelbergTheory.JacquetShalikaBound₂) (hP : RankinSelbergTheory.Part) {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {π' : AutomorphicRepresentationsGL.Cusp F (Fin m)} (hn : 0 < n) (hm : 0 < m)
    (hu : π.Unitary) (hu' : π'.Unitary) {S : Finset (RamanujanSelberg.Pl F)} {α : RamanujanSelberg.Pl F → Fin n → ℂ} {β : RamanujanSelberg.Pl F → Fin m → ℂ}
    (hα : RankinSelbergTheory.Sat π S α) (hβ : RankinSelbergTheory.Sat π' S β) (h0 : ¬ RankinSelbergTheory.Du π π' 0) :
    ∃ C : ℝ, ∀ t ∈ Set.Ioc (1 : ℝ) 2, ‖∑' x, T S α β t x‖ ≤ C := by
  have ga := good hJ hn hu hα
  have gb := good hJ hm hu' hβ
  obtain ⟨L, H, hL, hc, hne, he⟩ := part_reg hP hn hm hu hu' hα hβ h0
  exact log_bound ((cont_T ga gb).mono fun t ht => ht.1) hc hne
    fun t ht => (exp_eq_L ga gb hL ht.1).trans (he t ht)

theorem bound_pole (hJ : RankinSelbergTheory.JacquetShalikaBound₂) (hP : RankinSelbergTheory.Part) {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} (hn : 0 < n) (hm : 0 < m) {π' : AutomorphicRepresentationsGL.Cusp F (Fin m)}
    (hu : π.Unitary) (hu' : π'.Unitary) {S : Finset (RamanujanSelberg.Pl F)} {α γ : RamanujanSelberg.Pl F → Fin n → ℂ} {β : RamanujanSelberg.Pl F → Fin m → ℂ}
    (hα : RankinSelbergTheory.Sat π S α) (hγ : RankinSelbergTheory.Sat π.dual S γ) (hβ : RankinSelbergTheory.Sat π' S β) {D : Finset (RamanujanSelberg.Pl F)}
    (he : ∀ v ∉ S, v ∉ D → AutomorphicRepresentationsGL.ms (β v) = AutomorphicRepresentationsGL.ms (γ v)) :
    ∃ C : ℝ, ∀ t ∈ Set.Ioc (1 : ℝ) 2, ‖(∑' x, T S α β t x) - (Real.log (1 / (t - 1)) : ℂ)‖ ≤ C := by
  have ga := good hJ hn hu hα
  have gb := good hJ hm hu' hβ
  have gc := good hJ hn hu.dual hγ
  have hd : RankinSelbergTheory.Du π π.dual 0 := ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero]⟩
  obtain ⟨f, L, hf, -, hL, hne, hfe⟩ := (hP F n n π π.dual S α γ hn hn hu hu.dual hα hγ).2 0 hd
  let H : ℝ → ℂ := fun t => f t * ∏ v ∈ D, g S α β (t : ℂ) v / g S α γ (t : ℂ) v
  refine log_bound (H := H) ?_ ?_ ?_ fun t ht => ?_
  · refine ((cont_T ga gb).mono fun t ht => ht.1).sub (Complex.continuous_ofReal.comp_continuousOn ?_)
    refine ContinuousOn.log (continuousOn_const.div (by fun_prop) fun t ht => (sub_pos.2 ht.1).ne') fun t ht => ?_
    exact one_div_ne_zero (sub_pos.2 ht.1).ne'
  · exact (hf.continuous.comp Complex.continuous_ofReal).continuousOn.mul (continuousOn_finsetProd _ fun v _ =>
      (g_cont ga gb v).div (g_cont ga gc v) fun t ht => g_ne ga gc (by simpa using ht.1) v)
  · exact fun t ht => mul_ne_zero (hne _ (by simpa using ht.1)) (Finset.prod_ne_zero_iff.2 fun v _ =>
      div_ne_zero (g_ne ga gb (by simpa using ht.1) v) (g_ne ga gc (by simpa using ht.1) v))
  have s1 : 1 < (t : ℂ).re := by simpa using ht.1
  have hr : HasProd (fun v => g S α β (t : ℂ) v / g S α γ (t : ℂ) v) (∏ v ∈ D, g S α β (t : ℂ) v / g S α γ (t : ℂ) v) :=
    hasProd_prod_of_ne_finset_one fun v hv => by
      refine (div_eq_one_iff_eq (g_ne ga gc s1.le v)).2 ?_
      unfold g
      split_ifs with h
      · rfl
      rw [eulerFactor_congr_of_multiset_eq (he v h hv) ((SymplecticTransfer.qv v : ℂ) ^ (-(t : ℂ)))]
  have hp : HasProd (g S α β (t : ℂ)) (L t * ∏ v ∈ D, g S α β (t : ℂ) v / g S α γ (t : ℂ) v) :=
    ((hasProd_g hL s1).mul hr).congr_fun fun v => (mul_div_cancel₀ _ (g_ne ga gc s1.le v)).symm
  have ex : Complex.exp (Real.log (1 / (t - 1)) : ℂ) = 1 / ((t : ℂ) - 1) := by
    rw [← Complex.ofReal_exp, Real.exp_log (one_div_pos.2 (sub_pos.2 ht.1))]
    push_cast
    rfl
  rw [Complex.exp_sub, (exp_T ga gb ht.1).unique hp, ex, show H t = f t * _ from rfl, hfe _ s1]
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, one_div, div_inv_eq_mul]
  ring

theorem satakeParameters_eq_of_dual_zero {π : AutomorphicRepresentationsGL.Cusp F (Fin n)} {π' : AutomorphicRepresentationsGL.Cusp F (Fin m)} {S : Finset (RamanujanSelberg.Pl F)} {γ : RamanujanSelberg.Pl F → Fin n → ℂ}
    {β : RamanujanSelberg.Pl F → Fin m → ℂ} (hγ : RankinSelbergTheory.Sat π.dual S γ) (hβ : RankinSelbergTheory.Sat π' S β) (h : RankinSelbergTheory.Du π π' 0) :
    ∀ v ∉ S, AutomorphicRepresentationsGL.ms (β v) = AutomorphicRepresentationsGL.ms (γ v) := by
  obtain ⟨e, he⟩ := h
  subst e
  have he' : π' = π.dual := by simpa [AutomorphicRepresentationsGL.twAbs_zero] using he
  subst he'
  exact fun v hv => RankinSelbergTheory.GammaVerticalStrips.ms_eq_of_heckeM (hβ v hv) (hγ v hv)

theorem finite_bad (M : ℕ) (h : M ≠ 0) : {v : RamanujanSelberg.Pl F | (M : 𝓞 F) ∈ v.asIdeal}.Finite := by
  have : (Ideal.span {(M : 𝓞 F)}) ≠ 0 := by simpa using h
  refine (Ideal.finite_factors this).subset fun v hv => ?_
  simpa [Ideal.dvd_iff_le] using hv

end ArtinGaloisProofs.TwistedRankinSelbergLog
