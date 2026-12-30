import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.Lemmas

open Complex MeasureTheory
open QuaternionForms QuaternionForms.Ram QuaternionForms.Local QuaternionForms.Local.Fields
open Automorphic (IsChar)

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.Converse.Prime
namespace X
variable {p : Nat.Primes} {d : ℕ} {F G : LG p → ℂ} {β : Multiset ℂ}

theorem mul_triv {H : Type} [Group H] [TopologicalSpace H] {f : H → ℂ} (h : IsChar d f) {x : H} (e : f x = d) (g : H) : f (g * x) = f g := by
  obtain ⟨ρ, -, eρ⟩ := Automorphic.isChar_iff.1 h
  rw [← eρ, ← eρ, map_mul, GeneralLinearForms.Link.Artin.eq_one_of_trace (ρ x) ((eρ x).trans e), mul_one]

theorem full (h : IsChar d F) (e : ∫ τ, F (τ, 1) ∂prob (WeilGroup.inertia p) = d) {σ} (m : σ ∈ WeilGroup.inertia p) : F (σ, 1) = d := by
  have c := h.continuous
  have i : Integrable (fun τ => F (τ, 1)) (prob (WeilGroup.inertia p)) := integrable_prob Fields.isCompact_inertia (by fun_prop)
  have i' : Integrable (fun τ => (F (τ, 1)).re) (prob (WeilGroup.inertia p)) := i.re
  have z : ∫ τ, (d : ℝ) - (F (τ, 1)).re ∂prob (WeilGroup.inertia p) = 0 := by
    rw [integral_sub (integrable_const _) i', show ∫ τ, (F (τ, 1)).re ∂_ = re _ from integral_re i, e]; simp
  rw [integral_eq_zero_iff_of_nonneg (fun τ => sub_nonneg.2 ((re_le_norm _).trans (h.norm_le _))) ((integrable_const _).sub i.re)] at z
  rw [← e, ← integral_prob_mul_left Fields.isCompact_inertia m, integral_congr_ae (g := fun _ => F (σ, 1)) (z.mono fun τ t => ?_)]
  · simp
  have t : (F (τ, 1)).re = d := (sub_eq_zero.1 t).symm
  have := mul_triv h (x := (τ, 1)) (Complex.ext t ?_) (σ, 1)
  · simpa using this
  have n := pow_le_pow_left₀ (norm_nonneg _) (h.norm_le (τ, 1)) 2
  rw [Complex.sq_norm, normSq_apply, t] at n
  simpa using mul_self_eq_zero.1 ((by nlinarith : (F (τ, 1)).im * (F (τ, 1)).im ≤ 0).antisymm (mul_self_nonneg _))

theorem swan_eq_mul_of_inertia (c : ℝ) (h : ∀ τ ∈ WeilGroup.inertia p, F (τ, 1) = c * G (τ, 1)) : swanIntegral (WeilGroup.inertia p) F = c * swanIntegral (WeilGroup.inertia p) G := by
  rw [swanIntegral, swanIntegral, ← integral_const_mul]
  congr; ext s
  rw [codim, codim, integral_congr_ae ((ae_prob ((inertial_top (p := p)).filtration.compact s)).mono fun τ m => h τ (up_le m)), integral_const_mul, show F 1 = c * G 1 from h 1 (one_mem _),
    ← mul_sub, re_ofReal_mul]

theorem swan_one_eq_zero : swanIntegral (WeilGroup.inertia p) 1 = 0 := by simp [swanIntegral, codim]

theorem swan_nonneg (h : IsChar d F) : 0 ≤ swanIntegral (WeilGroup.inertia p) F := integral_nonneg (s_codim p _ d _ inertial_top
  (h.comp ((MonoidHom.inl _ _).comp (Subgroup.subtype _)) (continuous_subtype_val.prodMk continuous_const))).1

theorem mean_mul {g : LG p} {x : ℂ} (h : ∀ τ ∈ WeilGroup.inertia p, G (g * (τ, 1)) = x) : mean (G * F) g = x * mean F g := by
  simp only [Local.mean, average, ← integral_const_mul]
  congr; ext τ
  rw [Pi.mul_apply, h τ τ.2]

theorem mean_const {g : LG p} {x : ℂ} (h : ∀ τ ∈ WeilGroup.inertia p, G (g * (τ, 1)) = x) : mean G g = x := by
  simpa [Local.mean] using mean_mul (F := 1) h

theorem Semi.coset (h : Semi F β) (g : LG p) {n : ℕ} (e : WeilGroup.deg g.1 = n) : ∀ τ ∈ WeilGroup.inertia p, F (g * (τ, 1)) = F g := fun τ m => by
  rw [h.2 g n e, h.2 _ n (by simp [deg_mul, e, Fields.mem_inertia.1 m])]; simp

theorem means_unique {β'} (h : IsChar d F) (a : Means F β) (b : Means F β') : β' = β := (s_mass s_codim p d F β h a).1 β' b

end X
open X

theorem s_semi : St_semi := fun p d F β hF => by
  refine ⟨⟨fun h => ⟨⟨h.1, fun g k e => (mean_const (Semi.coset h g e)).trans (h.2 g k e)⟩, (h.2 1 0 rfl).symm.trans hF.map_one⟩, fun ⟨h, e⟩ => ⟨h.1, fun g n k => ?_⟩⟩, fun h => ?_⟩
  · have t := mean_const fun τ m => mul_triv hF (full hF ((Mass.zero hF h 1).trans e) m) g
    rcases n with _ | n
    · rw [← t, Mass.mean_eq hF.continuous, ← Mass.zero hF h, ← integral_prob_mul_left Fields.isCompact_inertia (Fields.mem_inertia.2 k) fun τ => F (τ, g.2)]
      congr; ext τ; congr 1; ext <;> simp
    · exact t.symm.trans (h.2 g n.succPNat k)
  · rw [swan_eq_mul_of_inertia (G := 1) d fun τ m => by simpa [hF.map_one] using Semi.coset h 1 (n := 0) rfl τ m, swan_one_eq_zero, mul_zero]

end GeneralLinearForms.ClassicalNewforms
