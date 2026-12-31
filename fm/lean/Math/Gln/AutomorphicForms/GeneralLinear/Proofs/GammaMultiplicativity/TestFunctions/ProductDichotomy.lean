import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.UnipotentProduct

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.TestFunctionConstruction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.Proofs₂.TorusLaurentExpansion (uni_inv)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem archComponent_eq_one_of_near {S : Set (Pl k)} {M : (Ad k)ˣ} {y : G k m} (h : Near S 0 M y) : glInfiniteComponent y = 1 :=
  Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem star (hc : St_cmp) (hp : St_psi) (hm : St_mat) (hdom : AdelicIwasawaSplitting) {S' : Finset (Pl k)} (c : k) (M₀ M : (Ad k)ˣ) (κ₁ : G k (m + 1) → ℂ) (κ' : G k m → ℂ)
    (a : GL (Fin m) (EE k) → ℂ) (z₀ : ℂ)
    (hInv : ∀ y h, Uni y → κ₁ (up m.le_succ (y * h)) * κ' (y * h) = κ₁ (up m.le_succ h) * κ' h)
    (hk1 : ∀ g k₀ : G k m, glInfiniteComponent k₀ = 1 → (∀ u ∈ S', gv u k₀ = 1) → (∀ u, gv u k₀ ∈ KO u m) → κ₁ (up m.le_succ (g * k₀)) = κ₁ (up m.le_succ g))
    (hk2 : ∀ g k₀ : G k m, glInfiniteComponent k₀ = 1 → (∀ u ∈ S', gv u k₀ = 1) → (∀ u, gv u k₀ ∈ KO u m) → κ' (g * k₀) = κ' g)
    (hcut : ∀ (σ : GL (Fin m) (EE k)) (hS : G k m), IsTrivialOffPlaces S' hS →
      (κ₁ (up m.le_succ (jE σ * hS)) = 0 ∨ ∃ b η : G k m, Uni b ∧ IsTrivialOffPlaces S' b ∧ Near S' 0 M₀ η ∧ hS = b * η ∧
        κ₁ (up m.le_succ (jE σ * hS)) = psi (algebraMap k _ c * sup 0 b) * (a σ * z₀)) ∧
      (Near S' 0 M hS → Near S' 0 M₀ hS ∧ κ₁ (up m.le_succ (jE σ * hS)) = a σ * z₀))
    (hty : ∀ b g, Uni b → IsTrivialOffPlaces S' b → κ' (b * g) = psi (algebraMap k _ (-c) * sup 0 b) * κ' g)
    (hlv : ∀ η g, Near S' 0 M₀ η → κ' (g * η) = κ' g) :
    (∀ h, (∀ u ∉ S', NK u h) → κ₁ (up m.le_succ h) * κ' h = 0 ∨ (κ₁ (up m.le_succ h) * κ' h = a (glInfiniteComponent h) * z₀ * κ' (jE (glInfiniteComponent h)) ∧
      ∃ Y o, Uni Y ∧ Y * h = jE (glInfiniteComponent h) * o ∧ glInfiniteComponent o = 1 ∧ ∀ u, gv u o ∈ KO u m)) ∧
    ∀ ε' y, Near Set.univ ε' M y → κ₁ (up m.le_succ y) * κ' y = a (glInfiniteComponent y) * z₀ * κ' (jE (glInfiniteComponent y)) := by
  constructor
  · intro h hh
    obtain ⟨y, hS, k₀, hy, _, _, hOn, hk0, hkS, hkK, e⟩ := hdom k m S' h hh
    rw [← hInv y h hy, e, hk1 _ k₀ hk0 hkS hkK, hk2 _ k₀ hk0 hkS hkK]
    rcases (hcut (glInfiniteComponent h) hS hOn).1 with h0 | ⟨b, η, hb, hbO, hη, rfl, hv⟩
    · left; rw [h0, zero_mul]
    · right
      have cm := archEmbedding_mul_comm hc hbO.1 (glInfiniteComponent h)
      constructor
      · rw [hv, ← mul_assoc (jE (glInfiniteComponent h)) b η, cm, mul_assoc b, hty b _ hb hbO, hlv η _ hη]
        linear_combination (a (glInfiniteComponent h) * z₀ * κ' (jE (glInfiniteComponent h))) * psi_neg hp c (sup 0 b)
      · refine ⟨b⁻¹ * y, η * k₀, uni_mul hm (uni_inv hm hb) hy, ?_, by rw [map_mul, archComponent_eq_one_of_near hη, hk0, one_mul], fun u => ?_⟩
        · rw [mul_assoc, e, ← mul_assoc (jE (glInfiniteComponent h)), cm]; group
        · rw [map_mul]; exact mul_mem (hη.2.2 u).1 (hkK u)
  · intro ε' y hy
    have hd : ∀ u ∉ S', NK u y := fun u _ => ⟨1, ((hm _ m).z0 1).2.1.2 ((hm _ m).zs 0).1, by rw [one_mul]; exact (hy.2.2 u).1⟩
    obtain ⟨y', hS, k₀, hy', _, hyS, hOn, hk0, hkS, hkK, e⟩ := hdom k m S' y hd
    have hN : Near (S' : Set (Pl k)) 0 M hS := by
      refine ⟨by rw [hOn.1]; simp, hOn.2, fun u => ?_⟩
      by_cases hu : u ∈ S'
      · have := congrArg (gv u) e
        rw [map_mul, map_mul, map_mul, hyS u hu, ((hc k m).jE _).2 u, hkS u hu, one_mul, one_mul, mul_one] at this
        rw [← this]; exact hy.2.2 u
      · rw [hOn.2 u (by simpa using hu)]; exact ⟨one_mem _, fun a b => by simp⟩
    obtain ⟨h1, h2⟩ := (hcut (glInfiniteComponent y) hS hOn).2 hN
    rw [← hInv y' y hy', e, hk1 _ k₀ hk0 hkS hkK, hk2 _ k₀ hk0 hkS hkK, h2, hlv hS _ h1]

end GeneralLinearForms.Proofs₂.TestFunctionConstruction
