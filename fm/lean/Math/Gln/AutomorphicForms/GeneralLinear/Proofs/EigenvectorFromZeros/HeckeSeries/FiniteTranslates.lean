import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HeckeSeries.MassBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.DoubleCoset

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckeFiniteTranslates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.TestVectorExistence
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (in_mul)

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def nu {Γ : Type} (s : Finset Γ) (c : ℂ) : Γ →₀ ℂ := ∑ x ∈ s, Finsupp.single x c

theorem nu_supp {Γ : Type} {s : Finset Γ} {c : ℂ} {x : Γ} (h : x ∈ (nu s c).support) : x ∈ s := by
  have h1 := Finsupp.support_finsetSum h
  rw [Finset.mem_biUnion] at h1
  obtain ⟨y, hy, h1⟩ := h1
  have : x = y := by simpa using Finsupp.support_single_subset h1
  exact this ▸ hy

theorem op_nu {Γ X : Type} [Group Γ] [Group X] (ρ : Γ →* X) (s : Finset Γ) (c : ℂ) (F : X → ℂ) (g : X) : op ρ (nu s c) F g = c * ∑ x ∈ s, F (g * ρ x) := by
  unfold nu; rw [op_finset_sum₂, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => op_single _ _ _ _ _

theorem one_in {u : Pl k} (a b : Fin m) : ‖(1 : Matrix (Fin m) (Fin m) (u.adicCompletion k)) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem main : AdelicBasicFactsHold → HeckeSumsFiniteRepresentatives → St_hpR := by
  intro kit hE k _ _ m u ϖ hϖ
  choose! s s' h1 h2 h3 using fun (i : ℕ) (hi : i < m) => hE k m u ϖ (i + 1) hϖ hi
  have hsum : ∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → G k (m + 1) → ℂ), (∀ i, F i ∈ {F | IsSmallerCompactInvariant u F}) → (fun g => ∑ i, c i * F i g) ∈ {F : G k (m + 1) → ℂ | IsSmallerCompactInvariant u F} :=
    fun n c F h κ hκ g => Finset.sum_congr rfl fun i _ => by rw [h i κ hκ g]
  set ρ : GL (Fin m) (u.adicCompletion k) →* G k (m + 1) := uh.comp (finitePlaceEmbedding u) with hρ
  set ν : ℕ → GL (Fin m) (u.adicCompletion k) →₀ ℂ := fun n => nu (s (n - 1)) (((√(q u) ^ (n + n * (m - n)) : ℝ) : ℂ)⁻¹) with hν
  obtain ⟨c', hc'⟩ : ∃ c' : ℕ → ℂ, ∀ i F g, ep' u ϖ i F g = c' i * hecke u (blockScalarDiagonal i ϖ) (fun h : G k m => F (g * uh h)) 1 := ⟨_, fun i F g => rfl⟩
  set ν' : ℕ → GL (Fin m) (u.adicCompletion k) →₀ ℂ := fun n => nu (s' (n - 1)) (c' n) with hν'
  set C : ℝ := max 1 (max (∑ i ∈ Finset.range m, mass (ν (i + 1))) (∑ i ∈ Finset.range m, mass (ν' (i + 1)))) with hC
  refine ⟨C, fun j => ?_⟩
  obtain ⟨μ, a1, a2, a3⟩ := gen ρ {F | IsSmallerCompactInvariant u F} (ep u ϖ) m ν (fun j x => Itv x⁻¹ ∧ ‖x.val.det‖ = q u ^ j)
    (fun i hi F hF => ⟨(h3 i hi F hF).1, by
      funext g
      rw [hν]; simp only [Nat.add_sub_cancel]
      rw [op_nu]; unfold ep; rw [((h3 i hi F hF).2.2 g).1]; rfl⟩) hsum
    ⟨by rw [inv_one]; exact one_in, by simp⟩
    (fun i j x y hx hy => ⟨by rw [_root_.mul_inv_rev]; exact in_mul kit.bas hy.1 hx.1, by rw [Units.val_mul, Matrix.det_mul, norm_mul, hx.2, hy.2, pow_add]⟩)
    (fun i hi x hx => h1 i hi x (by rw [hν] at hx; simp only [Nat.add_sub_cancel] at hx; exact nu_supp hx))
    C (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) j
  obtain ⟨μ', b1, b2, b3⟩ := gen ρ {F | IsSmallerCompactInvariant u F} (ep' u ϖ) m ν' (fun j x => Itv x ∧ ‖x.val.det‖ = (q u ^ j)⁻¹)
    (fun i hi F hF => ⟨(h3 i hi F hF).2.1, by
      funext g
      rw [hν']; simp only [Nat.add_sub_cancel]
      rw [op_nu, hc', ((h3 i hi F hF).2.2 g).2]; rfl⟩) hsum
    ⟨one_in, by simp⟩
    (fun i j x y hx hy => ⟨in_mul kit.bas hx.1 hy.1, by rw [Units.val_mul, Matrix.det_mul, norm_mul, hx.2, hy.2, pow_add, _root_.mul_inv]⟩)
    (fun i hi x hx => h2 i hi x (by rw [hν'] at hx; simp only [Nat.add_sub_cancel] at hx; exact nu_supp hx))
    C (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)) j
  exact ⟨μ, μ', a1, b1, a2, b2, fun F hF => ⟨(a3 F hF).1, (b3 F hF).1, fun g => ⟨congrFun (a3 F hF).2 g, congrFun (b3 F hF).2 g⟩⟩⟩

end GeneralLinearForms.Proofs₂.HeckeFiniteTranslates
