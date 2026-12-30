import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Defs
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section DiscExpansionsAtInfinity
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
structure IsDiscExpansion (M : GaussModel b F) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (wj : M.SpecialFibrePlace) (tj : F) (E : F → ℤ → ℂ_[l]) : Prop where
  ad : ∀ x y, E (x + y) = E x + E y
  one : E 1 = Pi.single 0 1
  mu : ∀ x y n, HasSum (fun i => E x i * E y (n - i)) (E (x * y) n)
  bd : ∀ x, (∃ B : ℝ, ∀ i, ‖E x i‖ ≤ B) ∧ Tendsto (E x) atBot (nhds 0)
  ta : E tj = Pi.single 1 1
  cs : ∀ c, E (algebraMap Ω F c) = fun i => if i = 0 then b.j c else 0
  fd : ∀ a, ∃ k' : FinitePadicSubfield l, ∀ n, E a n ∈ k'.1
  ga : ∀ a σ, IsIsometryFixingField k σ → ∀ n, E ((τ σ).σ a) n = σ (E a n)
  se : ∀ a, (∀ P, M.PlaceReducesTo₂ P wj → a ∈ P.1) → ∃ c : ℕ → Ω, (∀ n : ℕ, b.j (c n) = E a (n : ℤ)) ∧
    ∀ N : ℕ, ∃ a' : F, (∀ P, M.PlaceReducesTo₂ P wj → a' ∈ P.1) ∧ a - ∑ n ∈ Finset.range N, algebraMap Ω F (c n) * tj ^ n = tj ^ N * a'
  nm : ∀ a, (a ∈ M.V wj.1 ↔ ∀ n, ‖E a n‖ ≤ 1) ∧ ((∀ P, M.PlaceReducesTo₂ P wj → a ∈ P.1) ↔ ∀ n < (0 : ℤ), E a n = 0) ∧
    (a ∈ M.V wj.1 → ∀ c : b.O, Val wj.2 (M.red _ a) (b.r c) ↔ ‖E a 0 - b.j c‖ < 1 ∧ ∀ n < (0 : ℤ), ‖E a n‖ < 1)
end DiscExpansionsAtInfinity
def DiscsAtInfinityExist : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ,
  Ac b.j k τ → (∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w) → ∃ k₀ : FinitePadicSubfield l, ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 → M.IsRationalAction k' τ ∧
    ∃ (r : ℕ) (w : Fin (r + 1) → M.SpecialFibrePlace) (ta : Fin (r + 1) → F), Function.Injective w ∧ (∀ w' : M.SpecialFibrePlace, M.red w'.1 M.t ∉ w'.2.1 ↔ ∃ j, w j = w') ∧
      ∀ j, M.Gd (w j) ∧ ta j ∈ IntegralOverChart b M.t⁻¹ ∧ IsUnif (w j).2 (M.red _ (ta j)) ∧
        ∀ σ, IsIsometryFixingField k' σ → (τ σ).σ (ta j) = ta j ∧ ∀ a, (M.red (w j).1 ((τ σ).σ a) ∈ (w j).2.1 ↔ M.red (w j).1 a ∈ (w j).2.1)
def DiscExpansionExists : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (M : GaussModel b F) (k : FinitePadicSubfield l) τ
  (wj : M.SpecialFibrePlace) (tj : F), M.IsRationalAction k τ → M.Gd wj → M.red wj.1 M.t ∉ wj.2.1 → tj ∈ IntegralOverChart b M.t⁻¹ → IsUnif wj.2 (M.red _ tj) →
    (∀ σ, IsIsometryFixingField k σ → (τ σ).σ tj = tj ∧ ∀ a, (M.red wj.1 ((τ σ).σ a) ∈ wj.2.1 ↔ M.red wj.1 a ∈ wj.2.1)) → ∃ E, IsDiscExpansion M k τ wj tj E
namespace DiscExpansionsAtInfinity
private def sup {l : ℕ} [Fact l.Prime] (a c : FinitePadicSubfield l) : FinitePadicSubfield l :=
  ⟨a.1 ⊔ c.1, by have := a.2; have := c.2; infer_instance⟩
private lemma ub {l : ℕ} [Fact l.Prime] : ∀ (m : ℕ) (f : Fin m → FinitePadicSubfield l), ∃ K : FinitePadicSubfield l, ∀ j, (f j).1 ≤ K.1
  | 0, _ => ⟨⟨⊥, inferInstance⟩, fun j => j.elim0⟩
  | m + 1, f => by
    obtain ⟨K, hK⟩ := ub m (fun j => f j.succ)
    refine ⟨sup K (f 0), fun j => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · exact le_sup_right
    · exact (hK i).trans le_sup_left
private lemma coinj {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) {x y : K}
    (h : L.co x = L.co y) : x = y := by
  have h0 : ‖x - y‖ ≤ 0 := (L.nr (x - y) 0 le_rfl).2 (fun j i => by simp [map_sub, h])
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
end DiscExpansionsAtInfinity
theorem existsDiscExpansion_isAwayFromConstantTerms : DiscsAtInfinityExist → DiscExpansionExists → ExistsDiscExpansion := by
  intro hP hD l _ Ω κ F _ _ _ _ b M k τ hA hG
  obtain ⟨k₀, h0⟩ := hP l Ω κ F b M k τ hA hG
  refine ⟨k₀, fun k' hk => ?_⟩
  obtain ⟨hRa, r, w, ta, hw, hen, hj⟩ := h0 k' hk
  have hE : ∀ j, ∃ E, IsDiscExpansion M k' τ (w j) (ta j) E := fun j =>
    hD l Ω κ F b M k' τ (w j) (ta j) hRa (hj j).1 ((hen (w j)).2 ⟨j, rfl⟩) (hj j).2.1 (hj j).2.2.1 (hj j).2.2.2
  choose E hE using hE
  have key : ∀ {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K) (a : F), L.co (L.of fun j => E j a) = fun j => E j a := by
    intro K _ L a
    choose B hB using fun j => ((hE j).bd a).1
    have hx : ∃ x, L.co x = fun j => E j a := (L.rg _).2 ⟨⟨∑ j, |B j|, fun j i => (hB j i).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)))⟩, fun j => ((hE j).bd a).2⟩
    unfold Lr.of
    exact epsilon_spec hx
  refine ⟨r, ⟨⟨w, ta, fun a j => E j a, ⟨hRa, hw, hen, fun j => ⟨(hj j).1, (hj j).2.1, (hj j).2.2.1, (hE j).ta⟩⟩, ?_,
    fun j a ha => (hE j).se a ha, ⟨fun c => funext fun j => (hE j).cs c, fun a => ⟨?_, fun σ hσ j n => (hE j).ga a σ hσ n,
      fun j => (hE j).nm a⟩⟩⟩⟩⟩
  · intro K _ L
    refine ⟨{ toFun := fun a => L.of fun j => E j a, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun a => key L a⟩
    · apply DiscExpansionsAtInfinity.coinj L
      rw [key, ← map_one L.c]
      funext j i
      simp only [L.cs, (hE j).one, Pi.single_apply]
    · intro x y
      apply DiscExpansionsAtInfinity.coinj L
      funext j n
      rw [key L (x * y)]
      have h := L.mu (L.of fun j => E j x) (L.of fun j => E j y) j n
      rw [key L x, key L y] at h
      exact ((hE j).mu x y n).unique h
    · apply DiscExpansionsAtInfinity.coinj L
      rw [key, map_zero]
      funext j i
      have h := (hE j).ad 0 0
      rw [add_zero] at h
      have h' : E j 0 = 0 := by
        have h2 := congrArg (· - E j 0) h
        simpa using h2.symm
      show E j 0 i = 0
      rw [h']
      rfl
    · intro x y
      apply DiscExpansionsAtInfinity.coinj L
      rw [key, map_add, key, key]
      funext j i
      simp [(hE j).ad]
  · choose K' hK' using fun j => (hE j).fd a
    obtain ⟨K, hK⟩ := DiscExpansionsAtInfinity.ub (r + 1) K'
    exact ⟨K, fun j n => hK j (hK' j n)⟩
end PadicSections.G.LocalCurveModels
