import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.InducedFunctions.ConjugatorSpan
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.FiniteSumBound
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.CommonExponent
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.TraceInverse
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.UltrametricEstimates

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem indFun_congr_decidablePred {G E : Type} [Group G] [Fintype G] [DecidableEq G] [Field E] (C : Subgroup G)
    (i1 i2 : DecidablePred (· ∈ C)) (η : C →* Eˣ) :
    @indFun G E _ _ _ _ C i1 η = @indFun G E _ _ _ _ C i2 η := by
  cases Subsingleton.elim i1 i2; rfl

theorem key_hecke_character_trivial_at_degree_one (hArt : ArtinInducedLFunctionRoots) (hLim : TraceClassFunctionApproximation) (hPw : UnitHasPowerNearOne) (l p : ℕ) [Fact l.Prime]
    (hp : p.Prime) (hlp : l ≠ p) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hFP : DivisorPlaceFiniteness ka K) (g : ℤ) (K0 : B.HDiv ka K)
    (om : (B.HPlace ka K → K) →ₗ[ka] ka) (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ)
    (hE : FunctionalEquationEnv g K0 om ψ pi) (E : Type) [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
    [TopologicalSpace E] [IsModuleTopology ℚ_[l] E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l)
    (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E) (s : HE.GK K →* (EllAdicAlgClosure l)ˣ)
    (hC : GaloisRepHypotheses p j W s) (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K)
    (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hx0 : x0 ∉ M) (hdeg : x0.deg = 1) (hH : IsHecke M ch)
    (hT : TrivAt x0 ch) (A : Multiset (PadicAlgCl l)) (hA1 : ∀ a ∈ A, ‖a‖ = 1)
    (hAt : ∀ n : ℕ, 1 ≤ n → tS pi (HeckeConductorPlaces M ch) (y0 j W s) ch n = -ps A n) (m : ℕ) (hm : 1 ≤ m)
    (k : ℕ) :
    ‖tS pi (HeckeConductorPlaces M ch) (y0 j W s) ch⁻¹ m -
        -ps (A.map fun a => (Nat.card ka : PadicAlgCl l) / a) m‖ ≤ ‖(l : PadicAlgCl l)‖ ^ k := by
  have hq : ‖(Nat.card ka : PadicAlgCl l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
  have hlk : 0 ≤ ‖(l : PadicAlgCl l)‖ ^ k := by positivity
  have hchf : ∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1 := hH.1
  have hchf' : ∃ n : ℕ, 0 < n ∧ ∀ x, ch⁻¹ x ^ n = 1 := by
    obtain ⟨n, hn, h⟩ := hH.1
    exact ⟨n, hn, fun x => by rw [MonoidHom.inv_apply, inv_pow, h, inv_one]⟩
  obtain ⟨N, hNn, hFt, hNo, hNi, hNl, φ, hφc, hφ⟩ := hLim l p hp hlp K E j W s hC k
  have hsp := span_holds (HE.GK K ⧸ N) (PadicAlgCl l) φ (fun a b => hφc a b)
  obtain ⟨n, c, gg, hsum⟩ := Submodule.mem_span_set'.mp hsp
  choose C hCc hCd η hη using fun i => (gg i).2
  have hφe : ∀ a, φ a = ∑ i, c i * indFun (C i) (η i) a := by
    intro a
    rw [← hsum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, hη i]
  have hB := fun i => hArt l p hp hlp ka K g K0 om ψ pi hE N hNo hNi hNl (C i) (hCc i) (η i)
    M x0 ch hx0 hdeg hH hT
  choose Bp Bm hBt hBn hBc hBr hBq using hB
  have hφZ : ∀ x : HE.GK K, φ (QuotientGroup.mk x) =
      ∑ i, c i * indFun (C i) (η i) (QuotientGroup.mk x) := fun x => hφe _
  set D : ℝ := 1 + ∑ i, ‖c i‖ with hD
  have hD0 : 0 ≤ ∑ i, ‖c i‖ := Finset.sum_nonneg fun i _ => norm_nonneg (c i)
  have hD1 : 1 ≤ D := by linarith
  have hci : ∀ i, ‖c i‖ ≤ D := fun i => by
    have := Finset.single_le_sum (fun i _ => norm_nonneg (c i)) (Finset.mem_univ i)
    linarith
  set δ : ℝ := ‖(l : PadicAlgCl l)‖ ^ k / D with hδ
  have hδ0 : 0 < δ := div_pos (pow_pos (PadicLogLimitConvergence.padicAlgCl_norm_prime_pos₃ l) k) (by linarith)
  have hδle : δ ≤ ‖(l : PadicAlgCl l)‖ ^ k := div_le_self hlk hD1
  have hDδ : D * δ = ‖(l : PadicAlgCl l)‖ ^ k := by rw [hδ]; field_simp
  have hU : ∀ b ∈ A + ∑ i, (Bp i + Bm i), ‖b‖ = 1 := by
    intro b hb
    rcases Multiset.mem_add.mp hb with h | h
    · exact hA1 b h
    · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.mp h; exact hBn i b hi
  obtain ⟨N', hmN', hN'⟩ := exists_gt_forall_norm_pow_sub_one_le hPw l _ hU δ hδ0 m
  have hn1 : 1 ≤ N' - m := by omega
  have hsm := finite_places_notMem_deg_dvd hFP (HeckeConductorPlaces M ch) m hm
  have hsn := finite_places_notMem_deg_dvd hFP (HeckeConductorPlaces M ch) (N' - m) hn1
  have hUA : ∀ b ∈ A, ‖b ^ N' - 1‖ ≤ δ := fun b hb => hN' b (Multiset.mem_add.mpr (Or.inl hb))
  have hUB : ∀ i, ∀ b ∈ Bp i + Bm i, ‖b ^ N' - 1‖ ≤ δ := fun i b hb =>
    hN' b (Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, hb⟩)))
  have hs2 := hC.2.2.2.1
  refine ultrametric_norm_sub_le_of_four_steps _
    (tS pi (HeckeConductorPlaces M ch) (fun x => ∑ i, c i * indFun (C i) (η i) (QuotientGroup.mk x⁻¹)) ch⁻¹ m)
    ((Nat.card ka : PadicAlgCl l) ^ m *
      tS pi (HeckeConductorPlaces M ch) (fun x => ∑ i, c i * indFun (C i) (η i) (QuotientGroup.mk x)) ch (N' - m))
    ((Nat.card ka : PadicAlgCl l) ^ m * tS pi (HeckeConductorPlaces M ch) (y0 j W s) ch (N' - m)) _ _ ?_ ?_ ?_ ?_
  · rw [tS_sub pi _ ch⁻¹ m hsm]
    refine norm_tS_le₂ pi _ ch⁻¹ hchf' m hsm _ _ hlk fun x => ?_
    have h1 := hφ x⁻¹
    rw [normalisedTrace_inv j W s hs2, hφZ] at h1
    exact h1
  · rw [tS_sum_mul pi _ ch⁻¹ m hsm c (fun i g => indFun (C i) (η i) (QuotientGroup.mk g⁻¹)),
      tS_sum_mul pi _ ch (N' - m) hsn c (fun i g => indFun (C i) (η i) (QuotientGroup.mk g)),
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine norm_fin_sum_le_of_forall_le _ _ hlk fun i => ?_
    have e1 : tS pi (HeckeConductorPlaces M ch) (fun g => indFun (C i) (η i) (QuotientGroup.mk g⁻¹)) ch⁻¹ m =
        ps ((Bm i).map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
          ps ((Bp i).map fun b => (Nat.card ka : PadicAlgCl l) / b) m := by
      convert (hBt i m hm).2
    have e2 : tS pi (HeckeConductorPlaces M ch) (fun g => indFun (C i) (η i) (QuotientGroup.mk g)) ch (N' - m) =
        ps (Bm i) (N' - m) - ps (Bp i) (N' - m) := by
      convert (hBt i (N' - m) hn1).1
    rw [e1, e2]
    have h1 := norm_powerSum_map_div_sub_mul_powerSum_le (Bm i) (fun b hb => hBn i b (Multiset.mem_add.mpr (Or.inr hb))) _ hq N' m
      hmN' δ hδ0.le (fun b hb => hUB i b (Multiset.mem_add.mpr (Or.inr hb)))
    have h2 := norm_powerSum_map_div_sub_mul_powerSum_le (Bp i) (fun b hb => hBn i b (Multiset.mem_add.mpr (Or.inl hb))) _ hq N' m
      hmN' δ hδ0.le (fun b hb => hUB i b (Multiset.mem_add.mpr (Or.inl hb)))
    have h3 := (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le h1 (by rw [norm_neg]; exact h2))
    rw [← sub_eq_add_neg] at h3
    calc _ = ‖c i‖ * ‖(ps ((Bm i).map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
            (Nat.card ka : PadicAlgCl l) ^ m * ps (Bm i) (N' - m)) -
          (ps ((Bp i).map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
            (Nat.card ka : PadicAlgCl l) ^ m * ps (Bp i) (N' - m))‖ := by
          rw [← norm_mul]; congr 1; ring
      _ ≤ D * δ := mul_le_mul (hci i) h3 (norm_nonneg _) (by linarith)
      _ = _ := hDδ
  · rw [← mul_sub, norm_mul, tS_sub pi _ ch (N' - m) hsn]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq)).trans
      (norm_tS_le₂ pi _ ch hchf _ hsn _ _ hlk fun x => ?_)
    rw [norm_sub_rev, ← hφZ]
    exact hφ x
  · rw [hAt _ hn1]
    have e : (Nat.card ka : PadicAlgCl l) ^ m * -ps A (N' - m) -
        -ps (A.map fun a => (Nat.card ka : PadicAlgCl l) / a) m =
        ps (A.map fun a => (Nat.card ka : PadicAlgCl l) / a) m -
          (Nat.card ka : PadicAlgCl l) ^ m * ps A (N' - m) := by ring
    rw [e]
    exact (norm_powerSum_map_div_sub_mul_powerSum_le A hA1 _ hq N' m hmN' δ hδ0.le hUA).trans hδle

end FunctionFieldLFunctionRoots
end G
end PadicSections
