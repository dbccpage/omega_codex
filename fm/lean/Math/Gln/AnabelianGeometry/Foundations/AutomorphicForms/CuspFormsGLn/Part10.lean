import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.LFunctions.TwistAverages.Part01
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.DimensionBound
noncomputable section
open Classical ComplexConjugate
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ps)

private theorem exists_nonneg_norm_bound_lt (B : Multiset ℂ) (q : ℝ) (hq : 0 < q) (h : ∀ b ∈ B, ‖b‖ < q) :
    ∃ θ, 0 ≤ θ ∧ θ < q ∧ ∀ b ∈ B, ‖b‖ ≤ θ := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, hq, by simp⟩
  | cons b B ih =>
    obtain ⟨θ, h0, h1, h2⟩ := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    refine ⟨max θ ‖b‖, le_max_of_le_left h0, max_lt h1 (h b (Multiset.mem_cons_self _ _)), fun c hc => ?_⟩
    rcases Multiset.mem_cons.1 hc with rfl | hc
    exacts [le_max_right _ _, le_max_of_le_left (h2 c hc)]

private theorem norm_lt_of_powerSum_identity (hT : DoubleCosetMass.RootBoundOfPowerSumBound₂) (M E B C : Multiset ℂ) (q : ℝ) (hq : 0 < q) (d : ℕ) (hd : 1 ≤ d)
    (h : ∀ b ∈ B + C, ‖b‖ < q) (s : ∀ j, 1 ≤ j → d * ps M j + ps E (d * j) = ps C (d * j) - ps B (d * j))
    (x : ℂ) (hx : x ∈ M) : ‖x‖ < q ^ d := by
  obtain ⟨θ, h0, h1, h2⟩ := exists_nonneg_norm_bound_lt _ q hq h
  refine lt_of_le_of_lt (hT (d • M + E.map (· ^ d)) (C.card + B.card) (θ ^ d) (by positivity) (fun j hj => ?_) x
    (Multiset.mem_add.2 (Or.inl (Multiset.mem_nsmul.2 ⟨by omega, hx⟩)))) (pow_lt_pow_left₀ h1 h0 (by omega))
  have e : ps (d • M + E.map (· ^ d)) j = d * ps M j + ps E (d * j) := by
    simp [ps, Multiset.map_nsmul, Multiset.sum_nsmul, pow_mul]
  rw [e, s j hj, ← pow_mul, add_mul]
  refine (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
  · exact norm_powerSum_le_card_mul_pow C θ (fun b hb => h2 b (Multiset.mem_add.2 (Or.inr hb))) _
  · exact norm_powerSum_le_card_mul_pow B θ (fun b hb => h2 b (Multiset.mem_add.2 (Or.inl hb))) _

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om]

private theorem place_mem_valuationSubring_set_iff (S : Finset (P ka K)) (V : P ka K) : V.1 ∈ sS S ↔ V ∈ S :=
  ⟨fun ⟨_, hz, h⟩ => (Subtype.ext h : _ = V) ▸ hz, fun h => ⟨V, h, rfl⟩⟩

private theorem map_psm_eq_ps_map (io : Om →+* ℂ) (B : Multiset Om) (m : ℕ) : io (psm B m) = ps (B.map io) m := by
  simp [psm, ps, map_multiset_sum]

private theorem sn_eq_deg_mul_psm_add_sn_insert (S T : Finset (P ka K)) (n : ℕ) (A : Sat ka K Om) (V : P ka K) (hV : V ∈ T)
    (hT : ∀ V, V ∈ T ↔ V ∉ S ∧ V.deg ∣ n) :
    A.sn (sS S) n = V.deg * psm (A V) (n / V.deg) + A.sn (sS (insert V S)) n := by
  have h2 : ∀ W, W ∈ T.erase V ↔ W ∉ insert V S ∧ W.deg ∣ n := fun W => by
    simp [hT, and_assoc]
  simp only [Sat.sn, place_mem_valuationSubring_set_iff, ← hT, ← h2]
  rw [finsum_mem_finset_eq_sum, finsum_mem_finset_eq_sum, ← Finset.add_sum_erase T _ hV]

theorem jacquet_shalika_bound : R0 → RankinSelbergZerosPolesLocation → R3 → DoubleCosetMass.RootBoundOfPowerSumBound₂ → JacquetShalikaBound₄ := by
  intro h0 hO h3 hTU ka K Om _ _ _ _ gen K0 om ψ k fr sq S A hsq hS hA io V hV a ha
  obtain ⟨hfin, hF, hch, hal, hW, -⟩ := id fr
  obtain ⟨_, hpl⟩ := (FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds ka K hF).2.2
  have hd : 1 ≤ V.deg := FunctionFieldLFunctionRoots₂.one_le_place_deg hF V
  have hq : 0 < Nat.card ka := Nat.card_pos
  have hq' : (Nat.card ka : Om) ≠ 0 := by exact_mod_cast hq.ne'
  have mono : ∀ W : P ka K, W.1 ∉ sS (insert V S) → W.1 ∉ sS S := fun W h h' =>
    h ((place_mem_valuationSubring_set_iff _ _).2 (Finset.mem_insert_of_mem ((place_mem_valuationSubring_set_iff _ _).1 h')))
  have hA2 : Cusp k sq (sS (insert V S)) A := by
    obtain ⟨h1, φ, N, a1, a2, h⟩ := hA
    exact ⟨h1, φ, N, a1, a2, fun W hW => h W (mono W hW)⟩
  have hS2 := Finset.insert_nonempty V S
  obtain ⟨_, -, hE⟩ := (h0 ka K Om gen K0 om ψ k fr sq S A hsq hS hA).2
  obtain ⟨B, B', hB⟩ := h3 ka K Om gen K0 om ψ k fr sq S A hsq hS hA k A hA
  obtain ⟨C, C', hC⟩ := h3 ka K Om gen K0 om ψ k fr sq _ A hsq hS2 hA2 k A hA2
  have oB := (hO ka K Om gen K0 om ψ k fr sq S A hsq hS hA k A B B' io hA hB).1
  have oC := (hO ka K Om gen K0 om ψ k fr sq _ A hsq hS2 hA2 k A C C' io hA2 hC).1
  have hle : B' ≤ C' := (Multiset.le_iff_subset hB.2.1).2 fun b hb => by
    obtain ⟨c, rfl⟩ : ∃ c, b = sq ^ 2 * c := ⟨b / Nat.card ka, by rw [hsq, mul_div_cancel₀ _ hq']⟩
    exact (hC.2.2.2 c).2 fun W hW => (hB.2.2.2 c).1 hb W (mono W hW)
  obtain ⟨E, rfl⟩ := Multiset.le_iff_exists_add.1 hle
  obtain ⟨a', ha', e'⟩ : ∃ a' ∈ A V, io a'⁻¹ = conj (io a) :=
    Multiset.mem_map.1 ((hE V hV).2.2.2 io ▸ Multiset.mem_map_of_mem (fun a => conj (io a)) ha)
  have key := norm_lt_of_powerSum_identity hTU ((A.mul A.inv V).map io) (E.map io) (B.map io) (C.map io) (Nat.card ka)
    (by exact_mod_cast hq) V.deg hd
    (fun b hb => by
      simp only [Multiset.mem_add, Multiset.mem_map] at hb
      rcases hb with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      exacts [oB y hy, oC y hy])
    (fun j hj => by
      have h1 : 1 ≤ V.deg * j := Nat.mul_pos hd hj
      have hT : ∀ W, W ∈ ((V.deg * j).divisors.biUnion fun d => (hpl d).1.toFinset) \ S ↔
          W ∉ S ∧ W.deg ∣ V.deg * j := fun W => by
        generalize V.deg * j = n at h1
        have : n ≠ 0 := by omega
        simp [this, and_comm]
      have e := sn_eq_deg_mul_psm_add_sn_insert S _ _ (A.mul A.inv) V ((hT V).2 ⟨hV, Dvd.intro _ rfl⟩) hT
      have e2 : psm (B' + E) (V.deg * j) = psm B' (V.deg * j) + psm E (V.deg * j) := by simp [psm]
      rw [hB.1.2 _ h1, hC.1.2 _ h1, Nat.mul_div_cancel_left _ hd, e2] at e
      have e3 := congrArg io e
      simp only [map_add, map_sub, map_mul, map_natCast, map_psm_eq_ps_map] at e3
      linear_combination -e3)
    (io (a * a'⁻¹)) (Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨a, ha,
      Multiset.mem_map_of_mem (a * ·) (Multiset.mem_map_of_mem (·⁻¹) ha')⟩))
  have e4 : (Nat.card ka : ℝ) = ‖io sq‖ ^ 2 := by rw [← norm_pow, ← map_pow, hsq]; simp
  rw [map_mul, e', norm_mul, Complex.norm_conj, e4, ← pow_mul, mul_comm 2, pow_mul, ← pow_two] at key
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) key
end PadicSections.G.FunctionFieldLanglands.B2
