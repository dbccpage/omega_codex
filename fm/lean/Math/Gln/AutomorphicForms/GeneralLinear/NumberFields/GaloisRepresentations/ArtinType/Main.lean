import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArtinType.UnitaryParameter

open NumberField Filter RamanujanSelberg
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.Link
namespace Artin
open GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms

variable (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f)
include hC

theorem exists_match {f : Form ℚ} {S a τ l} (hf : Par f S a) (hl : HasInfinitesimalCharacter τ f.φ l) :
    ∃ μ, Half μ ∧ Match l μ ∧ ((∀ m ∈ μ, m = 0 ∨ m = 1) → Torsion a) := by
  have hfin : {v | ¬ ∀ z ∈ a v, ‖z‖ = 1}.Finite := (facts hC hf).unit
  obtain ⟨t, T, e, m, hm, he, ht, key⟩ := exists_twist (S := S ∪ hfin.toFinset) (fun v hv => hf v fun h => hv (Finset.mem_union_left _ h))
    (fun v hv => by_contra fun h => hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 h))) hl
  obtain ⟨μ, hμ, hc, tor⟩ := (facts hC ht).shifts
  refine ⟨μ, hμ, key μ hμ hc, fun h => ?_⟩
  obtain ⟨k, hk, h⟩ := tor h
  refine ⟨k * m, Nat.mul_pos hk hm, (T.eventually_cofinite_notMem.and h).mono fun v ⟨hv, h⟩ z hz => ?_⟩
  have := congrArg (· ^ m) (h _ (Multiset.mem_map_of_mem _ hz))
  simp only [mul_pow, one_pow] at this
  rwa [pow_right_comm (e v), he v hv, one_pow, mul_one, ← pow_mul] at this

theorem zeroCharacter : ZeroCharacter := fun f S a τ hf hl => by
  obtain ⟨μ, -, h, tor⟩ := exists_match hC hf hl
  exact ⟨(facts hC hf).artin (tor h.zero), tor h.zero⟩

theorem leastEigenvalue : LeastEigenvalue := fun n N χ l φ hφ hΔ => by
  obtain ⟨f, S, a, hn, hS, hf, hI, -, eul⟩ := s_ClassicalHecke_St_Cl1 n N χ l φ hφ
  have hl := (hI (algebraMap ℚ ℂ)).2
  obtain ⟨-, hN, cusp, inf⟩ := id hφ.2.1
  have l0 : l = Multiset.replicate (n + 1) 0 := by
    obtain ⟨μ, hμ, h, -⟩ := exists_match hC hf hl
    have js := (spherical_implies_maass_jacquet_shalika s_SphericalVectors_St_sph trivial _ N l φ hφ.2.1).1
    refine Multiset.eq_replicate.2 ⟨inf.1, eq_zero_of_sq (fun z hz => ?_) ?_⟩
    · obtain ⟨j, hj⟩ := h.half hμ z hz
      obtain ⟨h1, h2⟩ := abs_lt.1 (js z hz)
      have h1 : (-1 : ℤ) < j := by exact_mod_cast (by linarith : (-1 : ℝ) < j)
      have h2 : j < 1 := by exact_mod_cast (by linarith : (j : ℝ) < 1)
      rw [show j = 0 by omega, Int.cast_zero] at hj
      linarith
    · obtain ⟨g, hg⟩ := Function.ne_iff.1 cusp.ne
      have := mul_right_cancel₀ hg (((s_LaplaceEigenvalues_St_omI _ φ l inf).2 g).symm.trans (hΔ.2 g))
      unfold laplaceEigenvalue at this
      push_cast at this
      linear_combination -2 * this
  obtain ⟨k, hk, tor⟩ := (zeroCharacter hC f S a _ hf (by rw [show Multiset.replicate f.n (0 : ℂ) = l by rw [l0, hn]]; exact hl)).2
  obtain ⟨m, hm, hχ⟩ := dirichlet hN χ
  obtain ⟨g, hg⟩ := twists_and_conjugates_conjugation ℚ f
  obtain ⟨θ, hθ⟩ := every_place_dirichlet_statement ℚ N χ S hN fun v hv h => hv ((hS v).2 h)
  obtain ⟨e, -⟩ := rational_places_aux_one
  have : Infinite (Pl ℚ) := e.infinite_iff.1 inferInstance
  obtain ⟨v₀, hv₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨t, -, ht, -⟩ := s_ExactTransfers_St_twI ℚ g θ (hθ v₀ hv₀).1.symm
  have hβ : Par t S fun v => (a v).map fun z => χ (Ideal.absNorm v.asIdeal) * conj z := fun v hv => by
    have := ht v _ _ (hg v _ (hf v hv)) (hθ v hv)
    simpa only [Multiset.map_map, Function.comp_def, mul_comm] using this
  have tn : t.n = n + 1 := by rw [← (hβ v₀ hv₀).1, Multiset.card_map, (hf v₀ hv₀).1, hn]
  have tor' : Torsion fun v => (a v).map fun z => χ (Ideal.absNorm v.asIdeal) * conj z := by
    refine ⟨k * m, Nat.mul_pos hk hm, (tor.and (facts hC hβ).unit).mono fun v ⟨h1, h2⟩ w hw => ?_⟩
    have h0 := h2 w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hw
    rw [mul_pow, pow_mul', hχ _ fun h => by simp [h] at h0, pow_mul, ← map_pow, h1 z hz]
    simp
  refine ⟨l0, _, ⟨tn ▸ (facts hC hβ).artin tor', tor'⟩, fun p c hp hc => ?_⟩
  obtain ⟨v, -, hv, h⟩ := eul p c hp hc
  refine ⟨v, hv, ?_⟩
  rwa [show Ideal.absNorm v.asIdeal = p from Nat.cast_injective (R := ℝ) hv]

end Artin

theorem joinArtin_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : JoinArtin :=
  fun hI Q F hK hC hB => ⟨Artin.zeroCharacter ((H hI).2 Q F hK hC hB), Artin.leastEigenvalue ((H hI).2 Q F hK hC hB)⟩

end GeneralLinearForms.Link
