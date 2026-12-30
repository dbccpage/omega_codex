import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre

set_option autoImplicit false

open PadicHodge Filter Topology
open ArtinSoluble.P.DeRhamPeriods₂

noncomputable section
namespace ArtinAllFieldsProofs.LatticeModification

variable {p : ℕ} [Fact p.Prime]

theorem bdd {x : BdR p} (h : x ∈ Fil p 0) (κ : ℕ) :
    ∃ γ : ℕ, ∃ r : Ainf p, (p : BdR p) ^ γ * x - ai r ∈ Fil p κ := by
  obtain ⟨Ω, y, rfl, -⟩ := h
  obtain ⟨c, r, d, e⟩ := PadicHodge.G.D_bdd y κ
  refine ⟨c, r, ?_⟩
  have he := congrArg (W.dD p) e
  rw [map_add, map_mul, map_pow, map_natCast] at he
  rw [tt_zero, one_mul, he, show ai r = W.dD p (aD p r) from rfl, add_sub_cancel_left]
  exact fil_of_dvd (dvd_mul_right _ _)

theorem lead (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Ainf p) (Ω : ℂ_[p]), HasLeadingTerm₂ (m : ℤ) (ai a) Ω → ‖Ω‖ ≤ C := by
  induction m with
  | zero => exact ⟨1, zero_le_one, fun a Ω h => by
      rw [h.unique (by simpa using Ld_zero_ai_theta a)]; exact (mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p a).2⟩
  | succ m ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨u, hu⟩ := PadicHodge.Z.associated_tBdRPlus_xi (p := p)
    have hx : HasLeadingTerm₂ 1 (ai (xi p)) (thD p ↑u) := ⟨↑u, by rw [tt_one, ← map_mul, hu]; rfl, rfl⟩
    have hu0 : thD p ↑u ≠ 0 := (PadicHodge.G.D_unit _).1 u.isUnit
    refine ⟨‖thD p ↑u‖ * C, by positivity, fun a Ω h => ?_⟩
    have h1 : HasLeadingTerm₂ 0 (ai a) 0 := fil_succ.1 (fil_le h.mem (by omega))
    obtain ⟨b, rfl⟩ := (xi_dvd a).2 (Subtype.ext ((Ld_zero_ai_theta a).unique h1))
    obtain ⟨y, hy, hy'⟩ := hx.inv hu0
    have := hy'.mul h
    rw [map_mul, ← mul_assoc, hy, one_mul, show (-1 : ℤ) + ((m + 1 : ℕ) : ℤ) = m by omega] at this
    have := hb b _ this
    rwa [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hu0)] at this

theorem exists_ainf_approx_amax (κ : ℕ) (z : AmaxWithCoefficients p ℤ_[p]) : ∃ r : Ainf p,
    (p : BdR p) ^ κ * W.dD p (Z.ιp (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) z)) - ai r ∈ Fil p κ := by
  obtain ⟨r, w, e⟩ := M_decP κ z
  obtain ⟨r, rfl⟩ := (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p)).surjective r
  refine ⟨r, ?_⟩
  have he := congrArg (fun v => W.dD p (Z.ιp (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) v))) e
  simp only [map_add, map_mul, map_pow, map_natCast] at he
  have hi : ∀ a : Ainf p, Z.ιp (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) (aM p ℤ_[p] (iR p ℤ_[p] a))) = aD p a :=
    Z.ιp_i
  rw [he, hi, show xR p ℤ_[p] = iR p ℤ_[p] (xi p) from rfl, hi, show ai r = W.dD p (aD p r) from rfl,
    add_sub_cancel_left, ← map_pow, ← map_mul]
  exact fil_of_dvd (dvd_mul_right _ _)

theorem lead_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℕ) (x : BdR p) (a : Ainf p) (Ω : ℂ_[p]),
    HasLeadingTerm₂ (m : ℤ) x Ω → (p : BdR p) ^ γ * x - ai a ∈ Fil p (m + 1) → ‖(p : ℂ_[p]) ^ γ * Ω‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := lead (p := p) m
  refine ⟨C, hC, fun γ x a Ω h k => hb a _ ?_⟩
  have := h.smul ((p : Qp p) ^ γ)
  rw [map_pow, map_natCast, map_pow, map_natCast] at this
  exact this.congr (by simpa using neg_mem k) (by omega)

end ArtinAllFieldsProofs.LatticeModification
