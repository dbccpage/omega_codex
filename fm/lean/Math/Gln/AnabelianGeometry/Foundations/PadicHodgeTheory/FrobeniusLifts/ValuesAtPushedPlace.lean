import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.PushedPlaceStatement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ResidueZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem val_push₂ {K L : Type} [Field K] [Field L] [Algebra K L] (s : ConstantPreservingAut₃ K L) (g : K → K)
    (hg : ∀ c, s.σ (algebraMap K L c) = algebraMap K L (g c)) {Q : HPlace K L} {x : L} {c : K} (h : Val Q x c) :
    Val (HPlace.push s Q) (s.σ x) (g c) := by
  show (HPlace.push s Q).1.valuation (s.σ x - algebraMap K L (g c)) < 1
  rw [← hg c, ← map_sub]
  have h2 := (HPlace.push_lt_iff s Q (s.σ (x - algebraMap K L c)) 1).2 (by
    have h' : Q.1.valuation (x - algebraMap K L c) < 1 := h
    simpa using h')
  simpa using h2

theorem pushed_place_values_holds : PushedPlaceValues := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U σ hσ hσq s hs j z hz x hxV hxc
  have hl : l.Prime := Fact.out
  have := (U.xt.1 (X.w j).1).2.1
  have hBch : CharP B l := charP_of_injective_algebraMap (algebraMap κ B).injective l
  have : ExpChar B l := ExpChar.prime hl
  obtain ⟨⟨hUl, -, -, -, hred⟩, hiv1, -⟩ := Y.tt.1
  obtain ⟨-, -, hO, hrange⟩ := b.ok
  set x₀ := (τ σ).σ.symm x with hx₀
  have hxx : (τ σ).σ x₀ = x := RingEquiv.apply_symm_apply _ _
  have hx0V : x₀ ∈ M.V (X.w j).1 := ((X.pl.1.2 σ hσ).2.1 (X.w j).1 x₀).1 (by rw [hxx]; exact hxV)
  have hco : ∀ n : ℤ, S.C.co (X.ex x) j n = σ (S.C.co (X.ex x₀) j n) := fun n => by
    rw [← (X.xp.2.2 x₀).2.2.1 σ hσ j n, hxx]
  have hcond0 : ∀ n < (0 : ℤ), ‖S.C.co (X.ex x₀) j n‖ < 1 := fun n hn => by
    rw [← hσ.1, ← hco n]; exact hxc n hn
  have hpre : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → (∃ k' : FinitePadicSubfield l, c ∈ k'.1) → ∃ c0 : b.O, b.j c0 = c := by
    rintro c hc ⟨k', hck⟩
    have := k'.2
    have halg : IsAlgebraic ℚ_[l] c :=
      (IntermediateField.isAlgebraic_iff (x := (⟨c, hck⟩ : k'.1))).1 (Algebra.IsAlgebraic.isAlgebraic _)
    obtain ⟨c0, hc0⟩ := RingHom.mem_range.1 ((hrange c).2 halg)
    exact ⟨⟨c0, (hO c0).2 (by rw [hc0]; exact hc)⟩, hc0⟩
  have hrdn : ∀ c0 : b.O, ‖U.rd (b.j c0)‖ ≤ 1 := fun c0 => by
    rw [U.xt.2.1 c0, ← (hiv1 _).1]
    have e1 : Y.sh (algebraMap κ B (b.r c0)) = (Y.sh (algebraMap κ B (b.r c0)) - b.j c0) + b.j c0 := by ring
    rw [e1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hred c0).1.le ((hO c0).1 c0.2))
  have hfrob : ∀ c0 c1 : b.O, ‖b.j c1 - (b.j c0) ^ l ^ (2 * f)‖ < 1 →
      U.rd (b.j c1) = U.rd (b.j c0) ^ l ^ (2 * f) := fun c0 c1 h => by
    rw [U.xt.2.1, U.xt.2.1, ← map_pow]
    have hz := residue_eq_zero_of_norm_lt_one₄ b (c1 - c0 ^ l ^ (2 * f)) (by
      have e : b.j ((c1 - c0 ^ l ^ (2 * f) : b.O) : Ω) = b.j c1 - b.j c0 ^ l ^ (2 * f) := by
        push_cast; rw [map_sub, map_pow]
      rw [e]; exact h)
    rw [map_sub, map_pow, sub_eq_zero] at hz
    rw [hz]
  have hc : ∀ n : ℕ, ‖U.rd (S.C.co (X.ex x₀) j n)‖ ≤ 1 ∧
      U.rd (S.C.co (X.ex x) j n) = U.rd (S.C.co (X.ex x₀) j n) ^ l ^ (2 * f) := by
    intro n
    have h0n : ‖S.C.co (X.ex x₀) j n‖ ≤ 1 := ((X.xp.2.2 x₀).2.2.2 j).1.1 hx0V n
    have h1n : ‖S.C.co (X.ex x) j n‖ ≤ 1 := ((X.xp.2.2 x).2.2.2 j).1.1 hxV n
    obtain ⟨c0, hc0⟩ := hpre _ h0n (by obtain ⟨k', hk'⟩ := (X.xp.2.2 x₀).2.1; exact ⟨k', hk' j n⟩)
    obtain ⟨c1, hc1⟩ := hpre _ h1n (by obtain ⟨k', hk'⟩ := (X.xp.2.2 x).2.1; exact ⟨k', hk' j n⟩)
    refine ⟨by rw [← hc0]; exact hrdn c0, ?_⟩
    rw [← hc0, ← hc1]
    apply hfrob
    rw [hc0, hc1, hco n]
    exact hσq _ h0n
  have hsum : Summable (fun n : ℕ => U.rd (S.C.co (X.ex x₀) j n) * z ^ n) := by
    have : CompleteSpace B := hUl.2.1
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg _) hz) fun n => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (hc n).1
  have hF : Continuous (iterateFrobenius B l (2 * f)) := by
    have e : ⇑(iterateFrobenius B l (2 * f)) = fun y => y ^ l ^ (2 * f) := funext fun y => by rw [iterateFrobenius_def]
    rw [e]; exact continuous_pow _
  have hval : (∑' n : ℕ, U.rd (S.C.co (X.ex x₀) j n) * z ^ n) ^ l ^ (2 * f) =
      ∑' n : ℕ, U.rd (S.C.co (X.ex x) j n) * (z ^ l ^ (2 * f)) ^ n := by
    have h := hsum.map_tsum (iterateFrobenius B l (2 * f)) hF
    simp only [iterateFrobenius_def] at h
    rw [h]
    congr 1
    funext n
    rw [mul_pow, (hc n).2, ← pow_mul, ← pow_mul, mul_comm n]
  have hv0 := (U.pt j z hz).2 x₀ hx0V hcond0
  have hp := val_push₂ (s (X.w j).1) (fun c => c ^ l ^ (2 * f)) (hs (X.w j).1).1.1 hv0
  rw [(hs (X.w j).1).2 x₀, hxx] at hp
  rw [← hval]
  exact hp
end PadicSections.G.LocalCurveModels
