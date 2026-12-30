import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationShift
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationQuotientMap
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.CentralElements

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def isConjugationShiftAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : X.F) (c : Fin M.h → ℂ_[p]) (b : ℂ_[p]) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ τ : X.H0, (τ : padicInertiaSubgroup p) ∈ H →
    v⁻¹ * X.ρ τ v ∈ M.V ∧ form c (M.ab (v⁻¹ * X.ρ τ v)) =
      chi p ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) * ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • b - b

theorem isConjugationShift_of_transport_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) {X : CtxAtEveryPrime p} {M M1 : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1)
    (v : X.F) (hc : t.y.Conj v) (j : Fin (M.d + 1)) : isConjugationShiftAtEveryPrime M v (z.c j) (t.a j) := by
  obtain ⟨Ha, hao, ha⟩ := t.ha
  obtain ⟨Hy, hyo, -, -, hy⟩ := t.y.tw
  obtain ⟨-, -, act, c, up, U, hP, hFx, -⟩ := M.ex
  have hR : 2 ≤ M.R := ((hEx.2.2.2 X).2.2 M).1
  refine ⟨Ha ⊓ Hy ⊓ coboundaryMemSubgroup₂AtEveryPrime p X M act hP v, ?_, fun τ hτ => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hao.inter hyo).inter (isOpen_coboundaryMemSubgroup₂_atEveryPrime p X M act hP v)
  obtain ⟨⟨h1, h2⟩, hG, h0, hV0⟩ := hτ
  have hV : v⁻¹ * X.ρ τ v ∈ M.V := hV0
  obtain ⟨hu, τ1, hτ1, hr⟩ := hy τ h2
  have hk : τ1 = τ := Subtype.ext (Subtype.ext (by rw [hτ1, hc.1]; simp))
  have hK : ∀ x : X.F, X.ρ τ x ∈ M.V ↔ x ∈ M.V := hP.2.1 τ hG
  have hcomm : ∀ w ∈ M.V, (v⁻¹ * X.ρ τ v)⁻¹ * t.y.u τ * w = w * ((v⁻¹ * X.ρ τ v)⁻¹ * t.y.u τ) := by
    intro w hw
    obtain ⟨x, rfl⟩ := (X.ρ τ).surjective w
    have hx : x ∈ M.V := (hK x).1 hw
    have e := hr x hx
    rw [hk, hc.2 x hx, hc.2 _ (M.V.mul_mem (M.V.mul_mem hu hw) (M.V.inv_mem hu)), map_mul, map_mul,
      map_inv] at e
    calc (v⁻¹ * X.ρ τ v)⁻¹ * t.y.u τ * X.ρ τ x
        = (X.ρ τ v)⁻¹ * (v * (t.y.u τ * X.ρ τ x * (t.y.u τ)⁻¹) * v⁻¹) * v * t.y.u τ := by group
      _ = _ := by rw [← e]; group
  have h3 := ab_eq_zero_of_central₃_atEveryPrime M act hP U hFx hR (M.V.mul_mem (M.V.inv_mem hV) hu) hcomm
  rw [markedPair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hV) hu, markedPair_ab_inv_atEveryPrime p M act hP hV] at h3
  have h4 : M.ab (v⁻¹ * X.ρ τ v) = M.ab (t.y.u τ) := by linear_combination -h3
  exact ⟨hV, by rw [h4]; exact ha τ h1 j⟩

theorem isConjugationShift_of_pow_smul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v : X.F) (c : Fin M.h → ℂ_[p]) (n : ℕ) (b : ℂ_[p])
    (h : isConjugationShiftAtEveryPrime M v ((p : ℂ_[p]) ^ n • c) ((p : ℂ_[p]) ^ n * b)) : isConjugationShiftAtEveryPrime M v c b := by
  obtain ⟨H, ho, hH⟩ := h
  refine ⟨H, ho, fun τ hτ => ⟨(hH τ hτ).1, ?_⟩⟩
  have e := (hH τ hτ).2
  rw [form_smul_left₃, galois_smul_prime_pow_mul] at e
  have hp : (p : ℂ_[p]) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact mul_left_cancel₀ hp (by linear_combination e)

theorem conjugationShift_mul_eq_add_form_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (v w : X.F) (hw : w ∈ M.V) (c : Fin M.h → ℂ_[p])
    (hc : M.FormHasWeight 1 c) (b b' : ℂ_[p]) (h : isConjugationShiftAtEveryPrime M v c b) (h' : isConjugationShiftAtEveryPrime M (v * w) c b') :
    b' = b + form c (M.ab w) := by
  obtain ⟨H, ho, hH⟩ := h
  obtain ⟨H', ho', hH'⟩ := h'
  obtain ⟨K, hKo, hKle, -, hE⟩ := hc
  obtain ⟨-, -, act, c0, up, U, hP, -, -⟩ := M.ex
  have key := AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime (p := p) X.hyp.1.1 (H ⊓ H' ⊓ K ⊓ act.G) 1 (b' - b - form c (M.ab w))
    (by
      rw [Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_inf]
      exact ((ho.inter ho').inter hKo).inter act.G_open) one_ne_zero (fun τ hτ => by
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hτ
      have h0 : τ ∈ X.H0 := hKle h3
      obtain ⟨m1, e1⟩ := hH ⟨τ, h0⟩ h1
      obtain ⟨-, e2⟩ := hH' ⟨τ, h0⟩ h2
      have hρ : X.ρ ⟨τ, h0⟩ w ∈ M.V := (hP.2.1 ⟨τ, h0⟩ h4 w).2 hw
      have hch : cyclotomicCharPow p τ 1 = chi p (τ : padicAbsGaloisGroup p) := by
        unfold cyclotomicCharPow
        rw [zpow_one]; rfl
      have e3 : form c (M.ab (X.ρ ⟨τ, h0⟩ w)) =
          cyclotomicCharPow p τ 1 * (τ : padicAbsGaloisGroup p) • form c (M.ab w) := hE ⟨τ, h0⟩ h3 ⟨w, hw⟩ hρ
      have e4 : (v * w)⁻¹ * X.ρ ⟨τ, h0⟩ (v * w) = w⁻¹ * (v⁻¹ * X.ρ ⟨τ, h0⟩ v) * X.ρ ⟨τ, h0⟩ w := by
        rw [map_mul]; group
      rw [e4, markedPair_ab_mul_atEveryPrime p M act hP (M.V.mul_mem (M.V.inv_mem hw) m1) hρ,
        markedPair_ab_mul_atEveryPrime p M act hP (M.V.inv_mem hw) m1, markedPair_ab_inv_atEveryPrime p M act hP hw, form_map_add, form_map_add,
        form_map_neg, e1, e3, hch] at e2
      show cyclotomicCharPow p τ 1 * (τ : padicAbsGaloisGroup p) • (b' - b - form c (M.ab w)) = _
      rw [hch, galois_smul_sub_cp, galois_smul_sub_cp]
      simp only at e2
      linear_combination -e2)
  linear_combination key

end

end AbsoluteGrothendieck.TransportRankOne.Pair
