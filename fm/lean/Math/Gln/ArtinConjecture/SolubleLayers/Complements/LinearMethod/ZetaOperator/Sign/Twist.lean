import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.SingleForm.Twist
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.TameLocalExistence
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Filter NumberField Polynomial
namespace ArtinSoluble.L.Op.SingleFormEigenvalue
open Fam
open ArtinGalois.Z (FiniteAdeles₈ Under)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic} {π : Z.Form} {ν χ : GQ → ℂ_[p]} {k : GQ → ℤ}

theorem euler_twist {K : IntermediateField ℚ Qb} [NumberField K] [IsTotallyComplex K] (hπ : IsBasic B W π) (hG : π.G = K.fixingSubgroup)
    (h : HasWt B π.G χ k) {S} (unr : Z.IsChar K.fixingSubgroup (above p S) χ) (w) (hw : w ∈ tame p K \ S) (ϖ) (hϖ : RamanujanSelberg.Unif w ϖ) :
    (eulerAt K (twist B π χ) w).map B.ι = ((eulerAt K π w).map B.ι).comp (.C (idelic K χ (idele w ϖ) : ℂ_[p]) * .X) := by
  obtain ⟨v, u⟩ : ∃ v, Under K v w := by obtain ⟨v, rfl⟩ := ArtinSoluble.C.Zeta.ArtinReciprocity.place_surjective₂ K w; exact ⟨v, rfl⟩
  have np := (mem_tame u).1 hw.1
  have un := unr.unr v (·.elim np fun ⟨w', m, e⟩ => hw.2 (IsDedekindDomain.HeightOneSpectrum.ext (e.trans u.symm) ▸ m))
  obtain ⟨φ, fr⟩ := Z.PartialLFunctionIdentity.exists_frob π v
  rw [eulerAt_eq hG u, eulerAt_eq ((Aut.isTwist h).field.trans hG) u,
    (idelic_spec (Stage.isChar_mono unr (Set.subset_univ _))).1.frob v w u un φ ϖ (hG ▸ fr) hϖ]
  exact twist_H hπ.le_E h np (hG ▸ un) fr

variable (hπ : IsBasic B W π) (hν : HasWt B π.G ν 0)
include hπ hν

theorem isBasic_twist : IsBasic B W (twist B π ν) :=
  have e := (Aut.isTwist hν).field
  ⟨e ▸ hπ.le_E, e ▸ hπ.le_E₀, (twist_N hπ.le_E hν).trans hπ.rank, fun g => by simp [twist_wt hπ.le_E hν, hπ.wt]⟩

theorem isCentralCharacter_twist {ω} (h : IsCC B π ω) : IsCC B (twist B π ν) (ω * ν ^ W.N) := by
  have t := Aut.isTwist hν
  rw [IsCC, t.field, twist_N hπ.le_E hν]
  refine ⟨Stage.isChar_mul h.1 (by simpa using (hν.zpow hπ.le_E W.N).isChar), ?_⟩
  filter_upwards [h.2, t.frob] with v a b φ fr
  simp [a φ fr, b φ fr, hπ.rank]

theorem unr_twist {v : QPlace} (np : v.char ≠ p) (h : ∀ i ∈ π.G, i ∈ v.I → ν i = 1) (u : π.Unr v) : (twist B π ν).Unr v :=
  ((Partner.locEx p B.toZ IsIso.out π v hπ.le_E np).1 _ _ (Aut.isTwist hν)).2 h u

theorem ae_twist {R : Subring ℂ_[p]} (m : ∀ g ∈ π.G, ν g ∈ R) {S : Set QPlace} (fin : (QPlace.char '' S).Finite)
    (h : ∀ v ∉ S, π.Unr v ∧ ∀ i, (π.H B.ι v).coeff i ∈ R) :
    ∀ᶠ v in Z.almostAll, (twist B π ν).Unr v ∧ ∀ i, ((twist B π ν).H B.ι v).coeff i ∈ R := by
  obtain ⟨α, e, av, -⟩ := id hν
  have : ∀ᶠ v in Z.almostAll, v.char ∉ insert p (QPlace.char '' S) :=
    ((fin.insert p).eventually_cofinite_notMem.filter_mono atTop_le_cofinite).comap _
  filter_upwards [(Aut.isTwist hν).frob, Z.PartialLFunctionIdentity.ae_unr av, this] with v a b n
  obtain ⟨u, r⟩ := h v fun k => n (.inr ⟨v, k, rfl⟩)
  obtain ⟨φ, fr⟩ := Z.PartialLFunctionIdentity.exists_frob π v
  refine ⟨unr_twist hπ hν (n <| .inl ·) (e ▸ b) u, fun i => ?_⟩
  rw [a φ fr, comp_C_mul_X_coeff]
  exact mul_mem (r i) (pow_mem (m _ fr.1) _)

end ArtinSoluble.L.Op.SingleFormEigenvalue
