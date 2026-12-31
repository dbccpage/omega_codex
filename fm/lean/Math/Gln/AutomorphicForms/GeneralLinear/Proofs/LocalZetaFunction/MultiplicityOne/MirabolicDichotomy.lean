import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.IndicatorLocalSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.MirabolicLemmas
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.Cutoff.WhittakerFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem njF (hc : St_cmp) {M : (Ad k)ˣ} {y : G k n} (h : Near {v} 0 M y) : y = finitePlaceEmbedding v (gv v y) ∧ gv v y ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) :=
  GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.eq_localEmbedding_of_near hc v (by simpa using h)

theorem unipotent_component {b : G k n} (hb : Uni b) : Uni (gv v b) := fun a c hac => by
  have : (gv v b).val a c = pv v (b.val a c) := rfl
  rw [this, hb a c hac]; split_ifs <;> simp

def cb (b : G k n) : ℂ := psi (algebraMap k _ (1 : k) * sup 0 b)

section
variable (hb : St_bas) (hc : St_cmp) (hm : St_mat) {M₀ M : (Ad k)ˣ} {μ : G k n →₀ ℂ} {U : Set (G k n)} (hT : IsCutOffOperatorAtPlace v n M₀ μ M U)
  {Λ Λ' : G k n → ℂ} (l : Lev {v} M₀ Λ) (l' : Lev {v} M₀ Λ') (ty : IsPartialWhittakerType 1 {v} 0 Λ) (ty' : IsPartialWhittakerType 1 {v} 0 Λ')
include hb hc hm hT l l' ty ty'

theorem cs (p : GL (Fin n) (v.adicCompletion k)) (hp : IsUnipotentFromRow (n - 1) p) {b η : G k n} (hη : η ∈ U) (hq : IsUnipotentFromRow 0 b) (e : finitePlaceEmbedding v p = b * η) :
    (∀ z, gv v z = 1 → act μ Λ (z * finitePlaceEmbedding v p) = cb b * Λ z ∧ Λ' (z * finitePlaceEmbedding v p) = cb b * Λ' z) ∧ ∃ b' κ, Uni b' ∧ κ ∈ KO v n ∧ p = b' * κ := by
  have nη := hT.2.2.1 η hη
  obtain ⟨eη, kη⟩ := njF hc nη
  have ub : Uni b := ((hm _ n).z0 b).1.2 hq
  have zb : IsUnipotentTrivialColumns₂ 0 b := ((hm _ n).z0 b).2.1.1 ub
  have ob : IsTrivialOffPlaces {v} b := by
    have : b = finitePlaceEmbedding v (p * (gv v η)⁻¹) := by rw [map_mul, map_inv, ← eη, e, mul_inv_cancel_right]
    rw [this]; exact GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton hc v _
  refine ⟨fun z hz => ?_, gv v b, gv v η, unipotent_component ub, kη.1, ?_⟩
  · have cm := GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 hc hz
    have h1 := ((hT.2.2.2.2 Λ l).2 (finitePlaceEmbedding v p) z (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton hc v p) (GeneralLinearForms.Proofs₂.LocalCutoffOperators.mirabolic_localEmbedding (hb k) (hc k n) v _ p hp)
      (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hz) ty).1 b η hη hq e
    refine ⟨by rw [cm, h1, ty b z zb ob]; rfl, ?_⟩
    rw [cm, e, mul_assoc, eη, ← cm, ← eη, ← mul_assoc, l' η _ nη, ty' b z zb ob]; rfl
  · have := congrArg (gv v) e
    rwa [((hc k n).jF v p).2.1, map_mul] at this

theorem one_dec : ∃ b, ∃ η ∈ U, IsUnipotentFromRow 0 b ∧ (finitePlaceEmbedding v 1 : G k n) = b * η := by
  obtain ⟨b, η, hη, hq, -, e⟩ := hT.2.2.2.1 1 ⟨by simp, fun u _ => map_one _, fun u => ⟨by rw [map_one]; exact one_mem _, fun a b => by simp⟩⟩ ((hm _ n).qs _).1
  exact ⟨b, η, hη, hq, by rw [map_one]; exact e⟩

theorem wa (hy : ∃ y, gv v y = 1 ∧ Λ' y ≠ 0) (z : G k n) (hz : gv v z = 1) : act μ Λ z = Λ z := by
  obtain ⟨b, η, hη, hq, e⟩ := one_dec hb hc hm hT l l' ty ty'
  have h := (cs hb hc hm hT l l' ty ty' 1 ((hm _ n).qs _).1 hη hq e).1
  obtain ⟨y, hy1, hy2⟩ := hy
  have h1 := (h y hy1).2
  rw [map_one, mul_one] at h1
  have c1 : cb b = 1 := by
    have : (cb b - 1) * Λ' y = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hy2)
  have h2 := (h z hz).1
  rwa [map_one, mul_one, c1, one_mul] at h2

theorem alt (hps : St_psi) (hy : ∃ y, gv v y = 1 ∧ Λ' y ≠ 0) (p : GL (Fin n) (v.adicCompletion k)) (hp : IsUnipotentFromRow (n - 1) p) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ (∀ z, gv v z = 1 → act μ Λ (z * finitePlaceEmbedding v p) = c * act μ Λ z ∧ Λ' (z * finitePlaceEmbedding v p) = c * Λ' z) ∧ ∃ b' κ, Uni b' ∧ κ ∈ KO v n ∧ p = b' * κ) ∨
      ∀ z, gv v z = 1 → act μ Λ (z * finitePlaceEmbedding v p) = 0 := by
  by_cases h : ∃ b, ∃ η ∈ U, IsUnipotentFromRow 0 b ∧ finitePlaceEmbedding v p = b * η
  · obtain ⟨b, η, hη, hq, e⟩ := h
    obtain ⟨h1, h2⟩ := cs hb hc hm hT l l' ty ty' p hp hη hq e
    exact Or.inl ⟨cb b, (hps k).2.1 _, fun z hz => ⟨by rw [wa hb hc hm hT l l' ty ty' hy z hz]; exact (h1 z hz).1, (h1 z hz).2⟩, h2⟩
  · refine Or.inr fun z hz => ?_
    rw [GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 hc hz]
    exact ((hT.2.2.2.2 Λ l).2 (finitePlaceEmbedding v p) z (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton hc v p) (GeneralLinearForms.Proofs₂.LocalCutoffOperators.mirabolic_localEmbedding (hb k) (hc k n) v _ p hp)
      (fun u hu => by rw [Finset.mem_singleton.1 hu]; exact hz) ty).2 fun b η hη hq e => h ⟨b, η, hη, hq, e⟩
end

end GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
