import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.HermiteNormalForm.CosetCount
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.UltrametricSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.FinitePlaces.ResidueField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.Proofs₂.CompletedIntegersResidueField

variable {k : Type} [Field k] [NumberField k]

theorem lt1 (hB : AdeleComponentProperties k) (v : Pl k) (z : v.adicCompletion k) : ‖z‖ < 1 ↔ Valued.v z < 1 := by
  have := ((hB.nrm v (1 : v.adicCompletion k)).2.2 z).1
  rw [norm_one, map_one] at this
  rw [← not_le, ← not_le, this]

theorem res1 (hB : AdeleComponentProperties k) (v : Pl k) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) :
    ∃ T1 : Finset (v.adicCompletion k), Res ϖ.val 1 (q v) T1 := by
  have : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers k)) :=
    have := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot; .of_equiv _ (resEquiv v).toEquiv
  have := Fintype.ofFinite (IsLocalRing.ResidueField (v.adicCompletionIntegers k))
  refine ⟨Finset.univ.image fun c => (rep v c : v.adicCompletion k), ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => rep_inj v (Subtype.val_injective h)), Finset.card_univ, ← card_res,
      Nat.card_eq_fintype_card]
  · intro t ht
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 ht
    exact (hB.nrm v _).1.2 (rep v c).2
  · intro x hx
    have key : ∀ c, ‖x - (rep v c : v.adicCompletion k)‖ ≤ ‖ϖ.val‖ ^ 1 ↔
        IsLocalRing.residue _ (⟨x, (hB.nrm v x).1.1 hx⟩ : v.adicCompletionIntegers k) = c := fun c => by
      have e : IsLocalRing.residue _ (⟨x, (hB.nrm v x).1.1 hx⟩ : v.adicCompletionIntegers k) = c ↔
          Valued.v (x - (rep v c : v.adicCompletion k)) < 1 := by
        have := res_zero v ((⟨x, (hB.nrm v x).1.1 hx⟩ : v.adicCompletionIntegers k) - rep v c)
        rw [map_sub, res_rep, sub_eq_zero] at this
        exact this
      rw [e, ← lt1 hB, pow_one]
      exact ⟨fun h => h.trans_lt (TypeCharacterMultiplicative.pi_lt hB v hϖ), fun h => TypeCharacterMultiplicative.disc hB v hϖ h⟩
    refine ⟨rep v (IsLocalRing.residue _ (⟨x, (hB.nrm v x).1.1 hx⟩ : v.adicCompletionIntegers k)),
      ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, (key _).2 rfl⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    rw [(key c).1 hy']

theorem main : AdelicBasicFactsHold → St_herm := by
  intro kit k _ _ m v ϖ M j hϖ hM
  have hB := kit.bas k
  have C1 := kit.cmp k (m + 1 + 1)
  have C0 := kit.cmp k (m + 1)
  have hρ : ‖ϖ.val‖ = (q v)⁻¹ := by
    have := ((hB.nrm v ϖ.val).2.1 1).1 hϖ
    rw [this, _root_.zpow_neg, zpow_one]
  have hρj : ‖ϖ.val‖ ^ j = (q v ^ j)⁻¹ := by rw [hρ, inv_pow]
  have d0 : 0 < ‖pv v M.val‖ := norm_pos_iff.2 ((M.isUnit.map (pv v)).ne_zero)
  obtain ⟨T1, hT1⟩ := res1 hB v ϖ hϖ
  have ko1 : ∀ x : GL (Fin (m + 1 + 1)) (v.adicCompletion k), x ∈ KO v (m + 1 + 1) ↔ IntegralMatrixGroup x := fun x =>
    (C1.ko v x).trans ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
  have ko0 : ∀ x : GL (Fin (m + 1)) (v.adicCompletion k), x ∈ KO v (m + 1) ↔ IntegralMatrixGroup x := fun x =>
    (C0.ko v x).trans ⟨fun h => ⟨fun a b => (h a b).1, fun a b => (h a b).2⟩, fun h a b => ⟨h.1 a b, h.2 a b⟩⟩
  have k1 : ∀ x : GL (Fin (m + 1 + 1)) (v.adicCompletion k), K1 v M x ↔ CongruenceMatrixGroup ‖pv v M.val‖ x := fun x =>
    and_congr (ko1 x) Iff.rfl
  have om : ∀ x : GL (Fin (m + 1 + 1)) (v.adicCompletion k), x ∈ IntegralLastRowDeterminantSet v M j ↔ Omg ‖pv v M.val‖ (‖ϖ.val‖ ^ j) x := fun x => by
    rw [hρj]
    show (IntegralLastRowIndicator v M (fun a b => x.val a b) ≠ 0 ∧ _) ↔ (HasIntegralEntries₆ x.val ∧ IsLastRowNearIdentity _ x.val ∧ _)
    rw [← and_assoc]
    refine and_congr ?_ Iff.rfl
    unfold IntegralLastRowIndicator
    rw [ite_ne_right_iff]
    simp only [ne_eq, one_ne_zero, not_false_eq_true, and_true]
    refine and_congr Iff.rfl (forall_congr' fun b => ?_)
    rw [Matrix.sub_apply, Matrix.one_apply]
    simp only [eq_comm]
  obtain ⟨R, r1, r2, r3⟩ := hermite_decomposition_cosets ϖ (TypeCharacterMultiplicative.pi_lt hB v hϖ) d0 hM j m hT1 (fun g => by
    obtain ⟨l, ⟨y, x, hy, hx, e⟩, -⟩ := kit.iwasawaStatement k v (m + 1 + 1) ϖ hϖ g
    exact ⟨l, y, x, hy, (ko1 x).1 hx, e⟩)
  refine ⟨R, fun x hx => ?_, fun x₀ hx => ?_, ?_⟩
  · simp only [k1]; exact r1 x ((om x).1 hx)
  · obtain ⟨a, b, n, ν, h1, h2, h3, h4, h5, h6⟩ := r2 x₀ hx
    exact ⟨(om x₀).2 a, b, n, ν, h1, h2, h3, h4, h5, fun h => (ko0 n).2 (h6 h)⟩
  · rw [hρj] at r3
    exact r3

end GeneralLinearForms.Proofs₂.HermiteNormalFormExistence
