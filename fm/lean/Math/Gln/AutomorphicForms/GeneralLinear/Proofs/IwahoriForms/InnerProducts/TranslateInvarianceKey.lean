import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.DoubleCosetInvarianceKey

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalUltrametricBounds (add_lt norm_sum_lt_one_adicCompletion mul_lt)
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (vlt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem card_blk {i : ℕ} (hi : i ≤ n) : Fintype.card (Blk n i) = i * (n - i) := by
  rw [Fintype.card_subtype]
  have e : (Finset.univ.filter fun p : Fin n × Fin n => p.1.val < i ∧ i ≤ p.2.val) =
      (Finset.univ.filter fun a : Fin n => a.val < i) ×ˢ (Finset.univ.filter fun a : Fin n => ¬ a.val < i) := by
    ext p; simp
  rw [e, Finset.card_product, Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ, Fintype.card_fin,
    Fin.card_filter_val_lt, min_eq_right hi]

theorem card_b {i : ℕ} (hi : i ≤ n) [Fintype (𝓞 k ⧸ v.asIdeal)] : (Fintype.card (Blk n i → 𝓞 k ⧸ v.asIdeal) : ℂ) = (q v : ℂ) ^ (i * (n - i)) := by
  rw [Fintype.card_fun, card_blk hi, ← Nat.card_eq_fintype_card]
  unfold q
  push_cast
  rfl

theorem blk_le {i : ℕ} (x : Blk n i → v.adicCompletion k) (h : ∀ p, ‖x p‖ ≤ 1) (a c : Fin n) : ‖(blk x : Matrix (Fin n) (Fin n) _) a c‖ ≤ 1 := by
  simp only [blk, of_apply]
  split_ifs
  · exact h _
  · simp

theorem blockUnipotent_mem_iwahoriCarrier (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {i : ℕ} (x : Blk n i → v.adicCompletion k) (h : ∀ p, ‖x p‖ ≤ 1) : uni x ∈ IwahoriCarrier v n := by
  have o1 : ∀ a c : Fin n, ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a c‖ ≤ 1 := fun a c => by
    by_cases hac : a = c <;> simp [Matrix.one_apply, hac]
  refine ⟨(C.ko v _).2 fun a c => ⟨?_, ?_⟩, fun a c hca => ?_⟩
  · show ‖(1 + blk x : Matrix (Fin n) (Fin n) _) a c‖ ≤ 1
    rw [Matrix.add_apply]
    exact (((Bs.nrm v _).2.2 _).2).trans (max_le (o1 a c) (blk_le x h a c))
  · show ‖(1 - blk x : Matrix (Fin n) (Fin n) _) a c‖ ≤ 1
    rw [Matrix.sub_apply, sub_eq_add_neg]
    exact (((Bs.nrm v _).2.2 _).2).trans (max_le (o1 a c) (by rw [norm_neg]; exact blk_le x h a c))
  · show ‖(1 + blk x : Matrix (Fin n) (Fin n) _) a c‖ < 1
    have hn : ¬ (a.val < i ∧ i ≤ c.val) := fun hh => by have : c.val < a.val := hca; omega
    rw [Matrix.add_apply, Matrix.one_apply_ne hca.ne']
    simp [blk, hn]

theorem formInner_sum_left_of_integrable [AdeleTopologyProperties k] {ι : Type} (s : Finset ι) (F : ι → G k n → ℂ) (ξ : G k n → ℂ)
    (h : ∀ c ∈ s, Integrable (fun g => F c g * conj (ξ g)) (mu0 k n)) : ip (fun g => ∑ c ∈ s, F c g) ξ = ∑ c ∈ s, ip (F c) ξ := by
  simp only [ip, Finset.sum_mul]
  exact integral_finset_sum s h

theorem ipI [TrivialFieldCondition k] [AdeleTopologyProperties k] (hipT : ClassInnerProductProperties) (f : Form k) {F ξ : G k f.n → ℂ} (hF : GeneralLinearForms.WhittakerRays.InCuspidalClass f F) (hξ : GeneralLinearForms.WhittakerRays.InCuspidalClass f ξ)
    (hI : ∀ κ ∈ IwahoriCarrier v f.n, ∀ g, ξ (g * finitePlaceEmbedding v κ) = ξ g) {κ : GL (Fin f.n) (v.adicCompletion k)} (hκ : κ ∈ IwahoriCarrier v f.n) :
    ip (fun g => F (g * finitePlaceEmbedding v κ)) ξ = ip F ξ := by
  rw [(hipT k f F ξ hF hξ).2.1 _]
  congr 1
  funext g
  have := hI _ hκ (g * (finitePlaceEmbedding v κ)⁻¹)
  rw [inv_mul_cancel_right] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
