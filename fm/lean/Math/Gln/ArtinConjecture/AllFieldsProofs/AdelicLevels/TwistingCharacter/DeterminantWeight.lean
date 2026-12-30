import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.RankOneCrystalline
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.DetWt
open PadicHodge
open ArtinAllFieldsProofs.DeterminantTwistingCharacter.Char1
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Subgroup (Γ p)}

theorem hodgeTate_weight_det_eq_sum {ρ : LRep p n} {δ : Γ p} {a : Fin n → ℤ} (h : W.HasWeightEigenbasis₂ ρ δ a) :
    W.HasWeightEigenbasis₂ (d1 (dt ρ)) δ fun _ => ∑ l, a l := by
  obtain ⟨U, A, o, e⟩ := h
  refine ⟨U, sc (Matrix.GeneralLinearGroup.det A), o, fun g hg => Matrix.ext fun i j => ?_⟩
  have := congrArg Matrix.det (e g hg)
  have ne : G.eC (p := p) g ≠ 0 := by
    intro z
    rw [Matrix.det_mul, Matrix.det_diagonal] at this
    rcases Nat.eq_zero_or_pos n with rfl | n0
    · exact G.cyclotomicCharacter_padicComplex_ne_zero g z
    · exact G.cyclotomicCharacter_padicComplex_ne_zero g z
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at this
  obtain rfl := Fin.fin_one_eq_zero i
  obtain rfl := Fin.fin_one_eq_zero j
  have key : ∀ {R : Type} [CommGroupWithZero R] {x : R}, x ≠ 0 → ∀ (s : Finset (Fin n)), ∏ l ∈ s, x ^ a l = x ^ ∑ l ∈ s, a l :=
    fun {R} _ {x} hx s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add₀ hx]
  rw [key ne] at this
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, d1_val, sc_val, Matrix.diagonal_apply_eq]
  refine Eq.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) rfl) this
  · exact RingHom.map_det _ _
  · exact RingHom.map_det (σC g : _ →+* _) _

theorem hasWt_det {ρ : LRep p n} (r : IsRepL H ρ) {s : Γ p} (hs : ∀ t, ∃ M : Multiset ℤ, Multiset.card M = n ∧ HasHT H ρ t M)
    {M : Multiset ℤ} (hM : HasHT H ρ s M) : ArtinSoluble.P.HasWt (fun g => ArtinSoluble.P.padicLogarithm ((ρ g).val.det)) s ((-M.sum : ℤ) : Qp p) := by
  obtain ⟨a, ea, hb⟩ := W.exists_hodgeTateBasis_of_isHodgeTateLocal (show IsHodgeTateLocal H ρ from ⟨r, hs⟩) hM
  have rd := isLocalRep_det r
  have ch : ArtinSoluble.P.IsChar H (dt ρ) :=
    ⟨fun x hx y hy => by simp only [dt, r.2.1 x hx y hy, map_mul], continuous_id.matrix_det.comp_continuousOn r.2.2⟩
  have ht := (hodgeTate_weight_det_eq_sum hb).has rd
  rw [show (Finset.univ.val.map fun _ : Fin 1 => ∑ l, a l) = {∑ l, a l} by simp] at ht
  have w := ch.hasWt r.1 s
  rw [ArtinSoluble.P.weight_eq_neg_of_hodgeTateWeight r.1 ch (ρ := d1 (dt ρ)) (fun g _ => d1_val _ g 0 0) ht] at w
  rw [← ea]
  push_cast
  convert w using 2
  · rfl
  · rw [Finset.sum_eq_multiset_sum]
    exact (map_multiset_sum (Int.castRingHom (Qp p)) _).symm

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.DetWt
