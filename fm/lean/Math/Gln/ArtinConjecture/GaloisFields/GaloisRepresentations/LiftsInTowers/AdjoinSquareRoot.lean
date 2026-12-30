import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftsInTowers.ThirdStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
set_option autoImplicit false
open DworkFamily.St ArtinGalois.Data ArtinGalois.Lift ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData ArtinGalois.Loc
open scoped Pointwise NumberField
noncomputable section
namespace ArtinGaloisProofs.B3pre2
variable {p : ℕ} [Fact p.Prime]

theorem smul_max' (σ : AbsGaloisRat) (P : Ideal Zb) [P.IsMaximal] : (σ • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _

theorem smul_same' {k : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal k) (P : Ideal Zb) : LieOverSamePlace k (g • P) P := by
  unfold LieOverSamePlace
  ext a
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • algebraMap (𝓞 k) Zb a = algebraMap (𝓞 k) Zb a := by
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hg) _ (a : k).2
  rw [this]

theorem nat_smul_mem (σ : AbsGaloisRat) (P : Ideal Zb) (n : ℕ) (h : (n : Zb) ∈ P) : (n : Zb) ∈ σ • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : σ⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom AbsGaloisRat Zb σ⁻¹) n
  rw [this]; exact h

theorem conj_all (P P₀ : Ideal Zb) [P.IsMaximal] [P₀.IsMaximal] (hP : (p : Zb) ∈ P) (h0 : (p : Zb) ∈ P₀) :
    ∃ τ : AbsGaloisRat, P = τ • P₀ := by
  have hbot : P₀.under (𝓞 (⊥ : Fld)) = P.under (𝓞 (⊥ : Fld)) := Ideal.ext fun a => by
    obtain ⟨m, rfl⟩ := AutomorphyLiftingStatement.bot_int a
    rw [AutomorphyLiftingStatement.under_bot (Fact.out : p.Prime) ‹P₀.IsMaximal› h0, AutomorphyLiftingStatement.under_bot (Fact.out : p.Prime) ‹P.IsMaximal› hP]
  obtain ⟨τ, -, e⟩ := CharactersWithLocalConditions.trans_primes ⊥ P₀ P hbot
  exact ⟨τ, e⟩

theorem same_of_samePl {F : Fld} {P P' : Ideal Zb} [P.IsMaximal] [P'.IsMaximal] (h : LieOverSamePlace F P P') :
    AutomorphyLiftingStatement.Same F P P' := by
  obtain ⟨g, hg, e⟩ := CharactersWithLocalConditions.trans_primes F P P' h
  exact ⟨g, hg, e⟩

theorem same_trans {F : Fld} {P P' P'' : Ideal Zb} (h1 : AutomorphyLiftingStatement.Same F P P') (h2 : AutomorphyLiftingStatement.Same F P' P'') :
    AutomorphyLiftingStatement.Same F P P'' := by
  obtain ⟨g1, hg1, e1⟩ := h1; obtain ⟨g2, hg2, e2⟩ := h2
  exact ⟨g2 * g1, mul_mem hg2 hg1, by rw [e2, e1, mul_smul]⟩

theorem galois_eq_or_eq_neg_of_sq_rat {δ : Qb} {a : ℚ} (hδ : δ ^ 2 = algebraMap ℚ Qb a) (τ : AbsGaloisRat) : τ δ = δ ∨ τ δ = -δ := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, hδ, AlgEquiv.commutes]

theorem gal_adjoin {δ : Qb} {g : AbsGaloisRat} (h : g δ = δ) : g ∈ Gal (IntermediateField.adjoin ℚ {δ}) :=
  mem_gal.2 fun x hx => by
    have : IntermediateField.adjoin ℚ {δ} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
      rw [IntermediateField.adjoin_simple_le_iff]
      rintro ⟨_, k, rfl⟩
      show (g ^ k) δ = δ
      induction k using Int.induction_on with
      | zero => rfl
      | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, h, ih]
      | pred k ih =>
        rw [zpow_sub_one, AlgEquiv.mul_apply]
        have : g⁻¹ δ = δ := by conv_lhs => rw [← h]; exact g.symm_apply_apply δ
        rw [this, ih]
    exact this hx ⟨g, Subgroup.mem_zpowers g⟩

end ArtinGaloisProofs.B3pre2
