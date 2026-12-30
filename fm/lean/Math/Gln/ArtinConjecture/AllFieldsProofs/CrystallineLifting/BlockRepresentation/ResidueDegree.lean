import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.TupleStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.RamifiedExtension
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.SemilinearAlgebra

open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement UnitarySimilitudeShimura
open scoped NumberField

noncomputable section

namespace ArtinAllFieldsProofs.BlockFrobeniusNormalForm
variable {p : ℕ} [Fact p.Prime]

abbrev UnramifiedQuadraticCyclotomicField (p : ℕ) [Fact p.Prime] : IntermediateField ℚ_[p] (Qp p) :=
  IntermediateField.adjoin ℚ_[p] {x : Qp p | x ^ (p ^ 2 - 1) = 1}

theorem exists_deg_one : ∃ g : Γ p, Deg g 0 1 := by
  set J := PhiModuleTheory.X.FixedPlaceConductor.jp p
  have : J.P.IsMaximal := J.max
  have hne : J.P.comap (algebraMap (𝓞 (⊥ : Fld)) Zb) ≠ ⊥ := by
    intro h
    have : (p : 𝓞 (⊥ : Fld)) ∈ J.P.comap (algebraMap (𝓞 (⊥ : Fld)) Zb) := by
      rw [Ideal.mem_comap, map_natCast]; exact J.mem
    rw [h, Ideal.mem_bot] at this
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this
  have : NumberField (⊥ : Fld) := ⟨⟩
  let w : IsDedekindDomain.HeightOneSpectrum (𝓞 (⊥ : Fld)) :=
    ⟨J.P.comap (algebraMap (𝓞 (⊥ : Fld)) Zb), Ideal.IsPrime.comap _, hne⟩
  let v : UnitarySimilitudeShimura.Over (⊥ : Fld) w := ⟨J.P, J.max, rfl⟩
  have hq : qw w = p ^ 1 := by
    rw [pow_one]; exact DworkFamily.M.MonodromyResidueSums.card_bot J.P p Fact.out J.mem
  obtain ⟨g, -, hd, -⟩ := ((EichlerShimuraIwahori.PowerNormCloseness.rDw' p (⊥ : Fld) w v J.mem).2 J.j J.ind 1 hq).2
  exact ⟨g, hd⟩

theorem roots_close {x : Qp p} (hx : x ^ (p ^ 2 - 1) = 1) {g : Γ p} (hd : Deg g 0 2) : g x = x := by
  have hp := (Fact.out : p.Prime).two_le
  have h4 : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
  have n1 : ‖x‖ = 1 := by
    have := congrArg norm hx
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
  have hq : ∀ y : Qp p, y ^ (p ^ 2 - 1) = 1 → y ^ p ^ 2 = y := fun y hy => by
    rw [show p ^ 2 = (p ^ 2 - 1) + 1 by omega, pow_succ, hy, one_mul]
  have gx : g x ^ (p ^ 2 - 1) = 1 := by rw [← map_pow, hx, map_one]
  have h := hd x n1.le
  rw [pow_zero, pow_one, hq _ gx] at h
  have x0 : x ≠ 0 := norm_ne_zero_iff.1 (by rw [n1]; exact one_ne_zero)
  set y := g x * x⁻¹ with hy'
  have hy : y ^ (p ^ 2 - 1) = 1 := by rw [hy', mul_pow, inv_pow, gx, hx, inv_one, one_mul]
  have hy1 : ‖y - 1‖ < 1 := by
    rw [show y - 1 = (g x - x) * x⁻¹ by rw [hy']; field_simp, norm_mul, norm_inv, n1, inv_one, mul_one]
    exact h
  by_contra hne
  have yne : y ≠ 1 := fun e => hne (by rw [hy'] at e; field_simp at e; exact e)
  have hs : (∑ i ∈ Finset.range (p ^ 2 - 1), y ^ i) = 0 := by
    have := geom_sum_mul y (p ^ 2 - 1)
    rw [hy, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 yne)
  have hpw : ∀ i : ℕ, ‖y ^ i - 1‖ < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show y ^ (i + 1) - 1 = y * (y ^ i - 1) + (y - 1) by ring]
      refine EichlerShimuraIwahori.PowerNormCloseness.norm_lt_one_add ?_ hy1
      have ny : ‖y‖ = 1 := by rw [hy', norm_mul, norm_inv, norm_gal, n1, inv_one, one_mul]
      rwa [norm_mul, ny, one_mul]
  have hz : ‖((p ^ 2 - 1 : ℕ) : Qp p)‖ < 1 := by
    have e : ((p ^ 2 - 1 : ℕ) : Qp p) = -(∑ i ∈ Finset.range (p ^ 2 - 1), (y ^ i - 1)) := by
      rw [Finset.sum_sub_distrib, hs]; simp
    rw [e, norm_neg]
    exact Finset.sum_induction _ (fun z : Qp p => ‖z‖ < 1) (fun a b ha hb => EichlerShimuraIwahori.PowerNormCloseness.norm_lt_one_add ha hb) (by simp) fun i _ => hpw i
  have e1 : (p : Qp p) ^ 2 = ((p ^ 2 - 1 : ℕ) : Qp p) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow]; simp
  have hpp : ‖(p : Qp p) ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) DefiniteUnitaryGroup.norm_prime_lt_one₇ (by norm_num)
  have := EichlerShimuraIwahori.PowerNormCloseness.norm_lt_one_add hpp (b := -((p ^ 2 - 1 : ℕ) : Qp p)) (by rwa [norm_neg])
  rw [e1] at this
  simp at this

theorem deg_mem {g : Γ p} (hd : Deg g 0 2) : g ∈ (UnramifiedQuadraticCyclotomicField p).fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact roots_close hx hd
  | algebraMap x => exact g.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

theorem exists_frob : ∃ g ∈ (UnramifiedQuadraticCyclotomicField p).fixingSubgroup, Deg g 0 2 := by
  obtain ⟨g, hg⟩ := exists_deg_one (p := p)
  have hd : Deg (g ^ 2) 0 2 := by simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hg 2
  exact ⟨g ^ 2, deg_mem hd, hd⟩

theorem residueDegree_unramifiedQuadraticCyclotomicField : EichlerShimuraIwahori.ResidueFieldDegreeDivides ((UnramifiedQuadraticCyclotomicField p).fixingSubgroup) 2 := by
  obtain ⟨g, hg, hd⟩ := exists_frob (p := p)
  exact PeriodModule.UnitValueMap.residueDegree_of_frobenius hg two_pos hd

theorem conj_mem (s : Γ p) {g : Γ p} (hg : g ∈ (UnramifiedQuadraticCyclotomicField p).fixingSubgroup) : s⁻¹ * g * s ∈ (UnramifiedQuadraticCyclotomicField p).fixingSubgroup := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    have : s x ∈ UnramifiedQuadraticCyclotomicField p := IntermediateField.subset_adjoin _ _ (by
      show s x ^ (p ^ 2 - 1) = 1
      rw [← map_pow, show x ^ (p ^ 2 - 1) = 1 from hx, map_one])
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ this]
    simp
  | algebraMap x => exact (s⁻¹ * g * s).commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end ArtinAllFieldsProofs.BlockFrobeniusNormalForm
