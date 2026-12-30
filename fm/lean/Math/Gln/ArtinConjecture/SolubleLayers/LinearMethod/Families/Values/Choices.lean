import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Values.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Deuring
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Main
namespace ArtinSoluble.L.Fam
open Loc
variable {p : ℕ} [Fact p.Prime] {B : Base p} {W : Basic}

theorem Source.exists_roots (j : ℂ ≃+* PadicAlgCl p) : ∃ z : P.Roots p, ∀ n : ℕ, z.ζ n = j (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n)) := by
  obtain ⟨z⟩ := P.Disc.nonempty_roots (p := p)
  have p0 := NeZero.ne (p : ℚ_[p])
  have pC := NeZero.ne (p : ℂ)
  let e (x : ℚ_[p]) : PadicAlgCl p := z.e (.ofAdd x)
  have pw (x) (n : ℕ) : e x ^ n = e (n * x) := by simp only [e, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
  have ker (x) : e x = 1 ↔ ‖x‖ ≤ 1 := Units.val_eq_one.trans (z.ker x)
  have prim (n : ℕ) := (Complex.isPrimitiveRoot_exp (p ^ n) (NeZero.ne _)).map_of_injective j.injective
  push_cast at prim
  let A (n : ℕ) := {u : ℤ_[p] | e (u * (1 / p ^ n)) = j (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n))}
  have cl (n) : IsClosed (A n) :=
    isClosed_eq (Units.continuous_val.comp (z.e.continuous.comp (continuous_ofAdd.comp (continuous_subtype_val.mul_const _)))) continuous_const
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n u (h : _ = _) => by
      have := congrArg (· ^ p) h
      simp only [pw, ← map_pow j, ← Complex.exp_nat_mul] at this
      exact ((congrArg e (by rw [pow_succ]; field_simp)).trans this).trans (congrArg (fun x => j (Complex.exp x)) (by rw [pow_succ]; field_simp)))
    (fun n => by
      have k (m : ℕ) : e (1 / p ^ n) ^ m = 1 ↔ p ^ n ∣ m := by
        rw [pw, ker, mul_one_div, norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ p0)), Padic.norm_p_pow, ← Int.cast_natCast m, Padic.norm_int_le_pow_iff_dvd]
        norm_cast
      obtain ⟨i, -, h⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq_one ⟨(k _).2 dvd_rfl, fun m => (k m).1⟩ (prim n).1
      exact ⟨i, (pw _ _).symm.trans h⟩) (cl 0).isCompact cl
  rw [Set.mem_iInter] at hu
  have u1 : ‖(u : ℚ_[p])‖ = 1 := u.2.eq_of_not_lt fun h => by
    obtain ⟨v, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd u).1 h
    refine (prim 1).ne_one (by simpa using (Fact.out : p.Prime).one_lt) ((hu 1).symm.trans ((ker _).2 (le_of_eq_of_le (congrArg _ ?_) v.2)))
    push_cast; field_simp
  exact ⟨⟨z.e.comp ⟨(AddMonoidHom.mulLeft (u : ℚ_[p])).toMultiplicative, continuous_const_mul (u : ℚ_[p])⟩,
    fun x => (z.ker (u * x)).trans (by rw [norm_mul, u1, one_mul])⟩, hu⟩

theorem nonempty_source (B : Base p) : Nonempty (Source B) := by
  obtain ⟨j, hj⟩ : ∃ j : ℂ ≃+* PadicAlgCl p, ∀ z, (j z : ℂ_[p]) = B.ι z :=
    ⟨(B.ι.rangeRestrictFieldEquiv.trans (.subfieldCongr (SetLike.coe_injective B.range_ι))).trans (algebraMap (PadicAlgCl p) ℂ_[p]).rangeRestrictFieldEquiv.symm,
      fun _ => congrArg Subtype.val ((algebraMap (PadicAlgCl p) ℂ_[p]).rangeRestrictFieldEquiv.apply_symm_apply _)⟩
  obtain ⟨z, hz⟩ := Source.exists_roots j
  obtain ⟨𝔈, rfl⟩ := exists_curve (by have := B.seven_le; omega) z
  have rank : Module.finrank ℚ B.F₀ = 2 := by
    have m := Polynomial.monic_X_pow_add_C (B.d₀ : ℚ) two_ne_zero
    have r : Polynomial.aeval B.root (.X ^ 2 + .C (B.d₀ : ℚ) : Polynomial ℚ) = 0 := by simp [B.root_sq]
    refine (IntermediateField.adjoin.finrank ⟨_, m, r⟩).trans (le_antisymm ?_ ((minpoly.two_le_natDegree_iff ⟨_, m, r⟩).2 fun ⟨q, e⟩ => ?_))
    · exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ r) m.ne_zero).trans Polynomial.natDegree_X_pow_add_C.le
    · simpa [← e] using B.im_root
  obtain ⟨Q, rfl, hσ⟩ := Op.exists_quad (𝔈 := 𝔈) B.seven_le j hz (Qb.toC.comp (algebraMap B.F₀ Qb)) rank
    (x := ⟨B.root, IntermediateField.mem_adjoin_simple_self _ _⟩) (Subtype.ext B.root_sq) B.mod_eight B.inert
  obtain ⟨𝔭, param⟩ := Op.exists_periods Q
  have (W : Basic) : ∃ 𝒱 : Weight W.N, (0 < W.κ → 𝒱.IsBasic W) ∧ (W = .one → HEq 𝒱 Weight.one) := by
    by_cases e : W = .one
    · subst e; exact ⟨.one, fun _ => Weight.isBasic_one, fun _ => .rfl⟩
    by_cases k : 0 < W.κ
    · exact (Weight.exists_isBasic W k).imp fun _ h => ⟨fun _ => h, e.elim⟩
    · exact ⟨(Weight.exists_isBasic ⟨W.b, 1⟩ one_pos).choose, k.elim, e.elim⟩
  choose 𝒱 basic one using this
  exact ⟨{
    𝔈, Q, 𝔭, 𝒱, basic, param, ι_eq := RingHom.ext hj, σ_eq := DFunLike.congr_fun hσ, one := eq_of_heq (one _ rfl)
    F := fun K _ _ => (nonempty_model 𝔈 K).some, vec := fun _ _ _ _ => (Vec.nonempty_vectors B.seven_le _ _).some }⟩

theorem Source.isU (𝔰 : Source B) (hW : 0 < W.κ) : (𝔰.values W).IsNormalisedByLocalModel := by
  have h := 𝔰.basic W hW
  refine ⟨𝔰.𝔈, 𝔰.𝒱 W, fun _ => rfl, fun k => ?_, fun K _ _ => ⟨𝔰.F K, 𝔰.vec W K, fun t χ a l => ⟨a, fun i => ?_⟩, fun _ _ _ _ => rfl⟩⟩
  · have : W.weights = Finset.univ.image (𝔰.𝒱 W).wt := by
      rw [show (𝔰.𝒱 W).wt = W.wt ∘ Fin.rev from funext h, ← Finset.image_image, Finset.image_univ_of_surjective Fin.rev_surjective]; rfl
    rw [this, Finset.sum_image (𝔰.𝒱 W).anti.injective.injOn]; rfl
  · have := l _ ((𝔰.F K).side_emb t i)
    rw [h.low]; omega

end ArtinSoluble.L.Fam
