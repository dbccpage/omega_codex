import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.PowerSumsPositiveCharacteristic
import Gln.Functoriality.SmallRank.ClassFieldTheory.AdmissibleCharacters.Places
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.TameLogarithm
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCM.TameCharacterRoots
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem residue_eq_of_coe_eq₃ {o : OE E} {o' : OE E'} (h : (o : Ql l) = o') : rs E o = rs E' o' := by
  have : (Subring.inclusion (T := (Ol l).toSubring) inf_le_right o) =
      (Subring.inclusion (T := (Ol l).toSubring) inf_le_right o') := Subtype.ext h
  simp only [rs, RingHom.comp_apply]
  exact congrArg _ this

theorem near_res {T : CompleteNoetherianLocalAlgebra E'} {x : Ql l} {a : T.R} (h : Near T x a) :
    ∃ x₀ : Ol l, (x₀ : Ql l) = x ∧ residue _ x₀ = LocalLiftingRing.A.rr T a := by
  obtain ⟨x₀, h1, h2⟩ := h
  exact ⟨x₀, h1, (residueMap_eq_of_isResidue h2).symm⟩

theorem q_one (E : Cf l) {q : ℕ} (h : q ≡ 1 [MOD l]) : (q : kl l) = 1 := by
  have := charP_kl' E
  have := (CharP.natCast_eq_natCast (kl l) l).2 h
  simpa using this

theorem cont_twist₂ {H : Subgroup G} {A : Type} [CommRing A] {𝔞 : Ideal A} {n : ℕ} {ρ : Rep n A} {Θ : G → Aˣ}
    (hl : Cont H 𝔞 ρ) (hΘ : IsHom H Θ) (hlc : LcOn H Θ) : Cont H 𝔞 (twistAux₂ Θ ρ) := fun N => by
  obtain ⟨U, hU, h'⟩ := hl N
  obtain ⟨M, hM, hM'⟩ := hlc
  refine ⟨U ∩ Gal M, Filter.inter_mem hU (LocalLiftingRing.Gal_nhds M hM), fun g hg hgH i j => ?_⟩
  have h1 : Θ g = 1 := by
    have := hM' 1 H.one_mem g hgH hg.2
    rw [one_mul, unit_hom_one hΘ] at this; exact this
  rw [val_twist_eq_smul₂, h1, Units.val_one, one_smul]; exact h' g hg.1 hgH i j

def vl {w : Pl F} (y : Fv w) : ℤ := -WithZero.log (Valued.v y)

theorem addValuation_mul {w : Pl F} {y z : Fv w} (hy : y ≠ 0) (hz : z ≠ 0) : vl (y * z) = vl y + vl z := by
  simp only [vl, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]; ring

theorem addValuation_eq_zero_of_valued_eq_one {w : Pl F} {y : Fv w} (h : Valued.v y = 1) : vl y = 0 := by simp [vl, h]

theorem vl_uniformizer_eq_one {w : Pl F} {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) : vl (ϖ : Fv w) = 1 := by
  rw [vl, h, WithZero.log_exp]; rfl

def chi (w : Pl F) (u : (OE E')ˣ) (v : Pl F) (y : Fv v) : (OE E')ˣ := if v = w then u ^ vl y else 1

theorem chi_self (w : Pl F) (u : (OE E')ˣ) (y : Fv w) : chi w u w y = u ^ vl y := if_pos rfl

theorem chi_ne {w v : Pl F} (u : (OE E')ˣ) (h : v ≠ w) (y : Fv v) : chi w u v y = 1 := if_neg h

theorem prescribedChar_pow_mul_tame (w : Pl F) (u : (OE E')ˣ) (n : ℕ) (hu : u ^ n = 1) (v : Pl F) :
    (∀ y, chi w u v y ^ n = 1) ∧ (∀ y z, y ≠ 0 → z ≠ 0 → chi w u v (y * z) = chi w u v y * chi w u v z) ∧
      ∀ y, Valued.v (y - 1) < 1 → chi w u v y = 1 := by
  by_cases h : v = w
  · subst h
    refine ⟨fun y => ?_, fun y z hy hz => ?_, fun y hy => ?_⟩
    · rw [chi_self, ← zpow_natCast, zpow_comm, zpow_natCast, hu, one_zpow]
    · rw [chi_self, chi_self, chi_self, addValuation_mul hy hz, zpow_add]
    · rw [chi_self, addValuation_eq_zero_of_valued_eq_one (v_unit hy), zpow_zero]
  · simp [chi_ne u h]

theorem fourCharacters_tame (hok : D.Ok) {θ : RC F (OE E')} (ht : ∀ w y, Valued.v (y - 1) < 1 → θ.loc w y = 1)
    (σ : D.S →+* Ol l) (w : Pl F) (κ : Fv w ≃+* Fv (cP (E := F) w)) (hκ : ∀ z, Valued.v (κ z) = Valued.v z)
    (i : Fin 4) : TameTaylorWilesSystems.IsTameChar w (iwahoriCharacterGL4 D θ σ w κ i) := by
  have hd : ∀ (v : Pl F) (i : Fin 2), TameTaylorWilesSystems.IsTameChar v (fun y => ((σ (D.d v i y) : Ol l) : Ql l)) := fun v i =>
    tame_map (hok.tame v i) ((algebraMap (Ol l) (Ql l)).comp σ)
  have hθ : ∀ (v : Pl F) (i : Fin 2), TameTaylorWilesSystems.IsTameChar v (fun y => (((θ.loc v y : (OE E')ˣ) : OE E') : Ql l) *
      ((σ (D.d v i y) : Ol l) : Ql l)) := fun v i => tame_mul (tame_loc (ht v)) (hd v i)
  fin_cases i
  · exact hθ w 0
  · exact hθ w 1
  · exact tame_inv (tame_comp (hθ _ 1) κ hκ)
  · exact tame_inv (tame_comp (hθ _ 0) κ hκ)

theorem rs_ne_one_of_isPrimitiveRoot_53 {ζ : OE E'} (hζ : IsPrimitiveRoot ζ 53) (hl : 60 < l) : rs E' ζ ≠ 1 := by
  have := charP_kl' E'
  intro h
  have h0 := hζ.geom_sum_eq_zero (by norm_num)
  have h1 := congrArg (rs E') h0
  simp only [map_sum, map_pow, h, one_pow, Finset.sum_const, Finset.card_range, map_zero, nsmul_eq_mul, mul_one] at h1
  have h2 : l ∣ 53 := (CharP.cast_eq_zero_iff (kl l) l 53).1 (by exact_mod_cast h1)
  have := Nat.le_of_dvd (by norm_num) h2
  omega

theorem ex_a {K : Type} [Field K] (z : K) (h1 : z ^ 53 = 1) (hz : z ≠ 1) (bad : Finset K) (hb : bad.card ≤ 4) :
    ∃ a : ℕ, z ^ a ∉ bad := by
  by_contra hcon
  push Not at hcon
  have ho : orderOf z = 53 := by
    have : Fact (Nat.Prime 53) := ⟨by norm_num⟩
    exact orderOf_eq_prime h1 hz
  have hinj : Set.InjOn (fun a : ℕ => z ^ a) (Finset.range 5 : Set ℕ) := fun a ha b hb' e => by
    refine pow_injOn_Iio_orderOf ?_ ?_ e
    · simp only [Finset.coe_range, Set.mem_Iio] at ha; simp [ho]; omega
    · simp only [Finset.coe_range, Set.mem_Iio] at hb'; simp [ho]; omega
  have := Finset.card_le_card_of_injOn _ (fun a _ => hcon a) hinj
  simp at this
  omega

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem injective_fin_four_of_ne {K : Type} (v : Fin 4 → K) (h01 : v 0 ≠ v 1) (h02 : v 0 ≠ v 2) (h03 : v 0 ≠ v 3)
    (h12 : v 1 ≠ v 2) (h13 : v 1 ≠ v 3) (h23 : v 2 ≠ v 3) : Function.Injective v := by
  have key : ∀ i j : Fin 4, i < j → v i ≠ v j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23 | (exfalso; revert hij; decide)
  intro i j h
  by_contra hij
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact key _ _ h' h
  · exact key _ _ h' h.symm

theorem mem_maximalIdeal_of_residueMap_eq_zero {T : CompleteNoetherianLocalAlgebra E} {x : T.R} (h : LocalLiftingRing.A.rr T x = 0) : x ∈ maximalIdeal T.R := by
  rw [← LocalLiftingRing.A.ker_residueMap T]; exact h

theorem rr_eq_zero_of_mem_maximalIdeal {T : CompleteNoetherianLocalAlgebra E} {x : T.R} (h : x ∈ maximalIdeal T.R) : LocalLiftingRing.A.rr T x = 0 := by
  rw [← LocalLiftingRing.A.ker_residueMap T] at h; exact h

theorem rr_unit_ne_zero {T : CompleteNoetherianLocalAlgebra E} (u : T.Rˣ) : LocalLiftingRing.A.rr T (u : T.R) ≠ 0 := fun h => by
  have h1 : LocalLiftingRing.A.rr T ((u : T.R) * ((u⁻¹ : T.Rˣ) : T.R)) = 1 := by rw [Units.mul_inv, map_one]
  rw [map_mul, h, zero_mul] at h1
  exact zero_ne_one h1

abbrev mr (T : CompleteNoetherianLocalAlgebra E) {n : ℕ} : Matrix (Fin n) (Fin n) T.R →+* Matrix (Fin n) (Fin n) (kl l) := (LocalLiftingRing.A.rr T).mapMatrix

theorem matrixReduction_smul₂ (T : CompleteNoetherianLocalAlgebra E) {n : ℕ} (a : T.R) (M : Matrix (Fin n) (Fin n) T.R) :
    mr T (a • M) = LocalLiftingRing.A.rr T a • mr T M := by
  ext i j; simp

theorem mr_eq_zero_of_entries_mem_maximalIdeal {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {M : Matrix (Fin n) (Fin n) T.R}
    (h : ∀ i j, M i j ∈ maximalIdeal T.R) : mr T M = 0 := by
  ext i j; simpa using rr_eq_zero_of_mem_maximalIdeal (h i j)

theorem entry_mem_maximalIdeal_of_reduction_eq_zero {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {M : Matrix (Fin n) (Fin n) T.R} (h : mr T M = 0) (i j : Fin n) :
    M i j ∈ maximalIdeal T.R := mem_maximalIdeal_of_residueMap_eq_zero (by simpa using congrFun (congrFun h i) j)

theorem tw_untwist {k : Fld} {P : Ideal Zb} {T : CompleteNoetherianLocalAlgebra E} {φ₀ φ₁ i : G} {ρ : Rep 2 T.R} {Θ : G → T.Rˣ}
    {d₁ d₂ : G → T.R} {a₀ a₁ α β : OE E} (hc : TaylorWilesSplitCondition k P φ₀ a₀ a₁ T (twistAux₂ Θ ρ) d₁ d₂)
    (hΘ : ∀ g ∈ Ine P ⊓ Gal k, Θ g = 1) (hmul : (ρ φ₁).val = (ρ φ₀).val * (ρ i).val) (hi : i ∈ Ine P ⊓ Gal k)
    (hd1 : LocalLiftingRing.A.rr T (d₁ i) = 1) (hd2 : LocalLiftingRing.A.rr T (d₂ i) = 1)
    (hA : LocalLiftingRing.A.rr T (Θ φ₀ : T.R) * rs E α = rs E a₀) (hA' : LocalLiftingRing.A.rr T (Θ φ₀ : T.R) * rs E β = rs E a₁) :
    TaylorWilesSplitCondition k P φ₁ α β T ρ d₁ d₂ := by
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := hc
  have hin : ∀ g ∈ Ine P ⊓ Gal k, (ρ g).val = d₁ g • e + d₂ g • (1 - e) := fun g hg => by
    have := h4 g hg
    rwa [val_twist_eq_smul₂, hΘ g hg, Units.val_one, one_smul] at this
  refine ⟨e, h1, h2, fun g hg => ?_, hin, ?_⟩
  · have h := h3 g hg
    rw [val_twist_eq_smul₂, smul_mul_assoc, mul_smul_comm] at h
    have h' := congrArg (fun M => (((Θ g)⁻¹ : T.Rˣ) : T.R) • M) h
    simpa only [smul_smul, Units.inv_mul, one_smul] using h'
  · have e0 : mr T ((twistAux₂ Θ ρ φ₀).val - (algebraMap _ T.R a₀ • e + algebraMap _ T.R a₁ • (1 - e))) = 0 :=
      mr_eq_zero_of_entries_mem_maximalIdeal h5
    rw [map_sub, map_add, val_twist_eq_smul₂, matrixReduction_smul₂, matrixReduction_smul₂, matrixReduction_smul₂, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃, ← hA, ← hA', mul_smul, mul_smul,
      ← smul_add, ← smul_sub, smul_eq_zero] at e0
    have e1 : mr T (ρ φ₀).val = rs E α • mr T e + rs E β • mr T (1 - e) := by
      rcases e0 with e0 | e0
      · exact absurd e0 (rr_unit_ne_zero _)
      · exact sub_eq_zero.1 e0
    have e2 : mr T (ρ i).val = 1 := by
      rw [hin i hi, map_add, matrixReduction_smul₂, matrixReduction_smul₂, hd1, hd2, one_smul, one_smul, ← map_add, add_sub_cancel, map_one]
    refine entry_mem_maximalIdeal_of_reduction_eq_zero ?_
    rw [map_sub, hmul, map_mul, e2, mul_one, e1, map_add, matrixReduction_smul₂, matrixReduction_smul₂, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃, sub_self]

theorem matrixReduction_eq_of_isLift {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {ρb : Rep n (kl l)} {ρ : Rep n T.R}
    (h : IsLift E H ρb (maximalIdeal T.R) ρ) {g : G} (hg : g ∈ H) : mr T (ρ g).val = (ρb g).val := by
  ext i j
  obtain ⟨o, h1, h2⟩ := h.red g hg i j
  have := (LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 h1
  simpa [h2] using this

theorem residueMap_trace_eq_trace_reduction {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} (M : Matrix (Fin n) (Fin n) T.R) :
    LocalLiftingRing.A.rr T M.trace = (mr T M).trace := by
  simp [Matrix.trace, map_sum]

theorem rr_det_eq_det_mr {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} (M : Matrix (Fin n) (Fin n) T.R) :
    LocalLiftingRing.A.rr T M.det = (mr T M).det := RingHom.map_det _ _

theorem rs_cyclotomic_frobenius_eq_qq {k : Fld} {P : Ideal Zb} {φ : G} (E : Cf l) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hφ : IsFrob k P φ) : rs E (PolarisedDeformation.integralCyclotomicChar E φ) = (GaloisComparison.qq k P : kl l) := by
  have h : (PolarisedDeformation.integralCyclotomicChar E φ) = ((GaloisComparison.qq k P : ℕ) : OE E) := Subtype.ext (by
    simpa [PolarisedDeformation.integralCyclotomicChar] using LocalLiftingRing.B.eps_frob hP hl hφ)
  rw [h, map_natCast]

theorem rs_epsO_inv_eq_one {g : G} (E : Cf l) (h : rs E (PolarisedDeformation.integralCyclotomicChar E g) = 1) : rs E (PolarisedDeformation.integralCyclotomicChar E g⁻¹) = 1 := by
  have h1 : PolarisedDeformation.integralCyclotomicChar E g * PolarisedDeformation.integralCyclotomicChar E g⁻¹ = 1 := by rw [← PolarisedDeformation.df3.integralCyclotomicChar_mul, mul_inv_cancel, epsO_one]
  have h2 := congrArg (rs E) h1
  rwa [map_mul, h, one_mul, map_one] at h2

theorem tr_of_root {K : Type} [Field K] (B : Matrix (Fin 2) (Fin 2) K) {r s : K} (hd : B.det = 1) (hrs : r * s = 1)
    (h : B.charpoly.IsRoot r) : B.trace = r + s := by
  rw [Polynomial.IsRoot.def, Matrix.charpoly_fin_two] at h
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, hd] at h
  have : (B.trace - (r + s)) * r = 0 := by
    linear_combination (-1 : K) * h - hrs
  rcases mul_eq_zero.1 this with h' | h'
  · exact sub_eq_zero.1 h'
  · rw [h', zero_mul] at hrs; exact absurd hrs zero_ne_one

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial
open AutomorphyLiftingStatement
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def toIntegersAlgClosure (o : OE E) : Ol l := ⟨o, o.2.2⟩

theorem residue_inclusion_eq_residue (o : OE E) : residue (Ol l) (toIntegersAlgClosure o) = rs E o := rfl

theorem ev_sub {X X' H S : Type} [CommRing S] (f : Ol l →+* S) (g : X ⊕ H → S) (z : X' → X) (c : X' → Ol l)
    (Q : MvPolynomial (X' ⊕ H) (Ol l)) :
    MvPolynomial.eval₂ f g (MvPolynomial.bind₁ (Sum.elim (fun i => MvPolynomial.C (c i) * MvPolynomial.X (Sum.inl (z i)))
      (fun h => MvPolynomial.X (Sum.inr h))) Q) =
    MvPolynomial.eval₂ f (Sum.elim (fun i => f (c i) * g (Sum.inl (z i))) (fun h => g (Sum.inr h))) Q := by
  rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]
  congr 1
  funext a
  rcases a with i | h <;> simp

theorem fam_sub {H : Subgroup G} {T : CompleteNoetherianLocalAlgebra E} {n : ℕ} {X X' J : Type} {x : X → T.R} {t : G → T.R}
    {r : J → Rep n (Ol l)} {val : J → X → Ol l} (F : Fam H T n x t r val) (z : X' → X) (c : X' → OE E) :
    Fam H T n (fun i => algebraMap _ T.R (c i) * x (z i)) t r (fun j i => toIntegersAlgClosure (c i) * val j (z i)) := by
  refine ⟨F.fin, F.rep, ?_, fun j a => ?_, F.mt, F.lc⟩
  · intro B _ u v hc Q hQ
    have key := F.clo B u v hc (MvPolynomial.bind₁ (Sum.elim
      (fun i => MvPolynomial.C (toIntegersAlgClosure (c i)) * MvPolynomial.X (Sum.inl (z i))) (fun h => MvPolynomial.X (Sum.inr h))) Q)
      (fun j => by
        have := ev_sub (RingHom.id (Ol l)) (Sum.elim (val j) fun g : H => (r j g).val.trace) z (fun i => toIntegersAlgClosure (c i)) Q
        rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, this, ← hQ j, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
        congr 1)
    rw [ev_sub] at key
    rw [← key]
    congr 1
    funext a
    rcases a with i | h
    · simp only [Sum.elim_inl, map_mul]
      exact congrArg (· * _) (hc (c i)).symm
    · simp
  · have h1 := F.mx j (z a)
    obtain ⟨o, ho⟩ := T.res (algebraMap _ T.R (c a) * x (z a))
    refine ⟨o, ho, ?_⟩
    rw [← (LocalLiftingRing.A.residueMap_eq_iff_sub_mem_maximalIdeal T).2 ho, map_mul, LocalLiftingRing.A.residueMap_algebraMap₃, residueMap_eq_of_isResidue h1, map_mul, residue_inclusion_eq_residue]

def Ent {R : Type} [CommRing R] {n : ℕ} (I : Ideal R) (M : Matrix (Fin n) (Fin n) R) : Prop := ∀ a b, M a b ∈ I

theorem ent_mul {R : Type} [CommRing R] {n : ℕ} {I J : Ideal R} {M N : Matrix (Fin n) (Fin n) R} (h : Ent I M)
    (h' : Ent J N) : Ent (I * J) (M * N) := fun a b => by
  rw [Matrix.mul_apply]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h a k) (h' k b)

theorem ent_top {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : Ent ⊤ M := fun _ _ => trivial

theorem ent_le {R : Type} [CommRing R] {n : ℕ} {I J : Ideal R} (h : I ≤ J) {M : Matrix (Fin n) (Fin n) R}
    (hM : Ent I M) : Ent J M := fun a b => h (hM a b)

theorem ent_pow {R : Type} [CommRing R] {n : ℕ} {I : Ideal R} {M : Matrix (Fin n) (Fin n) R} (h : Ent I M) (k : ℕ) :
    Ent I (M ^ (k + 1)) := by
  rw [pow_succ']
  have := ent_mul h (ent_top (M ^ k))
  rwa [Ideal.mul_top] at this

theorem step {R : Type} [CommRing R] {n : ℕ} {m : Ideal R} (hl : (l : R) ∈ m) {i : ℕ} (hi : 1 ≤ i)
    {x : Matrix (Fin n) (Fin n) R} (hx : Ent (m ^ i) x) : Ent (m ^ (i + 1)) ((x + 1) ^ l - 1) := by
  have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
  have e : (x + 1) ^ l - 1 = ∑ k ∈ Finset.range l, x ^ (k + 1) * ((l.choose (k + 1) : ℕ) : Matrix (Fin n) (Fin n) R) := by
    rw [(Commute.one_right x).add_pow, Finset.sum_range_succ']
    simp
  rw [e]
  intro a b
  rw [Matrix.sum_apply]
  refine Ideal.sum_mem _ fun k hk => ?_
  have hk' : k < l := Finset.mem_range.1 hk
  rw [← nsmul_eq_mul', Matrix.smul_apply, nsmul_eq_mul]
  rcases Nat.lt_or_ge (k + 1) l with h | h
  · obtain ⟨c, hc⟩ := (Fact.out : l.Prime).dvd_choose_self (Nat.succ_ne_zero k) h
    rw [hc, Nat.cast_mul, mul_right_comm, pow_succ']
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hl (ent_pow hx k a b))
  · have hkl : k + 1 = l := by omega
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [hkl, Nat.choose_self, Nat.cast_one, one_mul, ← hkl, show x ^ (k' + 1 + 1) = x * x ^ (k' + 1) from pow_succ' _ _]
    refine ent_le ?_ (ent_mul hx (ent_pow hx k')) a b
    rw [← pow_add]
    exact Ideal.pow_le_pow_right (by omega)

theorem pow_l {R : Type} [CommRing R] {n : ℕ} {m : Ideal R} (hl : (l : R) ∈ m) {N : ℕ} (hN : m ^ N = ⊥)
    {x : Matrix (Fin n) (Fin n) R} (hx : Ent m x) : ∃ b, (x + 1) ^ (l ^ b) = 1 := by
  have key : ∀ i, ∃ b, Ent (m ^ (i + 1)) ((x + 1) ^ (l ^ b) - 1) := by
    intro i
    induction i with
    | zero => exact ⟨0, by simpa using hx⟩
    | succ i ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b + 1, ?_⟩
      have := step hl (by omega) hb
      rwa [sub_add_cancel, ← pow_mul, ← pow_succ] at this
  obtain ⟨b, hb⟩ := key N
  refine ⟨b, sub_eq_zero.1 ?_⟩
  ext a c
  have h1 : m ^ (N + 1) ≤ ⊥ := hN ▸ Ideal.pow_le_pow_right (Nat.le_succ N)
  simpa using h1 (hb a c)

theorem nil_m (T : CompleteNoetherianLocalAlgebra E) (hf : Finite T.R) : ∃ N, (maximalIdeal T.R) ^ N = ⊥ := by
  have : IsArtinianRing T.R := inferInstance
  have h := IsArtinianRing.isNilpotent_jacobson_bot (R := T.R)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at h
  exact h

theorem l_mem (T : CompleteNoetherianLocalAlgebra E) : (l : T.R) ∈ maximalIdeal T.R := by
  have := T.lam (l : OE E) norm_natCast_coefficientRing_lt_one
  simpa using this

theorem pow_l1 (T : CompleteNoetherianLocalAlgebra E) (hf : Finite T.R) {d : T.R} (hd : LocalLiftingRing.A.rr T d = 1) : ∃ b, d ^ (l ^ b) = 1 := by
  obtain ⟨N, hN⟩ := nil_m T hf
  have hm : d - 1 ∈ maximalIdeal T.R := mem_maximalIdeal_of_residueMap_eq_zero (by rw [map_sub, hd, map_one, sub_self])
  obtain ⟨b, hb⟩ := pow_l (n := 1) (l_mem T) hN (x := (d - 1) • (1 : Matrix (Fin 1) (Fin 1) T.R)) (fun a c => by
    rw [Matrix.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_right _ _ hm)
  refine ⟨b, ?_⟩
  have e : (d - 1) • (1 : Matrix (Fin 1) (Fin 1) T.R) + 1 = d • 1 := by
    rw [sub_smul, one_smul, sub_add_cancel]
  rw [e, _root_.smul_pow, one_pow] at hb
  simpa using congrFun (congrFun hb 0) 0

theorem pow_l2 (T : CompleteNoetherianLocalAlgebra E) (hf : Finite T.R) {M : Matrix (Fin 2) (Fin 2) T.R} (hM : mr T M = 1) :
    ∃ b, M ^ (l ^ b) = 1 := by
  obtain ⟨N, hN⟩ := nil_m T hf
  have e : M - 1 + 1 = M := sub_add_cancel _ _
  obtain ⟨b, hb⟩ := pow_l (l_mem T) hN (x := M - 1) (entry_mem_maximalIdeal_of_reduction_eq_zero (by rw [map_sub, hM, map_one, sub_self]))
  exact ⟨b, by rwa [e] at hb⟩

theorem charpoly_eq_of_charpoly_smul_eq {R : Type} [CommRing R] [Nontrivial R] (M : Matrix (Fin 2) (Fin 2) R) {c a b : R} (hc : IsUnit c)
    (h : (c • M).charpoly = (X - C (c * a)) * (X - C (c * b))) : M.charpoly = (X - C a) * (X - C b) := by
  have e1 : ∀ (u v : R), ((X - C u) * (X - C v) : R[X]) = X ^ 2 - C (u + v) * X + C (u * v) := fun u v => by
    simp only [map_add, map_mul]; ring
  have hq : ∀ t d s p : R, (X ^ 2 - C t * X + C d : R[X]) = X ^ 2 - C s * X + C p → t = s ∧ d = p := fun t d s p e => by
    have h1 := congrArg (fun p => coeff p 1) e
    have h0 := congrArg (fun p => coeff p 0) e
    simp [coeff_X, coeff_C, coeff_X_pow] at h1 h0
    exact ⟨h1, h0⟩
  rw [Matrix.charpoly_fin_two, e1] at h
  obtain ⟨h1, h0⟩ := hq _ _ _ _ h
  rw [Matrix.trace_smul, smul_eq_mul, ← mul_add] at h1
  rw [Matrix.det_smul] at h0
  have t := hc.mul_left_cancel h1
  have d : M.det = a * b := by
    apply (hc.pow 2).mul_left_cancel
    simp only [Fintype.card_fin] at h0
    linear_combination h0
  rw [Matrix.charpoly_fin_two, e1, t, d]

theorem isUnit_charpoly_eval_of_residue_eq_one {T : CompleteNoetherianLocalAlgebra E} {M : Matrix (Fin 2) (Fin 2) T.R} {c : kl l} (hM : mr T M = c • 1) {a : T.R}
    (ha : LocalLiftingRing.A.rr T a = 1) (hc : c ≠ 1) : IsUnit (M.charpoly.eval a) := by
  by_contra hn
  have h0 := rr_eq_zero_of_mem_maximalIdeal (show M.charpoly.eval a ∈ maximalIdeal T.R from hn)
  rw [Matrix.charpoly_fin_two] at h0
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, map_add, map_sub, map_mul, map_pow] at h0
  rw [residueMap_trace_eq_trace_reduction, rr_det_eq_det_mr, hM, ha] at h0
  simp at h0
  apply hc
  have h1 : (1 - c) ^ 2 = 0 := by linear_combination h0
  have := pow_eq_zero_iff (two_ne_zero) |>.1 h1
  exact (sub_eq_zero.1 this).symm

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {c : Pc D E'}

theorem principalSeries_at_tame_place (hgu : GaloisIwahoriEigenvectorWeilRep) (hok : D.Ok) (hun : AutomorphicTensorProduct.IsUnramifiedCMField F) {θ : RC F (OE E')} {σ : D.S →+* Ol l}
    {Pi : Cusp F (Fin 4)} {r : Rep 4 (Ol l)} {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hlP : (l : Zb) ∉ P)
    (hcw : cP (E := F) w ≠ w) (hwY : w ∈ D.Yu) (hwc : cP (E := F) w ∈ D.Yu) (hq : qw w ≡ 1 [MOD l])
    (ht : ∀ v y, Valued.v (y - 1) < 1 → θ.loc v y = 1) (hu1 : θ.Unr w) (hu2 : θ.Unr (cP (E := F) w))
    (hcoh : UnitaryTraceFormula.Coh 0 Pi) (hatt : IsAttachedGaloisRep ι Pi r) (hat : AtY ι c θ σ Pi w)
    (oα : Fin 4 → OE E') (β βc : OE E') (hβ : (D.u w : Ql l) * β = 1) (hβc : (D.u (cP (E := F) w) : Ql l) * βc = 1)
    (h0 : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w) * c.ev (algebraMap _ _ (D.u w))) = rs E' (oα 0))
    (h1 : LocalLiftingRing.A.rr c.T (c.eta θ w (D.ϖ w)) * rs E' β = rs E' (oα 1))
    (h2 : LocalLiftingRing.A.rr c.T (((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) : c.T.R) *
      LocalLiftingRing.A.rr c.T (c.ev (algebraMap _ _ (D.u (cP (E := F) w)))) = rs E' (oα 2))
    (h3 : LocalLiftingRing.A.rr c.T (((c.eta θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) : c.T.R) * rs E' βc = rs E' (oα 3))
    (hinj : Function.Injective fun i => rs E' (oα i)) (hnz : ∀ i, rs E' (oα i) ≠ 0) :
    ∃ (κ : Fv w ≃+* Fv (cP (E := F) w)) (cc : Fin 4 → Ql l), (∀ z, Valued.v (κ z) = Valued.v z) ∧
      TameTaylorWilesSystems.PSg w P r (D.ϖ w) (iwahoriCharacterGL4 D θ σ w κ) cc ∧ ∀ i, ‖cc i - ((oα i : OE E') : Ql l)‖ < 1 := by
  obtain ⟨κ, y, hκ, hy0, hyI, hU⟩ := hat
  obtain ⟨U, n1, hk, hN⟩ := hU hwY
  obtain ⟨n2, n3, n4⟩ := hN hu1 hu2 hwc
  have hq1 : ((qw w : ℕ) : kl l) = 1 := q_one E' hq
  have hqr : LocalLiftingRing.A.rr c.T ((qw w : ℕ) : c.T.R) = 1 := by rw [map_natCast]; exact hq1
  obtain ⟨x₁, e₁, r₁⟩ := near_res n1
  obtain ⟨x₂, e₂, r₂⟩ := near_res n2
  obtain ⟨x₃, e₃, r₃⟩ := near_res n3
  obtain ⟨x₄, e₄, r₄⟩ := near_res n4
  have htame := fourCharacters_tame hok ht σ w κ hκ
  have hι : ∀ i, TameTaylorWilesSystems.IsTameChar w (fun z => ι (iwahoriCharacterGL4 D θ σ w κ i z)) := fun i => tame_map (htame i) ι.toRingHom
  have hU0 : U 0 = 1 := by
    have h := hk 0 (by norm_num) (Or.inr ⟨hu1, hu2, hwc⟩)
    have hfs : TameTaylorWilesSystems.firstS 4 0 = (∅ : Finset (Fin 4)) := by simp [TameTaylorWilesSystems.firstS]
    rw [hfs, TameTaylorWilesSystems.ParahoricHeckeTheory.diagonalPowerOnSet_empty, hk0 _ hι hyI] at h
    have h' : (ι (U 0) - 1) • y = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact ι.injective (by rw [map_one]; exact sub_eq_zero.1 h'')
    · exact absurd h'' hy0
  let b₀ : Ol l := ⟨β, β.2.2⟩
  let c₀' : Ol l := ⟨βc, βc.2.2⟩
  have rb : residue (Ol l) b₀ = rs E' β := rfl
  have rc' : residue (Ol l) c₀' = rs E' βc := rfl
  let c₀ : Fin 4 → Ol l := ![x₁, x₂ * b₀, x₃, x₄ * c₀']
  let cc : Fin 4 → Ql l := fun i => (qw w : Ql l) ^ i.val * U (i + 1) / U i
  have hcoe : ∀ i, ((c₀ i : Ol l) : Ql l) = cc i := by
    intro i
    fin_cases i
    · simp [c₀, cc, hU0, e₁]
    · show ((x₂ : Ql l) * (β : Ql l)) = (qw w : Ql l) ^ 1 * U 2 / U 1
      rw [e₂, mul_assoc, hβ]; ring
    · show (x₃ : Ql l) = (qw w : Ql l) ^ 2 * U 3 / U 2
      exact e₃
    · show ((x₄ : Ql l) * (βc : Ql l)) = (qw w : Ql l) ^ 3 * U 4 / U 3
      rw [e₄, mul_assoc, hβc]; ring
  have hres : ∀ i, residue (Ol l) (c₀ i) = rs E' (oα i) := by
    intro i
    fin_cases i
    · show residue (Ol l) x₁ = _
      rw [r₁]; exact h0
    · show residue (Ol l) (x₂ * b₀) = _
      rw [map_mul, r₂, rb, map_mul, hqr, mul_one]; exact h1
    · show residue (Ol l) x₃ = _
      rw [r₃, map_mul, map_mul, map_pow, hqr, one_pow, mul_one]; exact h2
    · show residue (Ol l) (x₄ * c₀') = _
      rw [map_mul, r₄, rc', map_mul, map_pow, hqr, one_pow, mul_one]; exact h3
  have hcc0 : ∀ i, cc i ≠ 0 := fun i h => hnz i (by
    rw [← hres i, show c₀ i = 0 from Subtype.ext (by rw [hcoe i, h]; rfl), map_zero])
  have hUs : ∀ i : Fin 4, U ((i : ℕ) + 1) ≠ 0 := fun i h => hcc0 i (by simp [cc, h])
  have hUne : ∀ j ≤ 4, U j ≠ 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · rw [hU0]; exact one_ne_zero
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      exact hUs ⟨i, by omega⟩
  refine ⟨κ, cc, hκ, hgu l ι F Pi r w P (D.ϖ w) (iwahoriCharacterGL4 D θ σ w κ) y U hun hcoh hatt hO hlP hcw (hok.unif w) htame hy0 hyI
    (fun j hj => ⟨hUne j hj, hk j hj (Or.inr ⟨hu1, hu2, hwc⟩)⟩) (fun i j hij => Or.inr fun e => hij (hinj ?_)), fun i => ?_⟩
  · have e' : ((qw w : ℕ) : Ol l) * c₀ i = c₀ j := Subtype.ext (by
      push_cast; rw [hcoe, hcoe]; exact e)
    have := congrArg (residue (Ol l)) e'
    rw [map_mul, map_natCast, hq1, one_mul, hres, hres] at this
    exact this
  · have h0' : residue (Ol l) (c₀ i - ⟨oα i, (oα i).2.2⟩) = 0 := by
      rw [map_sub, hres, sub_eq_zero]; rfl
    have := LocalLiftingRing.res_iff.1 h0'
    rw [← hcoe i]
    exact this

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem psi_o (hP : PieceHypotheses ι ρb c w₀ X) {w : Pl F} {y : Fv w} (hy : y ≠ 0) :
    ∃ o o' : OE E', ((c.ψ.loc w y : c.T.Rˣ) : c.T.R) = algebraMap _ _ o ∧
      (((c.ψ.loc w y)⁻¹ : c.T.Rˣ) : c.T.R) = algebraMap _ _ o' := by
  obtain ⟨o, ho⟩ := hP.pc.val (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y hy)).2
  obtain ⟨o', ho'⟩ := hP.pc.val ((AutomorphicRepresentationsGL.localIdeleEmbedding₂ w (Units.mk0 y hy)).2)⁻¹
  refine ⟨o, o', ?_, ?_⟩
  · rw [loc_nz _ w hy]; exact ho
  · rw [loc_nz _ w hy, ← map_inv]; exact ho'

theorem residue_ne_zero_of_unit_eq_algebraMap {T : CompleteNoetherianLocalAlgebra E'} {u : T.Rˣ} {o : OE E'} (h : (u : T.R) = algebraMap _ _ o) : rs E' o ≠ 0 := by
  rw [← LocalLiftingRing.A.residueMap_algebraMap₃ T, ← h]; exact rr_unit_ne_zero u

theorem tw_pre (hP : PieceHypotheses ι ρb c w₀ X) {w : Pl F} (hT : TWp D ρb w) (hTc : TWp D ρb (cP (E := F) w)) (α β : OE E')
    (hα : (α : Ql l) = D.u w) (hαβ : α * β = 1) :
    ∃ (u : (OE E')ˣ) (o₁ oc uc βc : OE E'), u ^ 53 = 1 ∧
      ((c.ψ.loc w (D.ϖ w) : c.T.Rˣ) : c.T.R) = algebraMap _ _ o₁ ∧
      (((c.ψ.loc (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) : c.T.R) = algebraMap _ _ oc ∧
      (uc : Ql l) = D.u (cP (E := F) w) ∧ uc * βc = 1 ∧
      (Function.Injective fun i => rs E' ((![o₁ * u * α, o₁ * u * β, oc * uc, oc * βc] : Fin 4 → OE E') i)) ∧
      ∀ i, rs E' ((![o₁ * u * α, o₁ * u * β, oc * uc, oc * βc] : Fin 4 → OE E') i) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := hP.ζ
  have hok := hP.ok
  have hb := hP.big
  have n1 : ((D.ϖ w : (Fv w)ˣ) : Fv w) ≠ 0 := Units.ne_zero _
  have n2 : ((D.ϖ (cP (E := F) w) : (Fv (cP (E := F) w))ˣ) : Fv (cP (E := F) w)) ≠ 0 := Units.ne_zero _
  obtain ⟨o₁, -, h1, -⟩ := psi_o hP n1
  obtain ⟨-, oc, -, h2⟩ := psi_o hP n2
  have he : rs E' o₁ ≠ 0 := residue_ne_zero_of_unit_eq_algebraMap h1
  have hf : rs E' oc ≠ 0 := residue_ne_zero_of_unit_eq_algebraMap h2
  obtain ⟨v, hv⟩ : ∃ v : OE E, D.u (cP (E := F) w) * v = 1 := (hok.un _).exists_right_inv
  let uc : OE E' := ⟨D.u (cP (E := F) w), ⟨hP.le (D.u (cP (E := F) w)).2.1, (D.u (cP (E := F) w)).2.2⟩⟩
  let βc : OE E' := ⟨v, ⟨hP.le v.2.1, v.2.2⟩⟩
  have hucβ : uc * βc = 1 := Subtype.ext (by
    have := congrArg (Subtype.val) hv
    simpa using this)
  have hr12 : rs E' α * rs E' β = 1 := by rw [← map_mul, hαβ, map_one]
  have hs12 : rs E' uc * rs E' βc = 1 := by rw [← map_mul, hucβ, map_one]
  have hr1 : rs E' α ≠ 0 := left_ne_zero_of_mul_eq_one hr12
  have hr2 : rs E' β ≠ 0 := right_ne_zero_of_mul_eq_one hr12
  have hs1 : rs E' uc ≠ 0 := left_ne_zero_of_mul_eq_one hs12
  have hs2 : rs E' βc ≠ 0 := right_ne_zero_of_mul_eq_one hs12
  have hrr : rs E' α ≠ rs E' β := fun h => hT.2.1 (by
    rw [residue_eq_of_coe_eq₃ (E := E) (E' := E') hα.symm, sq]; nth_rewrite 2 [h]; exact hr12)
  have hss : rs E' uc ≠ rs E' βc := fun h => hTc.2.1 (by
    rw [residue_eq_of_coe_eq₃ (E := E) (E' := E') (o' := uc) rfl, sq]; nth_rewrite 2 [h]; exact hs12)
  have hz1 : rs E' ζ ^ 53 = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨a, ha⟩ := ex_a (rs E' ζ) hz1 (rs_ne_one_of_isPrimitiveRoot_53 hζ (by omega))
    {rs E' oc * rs E' uc / (rs E' o₁ * rs E' α), rs E' oc * rs E' uc / (rs E' o₁ * rs E' β),
      rs E' oc * rs E' βc / (rs E' o₁ * rs E' α), rs E' oc * rs E' βc / (rs E' o₁ * rs E' β)} Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have hz0 : rs E' ζ ≠ 0 := fun h => by rw [h] at hz1; simp at hz1
  have hza : rs E' ζ ^ a ≠ 0 := pow_ne_zero _ hz0
  let uz : (OE E')ˣ := (hζ.isUnit (by norm_num)).unit
  have huz : (uz : OE E') = ζ := (hζ.isUnit (by norm_num)).unit_spec
  have hu53 : (uz ^ a) ^ 53 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have : uz ^ 53 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, huz, hζ.pow_eq_one, Units.val_one])
    rw [this, one_pow]
  have hu : rs E' ((uz ^ a : (OE E')ˣ) : OE E') = rs E' ζ ^ a := by
    rw [Units.val_pow_eq_pow_val, huz, map_pow]
  have cross : ∀ x y : kl l, rs E' o₁ * rs E' ζ ^ a * x = rs E' oc * y → x ≠ 0 →
      rs E' ζ ^ a = rs E' oc * y / (rs E' o₁ * x) := fun x y h hx => by
    rw [eq_div_iff (mul_ne_zero he hx), ← h]; ring
  have hmul : ∀ x : OE E', rs E' (o₁ * ((uz ^ a : (OE E')ˣ) : OE E') * x) = rs E' o₁ * rs E' ζ ^ a * rs E' x := fun x => by
    rw [map_mul, map_mul, hu]
  refine ⟨uz ^ a, o₁, oc, uc, βc, hu53, h1, h2, rfl, hucβ, ?_, ?_⟩
  · refine injective_fin_four_of_ne _ ?_ ?_ ?_ ?_ ?_ ?_
    · show rs E' (o₁ * _ * α) ≠ rs E' (o₁ * _ * β)
      rw [hmul, hmul]
      exact fun h => hrr (mul_left_cancel₀ (mul_ne_zero he hza) h)
    · show rs E' (o₁ * _ * α) ≠ rs E' (oc * uc)
      rw [hmul, map_mul]
      exact fun h => a1 (cross _ _ h hr1)
    · show rs E' (o₁ * _ * α) ≠ rs E' (oc * βc)
      rw [hmul, map_mul]
      exact fun h => a3 (cross _ _ h hr1)
    · show rs E' (o₁ * _ * β) ≠ rs E' (oc * uc)
      rw [hmul, map_mul]
      exact fun h => a2 (cross _ _ h hr2)
    · show rs E' (o₁ * _ * β) ≠ rs E' (oc * βc)
      rw [hmul, map_mul]
      exact fun h => a4 (cross _ _ h hr2)
    · show rs E' (oc * uc) ≠ rs E' (oc * βc)
      rw [map_mul, map_mul]
      exact fun h => hss (mul_left_cancel₀ hf h)
  · intro i
    fin_cases i
    · show rs E' (o₁ * _ * α) ≠ 0
      rw [hmul]; exact mul_ne_zero (mul_ne_zero he hza) hr1
    · show rs E' (o₁ * _ * β) ≠ 0
      rw [hmul]; exact mul_ne_zero (mul_ne_zero he hza) hr2
    · show rs E' (oc * uc) ≠ 0
      rw [map_mul]; exact mul_ne_zero hf hs1
    · show rs E' (oc * βc) ≠ 0
      rw [map_mul]; exact mul_ne_zero hf hs2

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem frob_coset {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) {φ φ' : G} (hφ : IsFrob F P φ) {ϖ : (Fv w)ˣ}
    (hϖ : TameTaylorWilesSystems.Unif ϖ) (hφr : TameTaylorWilesSystems.rc w P φ' = ϖ) : φ'⁻¹ * φ⁻¹ ∈ Ine P ⊓ Gal F := by
  have hrc := TameTaylorWilesSystems.T.rc F w P hO
  have h0 : TameTaylorWilesSystems.rc w P φ' ≠ 0 := by rw [hφr]; exact Units.ne_zero _
  have hv1 : Valued.v (TameTaylorWilesSystems.rc w P φ⁻¹) = WithZero.exp (-1 : ℤ) := hrc.2.2.2 φ hφ
  have hv2 : Valued.v (TameTaylorWilesSystems.rc w P φ') = WithZero.exp (-1 : ℤ) := by rw [hφr]; exact hϖ
  have h1 : TameTaylorWilesSystems.rc w P φ⁻¹ ≠ 0 := fun h => by rw [h, map_zero] at hv1; exact WithZero.exp_ne_zero hv1.symm
  have e1 : TameTaylorWilesSystems.rc w P φ'⁻¹ = (TameTaylorWilesSystems.rc w P φ')⁻¹ := (hrc.2.2.1 φ' φ' h0 h0).2
  have h2 : TameTaylorWilesSystems.rc w P φ'⁻¹ ≠ 0 := by rw [e1]; exact inv_ne_zero h0
  have e2 := (hrc.2.2.1 φ'⁻¹ φ⁻¹ h2 h1).1
  have hW' := TameTaylorWilesSystems.ParahoricReciprocityLemmas.mem_of_ne hO h0
  have hWf := TameTaylorWilesSystems.ParahoricReciprocityLemmas.frob_mem hO hφ
  refine TameTaylorWilesSystems.TameInertiaGenerator.mem_I hO (mul_mem (inv_mem hW') (inv_mem hWf)) ?_
  rw [e2, e1, map_mul, map_inv₀, hv1, hv2, inv_mul_cancel₀ WithZero.exp_ne_zero]

theorem qq_eq_qw_of_over {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) : GaloisComparison.qq F P = qw w := by
  rw [GaloisComparison.qq, hO.2, qw, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem det_one (hP : PieceHypotheses ι ρb c w₀ X) {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hlP : (l : Zb) ∉ P)
    (hq : qw w ≡ 1 [MOD l]) {φ : G} (hφ : IsFrob F P φ) : (ρb φ⁻¹).val.det = 1 := by
  have h1 : rs E (PolarisedDeformation.integralCyclotomicChar E φ) = 1 := by
    rw [rs_cyclotomic_frobenius_eq_qq E hO.1 hlP hφ, qq_eq_qw_of_over hO]; exact q_one E hq
  have h2 := hP.res.det φ⁻¹ (inv_mem hφ.1)
  rwa [rs_epsO_inv_eq_one E h1, one_mul] at h2

theorem tw (hadm : AdmEx) (hgf : GaloisFamilyExists) (hq : QuoOf) (hgu : GaloisIwahoriEigenvectorWeilRep) (htw : InertiaCharacterCoordinates) {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)}
    (hP : PieceHypotheses ι ρb c w₀ X) (hco : CoreOut ι ρb c w₀ X ρ Zc) (hXB : Disjoint X D.B) (hZB : Disjoint Zc D.B) :
    ∀ w, TWp D ρb w → TWp D ρb (cP (E := F) w) → ∀ P φ (α β : OE E'), TameTaylorWilesSystems.Ov w P → IsFrob F P φ →
      (α : Ql l) = D.u w → α * β = 1 →
      TaylorWilesSplitCondition F P φ⁻¹ α β c.T ρ (fun g => c.ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => c.ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g))) := by
  intro w hT hTc P φ α β hO hφ hα hαβ
  have hok := hP.ok
  have hwY : w ∈ D.Y := hok.sub.1 hT.1
  have hwcY : cP (E := F) w ∈ D.Y := hok.sub.1 hTc.1
  obtain ⟨-, hcw, hwl⟩ := hok.cj.2 w hwY
  obtain ⟨-, hcwc, hwcl⟩ := hok.cj.2 _ hwcY
  have hlP : (l : Zb) ∉ P := fun h => hwl (mem_placesOver_of_liesOver hO h)
  have hq1 := hok.q w hwY
  have hB : ∀ v ∈ ({w, cP (E := F) w} : Finset (Pl F)), v ∈ D.B := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hok.sub.2.1 hwY
    · exact hok.sub.2.1 hwcY
  have hwX : w ∉ X := fun h => Finset.disjoint_left.1 hXB h (hB w (by simp))
  obtain ⟨u, o₁, oc, uc, βc, hu53, hψ1, hψ2, huc, hucβ, hinj, hnz⟩ := tw_pre hP hT hTc α β hα hαβ
  obtain ⟨d⟩ := run hadm hgf hq hP hco {w, cP (E := F) w} (Zc ∪ D.Y) (chi w u)
    (Finset.disjoint_left.2 fun v hv hvX => Finset.disjoint_left.1 hXB hvX (hB v hv))
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hwl
      · exact hwcl)
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hcw
      · exact hcwc)
    (fun v _ => ⟨53, by norm_num, by norm_num, by have := hP.big; omega, prescribedChar_pow_mul_tame w u 53 hu53 v⟩)
    Finset.subset_union_left Finset.subset_union_right
    (fun v hv => ⟨fun h => Finset.disjoint_left.1 hZB hv (hB v h), fun h => Finset.disjoint_left.1 hZB hv (by
      have := hok.cj.1 _ (hB _ h)
      rwa [show cP (E := F) (cP (E := F) v) = v from AutomorphyLiftingStatement.cPl_cPl v] at this)⟩)
  have hθw : ∀ y, y ≠ 0 → d.θ.loc w y = u ^ vl y := fun y hy =>
    (d.pres w (by simp) y hy).trans (chi_self w u y)
  have hθc : ∀ y, y ≠ 0 → d.θ.loc (cP (E := F) w) y = 1 := fun y hy =>
    (d.pres _ (by simp) y hy).trans (chi_ne u hcw y)
  have hu1 : d.θ.Unr w := fun y hy => by rw [hθw y (v_ne' hy), addValuation_eq_zero_of_valued_eq_one hy, zpow_zero]
  have hu2 : d.θ.Unr (cP (E := F) w) := fun y hy => hθc y (v_ne' hy)
  let oη : OE E' := o₁ * (u : OE E')
  let oα : Fin 4 → OE E' := ![o₁ * u * α, o₁ * u * β, oc * uc, oc * βc]
  have heta : ((c.eta d.θ w (D.ϖ w) : c.T.Rˣ) : c.T.R) = algebraMap _ _ oη := by
    rw [Pc.eta, hθw _ (Units.ne_zero _), vl_uniformizer_eq_one (hok.unif w), zpow_one, Units.val_mul, hψ1, map_mul]; rfl
  have hetac : (((c.eta d.θ (cP (E := F) w) (D.ϖ (cP (E := F) w)))⁻¹ : c.T.Rˣ) : c.T.R) = algebraMap _ _ oc := by
    rw [Pc.eta, hθc _ (Units.ne_zero _), map_one, mul_one]; exact hψ2
  have hβ : (D.u w : Ql l) * β = 1 := by
    rw [← hα]; exact congrArg Subtype.val hαβ
  have hβc : (D.u (cP (E := F) w) : Ql l) * βc = 1 := by
    rw [← huc]; exact congrArg Subtype.val hucβ
  have hps : ∀ j, ∃ (κ : Fv w ≃+* Fv (cP (E := F) w)) (cc : Fin 4 → Ql l), (∀ z, Valued.v (κ z) = Valued.v z) ∧
      TameTaylorWilesSystems.PSg w P (d.r j) (D.ϖ w) (iwahoriCharacterGL4 D d.θ (d.σ j) w κ) cc ∧ ∀ i, ‖cc i - ((oα i : OE E') : Ql l)‖ < 1 := fun j => by
    obtain ⟨Pi, hcoh, -, -, -, haty, hss, -, hfr⟩ := d.gf.pi j
    refine principalSeries_at_tame_place hgu hok hP.res.bs.2.1 hO hlP hcw hT.1 hTc.1 hq1 d.adm.tame hu1 hu2 hcoh
      ⟨d.gf.fam.rep j, hss, hfr⟩ (haty w hwY) oα β βc hβ hβc ?_ ?_ ?_ ?_ hinj hnz
    · rw [map_mul, heta, hP.pc.alg (D.u w) α hα.symm, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl
    · rw [heta, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl
    · rw [hetac, hP.pc.alg (D.u _) uc huc.symm, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl
    · rw [hetac, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl
  have hrc := TameTaylorWilesSystems.T.rc F w P hO
  obtain ⟨φ', hφl, hφr, -, -⟩ := hrc.2.1 (D.ϖ w)
  have hϖ0 : TameTaylorWilesSystems.rc w P φ' ≠ 0 := by rw [hφr]; exact Units.ne_zero _
  have hΘφ : ((d.Θ φ' : c.T.Rˣ) : c.T.R) = algebraMap _ _ oη := by
    rw [d.gf.art.2.2 w P φ' hO hφl hϖ0, hφr]; exact heta
  have hi := frob_coset hO hφ (hok.unif w) hφr
  have hφF : φ' ∈ Gal F := hφl.2
  have hφinv : φ⁻¹ ∈ Gal F := inv_mem hφ.1
  have hρφ : (ρ φ⁻¹).val = (ρ φ').val * (ρ (φ'⁻¹ * φ⁻¹)).val := by
    have := hco.lift.hom φ' hφF _ hi.2
    rw [mul_inv_cancel_left] at this
    rw [this, Units.val_mul]
  have hΘ1 : ∀ g ∈ Ine P ⊓ Gal F, d.Θ g = 1 :=
    eq_one_on_inertia_of_unramified_via_artin d.gf.art hO (eta_one (hP.pc.unr w hwX hwl) hu1)
  have hd : ∀ (k : Fin 2) y, Valued.v y = 1 → LocalLiftingRing.A.rr c.T (c.ev (D.s (D.d w k y))) = 1 := fun k y hy => by
    rw [residueMap_eq_of_isResidue (hP.pc.dia _), hok.one w k y hy]
  have hr12 : rs E' α * rs E' β = 1 := by rw [← map_mul, hαβ, map_one]
  have hunr := (hT.2.2 P φ hO hφ).1
  have hroot := (hT.2.2 P φ hO hφ).2
  rw [residue_eq_of_coe_eq₃ (E := E) (E' := E') hα.symm] at hroot
  have hred : mr c.T (ρ φ').val = (ρb φ⁻¹).val := by
    have a := matrixReduction_eq_of_isLift hco.lift hφinv
    have b := matrixReduction_eq_of_isLift hco.lift hi.2
    rw [hunr _ hi, Units.val_one] at b
    rw [hρφ, map_mul, b, mul_one] at a
    exact a
  have hdet := det_one hP hO hlP hq1 hφ
  have htr := tr_of_root _ hdet hr12 hroot
  have hTr : (twistAux₂ d.Θ ρ φ').val.trace - algebraMap _ c.T.R (oα 0 + oα 1) ∈ maximalIdeal c.T.R := by
    refine mem_maximalIdeal_of_residueMap_eq_zero ?_
    rw [map_sub, val_twist_eq_smul₂, Matrix.trace_smul, smul_eq_mul, map_mul, residueMap_trace_eq_trace_reduction, hred, htr, hΘφ, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃]
    show _ - rs E' (o₁ * u * α + o₁ * u * β) = 0
    rw [map_add, map_mul _ (o₁ * _) α, map_mul _ (o₁ * _) β]
    ring
  have hDet : (twistAux₂ d.Θ ρ φ').val.det - algebraMap _ c.T.R (oα 0 * oα 1) ∈ maximalIdeal c.T.R := by
    refine mem_maximalIdeal_of_residueMap_eq_zero ?_
    rw [map_sub, val_twist_eq_smul₂, Matrix.det_smul, map_mul, rr_det_eq_det_mr, hred, hdet, map_pow, hΘφ, LocalLiftingRing.A.residueMap_algebraMap₃, LocalLiftingRing.A.residueMap_algebraMap₃]
    show _ - rs E' ((o₁ * u * α) * (o₁ * u * β)) = 0
    have hoη : rs E' oη = rs E' o₁ * rs E' (u : OE E') := map_mul _ _ _
    simp only [map_mul, Fintype.card_fin, mul_one, hoη]
    linear_combination (-(rs E' o₁ * rs E' (u : OE E')) ^ 2) * hr12
  have hC := htw l E' F c.T D.S d.J (fun z => c.ev (D.s z)) d.t d.r (fun j => d.σ j) (twistAux₂ d.Θ ρ)
    (conjugateTwistBlock d.s d.Θ d.e ρ) w P φ' (D.ϖ w) oα (fun i g => D.d w i (TameTaylorWilesSystems.rc w P g)) (std hP) d.gf.fam d.blk
    (cont_twist₂ hco.lift.cont d.gf.art.1 d.gf.art.2.1) hO hlP (hok.unif w) hφl hφr hinj (fun j => by
      obtain ⟨κ, cc, -, hps', hn⟩ := hps j
      refine ⟨iwahoriCharacterGL4 D d.θ (d.σ j) w κ, cc, hps', hn, fun g hg => ?_⟩
      have hv := hrc.1 g hg
      exact ⟨by simp [iwahoriCharacterGL4, hu1 _ hv], by simp [iwahoriCharacterGL4, hu1 _ hv]⟩) hTr hDet
  exact tw_untwist hC hΘ1 hρφ hi (hd 0 _ (hrc.1 _ hi)) (hd 1 _ (hrc.1 _ hi))
    (by rw [hΘφ, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl) (by rw [hΘφ, LocalLiftingRing.A.residueMap_algebraMap₃, ← map_mul]; rfl)

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

def sU {w : Pl F} (ϖ : (Fv w)ˣ) (y : Fv w) : Fv w := y * (ϖ : Fv w) ^ (-vl y)

theorem valued_unitPart_eq_one {w : Pl F} {ϖ : (Fv w)ˣ} (h : TameTaylorWilesSystems.Unif ϖ) {y : Fv w} (hy : y ≠ 0) : Valued.v (sU ϖ y) = 1 := by
  have hv : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [sU, map_mul, map_zpow₀, h, ← WithZero.exp_zsmul, vl, neg_neg, smul_eq_mul, mul_neg, mul_one, WithZero.exp_neg,
    WithZero.exp_log hv]
  exact mul_inv_cancel₀ hv

theorem sU_eq_self_of_valuation_eq_one {w : Pl F} (ϖ : (Fv w)ˣ) {y : Fv w} (h : Valued.v y = 1) : sU ϖ y = y := by
  rw [sU, addValuation_eq_zero_of_valued_eq_one h]; simp

theorem sU_mul_of_ne_zero {w : Pl F} (ϖ : (Fv w)ˣ) {y z : Fv w} (hy : y ≠ 0) (hz : z ≠ 0) : sU ϖ (y * z) = sU ϖ y * sU ϖ z := by
  simp only [sU]
  rw [addValuation_mul hy hz, neg_add, zpow_add₀ (Units.ne_zero ϖ)]
  ring

def tameCharacterOfLogarithm (w : Pl F) (ϖ : (Fv w)ˣ) (n : ℕ) (ζ : (OE E')ˣ) (lg : Fv w → ZMod n) (v : Pl F) (y : Fv v) : (OE E')ˣ :=
  if h : v = w then ζ ^ (lg (sU ϖ (h ▸ y))).val else 1

theorem tameCharacterOfLogarithm_self (w : Pl F) (ϖ : (Fv w)ˣ) (n : ℕ) (ζ : (OE E')ˣ) (lg : Fv w → ZMod n) (y : Fv w) :
    tameCharacterOfLogarithm w ϖ n ζ lg w y = ζ ^ (lg (sU ϖ y)).val := dif_pos rfl

theorem tameCharacterOfLogarithm_of_ne {w v : Pl F} (ϖ : (Fv w)ˣ) (n : ℕ) (ζ : (OE E')ˣ) (lg : Fv w → ZMod n) (h : v ≠ w) (y : Fv v) :
    tameCharacterOfLogarithm w ϖ n ζ lg v y = 1 := dif_neg h

theorem chiR_mul_and_eq_one_near_one (w : Pl F) {ϖ : (Fv w)ˣ} (hϖ : TameTaylorWilesSystems.Unif ϖ) (n : ℕ) [NeZero n] (ζ : (OE E')ˣ) (hζ : ζ ^ n = 1) (lg : Fv w → ZMod n)
    (hadd : ∀ x y, Valued.v x = 1 → Valued.v y = 1 → lg (x * y) = lg x + lg y)
    (hone : ∀ x, Valued.v (x - 1) < 1 → lg x = 0) (v : Pl F) :
    (∀ y, tameCharacterOfLogarithm w ϖ n ζ lg v y ^ n = 1) ∧
      (∀ y z, y ≠ 0 → z ≠ 0 → tameCharacterOfLogarithm w ϖ n ζ lg v (y * z) = tameCharacterOfLogarithm w ϖ n ζ lg v y * tameCharacterOfLogarithm w ϖ n ζ lg v z) ∧
      ∀ y, Valued.v (y - 1) < 1 → tameCharacterOfLogarithm w ϖ n ζ lg v y = 1 := by
  by_cases h : v = w
  · subst h
    refine ⟨fun y => ?_, fun y z hy hz => ?_, fun y hy => ?_⟩
    · rw [tameCharacterOfLogarithm_self, ← pow_mul, mul_comm, pow_mul, hζ, one_pow]
    · rw [tameCharacterOfLogarithm_self, tameCharacterOfLogarithm_self, tameCharacterOfLogarithm_self, sU_mul_of_ne_zero ϖ hy hz, hadd _ _ (valued_unitPart_eq_one hϖ hy) (valued_unitPart_eq_one hϖ hz), ZMod.val_add,
        ← pow_add, ← pow_eq_pow_mod _ hζ]
    · rw [tameCharacterOfLogarithm_self, sU_eq_self_of_valuation_eq_one ϖ (v_unit hy), hone y hy, ZMod.val_zero, pow_zero]
  · simp [tameCharacterOfLogarithm_of_ne ϖ n ζ lg h]

theorem residue_primitiveRoot_ne_one {ζ : OE E'} {n : ℕ} (hn : n.Prime) (hnl : n ≠ l) (hζ : IsPrimitiveRoot ζ n) : rs E' ζ ≠ 1 := by
  have := charP_kl' E'
  intro h
  have h0 := hζ.geom_sum_eq_zero hn.one_lt
  have h1 := congrArg (rs E') h0
  simp only [map_sum, map_pow, h, one_pow, Finset.sum_const, Finset.card_range, map_zero, nsmul_eq_mul, mul_one] at h1
  have h2 : l ∣ n := (CharP.cast_eq_zero_iff (kl l) l n).1 h1
  exact hnl ((Nat.prime_dvd_prime_iff_eq Fact.out hn).1 h2).symm

theorem conjPlace_ne_of_splitsCompletely (hL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F) {v : Pl F} (hv : v ∈ UnitaryTraceFormula.ovP F l) :
    cP (E := F) v ≠ v := by
  obtain ⟨P, o⟩ := QuaternionJacquetLanglands.UnitaryDatumLevels.exists_prime_over_place₃ v
  have hlP : (l : Zb) ∈ P := by
    have h : (l : 𝓞 F) ∈ v.asIdeal := hv
    rw [← o.2, Ideal.under_def, Ideal.mem_comap, map_natCast] at h
    exact h
  exact (QuaternionJacquetLanglands.UnitaryDatumLevels.spl_iff o).1 fun g hg => hL P o.1 hlP hg.1

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem charpoly_eq_prod_four_of_gen {r : Rep 4 (Ol l)} {g : G} {a : Fin 4 → Ol l}
    (h : (gen r g).val.charpoly = ∏ i, (Polynomial.X - C ((a i : Ol l) : Ql l))) :
    (r g).val.charpoly = (Polynomial.X - C (a 0)) * (Polynomial.X - C (a 1)) * (Polynomial.X - C (a 2)) *
      (Polynomial.X - C (a 3)) := by
  apply Polynomial.map_injective (algebraMap (Ol l) (Ql l)) Subtype.val_injective
  have e : (r g).val.charpoly.map (algebraMap (Ol l) (Ql l)) = (gen r g).val.charpoly :=
    (Matrix.charpoly_map _ _).symm
  rw [e, h, Fin.prod_univ_four]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rfl

theorem inv_res {e : Ol l} (h : residue (Ol l) e = 1) :
    ∃ b : Ol l, residue (Ol l) b = 1 ∧ (b : Ql l) = (e : Ql l)⁻¹ := by
  have hu : IsUnit e := by
    by_contra hn
    have := (residue_eq_zero_iff e).2 hn
    rw [h] at this; exact one_ne_zero this
  obtain ⟨u, rfl⟩ := hu
  refine ⟨((u⁻¹ : (Ol l)ˣ) : Ol l), ?_, ?_⟩
  · have h1 : residue (Ol l) (u : Ol l) * residue (Ol l) ((u⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rwa [h, one_mul] at h1
  · refine eq_inv_of_mul_eq_one_left ?_
    have := congrArg (Subtype.val) (Units.inv_mul u)
    exact this

theorem norm_coe_integer_le_one₂ (x : Ol l) : ‖(x : Ql l)‖ ≤ 1 :=
  (LocalLiftingRing.mem_coefficientRing_iff (E := ⊤).1 ⟨by simp, x.2⟩).2

theorem nrm_one {x y : Ol l} (h : residue (Ol l) x ≠ residue (Ol l) y) : ‖(x : Ql l) - y‖ = 1 := by
  have h1 : ¬ ‖((x - y : Ol l) : Ql l)‖ < 1 := fun h' => h (sub_eq_zero.1 (by rw [← map_sub]; exact LocalLiftingRing.res_iff.2 h'))
  exact le_antisymm (norm_coe_integer_le_one₂ (x - y)) (not_lt.1 h1)

def onU {w : Pl F} (f : Fv w → Ql l) : Fv w → Ql l := fun y => if Valued.v y = 1 then f y else 1

theorem onUnits_apply_of_valued_eq_one {w : Pl F} (f : Fv w → Ql l) {y : Fv w} (h : Valued.v y = 1) : onU f y = f y := if_pos h

theorem isTameChar_onUnits {w : Pl F} {f : Fv w → Ql l} (h : TameTaylorWilesSystems.IsTameChar w f) : TameTaylorWilesSystems.IsTameChar w (onU f) := by
  refine ⟨by rw [onUnits_apply_of_valued_eq_one f (map_one _)]; exact h.1, fun x y hx hy => ?_, fun x hx => ?_⟩
  · rw [onUnits_apply_of_valued_eq_one f (by rw [map_mul, hx, hy, one_mul]), onUnits_apply_of_valued_eq_one f hx, onUnits_apply_of_valued_eq_one f hy, h.2.1 x y hx hy]
  · rw [onUnits_apply_of_valued_eq_one f (v_unit hx)]; exact h.2.2 x hx

theorem res_d {J : Type} {r : J → Rep 4 (Ol l)} {σ : J → D.S →+* Ol l} {t : G → c.T.R} (hok : D.Ok)
    (hd : ∀ z, Rsd c.T (c.ev (D.s z)) (rs E (D.e z)))
    (hf : Fam (Gal F) c.T 4 (fun z : D.S => c.ev (D.s z)) t r fun j => σ j) (j : J) (v : Pl F) (i : Fin 2) {y : Fv v}
    (hy : Valued.v y = 1) : residue (Ol l) (σ j (D.d v i y)) = 1 := by
  rw [← residueMap_eq_of_isResidue (hf.mx j _), residueMap_eq_of_isResidue (hd _), hok.one v i y hy]

theorem borelCharacter_congr_on_iwahori {w : Pl F} {a : ℕ} {A : Type} [CommRing A] {χ χ' : Fin a → Fv w → A}
    (h : ∀ j y, Valued.v y = 1 → χ j y = χ' j y) {g : TameTaylorWilesSystems.Gv w a} (hg : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w a) :
    TameTaylorWilesSystems.chB w (fun i => i.val) χ g = TameTaylorWilesSystems.chB w (fun i => i.val) χ' g :=
  Finset.prod_congr rfl fun j _ => h j _ (TameTaylorWilesSystems.ParahoricHeckeTheory.valued_blockDet_eq_one (by rw [← TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq]; exact hg) j)

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem roots_j (hiw : GaloisInertiaSeparatedBlocks) (hL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F)
    (hP : PieceHypotheses ι ρb c w₀ X) {ρ : Rep 2 c.T.R} {Z Av : Finset (Pl F)} {χ : ∀ w : Pl F, Fv w → (OE E')ˣ}
    (d : GaloisFamilyData ι c w₀ X ρ Z Av χ) {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hlP : (l : Zb) ∉ P) (hwY : w ∈ D.Y)
    (hθc : ∀ y, y ≠ 0 → d.θ.loc (cP (E := F) w) y = 1) {y₀ : Fv w} (hy₀ : Valued.v y₀ = 1)
    (hz : rs E' (d.θ.loc w y₀ : OE E') ≠ 1) (j : d.J) :
    ∀ g ∈ Ine P ⊓ Gal F, ∃ b₂ b₃ : Ol l, residue (Ol l) b₂ = 1 ∧ residue (Ol l) b₃ = 1 ∧ (d.r j g).val.charpoly =
      (Polynomial.X - C (toIntegersAlgClosure (d.θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') * d.σ j (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) *
      (Polynomial.X - C (toIntegersAlgClosure (d.θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') * d.σ j (D.d w 1 (TameTaylorWilesSystems.rc w P g)))) *
      (Polynomial.X - C b₂) * (Polynomial.X - C b₃) := by
  have hok := hP.ok
  obtain ⟨-, hcw, hwl⟩ := hok.cj.2 w hwY
  obtain ⟨Pi, hcoh, hsi, hsph, -, hat, hss, -, hfr⟩ := d.gf.pi j
  obtain ⟨κ, yv, hκ, hy0, hyI, -⟩ := hat w hwY
  have hres : ∀ (v : Pl F) (i : Fin 2) (y : Fv v), Valued.v y = 1 → residue (Ol l) (d.σ j (D.d v i y)) = 1 :=
    fun v i y hy => res_d hok hP.pc.dia d.gf.fam j v i hy
  let ψ : Fin 4 → Fv w → Ql l := fun i => onU (iwahoriCharacterGL4 D d.θ (d.σ j) w κ i)
  have htame : ∀ i, TameTaylorWilesSystems.IsTameChar w (ψ i) := fun i => isTameChar_onUnits (fourCharacters_tame hok d.adm.tame (d.σ j) w κ hκ i)
  have hA : ∀ (z : Fv w), Valued.v z = 1 → ∀ i : Fin 2, ∃ a : Ol l,
      residue (Ol l) a = rs E' (d.θ.loc w z : OE E') ∧ a = toIntegersAlgClosure (d.θ.loc w z : OE E') * d.σ j (D.d w i z) := fun z hz' i =>
    ⟨_, by rw [map_mul, hres w i z hz', mul_one, residue_inclusion_eq_residue], rfl⟩
  have hB : ∀ (z : Fv w), Valued.v z = 1 → ∀ i : Fin 2, ∃ b : Ol l, residue (Ol l) b = 1 ∧ (b : Ql l) =
      ((((d.θ.loc _ (κ z) : (OE E')ˣ) : OE E') : Ql l) * d.σ j (D.d _ i (κ z)))⁻¹ := fun z hz' i => by
    have hκz : Valued.v (κ z) = 1 := by rw [hκ, hz']
    obtain ⟨b, hb, hbe⟩ := inv_res (hres _ i _ hκz)
    refine ⟨b, hb, ?_⟩
    rw [hθc _ (v_ne' hκz), hbe]
    simp
  have hψ0 : ∀ z, Valued.v z = 1 → ψ 0 z = ((toIntegersAlgClosure (d.θ.loc w z : OE E') * d.σ j (D.d w 0 z) : Ol l) : Ql l) := fun z hz' =>
    onUnits_apply_of_valued_eq_one _ hz'
  have hψ1 : ∀ z, Valued.v z = 1 → ψ 1 z = ((toIntegersAlgClosure (d.θ.loc w z : OE E') * d.σ j (D.d w 1 z) : Ol l) : Ql l) := fun z hz' =>
    onUnits_apply_of_valued_eq_one _ hz'
  have hψ2 : ∀ z, Valued.v z = 1 → ψ 2 z = ((((d.θ.loc _ (κ z) : (OE E')ˣ) : OE E') : Ql l) * d.σ j (D.d _ 1 (κ z)))⁻¹ :=
    fun z hz' => onUnits_apply_of_valued_eq_one _ hz'
  have hψ3 : ∀ z, Valued.v z = 1 → ψ 3 z = ((((d.θ.loc _ (κ z) : (OE E')ˣ) : OE E') : Ql l) * d.σ j (D.d _ 0 (κ z)))⁻¹ :=
    fun z hz' => onUnits_apply_of_valued_eq_one _ hz'
  have hnorm : ∀ i z, ‖ψ i z‖ ≤ 1 := by
    intro i z
    by_cases hz' : Valued.v z = 1
    · fin_cases i
      · show ‖ψ 0 z‖ ≤ 1
        rw [hψ0 z hz']; exact norm_coe_integer_le_one₂ _
      · show ‖ψ 1 z‖ ≤ 1
        rw [hψ1 z hz']; exact norm_coe_integer_le_one₂ _
      · show ‖ψ 2 z‖ ≤ 1
        obtain ⟨b, -, hb⟩ := hB z hz' 1
        rw [hψ2 z hz', ← hb]; exact norm_coe_integer_le_one₂ _
      · show ‖ψ 3 z‖ ≤ 1
        obtain ⟨b, -, hb⟩ := hB z hz' 0
        rw [hψ3 z hz', ← hb]; exact norm_coe_integer_le_one₂ _
    · have : ψ i z = 1 := if_neg hz'
      rw [this, norm_one]
  have hsep : ∀ i j' : Fin 4, i.val < 2 → 2 ≤ j'.val → ∃ z, Valued.v z = 1 ∧ ‖ψ i z - ψ j' z‖ = 1 := by
    have hlo : ∀ i : Fin 4, i.val < 2 → ∃ a : Ol l, residue (Ol l) a = rs E' (d.θ.loc w y₀ : OE E') ∧ ψ i y₀ = a := by
      intro i hi
      fin_cases i
      · obtain ⟨a, ha, e⟩ := hA y₀ hy₀ 0
        exact ⟨a, ha, by rw [e]; exact hψ0 y₀ hy₀⟩
      · obtain ⟨a, ha, e⟩ := hA y₀ hy₀ 1
        exact ⟨a, ha, by rw [e]; exact hψ1 y₀ hy₀⟩
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    have hhi : ∀ i : Fin 4, 2 ≤ i.val → ∃ b : Ol l, residue (Ol l) b = 1 ∧ ψ i y₀ = b := by
      intro i hi
      fin_cases i
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
      · obtain ⟨b, hb, e⟩ := hB y₀ hy₀ 1
        exact ⟨b, hb, by rw [e]; exact hψ2 y₀ hy₀⟩
      · obtain ⟨b, hb, e⟩ := hB y₀ hy₀ 0
        exact ⟨b, hb, by rw [e]; exact hψ3 y₀ hy₀⟩
    intro i j' hi hj'
    obtain ⟨a, ha, ea⟩ := hlo i hi
    obtain ⟨b, hb, eb⟩ := hhi j' hj'
    exact ⟨y₀, hy₀, by rw [ea, eb]; exact nrm_one (by rw [ha, hb]; exact hz)⟩
  have hmem : yv ∈ TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (ψ i z)) :=
    (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso _).2 fun u hu => by
      rw [← borelCharacter_congr_on_iwahori (χ := fun i z => ι (iwahoriCharacterGL4 D d.θ (d.σ j) w κ i z)) (fun i y hy => by
        show _ = ι (onU _ y)
        rw [onUnits_apply_of_valued_eq_one _ hy]) hu]
      exact (TameTaylorWilesSystems.IwahoriCharacters.mem_Iso _).1 hyI u hu
  have hIso : TameTaylorWilesSystems.Iso (Pi.loc w).π (TameTaylorWilesSystems.IwahoriSubgroup₃ w 4) (TameTaylorWilesSystems.chB w (fun i => i.val) fun i z => ι (ψ i z)) ≠ ⊥ := fun hb => by
    rw [hb] at hmem; exact hy0 ((Submodule.mem_bot _).1 hmem)
  have hS : ∃ S : Finset (Pl F), ∀ v ∉ S, (Pi.loc v).Sph := ⟨D.Y ∪ X ∪ d.R ∪ {w₀, cP (E := F) w₀}, fun v hv => by
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hv
    exact hsph v (by simp [h1, h2, h3]) h4 h5⟩
  have hC := hiw l ι F Pi (d.r j) w P ψ (by have := hP.big; omega) hP.res.bs.1 hP.res.bs.2.1
    (fun v hv => conjPlace_ne_of_splitsCompletely hL hv) hcoh hsi hS ⟨d.gf.fam.rep j, hss, hfr⟩ hO hlP hcw (hok.q w hwY) htame hnorm hsep hIso
  intro g hg
  have hv := (TameTaylorWilesSystems.T.rc F w P hO).1 g hg
  obtain ⟨b₂, hb₂, e₂⟩ := hB _ hv 1
  obtain ⟨b₃, hb₃, e₃⟩ := hB _ hv 0
  refine ⟨b₂, b₃, hb₂, hb₃, ?_⟩
  refine charpoly_eq_prod_four_of_gen (r := d.r j) (a := ![_, _, b₂, b₃]) ((hC g hg).trans (Finset.prod_congr rfl fun i _ => ?_))
  fin_cases i
  · show _ - C (ψ 0 _) = _
    rw [hψ0 _ hv]; rfl
  · show _ - C (ψ 1 _) = _
    rw [hψ1 _ hv]; rfl
  · show _ - C (ψ 2 _) = _
    rw [hψ2 _ hv, ← e₂]; rfl
  · show _ - C (ψ 3 _) = _
    rw [hψ3 _ hv, ← e₃]; rfl

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem ih_step (hih2 : IhOf2) (hiw : GaloisInertiaSeparatedBlocks) (hL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F)
    (hP : PieceHypotheses ι ρb c w₀ X) {ρ : Rep 2 c.T.R} {Zc Z Av : Finset (Pl F)} {χ : ∀ w : Pl F, Fv w → (OE E')ˣ}
    (hco : CoreOut ι ρb c w₀ X ρ Zc) (d : GaloisFamilyData ι c w₀ X ρ Z Av χ) {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P)
    (hlP : (l : Zb) ∉ P) (hwY : w ∈ D.Y) (hwX : w ∉ X) (hθc : ∀ y, y ≠ 0 → d.θ.loc (cP (E := F) w) y = 1)
    {y₀ : Fv w} (hy₀ : Valued.v y₀ = 1) (hz : rs E' (d.θ.loc w y₀ : OE E') ≠ 1)
    (hρ1 : ∀ g ∈ Ine P ⊓ Gal F, ρb g = 1) {g : G} (hg : g ∈ Ine P ⊓ Gal F)
    (hzg : rs E' (d.θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') ≠ 1) :
    (ρ g).val.charpoly = (Polynomial.X - C (c.ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g))))) *
      (Polynomial.X - C (c.ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g))))) := by
  have hok := hP.ok
  obtain ⟨-, -, hwl⟩ := hok.cj.2 w hwY
  have hv := (TameTaylorWilesSystems.T.rc F w P hO).1 g hg
  set c0 : (OE E')ˣ := d.θ.loc w (TameTaylorWilesSystems.rc w P g) with hc0
  have hl : g ∈ loc F P := ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  have hΘ : ((d.Θ g : c.T.Rˣ) : c.T.R) = algebraMap _ _ (c0 : OE E') := by
    rw [d.gf.art.2.2 w P g hO hl (v_ne hv), Pc.eta, hP.pc.unr w hwX hwl _ hv, one_mul]; rfl
  have hF := fam_sub d.gf.fam (fun i : Fin 2 => D.d w i (TameTaylorWilesSystems.rc w P g)) (fun _ => (c0 : OE E'))
  have hC := hih2 l E' F c.T (Fin 2) d.J _ d.t d.r _ (twistAux₂ d.Θ ρ) (conjugateTwistBlock d.s d.Θ d.e ρ) g (fun i => i) 1 (std hP) hF
    d.blk hg.2 (fun j => by
      obtain ⟨b₂, b₃, h2, h3, e⟩ := roots_j hiw hL hP d hO hlP hwY hθc hy₀ hz j g hg
      exact ⟨b₂, b₃, h2, h3, e⟩)
    (fun i j => by
      rw [map_mul, residue_inclusion_eq_residue, res_d hok hP.pc.dia d.gf.fam j w i hv, mul_one]; exact hzg)
    (fun o ho => by
      refine isUnit_charpoly_eval_of_residue_eq_one (c := rs E' (c0 : OE E')) ?_ (by rw [LocalLiftingRing.A.residueMap_algebraMap₃, ho]) hzg
      rw [val_twist_eq_smul₂, matrixReduction_smul₂, matrixReduction_eq_of_isLift hco.lift hg.2, hρ1 g hg, hΘ, LocalLiftingRing.A.residueMap_algebraMap₃, Units.val_one])
  rw [val_twist_eq_smul₂, hΘ] at hC
  exact charpoly_eq_of_charpoly_smul_eq _ (c0.isUnit.map _) hC

theorem hom_pow {M : Type} [Monoid M] {H : Subgroup G} {r : G → M} (h : IsHom H r) (h1 : r 1 = 1) {g : G}
    (hg : g ∈ H) : ∀ k : ℕ, r (g ^ k) = r g ^ k
  | 0 => by rw [pow_zero, pow_zero, h1]
  | k + 1 => by rw [pow_succ, h _ (pow_mem hg k) _ hg, hom_pow h h1 hg k, pow_succ]

theorem tame_pow {A : Type} [CommRing A] {w : Pl F} {f : Fv w → A} (h : TameTaylorWilesSystems.IsTameChar w f) {y : Fv w}
    (hy : Valued.v y = 1) : ∀ k : ℕ, Valued.v (y ^ k) = 1 ∧ f (y ^ k) = f y ^ k
  | 0 => by simp [h.1]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := tame_pow h hy k
    refine ⟨by rw [pow_succ, map_mul, h1, hy, one_mul], ?_⟩
    rw [pow_succ, h.2.1 _ _ h1 hy, h2, pow_succ]

theorem loc_pow {A : Type} [CommRing A] (η : RC F A) (w : Pl F) {y : Fv w} (hy : y ≠ 0) :
    ∀ k : ℕ, η.loc w (y ^ k) = η.loc w y ^ k
  | 0 => by rw [pow_zero, pow_zero, loc_one]
  | k + 1 => by rw [pow_succ, loc_mul η w (pow_ne_zero _ hy) hy, loc_pow η w hy k, pow_succ]

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical
open AutomorphicRepresentationsGL (Cusp)
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)

noncomputable section
namespace LocalGlobalTorsion.T.IwahoriTameCharacter₂
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]
  {D : PGL2HeckeData F E} {ρb : Rep 2 (kl l)} {c : Pc D E'} {w₀ : Pl F} {X : Finset (Pl F)}

theorem ih (hadm : AdmEx) (hgf : GaloisFamilyExists) (hq : QuoOf) (hih2 : IhOf2) (hiw : GaloisInertiaSeparatedBlocks)
    (hL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F) {ρ : Rep 2 c.T.R} {Zc : Finset (Pl F)}
    (hP : PieceHypotheses ι ρb c w₀ X) (hY : PcY D E') (hco : CoreOut ι ρb c w₀ X ρ Zc) (hXB : Disjoint X D.B)
    (hZB : Disjoint Zc D.B) :
    ∀ w ∈ D.Y, (∀ P, TameTaylorWilesSystems.Ov w P ∨ TameTaylorWilesSystems.Ov (cP (E := F) w) P → ∀ g ∈ loc F P, ρb g = 1) →
      (∃ n : ℕ, n.Prime ∧ n ≠ l ∧ 2 < n ∧ qw w ≡ 1 [MOD n]) → ∀ P, TameTaylorWilesSystems.Ov w P →
      Ihc F P ρ (fun g => c.ev (D.s (D.d w 0 (TameTaylorWilesSystems.rc w P g)))) fun g => c.ev (D.s (D.d w 1 (TameTaylorWilesSystems.rc w P g))) := by
  intro w hwY hρb ⟨n, hnp, hnl, h2n, hqn⟩ P hO
  have hok := hP.ok
  obtain ⟨hwcY, hcw, hwl⟩ := hok.cj.2 w hwY
  obtain ⟨-, hcwc, hwcl⟩ := hok.cj.2 _ hwcY
  have hlP : (l : Zb) ∉ P := fun h => hwl (mem_placesOver_of_liesOver hO h)
  have hB : ∀ v ∈ ({w, cP (E := F) w} : Finset (Pl F)), v ∈ D.B := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hok.sub.2.1 hwY
    · exact hok.sub.2.1 hwcY
  have hwX : w ∉ X := fun h => Finset.disjoint_left.1 hXB h (hB w (by simp))
  obtain ⟨ζ, hζ⟩ := hY w hwY n hnp hnl h2n hqn
  have : NeZero n := ⟨hnp.ne_zero⟩
  have : Fact n.Prime := ⟨hnp⟩
  have : Fact (1 < n) := ⟨hnp.one_lt⟩
  have hq1 : 1 ≤ qw w := by
    rcases Nat.eq_zero_or_pos (qw w) with h | h
    · rw [h] at hqn
      have := (Nat.modEq_zero_iff_dvd.1 hqn.symm)
      exact absurd (Nat.dvd_one.1 this) hnp.one_lt.ne'
    · exact h
  have hdiv : n ∣ qw w - 1 := (Nat.modEq_iff_dvd' hq1).1 hqn.symm
  obtain ⟨lg, hadd, hone, hsurj⟩ := TameTaylorWilesSystems.TaylorWilesLevels.tameLog F w n hnp.pos hdiv
  let uz : (OE E')ˣ := (hζ.isUnit hnp.ne_zero).unit
  have huz : (uz : OE E') = ζ := (hζ.isUnit hnp.ne_zero).unit_spec
  have hun : uz ^ n = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, huz, hζ.pow_eq_one, Units.val_one])
  have hϖ := hok.unif w
  obtain ⟨d⟩ := run hadm hgf hq hP hco {w, cP (E := F) w} (Zc ∪ D.Y) (tameCharacterOfLogarithm w (D.ϖ w) n uz lg)
    (Finset.disjoint_left.2 fun v hv hvX => Finset.disjoint_left.1 hXB hvX (hB v hv))
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hwl
      · exact hwcl)
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hcw
      · exact hcwc)
    (fun v _ => ⟨n, hnp, by omega, hnl, chiR_mul_and_eq_one_near_one w hϖ n uz hun lg hadd hone v⟩)
    Finset.subset_union_left Finset.subset_union_right
    (fun v hv => ⟨fun h => Finset.disjoint_left.1 hZB hv (hB v h), fun h => Finset.disjoint_left.1 hZB hv (by
      have := hok.cj.1 _ (hB _ h)
      rwa [show cP (E := F) (cP (E := F) v) = v from AutomorphyLiftingStatement.cPl_cPl v] at this)⟩)
  have hθc : ∀ y, y ≠ 0 → d.θ.loc (cP (E := F) w) y = 1 := fun y hy =>
    (d.pres _ (by simp) y hy).trans (tameCharacterOfLogarithm_of_ne _ n uz lg hcw y)
  obtain ⟨y₀, hy₀, hly⟩ := hsurj 1
  have hθ0 : d.θ.loc w y₀ = uz := by
    rw [d.pres w (by simp) y₀ (v_ne' hy₀), tameCharacterOfLogarithm_self, sU_eq_self_of_valuation_eq_one _ hy₀, hly, ZMod.val_one, pow_one]
  have hzne : rs E' ζ ≠ 1 := residue_primitiveRoot_ne_one hnp hnl hζ
  have hz : rs E' (d.θ.loc w y₀ : OE E') ≠ 1 := by rw [hθ0, huz]; exact hzne
  have hrc := TameTaylorWilesSystems.T.rc F w P hO
  obtain ⟨h, hhl, hhr, hhI, -⟩ := hrc.2.1 (Units.mk0 y₀ (v_ne' hy₀))
  have hh : h ∈ Ine P ⊓ Gal F := ⟨hhI hy₀, hhl.2⟩
  have hρ1 : ∀ g ∈ Ine P ⊓ Gal F, ρb g = 1 := fun g hg =>
    hρb P (Or.inl hO) g ⟨Ideal.inertia_le_stabilizer P hg.1, hg.2⟩
  have hfin := hP.pc.fin
  have hmr : mr c.T (ρ h).val = 1 := by rw [matrixReduction_eq_of_isLift hco.lift hh.2, hρ1 h hh, Units.val_one]
  have hd : ∀ (k : Fin 2), LocalLiftingRing.A.rr c.T (c.ev (D.s (D.d w k y₀))) = 1 := fun k => by
    rw [residueMap_eq_of_isResidue (hP.pc.dia _), hok.one w k y₀ hy₀]
  obtain ⟨b₁, e₁⟩ := pow_l2 c.T hfin hmr
  obtain ⟨b₂, e₂⟩ := pow_l1 c.T hfin (hd 0)
  obtain ⟨b₃, e₃⟩ := pow_l1 c.T hfin (hd 1)
  set N := l ^ (b₁ + b₂ + b₃) with hN
  have f₁ : (ρ h).val ^ N = 1 := by
    rw [hN, show b₁ + b₂ + b₃ = b₁ + (b₂ + b₃) by ring, pow_add, pow_mul, e₁, one_pow]
  have f₂ : c.ev (D.s (D.d w 0 y₀)) ^ N = 1 := by
    rw [hN, show b₁ + b₂ + b₃ = b₂ + (b₁ + b₃) by ring, pow_add, pow_mul, e₂, one_pow]
  have f₃ : c.ev (D.s (D.d w 1 y₀)) ^ N = 1 := by
    rw [hN, show b₁ + b₂ + b₃ = b₃ + (b₁ + b₂) by ring, pow_add, pow_mul, e₃, one_pow]
  have hρN : ρ (h ^ N) = 1 := by
    rw [hom_pow hco.lift.hom (hom_one' hco.lift.hom) hh.2 N]
    exact Units.ext (by rw [Units.val_pow_eq_pow_val, f₁, Units.val_one])
  have hW : h ∈ (TameTaylorWilesSystems.ParahoricReciprocityLemmas.pt hO).W := TameTaylorWilesSystems.ParahoricReciprocityLemmas.mem_of_ne hO (by rw [hhr]; exact v_ne' hy₀)
  have hrcN : TameTaylorWilesSystems.rc w P (h ^ N) = y₀ ^ N := by rw [TameTaylorWilesSystems.TameInertiaGenerator.rc_pow hO hW N, hhr]; rfl
  have hhN : h ^ N ∈ Ine P ⊓ Gal F := pow_mem hh N
  have hvN := (tame_pow (hok.tame w 0) hy₀ N).1
  have hdN : ∀ k : Fin 2, c.ev (D.s (D.d w k (y₀ ^ N))) = 1 := fun k => by
    rw [(tame_pow (hok.tame w k) hy₀ N).2, map_pow, map_pow]
    fin_cases k
    · exact f₂
    · exact f₃
  have hzN : rs E' ζ ^ N ≠ 1 := fun e => by
    have ho : orderOf (rs E' ζ) = n := orderOf_eq_prime (by rw [← map_pow, hζ.pow_eq_one, map_one]) hzne
    have h1 : n ∣ l ^ (b₁ + b₂ + b₃) := ho ▸ orderOf_dvd_of_pow_eq_one e
    exact hnl ((Nat.prime_dvd_prime_iff_eq hnp Fact.out).1 (hnp.dvd_of_dvd_pow h1))
  intro g hg
  have hvg := hrc.1 g hg
  by_cases hg1 : rs E' (d.θ.loc w (TameTaylorWilesSystems.rc w P g) : OE E') = 1
  · have hgN : g * h ^ N ∈ Ine P ⊓ Gal F := mul_mem hg hhN
    have e1 : TameTaylorWilesSystems.rc w P (g * h ^ N) = TameTaylorWilesSystems.rc w P g * y₀ ^ N := by
      rw [(hrc.2.2.1 g _ (v_ne hvg) (by rw [hrcN]; exact v_ne hvN)).1, hrcN]
    have hz' : rs E' (d.θ.loc w (TameTaylorWilesSystems.rc w P (g * h ^ N)) : OE E') ≠ 1 := by
      rw [e1, loc_mul _ w (v_ne hvg) (v_ne hvN), loc_pow _ w (v_ne' hy₀), hθ0, Units.val_mul, map_mul, hg1, one_mul,
        Units.val_pow_eq_pow_val, map_pow, huz]
      exact hzN
    have hs := ih_step hih2 hiw hL hP hco d hO hlP hwY hwX hθc hy₀ hz hρ1 hgN hz'
    have e2 : (ρ (g * h ^ N)).val = (ρ g).val := by
      rw [hco.lift.hom g hg.2 _ hhN.2, hρN, mul_one]
    have e3 : ∀ k : Fin 2, c.ev (D.s (D.d w k (TameTaylorWilesSystems.rc w P (g * h ^ N)))) = c.ev (D.s (D.d w k (TameTaylorWilesSystems.rc w P g))) := fun k => by
      rw [e1, (hok.tame w k).2.1 _ _ hvg hvN, map_mul, map_mul, hdN k, mul_one]
    rw [e2, e3 0, e3 1] at hs
    exact hs
  · exact ih_step hih2 hiw hL hP hco d hO hlP hwY hwX hθc hy₀ hz hρ1 hg hg1

end LocalGlobalTorsion.T.IwahoriTameCharacter₂
end
end
section

open CharactersWithLocalConditions LocalLiftingRing IsLocalRing Polynomial NumberField
open AutomorphyLiftingStatement hiding Pl
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion.T

theorem piece_of (hcore : Core) (hgf : GaloisFamilyExists) (hadm : AdmEx) (hq : QuoOf) (htw : InertiaCharacterCoordinates) (hih : IhOf) (hflt : FLt)
    (hfltw : FontaineLaffailleUntwist) (hpsi : LocalTwistIsCrystalline) (hgu : GaloisIwahoriEigenvectorWeilRep) (hiw : GaloisInertiaSeparatedBlocks) (hcrw : Crystallinity.CrW) (hrmf : Crystallinity.Rmf) : Piece := by
  obtain ⟨C, hC⟩ := hfltw
  refine ⟨C, fun l _ ι E E' F _ _ D ρb c w₀ X hL hP hY hXB => ?_⟩
  obtain ⟨ρ, Zc, hco, hZ⟩ := hcore l ι E E' F D ρb c w₀ X D.B hP
  exact ⟨ρ, ⟨hco.lift, hco.det, IwahoriTameCharacter₂.unr hadm hgf hq hP hco, hco.tr,
    IwahoriTameCharacter₂.fl hadm hgf hq hflt hpsi hcrw hC hL hP hco hXB, IwahoriTameCharacter₂.tw hadm hgf hq hgu htw hP hco hXB hZ,
    IwahoriTameCharacter₂.ih hadm hgf hq ihOf2_holds hiw hL.2 hP hY hco hXB hZ⟩⟩

end LocalGlobalTorsion.T
end
end
