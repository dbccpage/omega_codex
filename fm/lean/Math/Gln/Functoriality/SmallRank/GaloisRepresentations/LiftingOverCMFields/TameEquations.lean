import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.InjectiveModulesPID
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.TwistHodgeTateWeights
import Gln.Functoriality.SmallRank.LinearAlgebra.CharacteristicPolynomial.TracesOfPowers
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.IharaAvoidance02
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.MultisetTilings
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Subcharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Polynomial

namespace DerivedPatching.TameEquationsCharpoly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section
variable {A : Type} [CommRing A]

theorem rk_two (N : Matrix (Fin 2) (Fin 2) A) : TameTaylorWilesSystems.RkLe N 2 := fun f _ => by
  obtain ⟨i, j, h, e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact Matrix.det_zero_of_row_eq h (funext fun k => by simp [e])

theorem rk_one {N : Matrix (Fin 2) (Fin 2) A} (h : N.det = 0) : TameTaylorWilesSystems.RkLe N 1 := fun f g => by
  rw [Matrix.det_fin_two] at h ⊢
  have key : ∀ a b c d : Fin 2, N a c * N b d - N a d * N b c = 0 := fun a b c d => by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;>
      first | ring | linear_combination h | linear_combination -h
  exact key _ _ _ _

theorem rk_zero (r : ℕ) : TameTaylorWilesSystems.RkLe (0 : Matrix (Fin 2) (Fin 2) A) r := fun f g => by
  have : (0 : Matrix (Fin 2) (Fin 2) A).submatrix f g = 0 := rfl
  rw [this]; exact Matrix.det_zero

theorem jordanTypeEquations_of_charpoly (c : Fin 2 → A) (M : Matrix (Fin 2) (Fin 2) A)
    (h : M.charpoly = (X - C (c 0)) * (X - C (c 1))) : TameTaylorWilesSystems.JordanTypeEquations (fun _ => 1) c M := by
  have hc : ∀ j, (M - Matrix.scalar _ (c j)).det = 0 := fun j => by
    have e := congrArg (Polynomial.eval (c j)) h
    rw [Matrix.eval_charpoly] at e
    have e2 : (Matrix.scalar (Fin 2) (c j) - M).det = 0 := by
      rw [e]; fin_cases j <;> simp
    rw [← neg_sub, Matrix.det_neg, e2, mul_zero]
  have hp : aeval M (X - C (c 0) : A[X]) * aeval M (X - C (c 1) : A[X]) = 0 := by
    rw [← map_mul, ← h]; exact Matrix.aeval_self_charpoly M
  have ha : ∀ j, aeval M (X - C (c j) : A[X]) = M - Matrix.scalar _ (c j) := fun j => by
    simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar_apply, Pi.algebraMap_def]
  refine ⟨by simpa [Fin.prod_univ_two] using h, fun I => ?_⟩
  have : I = ∅ ∨ I = {0} ∨ I = {1} ∨ I = {0, 1} := by revert I; decide
  rcases this with rfl | rfl | rfl | rfl
  · exact rk_two _
  · simpa [ha] using rk_one (hc 0)
  · simpa [ha] using rk_one (hc 1)
  · have e : aeval M (∏ j ∈ ({0, 1} : Finset (Fin 2)), (X - C (c j))) = 0 := by
      rw [Finset.prod_pair (by decide), map_mul]; exact hp
    rw [e]; exact rk_zero _

theorem jordan_type_ideal_le_ker {B : Type} [CommRing B] (f : A →+* B) {s a : ℕ} (n : Fin s → ℕ) (c : Fin s → A)
    (σ : Matrix (Fin a) (Fin a) A) (h : TameTaylorWilesSystems.JordanTypeEquations n (fun j => f (c j)) (σ.map f)) :
    TameTaylorWilesSystems.tyI n c σ ≤ RingHom.ker f := by
  have hp : ∀ I : Finset (Fin s), (∏ j ∈ I, (X - C (c j))).map f = ∏ j ∈ I, (X - C (f (c j))) := fun I => by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hq : (σ.charpoly - ∏ j, (X - C (c j)) ^ n j).map f =
      (σ.map f).charpoly - ∏ j, (X - C (f (c j))) ^ n j := by
    simp only [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    congr 1
    exact (Matrix.charpoly_map σ f).symm
  rw [TameTaylorWilesSystems.tyI, Ideal.span_le, Set.union_subset_iff]
  refine ⟨fun r ⟨i, hi⟩ => ?_, fun r ⟨I, u, v, hr⟩ => ?_⟩
  · subst hi
    have := congrArg (Polynomial.coeff · i) hq
    simp only [Polynomial.coeff_map, h.1, sub_self, Polynomial.coeff_zero] at this
    exact RingHom.mem_ker.2 this
  · subst hr
    refine RingHom.mem_ker.2 ?_
    have h2 := h.2 I u v
    rw [← hp, ← PolarisedDeformation.th3.aeval_mapM f σ] at h2
    rw [RingHom.map_det]
    exact h2
end

theorem charpoly_of_sub_one_sq_eq_zero {K : Type} [Field K] (M : Matrix (Fin 2) (Fin 2) K) (h : (M - 1) ^ 2 = 0) :
    M.charpoly = (X - C 1) * (X - C 1) := by
  have e : ∀ i j, ((M - 1) ^ 2 : Matrix (Fin 2) (Fin 2) K) i j = 0 := fun i j => by rw [h]; rfl
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide),
    sub_zero] at e00 e01 e10 e11
  set a := M 0 0 - 1 with ha
  set d := M 1 1 - 1 with hd
  set b := M 0 1
  set c := M 1 0
  have tr : a + d = 0 := by
    by_contra hne
    have hb : b = 0 := by
      have : b * (a + d) = 0 := by linear_combination e01
      exact (mul_eq_zero.1 this).resolve_right hne
    have hc : c = 0 := by
      have : c * (a + d) = 0 := by linear_combination e10
      exact (mul_eq_zero.1 this).resolve_right hne
    have h1 : a = 0 := by simpa [hb] using e00
    have h2 : d = 0 := by simpa [hb] using e11
    exact hne (by simp [h1, h2])
  have hd' : d = -a := by linear_combination tr
  have t1 : M.trace = 2 := by
    rw [Matrix.trace_fin_two]
    linear_combination tr - ha - hd
  have t2 : M.det = 1 := by
    rw [Matrix.det_fin_two]
    have : M 0 0 = a + 1 := by rw [ha]; ring
    have h' : M 1 1 = d + 1 := by rw [hd]; ring
    rw [this, h', hd']
    linear_combination -e00
  rw [Matrix.charpoly_fin_two, t1, t2]
  simp only [map_one, map_ofNat]
  ring

end DerivedPatching.TameEquationsCharpoly
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation Polynomial

namespace DerivedPatching.TameEquationsCharpoly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def LocalLiftingRingConclusion (E : Cf l) (F : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (τ : G) (c : (OE E)ˣ) : Prop :=
  ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep 2 Rv.R) (I : Bool → Ideal Rv.R) (e : ℕ), IsUniv E (loc F P) ρb Rv ρv ∧
    (∀ k, quotientKrullDim Rv (I k ⊔ lam _) ≤ e) ∧ IsGeometricallyIrreducibleSet _ (V _ (I false)) ∧ quotientKrullDim Rv (van _ (V _ (I false)) ⊔ lam _) ≤ e ∧
    (∀ y ∈ V _ (I true), IharaAvoidanceHypotheses Rv (I true) (van _ (V _ (I false))) e y) ∧ (e ≤ 4 + if (l : Zb) ∈ P then 1 else 0) ∧
    (∀ (y : Pt Rv) σ, IsPt (loc F P) ρv (y : Rv.R →+* Ql l) σ → LcP F P τ σ → y ∈ V _ (I true)) ∧
    ∀ k (A B : CompleteNoetherianLocalAlgebra E) (σ : Rep 2 A.R) (j : A.R →ₐ[OE E] B.R) γ t f, IsLift E (loc F P) ρb (maximalIdeal A.R) σ →
      LcA F ρb P τ (if k then 1 else c) A σ → One B γ → t - 1 ∈ maximalIdeal B.R →
      ClassifiesUnramifiedTwist F P ρv B (push (j : A.R →+* B.R) σ) γ t f → I k ≤ RingHom.ker f

theorem root_mem {o : OE E} (h : o ^ l = 1) : o - 1 ∈ maximalIdeal (OE E) := by
  refine LocalLiftingRing.mem_lam.2 (coefficientResidue_eq_zero_iff.1 ?_)
  have e : (rs E o - 1) ^ l = 0 := by
    rw [sub_pow_char, ← map_pow, h, map_one, one_pow, sub_self]
  rw [map_sub, map_one]
  exact pow_eq_zero_iff (Fact.out : l.Prime).ne_zero |>.1 e

noncomputable def cc (c : (OE E)ˣ) : Fin 2 → OE E := ![(c : OE E), ((c⁻¹ : (OE E)ˣ) : OE E)]

theorem reg_cc {q : ℕ} (h2 : 2 < l) (hq : q ≡ 1 [MOD l]) {c : (OE E)ˣ} (hl : c ^ l = 1) (h1 : c ≠ 1) :
    TameTaylorWilesSystems.IsRegularTameRootsOfUnity q (cc c) := by
  have hne : c ≠ c⁻¹ := fun e => h1 (by
    have h3 : c ^ 2 = 1 := by rw [pow_two]; nth_rw 2 [e]; exact mul_inv_cancel c
    have := pow_gcd_eq_one.2 ⟨h3, hl⟩
    rwa [(Nat.coprime_primes Nat.prime_two Fact.out).2 h2.ne, pow_one] at this)
  have hp : ∀ d : (OE E)ˣ, d ^ l = 1 → (d : OE E) ^ q = d ∧ (d : OE E) - 1 ∈ maximalIdeal (OE E) := fun d hd =>
    ⟨by
      have : d ^ q = d ^ 1 := pow_eq_pow_iff_modEq.2 (hq.of_dvd (orderOf_dvd_of_pow_eq_one hd))
      simpa using congrArg Units.val this,
     root_mem (by simpa using congrArg Units.val hd)⟩
  refine ⟨fun i j e => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> first | rfl | exact (hne (Units.ext e)).elim | exact (hne (Units.ext e.symm)).elim
  · fin_cases j
    · exact hp c hl
    · exact hp _ (by rw [inv_pow, hl, inv_one])

theorem away {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} {τ : G} {c : (OE E)ˣ} (h2 : 2 < l)
    (fF : FiniteDimensional ℚ F) (fE : FiniteDimensional ℚ_[l] E) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (ov : Over E (loc F P) ρb) (hcy : loc F P ≤ Gal (cyc l)) (h1 : ∀ g ∈ loc F P, ρb g = 1)
    (hτ : TameTaylorWilesSystems.GeneratesProLInertia l F P τ) (hcl : c ^ l = 1) (hc1 : c ≠ 1) : LocalLiftingRingConclusion E F P ρb τ c := by
  obtain ⟨Rv, ρv, u⟩ := LocalLiftingRing.univ_exists l 2 E F P ρb fE fF hP ov
  have : NumberField F := ⟨⟩
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob F P
  have hτl := th3.mem_loc_of_mem_inertia₂ hτ.1
  have tu := th3.tame_univ TameTaylorWilesSystems.L.tameGal ⟨fF, hP, hl⟩ fE hτ hφ ov h1 u
  have hq := TameTaylorWilesSystems.UnitaryFormTowers.q_mod fF hP hl hcy
  let n : Fin 2 → ℕ := fun _ => 1
  have ts : TameTaylorWilesSystems.TameRingHypotheses (TameTaylorWilesSystems.residueFieldCard₃ F P) (1 : OE E) n Rv (ρv φ).val (ρv τ).val :=
    ⟨fE, h2, hq, isUnit_one, by simp [n], tu⟩
  have rc := reg_cc (E := E) h2 hq hcl hc1
  set σ := (ρv τ).val with hσ
  have hV : V Rv (van Rv (V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (cc c) Rv σ))) = V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (cc c) Rv σ) := th3.V_van _
  have hkc := TameTaylorWilesSystems.L.tDim l 2 2 _ E 1 n Rv _ σ ts (cc c) fun j => (rc.2 j).2
  have hk1 := TameTaylorWilesSystems.L.tDim l 2 2 _ E 1 n Rv _ σ ts (fun _ => 1) fun j => by simp
  obtain ⟨hG, -⟩ := TameTaylorWilesSystems.L.chi l 2 2 _ E 1 n Rv _ σ ts (cc c) rc
  have key : ∀ (A B : CompleteNoetherianLocalAlgebra E) (σ' : Rep 2 A.R) (j : A.R →ₐ[OE E] B.R) (γ : GL (Fin 2) B.R) t f (d : Fin 2 → OE E),
      (σ' τ).val.charpoly = (X - C (algebraMap _ A.R (d 0))) * (X - C (algebraMap _ A.R (d 1))) →
      ClassifiesUnramifiedTwist F P ρv B (push (j : A.R →+* B.R) σ') γ t f → TameTaylorWilesSystems.TypeIdealOfEigenvalues n d Rv σ ≤ RingHom.ker (f : Rv.R →+* B.R) := by
    intro A B σ' j γ t f d hd ⟨χ, hU, hf⟩
    refine jordan_type_ideal_le_ker (f : Rv.R →+* B.R) n _ σ (jordanTypeEquations_of_charpoly _ _ ?_)
    have e : σ.map (f : Rv.R →+* B.R) = γ.val * (σ' τ).val.map (j : A.R →+* B.R) * γ⁻¹.val := by
      have := congrArg Units.val (hf τ hτl)
      rw [hU.ine τ hτ.1, one_smul] at this
      exact this
    rw [e, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_map, hd]
    simp [Polynomial.map_mul]
  refine ⟨Rv, ρv, fun k => cond k (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ) (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (cc c) Rv σ), 2 ^ 2, u, ?_, hG,
    (ca1.quotientKrullDim_antitone (sup_le_sup_right (ca1.le_van le_rfl) _)).trans hkc,
    fun y hy => RankTwoModularityLifting.DefiniteUnitaryCore.IA_Jc_van_sq RankTwoModularityLifting.iA2 rfl ts (fun _ => rfl) rc hy, Nat.le_add_right 4 _, ?_, ?_⟩
  · intro k; cases k
    · exact hkc
    · exact hk1
  · intro y s hy hL
    rw [LcP, if_neg hl] at hL
    show y ∈ V Rv (TameTaylorWilesSystems.TypeIdealOfEigenvalues n (fun _ => 1) Rv σ)
    rw [th3.mem_V_Jc_iff_jordanTypeEquations]
    have e : σ.map y = (gen s τ).val := congrArg Units.val (hy τ hτl)
    rw [e]
    refine jordanTypeEquations_of_charpoly _ _ ?_
    have e2 : ((gen s τ).val - 1) ^ 2 = 0 := by
      have := congrArg (algebraMap (Ol l) (Ql l)).mapMatrix hL
      rw [map_pow, map_sub, map_one, map_zero] at this
      exact this
    simpa using charpoly_of_sub_one_sq_eq_zero _ e2
  · intro k A B σ' j γ t f _ hL _ _ hC
    rw [LcA, if_neg hl] at hL
    cases k
    · exact key A B σ' j γ t f (cc c) (by simpa [cc] using hL) hC
    · exact key A B σ' j γ t f (fun _ => 1) (by simpa using hL) hC

end DerivedPatching.TameEquationsCharpoly
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation

namespace DerivedPatching.TameEquationsCharpoly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem pw {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) {r : A.R} {n : ℕ} (h : r ∈ maximalIdeal A.R ^ n) :
    f r ∈ maximalIdeal B.R ^ n :=
  Ideal.pow_right_mono (I := (maximalIdeal A.R).map (f : A.R →+* B.R)) (J := maximalIdeal B.R) (Ideal.map_le_iff_le_comap.2 fun _ hx =>
    Ideal.mem_comap.2 (LocalLiftingRing.A.map_max f hx)) n
    (Ideal.map_pow (f : A.R →+* B.R) _ n ▸ Ideal.mem_map_of_mem (f : A.R →+* B.R) h)

noncomputable def um {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (χ : G → Aˣ) : G → Bˣ :=
  fun g => Units.map f.toMonoidHom (χ g)

theorem map_unit_character_val {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (χ : G → Aˣ) (g : G) :
    (um f χ g : B) = f (χ g) := rfl

variable {F : Fld} {P : Ideal Zb}

theorem unr_map {A B : CompleteNoetherianLocalAlgebra E} (f : A.R →ₐ[OE E] B.R) {χ : G → A.Rˣ} {t : A.R} (h : IsUnramifiedCharacterWithFrobenius F P A χ t) :
    IsUnramifiedCharacterWithFrobenius F P B (um (f : A.R →+* B.R) χ) (f t) where
  hom := fun a ha b hb => by simp [um, h.hom a ha b hb]
  ine := fun g hg => by simp [um, h.ine g hg]
  frob := fun φ hφ => congrArg f (h.frob φ hφ)
  cont := fun n => by
    obtain ⟨N, fN, hN⟩ := h.cont n
    refine ⟨N, fN, fun g hg hg' => ?_⟩
    have := pw f (hN g hg hg')
    rwa [map_sub, map_one] at this

theorem unr_one (fF : FiniteDimensional ℚ F) (A : CompleteNoetherianLocalAlgebra E) : IsUnramifiedCharacterWithFrobenius F P A (fun _ => 1) 1 where
  hom := fun _ _ _ _ => by simp
  ine := fun _ _ => rfl
  frob := fun _ _ => rfl
  cont := fun _ => ⟨F, fF, fun _ _ _ => by simp⟩

theorem res_one (hF : DerivedPatching.G.FrmEx) (fF : FiniteDimensional ℚ F) (fE : FiniteDimensional ℚ_[l] E)
    (hP : P.IsMaximal) {A : CompleteNoetherianLocalAlgebra E} {χ : G → A.Rˣ} {t : A.R} (hU : IsUnramifiedCharacterWithFrobenius F P A χ t)
    (ht : t - 1 ∈ maximalIdeal A.R) : ∀ g ∈ loc F P, (χ g : A.R) - 1 ∈ maximalIdeal A.R := fun g hg => by
  let B := LocalLiftingRing.A.quotientCompleteLocal A (maximalIdeal A.R) le_rfl
  let π : A.R →ₐ[OE E] B.R := Ideal.Quotient.mkₐ (OE E) _
  have hπ : ∀ a, π a = 0 ↔ a ∈ maximalIdeal A.R := fun a => Ideal.Quotient.eq_zero_iff_mem
  have h0 : π t = 1 := by
    have := (hπ _).2 ht
    rwa [map_sub, map_one, sub_eq_zero] at this
  have h1 := unr_map π hU
  rw [h0] at h1
  have h2 := ((hF l E F fF fE).1 P B 1 hP (by simp)).2 _ _ h1 (unr_one fF B) g hg
  have h3 : π (χ g) = 1 := congrArg Units.val h2
  exact (hπ _).1 (by rw [map_sub, map_one, h3, sub_self])

theorem isLift_unramified_twist {A : CompleteNoetherianLocalAlgebra E} {χ : G → A.Rˣ} {t : A.R} (hU : IsUnramifiedCharacterWithFrobenius F P A χ t)
    (h1 : ∀ g ∈ loc F P, (χ g : A.R) - 1 ∈ maximalIdeal A.R) {n : ℕ} {ρb : Rep n (kl l)} {σ : Rep n A.R}
    (h : IsLift E (loc F P) ρb (maximalIdeal A.R) σ) :
    IsLift E (loc F P) ρb (maximalIdeal A.R) (LocalGlobalTorsion.twistAux₂ χ σ) := by
  refine ⟨fun x hx y hy => Units.ext ?_, fun N => ?_, fun g hg i j => ?_⟩
  · simp only [LocalGlobalTorsion.T.CrystallineUntwisting.val_twist₂, Units.val_mul, h.hom x hx y hy, hU.hom x hx y hy]
    rw [smul_mul_smul_comm]
  · obtain ⟨U₁, h₁, b₁⟩ := h.cont N
    obtain ⟨K, fK, b₂⟩ := hU.cont N
    refine ⟨U₁ ∩ Gal K, Filter.inter_mem h₁ (Gal_nhds K fK), fun g x y i j => ?_⟩
    have c1 := b₁ g x.1 y i j
    have c2 := b₂ g y x.2
    have e : ((LocalGlobalTorsion.twistAux₂ χ σ g).val - 1) i j = (χ g : A.R) * ((σ g).val - 1) i j +
        (if i = j then (χ g : A.R) - 1 else 0) := by
      simp only [LocalGlobalTorsion.T.CrystallineUntwisting.val_twist₂, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [e]
    refine add_mem (Ideal.mul_mem_left _ _ c1) ?_
    split_ifs
    · exact c2
    · exact zero_mem _
  · obtain ⟨o, a, b⟩ := h.red g hg i j
    refine ⟨o, ?_, b⟩
    have e : (LocalGlobalTorsion.twistAux₂ χ σ g).val i j - algebraMap _ A.R o = (χ g : A.R) * ((σ g).val i j - algebraMap _ A.R o) +
        ((χ g : A.R) - 1) * algebraMap _ A.R o := by
      simp only [LocalGlobalTorsion.T.CrystallineUntwisting.val_twist₂, Matrix.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_left _ _ a) (Ideal.mul_mem_right _ _ (h1 g hg))

noncomputable def c1 {A : Type} [CommRing A] (χ : G → Aˣ) : Rep 1 A :=
  fun g => Units.map (Matrix.scalar (Fin 1) : A →+* Matrix (Fin 1) (Fin 1) A).toMonoidHom (χ g)

theorem c1_val {A : Type} [CommRing A] (χ : G → Aˣ) (g : G) (i j : Fin 1) : (c1 χ g).val i j = χ g := by
  obtain rfl := Subsingleton.elim i j
  simp [c1]

theorem lift_c1 {A : CompleteNoetherianLocalAlgebra E} {χ : G → A.Rˣ} {t : A.R} (hU : IsUnramifiedCharacterWithFrobenius F P A χ t)
    (h1 : ∀ g ∈ loc F P, (χ g : A.R) - 1 ∈ maximalIdeal A.R) :
    IsLift E (loc F P) (1 : Rep 1 (kl l)) (maximalIdeal A.R) (c1 χ) := by
  refine ⟨fun x hx y hy => by simp [c1, hU.hom x hx y hy], fun N => ?_, fun g hg i j => ⟨1, ?_, ?_⟩⟩
  · obtain ⟨K, fK, b₂⟩ := hU.cont N
    refine ⟨_, Gal_nhds K fK, fun g x y i j => ?_⟩
    obtain rfl := Subsingleton.elim i j
    rw [Matrix.sub_apply, c1_val, Matrix.one_apply_eq]
    exact b₂ g y x
  · rw [c1_val, map_one]; exact h1 g hg
  · obtain rfl := Subsingleton.elim i j
    simp

theorem crystalline_deRham_of_unramified_character {k : Fld} (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ} (rep : IsRep (loc k P) (WeilDeligneTheory.r1 ν))
    (e : ∀ g ∈ Ine P ⊓ Gal k, ν g = 1) :
    PadicHodge.cris 1 l k P (WeilDeligneTheory.r1 ν) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l k P (WeilDeligneTheory.r1 ν) fun _ => Multiset.replicate 1 0 := by
  have hL := PadicHodge.local_admissibility_laws l
  have hX := PadicHodge.trans l
  have u := fun j (hj : PadicHodge.Ind j P) => hL.unr 1 _ _ ((hX.rep 1 P j k _ hj hat.1).1 rep) fun g hg d => by
    ext x y
    rw [WeilDeligneTheory.A.pullback_rankOne_val, e _ ⟨(hX.ine P j g hj).2 d, hg.2⟩, Subsingleton.elim x y]; simp
  exact ⟨PadicHodge.cris_mk hat fun j hj => (u j hj).1,
    PadicHodge.dR_of_forall_deR_hasHT hat fun j hj => ⟨hL.cris_dR _ _ _ (u j hj).1, (u j hj).2 1⟩⟩

theorem box_unr {k : Fld} (hat : LocalLiftingRing.At l k P) {ν : G → (Ol l)ˣ} (rep : IsRep (loc k P) (WeilDeligneTheory.r1 ν))
    (e : ∀ g ∈ Ine P ⊓ Gal k, ν g = 1) {s s' : Rep 2 (Ol l)} (hb : TameTaylorWilesSystems.Box 2 1 k P s)
    (h : ∀ g ∈ loc k P, (s' g).val = (ν g : Ol l) • (s g).val) : TameTaylorWilesSystems.Box 2 1 k P s' := by
  obtain ⟨c, M, d, bd⟩ := hb
  obtain ⟨cν, dν⟩ := crystalline_deRham_of_unramified_character hat rep e
  obtain ⟨c', d'⟩ := LocalGlobalTorsion.T.CrystallineUntwisting.crystalline_deRham_twist hat cν c h d dν
  refine ⟨c', _, d', fun j hj a ha => ?_⟩
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 ha
  have : a = x := by simpa using hz
  exact this ▸ bd j hj x hx

theorem deg_le (hdec : Dec P ≤ Gal F) : PerfectRingCohomology.deg l F P ≤ 1 := by
  have hs : (PerfectRingCohomology.Emb l F P).Subsingleton := by
    rintro τ ⟨j, hj, e⟩ τ' ⟨j', hj', e'⟩
    refine RingHom.ext fun a => ?_
    have hX := PadicHodge.trans l
    obtain ⟨γ, hγ⟩ := hX.conj P j j' hj hj'
    have hd : PadicHodge.res j γ ∈ Dec P := (hX.range P j hj) ▸ ⟨γ, rfl⟩
    have hg := hdec hd
    rw [← e, ← e', hγ, ← PadicHodge.res_spec]
    exact (congrArg j (hg a)).symm
  exact (Set.ncard_le_one hs.finite).2 fun a ha b hb => hs ha hb

theorem sep_ps (fE : FiniteDimensional ℚ_[l] E) {C' : CompleteNoetherianLocalAlgebra E} (sep : ∀ c : C'.R, (∀ y : Pt C', y c = 0) → c = 0)
    (h : ℕ) (c : (th1.psC C' h).R) (hz : ∀ z : Pt (th1.psC C' h), z c = 0) : c = 0 := by
  have hn : IsNilpotent ((l : (th1.psC C' h).R) * c) := by
    rw [← mem_nilradical, nilradical_eq_sInf]
    refine Ideal.mem_sInf.2 fun {p} hp => ?_
    have hp' : p.IsPrime := hp
    by_contra hc
    obtain ⟨x, -, hx⟩ := LocalLiftingRing.A.dens_a fE (th1.psC C' h) p hp' (fun e => hc (p.mul_mem_right _ e)) c
      (fun e => hc (p.mul_mem_left _ e))
    exact hx (hz x)
  obtain ⟨n, hn⟩ := hn
  ext m
  refine sep _ fun y => ?_
  let M := MvPowerSeries.map (σ := Fin h) (y : C'.R →+* Ql l)
  have e1 : M ((l : MvPowerSeries (Fin h) C'.R) * c) ^ n = 0 := by rw [← map_pow]; exact (congrArg M hn).trans (map_zero M)
  have e2 := eq_zero_of_pow_eq_zero e1
  rw [map_mul, map_natCast] at e2
  have e3 : M c = 0 := (mul_eq_zero.1 e2).resolve_left fun e => l_ne (l := l) (by
    simpa using congrArg (MvPowerSeries.constantCoeff (R := Ql l)) e)
  have := congrArg (MvPowerSeries.coeff m) e3
  simpa [M] using this

end DerivedPatching.TameEquationsCharpoly
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation

namespace DerivedPatching.TameEquationsCharpoly
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb}

theorem pt_box (hF : DerivedPatching.G.FrmEx) (fF : FiniteDimensional ℚ F) (fE : FiniteDimensional ℚ_[l] E)
    (hat : At l F P) {ρb : Rep 2 (kl l)} {C' D : CompleteNoetherianLocalAlgebra E} (jD : C'.R →ₐ[OE E] D.R) {s : Rep 2 C'.R}
    (L : IsLift E (loc F P) ρb (maximalIdeal C'.R) s)
    (pts : ∀ (y : Pt C') (s' : Rep 2 (Ol l)), IsPt (loc F P) s (y : C'.R →+* Ql l) s' → TameTaylorWilesSystems.Box 2 1 F P s')
    {χ : G → D.Rˣ} {t : D.R} (hU : IsUnramifiedCharacterWithFrobenius F P D χ t) (ht : t - 1 ∈ maximalIdeal D.R)
    {U : GL (Fin 2) D.R} {Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep 2 Rv.R} (c : Rv.R →ₐ[OE E] D.R)
    (hc : ∀ g ∈ loc F P, push (c : Rv.R →+* D.R) ρv g = cj U (LocalGlobalTorsion.twistAux₂ χ (push (jD : C'.R →+* D.R) s)) g)
    (z : Pt D) {σz : Rep 2 (Ol l)} (hz : IsPt (loc F P) ρv ((z.comp c : Pt Rv) : Rv.R →+* Ql l) σz)
    (hzl : σz ∈ Lifts (loc F P) ρb) : TameTaylorWilesSystems.Box 2 1 F P σz := by
  have alg := LocalLiftingRing.A.alg
  have h1 := res_one hF fF fE hat.2.1 hU ht
  have L₂ := isLift_unramified_twist hU h1 (LocalLiftingRing.A.lift_push (𝔠 := maximalIdeal D.R) L jD fun r hr => LocalLiftingRing.A.map_max _ hr)
  obtain ⟨⟨s', hs'⟩, -⟩ := (alg.ptInt l E C' (z.comp jD) fE).2.2 2 _ ρb s L
  have bs := pts _ s' hs'
  obtain ⟨⟨s₁, hs₁⟩, hs₁l⟩ := (alg.ptInt l E D z fE).2.2 1 _ 1 (c1 χ) (lift_c1 hU h1)
  have ls₁ := hs₁l s₁ hs₁
  obtain ⟨⟨s₂, hs₂⟩, hs₂l⟩ := (alg.ptInt l E D z fE).2.2 2 _ ρb _ L₂
  have ls₂ := hs₂l s₂ hs₂
  let ν : G → (Ol l)ˣ := fun g => Matrix.GeneralLinearGroup.det (s₁ g)
  have hν : ∀ g, (ν g : Ol l) = (s₁ g).val 0 0 := fun g => by
    simp [ν, Matrix.GeneralLinearGroup.val_det_apply]
  have er : WeilDeligneTheory.r1 ν = s₁ := funext fun g => Units.ext (by
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    rw [← hν]
    simp [WeilDeligneTheory.r1, TensorProductLifting.diagonalCharacters_val₂])
  have hval : ∀ g ∈ loc F P, ((ν g : Ol l) : Ql l) = z (χ g) := fun g hg => by
    have := congrArg (fun M : GL (Fin 1) (Ql l) => M.val 0 0) (hs₁ g hg)
    rw [hν]
    refine this.symm.trans ?_
    exact congrArg z (c1_val χ g 0 0)
  have e : ∀ g ∈ loc F P, (s₂ g).val = (ν g : Ol l) • (s' g).val := fun g hg => by
    ext i j
    have a1 := congrArg (fun M : GL (Fin 2) (Ql l) => M.val i j) (hs₂ g hg)
    have a2 := congrArg (fun M : GL (Fin 2) (Ql l) => M.val i j) (hs' g hg)
    have a3 : (((s₂ g).val i j : Ol l) : Ql l) = ((ν g : Ol l) : Ql l) * (((s' g).val i j : Ol l) : Ql l) := by
      refine a1.symm.trans ?_
      rw [hval g hg]
      refine Eq.trans ?_ (congrArg _ a2)
      show z ((χ g : D.R) * jD ((s g).val i j)) = _
      rw [map_mul]; rfl
    exact a3
  have b₂ : TameTaylorWilesSystems.Box 2 1 F P s₂ := box_unr hat (er ▸ ls₁.1) (fun g hg => by
    have h3 := hs₁ g (th3.mem_loc_of_mem_inertia₂ hg)
    have h4 : c1 χ g = 1 := by simp [c1, hU.ine g hg]
    have h5 : gen s₁ g = 1 := by rw [← h3]; simp [push, h4]
    have h6 : (((s₁ g).val 0 0 : Ol l) : Ql l) = 1 :=
      (congrArg (fun M : GL (Fin 1) (Ql l) => M.val 0 0) h5).trans (by simp)
    refine Units.ext (Subtype.ext ?_)
    rw [hν]
    simpa using h6) bs e
  refine th3.box_iso hat ls₂.1 hzl.1 ⟨Matrix.GeneralLinearGroup.map (z : D.R →+* Ql l) U, fun g hg => ?_⟩ b₂
  rw [← hz g hg, ← hs₂ g hg, AlgHom.comp_toRingHom, th3.push_comp, th3.push_cj' _ hc hg]
  rfl

theorem cov_le (hF : DerivedPatching.G.FrmEx) (fF : FiniteDimensional ℚ F) (fE : FiniteDimensional ℚ_[l] E)
    (hat : At l F P) {ρb : Rep 2 (kl l)} {Rv : CompleteNoetherianLocalAlgebra E} {ρv : Rep 2 Rv.R} (u : IsUniv E (loc F P) ρb Rv ρv)
    {J : Ideal Rv.R} (hpt : ∀ (x : Pt Rv) σ, IsPt (loc F P) ρv (x : Rv.R →+* Ql l) σ →
      (x ∈ V Rv J ↔ TameTaylorWilesSystems.Box 2 1 F P σ)) {A B : CompleteNoetherianLocalAlgebra E} {σ : Rep 2 A.R} {j : A.R →ₐ[OE E] B.R}
    {γ : GL (Fin 2) B.R} {t : B.R} {f : Rv.R →ₐ[OE E] B.R}
    (hcov : LocalGlobalTorsion.Cov (loc F P) ρb (TameTaylorWilesSystems.Box 2 1 F P) A σ) (hγ : One B γ) (ht : t - 1 ∈ maximalIdeal B.R)
    (hC : ClassifiesUnramifiedTwist F P ρv B (push (j : A.R →+* B.R) σ) γ t f) : van Rv (V Rv J) ≤ RingHom.ker f := by
  obtain ⟨C', f', s, -, -, L, pf, sep, pts⟩ := hcov
  obtain ⟨χ, hUχ, hf⟩ := hC
  let e := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin (2 * 2))
  let D := th1.psC C' (2 * 2 + 1)
  let jD := th1.constPowerSeriesAlgHom C' (2 * 2 + 1)
  let Xm : Matrix (Fin 2) (Fin 2) D.R := fun i k => MvPowerSeries.X (Fin.castSucc (e (i, k)))
  let T : D.R := MvPowerSeries.X (Fin.last _)
  have hX : ∀ i k, Xm i k ∈ maximalIdeal D.R := fun i k => th1.X_max _
  have hrr : ∀ i k, LocalLiftingRing.A.rr D (Xm i k) = 0 := fun i k => by
    rw [← RingHom.mem_ker, LocalLiftingRing.A.ker_residueMap]; exact hX i k
  obtain ⟨U, hU1⟩ := LocalLiftingRing.A.GL_lift D (1 + Xm) 1 fun i k => by
    rw [Matrix.add_apply, map_add, hrr, add_zero, Units.val_one, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hUo : PolarisedDeformation.One D U := fun i k => by
    rw [hU1, add_sub_cancel_left]; exact hX i k
  have hT : 1 + T - 1 ∈ maximalIdeal D.R := by rw [add_sub_cancel_left]; exact th1.X_max _
  obtain ⟨⟨χ', hU⟩, -⟩ := (hF l E F fF fE).1 P D (1 + T) hat.2.1 hT
  have h1 := res_one hF fF fE hat.2.1 hU hT
  have L₂ := isLift_unramified_twist hU h1 (LocalLiftingRing.A.lift_push (𝔠 := maximalIdeal D.R) L jD fun r hr => LocalLiftingRing.A.map_max _ hr)
  obtain ⟨c, hc, -⟩ := u.2 D _ (th3.isLift_conjRep L₂ hUo)
  let a : Fin (2 * 2 + 1) → B.R := Fin.lastCases (t - 1) fun k => (γ.val - 1) (e.symm k).1 (e.symm k).2
  have haL : a (Fin.last _) = t - 1 := Fin.lastCases_last
  have ha : ∀ k, a k ∈ maximalIdeal B.R := fun k => by
    refine Fin.lastCases ?_ (fun k => ?_) k
    · rw [haL]; exact ht
    · simpa [a] using hγ _ _
  obtain ⟨W, ⟨hW1, hW2⟩, -⟩ := (th1.cop_ps C' (2 * 2 + 1)).up B (fun _ => j.comp f') a ha
  have hWj : ∀ r, W (jD r) = j (f' r) := fun r => AlgHom.congr_fun (hW1 ()) r
  have hWU : Matrix.GeneralLinearGroup.map (W : D.R →+* B.R) U = γ := Units.ext <| by
    ext i k
    change W (U.val i k) = γ.val i k
    rw [hU1, Matrix.add_apply, map_add]
    change W ((1 : Matrix (Fin 2) (Fin 2) D.R) i k) + W (MvPowerSeries.X _) = _
    rw [hW2]
    simp only [a, Fin.lastCases_castSucc, Equiv.symm_apply_apply, Matrix.sub_apply, Matrix.one_apply, e]
    split_ifs <;> simp
  have hWT : W (1 + T) = t := by
    rw [map_add, map_one]
    change 1 + W (MvPowerSeries.X _) = t
    rw [hW2, haL, add_sub_cancel]
  have hWχ : ∀ g ∈ loc F P, χ g = um (W : D.R →+* B.R) χ' g := fun g hg =>
    ((hF l E F fF fE).1 P B t hat.2.1 ht).2 _ _ hUχ (hWT ▸ unr_map W hU) g hg
  have hWc : W.comp c = f := by
    obtain ⟨f₀, -, hf₀⟩ := u.2 B (push (f : Rv.R →+* B.R) ρv)
      (LocalLiftingRing.A.lift_push (𝔠 := maximalIdeal B.R) u.1 f fun r hr => LocalLiftingRing.A.map_max _ hr)
    refine (hf₀ _ fun g hg => ?_).trans (hf₀ _ fun g hg => rfl).symm
    rw [AlgHom.comp_toRingHom, th3.push_comp, th3.push_cj' _ hc hg, hWU, hf g hg]
    refine Units.ext ?_
    have e1 : (push (W : D.R →+* B.R) (LocalGlobalTorsion.twistAux₂ χ' (push (jD : C'.R →+* D.R) s)) g).val =
        (χ g : B.R) • (push (j : A.R →+* B.R) σ g).val := by
      ext i k
      show W ((χ' g : D.R) * jD ((s g).val i k)) = (χ g : B.R) * j ((σ g).val i k)
      rw [map_mul, hWj, hWχ g hg, map_unit_character_val, ← pf g hg]
      rfl
    show γ.val * (push (W : D.R →+* B.R) (LocalGlobalTorsion.twistAux₂ χ' (push (jD : C'.R →+* D.R) s)) g).val * γ⁻¹.val =
      (χ g : B.R) • (γ.val * (push (j : A.R →+* B.R) σ g).val * γ⁻¹.val)
    rw [e1, Matrix.mul_smul, Matrix.smul_mul]
  intro r hr
  have hcr : c r = 0 := sep_ps fE sep _ _ fun z => by
    obtain ⟨⟨σz, hz⟩, hl⟩ := (LocalLiftingRing.A.alg.ptInt l E Rv (z.comp c) fE).2.2 2 _ ρb ρv u.1
    exact ca1.mem_van.1 hr (z.comp c) ((hpt _ σz hz).2
      (pt_box hF fF fE hat jD L pts hU hT c hc z hz (hl σz hz)))
  refine RingHom.mem_ker.2 ?_
  rw [← hWc, AlgHom.comp_apply, hcr, map_zero]

end DerivedPatching.TameEquationsCharpoly
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation Filter

namespace DerivedPatching.UltrafilterChevalleyLimit
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem exists_ultrafilter_limit_adic (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) {ι : Type} (U : Ultrafilter ι) (a : ι → A.R) :
    ∃ L, ∀ n, ∀ᶠ i in (U : Filter ι), L - a i ∈ maximalIdeal A.R ^ n := by
  have h : ∀ n, ∃ b, ∀ᶠ i in (U : Filter ι), b - a i ∈ maximalIdeal A.R ^ n := fun n => by
    have := ca2.fin_pow fd A n
    obtain ⟨c, hc⟩ := (U.map fun i => Ideal.Quotient.mk (maximalIdeal A.R ^ n) (a i)).eq_pure_of_finite
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h1 : {Ideal.Quotient.mk (maximalIdeal A.R ^ n) b} ∈ U.map fun i =>
      Ideal.Quotient.mk (maximalIdeal A.R ^ n) (a i) := by rw [hc]; simp
    exact ⟨b, Filter.mem_of_superset (Ultrafilter.mem_map.1 h1) fun i hi =>
      Ideal.Quotient.eq.1 (Eq.symm hi)⟩
  choose b hb using h
  have := A.complete
  obtain ⟨L, hL⟩ := prec_ex (I := maximalIdeal A.R) b fun m n h => by
    obtain ⟨i, h1, h2⟩ := ((hb m).and (hb n)).exists
    simpa using sub_mem h1 (Ideal.pow_le_pow_right h h2)
  exact ⟨L, fun n => (hb n).mono fun i h => by simpa using sub_mem h (hL n)⟩

theorem chevalley_lemma_vanishing_le_maximalIdeal_pow (fd : FiniteDimensional ℚ_[l] E) (S : CompleteNoetherianLocalAlgebra E) (sep : ∀ c : S.R, (∀ y : Pt S, y c = 0) → c = 0)
    (N : ℕ) : ∃ s : Finset (Pt S), van S (s : Set (Pt S)) ≤ maximalIdeal S.R ^ N := by
  by_contra hc
  have hx : ∀ s : Finset (Pt S), ∃ r, (∀ y ∈ s, y r = 0) ∧ r ∉ maximalIdeal S.R ^ N := fun s => by
    obtain ⟨r, h1, h2⟩ := SetLike.not_le_iff_exists.1 (not_exists.1 hc s)
    exact ⟨r, fun y hy => ca1.mem_van.1 h1 y hy, h2⟩
  choose x hx0 hxN using hx
  obtain ⟨L, hL⟩ := exists_ultrafilter_limit_adic fd S (Ultrafilter.of atTop) x
  have h0 : L = 0 := sep L fun y => by
    obtain ⟨c, hc1, hc2⟩ := (LocalLiftingRing.A.alg.ptInt l E S y fd).2.1
    have hc0 : 0 ≤ c := by simpa using hc2 1 0 (by simp)
    have hn : ∀ n, ‖y L‖ ≤ c ^ n := fun n => by
      obtain ⟨s, h1, h2⟩ := ((hL n).and (Ultrafilter.of_le _ (eventually_ge_atTop {y}))).exists
      have := hc2 n _ h1
      rwa [map_sub, hx0 s y (h2 (by simp)), sub_zero] at this
    exact norm_eq_zero.1 (le_antisymm
      (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1) hn) (norm_nonneg _))
  obtain ⟨s, h1⟩ := (hL N).exists
  exact hxN s (by simpa [h0] using h1)

theorem sep_q (fE : FiniteDimensional ℚ_[l] E) (Q : CompleteNoetherianLocalAlgebra E) (hr : IsReduced Q.R)
    (tf : ∀ c : Q.R, (l : Q.R) * c = 0 → c = 0) (c : Q.R) (hz : ∀ y : Pt Q, y c = 0) : c = 0 := by
  have hn : IsNilpotent ((l : Q.R) * c) := by
    rw [← mem_nilradical, nilradical_eq_sInf]
    refine Ideal.mem_sInf.2 fun {p} hp => ?_
    have hp' : p.IsPrime := hp
    by_contra hc
    obtain ⟨x, -, hx⟩ := LocalLiftingRing.A.dens_a fE Q p hp' (fun e => hc (p.mul_mem_right _ e)) c
      (fun e => hc (p.mul_mem_left _ e))
    exact hx (hz x)
  exact tf c hn.eq_zero

noncomputable def qm (S : CompleteNoetherianLocalAlgebra E) (J : Ideal S.R) (hJ : J ≤ maximalIdeal S.R) :
    S.R →ₐ[OE E] (quotientCompleteLocal S J hJ).R := Ideal.Quotient.mkₐ (OE E) J
theorem quotient_map_surjective (S : CompleteNoetherianLocalAlgebra E) (J : Ideal S.R) (hJ : J ≤ maximalIdeal S.R) :
    Function.Surjective (qm S J hJ) := Ideal.Quotient.mk_surjective
theorem quotient_map_eq_zero_iff₂ (S : CompleteNoetherianLocalAlgebra E) (J : Ideal S.R) (hJ : J ≤ maximalIdeal S.R) {r : S.R} :
    qm S J hJ r = 0 ↔ r ∈ J := Ideal.Quotient.eq_zero_iff_mem
theorem exists_lift_quotientCompleteLocal (S : CompleteNoetherianLocalAlgebra E) (J : Ideal S.R) (hJ : J ≤ maximalIdeal S.R) {T : Type} [CommRing T]
    [Algebra (OE E) T] (f : S.R →ₐ[OE E] T) (h : ∀ r ∈ J, f r = 0) :
    ∃ f' : (quotientCompleteLocal S J hJ).R →ₐ[OE E] T, ∀ r, f' (qm S J hJ r) = f r :=
  ⟨Ideal.Quotient.liftₐ J f h, fun _ => rfl⟩

theorem fin_q (fd : FiniteDimensional ℚ_[l] E) (S : CompleteNoetherianLocalAlgebra E) (s : Finset (Pt S))
    (hJ : van S (s : Set (Pt S)) ≤ maximalIdeal S.R) : Module.Finite (OE E) (quotientCompleteLocal S _ hJ).R := by
  have := noethO fd
  have := fun y : s => ca1.fin_pt fd S y.1
  obtain ⟨f', hf'⟩ := exists_lift_quotientCompleteLocal S _ hJ (AlgHom.pi fun y : s => y.1.rangeRestrict)
    fun r hr => funext fun y => Subtype.ext (ca1.mem_van.1 hr y.1 y.2)
  refine Module.Finite.of_injective f'.toLinearMap fun a b hab => ?_
  rw [← sub_eq_zero]
  obtain ⟨r, hr⟩ := quotient_map_surjective S _ hJ (a - b)
  have h0 : f' (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hab
  rw [← hr] at h0 ⊢
  rw [hf'] at h0
  exact (quotient_map_eq_zero_iff₂ S _ hJ).2 (ca1.mem_van.2 fun y hy =>
    congrArg Subtype.val (congrFun h0 ⟨y, hy⟩))
end DerivedPatching.UltrafilterChevalleyLimit
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation

namespace DerivedPatching.UltrafilterChevalleyLimit
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem push_at {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {ρ ρ' : Rep n A} {g : G}
    (h : ρ g = ρ' g) : push f ρ g = push f ρ' g := by simp only [LocalLiftingRing.push, h]

theorem over_of {H : Subgroup G} {ρb : Rep n (kl l)} {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep n A.R}
    (L : IsLift E H ρb (maximalIdeal A.R) ρ) : Over E H ρb := by
  have e : ∀ g ∈ H, push (rr A) ρ g = ρb g := fun g hg => Units.ext (Matrix.ext fun i k => by
    obtain ⟨o, h1, h2⟩ := L.red g hg i k
    exact ((residueMap_eq_iff_sub_mem_maximalIdeal A).2 h1).trans h2)
  refine ⟨fun g hg h hh => ?_, ?_, fun g hg i k => ?_⟩
  · rw [← e _ (H.mul_mem hg hh), ← e g hg, ← e h hh]
    exact IsHom.push _ L.hom g hg h hh
  · obtain ⟨U, hU, h⟩ := L.cont 1
    obtain ⟨N, fN, hN⟩ := nhds_Gal hU
    refine ⟨N, fN, fun g hg hg' => ?_⟩
    rw [← e g hg]
    refine Units.ext (Matrix.ext fun i k => ?_)
    have h1 := h g (hN hg') hg i k
    rw [pow_one, ← ker_residueMap, RingHom.mem_ker, Matrix.sub_apply, map_sub, sub_eq_zero] at h1
    refine h1.trans ?_
    simp [Matrix.one_apply, apply_ite (rr A)]
  · obtain ⟨o, -, h2⟩ := L.red g hg i k
    exact ⟨o, h2⟩

theorem kill {H : Subgroup G} (hcl : IsClosed (H : Set G)) {ρb : Rep n (kl l)} {S : Rep n (Ol l) → Prop}
    (fE : FiniteDimensional ℚ_[l] E) {Rv A : CompleteNoetherianLocalAlgebra E} {ρv : Rep n Rv.R} {ρ : Rep n A.R}
    (U : IsUniv E H ρb Rv ρv) {J : Ideal Rv.R} (qJ : IsQuot H Rv ρv S J)
    (hL : IsLift E H ρb (maximalIdeal A.R) ρ) (hC : CoveredByFlatLiftAfterInjection H ρb S A ρ) {w : Rv.R →ₐ[OE E] A.R}
    (hw : ∀ g ∈ H, push (w : Rv.R →+* A.R) ρv g = ρ g) : ∀ r ∈ J, w r = 0 := by
  obtain ⟨E', hE, C, B, iB, f, j, σ, fE', fB, hj, hfo, L, hp, sep, pts⟩ := hC
  let alE : Algebra (OE E) C.R := ((algebraMap (OE E') C.R).comp (inc hE)).toAlgebra
  have L' : IsLift E H ρb (maximalIdeal C.R) σ := ⟨L.hom, L.cont, fun g hg i k => by
    obtain ⟨o, -, h2⟩ := hL.red g hg i k
    obtain ⟨o', h3, h4⟩ := L.red g hg i k
    refine ⟨o, ?_, h2⟩
    have h5 : ‖((o' - inc hE o : OE E') : Ql l)‖ < 1 :=
      residue_eq_zero_iff_norm_lt_one₃.1 (by rw [map_sub, rs_inc_eq_rs, h4, h2, sub_self])
    have h6 := add_mem h3 (C.lam _ h5)
    rw [map_sub] at h6
    convert h6 using 1
    change _ - algebraMap (OE E') C.R (inc hE o) = _
    ring⟩
  obtain ⟨gen, ex⟩ := LocalLiftingRing.extendedUniversalProperty_holds l n E H ρb Rv ρv fE hcl U
  obtain ⟨v, -, hv⟩ := ex C.R (maximalIdeal C.R) σ C.complete
    (fun o ho => C.lam (inc hE o) ho) L'
  have hvJ : ∀ r ∈ J, v r = 0 := fun r hr => sep _ fun y => by
    have hx : ∀ o, y (v (algebraMap (OE E) Rv.R o)) = algebraMap (OE E) (Ql l) o := fun o => by
      rw [v.commutes]; exact y.commutes (inc hE o)
    let x : Pt Rv := AlgHom.mk ((y : C.R →+* Ql l).comp (v : Rv.R →+* C.R)) hx
    obtain ⟨⟨s, hs⟩, -⟩ := (LocalLiftingRing.A.alg.ptInt l E' C y fE').2.2 n H ρb σ L
    have hxs : IsPt H ρv (x : Rv.R →+* Ql l) s := fun g hg =>
      (th3.push_comp (v : Rv.R →+* C.R) (y : C.R →+* Ql l) ρv g).trans
        ((push_at _ (hv g hg)).trans (hs g hg))
    exact (qJ.pts x s hxs).2 (pts y s hs) hr
  have key : ∀ t ∈ Algebra.adjoin (OE E) {e : Rv.R | ∃ g ∈ H, ∃ i k, e = (ρv g).val i k},
      j (w t) = f (v t) := fun t ht => by
    induction ht using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨g, hg, i, k, rfl⟩ := hy
      have e1 : w ((ρv g).val i k) = (ρ g).val i k := by rw [← hw g hg]; rfl
      have e2 : v ((ρv g).val i k) = (σ g).val i k := by rw [← hv g hg]; rfl
      rw [e1, e2]
      exact (congrArg (fun M : GL (Fin n) B => M.val i k) (hp g hg)).symm
    | algebraMap o =>
      rw [w.commutes, v.commutes]
      exact (hfo o).symm
    | add a b _ _ ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  intro r hr
  obtain ⟨t, ht, hd⟩ := gen r (Nat.card B)
  have e1 : j (w r) = j (w t) := ca2.pow_ker (j.comp (w : Rv.R →+* A.R)) hd
  have e2 : f (v r) = f (v t) := ca2.pow_ker (f.comp (v : Rv.R →+* C.R)) hd
  refine hj ?_
  rw [e1, key t ht, ← e2, hvJ r hr, map_zero, map_zero]
end DerivedPatching.UltrafilterChevalleyLimit
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation

namespace DerivedPatching.TameEquationsCharpoly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem above (hFL : ∀ (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep 2 (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep 2 R.R)
      (Z : Set (Pt R)), At l k P → Dec P ≤ Gal k → FiniteDimensional ℚ_[l] E →
      IsUniv E (loc k P) ρb R ρ →
      Z = {y : Pt R | ∃ σ, IsPt (loc k P) ρ (y : R.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box 2 1 k P σ} →
      Z.Nonempty → IsGeometricallyIrreducibleSet R Z ∧ ∃ μ : Fin 2 → ℕ, (∀ i, μ i ≤ 1) ∧ ∀ σ ∈ Lifts (loc k P) ρb,
        TameTaylorWilesSystems.Box 2 1 k P σ → PadicHodge.D.dR 2 l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ))
    (hF : DerivedPatching.G.FrmEx) {F : Fld} {P : Ideal Zb} {ρb : Rep 2 (kl l)} {τ : G} {c : (OE E)ˣ} {σ₀ : Rep 2 (Ol l)}
    (fF : FiniteDimensional ℚ F) (fE : FiniteDimensional ℚ_[l] E) (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    (hdec : Dec P ≤ Gal F) (lar : Large E F P) (ov : Over E (loc F P) ρb) (h₀ : σ₀ ∈ Lifts (loc F P) ρb)
    (b₀ : TameTaylorWilesSystems.Box 2 1 F P σ₀) : LocalLiftingRingConclusion E F P ρb τ c := by
  obtain ⟨Rv, ρv, u⟩ := LocalLiftingRing.univ_exists l 2 E F P ρb fE fF hP ov
  have t : At l F P := ⟨fF, hP, hl⟩
  have sit : PerfectRingCohomology.UniversalLiftingRingData F P E ρb Rv ρv := ⟨t, fE, lar, u⟩
  obtain ⟨J, qJ, -⟩ := PerfectRingCohomology.boxCrystallineQuotientExists_holds 2 l F P E ρb Rv ρv 1 sit
  have hpt : ∀ (x : Pt Rv) σ, IsPt (loc F P) ρv (x : Rv.R →+* Ql l) σ →
      (x ∈ V Rv J ↔ TameTaylorWilesSystems.Box 2 1 F P σ) := fun x σ hx => qJ.pts x σ hx
  have hex : ∀ x : Pt Rv, ∃ σ, IsPt (loc F P) ρv (x : Rv.R →+* Ql l) σ := fun x =>
    ((LocalLiftingRing.A.alg.ptInt l E Rv x fE).2.2 2 _ ρb ρv u.1).1
  have hlift : ∀ (x : Pt Rv) σ, IsPt (loc F P) ρv (x : Rv.R →+* Ql l) σ → σ ∈ Lifts (loc F P) ρb :=
    fun x σ hx => ((LocalLiftingRing.A.alg.ptInt l E Rv x fE).2.2 2 _ ρb ρv u.1).2 σ hx
  have hV : V Rv (van Rv (V Rv J)) = V Rv J := th3.V_van J
  obtain ⟨x₀, hx₀⟩ := LocalLiftingRing.A.alg.pt_ex fE (LocalLiftingRing.goodLoc l F P Fact.out fF hP) u h₀
  have hZ : (V Rv J).Nonempty := ⟨x₀, (hpt x₀ σ₀ hx₀).2 b₀⟩
  have hZe : V Rv J = {y : Pt Rv | ∃ σ, IsPt (loc F P) ρv (y : Rv.R →+* Ql l) σ ∧ TameTaylorWilesSystems.Box 2 1 F P σ} := by
    ext x; obtain ⟨σ, hσ⟩ := hex x
    exact ⟨fun h => ⟨σ, hσ, (hpt x σ hσ).1 h⟩, fun ⟨σ', h1, h2⟩ => (hpt x σ' h1).2 h2⟩
  obtain ⟨hG, μ, hμ, hdR⟩ := hFL E F P ρb Rv ρv _ t hdec fE u hZe hZ
  have qD : IsQuot (loc F P) Rv ρv
      (PadicHodge.D.S F F P fun _ => Finset.univ.val.map fun i => (μ i : ℤ)) (van Rv (V Rv J)) := by
    refine ⟨(Ideal.isRadical_iff_quotient_reduced _).1 fun r ⟨n, hn⟩ => ca1.mem_van.2 fun y hy =>
      eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact ca1.mem_van.1 hn y hy), th3.quotientEllTorsionFree_van _, fun x σ hx => ?_⟩
    change x ∈ V Rv (van Rv (V Rv J)) ↔ _
    rw [hV, hpt x σ hx]
    refine ⟨fun hb => ⟨hdR σ (hlift x σ hx) hb, hb.1⟩, fun hs => ⟨hs.2, _, hs.1, fun j _ z hz => ?_⟩⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hμ i⟩
  have hPr : (van Rv (V Rv J)).IsPrime := ca1.van_prime hG
  have hk := (PerfectRingCohomology.dimLe 2 l F P E ρb Rv ρv _ _ sit qD).1
  have hkd := PerfectRingCohomology.dimEq 2 l F P E ρb Rv ρv _ _ sit qD _ ⟨⟨hPr, le_rfl⟩, fun _ h _ => h.2⟩
  have hG' : IsGeometricallyIrreducibleSet Rv (V Rv (van Rv (V Rv J))) := by rw [hV]; exact hG
  have hb := th3.dm_le_sq_add_deg_mul (l := l) (a := 2) F P μ
  have hdg := deg_le (l := l) hdec
  refine ⟨Rv, ρv, fun _ => van Rv (V Rv J), _, u, fun _ => hk, hG', by rw [hV]; exact hk,
    fun y hy => ?_, ?_, fun y s hy hL => ?_, fun k A B σ j γ t' f _ hL hγ ht hC => ?_⟩
  · rw [hV]
    exact th3.iharaAvoidance_self_of_kd_eq hPr hG' hy hkd
  · rw [if_pos hl]
    refine hb.trans ?_
    norm_num
    omega
  · rw [LcP, if_pos hl] at hL
    show y ∈ V Rv (van Rv (V Rv J))
    rw [hV]; exact (hpt y s hy).2 hL
  · rw [LcA, if_pos hl] at hL
    exact cov_le hF fF fE t u hpt hL hγ ht hC

end DerivedPatching.TameEquationsCharpoly

theorem DerivedPatching.G.local_lifting_rings_of_framed_exists (hF : DerivedPatching.G.FrmEx) : DerivedPatching.G.Loc := by
  obtain ⟨C₀, hC⟩ := TameTaylorWilesSystems.L.fLirr 2 1
  refine ⟨max C₀ 2, ?_⟩
  intro l _ E F P ρb τ c σ₀ hL fF fE hP hLa ov h₀ hLc hA
  have h1 : C₀ < l := (le_max_left _ _).trans_lt hL.1
  have h2 : 2 < l := (le_max_right _ _).trans_lt hL.1
  by_cases hl : (l : Zb) ∈ P
  · rw [DerivedPatching.LcP, if_pos hl] at hLc
    exact DerivedPatching.TameEquationsCharpoly.above (fun E k P ρb R ρ Z a b c d e f => hC l E k P ρb R ρ Z h1 a b c d e f) hF fF fE hP hl
      (hL.2 P hP hl) (hLa hl) ov h₀ hLc
  · obtain ⟨a, b, c', d, e⟩ := hA hl
    exact DerivedPatching.TameEquationsCharpoly.away h2 fF fE hP hl ov a b c' d e

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation

namespace DerivedPatching.UltrafilterChevalleyLimit
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

theorem build {H : Subgroup G} {ρb : Rep n (kl l)} {S : Rep n (Ol l) → Prop}
    (fE : FiniteDimensional ℚ_[l] E) {Rv A : CompleteNoetherianLocalAlgebra E} {ρv : Rep n Rv.R} {ρ : Rep n A.R} [Finite A.R]
    (U : IsUniv E H ρb Rv ρv) {J : Ideal Rv.R} (qJ : IsQuot H Rv ρv S J) {w : Rv.R →ₐ[OE E] A.R}
    (hw : ∀ g ∈ H, push (w : Rv.R →+* A.R) ρv g = ρ g) (hk : ∀ r ∈ J, w r = 0) :
    LocalGlobalTorsion.Cov H ρb S A ρ := by
  have hJm : J ≤ maximalIdeal Rv.R := le_maximalIdeal fun e => one_ne_zero (α := A.R) (by
    simpa using hk 1 (e ▸ Submodule.mem_top))
  let Q := quotientCompleteLocal Rv J hJm
  let q := qm Rv J hJm
  have red : IsReduced Q.R := qJ.red
  have tf : ∀ c : Q.R, (l : Q.R) * c = 0 → c = 0 := fun c hc => by
    obtain ⟨r, rfl⟩ := quotient_map_surjective Rv J hJm c
    refine (quotient_map_eq_zero_iff₂ Rv J hJm).2 (qJ.tf r ((quotient_map_eq_zero_iff₂ Rv J hJm).1 ?_))
    rw [map_mul, map_natCast]; exact hc
  obtain ⟨w', hw'⟩ := exists_lift_quotientCompleteLocal Rv J hJm w hk
  obtain ⟨m, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (maximalIdeal A.R).fg_of_isNoetherianRing
  let D := th1.psC Q m
  obtain ⟨W, ⟨hW1, hW2⟩, -⟩ := (th1.cop_ps Q m).up A (fun _ => w') a fun i =>
    ha ▸ Submodule.subset_span ⟨i, rfl⟩
  have hWj : ∀ r, W (th1.constPowerSeriesAlgHom Q m r) = w' r := fun r => AlgHom.congr_fun (hW1 ()) r
  have sW : Function.Surjective W := ca1.surj_hom W (ha ▸ Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact hW2 i ▸ Ideal.mem_map_of_mem _ (th1.X_max i)))
  obtain ⟨s, hs⟩ := UltrafilterChevalleyLimit.chevalley_lemma_vanishing_le_maximalIdeal_pow fE D (TameEquationsCharpoly.sep_ps fE (sep_q fE Q red tf) m) (Nat.card A.R)
  have hK : ∀ r ∈ van D (s : Set (Pt D)), W r = 0 := fun r hr => by
    have := ca2.pow_ker (W : D.R →+* A.R) (r := r) (s := 0) (by simpa using hs hr)
    simpa using this
  have hJ2 : van D (s : Set (Pt D)) ≤ maximalIdeal D.R := le_maximalIdeal fun e =>
    one_ne_zero (α := A.R) (by simpa using hK 1 (e ▸ Submodule.mem_top))
  obtain ⟨W', hW'⟩ := exists_lift_quotientCompleteLocal D _ hJ2 W hK
  let q₂ := qm D _ hJ2
  let c : Rv.R →ₐ[OE E] (quotientCompleteLocal D _ hJ2).R := q₂.comp ((th1.constPowerSeriesAlgHom Q m).comp q)
  have hc : ∀ r, W' (c r) = w r := fun r => by
    change W' (q₂ (th1.constPowerSeriesAlgHom Q m (q r))) = _
    rw [hW', hWj]; exact hw' r
  refine ⟨quotientCompleteLocal D _ hJ2, W', push (c : Rv.R →+* _) ρv, fun b => ?_, fin_q fE D s hJ2,
    lift_push U.1 c fun r hr => Ideal.mem_comap.2 (map_max c hr), fun g hg => ?_, fun x hx => ?_,
    fun y σ hy => ?_⟩
  · obtain ⟨d, rfl⟩ := sW b
    exact ⟨q₂ d, hW' d⟩
  · refine Eq.trans ?_ (hw g hg)
    ext i k
    exact hc _
  · obtain ⟨r, rfl⟩ := quotient_map_surjective D _ hJ2 x
    refine (quotient_map_eq_zero_iff₂ D _ hJ2).2 (ca1.mem_van.2 fun y hy => ?_)
    obtain ⟨y', hy'⟩ := exists_lift_quotientCompleteLocal D _ hJ2 y fun t ht => ca1.mem_van.1 ht y hy
    exact (hy' r).symm.trans (hx y')
  · have hxs : IsPt H ρv ((y.comp c : Pt Rv) : Rv.R →+* Ql l) σ := fun g hg =>
      Eq.trans (by ext i k; rfl) (hy g hg)
    refine (qJ.pts _ σ hxs).1 fun r hr => ?_
    have : q r = 0 := (quotient_map_eq_zero_iff₂ Rv J hJm).2 hr
    change y (q₂ (th1.constPowerSeriesAlgHom Q m (q r))) = 0
    rw [this, map_zero, map_zero, map_zero]
end DerivedPatching.UltrafilterChevalleyLimit

theorem DerivedPatching.B.covOfM : DerivedPatching.B.CovOf := fun l n h _ E k P ρb A ρ hat fE lar fA L hC => by
  obtain ⟨Rv, ρv, U⟩ := LocalLiftingRing.univ_exists l n E k P ρb fE hat.1 hat.2.1 (DerivedPatching.UltrafilterChevalleyLimit.over_of L)
  obtain ⟨J, qJ, -⟩ := PerfectRingCohomology.boxCrystallineQuotientExists_holds n l k P E ρb Rv ρv h ⟨hat, fE, lar, U⟩
  obtain ⟨w, hw, -⟩ := U.2 A ρ L
  exact DerivedPatching.UltrafilterChevalleyLimit.build fE U qJ hw (DerivedPatching.UltrafilterChevalleyLimit.kill (LocalLiftingRing.goodLoc l k P Fact.out hat.1 hat.2.1).1 fE U qJ L hC hw)

end
