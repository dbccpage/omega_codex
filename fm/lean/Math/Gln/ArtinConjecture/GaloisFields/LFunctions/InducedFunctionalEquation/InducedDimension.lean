import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.TrivialFamily
import Gln.ArtinConjecture.GaloisFields.LFunctions.FactorComparison.Main
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.ConstantFunctions
import Gln.Functoriality.Statements.ArchimedeanParameters.TrivialRepresentation
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField ArtinGalois.Par Filter
open LocalCorrespondence (lf WD)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InductionFunctionalEquation

def trivIrr (x : LocalCorrespondence.LF) : LocalCorrespondence.Irr x 1 where
  V := ℂ
  π := Representation.trivial ℂ (x.G 1) ℂ
  smooth a := by simp [Representation.trivial]
  irr := by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
    · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e : (⊥ : Submodule ℂ ℂ) = ⊤)
    · rcases eq_bot_or_eq_top W.toSubmodule with e | e
      · exact .inl (Subrepresentation.toSubmodule_injective e)
      · exact .inr (Subrepresentation.toSubmodule_injective e)

theorem trivIrr_cc (x : LocalCorrespondence.LF) : (trivIrr x).IsCentralCharacter 1 := fun z a => by
  show a = _
  simp

theorem iso_trans {x : LocalCorrespondence.LF} {n : ℕ} {V U T : WD x n} (h1 : V.Iso U) (h2 : U.Iso T) : V.Iso T := by
  obtain ⟨X, hX1, hX2⟩ := h1
  obtain ⟨Y, hY1, hY2⟩ := h2
  refine ⟨Y * X, ?_, fun w => ?_⟩
  · simp only [Units.val_mul]
    rw [← Matrix.mul_assoc, hY1, Matrix.mul_assoc, hX1, Matrix.mul_assoc]
  · simp only [Units.val_mul]
    rw [← Matrix.mul_assoc, hY2, Matrix.mul_assoc, hX2, Matrix.mul_assoc]

theorem matrix_fin_one_ext₄ {A B : LocalCorrespondence.Mat 1} (h : A 0 0 = B 0 0) : A = B := by
  ext i j; fin_cases i; fin_cases j; exact h

theorem matrix_fin_one_pow_apply₄ (N : LocalCorrespondence.Mat 1) (k : ℕ) : (N ^ k) 0 0 = N 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih]

theorem matrix_fin_one_eq_zero_of_isNilpotent₂ {N : LocalCorrespondence.Mat 1} (h : IsNilpotent N) : N = 0 := by
  obtain ⟨k, hk⟩ := h
  refine matrix_fin_one_ext₄ ?_
  have := matrix_fin_one_pow_apply₄ N k
  rw [hk, Matrix.zero_apply] at this
  rw [Matrix.zero_apply]
  exact eq_zero_of_pow_eq_zero this.symm

theorem rec_triv {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (x : LocalCorrespondence.LF) :
    (r x 1 (trivIrr x)).Iso (trivialWeilDeligneOfRank x 1) := by
  have hN := matrix_fin_one_eq_zero_of_isNilpotent₂ (r x 1 (trivIrr x)).nil
  have hρ : ∀ w, (r x 1 (trivIrr x)).ρ w = 1 := fun w => by
    have h := hL.2.2.cc x 1 (trivIrr x) 1 (trivIrr_cc x) w
    rw [Matrix.det_fin_one] at h
    refine matrix_fin_one_ext₄ ?_
    rw [h]; simp
  refine ⟨1, ?_, fun w => ?_⟩
  · simp [trivialWeilDeligneOfRank, hN]
  · simp [trivialWeilDeligneOfRank, hρ w]

variable {K : Type} [Field K] [NumberField K]

theorem loc_triv (π : AutomorphicRepresentation.Rep K 1) (hV : π.V = Submodule.span ℂ {1}) (hW : π.W = ⊥) (v : RamanujanSelberg.Pl K) :
    π.Loc v (trivIrr (lf v)).π := by
  refine ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (1 : AutomorphicRepresentation.AdelicFunction K 1), ⟨(1 : ℂ), ?_⟩, fun (y : ℂ) => ⟨?_, fun g => ?_⟩⟩
  · rw [hW, Submodule.mem_bot]
    intro h0
    have h1 : ((1 : ℂ) * 1 : ℂ) = 0 := congrFun h0 1
    simp at h1
  · rw [hV]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self 1)
  · rw [hW, Submodule.mem_bot]
    funext h
    exact sub_self (y * (1 : ℂ))

theorem recFin_triv {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (π : AutomorphicRepresentation.Rep K 1)
    (hV : π.V = Submodule.span ℂ {1}) (hW : π.W = ⊥) {ψ1 : AutomorphicRepresentation.Fam K (triv K 1).n} (h1 : IsSameParameterFamily (triv K 1) ψ1) :
    π.RecFin r ψ1 := fun v =>
  ⟨trivIrr (lf v), loc_triv π hV hW v, iso_trans (rec_triv hL (lf v)) (h1.1 v)⟩

theorem chC_zero_zero (z : ℂ) : ArchimedeanLanglandsParameter.complexQuasiCharacter 0 0 z = 1 := by simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]

theorem weil_element_eq_complex_of_imJ_imK_zero {τ : K →+* ℂ} (x : ArchimedeanLanglandsParameter.W τ) (h1 : x.1.val.imJ = 0) (h2 : x.1.val.imK = 0) :
    x.1.val = ((⟨x.1.val.re, x.1.val.imI⟩ : ℂ) : Quaternion ℝ) := by
  ext <;> simp [h1, h2]

def jq : Quaternion ℝ := ⟨0, 0, 1, 0⟩
def jqi : Quaternion ℝ := ⟨0, 0, -1, 0⟩

theorem inv_j_eq : jq⁻¹ = jqi := by
  apply inv_eq_of_mul_eq_one_right
  apply Quaternion.ext
  · rw [Quaternion.re_mul]; simp [jq, jqi]
  · rw [Quaternion.imI_mul]; simp [jq, jqi]
  · rw [Quaternion.imJ_mul]; simp [jq, jqi]
  · rw [Quaternion.imK_mul]; simp [jq, jqi]

theorem inf_triv {ψ1 : AutomorphicRepresentation.Fam K 1} (h1 : IsSameParameterFamily (triv K 1) ψ1) (τ : K →+* ℂ) (x : ArchimedeanLanglandsParameter.W τ)
    (v : Fin 1 → ℂ) : (ψ1.inf τ) x v = v := by
  set a := ψ1.inf τ
  suffices key : ∃ b : Module.Basis (Fin 1) ℂ (Fin 1 → ℂ), ∀ y : ArchimedeanLanglandsParameter.W τ, a y (b 0) = b 0 by
    obtain ⟨b, hb⟩ := key
    have hv : v = b.repr v 0 • b 0 := by
      conv_lhs => rw [← b.sum_repr v]
      simp
    rw [hv, map_smul, hb]
  by_cases hr : (InfinitePlace.mk τ).IsReal
  · have h1r : HasRealParameter₂ (n := 1) (ψ1.inf τ) ((triv K 1).re _ hr) := h1.2.1 τ hr
    obtain ⟨b, l, u, e, j, hj, hW, he, hP⟩ := h1r
    simp only [triv, Fin.sum_univ_one, Multiset.replicate_one] at hP
    have hl : l 0 = 0 ∧ u 0 = 0 ∧ ¬ Odd (e 0) := by
      by_cases h0 : 0 < (l 0).toNat
      · rw [dif_pos h0, Multiset.singleton_inj] at hP
        simp at hP
      · rw [dif_neg h0] at hP
        by_cases hl0 : l 0 = 0
        · rw [if_pos hl0, Multiset.singleton_inj] at hP
          simp only [Prod.mk.injEq, Sum.inl.injEq] at hP
          obtain ⟨⟨he1, hu1⟩, hu2⟩ := hP
          refine ⟨hl0, Complex.ext (by simpa using hu2.symm) (by simpa using hu1.symm), ?_⟩
          simpa using he1.symm
        · rw [if_neg hl0] at hP
          exact absurd hP (Multiset.singleton_ne_zero _)
    obtain ⟨hl0, hu0, he0⟩ := hl
    have hC : ∀ y : ArchimedeanLanglandsParameter.W τ, y.1.val.imJ = 0 → y.1.val.imK = 0 → a y (b 0) = b 0 := fun y h1 h2 => by
      rw [hW.1 y _ 0 (weil_element_eq_complex_of_imJ_imK_zero y h1 h2), hl0, hu0, chC_zero_zero, one_smul]
    refine ⟨b, fun y => ?_⟩
    rcases ArchimedeanWeilGroup.WeilGroupStructure.W_cases τ y with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hC y h1 h2
    · set y' : ArchimedeanLanglandsParameter.W τ := y * j⁻¹ with hy'
      have hy : y = y' * j := by rw [hy', inv_mul_cancel_right]
      have hjj : a j (b 0) = b 0 := by
        rw [he 0 hl0, (Nat.not_odd_iff_even.1 he0).neg_one_pow, one_smul]
      have hj' : (j.1.val : Quaternion ℝ) = jq := hj
      have hv : y'.1.val = y.1.val * jqi := by
        rw [hy']
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, Units.val_inv_eq_inv_val, hj', inv_j_eq]
      rw [hy, map_mul, Module.End.mul_apply, hjj]
      refine hC y' ?_ ?_
      · rw [hv, Quaternion.imJ_mul]; simp [jqi, h1, h2]
      · rw [hv, Quaternion.imK_mul]; simp [jqi, h1, h2]
  · have hc : (InfinitePlace.mk τ).IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hr
    have h1c : HasComplexParameter₂ (n := 1) (ψ1.inf τ) (if τ = (InfinitePlace.mk τ).embedding then (triv K 1).co _ hc
        else Multiset.map (fun c => (-c.1, c.2)) ((triv K 1).co _ hc)) := h1.2.2 τ hc
    obtain ⟨b, l, u, hW, hP⟩ := h1c
    have hP' : ({(l 0, u 0)} : Multiset (ℤ × ℂ)) = {((0 : ℤ), (0 : ℂ))} := by
      simp only [triv, Fin.sum_univ_one, Multiset.replicate_one] at hP
      split_ifs at hP
      · rw [← hP]
      · rw [← hP]; simp
    rw [Multiset.singleton_inj, Prod.mk.injEq] at hP'
    refine ⟨b, fun y => ?_⟩
    rcases (ArchimedeanWeilGroup.WeilGroupStructure.mem_iff τ y.1).1 y.2 with h | ⟨h, -⟩
    · rw [hW.1 y _ 0 (weil_element_eq_complex_of_imJ_imK_zero y h.1 h.2), hP'.1, hP'.2, chC_zero_zero, one_smul]
    · exact absurd (InfinitePlace.isReal_mk_iff.2 h) hr

theorem rec_one {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (π : AutomorphicRepresentation.Rep K 1)
    (hV : π.V = Submodule.span ℂ {1}) (hW : π.W = ⊥) {ψ1 : AutomorphicRepresentation.Fam K 1} (h1 : IsSameParameterFamily (triv K 1) ψ1) : π.Rec r ψ1 :=
  ⟨recFin_triv hL π hV hW h1, fun τ => ArchimedeanWeilGroup.trivRep K 1 π τ (ψ1.inf τ) hV fun x i => by
    fin_cases i
    simp [inf_triv h1 τ x]⟩

theorem ind_cast {F : Type} [Field F] [NumberField F] [Algebra F K] {n l l' : ℕ} (h : l = l')
    {φ : AutomorphicRepresentation.Fam K n} {ψ : AutomorphicRepresentation.Fam F l} (hi : φ.Ind ψ) : φ.Ind (h ▸ ψ) := by
  subst h; exact hi

theorem eps_cast {F : Type} [Field F] [NumberField F] {l l' : ℕ} (h : l = l') (ε : LocalCorrespondence.EpsilonFactorFunction) (A : CompletedLFunctionResults.Aux F)
    (ψ : AutomorphicRepresentation.Fam F l) : CompletedLFunctionResults.globalEpsilon ε A (h ▸ ψ) = CompletedLFunctionResults.globalEpsilon ε A ψ := by
  subst h; rfl

theorem epsOne1 {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hP : ArtinGalois.DeligneLocalConstants.Loc)
    (hLent : ArtinGalois.AutomorphicParameterComparison.Lent) (hBr : ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison) {F : Type} [Field F] [NumberField F] [Algebra F K]
    {θ : Fam F} (hθ : Ind (triv K 1) θ) (hn : θ.n = 1 * Module.finrank F K)
    {D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)} {D' : ∀ w : RamanujanSelberg.Pl K, LocalCorrespondence.Ms (lf w)} {Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W}
    {Φ' : ∀ w : RamanujanSelberg.Pl K, (lf w).W} (hD : StdPsi D) (hD' : StdPsi D') (hΦ : IsGeometricFrobeniusFamily Φ) (hΦ' : IsGeometricFrobeniusFamily Φ') (s : ℂ) :
    (∏ᶠ v, (θ.fin v).eps ε (Φ v) (D v).ψ s) * epsilonInfinite θ =
      (∏ᶠ w, ((triv K 1).fin w).eps ε (Φ' w) (D' w).ψ s) * epsilonInfinite (triv K 1) := by
  obtain ⟨ψ1, h1⟩ := (hBr.1 K).1 (triv K 1)
  obtain ⟨ψθ, h2⟩ := (hBr.1 F).1 θ
  have hind : ψ1.Ind ψθ := ((hBr.2.2 F K).1 (triv K 1) θ ψ1 ψθ h1 h2).1 hθ
  obtain ⟨π, hW, hV, -⟩ := AutomorphicRepComparison.ConstantFunctions.constants (F := K) 1
  have hcusp : π.Cuspidal := ⟨Nat.one_pos, hW, fun φ _ i hi1 hi2 => absurd hi2 (by omega)⟩
  have hrec : π.Rec r ψ1 := rec_one hL π hV hW h1
  set A := ArtinGaloisProofs.LEpsilonFactorComparison₂.aux D Φ hD hΦ with hA
  set B := ArtinGaloisProofs.LEpsilonFactorComparison₂.aux D' Φ' hD' hΦ' with hB
  have hc : (B.c : K) = algebraMap F K (A.c : F) := by simp [hA, hB, ArtinGaloisProofs.LEpsilonFactorComparison₂.aux]
  have key := (((hLent.h4 a ε r hL F).2.2.2 K).1 1 π ψ1 (hn ▸ ψθ) A B hcusp hrec (ind_cast hn hind) hc).1
  have k2 := congrFun key s
  rw [eps_cast] at k2
  obtain ⟨S0, hS0⟩ := epsSupp hL hP θ hD hΦ
  obtain ⟨T0, hT0⟩ := epsSupp hL hP (triv K 1) hD' hΦ'
  have e1 := ArtinGaloisProofs.LEpsilonFactorComparison₂.eps_eq (A := A) ε rfl (fun w => rfl) h2 S0 (fun v hv => funext fun t => by
    show (ψθ.fin v).eps ε (Φ v) (D v).ψ t = 1
    rw [← (ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts (h2.1 v) (Φ v)).2]
    exact hS0 v hv t) s
  have e2 := ArtinGaloisProofs.LEpsilonFactorComparison₂.eps_eq (A := B) ε rfl (fun w => rfl) h1 T0 (fun w hw => funext fun t => by
    show (ψ1.fin w).eps ε (Φ' w) (D' w).ψ t = 1
    rw [← (ArtinGaloisProofs.LEpsilonFactorComparison₂.iso_facts (h1.1 w) (Φ' w)).2]
    exact hT0 w hw t) s
  rw [finprod_S _ S0 fun v hv => hS0 v hv s, finprod_S _ T0 fun w hw => hT0 w hw s]
  exact e1.symm.trans (k2.trans e2)

theorem deg_over {F : Type} [Field F] [NumberField F] [Algebra F K] (w : RamanujanSelberg.Pl K) (v : RamanujanSelberg.Pl F)
    (hv : w.under (𝓞 F) = v) (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) :
    e.deg = w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) := by
  subst hv
  exact ((ArtinGalois.AbelianUnramifiedComparison.nDeg_holds llc F K w).2 e he).1

theorem ind_dim {F : Type} [Field F] [NumberField F] [Algebra F K] {φ' : Fam K} {θ : Fam F}
    (h : Ind φ' θ) : θ.n = φ'.n * Module.finrank F K := by
  obtain ⟨v⟩ : Nonempty (RamanujanSelberg.Pl F) := by
    have := ArtinGaloisProofs.e_e51.infinite_places₄ F
    infer_instance
  let ι := {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}
  have : Finite ι := ArtinGaloisProofs.e_e51.finite_over v
  let _ : Fintype ι := Fintype.ofFinite ι
  let eqv : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  choose e he using fun i => ext_over (eqv i).1 v (eqv i).2
  have hII := h.1 v _ eqv e he
  have hdeg : ∀ i, (e i).deg = (eqv i).1.asIdeal.ramificationIdx (𝓞 F) * (eqv i).1.asIdeal.inertiaDeg (𝓞 F) :=
    fun i => deg_over _ v (eqv i).2 (e i) (he i)
  have hbot : v.asIdeal ≠ ⊥ := v.ne_bot
  let E : ι ≃ v.asIdeal.primesOver (𝓞 K) :=
    { toFun := fun w => ⟨w.1.asIdeal, w.1.isPrime,
        ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal w.2).symm⟩⟩
      invFun := fun q => ⟨⟨q.1, q.2.1, fun hq => hbot (by
        rw [q.2.2.over, hq, Ideal.under, Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))])⟩, by
        ext1; exact q.2.2.over.symm⟩
      left_inv := fun w => rfl
      right_inv := fun q => rfl }
  let _ : Fintype (v.asIdeal.primesOver (𝓞 K)) := Fintype.ofEquiv ι E
  rw [hII.1, ← Finset.sum_mul, mul_comm]
  congr 1
  rw [Finset.sum_congr rfl fun i _ => hdeg i,
    Equiv.sum_comp eqv (fun w : ι => w.1.asIdeal.ramificationIdx (𝓞 F) * w.1.asIdeal.inertiaDeg (𝓞 F)),
    ← Equiv.sum_comp E.symm (fun w : ι => w.1.asIdeal.ramificationIdx (𝓞 F) * w.1.asIdeal.inertiaDeg (𝓞 F))]
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 K)]
  rfl

end ArtinGaloisProofs.InductionFunctionalEquation
