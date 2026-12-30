import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.CoefficientExtension
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.Completion
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.FlatnessAndPoints

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Finset TameTaylorWilesSystems TameTaylorWilesSystems.TameRingJordanTypes

set_option synthInstance.maxHeartbeats 200000

namespace RankTwoModularityLifting
namespace IharaAvoidanceRankTwo
section
variable {T S : Type} [CommRing T] [CommRing S]
def F (u v : T) (s : Fin 2 → T) : Matrix (Fin 2) (Fin 2) T :=
  !![s 1 + (s 0 - s 1) * (1 + u * v), -((s 0 - s 1) * u * (1 + u * v)); (s 0 - s 1) * v, s 1 - (s 0 - s 1) * u * v]
theorem F_mul (u v : T) (s t) : F u v s * F u v t = F u v (s * t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [F, mul_apply, Fin.sum_univ_two] <;> ring
theorem F_one (u v : T) : F u v 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [F]
theorem F_pow (u v : T) (s) (q : ℕ) : F u v s ^ q = F u v (s ^ q) := by
  induction q with
  | zero => rw [pow_zero, pow_zero, F_one]
  | succ q ih => rw [pow_succ, pow_succ, ih, F_mul]
theorem F_map (f : T →+* S) (u v : T) (s) : (F u v s).map f = F (f u) (f v) (f ∘ s) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [F]
theorem cnt (n : Fin 2 → ℕ) (h : ∀ j, n j = 1) (j) : n j = (univ.filter fun i => id i = j).card := by
  rw [h]; simp [filter_eq']
theorem typeIdeal_eq_bot_of_eq_one [IsDomain T] (n : Fin 2 → ℕ) (h : ∀ j, n j = 1) (u v : T) (c) : tyI n c (F u v c) = ⊥ := by
  have e : !![1 + u * v, u; v, 1]⁻¹ = !![1, -u; -v, 1 + u * v] := inv_eq_left_inv (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two] <;> ring)
  have e' : F u v c = !![1 + u * v, u; v, 1] * diagonal c * !![1, -u; -v, 1 + u * v] := by
    ext i j; simp only [mul_apply, Fin.sum_univ_two, diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [F] <;> ring
  rw [e', ← e]
  exact typeIdeal_conj_eq_bot n c _ _ (by simp [det_fin_two]) (TypeIdealGenerators.typeIdeal_diagonal_eq_bot id c n (cnt n h))
theorem F_ex {K : Type} [Field K] [IsAlgClosed K] (M : Matrix (Fin 2) (Fin 2) K) (hc : M 1 0 ≠ 0)
    (hd : (M 0 0 - M 1 1) ^ 2 + 4 * (M 0 1 * M 1 0) ≠ 0) : ∃ u v s t, F u v ![s, t] = M := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root M.charpoly (by simp)
  rw [Polynomial.IsRoot, charpoly_fin_two, trace_fin_two, det_fin_two] at hs
  simp at hs
  have hδ : 2 * s - (M 0 0 + M 1 1) ≠ 0 := fun e => hd (by
    linear_combination (2 * s - (M 0 0 + M 1 1)) * e - 4 * hs)
  obtain ⟨v, hv⟩ : ∃ v, v * (2 * s - (M 0 0 + M 1 1)) = M 1 0 := ⟨_, div_mul_cancel₀ _ hδ⟩
  obtain ⟨u, hu⟩ : ∃ u, u * M 1 0 = M 0 0 - s := ⟨_, div_mul_cancel₀ _ hc⟩
  refine ⟨u, v, s, M 0 0 + M 1 1 - s, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [F]
  · linear_combination hu + u * hv
  · refine mul_right_cancel₀ hc ?_
    linear_combination hs - (u * u * M 1 0) * hv - (s - M 1 1 + u * M 1 0) * hu
  · linear_combination hv
  · linear_combination -hu - u * hv
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q : ℕ} {z : OE E}
abbrev B (E : Cf l) : Type := MvPolynomial (Fin 2 × Fin 2) (kO E)
theorem key {K : Type} [Field K] [IsAlgClosed K] [Algebra (OE E) K] (ι : B E →ₐ[OE E] K)
    (hι : Function.Injective ι) (c : Fin 2 → OE E) (hc : ∀ j, c j - 1 ∈ maximalIdeal (OE E))
    (ψ : TameRelationRing q z 2 →ₐ[OE E] MvPolynomial (Fin 4) (OE E))
    (h1 : (aΦ q z 2).map ψ = F (.X 0) (.X 1) ![.X 2, .X 3])
    (h2 : (aσ q z 2).map ψ = F (.X 0) (.X 1) (algebraMap _ _ ∘ c))
    {L : Type} [Field L] [Algebra (OE E) L] (hL : ∀ o ∈ maximalIdeal (OE E), algebraMap _ L o = 0)
    (ev : TameRelationRing q z 2 →ₐ[OE E] L) (hev : (aσ q z 2).map ev = 1) : RingHom.ker ψ ≤ RingHom.ker ev := by
  obtain ⟨π, p1, p2⟩ := A_lift (q := q) (z := z) (T := B E) (of fun i j => .X (i, j)) 1 (by simp)
  let τ : B E →ₐ[OE E] L :=
    ⟨MvPolynomial.eval₂Hom (Ideal.Quotient.lift _ (algebraMap (OE E) L) hL) fun p => ev (aΦ q z 2 p.1 p.2),
      fun o => MvPolynomial.eval₂Hom_C _ _ _⟩
  have e1 : τ.comp π = ev := A_ext
    (by rw [AlgHom.coe_comp, ← Matrix.map_map, p1]; ext i j; exact MvPolynomial.eval₂Hom_X' _ _ _)
    (by rw [AlgHom.coe_comp, ← Matrix.map_map, p2, hev, Matrix.map_one _ (map_zero _) (map_one _)])
  obtain ⟨u, v, s, t, hF⟩ := F_ex (of fun i j => ι (.X (i, j)))
    (fun e => MvPolynomial.X_ne_zero _ (hι (e.trans (map_zero ι).symm))) fun e => by
      have := congrArg (MvPolynomial.eval fun p => if p = (0, 0) then 1 else 0) (hι (a₂ := 0)
        (a₁ := (.X (0, 0) - .X (1, 1)) ^ 2 + 4 * (.X (0, 1) * .X (1, 0))) (by simpa [map_ofNat] using e))
      simp at this
  let κ : MvPolynomial (Fin 4) (OE E) →ₐ[OE E] K := MvPolynomial.aeval ![u, v, s, t]
  have e2 : κ.comp ψ = ι.comp π := by
    refine A_ext ?_ ?_
    · rw [AlgHom.coe_comp, ← Matrix.map_map, h1, AlgHom.coe_comp, ← Matrix.map_map, p1]
      refine (F_map (κ : MvPolynomial (Fin 4) (OE E) →+* K) _ _ _).trans (Eq.trans ?_ hF)
      congr 1 <;> [simp [κ]; simp [κ]; (ext1 j; fin_cases j <;> simp [κ])]
    · rw [AlgHom.coe_comp, ← Matrix.map_map, h2, AlgHom.coe_comp, ← Matrix.map_map, p2,
        Matrix.map_one _ (map_zero _) (map_one _)]
      refine (F_map (κ : MvPolynomial (Fin 4) (OE E) →+* K) _ _ _).trans ((congrArg (F _ _) (funext fun j => ?_)).trans (F_one _ _))
      refine (κ.commutes _).trans ((ι.commutes _).symm.trans ?_)
      rw [IsScalarTower.algebraMap_apply (OE E) (kO E) (B E),
        show algebraMap (OE E) (kO E) (c j) = 1 from Ideal.Quotient.eq.2 (hc j), map_one, map_one]; rfl
  intro p hp
  have : π p = 0 := hι (by
    rw [map_zero, ← AlgHom.comp_apply, ← e2, AlgHom.comp_apply, RingHom.mem_ker.1 hp, map_zero])
  rw [RingHom.mem_ker, ← e1, AlgHom.comp_apply, this, map_zero]

variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin 2) (Fin 2) R.R}
theorem van_le (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : Fin 2 → ℕ) (h : ∀ j, n j = 1)
    (c : Fin 2 → OE E) (hc : IsRegularTameRootsOfUnity q c) (𝔮 : Ideal R.R) [𝔮.IsPrime] (hlm : PolarisedDeformation.lam R ≤ 𝔮)
    (hσ : σ.map (rq 𝔮) = 1) : PolarisedDeformation.van R (PolarisedDeformation.V R (TypeIdealOfEigenvalues n c R σ)) ≤ 𝔮 := by
  obtain ⟨ψ, h1, h2⟩ := A_lift (q := q) (z := z) (T := MvPolynomial (Fin 4) (OE E))
    (F (.X 0) (.X 1) ![.X 2, .X 3]) (F (.X 0) (.X 1) (algebraMap _ _ ∘ c)) (by
      rw [F_pow, F_mul, F_mul, mul_comm]; congr 2; ext1 j
      rw [Pi.pow_apply, Function.comp, ← map_pow, (hc.2 j).1])
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime _
  have hle := key (K := AlgebraicClosure (FractionRing (B E))) (IsScalarTower.toAlgHom (OE E) _ _)
    ((algebraMap (FractionRing (B E)) _).injective.comp (IsFractionRing.injective (B E) _)) c (fun j => (hc.2 j).2) ψ h1 h2
    (fun o ho => by rw [← (rq 𝔮).commutes, ← RingHom.mem_ker, ker_residueMap_eq_prime]; exact hlm (PolarisedDeformation.ca1.mem_lam' (mem_lam.1 ho)))
    ((rq 𝔮).comp (phi hU)) (by rw [AlgHom.coe_comp, ← Matrix.map_map, (phi_spec hU).2, hσ])
  obtain ⟨Q, hQ, hQp, hQc⟩ := going_down_phi hU fd (RingHom.ker ψ) 𝔮 fun p hp => by
    rw [Ideal.mem_comap, ← ker_residueMap_eq_prime 𝔮]; exact hle hp
  have hlQ : (l : R.R) ∉ Q := fun hl => by
    rw [← map_natCast (phi hU), ← Ideal.mem_comap, hQc, RingHom.mem_ker, map_natCast,
      ← map_natCast MvPolynomial.C, MvPolynomial.C_eq_zero] at hl
    exact l_ne (by simpa using congrArg (fun o : OE E => (o : Ql l)) hl)
  have hJc : TypeIdealOfEigenvalues n c R σ ≤ Q := by
    have e1 := typeIdeal_map₂ (phi hU : TameRelationRing q z 2 →+* R.R) n (algebraMap (OE E) _ ∘ c) (aσ q z 2)
    rw [show (aσ q z 2).map (phi hU : TameRelationRing q z 2 →+* R.R) = σ from (phi_spec hU).2] at e1
    have e2 : (fun j => algebraMap (OE E) R.R (c j)) = (phi hU : TameRelationRing q z 2 →+* R.R) ∘ algebraMap (OE E) _ ∘ c :=
      funext fun j => ((phi hU).commutes _).symm
    rw [TypeIdealOfEigenvalues, e2, ← e1, Ideal.map_le_iff_le_comap]
    refine le_trans ((Ideal.map_eq_bot_iff_le_ker (ψ : TameRelationRing q z 2 →+* MvPolynomial (Fin 4) (OE E))).1 ?_) hQc.ge
    rw [typeIdeal_map₂, RingHom.coe_coe, h2, show ψ ∘ algebraMap (OE E) (TameRelationRing q z 2) ∘ c = algebraMap (OE E) _ ∘ c from
      funext fun j => ψ.commutes _]
    exact typeIdeal_eq_bot_of_eq_one n h _ _ _
  intro r hr
  refine hQ (by_contra fun hrQ => ?_)
  obtain ⟨x, hx, hxr⟩ := dens_a fd R Q hQp hlQ r hrQ
  simp only [PolarisedDeformation.van, Ideal.mem_iInf] at hr
  exact hxr (hr x (hJc.trans hx))
theorem sub_mp {T : Type} [CommRing T] [Algebra (OE E) T] (f : R.R →ₐ[OE E] T) :
    (σ - 1).map f = σ.map f - 1 := by
  rw [← RingHom.coe_coe f, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_sub, map_one]
theorem one_of (D : Ideal R.R) [D.IsPrime] (h : (((σ - 1) ^ 1).map (rq D)).rank ≤ 0) : σ.map (rq D) = 1 := by
  rw [← sub_eq_zero, ← sub_mp]; ext i j
  exact (ker_residueMap_eq_prime D).ge (pow_one (σ - 1) ▸ entries_of_r0 D _ h i j)
end IharaAvoidanceRankTwo
open IharaAvoidanceRankTwo

theorem iA2 : T.IharaAvoidanceRankTwo₂ := by
  intro l s q _ E z n R Φ σ hS h1 c hc y hy
  have ⟨fd, ha, hq, hz, hn, hU⟩ := hS
  obtain rfl : s = 2 := by simpa [h1] using hn
  by_cases h0 : (σ.map y - 1).rank = 0
  swap
  · refine TameTaylorWilesSystems.T.iA l 2 2 q E z n R Φ σ hS c hc y hy fun j hj => ?_
    interval_cases j
    · exact ⟨∅, rfl, by simp⟩
    · exact ⟨{0}, rfl, by simp [h1]; omega⟩
    · exact ⟨univ, rfl, by omega⟩
  obtain ⟨ν, hν⟩ := jordan (σ.map y - 1) (by simpa using unipotent_of_typeIdeal_le_ker (y : R.R →+* Ql l) n hn hy)
  have hyE : y ∈ ExS R σ ν := by show IsConjugateToJordanModel ν ((σ - 1).map y); rw [sub_mp]; exact hν
  have hr : ν.r 1 = 0 := by rw [← hν.rank, pow_one, h0]
  obtain ⟨D, hD⟩ := exQ l E 2 q z R Φ σ hU fd ha hq hz ν y hyE
  have hDp := hD.1
  have hDr : ∀ j, (((σ - 1) ^ j).map (rq D)).rank ≤ ν.r j := fun j => (minIn_iff D _ _).1 (hD.2.2.2 j)
  refine ⟨D, hD.1, ?_, hD.2.1, ?_, hD.2.2.1, fun 𝔮 h𝔮 hle hd => ?_⟩
  · refine le_trans ((Ideal.map_eq_bot_iff_le_ker (rq D : R.R →+* FractionRing (R.R ⧸ D))).1 ?_) (ker_residueMap_eq_prime D).le
    rw [typeIdeal_map₂, RingHom.coe_coe, one_of D (hr ▸ hDr 1), ← TypeIdealGenerators.typeIdeal_diagonal_eq_bot id (fun _ => 1) n (cnt n h1)]
    congr 1; ext; simp
  · rw [← van_eq hU fd ha hq hz uq hyE hD]
    exact gIrrBC l E 2 q z R Φ σ ν hU fd
      (fun E' h R' Φ' σ' fd' hU' hne => van_prime hU' fd' ha hq (isUnit_zE_of_isUnit h hz) ν hne) ⟨y, hyE⟩
  have hlm := le_sup_right.trans hle
  have hty := typeNu hU fd ha hq hz ν D 𝔮 (le_sup_left.trans hle) (l_notin hD.2.1)
    hlm hd hDr (rank_ge hyE D hD.2.1)
  refine ⟨van_le hU fd n h1 c hc 𝔮 hlm (one_of 𝔮 (by rw [map_matrix_pow_algHom, hty.rank, hr])),
    fun D' hD'p hJD' hD'𝔮 hd' => ?_⟩
  have hl' : (l : R.R) ∉ D' := fun hl => by
    have hlam := PolarisedDeformation.ca1.lam_le_of hD'p hl
    have h1 := hd'.trans (krullDim_le_sq_of_unipotent hU fd ha hq D' hlam
      (nil_of_J D' n (fun _ => 1) (fun _ => by rw [sub_self]; exact zero_mem _) hn hJD' hlam))
    norm_cast at h1
  have hH := hD'𝔮.trans (q_eq_H hU fd ν ha hq 𝔮 hlm hty hd).le
  refine uq l E 2 q z R Φ σ hU fd ha hq hz ν 𝔮 hlm hty hd D' D hD'p hD.1 hD'𝔮
    (le_sup_left.trans hle) hl' (l_notin hD.2.1) (fun j => (minIn_iff D' _ _).2 (specAp l E 2 q z R Φ σ hU fd
      ha hq hz ν D' hH hl' (fun i k => (ker_residueMap_eq_prime D').le ?_) j)) hD.2.2.2
  have := unipotent_of_typeIdeal_le_ker (rq D' : R.R →+* FractionRing (R.R ⧸ D')) n hn (hJD'.trans (ker_residueMap_eq_prime D').ge)
  rw [RingHom.coe_coe, ← sub_mp, ← map_matrix_pow_algHom] at this
  exact congrFun (congrFun this i) k
end RankTwoModularityLifting
