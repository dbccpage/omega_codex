import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.WeightSumZero
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InducedAutomorphy.SatakeNormalisation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.CentralTranslations
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ScalarActionWeightSumZero
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
open ArtinGaloisProofs.CentralCharacterAbsValue (sc map_sc CentralRightTranslation)

theorem exp_nat {x : WithZero (Multiplicative ℤ)} (h0 : x ≠ 0) (h1 : x ≤ 1) : ∃ e : ℕ, x = WithZero.exp (-(e : ℤ)) := by
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  refine ⟨(-WithZero.log x).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log h0]

theorem wtZero_of_eq {B : Base} (D : Datum B) (wt : (D.K →+* ℂ) → Fin D.N → ℤ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (hwt : ArtinGalois.RCt.IsWt wt σ)
    (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) (f : RamanujanSelberg.Form D.K) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hn : f.n = D.N)
    (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U Uw S) (hA : ∀ w ∉ S, RamanujanSelberg.Sat w f.φ (A w)) (hGE : ∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥) :
    (∑ τ, ∑ j, (wt τ j : ℝ)) = 0 := by
  obtain ⟨i, hGE⟩ := hGE
  obtain ⟨x, hxm, hx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hGE
  obtain ⟨⟨hU, -⟩, hSf, hKO, hopen, -⟩ := hL
  let n : ℕ := 1 + ∏ u ∈ hSf.toFinset, Ideal.absNorm u.asIdeal
  have hpos : 0 < ∏ u ∈ hSf.toFinset, Ideal.absNorm u.asIdeal := Finset.prod_pos fun u _ =>
    Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact u.ne_bot)
  have hn2 : 2 ≤ n := by show 2 ≤ 1 + _; omega
  have hn0 : (n : 𝓞 D.K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hnK : (n : D.K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hP : {w : RamanujanSelberg.Pl D.K | (n : 𝓞 D.K) ∈ w.asIdeal}.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(n : 𝓞 D.K)}) (by simpa using hn0)).subset fun w hw => ?_
    exact Ideal.dvd_span_singleton.2 hw
  let P := hP.toFinset
  have hPS : ∀ w ∈ P, w ∉ S := by
    intro w hw hS
    have h1 : (n : 𝓞 D.K) ∈ w.asIdeal := hP.mem_toFinset.1 hw
    obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun u : RamanujanSelberg.Pl D.K => Ideal.absNorm u.asIdeal) (hSf.mem_toFinset.2 hS)
    have h2 : ((∏ u ∈ hSf.toFinset, Ideal.absNorm u.asIdeal : ℕ) : 𝓞 D.K) ∈ w.asIdeal := by
      rw [hd, Nat.cast_mul]; exact w.asIdeal.mul_mem_right _ (Ideal.absNorm_mem _)
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have := sub_mem h1 h2
    simpa [n] using this
  have hv : ∀ w : RamanujanSelberg.Pl D.K, Valued.v ((n : D.K) : w.adicCompletion D.K) = w.intValuation (n : 𝓞 D.K) := fun w => by
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      show (n : D.K) = algebraMap (𝓞 D.K) D.K (n : 𝓞 D.K) from (map_natCast _ _).symm,
      HeightOneSpectrum.valuation_of_algebraMap]
  choose e he using fun w : RamanujanSelberg.Pl D.K =>
    exp_nat (w.intValuation_ne_zero (n : 𝓞 D.K) hn0) (w.intValuation_le_one (n : 𝓞 D.K))
  choose ϖ hϖ using fun w : RamanujanSelberg.Pl D.K => ArtinGaloisProofs.g1true.unifEx (k := D.K) w
  let t : RamanujanSelberg.Pl D.K → FiniteAdelicGL₁₁ D := fun w => ArtinGaloisProofs.DoubleCosetLeftReps.loc w D.N (sc (ϖ w))
  have tw : ∀ w, atW D w (t w) = sc (ϖ w) := fun w => ArtinGaloisProofs.DoubleCosetLeftReps.loc_map_self _
  have tne : ∀ w u, u ≠ w → atW D u (t w) = 1 := fun w u h => ArtinGaloisProofs.DoubleCosetLeftReps.loc_map_ne h _
  have ht : ∀ w g, t w * g = g * t w := fun w g => ArtinGaloisProofs.CentralCharacterAbsValue.adelicGroup_ext₂ fun u => by
    rw [map_mul, map_mul]
    by_cases h : u = w
    · subst h; rw [tw, ArtinGaloisProofs.CentralCharacterAbsValue.sc_comm]
    · rw [tne w u h, one_mul, mul_one]
  have hloc : ∀ w, IsLoc D w D.N (ϖ w) (t w) := by
    intro w a b w'
    rw [ArtinGaloisProofs.CentralCharacterAbsValue.comp_eq]
    by_cases h : w' = w
    · subst h
      rw [tw, dif_pos ⟨rfl, a.isLt⟩]
      show Matrix.scalar (Fin D.N) (ϖ w' : w'.adicCompletion D.K) a b = _
      simp [Matrix.scalar_apply, Matrix.diagonal]
    · rw [tne w w' h, dif_neg fun h' => h h'.1, Units.val_one, Matrix.one_apply]
  let T : RamanujanSelberg.Pl D.K → Module.End ℂ (HcV D U σ i) := fun w => CohomologyEndomorphism₂ D U σ (CentralRightTranslation (t w) (ht w)) i
  have hk : ∀ w ∈ P, ∃ k : ℕ, ((T w - (A w).prod • 1) ^ k) x = 0 := by
    intro w hw
    have hev : ev D w D.N (A w) = (A w).prod := by
      have hc : (A w).card = D.N := (hA w (hPS w hw)).1.trans hn
      rw [ev, Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, ← hc]
      simp [Multiset.esymm, Multiset.powersetCard_self]
    simp only [GeneralisedHeckeEigenspace₂, Submodule.mem_iInf] at hxm
    have h := hxm w (hPS w hw) ⟨D.N, Nat.lt_succ_self _⟩ (ϖ w) (hϖ w) (t w) (hloc w) (CentralRightTranslation (t w) (ht w))
      (ArtinGaloisProofs.CentralCharacterAbsValue.isHk_rightTranslation_of_central (t w) (ht w))
    rw [hev] at h
    have hmono : Monotone fun k : ℕ => LinearMap.ker ((T w - (A w).prod • 1) ^ k) := fun p q hpq y hy => by
      rw [LinearMap.mem_ker] at hy ⊢
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hpq
      rw [pow_add, Module.End.mul_apply, hy, map_zero]
    obtain ⟨k, hk⟩ := (Submodule.mem_iSup_of_directed _ hmono.directed_le).1 h
    exact ⟨k, LinearMap.mem_ker.1 hk⟩
  obtain ⟨y, hy0, hy, -⟩ := common T (fun w => (A w).prod) (fun w u => centralTranslation_commute i _ _ (ht w) (ht u)) P x hx hk
  obtain ⟨s, hs, hs1, hs2⟩ := exists_centralTranslation_eq_prod_smul i t ht e (fun w => (A w).prod) y P hy ϖ tw tne
  choose M hM using fun u : RamanujanSelberg.Pl D.K => ArtinGaloisProofs.CentralCharacterAbsValue.pow_open u D.N (Uw u) (hopen u).1
  let m : ℕ := ∏ u ∈ hSf.toFinset, M u
  have hm : 0 < m := Finset.prod_pos fun u _ => (hM u).1
  let c : (D.K)ˣ := Units.mk0 (n : D.K) hnK
  have hu : (iK D (sc (c ^ m)))⁻¹ * s ^ m ∈ U := by
    rw [hU]
    intro u
    refine ⟨atW D u ((iK D (sc (c ^ m)))⁻¹ * s ^ m), ?_, (ArtinGaloisProofs.CentralCharacterAbsValue.comp_eq _ _).symm⟩
    let c' : (u.adicCompletion D.K)ˣ := Units.map (algebraMap D.K (u.adicCompletion D.K)).toMonoidHom c
    have e0 : atW D u (iK D (sc (c ^ m))) = sc c' ^ m := by
      rw [← map_pow, ← map_pow, ← map_sc]
      rfl
    let z : (u.adicCompletion D.K)ˣ := c'⁻¹ * if u ∈ P then ϖ u ^ e u else 1
    have hz : Valued.v (z : u.adicCompletion D.K) = 1 := by
      have hc : Valued.v (c' : u.adicCompletion D.K) = WithZero.exp (-(e u : ℤ)) := (hv u).trans (he u)
      show Valued.v ((c'⁻¹ * if u ∈ P then ϖ u ^ e u else 1 : (u.adicCompletion D.K)ˣ) : u.adicCompletion D.K) = 1
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, hc]
      by_cases h : u ∈ P
      · have hw : Valued.v (ϖ u : u.adicCompletion D.K) = WithZero.exp (-1 : ℤ) := hϖ u
        rw [if_pos h, Units.val_pow_eq_pow_val, map_pow, hw, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
        simp
      · have h1 : u.intValuation (n : 𝓞 D.K) = 1 := u.intValuation_eq_one_iff.2 fun h' => h (hP.mem_toFinset.2 h')
        rw [if_neg h, ← he u, h1]
        simp
    have e1 : atW D u ((iK D (sc (c ^ m)))⁻¹ * s ^ m) = sc z ^ m := by
      rw [map_mul, map_inv, e0, map_pow, hs1, ← inv_pow, ← map_inv, ← Commute.mul_pow (ArtinGaloisProofs.CentralCharacterAbsValue.sc_comm _ _), ← map_mul]
    rw [e1]
    obtain ⟨v, hv'⟩ := ArtinGaloisProofs.CentralCharacterAbsValue.exists_uS_eq_scalar_of_valuation_eq_one u D.N z hz
    rw [← hv']
    by_cases h : u ∈ S
    · obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem M (hSf.mem_toFinset.2 h)
      rw [show m = M u * r from hr, pow_mul]
      exact pow_mem ((hM u).2 v) r
    · rw [hKO u h]
      exact pow_mem (ArtinGaloisProofs.CentralCharacterAbsValue.uS_mem_KO u D.N v) m
  have hsm : ∀ g, s ^ m * g = g * s ^ m := fun g => Commute.pow_left (hs g) m
  let r : ℝ := ((n : ℝ) ^ m)⁻¹
  have hr : 0 < r := by positivity
  have hχ : ∀ v, σ (sc (c ^ m)⁻¹) v = ((r : ℂ) ^ (∑ τ, ∑ j, wt τ j)) • v :=
    wt_sc wt σ hwt _ r hr fun τ => by simp [c, r]
  have key := smul_centralTranslation_scalar i (c ^ m) _ hχ (s ^ m) hsm hu y
  have hp : ∀ k : ℕ, (CohomologyEndomorphism₂ D U σ (CentralRightTranslation s hs) i ^ k) y = (∏ w ∈ P, (A w).prod ^ e w) ^ k • y := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Module.End.mul_apply, hs2, map_smul, ih, smul_smul, pow_succ']
  rw [ArtinGaloisProofs.CentralCharacterAbsValue.cohomologyEnd_centralRightTranslation_pow i s hs m hsm, hp, smul_smul] at key
  have h1 : ((r : ℂ) ^ (∑ τ, ∑ j, wt τ j)) * (∏ w ∈ P, (A w).prod ^ e w) ^ m = 1 := by
    by_contra h
    have h2 := sub_eq_zero.2 key
    nth_rewrite 2 [← one_smul ℂ y] at h2
    rw [← sub_smul, smul_eq_zero] at h2
    exact h2.elim (fun h3 => h (sub_eq_zero.1 h3)) hy0
  have h2 : ‖∏ w ∈ P, (A w).prod ^ e w‖ = 1 := by
    rw [norm_prod]
    refine Finset.prod_eq_one fun w hw => ?_
    rw [norm_pow, ArtinGaloisProofs.StepWeightsRepresentation.norm_prod_sat f.cusp (hA w (hPS w hw)), one_pow]
  have h3 := congrArg (‖·‖) h1
  simp only [norm_mul, norm_pow, norm_zpow, h2, one_pow, mul_one, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr] at h3
  have hz : (∑ τ, ∑ j, wt τ j) = 0 := by
    have hlt : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hn2) hm.ne')
    exact (zpow_eq_one_iff_right₀ hr.le hlt.ne).1 h3
  exact_mod_cast hz

end ArtinGaloisProofs.ScalarActionWeightSumZero
