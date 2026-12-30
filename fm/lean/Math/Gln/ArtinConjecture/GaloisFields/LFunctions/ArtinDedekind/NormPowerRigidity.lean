import Gln.ArtinConjecture.GaloisFields.LFunctions.ArtinDedekind.LocalWeilRepresentations
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.UnramifiedEulerFactors
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.ArtinRepLocalWeilGroups
open DworkFamily.St (Qb Fld AbsGaloisRat)
variable {k : Fld} [NumberField k] {N : ℕ}

theorem deg_pow' {x : LocalCorrespondence.LF} (a : x.W) (m : ℕ) : LocalCorrespondence.LF.deg (a ^ m) = m * LocalCorrespondence.LF.deg a := by
  simp [LocalCorrespondence.LF.deg]

theorem trace_inv_pow_eq_trace_pow (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (g : CharactersWithLocalConditions.Gal k) (m : ℕ) :
    (rq ρ (g⁻¹ ^ m : CharactersWithLocalConditions.Gal k).1).val.trace = ((ρ (ArtinSatoTate.UnramifiedEulerFactors.dn g)).val ^ m).trace := by
  rw [rq_val_eq_dualI, dual_apply_eq_inv_transpose, Matrix.trace_transpose, map_pow, map_inv, map_pow, map_inv, inv_pow, inv_inv,
    Units.val_pow_eq_pow_val]

theorem step (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hc : Continuous ρ) (t : ℝ)
    (h : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ (i : Qb →+* (LocalCorrespondence.lf v).Kb) w g (m : ℕ), RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilGroupImage i w g →
      LocalCorrespondence.LF.deg w = -(m : ℤ) → 0 < m →
      star (rq ρ g).val.trace * (Ideal.absNorm v.asIdeal : ℂ) ^ ((t : ℂ) * Complex.I * m) = 1)
    (g : CharactersWithLocalConditions.Gal k) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime) :
    ∃ q p : ℕ, 2 ≤ q ∧ p.Prime ∧ p ∣ q ∧ p ∉ B ∧ ∀ m : ℕ, 0 < m →
      star ((ρ (ArtinSatoTate.UnramifiedEulerFactors.dn g)).val ^ m).trace * (q : ℂ) ^ ((t : ℂ) * Complex.I * m) = 1 := by
  obtain ⟨M, hf, hG, hM⟩ := finLev hc
  have hfin := Filter.eventually_cofinite.1 h
  set B' := B ∪ hfin.toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors with hB'
  have hB'p : ∀ p ∈ B', p.Prime := fun p hp => by
    rcases Finset.mem_union.1 hp with h1 | h1
    · exact hB p h1
    · obtain ⟨v, -, h2⟩ := Finset.mem_biUnion.1 h1
      exact Nat.prime_of_mem_primeFactors h2
  obtain ⟨P, hP, hPB, hin, φ, hφ, hg⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ k M hf hG g g.2 B' hB'p
  have h2 := ArtinSatoTate.UnramifiedEulerFactors.two_le (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P)
  have hq : ((Ideal.absNorm (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P).asIdeal : ℕ) : CharactersWithLocalConditions.Zb) ∈ P :=
    (CharactersWithLocalConditions.nat_mem_under k P _).1 (Ideal.absNorm_mem (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P).asIdeal)
  obtain ⟨p, hp, hd, hpP⟩ := ArtinSatoTate.UnramifiedEulerFactors.prime_of_mem hP.isPrime (by omega) hq
  refine ⟨_, p, h2, hp, hd, fun hb => hPB p (Finset.mem_union_left _ hb) hpP, fun m hm => ?_⟩
  have hgood : CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P ∉ hfin.toFinset := fun hv => hPB p (Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨_, hv, Nat.mem_primeFactors.2 ⟨hp, hd, by omega⟩⟩)) hpP
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hgood
  obtain ⟨i, θ, hi, himg, hdeg, -⟩ := model (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P) P hP rfl
  have hφW : φ ∈ WeilDeligneTheory.WW k P := Subgroup.subset_closure hφ
  let pt : WeilDeligneTheory.Pt := ⟨k, inferInstance, CharactersWithLocalConditions.placeUnderMaximalIdeal₃ k P, P, hP, rfl⟩
  have hdφ : WeilDeligneTheory.deg k P φ = 1 := (WeilDeligneTheory.weil.ker pt φ hφW).2.2 hφ
  set a := θ.symm ⟨φ, hφW⟩ with ha
  have da : LocalCorrespondence.LF.deg a = 1 := by
    rw [← hdeg a]
    simp only [ha, MulEquiv.apply_symm_apply]
    exact hdφ
  have dw : LocalCorrespondence.LF.deg (a⁻¹ ^ m) = -(m : ℤ) := by
    rw [deg_pow', WeilDeligneDictionary.WeilDeligneLFactor.deg_inv, da]
    ring
  have e := hgood i _ _ m hi (himg (a⁻¹ ^ m)) dw hm
  have eθ : (θ (a⁻¹ ^ m)).1 = ((⟨φ, hφ.1⟩ : CharactersWithLocalConditions.Gal k)⁻¹ ^ m : CharactersWithLocalConditions.Gal k).1 := by
    simp [ha]
  have eg : ρ (ArtinSatoTate.UnramifiedEulerFactors.dn ⟨φ, hφ.1⟩) = ρ (ArtinSatoTate.UnramifiedEulerFactors.dn g) := by
    have h1 := hM ((⟨φ, hφ.1⟩ : CharactersWithLocalConditions.Gal k)⁻¹ * g) hg
    rwa [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at h1
  rw [eθ, trace_inv_pow_eq_trace_pow, eg] at e
  exact e

theorem rigid (ρ : Gal(Qb/k) →* GL (Fin N) ℂ) (hc : Continuous ρ) (t : ℝ)
    (h : ∀ᶠ v : RamanujanSelberg.Pl k in cofinite, ∀ (i : Qb →+* (LocalCorrespondence.lf v).Kb) w g (m : ℕ), RegularReciprocity.St.Over v i → RegularReciprocity.St.IsWeilGroupImage i w g →
      LocalCorrespondence.LF.deg w = -(m : ℤ) → 0 < m →
      star (rq ρ g).val.trace * (Ideal.absNorm v.asIdeal : ℂ) ^ ((t : ℂ) * Complex.I * m) = 1) : ρ = 1 := by
  have hn : ∀ (q : ℕ) (m : ℕ), 2 ≤ q → ‖(q : ℂ) ^ ((t : ℂ) * Complex.I * m)‖ = 1 := fun q m hq => by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  obtain ⟨q₁, p₁, hq₁, -, -, -, e₁⟩ := step ρ hc t h 1 ∅ (by simp)
  obtain ⟨q₂, p, hq₂, hp, hpq, hpB, e₂⟩ :=
    step ρ hc t h 1 q₁.primeFactors (fun _ => Nat.prime_of_mem_primeFactors)
  have hN : N = 1 := by
    have := congrArg (‖·‖) (e₁ 1 one_pos)
    simp only [map_one, Units.val_one, one_pow, Matrix.trace_one, Fintype.card_fin, norm_mul, norm_star,
      hn _ 1 hq₁, mul_one, RCLike.norm_natCast, norm_one] at this
    exact_mod_cast this
  subst hN
  have one_q : ∀ q : ℕ, 2 ≤ q → (star (1 : ℂ) * (q : ℂ) ^ ((t : ℂ) * Complex.I * (1 : ℕ)) = 1) →
      (q : ℂ) ^ (-((t : ℂ) * Complex.I)) = 1 := fun q _ e => by
    simp only [star_one, one_mul, Nat.cast_one, mul_one] at e
    rw [Complex.cpow_neg, e, inv_one]
  have ht : t = 0 := ArtinSatoTate.UnramifiedEulerFactors.t_zero hq₁ hq₂ hp hpq
    (fun hd => hpB (Nat.mem_primeFactors.2 ⟨hp, hd, by omega⟩))
    (one_q q₁ hq₁ (by simpa using e₁ 1 one_pos)) (one_q q₂ hq₂ (by simpa using e₂ 1 one_pos))
  subst ht
  ext σ : 1
  obtain ⟨q, -, hq, -, -, -, e⟩ := step ρ hc 0 h (ArtinSatoTate.UnramifiedEulerFactors.dn.symm σ) ∅ (by simp)
  have e' := e 1 one_pos
  rw [MulEquiv.apply_symm_apply] at e'
  simp [Matrix.trace] at e'
  refine Units.ext (Matrix.ext fun a b => ?_)
  fin_cases a; fin_cases b
  have e'' := congrArg star e'
  simpa using e''

end ArtinGaloisProofs.ArtinRepLocalWeilGroups
