import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace TotallyRealFunctoriality.V4
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

variable {t q : ℕ} {X : Zb} {P : Ideal Zb} {g : G}

theorem exists_root (t : ℕ) : ∃ X : Zb, X ^ 2 - X + (t : Zb) = 0 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (k := Qb)
    (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (t : Qb)) (by
      have : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (t : Qb)).natDegree = 2 := by
        compute_degree!
      rw [Polynomial.degree_eq_natDegree (fun h => by rw [h] at this; simp at this), this]; norm_num)
  have hx' : x ^ 2 - x + (t : Qb) = 0 := by simpa using hx
  have hi : IsIntegral ℤ x := ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (t : ℤ), by
    apply Polynomial.Monic.def.2
    have : (Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (t : ℤ)).natDegree = 2 := by compute_degree!
    rw [Polynomial.leadingCoeff, this]
    simp [Polynomial.coeff_X], by simpa using hx'⟩
  exact ⟨⟨x, hi⟩, NumberField.RingOfIntegers.ext (by
    simp only [map_add, map_natCast, map_zero]; exact hx')⟩

theorem smul_eq (hX : X ^ 2 - X + (t : Zb) = 0) (g : G) : g • X = X ∨ g • X = 1 - X := by
  have h : (g • X) ^ 2 - g • X + (t : Zb) = 0 := by
    have := congrArg (g • ·) hX
    have ht : g • (t : Zb) = t := map_natCast (MulSemiringAction.toRingHom G Zb g) t
    simpa [smul_sub, smul_add, smul_pow', ht] using this
  have : (g • X - X) * (g • X - (1 - X)) = 0 := by linear_combination h - hX
  rcases mul_eq_zero.1 this with e | e
  · exact .inl (sub_eq_zero.1 e)
  · exact .inr (sub_eq_zero.1 e)

theorem dec_fix [P.IsPrime] (hX : X ^ 2 - X + (t : Zb) = 0) (ht : (t : Zb) ∈ P) (hg : g ∈ Dec P) : g • X = X := by
  rcases smul_eq hX g with e | e
  · exact e
  exfalso
  have h1 : (1 : Zb) ∉ P := fun h => Ideal.IsPrime.ne_top ‹_› ((Ideal.eq_top_iff_one _).2 h)
  have hm : X * (X - 1) ∈ P := by
    have : X * (X - 1) = -(t : Zb) := by linear_combination hX
    rw [this]; exact neg_mem ht
  rcases Ideal.IsPrime.mem_or_mem ‹_› hm with a | a
  · have b := (smul_mem_iff_of_Dec hg X).2 a
    rw [e] at b
    exact h1 (by simpa using P.add_mem a b)
  · have b := (smul_mem_iff_of_Dec hg (X - 1)).2 a
    rw [smul_sub, e, smul_one] at b
    have : (1 : Zb) = -((X - 1) + (1 - X - 1)) := by ring
    exact h1 (this ▸ neg_mem (P.add_mem a b))

theorem inertia_smul_root_eq [P.IsPrime] (hX : X ^ 2 - X + (t : Zb) = 0) (hq : q + 1 = 4 * t) (hP : (q : Zb) ∉ P) (hg : g ∈ Ine P) :
    g • X = X := by
  rcases smul_eq hX g with e | e
  · exact e
  exfalso
  have a := mem_Ine.1 hg X
  rw [e] at a
  have hq' : (q : Zb) + 1 = 4 * t := by exact_mod_cast hq
  apply hP
  have : (q : Zb) = -((1 - X - X) * (1 - X - X)) := by linear_combination hq' + 4 * hX
  rw [this]
  exact neg_mem (P.mul_mem_left _ a)

theorem complexConj_smul_root (hX : X ^ 2 - X + (t : Zb) = 0) (ht : 0 < t) {c : G} (hc : IsCx c) : c • X = 1 - X := by
  rcases smul_eq hX c with e | e
  · exfalso
    obtain ⟨φ, hφ⟩ := hc
    have e' : c (X : Qb) = X := congrArg (fun y : Zb => (y : Qb)) e
    have r : (starRingEnd ℂ) (φ X) = φ X := by rw [← hφ, e']
    obtain ⟨a, ha⟩ := Complex.conj_eq_iff_real.1 r
    have hx : (X : Qb) ^ 2 - X + (t : Qb) = 0 := by
      simpa using congrArg (fun y : Zb => (y : Qb)) hX
    have h2 := congrArg φ hx
    simp only [map_add, map_sub, map_pow, map_natCast, map_zero, ha] at h2
    have h3 : a ^ 2 - a + (t : ℝ) = 0 := by exact_mod_cast h2
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith [sq_nonneg (a - 1 / 2)]
  · exact e

def RootQuadraticField (X : Zb) : Fld := IntermediateField.adjoin ℚ {(X : Qb)}

theorem root_mem_rootQuadraticField : (X : Qb) ∈ RootQuadraticField X := IntermediateField.mem_adjoin_simple_self ℚ _
theorem mem_gal_rootQuadraticField_iff : g ∈ Gal (RootQuadraticField X) ↔ g • X = X := by
  rw [RootQuadraticField, mem_Gal_adjoin]
  exact ⟨fun h => NumberField.RingOfIntegers.ext h, fun h => congrArg (fun y : Zb => (y : Qb)) h⟩
instance fdQ (X : Zb) : FiniteDimensional ℚ (RootQuadraticField X) :=
  IntermediateField.adjoin.finiteDimensional ((X.2.tower_top : IsIntegral ℚ (X : Qb)))

theorem relIndex_gal_rootQuadraticField_eq_two (hX : X ^ 2 - X + (t : Zb) = 0) {A : Subgroup G} (hg : g ∈ A) (hn : g ∉ Gal (RootQuadraticField X)) :
    (Gal (RootQuadraticField X)).relIndex A = 2 := by
  have e1 : g • X = 1 - X := (smul_eq hX g).resolve_left fun e => hn (mem_gal_rootQuadraticField_iff.2 e)
  rw [Subgroup.relIndex, Subgroup.index_eq_two_iff]
  refine ⟨⟨g, hg⟩, fun b => ?_⟩
  have hne : 1 - X ≠ X := fun e => hn (mem_gal_rootQuadraticField_iff.2 (e1.trans e))
  simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, mem_gal_rootQuadraticField_iff, mul_smul, e1, smul_sub, smul_one]
  rcases smul_eq hX (b : G) with e | e
  · rw [e]; simp [hne]
  · rw [e]; simp [hne, sub_sub_cancel]

end TotallyRealFunctoriality.V4
end
end
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
set_option linter.style.haveILetI false
namespace TotallyRealFunctoriality.V4
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicRepresentationsGL AutomorphicRepresentationsGL.La

variable {t q : ℕ} {X : Zb} {P : Ideal Zb} {g : G}

theorem ne_bot_Q (P : Ideal Zb) [P.IsMaximal] : P.under (𝓞 ℚ) ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField (Ideal.IsMaximal.under (𝓞 ℚ) P) (NumberField.RingOfIntegers.not_isField ℚ)

theorem galA_rat_eq_top : GaloisFixingSubgroupOfAlgebra ℚ = ⊤ := by
  ext g
  simp only [Subgroup.mem_top, iff_true]
  intro x
  exact g.commutes x

theorem exists_mem_Ine_not_mem_Gal_Qf (hX : X ^ 2 - X + (t : Zb) = 0) (hq : q + 1 = 4 * t) (hp : q.Prime) [P.IsMaximal]
    (hm : (q : Zb) ∈ P) : ∃ g ∈ Ine P, g ∉ Gal (RootQuadraticField X) := by
  by_contra! H
  have nN := nf (RootQuadraticField X)
  set N := RootQuadraticField X with hN
  set p := P.under (𝓞 ℚ) with hp'
  have h0 : p ≠ ⊥ := ne_bot_Q P
  have hr := (CharactersWithLocalConditions.dict ℚ N P).1.2 (by
    rw [galA_rat_eq_top, galoisFixingSubgroupOfAlgebra_eq_gal]
    exact fun g hg => H g hg.1)
  have : (P.under (𝓞 N)).LiesOver p := ⟨rfl⟩
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p _ h0] at hr
  have l : p.map (algebraMap (𝓞 ℚ) (𝓞 N)) ≤ P.under (𝓞 N) := Ideal.map_le_iff_le_comap.2 fun a ha => ha
  refine (Ideal.ramificationIdx'_ne_one_iff l).2 ?_ hr
  obtain ⟨Xn, hXn⟩ := exists_alg (k := N) X root_mem_rootQuadraticField
  obtain ⟨Y, hY⟩ : ∃ Y : 𝓞 N, algebraMap (𝓞 N) Zb Y = 1 - 2 * X := ⟨1 - 2 * Xn, by rw [map_sub, map_mul, hXn, map_one, map_ofNat]⟩
  have hq' : (q : Zb) + 1 = 4 * t := by exact_mod_cast hq
  have hYq : Y * Y = -(q : 𝓞 N) := FaithfulSMul.algebraMap_injective (𝓞 N) Zb (by
    rw [map_mul, hY, map_neg, map_natCast]
    linear_combination hq' + 4 * hX)
  have hYP : Y ∈ P.under (𝓞 N) := by
    have : Y * Y ∈ P.under (𝓞 N) := by
      rw [hYq]
      refine neg_mem ?_
      show algebraMap (𝓞 N) Zb _ ∈ P
      rwa [map_natCast]
    rcases Ideal.IsPrime.mem_or_mem inferInstance this with a | a <;> exact a
  refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective a
  have e0 : Rat.ringOfIntegersEquiv.symm n = (n : 𝓞 ℚ) := map_intCast _ n
  rw [e0] at ha ⊢
  have hnP : (n : Zb) ∈ P := by
    have : algebraMap (𝓞 ℚ) Zb (n : 𝓞 ℚ) ∈ P := ha
    rwa [map_intCast] at this
  have hd : (q : ℤ) ∣ n := by
    by_contra hnd
    have cop : IsCoprime n (q : ℤ) :=
      (((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd).2 hnd).symm
    obtain ⟨u, v, e⟩ := cop
    have e' : (u : Zb) * n + v * q = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
    have : (1 : Zb) ∈ P := e' ▸ P.add_mem (P.mul_mem_left _ hnP) (P.mul_mem_left _ hm)
    exact Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨m, rfl⟩ := hd
  rw [Ideal.mem_comap, map_intCast]
  have : (((q : ℤ) * m : ℤ) : 𝓞 N) = -(m : 𝓞 N) * (Y * Y) := by
    rw [hYq]; push_cast; ring
  rw [this, pow_two]
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul hYP hYP)

theorem exists_A (F : Fld) [NumberField F] :
    ∃ A : ℕ, 0 < A ∧ ∀ P : Ideal Zb, P.IsMaximal → (A : Zb) ∉ P → Ine P ≤ Gal F := by
  have h := CMBaseChange.unr_ae (K := ℚ) (L := F)
  have hf := Filter.eventually_cofinite.1 h
  refine ⟨∏ v ∈ hf.toFinset, Ideal.absNorm v.asIdeal, Finset.prod_pos fun v _ =>
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot), fun P hP hA => ?_⟩
  let v : AdelicSymplecticBasics.Pl ℚ := ⟨P.under (𝓞 ℚ), inferInstance, ne_bot_Q P⟩
  have hv : v ∉ hf.toFinset := fun hv => by
    apply hA
    have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := Ideal.absNorm_mem _
    have h2 : ((Ideal.absNorm v.asIdeal : ℕ) : Zb) ∈ P := by
      have : algebraMap (𝓞 ℚ) Zb ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ P := h1
      rwa [map_natCast] at this
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : AdelicSymplecticBasics.Pl ℚ => Ideal.absNorm v.asIdeal) hv
    rw [hc]; push_cast
    exact P.mul_mem_right _ h2
  have hv' : ∀ w ∈ placesOver₃ F v, v.asIdeal.ramificationIdx' w.asIdeal = 1 := by
    simpa using hv
  let w : AdelicSymplecticBasics.Pl F := placeUnderMaximalIdeal₃ F P
  have hw := hv' w (mem_placesOver_iff₃.2 rfl)
  have : (P.under (𝓞 F)).LiesOver v.asIdeal := ⟨rfl⟩
  rw [show w.asIdeal = P.under (𝓞 F) from rfl, Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot] at hw
  have := (CharactersWithLocalConditions.dict ℚ F P).1.1 hw
  rw [galA_rat_eq_top, galoisFixingSubgroupOfAlgebra_eq_gal] at this
  exact fun g hg => this ⟨hg, trivial⟩

end TotallyRealFunctoriality.V4
end
end
