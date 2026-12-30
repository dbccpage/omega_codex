import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.QuadraticSubgroup
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.ZpExtensions

set_option autoImplicit false

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A WeilDeligneTheory.R IsDedekindDomain NumberField

noncomputable section
namespace ArtinGaloisProofs.b1_indep2

open ArtinGalois.Data (sqrtF)
open ArtinSoluble.CFT

variable {p : ℕ} [Fact p.Prime]

lemma exists_theta {a : ℚ} (ha : a < 0) (h : ¬ ∃ b : ℚ, b ^ 2 = a) (v : HeightOneSpectrum (𝓞 (sqrtF a)))
    (l : CompletionUnits v →* Multiplicative ℤ_[p]) (hl : Continuous l) :
    ∃ θ : Gal (sqrtF a) →* Multiplicative ℤ_[p], Continuous θ ∧
      (∀ (P : Ideal Zb) (hP : P.IsMaximal) (ho : P.under (𝓞 (sqrtF a)) = v.asIdeal) (g : Gal (sqrtF a))
        (hg : g.1 ∈ Ine P), θ g = l (recI v P hP ho g hg) ^ classNo (sqrtF a)) ∧
      ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 (sqrtF a)) ≠ v.asIdeal →
        ∀ g : Gal (sqrtF a), g.1 ∈ Ine P → θ g = 1 := by
  obtain ⟨θ, c, h1, h2⟩ := exists_char (k := sqrtF a) (Z := Multiplicative ℤ_[p]) (ι := Unit) (v := fun _ => v)
    (fun x y _ => Subsingleton.elim x y) (fun _ => l) (fun _ => hl) fun x u i1 i2 hu => by
      obtain ⟨n, n0, e⟩ := tors ha h x i1 i2
      rw [Fintype.prod_unique]
      apply multiplicative_padicInt_eq_one_of_pow₂ n0
      rw [← map_pow, ← l.map_one]
      congr 1
      apply Subtype.ext
      apply Units.ext
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, OneMemClass.coe_one, Units.val_one]
      rw [hu (), ← map_pow, e, map_one]
  exact ⟨θ, c, fun P hP ho g hg => h1 () P hP ho g hg, fun P hP ne g hg => h2 P hP (fun _ => ne) g hg⟩

lemma exists_independent_character_pair {a : ℚ} (ha : a < 0) (h : ¬ ∃ b : ℚ, b ^ 2 = a) :
    ∃ (θ1 θ2 : Gal (sqrtF a) →* Multiplicative ℤ_[p]) (g1 g2 : Gal (sqrtF a)), Continuous θ1 ∧ Continuous θ2 ∧
      θ1 g1 ≠ 1 ∧ θ2 g1 = 1 ∧ θ2 g2 ≠ 1 ∧ θ1 g2 = 1 := by
  have pw : ∀ y : Multiplicative ℤ_[p], y ≠ 1 → y ^ classNo (sqrtF a) ≠ 1 := fun y hy e =>
    hy (multiplicative_padicInt_eq_one_of_pow₂ (Nat.pos_of_ne_zero classNo_ne) e)
  obtain ⟨P, hP, hpP⟩ := AutomorphyLiftingStatement.exists_over (Fact.out : p.Prime)
  obtain ⟨v, ho⟩ : ∃ w : HeightOneSpectrum (𝓞 (sqrtF a)), P.under (𝓞 (sqrtF a)) = w.asIdeal :=
    ⟨(ptP (sqrtF a) inferInstance P hP).v, rfl⟩
  have hv := (WeilDeligneTheory.R.mem_over ho).1 hpP
  by_cases hD : Dec P ≤ Gal (sqrtF a)
  · obtain ⟨c, hc⟩ := exists_not_mem h
    have hP' := WeilDeligneTheory.A.max_smul hP c
    obtain ⟨v', ho'⟩ : ∃ w : HeightOneSpectrum (𝓞 (sqrtF a)), (c • P).under (𝓞 (sqrtF a)) = w.asIdeal :=
      ⟨(ptP (sqrtF a) inferInstance _ hP').v, rfl⟩
    have hpP' : (p : Zb) ∈ c • P := Ideal.mem_pointwise_smul_iff_inv_smul_mem.2 (by
      rw [show c⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb c⁻¹) p]
      exact hpP)
    have hv' := (WeilDeligneTheory.R.mem_over ho').1 hpP'
    have ne : (c • P).under (𝓞 (sqrtF a)) ≠ P.under (𝓞 (sqrtF a)) := fun e => by
      obtain ⟨t, ht, et⟩ := trans_primes (sqrtF a) P (c • P) e.symm
      apply hc
      have hm : t⁻¹ * c ∈ Dec P := by
        show (t⁻¹ * c) • P = P
        rw [mul_smul, et, ← mul_smul, inv_mul_cancel, one_smul]
      simpa using mul_mem ht (hD hm)
    obtain ⟨u, l, hl, d⟩ := local_rank hv (n := 1) (by
      let _ := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra hv
      have := (PhiModuleTheory.PadicCompletionRank.fin_rank hv).1
      exact Module.finrank_pos)
    obtain ⟨u', l', hl', d'⟩ := local_rank hv' (n := 1) (by
      let _ := PhiModuleTheory.PadicCompletionRank.completionPadicAlgebra hv'
      have := (PhiModuleTheory.PadicCompletionRank.fin_rank hv').1
      exact Module.finrank_pos)
    obtain ⟨θ1, c1, a1, b1⟩ := exists_theta ha h v (l 0) (hl 0)
    obtain ⟨θ2, c2, a2, b2⟩ := exists_theta ha h v' (l' 0) (hl' 0)
    obtain ⟨g1, hg1, e1⟩ := inertiaReciprocity_surjective v P hP ho (u 0)
    obtain ⟨g2, hg2, e2⟩ := inertiaReciprocity_surjective v' (c • P) hP' ho' (u' 0)
    refine ⟨θ1, θ2, g1, g2, c1, c2, ?_, b2 P hP (fun e => ne (ho'.trans e.symm)) g1 hg1, ?_,
      b1 _ hP' (fun e => ne (e.trans ho.symm)) g2 hg2⟩
    · rw [a1 P hP ho g1 hg1, e1]
      exact pw _ ((d 0 0).not.2 (by simp))
    · rw [a2 _ hP' ho' g2 hg2, e2]
      exact pw _ ((d' 0 0).not.2 (by simp))
  · obtain ⟨d, hdD, hd⟩ := Set.not_subset.1 hD
    have r2 : (Dec P ⊓ Gal (sqrtF a)).relIndex (Dec P) = 2 := Subgroup.relIndex_eq_two_iff.2 ⟨d, hdD, fun b hb => by
      have := xor_mul ha.ne hd b
      simpa [Subgroup.mem_inf, hb, mul_mem hb hdD] using this⟩
    obtain ⟨u, l, hl, dd⟩ := local_rank hv (n := 2) (by rw [NormFunctor.RationalBaseGalois.degree_eq₂ hv hP ho, r2])
    obtain ⟨θ1, c1, a1, b1⟩ := exists_theta ha h v (l 0) (hl 0)
    obtain ⟨θ2, c2, a2, b2⟩ := exists_theta ha h v (l 1) (hl 1)
    obtain ⟨g1, hg1, e1⟩ := inertiaReciprocity_surjective v P hP ho (u 0)
    obtain ⟨g2, hg2, e2⟩ := inertiaReciprocity_surjective v P hP ho (u 1)
    refine ⟨θ1, θ2, g1, g2, c1, c2, ?_, ?_, ?_, ?_⟩
    · rw [a1 P hP ho g1 hg1, e1]
      exact pw _ ((dd 0 0).not.2 (by simp))
    · rw [a2 P hP ho g1 hg1, e1, (dd 1 0).2 (by decide), one_pow]
    · rw [a2 P hP ho g2 hg2, e2]
      exact pw _ ((dd 1 1).not.2 (by simp))
    · rw [a1 P hP ho g2 hg2, e2, (dd 0 1).2 (by decide), one_pow]

end ArtinGaloisProofs.b1_indep2
