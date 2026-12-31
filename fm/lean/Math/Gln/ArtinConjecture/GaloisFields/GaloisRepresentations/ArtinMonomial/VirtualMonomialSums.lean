import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.CharacterOrthogonality
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)

variable {F L : Fld} [FiniteDimensional ℚ L] [NumberField F] {n : ℕ}

theorem piece (hM : Main) (hO : OpsEx) (hA : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    {E : Fld} [NumberField E] (hFE : F ≤ E) {η : AbsGaloisRat → GL (Fin 1) ℂ} (hη : ArtinRep E η) {s : Finset AbsGaloisRat}
    (hs : ∀ t ∈ s, t ∈ Gal F) (hs' : ∀ g ∈ Gal F, ∃! t, t ∈ s ∧ t⁻¹ * g ∈ Gal E) :
    ∃ (χ : RamanujanSelberg.Form E) (c : Fam E) (θ : Fam F) (ρ₀ : AbsGaloisRat → GL (Fin θ.n) ℂ), χ.n = 1 ∧ Sph χ.φ ∧ OfForm r χ c ∧
      OfArtin E η c ∧ (letI := ArtinGalois.Top.alg hFE; Ind c θ) ∧ ArtinRep F ρ₀ ∧ OfArtin F ρ₀ θ ∧
      ∀ g ∈ Gal F, chi ρ₀ g = inducedTrace₂ E η s g := by
  obtain ⟨χ, hn, hsph, hP⟩ := (hM.cft E).1 η hη
  obtain ⟨c, hc, hform⟩ := hP a ε r hL
  letI := ArtinGalois.Top.alg hFE
  obtain ⟨θ, hθ⟩ := (hO a ε r hL F E).2.1 c
  obtain ⟨ρ₀, h₀, hA₀, -, htr⟩ := hA F E hFE 1 η c θ hη hc hθ
  refine ⟨χ, c, θ, ρ₀, hn, hsph, hform, hc, hθ, h₀, hA₀, fun g hg => ?_⟩
  rw [chi, htr s hs hs' g hg, inducedTrace₂]

theorem chi_one (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ) : chi ρ 1 = n := by
  simp [chi, rho_one ρ hρ]

theorem sum_split {M : Type} [AddCommMonoid M] {r : ℕ} (m : Fin r → ℕ) (f : Fin r → M) :
    ∑ i, f (finSigmaFinEquiv.symm i : (i : Fin r) × Fin (m i)).1 = ∑ i, m i • f i := by
  rw [(finSigmaFinEquiv (n := m)).symm.sum_comp fun p => f p.1, Fintype.sum_sigma]
  simp

theorem split_eq {r : ℕ} (k : Fin r → ℤ) (x : ℂ) (y : Fin r → ℂ) (h : x = ∑ i, (k i : ℂ) * y i) :
    x + ∑ i, (-k i).toNat • y i = ∑ i, (k i).toNat • y i := by
  subst h
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (k i : ℂ) + ((-k i).toNat : ℂ) = ((k i).toNat : ℂ) := by
    exact_mod_cast (show k i + ((-k i).toNat : ℤ) = ((k i).toNat : ℤ) by omega)
  simp only [nsmul_eq_mul, ← e, add_mul]

theorem split_multiset {α : Type} {r : ℕ} (k : Fin r → ℤ) (X : Multiset α) (Y : Fin r → Multiset α)
    (h : ∀ z, (X.count z : ℂ) = ∑ i, (k i : ℂ) * ((Y i).count z : ℂ)) :
    X + ∑ i, (-k i).toNat • Y i = ∑ i, (k i).toNat • Y i := by
  refine Multiset.ext.2 fun z => Nat.cast_injective (R := ℂ) ?_
  simpa [Multiset.count_add, Multiset.count_sum', Multiset.count_nsmul, nsmul_eq_mul] using
    split_eq k _ (fun i => ((Y i).count z : ℂ)) (h z)

theorem inv_count {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M * M = 1) {α : Type} (f : ℂ → α) (z : α) :
    ((M.charpoly.roots.map f).count z : ℂ) =
      (if f 1 = z then ((m : ℂ) + M.trace) / 2 else 0) + if f (-1) = z then ((m : ℂ) - M.trace) / 2 else 0 := by
  have hroot : ∀ x ∈ M.charpoly.roots, x = 1 ∨ x = -1 := by
    intro x hx
    have h1 : x ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx)
    have h2 : x ^ 2 ∈ spectrum ℂ (M ^ 2) := spectrum.pow_mem_pow M 2 h1
    rw [sq M, hM] at h2
    by_cases hm : m = 0
    · subst hm
      simp [Matrix.charpoly] at hx
    · haveI : NeZero m := ⟨hm⟩
      rw [spectrum.one_eq, Set.mem_singleton_iff, sq] at h2
      exact mul_self_eq_one_iff.1 h2
  have hc : M.charpoly.roots.card = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have ht : M.trace = M.charpoly.roots.sum := Matrix.trace_eq_sum_roots_charpoly M
  rw [ht, show (m : ℂ) = (M.charpoly.roots.card : ℂ) by rw [hc]]
  revert hroot
  generalize M.charpoly.roots = R
  intro hR
  induction R using Multiset.induction_on with
  | empty => simp
  | cons x R ih =>
    have ih' := ih fun y hy => hR y (Multiset.mem_cons_of_mem hy)
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.card_cons, Multiset.sum_cons]
    push_cast
    rw [ih']
    rcases hR x (Multiset.mem_cons_self x R) with rfl | rfl <;> simp only [eq_comm (a := z)] <;> split_ifs <;>
      first | contradiction | (push_cast; ring)

theorem sum_eq {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) {A : Fam F} (hA : OfArtin F ρ A) {r : ℕ} (k : Fin r → ℤ)
    (θ : Fin r → Fam F) (ρ₀ : ∀ i, AbsGaloisRat → GL (Fin (θ i).n) ℂ) (h₀ : ∀ i, ArtinRep F (ρ₀ i))
    (hA₀ : ∀ i, OfArtin F (ρ₀ i) (θ i)) (h : ∀ g ∈ Gal F, chi ρ g = ∑ i, (k i : ℂ) * chi (ρ₀ i) g) :
    SumEq (fun o : Option (Fin (∑ i, (-k i).toNat)) => o.elim A fun j => θ (finSigmaFinEquiv.symm j).1)
      fun j : Fin (∑ i, (k i).toNat) => θ (finSigmaFinEquiv.symm j).1 := by
  have hn : (n : ℂ) = ∑ i, (k i : ℂ) * ((θ i).n : ℂ) := by
    rw [← chi_one ρ hρ, h 1 (one_mem _)]
    exact Finset.sum_congr rfl fun i _ => by rw [chi_one _ (h₀ i)]
  refine ⟨fun v => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [sum_split (fun i => (-k i).toNat) fun i => ((θ i).fin v).tr,
      sum_split (fun i => (k i).toNat) fun i => ((θ i).fin v).tr]
    funext x
    obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex (F := F) v
    obtain ⟨g, hg, hgF⟩ := ArtinGaloisProofs.e_loc3.img_ex hi x
    simp only [Option.elim, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, ofArtin_trace_eq hA hi hg, fun j => ofArtin_trace_eq (hA₀ j) hi hg]
    exact split_eq k _ _ (h g hgF)
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [sum_split (fun i => (-k i).toNat) fun i => (θ i).re w hw,
      sum_split (fun i => (k i).toNat) fun i => (θ i).re w hw]
    refine split_multiset k _ _ fun z => ?_
    obtain ⟨c, j, hc, hj, hjw⟩ := conj_ex w hw
    have cc : c * c = 1 := AlgEquiv.ext fun z => j.injective (by
      rw [AlgEquiv.mul_apply, hj, hj, star_star, AlgEquiv.one_apply])
    have sq : ∀ {m : ℕ} (σ : AbsGaloisRat → GL (Fin m) ℂ), ArtinRep F σ → (σ c).val * (σ c).val = 1 := fun σ hσ => by
      rw [← Units.val_mul, ← hσ.1 c hc c hc, cc, rho_one σ hσ, Units.val_one]
    simp only [hA.2.2.1 w hw c j hc hj hjw, fun i => (hA₀ i).2.2.1 w hw c j hc hj hjw]
    rw [inv_count _ (sq ρ hρ), Finset.sum_congr rfl fun i _ => by rw [inv_count _ (sq (ρ₀ i) (h₀ i))]]
    have ht : (ρ c).val.trace = ∑ i, (k i : ℂ) * (ρ₀ i c).val.trace := h c hc
    rw [ht, hn]
    split_ifs <;>
      simp only [mul_zero, add_zero, zero_add, Finset.sum_const_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        Finset.sum_div] <;>
      exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [sum_split (fun i => (-k i).toNat) fun i => (θ i).co w hw,
      sum_split (fun i => (k i).toNat) fun i => (θ i).co w hw]
    refine split_multiset k _ _ fun z => ?_
    simp only [Option.elim, hA.2.2.2 w hw, fun i => (hA₀ i).2.2.2 w hw, Multiset.count_replicate]
    split_ifs
    · exact hn
    · simp

theorem mono (hM : Main) (hO : OpsEx) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r)
    (ρ : AbsGaloisRat → GL (Fin n) ℂ) (hρ : ArtinRep F ρ) (A : Fam F) (hA : OfArtin F ρ A) : Mono r A := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex (F := F) v
    exact (hA.2.1 v i hi).1
  · obtain ⟨L, hf, hG, h1⟩ := level ρ hρ
    obtain ⟨m, k, E, η, s, h, he, -⟩ := brauer hM.brauer hG ρ hρ h1
    haveI := fun i => nf_of_le (h i).2.1
    choose χ c θ ρ₀ hn hsph hform hc hind h₀ hA₀ htr using
      fun i => piece hM hO hAI hL (h i).1 (h i).2.2.1 (h i).2.2.2.2.1 (h i).2.2.2.2.2
    refine ⟨_, _, fun j => θ (finSigmaFinEquiv.symm j).1, fun j => θ (finSigmaFinEquiv.symm j).1,
      fun j => ⟨E _, inferInstance, (h _).1, χ _, c _, hn _, hform _, hind _⟩,
      fun j => ⟨E _, inferInstance, (h _).1, χ _, c _, hn _, hform _, hind _⟩,
      sum_eq hρ hA k θ ρ₀ h₀ hA₀ fun g hg => ?_⟩
    rw [he g hg]
    exact Finset.sum_congr rfl fun i _ => by rw [htr i g hg]

end ArtinGaloisProofs.ArtinFiniteLevels
end
