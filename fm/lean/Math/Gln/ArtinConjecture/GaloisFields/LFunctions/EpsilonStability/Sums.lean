import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonStability.Irreducible
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_st
open WeilDeligneTheory

theorem parameterLFactorInv_add₂ {x : Pt} (φ φ' : Par x) (t : ℂ) :
    SymmetricPowerDeduction.Loc.ParameterLFactorInv (φ + φ') t = SymmetricPowerDeduction.Loc.ParameterLFactorInv φ t * SymmetricPowerDeduction.Loc.ParameterLFactorInv φ' t := by
  unfold SymmetricPowerDeduction.Loc.ParameterLFactorInv
  rw [Multiset.map_add, Multiset.prod_add]

theorem parameterLFactorInv_sum₃ {x : Pt} {ι : Type} (s : Finset ι) (θ : ι → CharactersWithLocalConditions.G → ℂ) (h : ∀ i, E.Ch x (θ i)) (t : ℂ) :
    SymmetricPowerDeduction.Loc.ParameterLFactorInv (parameterOfCharacter x (∑ i ∈ s, θ i)) t = ∏ i ∈ s, SymmetricPowerDeduction.Loc.ParameterLFactorInv (parameterOfCharacter x (θ i)) t := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, LocalLanglandsCorrespondence.gb.parC_zero]
    unfold SymmetricPowerDeduction.Loc.ParameterLFactorInv
    simp
  | insert a s ha ih =>
    obtain ⟨n, hn⟩ := h a
    obtain ⟨m, hm⟩ := E.Ch.sum s (fun i _ => h i)
    rw [Finset.sum_insert ha, Finset.prod_insert ha, LocalLanglandsCorrespondence.gb.parC_add hn hm, parameterLFactorInv_add₂, ih]

theorem eig_zero : ClassFieldsTheory.D.Eig (fun _ => 0) 1 := ⟨0, fun _ => by simp, by simp⟩

theorem eig_sum {ι : Type} (s : Finset ι) (F : ι → ℕ → ℂ) (p : ι → ℂ) (h : ∀ i, ClassFieldsTheory.D.Eig (F i) (p i)) :
    ClassFieldsTheory.D.Eig (fun k => ∑ i ∈ s, F i k) (∏ i ∈ s, p i) := by
  induction s using Finset.induction_on with
  | empty => simpa using eig_zero
  | insert a s ha ih =>
    have := (h a).add ih
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact this

theorem eig_scale {F : ℕ → ℂ} {p : ℂ} {d : ℕ} (h : ClassFieldsTheory.D.Eig F p) (h0 : F 0 = d) (c : ℂ) :
    ClassFieldsTheory.D.Eig (fun k => F k * c ^ k) (p * c ^ d) := by
  obtain ⟨M, hM, hp⟩ := h
  have hc : Multiset.card M = d := by
    have := hM 0
    simp only [pow_zero, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at this
    exact_mod_cast (h0 ▸ this).symm
  refine ⟨M.map (c * ·), fun k => ?_, ?_⟩
  · show F k * c ^ k = _
    rw [hM k]
    simp only [Multiset.map_map, Function.comp_def, mul_pow]
    rw [Multiset.sum_map_mul_left, mul_comm]
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id', hc, hp, mul_comm]

theorem norm_eq_unramified_character_reciprocity {x : Pt} (z : ℂ) (w : x.W) : nrm x.k x.P z (w : CharactersWithLocalConditions.G) = (E.om x z (weilReciprocityMap x w) : ℂ) := by
  have e := congrFun (E.character_mul_normQuasicharacter (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) (1 : x.Kˣ →* ℂˣ) z) (w : CharactersWithLocalConditions.G)
  rw [show (1 : x.Kˣ →* ℂˣ) * E.om x z = E.om x z from MonoidHom.ext fun a => one_mul _] at e
  simp only [chQ, Pi.mul_apply, subgroupExtendByZero_of_mem₂ _ w.2] at e
  simpa using e.symm

theorem character_one_eq_dim₅ {x : Pt} {d : ℕ} (σ : x.W →* Mat d ℂ) : ch σ 1 = d := by
  rw [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]
  simp [show (⟨1, one_mem _⟩ : x.W) = 1 from rfl]

theorem character_pow_eq_trace {x : Pt} {d : ℕ} (σ : x.W →* Mat d ℂ) (w : x.W) (k : ℕ) :
    ch σ ((w : CharactersWithLocalConditions.G) ^ k) = Matrix.trace (σ (w ^ k)) := by
  rw [ch, subgroupExtendByZero_of_mem₂ _ (pow_mem w.2 k)]
  rfl

theorem sum_stab {x : Pt} {ψ : AddChar x.K Circle} (g : GoodPsi x ψ) {K : ℕ} (d : Fin K → ℕ)
    (σ : ∀ j, x.W →* Mat (d j) ℂ) (hσ : ∀ j, Smooth (σ j)) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ α : x.Kˣ →* ℂˣ, Continuous α → N ≤ cond x α →
      ∀ (k : ℕ) (J : Fin k → Fin K) (z : Fin k → ℂ) (n : ℕ) (τ : x.W →* Mat n ℂ),
        ch τ = ∑ i, ch (σ (J i)) * nrm x.k x.P (z i) →
        (∀ s, SymmetricPowerDeduction.Loc.ParameterLFactorInv (parameterOfCharacter x (ch τ * chQ x α)) s = 1) ∧
        ∀ w : x.W, LocalCoefficients.Stab.IsAdditiveLinearisation ψ α (weilReciprocityMap x w) →
          deligneEpsilon x ψ (sd x ψ) (ch τ * chQ x α) = Matrix.det (τ w) * tate x α ψ (sd x ψ) ^ n := by
  choose N hN2 hN using fun j => rep_stab g (hσ j)
  refine ⟨max 2 (Finset.univ.sup N), le_max_left _ _, fun α c hc k J z n τ hτ => ?_⟩
  have hj : ∀ j, N j ≤ cond x α := fun j =>
    ((Finset.le_sup (Finset.mem_univ j)).trans (le_max_right _ _)).trans hc
  have e : ch τ * chQ x α = ∑ i, ch (σ (J i)) * chQ x (α * E.om x (z i)) := by
    rw [hτ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [E.character_mul_normQuasicharacter (rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil)]
    ring
  have hch : ∀ i, E.Ch x (ch (σ (J i)) * chQ x (α * E.om x (z i))) := fun i =>
    ⟨_, LocalCoefficients.Stab.isCharacter_twist (hσ (J i)) (c.mul (E.continuous_normQuasicharacter (z i)))⟩
  refine ⟨fun s => ?_, fun w hw => ?_⟩
  · rw [e, parameterLFactorInv_sum₃ _ _ hch]
    exact Finset.prod_eq_one fun i _ => (hN (J i) α c (hj _)).1 (z i) s
  ·
    have hF : ∀ i, ClassFieldsTheory.D.Eig (fun m => ch (σ (J i)) ((w : CharactersWithLocalConditions.G) ^ m) * (E.om x (z i) (weilReciprocityMap x w) : ℂ) ^ m)
        (Matrix.det (σ (J i) w) * (E.om x (z i) (weilReciprocityMap x w) : ℂ) ^ d (J i)) := fun i =>
      eig_scale (LocalCoefficients.Stab.eigenvalues_character_pow_det (σ (J i)) w) (by simpa using character_one_eq_dim₅ (σ (J i))) _
    have hS := eig_sum Finset.univ _ _ hF
    have hT := LocalCoefficients.Stab.eigenvalues_character_pow_det τ w
    have ef : (fun m => ch τ ((w : CharactersWithLocalConditions.G) ^ m)) =
        fun m => ∑ i, ch (σ (J i)) ((w : CharactersWithLocalConditions.G) ^ m) * (E.om x (z i) (weilReciprocityMap x w) : ℂ) ^ m := by
      funext m
      rw [hτ, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.mul_apply, show (w : CharactersWithLocalConditions.G) ^ m = ((w ^ m : x.W) : CharactersWithLocalConditions.G) from rfl, norm_eq_unramified_character_reciprocity, map_pow, map_pow,
        Units.val_pow_eq_pow_val]
    rw [ef] at hT
    have hdet := ClassFieldsTheory.D.Eig.uniq hT hS
    have hn : n = ∑ i, d (J i) := by
      have h1 := congrFun hτ 1
      rw [character_one_eq_dim₅, Finset.sum_apply] at h1
      have : ∀ i, (ch (σ (J i)) * nrm x.k x.P (z i)) 1 = d (J i) := fun i => by
        rw [Pi.mul_apply, character_one_eq_dim₅, show (1 : CharactersWithLocalConditions.G) = ((1 : x.W) : CharactersWithLocalConditions.G) from rfl, norm_eq_unramified_character_reciprocity, map_one, map_one,
          Units.val_one, mul_one]
      simp only [this] at h1
      exact_mod_cast h1
    rw [e]
    have ms := (E.eps0_multiset_sum ClassFieldsTheory.deligne41 g (psi'.sd x ψ g).1 Finset.univ.val hch).2
    change deligneEpsilon x ψ (sd x ψ) (∑ i, _) = _ at ms
    rw [ms, hdet, hn, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (hN (J i) α c (hj _)).2 w hw (z i)

end ArtinGaloisProofs.e_st
