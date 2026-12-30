import Gln.Functoriality.Statements.LocalFields.ArtinConductor.IntegralCharacters
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open WeilDeligneTheory (Pt LocalInertiaGroup IsCh induceCharacter chQ nrm deligneEpsilon psi sd nPsi cond ptV subgroupExtendByZero₃ chP IsUnramifiedIrreducible GoodPsi Mat ch restrictConjCharacter BoundedIrreducibleWeilCharacter dec)
open WeilDeligneTheory (isWeilCharacter_iff)
noncomputable section
namespace WeilDeligneDictionary.EpsilonArtinConductor.IntegralConductorCharacters
variable {x y : Pt} {N : Fld} {n k : ℕ} {θ θ' : G → ℂ}
theorem le_of_gal {A B : Fld} (h : Gal B ≤ Gal A) : A ≤ B :=
  fun z hz => mem_of_fixed fun _ hg => mem_Gal.1 (h hg) z hz
theorem fac_large (hθ : IsCh y.k y.P n θ) : ∃ N₀ : Fld, FiniteDimensional ℚ N₀ ∧ ∀ N, N₀ ≤ N → Fac y N θ := by
  obtain ⟨ρ, ⟨N₀, f0, h⟩, rfl⟩ := hθ
  refine ⟨N₀, f0, fun N e g hg t ht => ?_⟩
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have a := (W.le y).1 hg
  have b := (W.le y).1 ht.1
  have c : ρ ⟨t, b⟩ = 1 := h _ ht.1 (IntermediateField.fixingSubgroup_le e ht.2)
  have d : (⟨g * t, mul_mem a b⟩ : y.W) = ⟨g, a⟩ * ⟨t, b⟩ := rfl
  rw [ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (mul_mem a b), WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ a, d, map_mul, c, mul_one]
theorem hasIntegralConductorExponent_ind (hE : EpsilonExponentProperties₂) (hA : ArtinConductorInduction₃) (hC : Chr) (h : x.IsLocalExtension y) (hθ : IsCh y.k y.P 1 θ) :
    HasIntegralConductorExponent x (induceCharacter x.W y.W θ) (y.W.relIndex x.W) := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  obtain ⟨χ, hc, rfl⟩ := (LocalCoefficients.Loc.WeilGroupRankOne.rc.ch1 y θ).1 hθ
  obtain ⟨f, -, hq, -⟩ := (W.sub x y h).2
  obtain ⟨N₀, f0, hF⟩ := fac_large hθ
  have e2 := hE.ind x y 1 _ _ f h hq hθ (hE.one y χ hc)
  refine ⟨by simpa using ClassFieldsTheory.X.isCh_relIndex_mul_indC h hθ, f * (cond y χ + nPsi y (psi y)) - y.W.relIndex x.W * nPsi x (psi x),
    ⟨y.k ⊔ N₀, inferInstance, fun N l e => ?_⟩, ?_⟩
  · have l1 : y.k ≤ N := le_sup_left.trans e
    have k := hF N (le_sup_right.trans e)
    have k2 := (hA x y N 1 _ f h l1 l hq hθ k).2
    have ly : Lev y N := ⟨l.1, l1, fun g hg t ht => l.2.2 g (IntermediateField.fixingSubgroup_le h.1 hg) t ht⟩
    rw [hC y N χ ly hc k] at k2
    push_cast at k2 ⊢
    linear_combination k2
  · convert e2 using 1
    push_cast
    ring
theorem hasIntegralConductorExponent_rep (hE : EpsilonExponentProperties₂) (hA : ArtinConductorInduction₃) (hC : Chr) (x : Pt) (ρ : x.D →* Mat n ℂ) {N₀ : Fld}
    (h0 : FiniteDimensional ℚ N₀) (h : ∀ g : x.D, (g : G) ∈ Gal N₀ → ρ g = 1) : HasIntegralConductorExponent x (restrictConjCharacter x.W 1 (ch ρ)) n := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have hτ : IsCh x.k x.P n (restrictConjCharacter x.W 1 (ch ρ)) := by
    refine ⟨ρ.comp (Subgroup.inclusion (W.le x).2), ⟨N₀, h0, fun g _ b => h _ b⟩, funext fun g => ?_⟩
    by_cases hg : g ∈ x.W
    · rw [WeilDeligneTheory.restrictConjCharacter_of_mem hg, inv_one, one_mul, mul_one, ch, ch, WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ ((W.le x).2 hg), WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg]; rfl
    · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg, ch, WeilDeligneTheory.subgroupExtendByZero_of_not_mem _ hg]
  obtain ⟨I, _, m, y, θ, k1, k2⟩ := WeilDeligneTheory.E.brauer_loc x ρ h0 h
  have z := hasIntegralConductorExponent_zero (x := x) hE
  have gi := fun i => hasIntegralConductorExponent_ind hE hA hC (k1 i).1 (k1 i).2
  have S : ∀ (c : I → ℕ) (s : Finset I), HasIntegralConductorExponent x (∑ i ∈ s, c i • induceCharacter x.W (y i).W (θ i))
      (∑ i ∈ s, c i * (y i).W.relIndex x.W) := fun c s => by
    induction s using Finset.induction_on with
    | empty => simpa using z
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (HasIntegralConductorExponent.nsmul hE z (gi i) (c i)).add hE ih
  have hP := S (fun i => (m i).toNat) Finset.univ
  have hQ := S (fun i => (-m i).toNat) Finset.univ
  have e : restrictConjCharacter x.W 1 (ch ρ) + ∑ i, (-m i).toNat • induceCharacter x.W (y i).W (θ i) =
      ∑ i, (m i).toNat • induceCharacter x.W (y i).W (θ i) := by
    rw [k2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
    congr 1
    exact_mod_cast (show m i + (-m i).toNat = (m i).toNat by omega)
  rw [← e] at hP
  have := dim_eq hP.1 (isCharacter_add₂ hτ hQ.1)
  rw [this] at hP
  exact HasIntegralConductorExponent.cancel hE hτ hQ hP
theorem hasIntegralConductorExponent_sum (hE : EpsilonExponentProperties₂) (hA : ArtinConductorInduction₃) (hC : Chr) (x : Pt) (M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ)) :
    ∃ n, HasIntegralConductorExponent x (M.map fun a => a.1.1 * nrm x.k x.P a.2).sum n := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simpa using hasIntegralConductorExponent_zero hE⟩
  | cons a M ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨n, ρ, N, t, f, h, e⟩ := LocalCoefficients.Loc.WeilGroupRankOne.dec.art x a.1
    refine ⟨n + k, ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, e]
    exact (((hasIntegralConductorExponent_rep hE hA hC x ρ f h).tw hE _).tw hE _).add hE hk
theorem artEps_main (hE : EpsilonExponentProperties₂) (hQ : WeilDeligneDictionary.EpsilonArtinConductor.Quot) (hA : ArtinConductorInduction₃) (hC : Chr) : EpsilonExponentArtinConductor := by
  intro x N n θ hL hθ hF
  obtain ⟨k, hk⟩ := hasIntegralConductorExponent_sum hE hA hC x (dec x.k x.P θ)
  rw [LocalCoefficients.Loc.WeilGroupRankOne.dec.ex x n θ hθ] at hk
  obtain ⟨h1, a, ⟨N₀, f0, ha⟩, ea⟩ := hk
  obtain rfl := dim_eq hθ h1
  have := hL.1
  obtain ⟨M, fM, hn, l1, l2⟩ := WeilDeligneTheory.exists_normal_gal_le_gal (inferInstance : FiniteDimensional ℚ ↥(N₀ ⊔ N)) x.fd
  have l3 : N₀ ⊔ N ≤ M := le_of_gal l1
  have lM : Lev x M := ⟨fM, le_of_gal l2, fun g _ t ht => hn.conj_mem t ht g⟩
  exact ⟨a, (hQ x N M θ hL lM (le_sup_right.trans l3) hF).symm.trans (ha M lM (le_sup_left.trans l3)), ea⟩
end WeilDeligneDictionary.EpsilonArtinConductor.IntegralConductorCharacters
