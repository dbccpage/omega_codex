import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.RigidityStep

namespace ArtinSoluble.G.Can
open Matrix Charts Finset Polynomial

set_option linter.unusedSectionVars false
variable {K Q H H' ι σ τ : Type} [Field K] [CharZero K] [Fintype Q] [DecidableEq Q] [Fintype H] [DecidableEq H] [Group H]
  [Fintype H'] [DecidableEq H'] [Group H'] [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype τ]

theorem mem_of_prod_eq {V : ValuationSubring K} {a : σ → Finset ι → K} {b : τ → Finset ι → K} (a1 : ∀ s, a s ∅ = 1)
    (b1 : ∀ i, b i ∅ = 1) (h : ∀ t, ∏ i, ev (b i) t = ∏ s, ev (a s) t) {s₀ i₀} (e : b i₀ = a s₀) (ha : ∀ s ≠ s₀, ∀ J, a s J ∈ V)
    {i} (hi : i ≠ i₀) (J) : b i J ∈ V := by
  classical
  let P (a : Finset ι → K) : K[X] := ∑ I ∈ J.powerset, monomial I.card (a I)
  have hev (a x) : (P a).eval x = ev a fun i => if i ∈ J then x else 0 := by
    simp only [P, ev, eval_finsetSum, eval_monomial, prod_ite_zero, prod_const, mul_ite, mul_zero, ← sum_filter]
    exact sum_congr (by ext; simp [subset_iff]) fun _ _ => rfl
  have c0 (s) : (P (a s)).coeff 0 = 1 := by simp [P, coeff_monomial, a1]
  have top : (P (b i)).coeff J.card = b i J := by
    simp only [P, finsetSum_coeff, coeff_monomial, ← sum_filter, ← powersetCard_eq_filter, powersetCard_self, sum_singleton]
  have eq : ∏ i, P (b i) = ∏ s, P (a s) := Polynomial.funext fun x => by simp only [eval_prod, hev, h]
  rw [← mul_prod_erase _ _ (mem_univ i₀), ← mul_prod_erase _ _ (mem_univ s₀), e] at eq
  replace eq := mul_left_cancel₀ (fun z => by simpa [z] using c0 s₀) eq
  obtain ⟨F, hF⟩ := (mem_lifts _).1 <| (lifts (algebraMap V K)).prod_mem (t := univ.erase s₀) (f := fun s => P (a s))
    fun s hs => Subsemiring.sum_mem _ fun I _ => monomial_mem_lifts _ ⟨⟨_, ha s (ne_of_mem_erase hs) I⟩, rfl⟩
  have inj := IsFractionRing.injective V K
  have F0 : F.coeff 0 = 1 := inj (by rw [← coeff_map, hF, coeff_zero_prod]; simp [c0])
  obtain ⟨c, hc⟩ : P (b i) ∣ F.map (algebraMap V K) := by
    rw [hF, ← eq]; exact dvd_prod_of_mem _ (by simpa)
  have mon {R : Type} [CommRing R] [Nontrivial R] {f : R[X]} (h : f.coeff 0 = 1) : f.reverse.Monic := by
    rw [Monic, reverse_leadingCoeff, trailingCoeff_eq_coeff_zero (by simp [h]), h]
  have := isIntegral_coeff_of_dvd F.reverse (P (b i)).reverse (mon F0) (mon (by simp [P, coeff_monomial, b1]))
    ⟨c.reverse, by rw [← reverse_mul_of_domain, ← hc, reverse, reverse, reflect_map, natDegree_map_eq_of_injective inj]⟩
    (revAt (P (b i)).natDegree J.card)
  rw [coeff_reverse, revAt_invol, top] at this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact hz ▸ z.2

variable [IsAlgClosed K] {G : Matrix (Q × H) (Q × H) K} {G' : Matrix (Q × H') (Q × H') K} {φ : H' →* H} {s : H → H'}
  (h : Cover G G' φ) (hs : ∀ x, φ (s x) = x)
include h hs

theorem Cover.prod_blk {η : φ.ker → φ.ker →* K} (inj : Function.Injective η) (t : Q × H → K) :
    ∏ i, ev (pminor (blk G' s (η i))) t = ev (pminor G') (t ∘ Prod.map id φ) := by
  let e : (Q × H) × φ.ker ≃ Q × H' :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (.ofBijective _ (bijective_section hs)))
  have he (a) : e a = (a.1.1, a.2 * s a.1.2) := rfl
  have := (blocks inj rfl (G := G'.submatrix e e) fun q q' δ x y => by simp [he, mul_assoc, h.inv]).1 t
  simp only [submatrix_apply, he, OneMemClass.coe_one, one_mul] at this
  refine this.symm.trans ?_
  rw [ev_pminor, ev_pminor, ← det_submatrix_equiv_self e]
  congr 1; ext a b
  have : Prod.map id φ (e a) = a.1 := by simp [he, hs, φ.mem_ker.1 a.2.2]
  simp [one_apply, this]

variable {a : σ → Finset (Q × H) → K} (a1 : ∀ s, a s ∅ = 1)
  (artin : ∀ t, ev (pminor G') (t ∘ Prod.map id φ) = ∏ s, ev (a s) t)
include a1 artin

theorem Cover.blk_mem {V : ValuationSubring K} {s₀} (e : pminor G = a s₀) (ha : ∀ s ≠ s₀, ∀ J, a s J ∈ V)
    {θ : φ.ker →* K} (hθ : θ ≠ 1) (J) : pminor (blk G' s θ) J ∈ V := by
  obtain ⟨η, bij, h1⟩ := exists_chars K h.prime
  obtain ⟨i, rfl⟩ := bij.2 θ
  refine mem_of_prod_eq (i₀ := 1) a1 (fun _ => pminor_empty _) (fun t => (h.prod_blk hs bij.1 t).trans (artin t)) ?_ ha
    (i := i) (by rintro rfl; exact hθ h1) J
  rw [← e, h1]; congr 1; ext a b; simp [blk, h.push, hs]

theorem Cover.bracket_principalMinor_block_ne_zero (ha : ∀ s x y, x ≠ y → br (a s) x y ≠ 0) (hσ : Fintype.card σ = Nat.card φ.ker)
    (θ : φ.ker →* K) (x y) (n : x ≠ y) : br (pminor (blk G' s θ)) x y ≠ 0 := by
  have : Nontrivial (Q × H) := ⟨x, y, n⟩
  obtain ⟨η, bij, -⟩ := exists_chars K h.prime
  have e : φ.ker ≃ σ := Fintype.equivOfCardEq (by rw [hσ, Nat.card_eq_fintype_card])
  obtain ⟨f, hf⟩ := Connected.perm (a := fun i => a (e i)) (b := fun i => pminor (blk G' s (η i))) (fun _ => a1 _)
    (fun _ => pminor_empty _) (fun t => by rw [h.prod_blk hs bij.1, artin, ← e.prod_comp]) fun i =>
      connected_of_bracket_ne_zero (a1 _) fun X ⟨u, hu⟩ ⟨v, hv⟩ =>
        ⟨u, hu, v, mem_compl.1 hv, ha _ _ _ (ne_of_mem_of_not_mem hu (mem_compl.1 hv))⟩
  obtain ⟨i, rfl⟩ := bij.2.comp f.surjective θ
  rw [Function.comp_apply, hf]; exact ha _ x y n

end ArtinSoluble.G.Can
