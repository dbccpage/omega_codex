import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularOffDiagonal.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TriangularOffDiagonal.DiagonalInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularFamilyFilling
open ArtinSoluble ArtinSoluble.L ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinAllFields.EF.RankInduction₂ (WildPrime)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : ArtinAllFields.Fld E₁} {n : ℕ} {E : PField p}


theorem out_iff (b : Bool) (i k : Fin (n + 1)) : Out b i k ↔ ¬ OrientedLe b i k := by
  cases b <;> simp [Out, OrientedLe, not_le]

theorem eps_mem [FiniteDimensional ℚ_[p] E] (u : ℤ_[p]ˣ) : ∃ w : IntegerSubring₂ E, (w : PadicAlgCl p) = toQ u := by
  have h : toQ u ∈ IntegerSubring₂ E := by
    refine ⟨?_, ?_⟩
    · exact IntermediateField.algebraMap_mem E _
    · rw [toQ, norm_algebraMap', ← PadicInt.norm_def]; exact PadicInt.norm_le_one _
  exact ⟨⟨_, h⟩, rfl⟩

theorem exists_offDiagonal_fill_of_familyH2 [FiniteDimensional ℚ_[p] E] (hF : FamilyH2Claim F E) {ι : Type} [Finite ι] (v : ι → WildPrime F)
    (r : Bool → ∀ a, Dec (v a).1 → Mat n (IntegerSubring₂ E)) (hr : ∀ t a, IsLift (r t a) ∧ IsTri (r t a))
    (hav : ∀ t a, Pairwise fun i k => ∃ g, ((r t a g i i : IntegerSubring₂ E) : PadicAlgCl p) ≠ toQ (F.ε g.1) * ((r t a g k k : IntegerSubring₂ E) : PadicAlgCl p))
    (e : Bool → (PowerSeries (IntegerSubring₂ E) →ₐ[IntegerSubring₂ E] IntegerSubring₂ E)) (he : ∀ t, IsLocalHom (e t))
    (hX : e false PowerSeries.X ≠ e true PowerSeries.X)
    (δ : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))) (hδ : ∀ a, IsLift (δ a) ∧ IsTri (δ a))
    (hδ0 : ∀ a g i k, i ≠ k → δ a g i k = 0) (hδe : ∀ t a g i, e t (δ a g i i) = r t a g i i) :
    ∃ (h : ∀ a, Dec (v a).1 → Mat n (PowerSeries (IntegerSubring₂ E))) (lam : Bool → IntegerSubring₂ E),
      (∀ t, lam t ≠ 0) ∧ (∀ a, IsLift (h a) ∧ IsTri (h a)) ∧ (∀ a g i, h a g i i = δ a g i i) ∧
      ∀ t a g i k, e t (h a g i k) = lam t ^ Nat.dist i k * r t a g i k := by
  classical
  have := Fintype.ofFinite ι
  have dmul : ∀ a i g h, δ a (g * h) i i = δ a g i i * δ a h i i := by
    intro a i g h
    rw [(hδ a).1.mul g h, Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ hj; rw [hδ0 a g i j (Ne.symm hj), zero_mul]
    · simp
  have dcont : ∀ a i, IsCont (PowerSeries (IntegerSubring₂ E)) (fun g => δ a g i i) := fun a i => isCont_entry (hδ a).1.cont i i
  have dres : ∀ a i g, ¬ IsUnit (δ a g i i - 1) := by
    intro a i g
    have := (hδ a).1.res g i i
    simpa [Matrix.sub_apply] using this
  have hg : ∀ t a (i k : Fin (n + 1)), i ≠ k → ∃ g : Dec (v a).1,
      ((r t a g i i : IntegerSubring₂ E) : PadicAlgCl p) ≠ toQ (F.ε g.1) * ((r t a g k k : IntegerSubring₂ E) : PadicAlgCl p) :=
    fun t a i k h => hav t a h
  choose g₀ hg₀ using hg
  choose U hU using fun (a : ι) (g : Dec (v a).1) => eps_mem (E := E) (F.ε g.1)
  have hKill0 : ∀ t a (i k : Fin (n + 1)) (h : i ≠ k), Kill (fun g => δ a g i i) (fun g => δ a g k k)
      (δ a (g₀ t a i k h) i i - PowerSeries.C (U a (g₀ t a i k h)) * δ a (g₀ t a i k h) k k) :=
    fun t a i k h => hF (v a) (fun g => δ a g i i) (fun g => δ a g k k) (dmul a i) (dmul a k) (dcont a i)
      (dcont a k) (dres a i) (dres a k) (g₀ t a i k h) (U a (g₀ t a i k h)) (hU a _)
  have hne0 : ∀ t a (i k : Fin (n + 1)) (h : i ≠ k),
      e t (δ a (g₀ t a i k h) i i - PowerSeries.C (U a (g₀ t a i k h)) * δ a (g₀ t a i k h) k k) ≠ 0 := by
    intro t a i k h h0
    rw [map_sub, map_mul, e_C, hδe, hδe, sub_eq_zero] at h0
    apply hg₀ t a i k h
    rw [h0, Subring.coe_mul, hU]
  obtain ⟨Dk, hDk⟩ : ∃ Dk : ι → Fin (n + 1) → Fin (n + 1) → PowerSeries (IntegerSubring₂ E), ∀ a i k,
      Dk a i k = if h : i = k then 1 else
        (PowerSeries.X - PowerSeries.C (e true PowerSeries.X)) *
          (δ a (g₀ false a i k h) i i - PowerSeries.C (U a (g₀ false a i k h)) * δ a (g₀ false a i k h) k k) +
        (PowerSeries.X - PowerSeries.C (e false PowerSeries.X)) *
          (δ a (g₀ true a i k h) i i - PowerSeries.C (U a (g₀ true a i k h)) * δ a (g₀ true a i k h) k k) :=
    ⟨_, fun _ _ _ => rfl⟩
  have kDk : ∀ a (i k : Fin (n + 1)), i ≠ k → Kill (fun g => δ a g i i) (fun g => δ a g k k) (Dk a i k) := by
    intro a i k h
    rw [hDk, dif_neg h]
    exact ((hKill0 false a i k h).dvd (dvd_mul_left _ _)).add ((hKill0 true a i k h).dvd (dvd_mul_left _ _))
  have eDk : ∀ t a i k, e t (Dk a i k) ≠ 0 := by
    intro t a i k
    rw [hDk]
    by_cases h : i = k
    · rw [dif_pos h, map_one]; exact one_ne_zero
    · rw [dif_neg h]
      have := hne0 t a i k h
      simp only [map_sub, map_mul, e_C] at this
      cases t
      · simp only [map_add, map_mul, map_sub, e_C, sub_self, zero_mul, add_zero]
        exact mul_ne_zero (sub_ne_zero.2 hX) this
      · simp only [map_add, map_mul, map_sub, e_C, sub_self, zero_mul, zero_add]
        exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hX)) this
  obtain ⟨D, hD⟩ : ∃ D : PowerSeries (IntegerSubring₂ E), D = ∏ a, ∏ i, ∏ k, Dk a i k := ⟨_, rfl⟩
  have kD : ∀ a (i k : Fin (n + 1)), i ≠ k → Kill (fun g => δ a g i i) (fun g => δ a g k k) D := by
    intro a i k h
    refine (kDk a i k h).dvd ?_
    rw [hD]
    have h1 : Dk a i k ∣ ∏ k', Dk a i k' := Finset.dvd_prod_of_mem (fun k' => Dk a i k') (Finset.mem_univ k)
    have h2 : (∏ k', Dk a i k') ∣ ∏ i', ∏ k', Dk a i' k' :=
      Finset.dvd_prod_of_mem (fun i' => ∏ k', Dk a i' k') (Finset.mem_univ i)
    have h3 : (∏ i', ∏ k', Dk a i' k') ∣ ∏ a', ∏ i', ∏ k', Dk a' i' k' :=
      Finset.dvd_prod_of_mem (fun a' => ∏ i', ∏ k', Dk a' i' k') (Finset.mem_univ a)
    exact h1.trans (h2.trans h3)
  have eD : ∀ t, e t D ≠ 0 := by
    intro t
    rw [hD, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun k _ => eDk t a i k
  let P : ∀ a, Data (IntegerSubring₂ E) (Dec (v a).1) n := fun a =>
    ⟨up (v a).1, fun i g => δ a g i i, e, fun t g => r t a g, D⟩
  have ok : ∀ a, (P a).Ok := fun a =>
    { he := he
      hx := hX
      diagonalMul₂ := fun i g h => dmul a i g h
      dcont := dcont a
      rmul := fun t g h => (hr t a).1.mul g h
      rep_isTriangular := fun t g i k hik => (hr t a).2.tri g i k ((out_iff _ i k).2 hik)
      rep_isCont := fun t i k => isCont_entry (hr t a).1.cont i k
      rdiag := fun t g i => hδe t a g i
      Dne := eD
      kill := fun i k h _ => kD a i k h }
  choose H hH using fun a => Data.famFill (ok a)
  refine ⟨H, fun t => e t ((D * (D * PowerSeries.C (e false PowerSeries.X - e true PowerSeries.X))) ^ n),
    fun t => ?_, fun a => ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩, fun a g i => (hH a).2.2.1 g i, fun t a g i k => (hH a).2.2.2.2.2 t g i k⟩
  · beta_reduce
    rw [map_pow, map_mul, map_mul, e_C]
    exact pow_ne_zero _ (mul_ne_zero (eD t) (mul_ne_zero (eD t) (sub_ne_zero.2 hX)))
  · exact (hH a).1
  · exact isCont_of_entries (hH a).2.2.2.1
  · intro g i k
    by_cases hik : i = k
    · subst hik
      rw [Matrix.sub_apply, Matrix.one_apply_eq, (hH a).2.2.1 g i]
      exact dres a i g
    · rw [Matrix.sub_apply, Matrix.one_apply_ne hik, sub_zero]
      exact (IsLocalRing.mem_maximalIdeal _).1 ((hH a).2.2.2.2.1 g i k hik)
  · intro g i k hik
    exact (hH a).2.1 g i k ((out_iff _ i k).1 hik)
  · intro g hg i
    rw [(hH a).2.2.1 g i]
    exact (hδ a).2.tors g hg i

end ArtinAllFieldsProofs.TriangularFamilyFilling
