import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.Polynomials.HilbertRelationLift

noncomputable section
namespace MumfordTateTateForms.LG

theorem hull {L₀ L E J : Type} [Field L₀] [Field L] [Field E] [Algebra L₀ E] [Algebra L E] [Fintype J]
    (le : ∀ c : L₀, algebraMap L₀ E c ∈ Set.range (algebraMap L E)) (S : Set E) (hS : S.Finite) (W : J → E) (hW : ∀ s, W s ∈ S) :
    ∃ U : Submodule L (J → L), W ∈ Submodule.span E ((fun w s => algebraMap L E (w s)) '' (U : Set (J → L))) ∧
      Module.finrank L U ≤ Module.finrank L₀ (Submodule.span L₀ S) := by
  classical
  haveI : FiniteDimensional L₀ (Submodule.span L₀ S) := FiniteDimensional.span_of_finite L₀ hS
  let b := Module.finBasis L₀ (Submodule.span L₀ S)
  have hWV : ∀ s, W s ∈ Submodule.span L₀ S := fun s => Submodule.subset_span (hW s)
  let c : J → Fin (Module.finrank L₀ (Submodule.span L₀ S)) → L₀ := fun s i => b.repr ⟨W s, hWV s⟩ i
  let d : J → Fin (Module.finrank L₀ (Submodule.span L₀ S)) → L := fun s i => (le (c s i)).choose
  have hd : ∀ s i, algebraMap L E (d s i) = algebraMap L₀ E (c s i) := fun s i => (le (c s i)).choose_spec
  let u : Fin (Module.finrank L₀ (Submodule.span L₀ S)) → J → L := fun i s => d s i
  refine ⟨Submodule.span L (Set.range u), ?_, (finrank_range_le_card u).trans (le_of_eq (Fintype.card_fin _))⟩
  have hDerivationWord_sum : W = ∑ i, ((b i : Submodule.span L₀ S) : E) • (fun s => algebraMap L E (u i s)) := by
    funext s
    have h1 := congrArg (Subtype.val : Submodule.span L₀ S → E) (b.sum_repr ⟨W s, hWV s⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h1
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, u, hd]
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]
  rw [hDerivationWord_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨u i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)

theorem orbitRank {Γ : Type} {l s : ℕ} [Fact l.Prime] (x : Γ → Fin (s + 1) → ℤ_[l])
    (h : ∀ (f : MvPolynomial (Fin (s + 1)) ℤ_[l]) i, f.IsHomogeneous i → (∀ γ, MvPolynomial.eval (x γ) f = 0) → f = 0) (δ : ℕ) :
    ∃ γ : Fin ((δ + 1) ^ s) → Γ, LinearIndependent ℤ_[l] fun t (a : Fin (s * δ) → Fin (s + 1)) => ∏ i, x (γ t) (a i) := by
  classical
  let aw : (Fin s → Fin (δ + 1)) → Fin (s * δ) → Fin (s + 1) := fun d i =>
    if ((finProdFinEquiv.symm i).2 : ℕ) < (d (finProdFinEquiv.symm i).1 : ℕ) then (finProdFinEquiv.symm i).1.succ else 0
  let M : (Fin s → Fin (δ + 1)) → MvPolynomial (Fin (s + 1)) ℤ_[l] := fun d => ∏ i, MvPolynomial.X (aw d i)
  have hMhom : ∀ d, M d ∈ MvPolynomial.homogeneousSubmodule (Fin (s + 1)) ℤ_[l] (s * δ) := fun d => by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    have := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i => (MvPolynomial.X (aw d i) : MvPolynomial (Fin (s + 1)) ℤ_[l])) (fun _ => 1)
      (fun i _ => MvPolynomial.isHomogeneous_X _ _)
    simpa using this
  have hkey : ∀ (d : Fin s → Fin (δ + 1)) (j : Fin s),
      (∑ i, Finsupp.single (aw d i) 1 : Fin (s + 1) →₀ ℕ) j.succ = d j := by
    intro d j
    rw [Finsupp.finset_sum_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hc : ∀ (p : Prop) [Decidable p] (y : Fin s),
        (if (if p then y.succ else (0 : Fin (s + 1))) = j.succ then (1 : ℕ) else 0) = if p ∧ y = j then 1 else 0 := by
      intro p _ y
      by_cases hp : p
      · simp [hp]
      · simp [hp, (Fin.succ_ne_zero j).symm]
    simp only [Equiv.symm_apply_apply, aw, Finsupp.single_apply, hc]
    rw [Finset.sum_eq_single j (fun y _ hy => Finset.sum_eq_zero fun r _ => by simp [hy]) (by simp)]
    simp only [and_true]
    rw [Finset.sum_boole, Fin.card_filter_val_lt]
    have := (d j).isLt
    simp only [Nat.cast_id]
    omega
  have hMli : LinearIndependent ℤ_[l] M := by
    have hE : M = (fun m => MvPolynomial.monomial m (1 : ℤ_[l])) ∘
        (fun d : Fin s → Fin (δ + 1) => ∑ i, Finsupp.single (aw d i) 1) := by
      funext d
      simp only [Function.comp_apply, M, MvPolynomial.monomial_sum_one]
      rfl
    have hinj : Function.Injective fun d : Fin s → Fin (δ + 1) => ∑ i, Finsupp.single (aw d i) 1 := by
      intro d d' hdd
      funext j
      have := congrArg (fun f : Fin (s + 1) →₀ ℕ => f j.succ) hdd
      simp only [hkey] at this
      exact Fin.ext this
    rw [hE]
    have hb := (MvPolynomial.basisMonomials (Fin (s + 1)) ℤ_[l]).linearIndependent
    rw [MvPolynomial.coe_basisMonomials] at hb
    exact hb.comp _ hinj
  let P : Γ → (Fin (s * δ) → Fin (s + 1)) → ℚ_[l] := fun γ a => algebraMap ℤ_[l] ℚ_[l] (∏ i, x γ (a i))
  let e : (Fin s → Fin (δ + 1)) ≃ Fin ((δ + 1) ^ s) := finFunctionFinEquiv
  let w : Fin ((δ + 1) ^ s) → Module.Dual ℚ_[l] ((Fin (s * δ) → Fin (s + 1)) → ℚ_[l]) :=
    fun t => LinearMap.proj (aw (e.symm t))
  have hw : LinearIndependent ℚ_[l] fun t γ => w t (P γ) := by
    rw [← LinearIndependent.iff_fractionRing ℤ_[l] ℚ_[l], Fintype.linearIndependent_iff]
    intro c hc
    have hf : ∑ t, c t • M (e.symm t) = 0 := by
      refine h _ (s * δ) ((MvPolynomial.mem_homogeneousSubmodule _ _).1
        (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hMhom _))) fun γ => ?_
      have h1 := congrFun hc γ
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, w, P, LinearMap.proj_apply] at h1
      simp only [Algebra.smul_def, ← map_mul, ← map_sum] at h1
      have h3 := (map_eq_zero_iff _ (IsFractionRing.injective ℤ_[l] ℚ_[l])).1 h1
      simpa [M, map_sum, map_prod, MvPolynomial.eval_X, smul_eq_mul] using h3
    exact Fintype.linearIndependent_iff.1 (hMli.comp e.symm e.symm.injective) c hf
  obtain ⟨γ, hγ⟩ := MumfordTateTateForms.kHilb_pick P w hw
  refine ⟨γ, LinearIndependent.of_comp
    (LinearMap.compLeft (Algebra.linearMap ℤ_[l] ℚ_[l]) (Fin (s * δ) → Fin (s + 1))) ?_⟩
  have h2 : LinearIndependent ℤ_[l] (P ∘ γ) := (LinearIndependent.iff_fractionRing ℤ_[l] ℚ_[l]).2 hγ
  have h3 : ⇑(LinearMap.compLeft (Algebra.linearMap ℤ_[l] ℚ_[l]) (Fin (s * δ) → Fin (s + 1))) ∘
      (fun t (a : Fin (s * δ) → Fin (s + 1)) => ∏ i, x (γ t) (a i)) = P ∘ γ := by
    funext t a
    first | rfl | simp [P]
  rw [h3]
  exact h2

end MumfordTateTateForms.LG
