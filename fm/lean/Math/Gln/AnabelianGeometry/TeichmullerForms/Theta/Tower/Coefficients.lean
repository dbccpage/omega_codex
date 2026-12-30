import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Relations
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.DensityZeroMixtures
import Gln.AnabelianGeometry.TeichmullerForms.Transfer.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Tower
open Filter Nil Set Siegel Submodule Topology Transfer

variable {p : ℕ} [Fact p.Prime] {d I : Type} [Fintype d] [DecidableEq d] [Fintype I] {δ : ℚ_[p]} {m n : ℕ}

theorem exists_finite_integral {ϑ : (d → ℚ_[p]) → ℂ} (h : IsHalfTheta δ ϑ) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ O : ValuationSubring ℂ, S ⊆ O → ∀ y, ϑ y ∈ O := by
  obtain ⟨τ, hτ, ι, κ, -, e⟩ := h
  obtain ⟨S, hS⟩ := IsThetaNull.exists_finset_mem_valuationSubring (p := p)
    ⟨τ, 1, hτ, ⟨1, .one, fun _ => rfl⟩, κ, fun _ => rfl⟩
  refine ⟨S, S.finite_toSet, fun O hO y => ?_⟩
  have := hS O hO (ι y)
  rwa [act, Matrix.map_one _ PadicInt.coe_zero PadicInt.coe_one, Matrix.one_mulVec, ← e] at this

theorem exists_nonproportional {V : Type} {K : Set (V → ℂ)} (hn : 0 < n) {G : I → (Fin n → V) → ℂ}
    (h : ∀ i, G i ∈ span ℂ (tensorPower n '' K)) : ∃ (J : Type) (_ : Fintype J) (ϑ : J → V → ℂ) (c : I → J → ℂ),
      (∀ j, ϑ j ∈ K ∧ ϑ j ≠ 0) ∧ (∀ j k (κ : ℂ), ϑ j = κ • ϑ k → j = k) ∧
      ∀ i y, G i y = ∑ j, c i j * tensorPower n (ϑ j) y := by
  classical
  obtain ⟨T, hT, -, hs, hi⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℂ (tensorPower n (V := V) (R := ℂ))) (empty_subset K)
  rw [image_eq_range _ T] at hs
  choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (span_le.2 hs (h i))
  let J := Finset.univ.biUnion fun i => (c i).support
  refine ⟨J, inferInstance, fun j => j.1.1, fun i j => c i j, fun j => ⟨hT j.1.2, fun h0 => ?_⟩,
    fun j k κ e => Subtype.ext (LinearIndependent.eq_of_smul_apply_eq_smul_apply hi 1 (κ ^ n) _ _ one_ne_zero ?_),
    fun i y => ?_⟩
  · exact hi.ne_zero j.1.2 (funext fun y => by simp [show j.1.1 = 0 from h0, tensorPower, hn.ne'])
  · exact funext fun y => by simp [show j.1.1 = _ from e, tensorPower_smul]
  · rw [← hc, Finsupp.sum_of_support_subset (s := J) _
      (Finset.subset_biUnion_of_mem (fun i => (c i).support) (Finset.mem_univ i)) _ (by simp),
      ← Finset.sum_coe_sort]
    simp

theorem exists_functional {X k M : Type} [Field k] [AddCommGroup M] [Module k M] (v : X → M) (c : X → k)
    (h : ∀ (s : Finset X) (a : X → k), ∑ x ∈ s, a x • v x = 0 → ∑ x ∈ s, a x * c x = 0) :
    ∃ C : M →ₗ[k] k, ∀ x, C (v x) = c x := by
  obtain ⟨C, hC⟩ := (Finsupp.linearCombination k v).range_dualMap_eq_dualAnnihilator_ker.ge
    ((mem_dualAnnihilator (Finsupp.linearCombination k c)).2 fun a ha => h _ _ ha)
  exact ⟨C, fun x => by simpa using LinearMap.congr_fun hC (.single x 1)⟩

theorem exists_coefficients {R : Type} [CommRing R] [Algebra Qbar R] (hn : 0 < n) (hI : IndependentPowers d δ n)
    (σ : Qbar →+* ℂ) (L : R →ₗ[Qbar] Qbar) (f : I → R) (Θ : (d → ℚ_[p]) → R)
    {G : I → (Fin (m + n) → d → ℚ_[p]) → Qbar} (hG : ∀ i, (fun y => L (f i * tensorPower _ Θ y)) =ᶠ[conull _] G i)
    (hL : ∀ i, (fun y => σ (L (f i * tensorPower _ Θ y))) ∈ powerMixtures d δ (m + n))
    (hs : ∀ i, (fun y => σ (G i y)) ∈ span ℂ (tensorPower _ '' {ϑ | IsHalfTheta δ ϑ})) :
    ∃ (J : Type) (_ : Fintype J) (ϑ : J → (d → ℚ_[p]) → Qbar) (c : J → I → Qbar),
      (∀ i y, G i y = ∑ j, c j i * tensorPower _ (ϑ j) y) ∧
      ∀ j, ∃ C : R →ₗ[Qbar] Qbar, ∀ i x, C (f i * tensorPower m Θ x) = c j i * tensorPower m (ϑ j) x := by
  obtain ⟨J, _, ϑ, c, hϑ, hp, e⟩ := exists_nonproportional (by omega) hs
  have key (s : Finset (I × (Fin m → d → ℚ_[p]))) (a : _ → Qbar)
      (h : ∑ x ∈ s, a x • (f x.1 * tensorPower m Θ x.2) = 0) :
      (fun j => ∑ x ∈ s, σ (a x) * (c x.1 j * tensorPower m (ϑ j) x.2)) = 0 := by
    refine hI J ϑ _ hϑ hp ?_
    convert tendsto_finsetSum s fun x _ => (tendsto_slice (sub_mem (span_le_powerMixtures (hs x.1)) (hL x.1))
      (tendsto_const_nhds.congr' ((hG x.1).mono fun y hy => by simp [← hy])) hn x.2).const_mul (σ (a x))
      using 2 with y
    · have : ∑ x ∈ s, σ (a x) * σ (L (f x.1 * tensorPower _ Θ (Fin.append x.2 y))) = 0 := by
        simpa [Finset.sum_mul, tensorPower_append, mul_assoc] using
          congrArg (fun r => σ (L (r * tensorPower n Θ y))) h
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, this, sub_zero, e]
      simp only [Finset.sum_mul, Finset.mul_sum, tensorPower_append, mul_assoc]
      exact Finset.sum_comm
    · simp
  let _ := σ.toAlgebra
  choose S hS hO using fun j => exists_finite_integral (hϑ j).1
  obtain ⟨z, hz⟩ := Point.exists_general ((finite_iUnion hS).union (finite_range c.uncurry))
  let ϑ' (j v) : z.subalgebra := ⟨ϑ j v, hO j z.ring (fun a h => (hz a (.inl (mem_iUnion_of_mem j h))).1) v⟩
  let c' (j i) : z.subalgebra := ⟨c i j, (hz _ (.inr ⟨(i, j), rfl⟩)).1⟩
  obtain ⟨π⟩ : Nonempty (z.subalgebra →ₐ[Qbar] Qbar) := ⟨z.eval _ le_rfl⟩
  refine ⟨J, inferInstance, fun j v => π (ϑ' j v), fun j i => π (c' j i), fun i y => ?_, fun j => ?_⟩
  · have : algebraMap _ _ (G i y) = ∑ j, c' j i * tensorPower _ (ϑ' j) y :=
      Subtype.ext (by push_cast [tensorPower]; exact e i y)
    simpa [tensorPower] using congrArg π this
  · refine (exists_functional (fun x : I × _ => f x.1 * tensorPower m Θ x.2)
      (fun x => π (c' j x.1) * tensorPower m (fun v => π (ϑ' j v)) x.2) fun s a h => ?_).imp
      fun C h i x => h (i, x)
    have : ∑ x ∈ s, algebraMap _ _ (a x) * (c' j x.1 * tensorPower m (ϑ' j) x.2) = 0 :=
      Subtype.ext (by push_cast [tensorPower]; exact congrFun (key s a h) j)
    simpa [tensorPower] using congrArg π this

end MainClauses.AnabelianReciprocity.Forms.Theta.Tower
