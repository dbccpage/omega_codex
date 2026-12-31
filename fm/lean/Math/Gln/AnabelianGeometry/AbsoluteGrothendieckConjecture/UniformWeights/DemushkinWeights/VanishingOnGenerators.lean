import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.GenusStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.OperatorExistence.FiniteDimension

namespace AbsoluteGrothendieck.UniformWeights.DemushkinWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]

theorem exists_continuous_hom_descend_quotient {M : Type} [AddGroup M] [TopologicalSpace M] {V N : Subgroup F}
    (hV : IsOpen (V : Set F)) {π : V →* Γ} (hQ : UniformWeights.Quo V N π) (f : V → M) (hf : Continuous f)
    (hadd : ∀ x y : V, f (x * y) = f x + f y) (h0 : ∀ v : V, (v : F) ∈ N → f v = 0) :
    ∃ f' : Γ → M, Continuous f' ∧ (∀ x y : Γ, f' (x * y) = f' x + f' y) ∧ ∀ v : V, f' (π v) = f v := by
  classical
  choose s hs using hQ.2.1
  have exists_place_above₆ : ∀ a b : V, π a = π b → f a = f b := by
    intro a b hab
    have h1 : f (a * b⁻¹) = 0 := by
      apply h0
      have : π (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
      exact (hQ.2.2 _).1 this
    have h2 := hadd (a * b⁻¹) b
    rw [inv_mul_cancel_right, h1, zero_add] at h2
    exact h2
  have hval : ∀ v : V, f (s (π v)) = f v := fun v => exists_place_above₆ _ _ (hs _)
  have : CompactSpace V :=
    isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hV).isCompact
  have hq : Topology.IsQuotientMap π := hQ.1.isClosedMap.isQuotientMap hQ.1 hQ.2.1
  refine ⟨fun u => f (s u), ?_, ?_, hval⟩
  · rw [hq.continuous_iff]
    have : (fun u => f (s u)) ∘ π = f := funext hval
    rw [this]
    exact hf
  · intro x y
    rw [← hadd]
    apply exists_place_above₆
    rw [map_mul, hs, hs, hs]

theorem surfaceGroup_hom_eq_zero_of_generators {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (ha : UniformWeights.IsProPSurfacePresentation p h a b)
    (φ : (⊤ : Subgroup Γ) → ℂ_[p]) (hφ : isContinuousHomToCp p ⊤ φ) (h0 : ∀ i, φ (a i) = 0)
    (h1 : ∀ i, φ (b i) = 0) : φ = 0 := by
  classical
  have hN : IsOpen ((⊤ : Subgroup Γ) : Set Γ) := isOpen_univ
  funext x
  by_contra hx
  have hr : 0 < ‖φ x‖ := norm_pos_iff.2 hx
  set K := AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_ball φ hφ.2 ‖φ x‖ hr with hK
  have hKo : IsOpen (K : Set (⊤ : Subgroup Γ)) :=
    (isOpen_lt (continuous_norm.comp hφ.1) continuous_const)
  have : CompactSpace (⊤ : Subgroup Γ) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hN).isCompact
  have : K.Normal := ⟨fun n hn g => by
    change ‖φ (g * n * g⁻¹)‖ < ‖φ x‖
    rw [AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_hom_conj hφ.2]; exact hn⟩
  have : Finite ((⊤ : Subgroup Γ) ⧸ K) := Subgroup.quotient_finite_of_isOpen K hKo
  have hpg : IsPGroup p ((⊤ : Subgroup Γ) ⧸ K) := by
    intro g
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
    have hp1 : ‖(p : ℂ_[p])‖ < 1 := by
      rw [AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    by_cases hu : φ u = 0
    · refine ⟨0, ?_⟩
      rw [pow_zero, pow_one, QuotientGroup.eq_one_iff]
      change ‖φ u‖ < ‖φ x‖
      rw [hu, norm_zero]; exact hr
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
      (show 0 < ‖φ x‖ / ‖φ u‖ from div_pos hr (norm_pos_iff.2 hu)) hp1
    refine ⟨n, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    change ‖φ (u ^ p ^ n)‖ < ‖φ x‖
    rw [AbsoluteGrothendieck.SenOperatorClosedSurface.SurfaceSenOperatorExistence.th_hom_pow hφ.2, norm_mul]
    push_cast
    rw [norm_pow]
    have hu' : 0 < ‖φ u‖ := norm_pos_iff.2 hu
    calc ‖(p : ℂ_[p])‖ ^ n * ‖φ u‖ < ‖φ x‖ / ‖φ u‖ * ‖φ u‖ :=
          mul_lt_mul_of_pos_right hn hu'
      _ = ‖φ x‖ := div_mul_cancel₀ _ hu'.ne'
  have hlc1 : IsLocallyConstant (QuotientGroup.mk' K : (⊤ : Subgroup Γ) →* (⊤ : Subgroup Γ) ⧸ K) := by
    rw [IsLocallyConstant.iff_isOpen_fiber_apply]
    intro y
    have : (QuotientGroup.mk' K : (⊤ : Subgroup Γ) → (⊤ : Subgroup Γ) ⧸ K) ⁻¹' {QuotientGroup.mk' K y} =
        (fun z : (⊤ : Subgroup Γ) => z⁻¹ * y) ⁻¹' (K : Set (⊤ : Subgroup Γ)) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, QuotientGroup.mk'_apply,
        QuotientGroup.eq, SetLike.mem_coe]
    rw [this]
    exact hKo.preimage (continuous_inv.mul continuous_const)
  have hlc2 : IsLocallyConstant ((1 : (⊤ : Subgroup Γ) →* (⊤ : Subgroup Γ) ⧸ K) : (⊤ : Subgroup Γ) → (⊤ : Subgroup Γ) ⧸ K) :=
    IsLocallyConstant.const 1
  have hmem : ∀ i, (QuotientGroup.mk' K : (⊤ : Subgroup Γ) →* (⊤ : Subgroup Γ) ⧸ K) (a i) = 1 := by
    intro i
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change ‖φ (a i)‖ < ‖φ x‖
    rw [h0 i, norm_zero]; exact hr
  have hmemb : ∀ i, (QuotientGroup.mk' K : (⊤ : Subgroup Γ) →* (⊤ : Subgroup Γ) ⧸ K) (b i) = 1 := by
    intro i
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    change ‖φ (b i)‖ < ‖φ x‖
    rw [h1 i, norm_zero]; exact hr
  have hrel : (List.ofFn fun i : Fin h =>
      (fun _ => (1 : (⊤ : Subgroup Γ) ⧸ K)) i * (fun _ => (1 : (⊤ : Subgroup Γ) ⧸ K)) i * ((fun _ => (1 : (⊤ : Subgroup Γ) ⧸ K)) i)⁻¹ *
        ((fun _ => (1 : (⊤ : Subgroup Γ) ⧸ K)) i)⁻¹).prod = 1 := by
    simp
  have huniq := (ha.2 ((⊤ : Subgroup Γ) ⧸ K) hpg (fun _ => 1) (fun _ => 1) hrel).unique
    ⟨hlc1, hmem, hmemb⟩ ⟨hlc2, fun i => rfl, fun i => rfl⟩
  have hxK : (QuotientGroup.mk' K : (⊤ : Subgroup Γ) →* (⊤ : Subgroup Γ) ⧸ K) x = 1 := by rw [huniq]; rfl
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hxK
  exact lt_irrefl _ (show ‖φ x‖ < ‖φ x‖ from hxK)

theorem zero_quo {V N : Subgroup F} (hV : IsOpen (V : Set F)) {π : V →* Γ} (hQ : UniformWeights.Quo V N π)
    {h : ℕ} {a b : Fin h → (⊤ : Subgroup Γ)} (ha : UniformWeights.IsProPSurfacePresentation p h a b) (φ : V → ℂ_[p])
    (hφ : isContinuousHomToCp p V φ) (h0 : ∀ v : V, (v : F) ∈ N → φ v = 0)
    (hg : ∀ j : Fin h ⊕ Fin h, ∃ v : V, π v = ((Sum.elim a b j : (⊤ : Subgroup Γ)) : Γ) ∧ φ v = 0) : φ = 0 := by
  obtain ⟨f', hf'c, hf'a, hf'v⟩ := exists_continuous_hom_descend_quotient hV hQ φ hφ.1 hφ.2 h0
  have hz := surfaceGroup_hom_eq_zero_of_generators ha (fun u => f' u.1) ⟨hf'c.comp continuous_subtype_val, fun x y => hf'a _ _⟩
    (fun i => by
      obtain ⟨v, hv, hv0⟩ := hg (.inl i)
      show f' (a i) = 0
      rw [show ((a i : (⊤ : Subgroup Γ)) : Γ) = π v from hv.symm, hf'v]; exact hv0)
    (fun i => by
      obtain ⟨v, hv, hv0⟩ := hg (.inr i)
      show f' (b i) = 0
      rw [show ((b i : (⊤ : Subgroup Γ)) : Γ) = π v from hv.symm, hf'v]; exact hv0)
  funext v
  rw [← hf'v]
  exact congrFun hz ⟨π v, Subgroup.mem_top _⟩

end
end
end AbsoluteGrothendieck.UniformWeights.DemushkinWeights
