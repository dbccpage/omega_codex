import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.CanonicalFormsSeparatePoints

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open ProPGrothendieck.NodalCurveReduction AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical Matrix

theorem fixedPointElementsNodalImage_of (_ : NodalCurveReduction.FunctionAndNormValues₂) (hG : NodalCurveReduction.DualisingSheafSections) : FixedPointElementsNodalImage := by
  intro k _ _ _ X h ω _ _ _ hB Γ _ A ρ F γ hC hρ
  obtain ⟨-, g2, g3, -⟩ := hG k X
  have hω : ∀ j, ω j ∈ X.W := fun j => hB.2 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hW : ∀ f ∈ X.W, ∃ a : Fin h → k, ∑ j, a j • ω j = f := fun f hf => (Submodule.mem_span_range_iff_exists_fun k).1 (by rw [← hB.2] at hf; exact hf)
  choose y hy using exists_zr_sum_iff_dotProduct_eq_zero ω hω
  have y0 : ∀ z, y z ≠ 0 := fun z e => hC.1.1 (MvPolynomial.funext fun x => by
    have := (hC.2.1 (x ∘ Sum.inl) (x ∘ Sum.inr)).2 ⟨z, (hy z _).2 (by simp [e]), (hy z _).2 (by simp [e])⟩
    simpa [e2] using this)
  have hF : ∀ a : Fin h → k, A.F γ (∑ j, a j • ω j) = ∑ j, (ρ γ *ᵥ a) j • ω j := fun a => by
    have : ∀ j, A.F γ (a j • ω j) = a j • A.F γ (ω j) := fun j => map_smul ((A.F γ).restrictScalars k) _ _
    simp only [map_sum, this, hρ, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]; simp only [mul_comm]
  have hd : ∀ a u : Fin h → k, (ρ γ *ᵥ a) ⬝ᵥ u = a ⬝ᵥ (u ᵥ* ρ γ) := fun a u => by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
  refine ⟨fun η e => ⟨y (X.nd η), ⟨y0 _, fun a b ha hb => (hC.2.1 a b).2 ⟨_, (hy _ a).2 ha, (hy _ b).2 hb⟩⟩, exists_eq_smul_of_dotProduct_eq_zero (y0 _) fun a ha => ?_⟩, fun hg ho hx => ?_⟩
  · have e' : A.P γ (X.nd η) = X.nd η := by rw [← A.ph, e]
    have := (zr_act_iff A γ _ _).2 ((hy _ a).2 ha)
    rwa [e', hF, hy, hd] at this
  obtain ⟨u, ⟨u0, hu⟩, c, hc⟩ := hx
  let K : (Fin h → k) → Submodule k (Fin h → k) := fun u => LinearMap.ker ((dotProductBilin k k).flip u)
  have hK : ∀ u a, a ∈ K u ↔ a ⬝ᵥ u = 0 := fun _ _ => Iff.rfl
  obtain ⟨z, hz⟩ : ∃ z, K u ≤ K (y z) := by
    by_cases hv : ∀ a ∈ K u, ∃ v, (∑ j, a j • ω j) v = 0
    · obtain ⟨v, h1⟩ := exists_le_of_subset_iUnion_submodule (K u) (fun v => LinearMap.ker ((LinearMap.proj v).comp (Fintype.linearCombination k ω))) hv
      obtain ⟨P⟩ := exists_place (k := k) (F := (X.C v).F)
      exact ⟨⟨v, P⟩, fun a ha => (hy _ a).1 (Or.inl (h1 ha))⟩
    · push Not at hv
      obtain ⟨a, ha, h1⟩ := hv
      have := (finite_zr_of_ne_zero _ h1).to_subtype
      obtain ⟨z, h2⟩ := exists_le_of_subset_iUnion_submodule (K u) (fun z : {z | NodalCurve.NodalVanishesAt (∑ j, a j • ω j) z} => K (y z)) fun b hb => by
        obtain ⟨z, z1, z2⟩ := (hC.2.1 a b).1 (hu a b ha hb)
        exact ⟨⟨z, z1⟩, (hy z b).1 z2⟩
      exact ⟨z, h2⟩
  obtain ⟨d, hd'⟩ := exists_eq_smul_of_dotProduct_eq_zero u0 (y' := y z) fun a ha => hz ha
  have st : ∀ f ∈ X.W, NodalCurve.NodalVanishesAt f z → A.F γ f ∈ X.W ∧ NodalCurve.NodalVanishesAt (A.F γ f) z := fun f hf h1 => by
    obtain ⟨a, rfl⟩ := hW f hf
    rw [hF]
    refine ⟨hB.2 ▸ Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
    rw [hy, hd'] at h1 ⊢
    rw [hd, Matrix.smul_vecMul, hc, smul_comm, dotProduct_smul, h1, smul_zero]
  have bk : ∀ f w, NodalCurve.NodalVanishesAt (A.F γ f) w → NodalCurve.NodalVanishesAt f (A.P γ⁻¹ w) := fun f w h1 => (zr_act_iff A γ f _).1 (by simpa using h1)
  by_cases hn : z ∈ Set.range X.nd
  · obtain ⟨η, rfl⟩ := hn
    refine Or.inr ⟨A.H γ⁻¹ η, fun a ha h1 => ?_⟩
    obtain ⟨f, hf, rfl⟩ := (g2 a).1 ha
    have e : A.H γ (A.H γ⁻¹ η) = η := by rw [map_inv]; exact (A.H γ).apply_symm_apply _
    rw [e] at h1
    refine (g3 f hf _).1 ?_
    exact (A.ph γ⁻¹ η).symm ▸ bk _ _ (st f hf ((g3 f hf η).2 h1)).2
  refine Or.inl (by_contra fun h1 => ?_)
  have n1 := mt (act_mem_range_nd_iff A γ⁻¹ z).1 hn
  have d1 : z ≠ A.P γ⁻¹ z := fun e => h1 (inv_eq_one.1 ((A.fr _ _ e.symm).resolve_right hn))
  refine not_zr_imp_three_points hg z _ (A.P γ⁻¹ (A.P γ⁻¹ z)) hn n1 (mt (act_mem_range_nd_iff A γ⁻¹ _).1 n1) d1 (fun e => ?_) (fun e => d1 ((A.P γ⁻¹).injective e))
    fun f hf h2 => ⟨bk _ _ (st f hf h2).2, bk _ _ (bk _ _ (st _ (st f hf h2).1 (st f hf h2).2).2)⟩
  have h3 : γ⁻¹ * γ⁻¹ = 1 := (A.fr _ z (by rw [map_mul]; exact e.symm)).resolve_right hn
  have h4 : orderOf γ ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq, ← inv_eq_one, mul_inv_rev, h3])
  rcases (Nat.dvd_prime Nat.prime_two).1 h4 with h5 | h5
  · exact h1 (orderOf_eq_one_iff.1 h5)
  · rw [h5] at ho; exact absurd ho (by decide)
end ProPGrothendieck.SurfaceActionLimitTower.J
