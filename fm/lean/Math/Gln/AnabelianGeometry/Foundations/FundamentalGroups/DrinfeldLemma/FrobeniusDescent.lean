import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.ConjugatePoints
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.DrinfeldLemma.FixedElements
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigC
open RigA RigB
theorem gal {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Normal K Ω] (H : Subgroup (Ω ≃ₐ[K] Ω)) (E : IntermediateField K Ω) [FiniteDimensional K E]
    (hE : E.fixingSubgroup ≤ H) (m : Ω ≃ₐ[K] Ω) (hm : ∀ y, (∀ h ∈ H, h y = y) → m y = y) : m ∈ H := by
  obtain ⟨E, _, _, hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal K Ω H).1 ((krullTopology_mem_nhds_one_iff K Ω H).2 ⟨E, inferInstance, hE⟩)
  have : AlgEquiv.restrictNormalHom E m ∈ H.map (AlgEquiv.restrictNormalHom E) := by
    rw [← fixingSubgroup_fixedField (H.map _), IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    refine Subtype.ext ((AlgEquiv.restrictNormal_commutes m E y).trans (hm _ fun h hh => (AlgEquiv.restrictNormal_commutes h E y).symm.trans ?_))
    exact congrArg _ ((mem_fixedField_iff _ _).1 hy _ ⟨h, hh, rfl⟩)
  obtain ⟨h, hh, e⟩ := this
  have : h⁻¹ * m ∈ E.fixingSubgroup := by
    rw [← restrictNormalHom_ker, MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
  simpa using H.mul_mem hh (hE this)
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
theorem map_mem_adjoin_simple (θ : Ω →+* Ω) (u : Ω) (hu : θ u = u) (hc : ∀ c, ∃ c', θ (algebraMap F Ω c) = algebraMap F Ω c') (x : Ω) (hx : x ∈ F⟮u⟯) : θ x ∈ F⟮u⟯ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hx
  rw [map_div₀]; exact div_mem (algebra_adjoin_le_adjoin F _ (map_mem_adjoin_singleton₂ θ u hu hc a ha)) (algebra_adjoin_le_adjoin F _ (map_mem_adjoin_singleton₂ θ u hu hc b hb))
theorem exists_algEquiv_adjoin_simple_eq (θ : Ω ≃+* Ω) (u : Ω) (hu : θ u = u) (hc : ∀ c, θ (algebraMap F Ω c) = algebraMap F Ω c) : ∃ g : Ω ≃ₐ[F⟮u⟯] Ω, MulSemiringAction.toRingAut _ Ω g = θ := by
  refine ⟨AlgEquiv.ofRingEquiv (f := θ) fun x => ?_, rfl⟩
  obtain ⟨x, hx⟩ := x
  change θ x = x
  induction hx using adjoin_induction with
  | mem x h => obtain rfl := h; exact hu
  | algebraMap c => exact hc c
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]
theorem desc [IsAlgClosed F] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] {E : Type} [Field E] [IsAlgClosed E] (e : E →+* Ω) {t : Ω} (ht : Transcendental F t) (he : t ∈ e.range)
    [Algebra.IsAlgebraic F⟮t⟯ Ω] (Ψ : RingAut Ω) (k : ℕ) (hk : 1 ≤ k) (h1 : Ψ t = t) (h2 : ∀ c, Ψ (algebraMap F Ω c) = algebraMap F Ω c ^ p ^ k)
    (U : Subgroup (RingAut Ω)) (s : Set Ω) (sf : s.Finite) (hs : ∀ g : RingAut Ω, (∀ c, g (algebraMap F Ω c) = algebraMap F Ω c) → (∀ x ∈ s, g x = x) → g ∈ U)
    (hU : ∀ h ∈ U, Ψ⁻¹ * h * Ψ ∈ U) (m : RingAut Ω) (m1 : ∀ c, m (algebraMap F Ω c) = algebraMap F Ω c) (m2 : ∀ x ∈ e.range, m x = x) : m ∈ U := by
  have : CharP F p := (algebraMap F Ω).charP (algebraMap F Ω).injective p
  have := nrm (K := F⟮t⟯) (Ω := Ω)
  have t0 : t ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hQ : 2 ≤ p ^ k := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have h2' : ∀ c, ∃ c', Ψ.toRingHom (algebraMap F Ω c) = algebraMap F Ω c' := fun c => ⟨_, (h2 c).trans (map_pow _ _ _).symm⟩
  obtain ⟨m, rfl⟩ := exists_algEquiv_adjoin_simple_eq m t (m2 t he) m1
  let H : Subgroup (Ω ≃ₐ[F⟮t⟯] Ω) := U.comap (MulSemiringAction.toRingAut _ Ω)
  have := sf.to_subtype
  have : FiniteDimensional F⟮t⟯ (adjoin F⟮t⟯ s) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hE : (adjoin F⟮t⟯ s).fixingSubgroup ≤ H := fun g hg => hs _ (g.restrictScalars F).commutes fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (subset_adjoin _ _ hx)
  let L := fixedField H ⊓ separableClosure F⟮t⟯ Ω
  have hL : L ≤ adjoin F⟮t⟯ s := fun y hy => by
    obtain ⟨k, rfl⟩ := mem_range_algebraMap_of_isSeparable_of_fixed (K := adjoin F⟮t⟯ s) y (IsSeparable.tower_top _ (mem_separableClosure_iff.1 hy.2)) fun g =>
      (mem_fixedField_iff _ _).1 hy.1 (g.restrictScalars _) (hE ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => g.commutes ⟨x, hx⟩))
    exact k.2
  have : FiniteDimensional F⟮t⟯ L := Module.Finite.of_injective (inclusion hL).toLinearMap (inclusion_injective hL)
  have : Algebra.IsSeparable F⟮t⟯ L := (le_separableClosure_iff _ _ _).1 inf_le_right
  have st : ∀ y ∈ L, Ψ y ∈ L := fun y hy => by
    refine ⟨(mem_fixedField_iff _ _).2 fun h hh => ?_, mem_separableClosure_iff.2 ?_⟩
    · obtain ⟨g, hg⟩ := exists_algEquiv_adjoin_simple_eq (F := F) (Ψ⁻¹ * MulSemiringAction.toRingAut _ Ω h * Ψ) t (by
        change Ψ.symm (h (Ψ t)) = t
        rw [RingEquiv.symm_apply_eq, h1]; exact h.commutes (AdjoinSimple.gen F t)) fun c => by
        change Ψ.symm (h (Ψ _)) = _
        rw [RingEquiv.symm_apply_eq, h2, map_pow]; exact congrArg (· ^ _) ((h.restrictScalars F).commutes c)
      have := (mem_fixedField_iff _ _).1 hy.1 g (Subgroup.mem_comap.2 (hg ▸ hU _ hh))
      exact Ψ.symm_apply_eq.1 ((DFunLike.congr_fun hg y).symm.trans this)
    · let θ : F⟮t⟯ →+* F⟮t⟯ := Ψ.toRingHom.restrict _ _ (map_mem_adjoin_simple Ψ.toRingHom t h1 h2')
      refine (Separable.map (f := θ) (mem_separableClosure_iff.1 hy.2)).of_dvd (minpoly.dvd _ _ ?_)
      have := congrArg Ψ.toRingHom (minpoly.aeval F⟮t⟯ y)
      rw [aeval_def, hom_eval₂, map_zero] at this
      rw [aeval_def, eval₂_map]; exact this
  have key : ∀ y ∈ L, m y = y := fun y hy => by
    obtain ⟨c, c1, c0, n, hn⟩ := V_ex (F := F) t0 y (Algebra.IsAlgebraic.isAlgebraic _)
    let W : Submodule F Ω := V F t n ⊓ L.toSubalgebra.toSubmodule.restrictScalars F
    have := V_fd ht L n W inf_le_left fun y hy => hy.2
    let ph : W →+ W := (Ψ.toRingHom.toAddMonoidHom.comp W.subtype.toAddMonoidHom).codRestrict W fun y => ⟨V_map _ h1 h2' y.2.1, st _ y.2.2⟩
    have sp := SemilinearFixedCount.span (p ^ k) (k := F) hQ (by simp; omega) ph (fun a b h => Subtype.ext (Ψ.injective (congrArg Subtype.val h))) fun c v => Subtype.ext (by
      change Ψ (c • v.1) = c ^ p ^ k • Ψ v.1
      simp [Algebra.smul_def, h2])
    have h3 : (m.restrictScalars F).toLinearMap ∘ₗ W.subtype = W.subtype := LinearMap.ext_on sp fun w hw =>
      m2 _ (mem_range_of_integral_fixed e ht he Ψ.toRingHom (iterateFrobenius F p k) _ hQ (fun _ => rfl) h1 (fun c => (h2 c).trans (map_pow _ _ _).symm) w w.2.1.1 (congrArg Subtype.val hw))
    have h4 : m (c * y) = c * y := LinearMap.congr_fun h3 ⟨c * y, hn, L.smul_mem (x := ⟨c, c1⟩) hy⟩
    rw [map_mul, show m c = c from m.commutes ⟨c, c1⟩] at h4
    exact mul_left_cancel₀ c0 h4
  refine gal H _ hE m fun y hy => ?_
  obtain ⟨n, hn⟩ := exists_isSeparable_pow_char_pow (K := F⟮t⟯) p y
  apply iterateFrobenius_inj Ω p n
  simp only [iterateFrobenius_def, ← map_pow]
  exact key _ ⟨(mem_fixedField_iff _ _).2 fun h hh => by rw [map_pow, hy h hh], mem_separableClosure_iff.2 hn⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RigC
