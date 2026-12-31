import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.ClosureAutomorphism
noncomputable section
open Classical TensorProduct nonZeroDivisors
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.CliffordBaseChange
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ ClosedSpanComparison GeometricSubgroupClosure CliffordClosureAutomorphism
variable {ka ka' kb A A' : Type} [Field ka] [Field ka'] [Field kb] [Algebra ka ka'] [Algebra ka kb] [Algebra ka' kb] [IsScalarTower ka ka' kb]
  [CommRing A] [IsDomain A] [Algebra ka A] [CommRing A'] [IsDomain A'] [Algebra ka' A'] [Algebra A A'] {l : ℕ} [Fact l.Prime]
omit [Fact l.Prime] in
theorem base (hb : Base ka kb l) [FiniteDimensional ka ka'] : Base ka' kb l := by
  obtain ⟨h1, h2, h3⟩ := hb
  have := h2.isAlgebraic
  refine ⟨Module.finite_of_finite ka, ⟨h2.isAlgClosed, .tower_top ka' (K := ka)⟩, fun h => h3 ((algebraMap ka ka').injective (by simpa using h))⟩
theorem bc (hr : Rst) (hp : Pts) (hb : Base ka kb l) (e : ka' ⊗[ka] A ≃ₐ[ka'] A') (he : ∀ x, e (1 ⊗ₜ x) = algebraMap A A' x) {c : ℕ} (hc : Module.finrank ka ka' = c)
    (hc1 : 1 ≤ c) {a : A} (h : Nice ka A a) {F : FractionFieldGaloisGroup A} (hF : Deg ka F 1) : ∃ r : FractionFieldGaloisGroup A' →* FractionFieldGaloisGroup A, Continuous r ∧ (∀ g, r g ∈ ConstantsFixingSubgroup₃ ka A c) ∧ (∀ g, Geo g ↔ Geo (r g)) ∧
    (∀ γ ∈ ConstantsFixingSubgroup₃ ka A c, ∃ g, r g = γ) ∧ (∀ z' : A' →ₐ[ka'] kb, ∃ z : A →ₐ[ka] kb, ∀ x, z x = z' (algebraMap A A' x)) ∧
    (∀ n (z' : A' →ₐ[ka'] kb) (z : A →ₐ[ka] kb) g, (∀ x, z x = z' (algebraMap A A' x)) → Frb z' n g → Frb z (c * n) (r g)) ∧
    ∀ n (z' z'' : A' →ₐ[ka'] kb) g, (∀ x, z'' (algebraMap A A' x) = z' (algebraMap A A' x) ^ Nat.card ka) → Frb z' n g → ∃ g', Frb z'' n g' ∧ r g' = F * r g * F⁻¹ := by
  have := hb.1
  have : FiniteDimensional ka ka' := Module.finite_of_finrank_pos (by omega)
  have hb' : Base ka' kb l := base hb
  have := hb'.1
  have hq : Nat.card ka' = Nat.card ka ^ c := by rw [← hc]; exact Module.natCard_eq_pow_finrank
  let : Algebra ka A' := ((algebraMap A A').comp (algebraMap ka A)).toAlgebra
  have : IsScalarTower ka A A' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ka ka' A' := .of_algebraMap_eq fun k => sq e he k
  have : Algebra.IsIntegral A A' := ⟨fun y => ind e he (integralClosure A A').toSubring
    (fun k => ((Algebra.IsIntegral.isIntegral (R := ka) k).map (IsScalarTower.toAlgHom ka ka' A')).tower_top) (fun x => isIntegral_algebraMap) y⟩
  obtain ⟨⟨e0, he0⟩, h2⟩ := hr ka kb A A' (IsScalarTower.toAlgHom ka A A') (inj e he)
  obtain ⟨r, rc, r1, r2, -⟩ := h2 e0 he0
  let u : FractionFieldClosure A ≃+* FractionFieldClosure A' := RingEquiv.ofBijective e0 (bij e0 he0)
  have r1 : ∀ g x, g (u x) = u (r g x) := r1
  have hu : ∀ x, u (algebraMap A _ x) = algebraMap A' _ (algebraMap A A' x) := he0
  have hk : ∀ k : ka', u.symm (algebraMap A' _ (algebraMap ka' A' k)) ^ Nat.card ka ^ c = u.symm (algebraMap A' _ (algebraMap ka' A' k)) := fun k => by
    have := Fintype.ofFinite ka'
    rw [← map_pow, ← map_pow, ← map_pow, ← hq, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hA : ∀ (γ : FractionFieldGaloisGroup A) x, u (γ (u.symm (algebraMap A' _ (algebraMap A A' x)))) = algebraMap A' _ (algebraMap A A' x) := fun γ x => by
    rw [← hu, u.symm_apply_apply]; exact congrArg u (γ.commutes (algebraMap A _ x))
  have m1 : ∀ g, r g ∈ ConstantsFixingSubgroup₃ ka A c := fun g => by
    obtain ⟨m, hm, G, hG⟩ := ex_deg hp hb' (nice' e he h)
    refine ((closed_Gm (ka := ka) c).preimage rc).closure_subset_iff.2 ?_ (dense hm hG g)
    rintro g ⟨n, hn⟩
    refine (mem_iff hc1 (((r2 g).2 (c * n)).1.1 ?_)).2 ⟨n, rfl⟩
    simpa only [Deg, hq, ← pow_mul] using hn
  have m2 : ∀ γ ∈ ConstantsFixingSubgroup₃ ka A c, ∃ g, r g = γ := fun γ hγ => by
    let σ := (u.symm.trans γ.toRingEquiv).trans u
    refine ⟨mkG σ fun y => ind e he ((σ.toRingHom.comp (algebraMap A' _)).eqLocus (algebraMap A' _)) (fun k => ?_) (hA γ) y, AlgEquiv.ext fun x => u.injective ?_⟩
    · show u (γ (u.symm _)) = _
      rw [hγ _ (hk k), u.apply_symm_apply]
    · rw [← r1]
      show u (γ (u.symm (u x))) = _
      rw [u.symm_apply_apply]
  refine ⟨r, rc, m1, fun g => (r2 g).1, m2, fun z' => ⟨(z'.restrictScalars ka).comp (IsScalarTower.toAlgHom ka A A'), fun _ => rfl⟩, fun n z' z g hz hg => ?_,
    fun n z' z'' g hz hg => ?_⟩
  · rw [show z = (z'.restrictScalars ka).comp (IsScalarTower.toAlgHom ka A A') from AlgHom.ext hz]
    refine ((r2 g).2 _).2 _ ?_
    simp only [Frb, hq, ← pow_mul] at hg
    exact hg
  obtain ⟨g', hg'⟩ := m2 _ (Subgroup.Normal.conj_mem inferInstance _ (m1 g) F)
  refine ⟨g', ?_, hg'⟩
  obtain ⟨ph, p1, p2⟩ := hg
  let σ : FractionFieldClosure A' →ₐ[A] FractionFieldClosure A' := ⟨((u.symm.trans (F⁻¹).toRingEquiv).trans u).toRingHom, hA F⁻¹⟩
  have hσ : ∀ x, σ x = u (F⁻¹ (u.symm x)) := fun _ => rfl
  let τ : Ab A' →+* Ab A' := (σ.toRingHom.comp (Ab A').val.toRingHom).codRestrict (Ab A') fun x =>
    ((isIntegral_trans (R := A) x.1 x.2).map σ).tower_top
  have hτ : ∀ x, (τ x).1 = u (F⁻¹ (u.symm x)) := fun _ => rfl
  have := Fintype.ofFinite ka
  let ph' : Ab A' →+* kb := (FiniteField.frobeniusAlgHom ka kb).toRingHom.comp (ph.comp τ)
  have hph : ∀ x, ph' x = ph (τ x) ^ Nat.card ka := fun x => by rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨ph', fun y => ind e he ((ph'.comp (algebraMap A' _)).eqLocus z''.toRingHom) (fun k => ?_) (fun x => ?_) y, fun x y hxy => ?_⟩
  · show ph' (algebraMap A' _ _) = z'' _
    rw [hph, ← map_pow, z''.commutes, ← z'.commutes, ← p1]
    congr 1; apply Subtype.ext
    show (τ _).1 ^ _ = algebraMap A' (FractionFieldClosure A') _
    have := act hc1 hF (hk k)
    rw [pow_one] at this
    rw [hτ, ← map_pow, ← map_pow]
    show u (F.symm (u.symm (algebraMap A' (FractionFieldClosure A') _) ^ _)) = _
    rw [← this, F.symm_apply_apply, u.apply_symm_apply]
  · show ph' (algebraMap A' _ _) = z'' _
    rw [hph, hz, ← p1]
    congr 2; exact Subtype.ext (hA F⁻¹ x)
  · rw [hph, hph, p2 (τ x) (τ y), ← pow_mul, ← pow_mul, mul_comm]
    rw [hτ, hτ, r1, ← hxy]
    conv_rhs => rw [← u.apply_symm_apply x, r1, hg', u.symm_apply_apply]
    simp
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.CliffordBaseChange
