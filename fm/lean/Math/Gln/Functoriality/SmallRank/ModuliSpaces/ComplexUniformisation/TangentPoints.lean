import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RingValuedPoints
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AffineOpens.HolomorphicSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Morphisms.PullbackAffineSectionsTensor
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Purity
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Homomorphisms.JacobianComplexLinearLift
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.PointNeighbourhoodBall
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ComplexUniformization.JacobianLatticeQuotient
section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.RingValuedSectionValues
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation
variable {g : ℕ} {X : AbS ℂ g} {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

abbrev E (e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) (v : Fin g → ℂ) : Sp ℂ ⟶ X.A :=
  (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1
def UniformisedSectionFunction (e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) (U : X.A.Opens) (s : Γ(X.A, U))
    (v : Fin g → ℂ) : ℂ := ev (E e v) U s

theorem uniformisedSectionFunction_eq_evalAt {U : X.A.Opens} {s : Γ(X.A, U)} {v : Fin g → ℂ} (h : ⊤ ≤ (E e v) ⁻¹ᵁ U) :
    UniformisedSectionFunction e U s v = evalAt (E e v) U h s := ev_eq' h s

theorem nhds_dom (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U) :
    ∀ᶠ v in 𝓝 (0 : Fin g → ℂ), ⊤ ≤ (E e v) ⁻¹ᵁ U :=
  ((H.an U 0).1).mem_nhds h

theorem eventuallyEq_uniformisedSectionFunction (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} {s : Γ(X.A, U)} (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U)
    {F : (Fin g → ℂ) → ℂ} (hF : ∀ (w : Fin g → ℂ) (hw : ⊤ ≤ (E e w) ⁻¹ᵁ U), F w = evalAt _ U hw s) :
    F =ᶠ[𝓝 0] UniformisedSectionFunction e U s := by
  filter_upwards [nhds_dom H h] with v hv
  rw [hF v hv, uniformisedSectionFunction_eq_evalAt hv]

theorem differentiableAt_uniformisedSectionFunction (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} (s : Γ(X.A, U)) (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U) :
    DifferentiableAt ℂ (UniformisedSectionFunction e U s) 0 := by
  obtain ⟨ho, F, hF, hF'⟩ := H.an U s
  have := (hF.differentiableAt (ho.mem_nhds h))
  exact this.congr_of_eventuallyEq (eventuallyEq_uniformisedSectionFunction H h hF').symm

theorem Fv_restrict_eventuallyEq (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U V : X.A.Opens} (hV : V ≤ U) (s : Γ(X.A, U))
    (h : ⊤ ≤ (E e 0) ⁻¹ᵁ V) : UniformisedSectionFunction e V (X.A.presheaf.map (homOfLE hV).op s) =ᶠ[𝓝 0] UniformisedSectionFunction e U s := by
  filter_upwards [nhds_dom H h] with v hv
  rw [uniformisedSectionFunction_eq_evalAt hv, uniformisedSectionFunction_eq_evalAt (hv.trans (Scheme.Hom.preimage_mono _ hV)), evalAt_res]

theorem Fv_mul_eventuallyEq (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} (s t : Γ(X.A, U)) (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U) :
    UniformisedSectionFunction e U (s * t) =ᶠ[𝓝 0] UniformisedSectionFunction e U s * UniformisedSectionFunction e U t := by
  filter_upwards [nhds_dom H h] with v hv
  rw [Pi.mul_apply, uniformisedSectionFunction_eq_evalAt hv, uniformisedSectionFunction_eq_evalAt hv, uniformisedSectionFunction_eq_evalAt hv, evalAt_mul]

theorem uniformisedSectionFunction_add (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} (s t : Γ(X.A, U)) (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U) :
    UniformisedSectionFunction e U (s + t) =ᶠ[𝓝 0] UniformisedSectionFunction e U s + UniformisedSectionFunction e U t := by
  filter_upwards [nhds_dom H h] with v hv
  rw [Pi.add_apply, uniformisedSectionFunction_eq_evalAt hv, uniformisedSectionFunction_eq_evalAt hv, uniformisedSectionFunction_eq_evalAt hv, evalAt_add]

theorem one_eq (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) : X.L.one (𝟙 (Sp ℂ)) = e.symm ((0 : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by
  rw [Equiv.eq_symm_apply]
  have h1 := H.add (X.L.one (𝟙 _)) (X.L.one (𝟙 _))
  rw [X.L.one_mul] at h1
  simpa using h1

theorem zero_val (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) : (0 : X.P ℂ).1 = E e 0 := by
  rw [E, ← one_eq H]
  have : ∀ t : Sp ℂ ⟶ Sp ℂ, t = 𝟙 _ → (X.L.one t).1 = (X.L.one (𝟙 _)).1 := by rintro _ rfl; rfl
  exact this _ (by
    have : algebraMap ℂ ℂ = RingHom.id ℂ := rfl
    simp)

abbrev dualNumberReductionAlgHom : DualNumber ℂ →ₐ[ℂ] ℂ := TrivSqZeroExt.fstHom ℂ ℂ ℂ
abbrev dualNumberReductionRingHom : DualNumber ℂ →+* ℂ := dualNumberReductionAlgHom.toRingHom

theorem mem_eps {t : DualNumber ℂ} : t ∈ dualNumberIdeal ↔ t.fst = 0 := by
  rw [dualNumberIdeal, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp
  · intro h
    refine ⟨TrivSqZeroExt.inl t.snd, ?_⟩
    ext <;> simp [h]

theorem top_of_red {U : X.A.Opens} {x : Sp (DualNumber ℂ) ⟶ X.A} {o : Sp ℂ ⟶ X.A} (hx : spm dualNumberReductionRingHom ≫ x = o)
    (h : ⊤ ≤ o ⁻¹ᵁ U) : ⊤ ≤ x ⁻¹ᵁ U := by
  subst hx
  refine top_le_of_nil dualNumberReductionRingHom (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩) (fun t ht => ⟨2, ?_⟩) x U h
  have : t.fst = 0 := ht
  ext <;> simp [pow_two, this]

theorem fst_eval (x : Sp (DualNumber ℂ) ⟶ X.A) (hx : spm dualNumberReductionRingHom ≫ x = E e 0) {U : X.A.Opens}
    (h : ⊤ ≤ x ⁻¹ᵁ U) (h0 : ⊤ ≤ (E e 0) ⁻¹ᵁ U) (s : Γ(X.A, U)) :
    (evalAt x U h s).fst = UniformisedSectionFunction e U s 0 := by
  rw [uniformisedSectionFunction_eq_evalAt h0]
  have h' : ⊤ ≤ (spm dualNumberReductionRingHom ≫ x) ⁻¹ᵁ U := hx ▸ h0
  have := evalAt_spm_comp dualNumberReductionRingHom x U h h' s
  have h2 : ∀ (y : Sp ℂ ⟶ X.A) (hy : y = E e 0) (hh : ⊤ ≤ y ⁻¹ᵁ U), evalAt y U hh s = evalAt (E e 0) U h0 s := by
    rintro _ rfl _; rfl
  rw [h2 _ hx h'] at this
  exact this.symm

abbrev e0 : dualNumberIdeal := ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩
abbrev tv (d : X.Lie) (v : d.V) : X.P (DualNumber ℂ) := d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (e0 ⊗ₜ v)

theorem spm_fstR_comp_tau_eq_E_zero (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) (z : dualNumberIdeal ⊗[ℂ] d.V) :
    spm dualNumberReductionRingHom ≫ (d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self z).1 = E e 0 := by
  have h1 := (d.range (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self _).1 ⟨z, rfl⟩
  rw [UnitaryShimuraModels.Lie.map_mk_iff dualNumberReductionAlgHom (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩) _ (fun t => mem_eps)] at h1
  rw [← zero_val H, ← h1]; rfl

theorem tens_eps (d : X.Lie) (z : dualNumberIdeal ⊗[ℂ] d.V) : ∃ v, z = e0 ⊗ₜ v := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨v, rfl⟩ := ha; obtain ⟨v', rfl⟩ := hb
    exact ⟨v + v', by rw [TensorProduct.tmul_add]⟩
  | tmul a v =>
    refine ⟨a.1.snd • v, ?_⟩
    rw [← TensorProduct.smul_tmul]
    congr 1
    apply Subtype.ext
    have := mem_eps.1 a.2
    ext <;> simp [this]
end UnitarySimilitudeShimura.RingValuedSectionValues
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.HolomorphicSectionFunctions
open UnitaryShimuraModels UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues
variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {W W' : SmallScheme₄}

def IsHol (D : Set V) (Ψ : V → (Sp ℂ ⟶ W)) : Prop :=
  ∀ (U : W.Opens) (s : Γ(W, U)), IsOpen {p | p ∈ D ∧ pt (Ψ p) ∈ U} ∧
    DifferentiableOn ℂ (fun p => ev (Ψ p) U s) {p | p ∈ D ∧ pt (Ψ p) ∈ U}

theorem ev_add' {P : Sp ℂ ⟶ W} {U : W.Opens} (h : pt P ∈ U) (s t : Γ(W, U)) :
    ev P U (s + t) = ev P U s + ev P U t := by
  rw [ev_eq h, ev_eq h, ev_eq h, map_add]
theorem ev_mul' {P : Sp ℂ ⟶ W} {U : W.Opens} (h : pt P ∈ U) (s t : Γ(W, U)) :
    ev P U (s * t) = ev P U s * ev P U t := by
  rw [ev_eq h, ev_eq h, ev_eq h, map_mul]
theorem ev_sum' {P : Sp ℂ ⟶ W} {U : W.Opens} (h : pt P ∈ U) {ι : Type} (S : Finset ι) (f : ι → Γ(W, U)) :
    ev P U (∑ i ∈ S, f i) = ∑ i ∈ S, ev P U (f i) := by
  rw [ev_eq h]
  simp only [map_sum, ev_eq h]

theorem IsHol.comp {D : Set V} {Ψ : V → (Sp ℂ ⟶ W)} (h : IsHol D Ψ) (m : W ⟶ W') :
    IsHol D (fun p => Ψ p ≫ m) := fun U s => by
  have e : {p | p ∈ D ∧ pt (Ψ p ≫ m) ∈ U} = {p | p ∈ D ∧ pt (Ψ p) ∈ m ⁻¹ᵁ U} := by
    ext p; simp only [Set.mem_setOf_eq, pt_comp]; rfl
  rw [e]
  refine ⟨(h _ (m.app U s)).1, ?_⟩
  have := (h _ (m.app U s)).2
  simpa only [ev_comp] using this

theorem IsHol.mono {D D' : Set V} {Ψ : V → (Sp ℂ ⟶ W)} (h : IsHol D Ψ) (hD' : IsOpen D') (hs : D' ⊆ D) :
    IsHol D' Ψ := fun U s => by
  have e : {p | p ∈ D' ∧ pt (Ψ p) ∈ U} = D' ∩ {p | p ∈ D ∧ pt (Ψ p) ∈ U} := by
    ext p; constructor
    · rintro ⟨a, b⟩; exact ⟨a, hs a, b⟩
    · rintro ⟨a, _, b⟩; exact ⟨a, b⟩
  rw [e]
  exact ⟨hD'.inter (h U s).1, (h U s).2.mono Set.inter_subset_right⟩

theorem IsHol.congr {D : Set V} {Ψ Ψ' : V → (Sp ℂ ⟶ W)} (h : IsHol D Ψ) (he : ∀ p ∈ D, Ψ' p = Ψ p) :
    IsHol D Ψ' := fun U s => by
  have e : {p | p ∈ D ∧ pt (Ψ' p) ∈ U} = {p | p ∈ D ∧ pt (Ψ p) ∈ U} := by
    ext p; constructor
    · rintro ⟨a, b⟩; exact ⟨a, by rwa [← he p a]⟩
    · rintro ⟨a, b⟩; exact ⟨a, by rwa [he p a]⟩
  rw [e]
  refine ⟨(h U s).1, (h U s).2.congr fun p hp => ?_⟩
  simp only [he p hp.1]

theorem IsHol.precomp {D : Set V} {D' : Set V'} {Ψ : V → (Sp ℂ ⟶ W)} (h : IsHol D Ψ) {φ : V' → V}
    (hD' : IsOpen D') (hφ : DifferentiableOn ℂ φ D') (hm : Set.MapsTo φ D' D) :
    IsHol D' (fun p => Ψ (φ p)) := fun U s => by
  have e : {p | p ∈ D' ∧ pt (Ψ (φ p)) ∈ U} = D' ∩ φ ⁻¹' {p | p ∈ D ∧ pt (Ψ p) ∈ U} := by
    ext p; constructor
    · rintro ⟨a, b⟩; exact ⟨a, hm a, b⟩
    · rintro ⟨a, _, b⟩; exact ⟨a, b⟩
  rw [e]
  constructor
  · exact hφ.continuousOn.isOpen_inter_preimage hD' (h U s).1
  · exact (h U s).2.comp (hφ.mono Set.inter_subset_left) fun p hp => hp.2

theorem isHol_local {D : Set V} {Ψ : V → (Sp ℂ ⟶ W)}
    (h : ∀ p ∈ D, ∃ O : Set V, IsOpen O ∧ p ∈ O ∧ O ⊆ D ∧ IsHol O Ψ) : IsHol D Ψ := fun U s => by
  have hopen : IsOpen {p | p ∈ D ∧ pt (Ψ p) ∈ U} := by
    rw [isOpen_iff_forall_mem_open]
    rintro p ⟨hp, hU⟩
    obtain ⟨O, hO, hpO, hOD, hH⟩ := h p hp
    exact ⟨_, fun q hq => ⟨hOD hq.1, hq.2⟩, (hH U s).1, hpO, hU⟩
  refine ⟨hopen, fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOD, hH⟩ := h p hp.1
  have hm : p ∈ {p | p ∈ O ∧ pt (Ψ p) ∈ U} := ⟨hpO, hp.2⟩
  exact (((hH U s).2.differentiableAt ((hH U s).1.mem_nhds hm))).differentiableWithinAt

theorem hol_of_aff (π : W ⟶ Sp ℂ) {D : Set V} {Ψ : V → (Sp ℂ ⟶ W)} (hD : IsOpen D)
    (hπ : ∀ p ∈ D, Ψ p ≫ π = 𝟙 _) {U₀ : W.Opens} (hU₀ : IsAffineOpen U₀) (h1 : ∀ p ∈ D, pt (Ψ p) ∈ U₀)
    (h2 : ∀ s : Γ(W, U₀), DifferentiableOn ℂ (fun p => ev (Ψ p) U₀ s) D) : IsHol D Ψ := by
  classical
  by_cases hne : D.Nonempty
  swap
  · intro U s
    have : {p | p ∈ D ∧ pt (Ψ p) ∈ U} = ∅ := by
      ext p; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hp => absurd ⟨p, hp⟩ hne
    rw [this]
    exact ⟨isOpen_empty, differentiableOn_empty⟩
  obtain ⟨p₀, hp₀⟩ := hne
  let ψ : V → SchemeHomOver (𝟙 (Sp ℂ)) π := fun p =>
    if hp : p ∈ D then ⟨Ψ p, (hπ p hp).trans (Category.id_comp _).symm⟩
    else ⟨Ψ p₀, (hπ p₀ hp₀).trans (Category.id_comp _).symm⟩
  have hψ : ∀ p ∈ D, (ψ p).1 = Ψ p := fun p hp => by simp only [ψ, dif_pos hp]
  have hψU : ∀ v ∈ D, ⊤ ≤ (ψ v).1 ⁻¹ᵁ U₀ := fun v hv => by
    rw [hψ v hv]; exact (mem_iff _ _).2 (h1 v hv)
  intro U s
  have key := IsAffineOpen.isOpen_and_exists_differentiableOn_appLE_of_forall_section π U₀ hU₀ D hD ψ hψU
    (fun t => ⟨_, h2 t, fun v hv => by
      have := ev_eq' (hψU v hv) t
      rw [← this, hψ v hv]⟩) U s
  have e : {p | p ∈ D ∧ pt (Ψ p) ∈ U} = {v | v ∈ D ∧ ⊤ ≤ (ψ v).1 ⁻¹ᵁ U} := by
    ext p; constructor
    · rintro ⟨a, b⟩; exact ⟨a, by rw [hψ p a]; exact (mem_iff _ _).2 b⟩
    · rintro ⟨a, b⟩; exact ⟨a, by rw [hψ p a] at b; exact (mem_iff _ _).1 b⟩
  rw [e]
  obtain ⟨ho, F, hF, hFv⟩ := key
  refine ⟨ho, hF.congr fun p hp => ?_⟩
  rw [hFv p hp.2 hp.1, ← ev_eq' hp.2 s, hψ p hp.1]
end UnitarySimilitudeShimura.HolomorphicSectionFunctions
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.HolomorphicSectionFunctions
open UnitaryShimuraModels UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem prodSections {R : Type} [CommRing R] {X Y : Scheme.{0}}
    (πX : X ⟶ Spec (CommRingCat.of R)) (πY : Y ⟶ Spec (CommRingCat.of R))
    (U : X.Opens) (hU : IsAffineOpen U) (V : Y.Opens) (hV : IsAffineOpen V) :
    IsAffineOpen ((pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V) ∧
      ∀ s : Γ(pullback πX πY, (pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V),
        ∃ (n : ℕ) (a : Fin n → Γ(X, U)) (b : Fin n → Γ(Y, V)),
          s = ∑ i : Fin n,
            ((pullback.fst πX πY).appLE U ((pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V) inf_le_left) (a i) *
            ((pullback.snd πX πY).appLE V ((pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V) inf_le_right) (b i) := by
  letI i1 := Scheme.TwoAffineOpenCover.algebraOfHom πX U
  letI i2 := Scheme.TwoAffineOpenCover.algebraOfHom πY V
  letI i3 := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.fst πX πY ≫ πX)
    ((pullback.fst πX πY) ⁻¹ᵁ U ⊓ (pullback.snd πX πY) ⁻¹ᵁ V)
  obtain ⟨hW, e, he⟩ :=
    AlgebraicGeometry.Scheme.Pullback.isAffineOpen_and_exists_algEquiv_tensor_sections_fst_preimage_inf_snd_preimage
      πX πY U hU V hV
  refine ⟨hW, fun s => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective s
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | tmul a b => exact ⟨1, fun _ => a, fun _ => b, by simp [he]⟩
  | add x y hx hy =>
    obtain ⟨n, a, b, hx⟩ := hx
    obtain ⟨n', a', b', hy⟩ := hy
    refine ⟨n + n', Fin.append a a', Fin.append b b', ?_⟩
    rw [map_add, hx, hy, Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

theorem hol_pair {R : Type} [CommRing R] {W₁ W₂ : SmallScheme₄} (f₁ : W₁ ⟶ Sp R) (f₂ : W₂ ⟶ Sp R)
    (π : pullback f₁ f₂ ⟶ Sp ℂ) {D : Set V} (hD : IsOpen D) {Ψ₁ : V → (Sp ℂ ⟶ W₁)} {Ψ₂ : V → (Sp ℂ ⟶ W₂)}
    {Ψ : V → (Sp ℂ ⟶ pullback f₁ f₂)} (h₁ : IsHol D Ψ₁) (h₂ : IsHol D Ψ₂)
    (hπ : ∀ p ∈ D, Ψ p ≫ π = 𝟙 _) (e₁ : ∀ p ∈ D, Ψ p ≫ pullback.fst f₁ f₂ = Ψ₁ p)
    (e₂ : ∀ p ∈ D, Ψ p ≫ pullback.snd f₁ f₂ = Ψ₂ p) : IsHol D Ψ := by
  refine isHol_local fun p₀ hp₀ => ?_
  obtain ⟨_, ⟨Ua, hUa, rfl⟩, hy1, -⟩ := W₁.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt (Ψ₁ p₀))) isOpen_univ
  obtain ⟨_, ⟨Ub, hUb, rfl⟩, hy2, -⟩ := W₂.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (pt (Ψ₂ p₀))) isOpen_univ
  let O : Set V := {p | p ∈ D ∧ pt (Ψ₁ p) ∈ Ua} ∩ {p | p ∈ D ∧ pt (Ψ₂ p) ∈ Ub}
  have hO : IsOpen O := (h₁ Ua 0).1.inter (h₂ Ub 0).1
  have hOD : O ⊆ D := fun p hp => hp.1.1
  refine ⟨O, hO, ⟨⟨hp₀, hy1⟩, ⟨hp₀, hy2⟩⟩, hOD, ?_⟩
  obtain ⟨hW, hsum⟩ := prodSections f₁ f₂ Ua hUa Ub hUb
  set Wo := (pullback.fst f₁ f₂) ⁻¹ᵁ Ua ⊓ (pullback.snd f₁ f₂) ⁻¹ᵁ Ub with hWo
  have hmem : ∀ p ∈ O, pt (Ψ p) ∈ Wo := fun p hp => by
    constructor
    · change pullback.fst f₁ f₂ (pt (Ψ p)) ∈ Ua
      rw [← pt_comp, e₁ p (hOD hp)]; exact hp.1.2
    · change pullback.snd f₁ f₂ (pt (Ψ p)) ∈ Ub
      rw [← pt_comp, e₂ p (hOD hp)]; exact hp.2.2
  refine hol_of_aff π hO (fun p hp => hπ p (hOD hp)) hW hmem fun s => ?_
  obtain ⟨n, a, b, rfl⟩ := hsum s
  have hval : ∀ p ∈ O, ev (Ψ p) Wo (∑ i : Fin n,
      ((pullback.fst f₁ f₂).appLE Ua Wo inf_le_left) (a i) *
      ((pullback.snd f₁ f₂).appLE Ub Wo inf_le_right) (b i)) =
      ∑ i : Fin n, ev (Ψ₁ p) Ua (a i) * ev (Ψ₂ p) Ub (b i) := fun p hp => by
    rw [ev_sum' (hmem p hp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ev_mul' (hmem p hp), ← ev_comp_appLE _ _ _ _ _ (hmem p hp), ← ev_comp_appLE _ _ _ _ _ (hmem p hp),
      e₁ p (hOD hp), e₂ p (hOD hp)]
  refine DifferentiableOn.congr ?_ hval
  refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.mul ?_ ?_
  · exact (h₁ Ua (a i)).2.mono fun p hp => hp.1
  · exact (h₂ Ub (b i)).2.mono fun p hp => hp.2
end UnitarySimilitudeShimura.HolomorphicSectionFunctions
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.AffineBasePointEvaluation
open UnitaryShimuraModels UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions
variable {W : SmallScheme₄}

theorem pt_top (P : Sp ℂ ⟶ W) : pt P ∈ (⊤ : W.Opens) := trivial

theorem ev_id {R : Type} [CommRing R] (u : R →+* ℂ) (s : Γ(Sp R, ⊤)) :
    ev (spm u) ⊤ s = u ((Scheme.ΓSpecIso (CommRingCat.of R)).hom s) := by
  have h : ⊤ ≤ (spm u) ⁻¹ᵁ (⊤ : (Sp R).Opens) := le_top
  rw [ev_eq' h]
  change evalAt (spm u) ⊤ h s = _
  have h' : ⊤ ≤ (𝟙 (Sp R)) ⁻¹ᵁ (⊤ : (Sp R).Opens) := le_top
  have e : spm u = spm u ≫ 𝟙 (Sp R) := (Category.comp_id _).symm
  have := evalAt_spm_comp u (𝟙 (Sp R)) ⊤ h' (by simpa using h) s
  simp only [Category.comp_id] at this
  rw [this]
  congr 1

theorem ev_base {R : Type} [CommRing R] (f : W ⟶ Sp R) (u : R →+* ℂ) (x : Sp ℂ ⟶ W) (hx : x ≫ f = spm u)
    {V : W.Opens} (hV : pt x ∈ V) (t : R) :
    ev x V (f.appLE ⊤ V le_top ((Scheme.ΓSpecIso (CommRingCat.of R)).inv t)) = u t := by
  rw [← ev_comp_appLE x f ⊤ V le_top hV, hx, ev_id]
  simp

def toSec {R : Type} [CommRing R] (f : W ⟶ Sp R) (V : W.Opens) : R →+* Γ(W, V) :=
  (f.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

theorem ev_toSec {R : Type} [CommRing R] (f : W ⟶ Sp R) (u : R →+* ℂ) (x : Sp ℂ ⟶ W) (hx : x ≫ f = spm u)
    {V : W.Opens} (hV : pt x ∈ V) (t : R) : ev x V (toSec f V t) = u t :=
  ev_base f u x hx hV t

def ptOf {V : W.Opens} (hV : IsAffineOpen V) (ρ : Γ(W, V) →+* ℂ) : Sp ℂ ⟶ W :=
  Spec.map (CommRingCat.ofHom ρ) ≫ hV.fromSpec

theorem ptOf_mem {V : W.Opens} (hV : IsAffineOpen V) (ρ : Γ(W, V) →+* ℂ) : pt (ptOf hV ρ) ∈ V :=
  (mem_iff _ _).1 (top_le_spec hV ρ)

theorem ev_ptOf {V : W.Opens} (hV : IsAffineOpen V) (ρ : Γ(W, V) →+* ℂ) (s : Γ(W, V)) :
    ev (ptOf hV ρ) V s = ρ s := by
  have h : ⊤ ≤ (ptOf hV ρ) ⁻¹ᵁ V := top_le_spec hV ρ
  rw [ev_eq' h]
  exact evalAt_spec hV ρ _ s

theorem eq_of_ev {V : W.Opens} (hV : IsAffineOpen V) {x y : Sp ℂ ⟶ W} (hx : pt x ∈ V) (hy : pt y ∈ V)
    (h : ∀ s, ev x V s = ev y V s) : x = y := by
  refine hom_eq hV ((mem_iff _ _).2 hx) ((mem_iff _ _).2 hy) fun s => ?_
  have := h s
  rwa [ev_eq' ((mem_iff _ _).2 hx), ev_eq' ((mem_iff _ _).2 hy)] at this

def evHom (x : Sp ℂ ⟶ W) {V : W.Opens} (h : pt x ∈ V) : Γ(W, V) →+* ℂ := evR x V ((mem_iff _ _).2 h)

theorem evHom_apply (x : Sp ℂ ⟶ W) {V : W.Opens} (h : pt x ∈ V) (s : Γ(W, V)) :
    evHom x h s = ev x V s := (ev_eq' ((mem_iff _ _).2 h) s).symm

theorem ptOf_evHom {V : W.Opens} (hV : IsAffineOpen V) (x : Sp ℂ ⟶ W) (h : pt x ∈ V) :
    ptOf hV (evHom x h) = x :=
  eq_of_ev hV (ptOf_mem _ _) h fun s => by rw [ev_ptOf, evHom_apply]

theorem eq_spm_of_values_eq {R : Type} [CommRing R] (x : Sp ℂ ⟶ Sp R) (u : R →+* ℂ)
    (h : ∀ t, ev x ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv t) = u t) : x = spm u := by
  refine eq_of_ev (isAffineOpen_top (Sp R)) (pt_top _) (pt_top _) fun s => ?_
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2 s
  rw [h, ev_id]
  simp

theorem over_of_ev {R : Type} [CommRing R] (f : W ⟶ Sp R) (u : R →+* ℂ) (x : Sp ℂ ⟶ W) {V : W.Opens}
    (hV : pt x ∈ V) (h : ∀ t, ev x V (toSec f V t) = u t) : x ≫ f = spm u := by
  refine eq_spm_of_values_eq _ _ fun t => ?_
  rw [← h t, ev_comp_appLE x f ⊤ V le_top hV]
  rfl
end UnitarySimilitudeShimura.AffineBasePointEvaluation
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.DualNumberTangentPoints
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions
variable {g : ℕ} {A : SmallScheme₄} {f : A ⟶ Sp ℂ} {L : RelativeGroupLaw ℂ f} {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}
  (C : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))

def mapL (Λ : Submodule ℤ (Fin g → ℂ)) : Submodule ℤ (Fin g → ℂ) :=
  Λ.map ((C : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)).restrictScalars ℤ)

def inducedQuotientEquiv (Λ : Submodule ℤ (Fin g → ℂ)) : ((Fin g → ℂ) ⧸ Λ.toAddSubgroup) ≃+ ((Fin g → ℂ) ⧸ (mapL C Λ).toAddSubgroup) :=
  QuotientAddGroup.congr _ _ C.toLinearEquiv.toAddEquiv (by
    ext x
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, mapL, Submodule.mem_map]
    rfl)

@[simp] theorem qE_apply_mk (v : Fin g → ℂ) : inducedQuotientEquiv C Λ (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) =
    ((C v : Fin g → ℂ) : (Fin g → ℂ) ⧸ (mapL C Λ).toAddSubgroup) := rfl

theorem qE_symm_apply_mk (v : Fin g → ℂ) : (inducedQuotientEquiv C Λ).symm (v : (Fin g → ℂ) ⧸ (mapL C Λ).toAddSubgroup) =
    ((C.symm v : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by
  rw [AddEquiv.symm_apply_eq, qE_apply_mk, C.apply_symm_apply]

def transportedUniformisation (e : SchemeHomOver (𝟙 (Sp ℂ)) f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) :
    SchemeHomOver (𝟙 (Sp ℂ)) f ≃ ((Fin g → ℂ) ⧸ (mapL C Λ).toAddSubgroup) :=
  e.trans (inducedQuotientEquiv C Λ).toEquiv

theorem transportedUniformisation_symm (v : Fin g → ℂ) : (transportedUniformisation C e).symm (v : (Fin g → ℂ) ⧸ (mapL C Λ).toAddSubgroup) =
    e.symm ((C.symm v : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := by
  change e.symm ((inducedQuotientEquiv C Λ).symm _) = _
  rw [qE_symm_apply_mk]

theorem unif_map (H : UnitarySimilitudeShimura.Unif f L g Λ e) : UnitarySimilitudeShimura.Unif f L g (mapL C Λ) (transportedUniformisation C e) where
  comm := H.comm
  ab := H.ab
  dim := H.dim
  lat := by
    obtain ⟨b₀, hb⟩ := H.lat
    refine ⟨b₀.map (C.toLinearEquiv.restrictScalars ℝ), ?_⟩
    rw [mapL, hb, Submodule.map_span]
    congr 1
    ext x
    simp [Set.mem_image, Set.mem_range]
  add := fun P Q => by
    change (inducedQuotientEquiv C Λ) (e _) = (inducedQuotientEquiv C Λ) (e P) + (inducedQuotientEquiv C Λ) (e Q)
    rw [H.add, map_add]
  an := fun U φ => by
    obtain ⟨h1, F, hF, hv⟩ := H.an U φ
    simp only [transportedUniformisation_symm]
    refine ⟨h1.preimage C.symm.continuous, F ∘ C.symm, ?_, fun v h => hv _ h⟩
    exact hF.comp C.symm.differentiable.differentiableOn fun _ h => h
  cov := fun v₀ => by
    obtain ⟨U, t, ε, D, F, hε, h1, h2, h3⟩ := H.cov (C.symm v₀)
    have hc : ∀ᶠ v in 𝓝 v₀, C.symm v ∈ ball (C.symm v₀) ε :=
      C.symm.continuous.continuousAt.eventually (ball_mem_nhds _ hε)
    obtain ⟨ε', hε', hb⟩ := Metric.eventually_nhds_iff_ball.1 hc
    refine ⟨U, t, ε', C.symm.trans D, F ∘ C.symm, hε', fun v hv => ?_, fun v h hv => ?_, ?_⟩
    · rw [transportedUniformisation_symm]; exact h1 _ (hb v hv)
    · simp only [transportedUniformisation_symm] at h ⊢
      exact h2 _ h (hb v hv)
    · exact h3.comp v₀ C.symm.hasFDerivAt
end UnitarySimilitudeShimura.DualNumberTangentPoints
end
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.RingValuedSectionValues
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation
variable {g : ℕ} {X : AbS ℂ g} {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

def Tan (e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) (x : Sp (DualNumber ℂ) ⟶ X.A)
    (w : Fin g → ℂ) : Prop :=
  ∀ (U : X.A.Opens) (s : Γ(X.A, U)) (h : ⊤ ≤ x ⁻¹ᵁ U), (evalAt x U h s).snd = fderiv ℂ (UniformisedSectionFunction e U s) 0 w

theorem snd_mul' (a b : DualNumber ℂ) : (a * b).snd = a.fst * b.snd + b.fst * a.snd := by
  simp [TrivSqZeroExt.snd_mul, mul_comm]

theorem top_of_top {U : X.A.Opens} {x : Sp (DualNumber ℂ) ⟶ X.A} {o : Sp ℂ ⟶ X.A} (hx : spm dualNumberReductionRingHom ≫ x = o)
    (h : ⊤ ≤ x ⁻¹ᵁ U) : ⊤ ≤ o ⁻¹ᵁ U := by
  subst hx
  intro p _
  have : (spm dualNumberReductionRingHom ≫ x) p = x ((spm dualNumberReductionRingHom) p) := Scheme.Hom.comp_apply ..
  change (spm dualNumberReductionRingHom ≫ x) p ∈ U
  rw [this]
  exact h (Set.mem_univ _)

theorem tan_loc (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {x : Sp (DualNumber ℂ) ⟶ X.A} (hx : spm dualNumberReductionRingHom ≫ x = E e 0)
    {U₀ : X.A.Opens} (hU : IsAffineOpen U₀) (h₀ : ⊤ ≤ (E e 0) ⁻¹ᵁ U₀) (w : Fin g → ℂ)
    (K : ∀ s, (evalAt x U₀ (top_of_red hx h₀) s).snd = fderiv ℂ (UniformisedSectionFunction e U₀ s) 0 w) : Tan e x w := by
  intro U s h
  have hU' : ⊤ ≤ (E e 0) ⁻¹ᵁ U := top_of_top hx h
  have hyU : pt (E e 0) ∈ U := (mem_iff _ _).1 hU'
  have hy0 : pt (E e 0) ∈ U₀ := (mem_iff _ _).1 h₀
  obtain ⟨a, ha, hya⟩ := hU.exists_basicOpen_le (V := U ⊓ U₀) ⟨pt (E e 0), ⟨hyU, hy0⟩⟩ hy0
  have hDU : X.A.basicOpen a ≤ U := ha.trans inf_le_left
  have hD₀ : X.A.basicOpen a ≤ U₀ := X.A.basicOpen_le a
  have hD : ⊤ ≤ (E e 0) ⁻¹ᵁ X.A.basicOpen a := (mem_iff _ _).2 hya
  have := hU.isLocalization_basicOpen a
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj a (X.A.presheaf.map (homOfLE hDU).op s)
  have idn : ∀ {T : Type} [CommRing T] (y : Sp T ⟶ X.A) (hy : ⊤ ≤ y ⁻¹ᵁ X.A.basicOpen a)
      (h1 : ⊤ ≤ y ⁻¹ᵁ U) (h2 : ⊤ ≤ y ⁻¹ᵁ U₀),
      evalAt y U h1 s * evalAt y U₀ h2 (a ^ n) = evalAt y U₀ h2 b := fun y hy h1 h2 => by
    have := congrArg (evalAt y _ hy) hb
    rw [evalAt_mul] at this
    have e1 : ∀ c : Γ(X.A, U₀), algebraMap Γ(X.A, U₀) Γ(X.A, X.A.basicOpen a) c =
      X.A.presheaf.map (homOfLE hD₀).op c := fun _ => rfl
    rw [← map_pow, e1, e1, evalAt_res y hDU hy h1, evalAt_res y hD₀ hy h2, evalAt_res y hD₀ hy h2] at this
    exact this
  have hx0 := top_of_red hx h₀
  have i1 := idn x (top_of_red hx hD) h hx0
  have hf : UniformisedSectionFunction e U s * UniformisedSectionFunction e U₀ (a ^ n) =ᶠ[𝓝 0] UniformisedSectionFunction e U₀ b := by
    filter_upwards [nhds_dom H hD] with v hv
    have h1 := hv.trans (Scheme.Hom.preimage_mono _ hDU)
    have h2 := hv.trans (Scheme.Hom.preimage_mono _ hD₀)
    rw [Pi.mul_apply, uniformisedSectionFunction_eq_evalAt h1, uniformisedSectionFunction_eq_evalAt h2, uniformisedSectionFunction_eq_evalAt h2]
    exact idn _ hv h1 h2
  have d1 := differentiableAt_uniformisedSectionFunction H s hU'
  have d2 := differentiableAt_uniformisedSectionFunction H (a ^ n) h₀
  have k1 := K b
  rw [← i1, snd_mul', ← hf.fderiv_eq, fderiv_mul d1 d2, K (a ^ n), fst_eval x hx h hU' s,
    fst_eval x hx hx0 h₀ (a ^ n)] at k1
  simp only [add_apply, smul_apply, smul_eq_mul] at k1
  have hne : UniformisedSectionFunction e U₀ (a ^ n) 0 ≠ 0 := by
    rw [uniformisedSectionFunction_eq_evalAt h₀, evalAt_pow, ← uniformisedSectionFunction_eq_evalAt h₀]
    exact pow_ne_zero _ ((mem_basicOpen hy0 a).1 hya)
  exact mul_left_cancel₀ hne (add_left_cancel k1)

theorem tan_unique (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {x : Sp (DualNumber ℂ) ⟶ X.A} (hx : spm dualNumberReductionRingHom ≫ x = E e 0)
    {w w' : Fin g → ℂ} (h : Tan e x w) (h' : Tan e x w') : w = w' := by
  obtain ⟨U, t, ε, D, F, hε, hb, hF, hD⟩ := H.cov 0
  have h0 : ⊤ ≤ (E e 0) ⁻¹ᵁ U := hb 0 (Metric.mem_ball_self hε)
  have hx0 := top_of_red hx h0
  have key : ∀ (i : Fin g) (u : Fin g → ℂ), fderiv ℂ (UniformisedSectionFunction e U (t i)) 0 u = D u i := fun i u => by
    have h1 : (fun v => F v i) =ᶠ[𝓝 0] UniformisedSectionFunction e U (t i) := by
      filter_upwards [Metric.ball_mem_nhds _ hε] with v hv
      rw [hF v (hb v hv) hv, uniformisedSectionFunction_eq_evalAt (hb v hv)]; rfl
    have h2 := ((hasFDerivAt_pi'.1 hD i).congr_of_eventuallyEq h1.symm).fderiv
    rw [h2]; rfl
  apply D.injective
  ext i
  rw [← key, ← key, ← h U (t i) hx0, ← h' U (t i) hx0]

theorem Fv_one_eventuallyEq (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U) :
    UniformisedSectionFunction e U 1 =ᶠ[𝓝 0] fun _ => 1 := by
  filter_upwards [nhds_dom H h] with v hv
  rw [uniformisedSectionFunction_eq_evalAt hv, evalAt_eq, map_one]

theorem Fv_zero_eventuallyEq (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U) :
    UniformisedSectionFunction e U 0 =ᶠ[𝓝 0] fun _ => 0 := by
  filter_upwards [nhds_dom H h] with v hv
  rw [uniformisedSectionFunction_eq_evalAt hv, evalAt_eq, map_zero]

def rho (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U) (w : Fin g → ℂ) :
    Γ(X.A, U) →+* DualNumber ℂ where
  toFun s := TrivSqZeroExt.inl (UniformisedSectionFunction e U s 0) + TrivSqZeroExt.inr (fderiv ℂ (UniformisedSectionFunction e U s) 0 w)
  map_one' := by
    rw [(Fv_one_eventuallyEq H h).fderiv_eq, (Fv_one_eventuallyEq H h).self_of_nhds]; simp
  map_zero' := by
    rw [(Fv_zero_eventuallyEq H h).fderiv_eq, (Fv_zero_eventuallyEq H h).self_of_nhds]; simp
  map_add' s t := by
    have d1 := differentiableAt_uniformisedSectionFunction H s h
    have d2 := differentiableAt_uniformisedSectionFunction H t h
    rw [(uniformisedSectionFunction_add H s t h).fderiv_eq, (uniformisedSectionFunction_add H s t h).self_of_nhds, fderiv_add d1 d2]
    ext <;> simp
  map_mul' s t := by
    have d1 := differentiableAt_uniformisedSectionFunction H s h
    have d2 := differentiableAt_uniformisedSectionFunction H t h
    rw [(Fv_mul_eventuallyEq H s t h).fderiv_eq, (Fv_mul_eventuallyEq H s t h).self_of_nhds, fderiv_mul d1 d2]
    ext <;> simp [mul_comm, add_comm]

theorem rho_apply (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) {U : X.A.Opens} (h : ⊤ ≤ (E e 0) ⁻¹ᵁ U) (w : Fin g → ℂ)
    (s : Γ(X.A, U)) : rho H h w s =
      TrivSqZeroExt.inl (UniformisedSectionFunction e U s 0) + TrivSqZeroExt.inr (fderiv ℂ (UniformisedSectionFunction e U s) 0 w) := rfl
end UnitarySimilitudeShimura.RingValuedSectionValues
end
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.RingValuedSectionValues
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation
variable {g : ℕ} {X : AbS ℂ g} {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

theorem tan_ex (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (w : Fin g → ℂ) : ∃ x : Sp (DualNumber ℂ) ⟶ X.A,
    spm dualNumberReductionRingHom ≫ x = E e 0 ∧ x ≫ X.f = spm (algebraMap ℂ (DualNumber ℂ)) ∧ Tan e x w := by
  obtain ⟨U, hU, hm, -⟩ := exists_isAffineOpen_mem_and_subset (x := pt (E e 0)) (U := ⊤) trivial
  have h₀ : ⊤ ≤ (E e 0) ⁻¹ᵁ U := (mem_iff _ _).2 hm
  let ρ := rho H h₀ w
  let x := Spec.map (CommRingCat.ofHom ρ) ≫ hU.fromSpec
  have hxU : ⊤ ≤ x ⁻¹ᵁ U := top_le_spec hU ρ
  have ev' : ∀ s, evalAt x U hxU s = ρ s := evalAt_spec hU ρ hxU
  have hred : spm dualNumberReductionRingHom ≫ x = E e 0 := by
    have h' : ⊤ ≤ (spm dualNumberReductionRingHom ≫ x) ⁻¹ᵁ U := top_of_top rfl hxU
    refine hom_eq hU h' h₀ fun s => ?_
    rw [evalAt_spm_comp dualNumberReductionRingHom x U hxU h' s, ev', ← uniformisedSectionFunction_eq_evalAt h₀]
    simp [ρ, rho_apply]
  refine ⟨x, hred, ?_, tan_loc H hred hU h₀ w fun s => ?_⟩
  · let al := spm (algebraMap ℂ (DualNumber ℂ))
    have hov : E e 0 ≫ X.f = 𝟙 _ := (e.symm _).2
    have hy : (al ≫ E e 0) ≫ X.f = al := by rw [Category.assoc, hov, Category.comp_id]
    refine Eq.trans ?_ hy
    have e' : U ≤ X.f ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top _).ge
    have hyU : ⊤ ≤ (al ≫ E e 0) ⁻¹ᵁ U := by
      intro p _
      change (al ≫ E e 0) p ∈ U
      rw [Scheme.Hom.comp_apply]
      exact h₀ (Set.mem_univ _)
    have h1 : ⊤ ≤ (x ≫ X.f) ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top _).ge
    have h2 : ⊤ ≤ ((al ≫ E e 0) ≫ X.f) ⁻¹ᵁ ⊤ := le_top.trans (Scheme.Hom.preimage_top _).ge
    refine hom_eq (isAffineOpen_top (Sp ℂ)) h1 h2 fun s => ?_
    rw [evalAt_comp x X.f e' hxU h1, evalAt_comp _ X.f e' hyU h2, ev',
      evalAt_spm_comp (algebraMap ℂ (DualNumber ℂ)) (E e 0) U h₀ hyU, ← uniformisedSectionFunction_eq_evalAt h₀]
    set t := X.f.appLE ⊤ U e' s with ht
    obtain ⟨c, hc⟩ : ∃ c : ℂ, t = cst X.f U c := ⟨(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom s, by
      simp [ht, cst]⟩
    have hF : UniformisedSectionFunction e U t =ᶠ[𝓝 0] fun _ => c := by
      filter_upwards [nhds_dom H h₀] with v hv
      rw [hc]
      exact ev_cst (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)) ((mem_iff _ _).1 hv) c
    change rho H h₀ w t = _
    rw [rho_apply, hF.fderiv_eq]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  · rw [ev' s]
    simp [ρ, rho_apply]

theorem exists_tan_tv (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) (w : Fin g → ℂ) : ∃ v, Tan e (tv d v).1 w := by
  obtain ⟨x, hr, ho, ht⟩ := tan_ex H w
  let xp : X.P (DualNumber ℂ) := ⟨x, ho⟩
  have h1 : P.map X dualNumberReductionAlgHom xp = 0 := Subtype.ext (by
    rw [Lie.map_val, zero_val H]; exact hr)
  have h2 := (d.range _ dualNumberIdeal dualNumberIdeal_mul_self xp).2
    ((Lie.map_mk_iff dualNumberReductionAlgHom (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩) _ (fun t => mem_eps) xp).2 h1)
  obtain ⟨z, hz⟩ := h2
  obtain ⟨v, rfl⟩ := tens_eps d z
  refine ⟨v, ?_⟩
  have : tv d v = xp := hz
  rw [this]; exact ht

def sndL : dualNumberIdeal →ₗ[ℂ] ℂ where
  toFun a := a.1.snd
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem sndL_e0 : sndL e0 = 1 := by
  change (DualNumber.eps : DualNumber ℂ).snd = 1
  simp

theorem eq_of_tan_tv (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) {v v' : d.V} {w : Fin g → ℂ}
    (h : Tan e (tv d v).1 w) (h' : Tan e (tv d v').1 w) : v = v' := by
  obtain ⟨U, hU, hm, -⟩ := exists_isAffineOpen_mem_and_subset (x := pt (E e 0)) (U := ⊤) trivial
  have h₀ : ⊤ ≤ (E e 0) ⁻¹ᵁ U := (mem_iff _ _).2 hm
  have r := spm_fstR_comp_tau_eq_E_zero H d (e0 ⊗ₜ v)
  have r' := spm_fstR_comp_tau_eq_E_zero H d (e0 ⊗ₜ v')
  have a := top_of_red r h₀
  have a' := top_of_red r' h₀
  have h1 : (tv d v).1 = (tv d v').1 := hom_eq hU a a' fun s => by
    apply TrivSqZeroExt.ext
    · rw [fst_eval _ r a h₀, fst_eval _ r' a' h₀]
    · rw [h U s a, h' U s a']
  have h2 := d.inj _ dualNumberIdeal dualNumberIdeal_mul_self (Subtype.ext h1)
  have h3 := congrArg (fun z => TensorProduct.lid ℂ d.V (sndL.rTensor d.V z)) h2
  simpa [sndL_e0] using h3
end UnitarySimilitudeShimura.RingValuedSectionValues
end
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.RingValuedSectionValues
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation
variable {g : ℕ} {X : AbS ℂ g} {Λ : Submodule ℤ (Fin g → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}

abbrev T2 : Type := TrivSqZeroExt ℂ (ℂ × ℂ)
def I2 : Ideal T2 := RingHom.ker (TrivSqZeroExt.fstHom ℂ ℂ (ℂ × ℂ)).toRingHom
theorem mem_I2 {a : T2} : a ∈ I2 ↔ a.fst = 0 := Iff.rfl
theorem I2_sq : I2 * I2 = ⊥ := by
  refine le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => ?_)
  have h1 := mem_I2.1 ha
  have h2 := mem_I2.1 hb
  have : a * b = 0 := by ext <;> simp [h1, h2]
  rw [this]; exact Ideal.zero_mem _
def a1 : I2 := ⟨TrivSqZeroExt.inr (1, 0), by simp [mem_I2]⟩
def a2 : I2 := ⟨TrivSqZeroExt.inr (0, 1), by simp [mem_I2]⟩
def ul (α β : ℂ) : T2 →ₐ[ℂ] DualNumber ℂ :=
  TrivSqZeroExt.map (α • LinearMap.fst ℂ ℂ ℂ + β • LinearMap.snd ℂ ℂ ℂ)
def tangentPointOfPair (d : X.Lie) (v v' : d.V) : X.P T2 := d.τ T2 I2 I2_sq (a1 ⊗ₜ v + a2 ⊗ₜ v')

theorem map_ul_zz (d : X.Lie) (v v' : d.V) (α β : ℂ) :
    P.map X (ul α β) (tangentPointOfPair d v v') = tv d (α • v + β • v') := by
  have ce : ∀ c : ℂ, ((c • e0 : dualNumberIdeal) : DualNumber ℂ) = TrivSqZeroExt.inr c := fun c => by
    change c • (DualNumber.eps : DualNumber ℂ) = _
    ext <;> simp
  have c1 : ul α β a1 = ((α • e0 : dualNumberIdeal) : DualNumber ℂ) := by
    rw [ce, a1, ul]
    change TrivSqZeroExt.map _ (TrivSqZeroExt.inr (1, 0)) = _
    rw [TrivSqZeroExt.map_inr]; simp
  have c2 : ul α β a2 = ((β • e0 : dualNumberIdeal) : DualNumber ℂ) := by
    rw [ce, a2, ul]
    change TrivSqZeroExt.map _ (TrivSqZeroExt.inr (0, 1)) = _
    rw [TrivSqZeroExt.map_inr]; simp
  have h1 := (d.τ T2 I2 I2_sq).map_add (a1 ⊗ₜ v) (a2 ⊗ₜ v')
  have h2 := (P.map X (ul α β)).map_add (d.τ T2 I2 I2_sq (a1 ⊗ₜ v)) (d.τ T2 I2 I2_sq (a2 ⊗ₜ v'))
  have h3 := (d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self).map_add ((α • e0) ⊗ₜ v) ((β • e0) ⊗ₜ v')
  have h4 : (α • e0) ⊗ₜ[ℂ] v + (β • e0) ⊗ₜ[ℂ] v' = e0 ⊗ₜ[ℂ] (α • v + β • v') := by
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
  rw [tangentPointOfPair, h1, h2, d.nat T2 (DualNumber ℂ) (ul α β) I2 dualNumberIdeal I2_sq dualNumberIdeal_mul_self a1 _ v c1,
    d.nat T2 (DualNumber ℂ) (ul α β) I2 dualNumberIdeal I2_sq dualNumberIdeal_mul_self a2 _ v' c2, ← h3, h4]

theorem isNilpotent_of_ul_eq_zero (α β : ℂ) (t : T2) (h : ul α β t = 0) : IsNilpotent t := by
  have h1 : t.fst = 0 := by simpa [ul] using congrArg TrivSqZeroExt.fst h
  refine ⟨2, ?_⟩
  ext <;> simp [pow_two, h1]

theorem ul_one_zero_surjective : Function.Surjective (ul 1 0) := fun y =>
  ⟨TrivSqZeroExt.inl y.fst + TrivSqZeroExt.inr (y.snd, 0), by ext <;> simp [ul]⟩

theorem eval_lin (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) (v v' : d.V) {U : X.A.Opens}
    (h₀ : ⊤ ≤ (E e 0) ⁻¹ᵁ U) (s : Γ(X.A, U)) :
    ∃ c : ℂ × ℂ, ∀ (α β : ℂ) (y : d.V) (hy : y = α • v + β • v') (h : ⊤ ≤ (tv d y).1 ⁻¹ᵁ U),
      (evalAt (tv d y).1 U h s).snd = α * c.1 + β * c.2 := by
  have hz : ⊤ ≤ (tangentPointOfPair d v v').1 ⁻¹ᵁ U := by
    refine top_le_of_nil (ul 1 0).toRingHom ul_one_zero_surjective (isNilpotent_of_ul_eq_zero 1 0) _ U ?_
    have : spm (ul 1 0).toRingHom ≫ (tangentPointOfPair d v v').1 = (tv d ((1 : ℂ) • v + (0 : ℂ) • v')).1 :=
      congrArg Subtype.val (map_ul_zz d v v' 1 0)
    rw [this]
    exact top_of_red (spm_fstR_comp_tau_eq_E_zero H d _) h₀
  refine ⟨(evalAt _ U hz s).snd, fun α β y hy h => ?_⟩
  subst hy
  have h1 : (tv d (α • v + β • v')).1 = spm (ul α β).toRingHom ≫ (tangentPointOfPair d v v').1 :=
    (congrArg Subtype.val (map_ul_zz d v v' α β)).symm
  have h2 : ∀ (x : Sp (DualNumber ℂ) ⟶ X.A) (hx : x = spm (ul α β).toRingHom ≫ (tangentPointOfPair d v v').1)
      (hh : ⊤ ≤ x ⁻¹ᵁ U), evalAt x U hh s = ul α β (evalAt _ U hz s) := by
    rintro _ rfl hh
    exact evalAt_spm_comp (ul α β).toRingHom _ U hz hh s
  rw [h2 _ h1 h]
  simp [ul]

theorem tan_lin (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) {v v' : d.V} {w w' : Fin g → ℂ}
    (h : Tan e (tv d v).1 w) (h' : Tan e (tv d v').1 w') (α β : ℂ) :
    Tan e (tv d (α • v + β • v')).1 (α • w + β • w') := by
  intro U s hU
  have h₀ := top_of_top (spm_fstR_comp_tau_eq_E_zero H d _) hU
  obtain ⟨c, hc⟩ := eval_lin H d v v' h₀ s
  have e1 := hc 1 0 v (by simp) (top_of_red (spm_fstR_comp_tau_eq_E_zero H d _) h₀)
  have e2 := hc 0 1 v' (by simp) (top_of_red (spm_fstR_comp_tau_eq_E_zero H d _) h₀)
  rw [hc α β _ rfl hU, map_add, map_smul, map_smul, ← h U s (top_of_red (spm_fstR_comp_tau_eq_E_zero H d _) h₀),
    ← h' U s (top_of_red (spm_fstR_comp_tau_eq_E_zero H d _) h₀), e1, e2]
  simp

def psi (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) : (Fin g → ℂ) →ₗ[ℂ] d.V where
  toFun w := (exists_tan_tv H d w).choose
  map_add' w w' := by
    have h := (exists_tan_tv H d w).choose_spec
    have h' := (exists_tan_tv H d w').choose_spec
    have := tan_lin H d h h' 1 1
    simp only [one_smul] at this
    exact eq_of_tan_tv H d (exists_tan_tv H d (w + w')).choose_spec this
  map_smul' c w := by
    have h := (exists_tan_tv H d w).choose_spec
    have := tan_lin H d h h c 0
    simp only [zero_smul, add_zero] at this
    exact eq_of_tan_tv H d (exists_tan_tv H d (c • w)).choose_spec this

theorem psi_tan (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) (w : Fin g → ℂ) : Tan e (tv d (psi H d w)).1 w :=
  (exists_tan_tv H d w).choose_spec

theorem psi_inj (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) : Function.Injective (psi H d) := fun w w' h =>
  tan_unique H (spm_fstR_comp_tau_eq_E_zero H d _) (psi_tan H d w) (h ▸ psi_tan H d w')

theorem finrank_V (d : X.Lie) : Module.finrank ℂ d.V = g := by
  have := (lieEx_holds ℂ g X).2 d (IsLocalRing.closedPoint ℂ)
  rwa [Module.rankAtStalk_eq_finrank_of_free] at this

theorem isLieDifferentialOfUniformization_ex (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (d : X.Lie) : ∃ ℓ, IsLieDifferentialOfUniformization d Λ e ℓ := by
  let p := LinearMap.linearEquivOfInjective (psi H d) (psi_inj H d) (by rw [finrank_V]; simp)
  refine ⟨p.symm, fun U φ F v h hF => ?_⟩
  have h₀ := top_of_top (spm_fstR_comp_tau_eq_E_zero H d _) h
  have h1 : psi H d (p.symm v) = v := p.apply_symm_apply v
  have h2 := psi_tan H d (p.symm v)
  rw [h1] at h2
  rw [h2 U φ h, (eventuallyEq_uniformisedSectionFunction H h₀ hF).fderiv_eq]
end UnitarySimilitudeShimura.RingValuedSectionValues
end
end
section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology CerednikDrinfeld.QM
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.RingValuedSectionValues
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation
variable {g g' : ℕ} {X : AbS ℂ g} {Y : AbS ℂ g'} {Λ : Submodule ℤ (Fin g → ℂ)} {Λ' : Submodule ℤ (Fin g' → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)}
  {e' : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)}

theorem exists_T (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (H' : UnitarySimilitudeShimura.Unif Y.f Y.L g' Λ' e') (φ : Hom X Y) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ), ∀ v, E e v ≫ Hom.m φ = E e' (T v) := by
  have : IsProper Y.f := H'.ab.proper
  have hS := AlgebraicGeometry.exists_finset_forall_pointEquiv_eq_coe_mem_ball_of_differentiableOn_appLE_of_isSeparated
    Λ' e' H'.lat H'.an
  obtain ⟨T, ⟨-, hT⟩, -⟩ := GoodReductionJacobian.RelativeGroupLaw.existsUnique_linearMap_forall_pointEquiv_mapPt_eq_of_differentiableOn_appLE
    X.L Y.L Λ Λ' e e' H'.lat H.add H'.add H.an H'.an H'.cov hS (Hom.m φ) (Hom.over φ)
    (fun P Q => Subtype.ext (congrArg Subtype.val (φ.2 (𝟙 _) P Q)))
  refine ⟨T, fun v => ?_⟩
  have h1 := hT (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)) v (by simp)
  have h2 := congrArg Subtype.val (e'.eq_symm_apply.2 h1)
  exact h2

theorem tan_of_isLieDifferentialOfUniformization {d : X.Lie} {ℓ} (hl : IsLieDifferentialOfUniformization d Λ e ℓ) (v : d.V) :
    Tan e (tv d v).1 (ℓ v) := fun U s h => hl U s (UniformisedSectionFunction e U s) v h fun _ hw => uniformisedSectionFunction_eq_evalAt hw

theorem uniformization_comp_hom (H : UnitarySimilitudeShimura.Unif X.f X.L g Λ e) (H' : UnitarySimilitudeShimura.Unif Y.f Y.L g' Λ' e') {d : X.Lie} {d' : Y.Lie}
    {ℓ ℓ'} (φ : Hom X Y) (D : d.V →ₗ[ℂ] d'.V) (hl : IsLieDifferentialOfUniformization d Λ e ℓ) (hl' : IsLieDifferentialOfUniformization d' Λ' e' ℓ')
    (hD : Lie.IsDifferentialOf d d' φ D) (v : d.V) :
    (e.symm ((ℓ v : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ≫ Hom.m φ =
      (e'.symm ((ℓ' (D v) : Fin g' → ℂ) : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1 := by
  obtain ⟨T, hT⟩ := exists_T H H' φ
  have hx : (tv d' (D v)).1 = (tv d v).1 ≫ Hom.m φ :=
    (congrArg Subtype.val (hD (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self e0 v)).symm
  have ht : Tan e' (tv d' (D v)).1 (T (ℓ v)) := by
    intro U s h
    have h₀ : ⊤ ≤ (E e' 0) ⁻¹ᵁ U := top_of_top (spm_fstR_comp_tau_eq_E_zero H' d' _) h
    have hF : UniformisedSectionFunction e (Hom.m φ ⁻¹ᵁ U) (Hom.m φ |>.app U s) = UniformisedSectionFunction e' U s ∘ T := by
      funext w
      rw [Function.comp_apply, UniformisedSectionFunction, UniformisedSectionFunction, ← hT, ev_comp]
    have hV : ⊤ ≤ (tv d v).1 ⁻¹ᵁ (Hom.m φ ⁻¹ᵁ U) := by
      rw [hx] at h
      intro p hp
      have := h hp
      change ((tv d v).1 ≫ Hom.m φ) p ∈ U at this
      rw [Scheme.Hom.comp_apply] at this
      exact this
    have h1 := tan_of_isLieDifferentialOfUniformization hl v _ (Hom.m φ |>.app U s) hV
    have h2 : ∀ (x : Sp (DualNumber ℂ) ⟶ Y.A) (hx' : x = (tv d v).1 ≫ Hom.m φ) (hh : ⊤ ≤ x ⁻¹ᵁ U),
        evalAt x U hh s = evalAt (tv d v).1 _ hV (Hom.m φ |>.app U s) := by
      rintro _ rfl hh
      rw [evalAt_comp _ _ le_rfl hV hh s, Scheme.Hom.appLE_eq_app]
    rw [h2 _ hx h, h1, hF]
    have hd : DifferentiableAt ℂ (UniformisedSectionFunction e' U s) (T.toContinuousLinearMap 0) := by
      rw [map_zero]; exact differentiableAt_uniformisedSectionFunction H' s h₀
    have hc := fderiv_comp (𝕜 := ℂ) 0 hd T.toContinuousLinearMap.differentiableAt
    have hT0 : (T.toContinuousLinearMap 0 : Fin g' → ℂ) = 0 := map_zero _
    change fderiv ℂ (UniformisedSectionFunction e' U s ∘ T.toContinuousLinearMap) 0 (ℓ v) = _
    rw [hc, ContinuousLinearMap.fderiv, hT0]
    rfl
  have h1 := tan_unique H' (spm_fstR_comp_tau_eq_E_zero H' d' _) ht (tan_of_isLieDifferentialOfUniformization hl' (D v))
  rw [← h1]
  exact hT _
end UnitarySimilitudeShimura.RingValuedSectionValues
namespace UnitarySimilitudeShimura
theorem un0 : UnitaryShimuraModels.DifferentialInducesHom :=
  ⟨fun _ _ d _ _ H => RingValuedSectionValues.isLieDifferentialOfUniformization_ex H d,
    fun _ _ _ _ _ _ _ _ _ _ _ _ φ D H H' hl hl' hD v => RingValuedSectionValues.uniformization_comp_hom H H' φ D hl hl' hD v⟩
end UnitarySimilitudeShimura
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.DualNumberTangentPoints
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions
variable {g : ℕ}

theorem evalAt_congr {W : SmallScheme₄} {x y : Sp ℂ ⟶ W} (h : x = y) {U : W.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (hy : ⊤ ≤ y ⁻¹ᵁ U) (s : Γ(W, U)) : evalAt x U hx s = evalAt y U hy s := by subst h; rfl

theorem isLieDifferentialOfUniformization_map {X : AbS ℂ g} {d : X.Lie} {Λ : Submodule ℤ (Fin g → ℂ)}
    {e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)} {ℓ : d.V ≃ₗ[ℂ] (Fin g → ℂ)}
    (C : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)) (hl : IsLieDifferentialOfUniformization d Λ e ℓ) :
    IsLieDifferentialOfUniformization d (mapL C Λ) (transportedUniformisation C e) (ℓ.trans C.toLinearEquiv) := fun U φ F v h hF => by
  have h1 : ∀ w, (transportedUniformisation C e).symm ((C w : Fin g → ℂ) : (Fin g → ℂ) ⧸ (mapL C Λ).toAddSubgroup) =
      e.symm (w : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) := fun w => by
    rw [transportedUniformisation_symm, C.symm_apply_apply]
  have := hl U φ (F ∘ C) v h fun w hw => by
    have hw' : ⊤ ≤ ((transportedUniformisation C e).symm ((C w : Fin g → ℂ) : (Fin g → ℂ) ⧸ (mapL C Λ).toAddSubgroup)).1 ⁻¹ᵁ U := by
      rw [h1]; exact hw
    change F (C w) = _
    rw [hF (C w) hw']
    exact evalAt_congr (by rw [h1]) _ _ _
  rw [this, C.comp_right_fderiv]
  simp

structure FibreFrameUniformisation {T : Type} [CommRing T] (X : AbS T g) (d : X.Lie) (b : Module.Basis (Fin g) T d.V)
    (σ : T →+* ℂ) : Type 1 where
  Y : AbS ℂ g
  gA : Y.A ⟶ X.A
  H : IsBC σ X Y gA
  d' : Y.Lie
  b' : Module.Basis (Fin g) ℂ d'.V
  hT : ∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ).toAlgebra
    (d'.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (e0 ⊗ₜ b' j)).1 ≫ gA = (d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (e0 ⊗ₜ b j)).1
  Λ : Submodule ℤ (Fin g → ℂ)
  e : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)
  hU : UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e
  ℓ : d'.V ≃ₗ[ℂ] (Fin g → ℂ)
  hl : IsLieDifferentialOfUniformization d' Λ e ℓ
  hb : ∀ j, ℓ (b' j) = Pi.single j 1

theorem unif_ex (Y : AbS ℂ g) : ∃ (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)), UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e := by
  obtain ⟨Λ, e, h1, h2, h3, h4⟩ :=
    AbelianSchemePropertyBundle.exists_submodule_pointEquiv_quotient_differentiableOn_appLE Y.L Y.comm
      Y.bundle Y.dim
  exact ⟨Λ, e, ⟨Y.comm, Y.bundle, Y.dim, h1, h2, h3, h4⟩⟩

variable {T : Type} [CommRing T] {X : AbS T g} {d : X.Lie} {b : Module.Basis (Fin g) T d.V} {σ : T →+* ℂ}

theorem uni_of (Y : AbS ℂ g) (d' : Y.Lie) (b' : Module.Basis (Fin g) ℂ d'.V) :
    ∃ (Λ : Submodule ℤ (Fin g → ℂ)) (e : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup))
      (ℓ : d'.V ≃ₗ[ℂ] (Fin g → ℂ)), UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e ∧ IsLieDifferentialOfUniformization d' Λ e ℓ ∧
        ∀ j, ℓ (b' j) = Pi.single j 1 := by
  obtain ⟨Λ₀, e₀, H₀⟩ := unif_ex Y
  obtain ⟨ℓ₀, hl₀⟩ := un0.1 g Y d' Λ₀ e₀ H₀
  let ℬ : Module.Basis (Fin g) ℂ (Fin g → ℂ) := b'.map ℓ₀
  let C : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ) := ℬ.equivFun.toContinuousLinearEquiv
  refine ⟨mapL C Λ₀, transportedUniformisation C e₀, ℓ₀.trans C.toLinearEquiv, unif_map C H₀, isLieDifferentialOfUniformization_map C hl₀, fun j => ?_⟩
  have : C (ℓ₀ (b' j)) = ℬ.equivFun (ℬ j) := by simp [ℬ, C]
  change C (ℓ₀ (b' j)) = _
  rw [this]
  ext i
  simp [Module.Basis.equivFun_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem fd_ex (bc : AbelianSchemeBaseChangeExists) (σ : T →+* ℂ) : Nonempty (FibreFrameUniformisation X d b σ) := by
  obtain ⟨Y, gA, H⟩ := bc T ℂ σ g X
  letI : Algebra T ℂ := σ.toAlgebra
  obtain ⟨d'⟩ := (lieEx_holds ℂ g Y).1
  obtain ⟨E, hE⟩ := lieBC_holds T ℂ g X Y gA H d d'
  let b₁ : Module.Basis (Fin g) ℂ d'.V := (Algebra.TensorProduct.basis ℂ b).map E
  have hb₁ : ∀ j, b₁ j = E (1 ⊗ₜ b j) := fun j => by simp [b₁]
  letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ).toAlgebra
  have tw := IsScalarTower.of_algebraMap_eq' (R := T) (S := ℂ) (A := DualNumber ℂ) rfl
  obtain ⟨Λ, e, ℓ, h1, h2, h3⟩ := uni_of Y d' b₁
  exact ⟨⟨Y, gA, H, d', b₁, fun j => by
    rw [hb₁]
    exact @hE (DualNumber ℂ) _ _ _ tw dualNumberIdeal dualNumberIdeal_mul_self e0 (b j), Λ, e, h1, ℓ, h2, h3⟩⟩
end UnitarySimilitudeShimura.DualNumberTangentPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.DualNumberTangentPoints
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions
variable {g : ℕ} {T : Type} [CommRing T] {X : AbS T g} {σ : T →+* ℂ}
  {Y₁ Y₂ : AbS ℂ g} {g₁ : Y₁.A ⟶ X.A} {g₂ : Y₂.A ⟶ X.A}

theorem mul_congr' {W : SmallScheme₄} {t : W ⟶ Sp T} (a a' b b' : X.Pt t) (ha : a.1 = a'.1) (hb : b.1 = b'.1) :
    (X.L.mul t a b).1 = (X.L.mul t a' b').1 := by
  have h1 : a = a' := Subtype.ext ha
  have h2 : b = b' := Subtype.ext hb
  rw [h1, h2]

def cmp (H₁ : IsBC σ X Y₁ g₁) (H₂ : IsBC σ X Y₂ g₂) : Hom Y₂ Y₁ :=
  ⟨⟨H₁.pb.lift g₂ Y₂.f H₂.pb.w, H₁.pb.lift_snd _ _ _⟩, fun {W} t x y => by
    let φ₀ : Y₁.Pt Y₂.f := ⟨H₁.pb.lift g₂ Y₂.f H₂.pb.w, H₁.pb.lift_snd _ _ _⟩
    have hφ : φ₀.1 ≫ g₁ = g₂ := H₁.pb.lift_fst _ _ _
    change Pt.res Y₁ (x + y).1 (x + y).2 φ₀ = Pt.res Y₁ x.1 x.2 φ₀ + Pt.res Y₁ y.1 y.2 φ₀
    apply Subtype.ext
    refine H₁.pb.hom_ext ?_ ((Pt.res Y₁ (x + y).1 (x + y).2 φ₀).2.trans
      (Pt.res Y₁ x.1 x.2 φ₀ + Pt.res Y₁ y.1 y.2 φ₀).2.symm)
    have L1 : (Pt.res Y₁ (x + y).1 (x + y).2 φ₀).1 ≫ g₁ = (x + y).1 ≫ g₂ := by
      rw [Pt.res_val, Category.assoc, hφ]
    refine L1.trans ?_
    rw [H₂.add t x y, H₁.add t (Pt.res Y₁ x.1 x.2 φ₀) (Pt.res Y₁ y.1 y.2 φ₀)]
    refine mul_congr' _ _ _ _ ?_ ?_
    · change x.1 ≫ g₂ = (x.1 ≫ φ₀.1) ≫ g₁
      rw [Category.assoc, hφ]
    · change y.1 ≫ g₂ = (y.1 ≫ φ₀.1) ≫ g₁
      rw [Category.assoc, hφ]⟩

theorem cmp_w (H₁ : IsBC σ X Y₁ g₁) (H₂ : IsBC σ X Y₂ g₂) : Hom.m (cmp H₁ H₂) ≫ g₁ = g₂ :=
  H₁.pb.lift_fst _ _ _

theorem mem_iff_E {Y : AbS ℂ g} {Λ : Submodule ℤ (Fin g → ℂ)}
    {e : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)} (w : Fin g → ℂ) :
    w ∈ Λ ↔ E e w = E e 0 := by
  constructor
  · intro h
    have : ((w : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) = ((0 : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup) :=
      (QuotientAddGroup.eq_zero_iff w).2 h
    simp only [E, this]
  · intro h
    have h1 := e.symm.injective (Subtype.ext h)
    exact (QuotientAddGroup.eq_zero_iff w).1 h1

theorem compare {H₁ : IsBC σ X Y₁ g₁} {H₂ : IsBC σ X Y₂ g₂} {d₁ : Y₁.Lie} {d₂ : Y₂.Lie}
    {b₁ : Module.Basis (Fin g) ℂ d₁.V} {b₂ : Module.Basis (Fin g) ℂ d₂.V}
    (hT : ∀ j, (tv d₂ (b₂ j)).1 ≫ g₂ = (tv d₁ (b₁ j)).1 ≫ g₁)
    {Λ₁ Λ₂ : Submodule ℤ (Fin g → ℂ)} {e₁ : SchemeHomOver (𝟙 (Sp ℂ)) Y₁.f ≃ ((Fin g → ℂ) ⧸ Λ₁.toAddSubgroup)}
    {e₂ : SchemeHomOver (𝟙 (Sp ℂ)) Y₂.f ≃ ((Fin g → ℂ) ⧸ Λ₂.toAddSubgroup)}
    {ℓ₁ : d₁.V ≃ₗ[ℂ] (Fin g → ℂ)} {ℓ₂ : d₂.V ≃ₗ[ℂ] (Fin g → ℂ)}
    (U₁ : UnitarySimilitudeShimura.Unif Y₁.f Y₁.L g Λ₁ e₁) (U₂ : UnitarySimilitudeShimura.Unif Y₂.f Y₂.L g Λ₂ e₂)
    (l₁ : IsLieDifferentialOfUniformization d₁ Λ₁ e₁ ℓ₁) (l₂ : IsLieDifferentialOfUniformization d₂ Λ₂ e₂ ℓ₂)
    (s₁ : ∀ j, ℓ₁ (b₁ j) = Pi.single j 1) (s₂ : ∀ j, ℓ₂ (b₂ j) = Pi.single j 1) :
    (∀ w, E e₂ w ≫ g₂ = E e₁ w ≫ g₁) ∧ Λ₂ = Λ₁ := by
  let φ := cmp H₁ H₂
  obtain ⟨D, hD, -⟩ := lieD_holds ℂ g g Y₂ Y₁ d₂ d₁ φ
  have hDb : ∀ j, D (b₂ j) = b₁ j := fun j => by
    have h1 : tv d₁ (D (b₂ j)) = tv d₁ (b₁ j) := by
      have h2 : Hom.app φ _ (tv d₂ (b₂ j)) = tv d₁ (D (b₂ j)) := hD _ _ _ _ (b₂ j)
      rw [← h2]
      apply Subtype.ext
      refine H₁.pb.hom_ext ?_ ((Hom.app φ _ (tv d₂ (b₂ j))).2.trans (tv d₁ (b₁ j)).2.symm)
      rw [Hom.app_val, Category.assoc, cmp_w]
      exact hT j
    have a1 := tan_of_isLieDifferentialOfUniformization l₁ (D (b₂ j))
    have a2 := tan_of_isLieDifferentialOfUniformization l₁ (b₁ j)
    rw [h1] at a1
    exact ℓ₁.injective (tan_unique U₁ (spm_fstR_comp_tau_eq_E_zero U₁ d₁ _) a1 a2)
  have hl : ∀ v, ℓ₁ (D v) = ℓ₂ v := fun v => by
    have : (ℓ₁.toLinearMap ∘ₗ D) = ℓ₂.toLinearMap := b₂.ext fun j => by
      simp [hDb, s₁, s₂]
    exact LinearMap.congr_fun this v
  have key : ∀ w, E e₂ w ≫ g₂ = E e₁ w ≫ g₁ := fun w => by
    have h := un0.2 g g Y₂ Y₁ d₂ d₁ Λ₂ e₂ Λ₁ e₁ ℓ₂ ℓ₁ φ D U₂ U₁ l₂ l₁ hD (ℓ₂.symm w)
    rw [hl, ℓ₂.apply_symm_apply] at h
    change E e₂ w ≫ Hom.m φ = E e₁ w at h
    rw [← h, Category.assoc, cmp_w]
  refine ⟨key, ?_⟩
  ext w
  rw [mem_iff_E (e := e₂), mem_iff_E (e := e₁)]
  constructor
  · intro h
    refine H₁.pb.hom_ext ?_ ((e₁.symm _).2.trans (e₁.symm _).2.symm)
    change E e₁ w ≫ g₁ = E e₁ 0 ≫ g₁
    rw [← key, ← key, h]
  · intro h
    refine H₂.pb.hom_ext ?_ ((e₂.symm _).2.trans (e₂.symm _).2.symm)
    change E e₂ w ≫ g₂ = E e₂ 0 ≫ g₂
    rw [key, key, h]
end UnitarySimilitudeShimura.DualNumberTangentPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.DualNumberTangentPoints
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions
variable {g : ℕ} {T : Type} [CommRing T] {X : AbS T g} {d : X.Lie} {b : Module.Basis (Fin g) T d.V}
  {σ : T →+* ℂ}

def tanPt (σ : T →+* ℂ) (d : X.Lie) (b : Module.Basis (Fin g) T d.V) (j : Fin g) : Sp (DualNumber ℂ) ⟶ X.A :=
  letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp σ).toAlgebra
  (d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (e0 ⊗ₜ b j)).1

theorem unif_hol {Y : AbS ℂ g} {Λ : Submodule ℤ (Fin g → ℂ)}
    {e : SchemeHomOver (𝟙 (Sp ℂ)) Y.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)} (H : UnitarySimilitudeShimura.Unif Y.f Y.L g Λ e) :
    IsHol Set.univ (E e) := fun U φ => by
  obtain ⟨h1, F, hF, hv⟩ := H.an U φ
  have e1 : {p | p ∈ Set.univ ∧ pt (E e p) ∈ U} =
      {v : Fin g → ℂ | ⊤ ≤ (e.symm (v : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U} := by
    ext p
    simp only [Set.mem_univ, true_and, Set.mem_setOf_eq]
    exact (mem_iff _ _).symm
  rw [e1]
  refine ⟨h1, hF.congr fun v h => ?_⟩
  rw [hv v h]
  exact ev_eq' h φ

namespace FibreFrameUniformisation
variable (D : FibreFrameUniformisation X d b σ)

def ex (w : Fin g → ℂ) : Sp ℂ ⟶ X.A := E D.e w ≫ D.gA

theorem ex_over (w : Fin g → ℂ) : D.ex w ≫ X.f = spm σ := by
  have h : E D.e w ≫ D.Y.f = 𝟙 _ := (D.e.symm (w : (Fin g → ℂ) ⧸ D.Λ.toAddSubgroup)).2
  rw [ex, Category.assoc, D.H.pb.w, ← Category.assoc, h, Category.id_comp]

theorem E_ext {x y : Sp ℂ ⟶ D.Y.A} (hx : x ≫ D.Y.f = 𝟙 _) (hy : y ≫ D.Y.f = 𝟙 _) (h : x ≫ D.gA = y ≫ D.gA) :
    x = y := D.H.pb.hom_ext h (hx.trans hy.symm)

def exP (w : Fin g → ℂ) : X.Pt (spm σ) := ⟨D.ex w, D.ex_over w⟩

theorem exP_add (w w' : Fin g → ℂ) : D.exP (w + w') = D.exP w + D.exP w' := by
  let P := D.e.symm (w : (Fin g → ℂ) ⧸ D.Λ.toAddSubgroup)
  let Q := D.e.symm (w' : (Fin g → ℂ) ⧸ D.Λ.toAddSubgroup)
  have h1 : D.e.symm ((w + w' : Fin g → ℂ) : (Fin g → ℂ) ⧸ D.Λ.toAddSubgroup) =
      D.Y.L.mul (𝟙 (Sp ℂ)) P Q := by
    rw [Equiv.symm_apply_eq, D.hU.add, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  apply Subtype.ext
  change (D.e.symm ((w + w' : Fin g → ℂ) : (Fin g → ℂ) ⧸ D.Λ.toAddSubgroup)).1 ≫ D.gA = _
  rw [h1]
  refine (D.H.add (𝟙 (Sp ℂ)) P Q).trans ?_
  exact Lie.mul_congr (Category.id_comp _) _ _ _ _ _ _

def exH : (Fin g → ℂ) →+ X.Pt (spm σ) := AddMonoidHom.mk' D.exP D.exP_add

@[simp] theorem exH_val (w : Fin g → ℂ) : (D.exH w).1 = D.ex w := rfl

theorem ex_zero : D.ex 0 = (0 : X.Pt (spm σ)).1 := by
  have : D.exH 0 = 0 := map_zero _
  exact congrArg Subtype.val this

theorem exH_eq_zero (w : Fin g → ℂ) : D.exH w = 0 ↔ w ∈ D.Λ := by
  rw [mem_iff_E (e := D.e)]
  constructor
  · intro h
    have h1 : D.ex w = D.ex 0 := by rw [ex_zero, ← h]; rfl
    exact D.E_ext (D.e.symm _).2 (D.e.symm _).2 h1
  · intro h
    have : D.ex w = D.ex 0 := congrArg (· ≫ D.gA) h
    apply Subtype.ext
    rw [exH_val, this, ex_zero]

theorem ex_hol : IsHol Set.univ D.ex := (unif_hol D.hU).comp D.gA

theorem tan_red (j : Fin g) : spm dualNumberReductionRingHom ≫ tanPt σ d b j = D.ex 0 := by
  have h : tanPt σ d b j = (tv D.d' (D.b' j)).1 ≫ D.gA := (D.hT j).symm
  rw [h, ← Category.assoc, spm_fstR_comp_tau_eq_E_zero D.hU D.d' (e0 ⊗ₜ D.b' j)]
  rfl

theorem ex_der {U : X.A.Opens} (s : Γ(X.A, U)) (h0 : pt (D.ex 0) ∈ U) (j : Fin g)
    (h : ⊤ ≤ (tanPt σ d b j) ⁻¹ᵁ U) :
    DifferentiableAt ℂ (fun w => ev (D.ex w) U s) 0 ∧
    fderiv ℂ (fun w => ev (D.ex w) U s) 0 (Pi.single j 1) = (evalAt _ U h s).snd := by
  have e1 : (fun w => ev (D.ex w) U s) = UniformisedSectionFunction D.e (D.gA ⁻¹ᵁ U) (D.gA.app U s) := by
    funext w
    rw [ex, ev_comp]
    rfl
  have h0' : ⊤ ≤ (E D.e 0) ⁻¹ᵁ (D.gA ⁻¹ᵁ U) := by
    have : pt (E D.e 0) ∈ D.gA ⁻¹ᵁ U := by
      change D.gA (pt (E D.e 0)) ∈ U
      rw [← pt_comp]; exact h0
    exact (mem_iff _ _).2 this
  rw [e1]
  refine ⟨differentiableAt_uniformisedSectionFunction D.hU _ h0', ?_⟩
  have ht : Tan D.e (tv D.d' (D.b' j)).1 (D.ℓ (D.b' j)) := tan_of_isLieDifferentialOfUniformization D.hl (D.b' j)
  have hr : spm dualNumberReductionRingHom ≫ (tv D.d' (D.b' j)).1 = E D.e 0 := spm_fstR_comp_tau_eq_E_zero D.hU D.d' (e0 ⊗ₜ D.b' j)
  have h' : ⊤ ≤ (tv D.d' (D.b' j)).1 ⁻¹ᵁ (D.gA ⁻¹ᵁ U) := top_of_red hr h0'
  have h3 := ht (D.gA ⁻¹ᵁ U) (D.gA.app U s) h'
  rw [D.hb j] at h3
  rw [← h3]
  have h4 : tanPt σ d b j = (tv D.d' (D.b' j)).1 ≫ D.gA := (D.hT j).symm
  have h5 : ∀ (x : Sp (DualNumber ℂ) ⟶ X.A) (hx : x = (tv D.d' (D.b' j)).1 ≫ D.gA) (hh : ⊤ ≤ x ⁻¹ᵁ U),
      evalAt x U hh s = evalAt (tv D.d' (D.b' j)).1 (D.gA ⁻¹ᵁ U) h' (D.gA.app U s) := fun x hx hh => by
    subst hx
    have h6 := evalAt_comp _ D.gA le_rfl h' hh s
    rw [Scheme.Hom.appLE_eq_app] at h6
    exact h6
  rw [h5 _ h4 h]
end FibreFrameUniformisation
end UnitarySimilitudeShimura.DualNumberTangentPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.DualNumberTangentPoints
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions
variable {g : ℕ} {T : Type} [CommRing T] {X : AbS T g} {d : X.Lie} {b : Module.Basis (Fin g) T d.V}
  {σ : T →+* ℂ}
abbrev dualNumberInclusion : ℂ →+* DualNumber ℂ := algebraMap ℂ (DualNumber ℂ)

theorem red_inl {W : SmallScheme₄} (o : Sp ℂ ⟶ W) : spm dualNumberReductionRingHom ≫ (spm dualNumberInclusion ≫ o) = o := by
  have hf' : dualNumberReductionRingHom.comp dualNumberInclusion = RingHom.id ℂ := by ext; simp
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf', CommRingCat.ofHom_id, Spec.map_id,
    Category.id_comp]

theorem top_red {W : SmallScheme₄} {V : W.Opens} {x : Sp (DualNumber ℂ) ⟶ W} {o : Sp ℂ ⟶ W} (hx : spm dualNumberReductionRingHom ≫ x = o)
    (h : ⊤ ≤ o ⁻¹ᵁ V) : ⊤ ≤ x ⁻¹ᵁ V := by
  refine top_le_of_nil dualNumberReductionRingHom (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩) (fun t ht => ?_) x V (by rw [hx]; exact h)
  refine ⟨2, ?_⟩
  have h1 : t.fst = 0 := ht
  ext <;> simp [pow_two, h1]

theorem snd_inl_eval {W : SmallScheme₄} (o : Sp ℂ ⟶ W) {V : W.Opens} (s : Γ(W, V)) (h : ⊤ ≤ (spm dualNumberInclusion ≫ o) ⁻¹ᵁ V)
    (h0 : pt o ∈ V) : (evalAt (spm dualNumberInclusion ≫ o) V h s).snd = 0 := by
  rw [evalAt_spm_comp dualNumberInclusion o V ((mem_iff _ _).2 h0) h s]
  exact TrivSqZeroExt.snd_inl ℂ _

theorem dual_eq {W : SmallScheme₄} {V : W.Opens} (hV : IsAffineOpen V) (x x' : Sp (DualNumber ℂ) ⟶ W) (o : Sp ℂ ⟶ W)
    (hr : spm dualNumberReductionRingHom ≫ x = o) (hr' : spm dualNumberReductionRingHom ≫ x' = o) (h0 : pt o ∈ V)
    (hs : ∀ (s : Γ(W, V)) (h : ⊤ ≤ x ⁻¹ᵁ V) (h' : ⊤ ≤ x' ⁻¹ᵁ V),
      (evalAt x V h s).snd = (evalAt x' V h' s).snd) : x = x' := by
  have h0t : ⊤ ≤ o ⁻¹ᵁ V := (mem_iff _ _).2 h0
  have hx := top_red hr h0t
  have hx' := top_red hr' h0t
  refine hom_eq hV hx hx' fun s => ?_
  have a1 : ∀ (y : Sp (DualNumber ℂ) ⟶ W) (hy : spm dualNumberReductionRingHom ≫ y = o) (h : ⊤ ≤ y ⁻¹ᵁ V),
      (evalAt y V h s).fst = evalAt o V h0t s := fun y hy h => by
    subst hy
    rw [evalAt_spm_comp dualNumberReductionRingHom y V h h0t s]
    rfl
  ext
  · rw [a1 x hr, a1 x' hr']
  · exact hs s hx hx'

namespace FibreFrameUniformisation
variable (D : FibreFrameUniformisation X d b σ)

theorem tan_point (x : Sp (DualNumber ℂ) ⟶ X.A) (hx : x ≫ X.f = spm ((algebraMap ℂ (DualNumber ℂ)).comp σ))
    (hr : spm dualNumberReductionRingHom ≫ x = D.ex 0) : ∃ v : D.d'.V, (tv D.d' v).1 ≫ D.gA = x := by
  have hw : x ≫ X.f = spm (algebraMap ℂ (DualNumber ℂ)) ≫ spm σ := by
    rw [hx, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let y : Sp (DualNumber ℂ) ⟶ D.Y.A := D.H.pb.lift x (spm (algebraMap ℂ (DualNumber ℂ))) hw
  have hy1 : y ≫ D.gA = x := D.H.pb.lift_fst _ _ _
  have hy2 : y ≫ D.Y.f = spm (algebraMap ℂ (DualNumber ℂ)) := D.H.pb.lift_snd _ _ _
  let yp : D.Y.P (DualNumber ℂ) := ⟨y, hy2⟩
  have h1 : P.map D.Y dualNumberReductionAlgHom yp = 0 := by
    apply Subtype.ext
    rw [Lie.map_val, zero_val D.hU]
    refine D.E_ext ?_ (D.e.symm _).2 ?_
    · have hf : dualNumberReductionAlgHom.toRingHom.comp (algebraMap ℂ (DualNumber ℂ)) = RingHom.id ℂ := by ext; simp
      have : spm dualNumberReductionAlgHom.toRingHom ≫ y ≫ D.Y.f = 𝟙 _ := by
        rw [hy2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf]
        simp
      simpa using this
    · rw [Category.assoc, hy1]
      exact hr
  obtain ⟨z, hz⟩ := (D.d'.range _ dualNumberIdeal dualNumberIdeal_mul_self yp).2
    ((Lie.map_mk_iff dualNumberReductionAlgHom (fun c => ⟨TrivSqZeroExt.inl c, rfl⟩) _ (fun t => mem_eps) yp).2 h1)
  obtain ⟨v, rfl⟩ := tens_eps D.d' z
  refine ⟨v, ?_⟩
  have : tv D.d' v = yp := hz
  rw [this]
  exact hy1

theorem tan_eval (v : D.d'.V) {U : X.A.Opens} (s : Γ(X.A, U)) (h0 : pt (D.ex 0) ∈ U)
    (h : ⊤ ≤ ((tv D.d' v).1 ≫ D.gA) ⁻¹ᵁ U) :
    DifferentiableAt ℂ (fun w => ev (D.ex w) U s) 0 ∧
    fderiv ℂ (fun w => ev (D.ex w) U s) 0 (D.ℓ v) = (evalAt _ U h s).snd := by
  have e1 : (fun w => ev (D.ex w) U s) = UniformisedSectionFunction D.e (D.gA ⁻¹ᵁ U) (D.gA.app U s) := by
    funext w
    rw [ex, ev_comp]
    rfl
  have h0' : ⊤ ≤ (E D.e 0) ⁻¹ᵁ (D.gA ⁻¹ᵁ U) := by
    have : pt (E D.e 0) ∈ D.gA ⁻¹ᵁ U := by
      change D.gA (pt (E D.e 0)) ∈ U
      rw [← pt_comp]; exact h0
    exact (mem_iff _ _).2 this
  rw [e1]
  refine ⟨differentiableAt_uniformisedSectionFunction D.hU _ h0', ?_⟩
  have ht : Tan D.e (tv D.d' v).1 (D.ℓ v) := tan_of_isLieDifferentialOfUniformization D.hl v
  have hr : spm dualNumberReductionRingHom ≫ (tv D.d' v).1 = E D.e 0 := spm_fstR_comp_tau_eq_E_zero D.hU D.d' (e0 ⊗ₜ v)
  have h' : ⊤ ≤ (tv D.d' v).1 ⁻¹ᵁ (D.gA ⁻¹ᵁ U) := top_of_red hr h0'
  have h3 := ht (D.gA ⁻¹ᵁ U) (D.gA.app U s) h'
  rw [← h3]
  have h6 := evalAt_comp _ D.gA le_rfl h' h s
  rw [Scheme.Hom.appLE_eq_app] at h6
  rw [h6]

theorem sep {V : X.A.Opens} (hV : IsAffineOpen V) (h0 : pt (D.ex 0) ∈ V) (w : Fin g → ℂ)
    (h : ∀ s : Γ(X.A, V), fderiv ℂ (fun w => ev (D.ex w) V s) 0 w = 0) : w = 0 := by
  obtain ⟨v, rfl⟩ := D.ℓ.surjective w
  have hr : spm dualNumberReductionRingHom ≫ ((tv D.d' v).1 ≫ D.gA) = D.ex 0 := by
    rw [← Category.assoc, spm_fstR_comp_tau_eq_E_zero D.hU D.d' (e0 ⊗ₜ v)]; rfl
  have hxx : (tv D.d' v).1 ≫ D.gA = spm dualNumberInclusion ≫ D.ex 0 := by
    refine dual_eq hV _ _ _ hr (red_inl _) h0 fun s hx hx' => ?_
    rw [snd_inl_eval _ _ _ h0, ← (D.tan_eval v s h0 hx).2, h s]
  have h1 : (tv D.d' v).1 = spm dualNumberInclusion ≫ E D.e 0 := by
    refine D.H.pb.hom_ext (by rw [hxx, Category.assoc]; rfl) ?_
    have h2 : (tv D.d' v).1 ≫ D.Y.f = spm dualNumberInclusion := (tv D.d' v).2
    have h3 : E D.e 0 ≫ D.Y.f = 𝟙 _ := (D.e.symm _).2
    rw [h2, Category.assoc, h3, Category.comp_id]
  have h4 : tv D.d' v = 0 := by
    apply Subtype.ext
    rw [h1, Lie.zero_val, Lie.zs, zero_val D.hU]
  have h5 : tv D.d' 0 = 0 := by
    change D.d'.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (e0 ⊗ₜ 0) = 0
    rw [TensorProduct.tmul_zero]
    exact AddMonoidHom.map_zero _
  have a1 := tan_of_isLieDifferentialOfUniformization D.hl v
  have a2 := tan_of_isLieDifferentialOfUniformization D.hl 0
  rw [h4] at a1
  rw [h5] at a2
  have := tan_unique D.hU (x := (0 : D.Y.P (DualNumber ℂ)).1) (by
    rw [← h5]; exact spm_fstR_comp_tau_eq_E_zero D.hU D.d' (e0 ⊗ₜ 0)) a1 a2
  rw [this, map_zero]
end FibreFrameUniformisation
end UnitarySimilitudeShimura.DualNumberTangentPoints
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation
variable {W : SmallScheme₄}

theorem spectrumMap_id : spm (RingHom.id ℂ) = 𝟙 (Sp ℂ) := by
  change Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) = _
  rw [CommRingCat.ofHom_id, Spec.map_id]

theorem smooth_top (π : W ⟶ Sp ℂ) {m : ℕ} [h : SmoothOfRelativeDimension m π] (x : W) :
    ∃ (V : W.Opens) (_ : IsAffineOpen V), x ∈ V ∧
      letI := (toSec π V).toAlgebra
      Algebra.IsStandardSmoothOfRelativeDimension m ℂ Γ(W, V) := by
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := h.exists_isStandardSmoothOfRelativeDimension x
  have hUt : U = ⊤ := by
    have hm : π x ∈ U := e hx
    refine top_le_iff.1 fun y _ => ?_
    have : y = π x := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    rw [this]; exact hm
  subst hUt
  refine ⟨V, hV, hx, ?_⟩
  have h2 := RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := m) |>.2
    (π.appLE ⊤ V e).hom (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm.commRingCatIsoToRingEquiv hf
  exact h2

theorem over_ptOf (π : W ⟶ Sp ℂ) {V : W.Opens} (hV : IsAffineOpen V) (ρ : Γ(W, V) →+* ℂ)
    (h : ∀ c, ρ (toSec π V c) = c) : ptOf hV ρ ≫ π = 𝟙 _ := by
  rw [← spectrumMap_id]
  refine over_of_ev π _ _ (ptOf_mem hV ρ) fun t => ?_
  rw [ev_ptOf, h]
  rfl

theorem ev_sec (π : W ⟶ Sp ℂ) {x : Sp ℂ ⟶ W} (hx : x ≫ π = 𝟙 _) {V : W.Opens} (h : pt x ∈ V) (c : ℂ) :
    ev x V (toSec π V c) = c := by
  have := ev_toSec π (RingHom.id ℂ) x (hx.trans spectrumMap_id.symm) h c
  rw [this]; rfl

theorem abs_chart (π : W ⟶ Sp ℂ) {m : ℕ} {V : W.Opens} (hV : IsAffineOpen V)
    (hS : letI := (toSec π V).toAlgebra
      Algebra.IsStandardSmoothOfRelativeDimension m ℂ Γ(W, V))
    (x₀ : Sp ℂ ⟶ W) (h₀ : x₀ ≫ π = 𝟙 _) (hm : pt x₀ ∈ V) (u : Fin m → Γ(W, V))
    (hT : ∀ τ : Γ(W, V) →+* DualNumber ℂ, (∀ c, τ (toSec π V c) = algebraMap ℂ _ c) →
      (∀ b, (τ b).fst = ev x₀ V b) → (∀ k, (τ (u k)).snd = 0) → ∀ b, (τ b).snd = 0) :
    ∃ (r : ℝ) (ψ : (Fin m → ℂ) → (Sp ℂ ⟶ W)), 0 < r ∧ IsHol (ball 0 r) ψ ∧
      (∀ y ∈ ball (0 : Fin m → ℂ) r, ψ y ≫ π = 𝟙 _ ∧ pt (ψ y) ∈ V) ∧
      (∀ y ∈ ball (0 : Fin m → ℂ) r, ∀ k, ev (ψ y) V (u k) = ev x₀ V (u k) + y k) ∧ ψ 0 = x₀ ∧
      ∀ r' : ℝ, 0 < r' → ∃ (S : Finset Γ(W, V)) (ε : ℝ), 0 < ε ∧ ∀ x : Sp ℂ ⟶ W, x ≫ π = 𝟙 _ → pt x ∈ V →
        (∀ s ∈ S, ‖ev x V s - ev x₀ V s‖ < ε) → ∃ y ∈ ball (0 : Fin m → ℂ) (min r r'), ψ y = x := by
  letI := (toSec π V).toAlgebra
  have hal : ∀ c : ℂ, algebraMap ℂ Γ(W, V) c = toSec π V c := fun _ => rfl
  let τ₀ : Γ(W, V) →ₐ[ℂ] ℂ := { evHom x₀ hm with
    commutes' := fun c => by
      change evHom x₀ hm (toSec π V c) = c
      rw [evHom_apply, ev_sec π h₀ hm] }
  have hτ₀ : ∀ s, τ₀ s = ev x₀ V s := fun s => evHom_apply x₀ hm s
  have hTan : PeriodChartCalculus.SeparatesTangentVectors τ₀ u := fun τ hf hu => hT τ.toRingHom (fun c => τ.commutes c)
    (fun b => (hf b).trans (hτ₀ b)) hu
  obtain ⟨c, hc⟩ := exists_chart_of_separatesTangentVectors _ m τ₀ u hTan
  let ψ : (Fin m → ℂ) → (Sp ℂ ⟶ W) := fun y => ptOf hV (c.σ y).toRingHom
  have hψev : ∀ y s, ev (ψ y) V s = c.σ y s := fun y s => ev_ptOf hV _ s
  have hover : ∀ y, ψ y ≫ π = 𝟙 _ := fun y => over_ptOf π hV _ fun t => (c.σ y).commutes t
  refine ⟨c.r, ψ, c.pos, ?_, fun y _ => ⟨hover y, ptOf_mem hV _⟩, fun y hy k => ?_, ?_, fun r' hr' => ?_⟩
  · refine hol_of_aff π isOpen_ball (fun p _ => hover p) hV (fun p _ => ptOf_mem hV _) fun s => ?_
    simp only [hψev]
    exact c.hol s
  · rw [hψev, hc y hy k, hτ₀]
  · refine eq_of_ev hV (ptOf_mem hV _) hm fun s => ?_
    rw [hψev, c.ctr, hτ₀]
  · obtain ⟨S, ε, hε, hS'⟩ := c.nhd r' hr'
    refine ⟨S, ε, hε, fun x hx hxV hnear => ?_⟩
    let τ : Γ(W, V) →ₐ[ℂ] ℂ := { evHom x hxV with
      commutes' := fun c => by
        change evHom x hxV (toSec π V c) = c
        rw [evHom_apply, ev_sec π hx hxV] }
    have hτ : ∀ s, τ s = ev x V s := fun s => evHom_apply x hxV s
    obtain ⟨y, hy, e⟩ := hS' τ fun s hs => by
      rw [hτ, hτ₀]; exact hnear s hs
    refine ⟨y, hy, ?_⟩
    refine eq_of_ev hV (ptOf_mem hV _) hxV fun s => ?_
    rw [hψev, e, hτ]
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {W : SmallScheme₄}

theorem pick {g : ℕ} {I : Type} (L : I → Module.Dual ℂ (Fin g → ℂ))
    (h : ∀ w, (∀ i, L i w = 0) → w = 0) : ∃ k : Fin g → I, ∀ w, (∀ j, L (k j) w = 0) → w = 0 := by
  set Φ := Submodule.span ℂ (Set.range L) with hΦ
  have h1 : Φ.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_dualCoannihilator] at hw
    exact h w fun i => hw _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : Φ = ⊤ := by
    have := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Φ)
    rw [h1] at this
    rw [← this]
    simp
  obtain ⟨f, hf1, hf2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range L)
  have hfr : Module.finrank ℂ (Submodule.span ℂ (Set.range L)) = g := by
    rw [← hΦ, h2]; simp
  let e : Fin g ≃ Fin (Module.finrank ℂ (Submodule.span ℂ (Set.range L))) := finCongr hfr.symm
  refine ⟨fun j => (hf1 (e j)).choose, fun w hw => h w fun i => ?_⟩
  have h3 : ∀ j, f j w = 0 := fun j => by
    have h4 := hw (e.symm j)
    rw [(hf1 (e (e.symm j))).choose_spec, e.apply_symm_apply] at h4
    exact h4
  have h5 : ∀ φ ∈ Submodule.span ℂ (Set.range f), φ w = 0 := fun φ hφ => by
    induction hφ using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h3 j
    | zero => rfl
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  exact h5 _ (hf2.symm ▸ Submodule.subset_span ⟨i, rfl⟩)

theorem over_dual {R A : Type} [CommRing R] [CommRing A] (f : W ⟶ Sp R) (u : R →+* A) {V : W.Opens}
    (x : Sp A ⟶ W) (hx : ⊤ ≤ x ⁻¹ᵁ V)
    (h : ∀ t, evalAt x V hx (toSec f V t) = u t) : x ≫ f = spm u := by
  have h1 : ⊤ ≤ (x ≫ f) ⁻¹ᵁ (⊤ : (Sp R).Opens) := le_top
  have h2 : ⊤ ≤ (spm u) ⁻¹ᵁ (⊤ : (Sp R).Opens) := le_top
  refine hom_eq (isAffineOpen_top (Sp R)) h1 h2 fun s => ?_
  obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R)).inv).2 s
  have h3 : ⊤ ≤ (𝟙 (Sp R)) ⁻¹ᵁ (⊤ : (Sp R).Opens) := le_top
  have h4 := evalAt_spm_comp u (𝟙 (Sp R)) ⊤ h3 (by simpa using h2) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv t)
  simp only [Category.comp_id] at h4
  have h5 : evalAt (𝟙 (Sp R)) ⊤ h3 ((Scheme.ΓSpecIso (CommRingCat.of R)).inv t) = t := by
    change (Scheme.ΓSpecIso (CommRingCat.of R)).hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv t) = t
    simp
  rw [h4, h5, evalAt_comp x f le_top hx h1]
  exact h t
end UnitarySimilitudeShimura.PeR
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian Topology Metric
open scoped TensorProduct
noncomputable section
namespace UnitarySimilitudeShimura.PeR
open UnitaryShimuraModels UnitaryShimuraModels.AbS UnitarySimilitudeShimura.ComplexTorusAlgebraisation UnitarySimilitudeShimura.RingValuedSectionValues UnitarySimilitudeShimura.HolomorphicSectionFunctions UnitarySimilitudeShimura.AffineBasePointEvaluation UnitarySimilitudeShimura.DualNumberTangentPoints
variable {g n : ℕ} {T : Type} [CommRing T] [Algebra ℂ T] {X : AbS T g} {d : X.Lie}
  {b : Module.Basis (Fin g) T d.V}

abbrev structureMapSpecComplex (X : AbS T g) : X.A ⟶ Sp ℂ := X.f ≫ spm (algebraMap ℂ T)

theorem toSec_pi (V : X.A.Opens) (c : ℂ) : toSec (structureMapSpecComplex X) V c = toSec X.f V (algebraMap ℂ T c) := by
  have h : (structureMapSpecComplex X).appLE ⊤ V le_top = (spm (algebraMap ℂ T)).appTop ≫ X.f.appLE ⊤ V le_top := by
    exact Scheme.Hom.comp_appLE X.f (spm (algebraMap ℂ T)) ⊤ V le_top
  have h2 : (spm (algebraMap ℂ T)).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
      (Scheme.ΓSpecIso (CommRingCat.of T)).inv (algebraMap ℂ T c) :=
    (congrArg (fun f => f c) (congrArg (fun f => (f.hom : _ →+* _))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ T))))).symm
  change ((structureMapSpecComplex X).appLE ⊤ V le_top) ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) =
    (X.f.appLE ⊤ V le_top) ((Scheme.ΓSpecIso (CommRingCat.of T)).inv (algebraMap ℂ T c))
  rw [h, ← h2]
  rfl

theorem evalAt_congr₂ {W : SmallScheme₄} {R : Type} [CommRing R] {x y : Sp R ⟶ W} (h : x = y) {U : W.Opens}
    (hx : ⊤ ≤ x ⁻¹ᵁ U) (hy : ⊤ ≤ y ⁻¹ᵁ U) (s : Γ(W, U)) : evalAt x U hx s = evalAt y U hy s := by
  subst h; rfl

theorem snd_eq_zero_of_snd_generators_eq_zero (σ₀ : T →ₐ[ℂ] ℂ) (D₀ : FibreFrameUniformisation X d b σ₀.toRingHom) {V : X.A.Opens} (hV : IsAffineOpen V)
    (hm : pt (D₀.ex 0) ∈ V) (s : Fin g → Γ(X.A, V))
    (hs : ∀ w, (∀ k, fderiv ℂ (fun w' => ev (D₀.ex w') V (s k)) 0 w = 0) → w = 0)
    (t : Fin n → T) (ht : PeriodChartCalculus.SeparatesTangentVectors σ₀ t)
    (τ : Γ(X.A, V) →+* DualNumber ℂ) (h1 : ∀ c, τ (toSec (structureMapSpecComplex X) V c) = algebraMap ℂ _ c)
    (h2 : ∀ b, (τ b).fst = ev (D₀.ex 0) V b) (h3 : ∀ k, (τ (s k)).snd = 0)
    (h4 : ∀ i, (τ (toSec X.f V (t i))).snd = 0) (β : Γ(X.A, V)) : (τ β).snd = 0 := by
  let ρ : T →ₐ[ℂ] DualNumber ℂ := { τ.comp (toSec X.f V) with
    commutes' := fun c => by
      change τ (toSec X.f V (algebraMap ℂ T c)) = _
      rw [← toSec_pi, h1] }
  have hρ : ∀ a, ρ a = τ (toSec X.f V a) := fun _ => rfl
  have hfst : ∀ a, (ρ a).fst = σ₀ a := fun a => by
    rw [hρ, h2]
    exact ev_toSec X.f σ₀.toRingHom _ (D₀.ex_over 0) hm a
  have hsnd := ht ρ hfst h4
  have hρ' : ∀ a, ρ a = algebraMap ℂ _ (σ₀ a) := fun a => by
    ext
    · rw [hfst]; rfl
    · rw [hsnd]; rfl
  let x : Sp (DualNumber ℂ) ⟶ X.A := Spec.map (CommRingCat.ofHom τ) ≫ hV.fromSpec
  have hxt : ⊤ ≤ x ⁻¹ᵁ V := top_le_spec hV τ
  have hxe : ∀ a, evalAt x V hxt a = τ a := fun a => evalAt_spec hV τ hxt a
  have hover : x ≫ X.f = spm ((algebraMap ℂ (DualNumber ℂ)).comp σ₀.toRingHom) :=
    over_dual X.f _ x hxt fun a => by rw [hxe, ← hρ, hρ']; rfl
  have hred : spm dualNumberReductionRingHom ≫ x = D₀.ex 0 := by
    have h5 : ⊤ ≤ (spm dualNumberReductionRingHom ≫ x) ⁻¹ᵁ V := fun p _ => hxt (x := (spm dualNumberReductionRingHom) p) trivial
    refine eq_of_ev hV ((mem_iff _ _).1 h5) hm fun a => ?_
    rw [ev_eq' h5]
    change evalAt _ V h5 a = _
    rw [evalAt_spm_comp dualNumberReductionRingHom x V hxt h5 a, hxe]
    exact h2 a
  obtain ⟨v, hv⟩ := D₀.tan_point x hover hred
  have key : ∀ a : Γ(X.A, V), (τ a).snd = fderiv ℂ (fun w => ev (D₀.ex w) V a) 0 (D₀.ℓ v) := fun a => by
    have h6 : ⊤ ≤ ((tv D₀.d' v).1 ≫ D₀.gA) ⁻¹ᵁ V := by rw [hv]; exact hxt
    rw [(D₀.tan_eval v a hm h6).2, evalAt_congr₂ hv h6 hxt, hxe]
  have h0 : D₀.ℓ v = 0 := hs _ fun k => by rw [← key]; exact h3 k
  rw [key, h0, map_zero]
end UnitarySimilitudeShimura.PeR
end
end
