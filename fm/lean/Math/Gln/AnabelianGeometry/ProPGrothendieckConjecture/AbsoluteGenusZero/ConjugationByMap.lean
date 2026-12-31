import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField Topology Filter
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)

theorem continuous_to_galoisGroup_of_eventually_eq {T A B : Type} [TopologicalSpace T] [Field A] [Field B] [Algebra A B] (φ : T → (B ≃ₐ[A] B))
    (H : ∀ t z, ∀ᶠ s in 𝓝 t, φ s z = φ t z) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro t
  have key : Tendsto (fun s => (φ t)⁻¹ * φ s) (𝓝 t) (𝓝 1) := by
    intro U hU
    obtain ⟨N, hN, sub⟩ := (krullTopology_mem_nhds_one_iff A B U).1 hU
    let b := Module.finBasis A N
    have : ∀ᶠ s in 𝓝 t, ∀ i, φ s (b i) = φ t (b i) := eventually_all.2 fun i => H t _
    refine mem_map.2 (this.mono fun s hs => sub ?_)
    rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    have e : (φ s).toLinearMap ∘ₗ N.val.toLinearMap = (φ t).toLinearMap ∘ₗ N.val.toLinearMap := b.ext hs
    have e' : φ s y = φ t y := LinearMap.congr_fun e ⟨y, hy⟩
    simp [e']
  have := key.const_mul (φ t)
  simpa [ContinuousAt] using this

theorem eventually_algEquiv_apply_eq₂ {A B : Type} [Field A] [Field B] [Algebra A B] [Algebra.IsAlgebraic A B] (t : B ≃ₐ[A] B) (z : B) :
    ∀ᶠ s in 𝓝 t, s z = t z := by
  have o := stabilizer_isOpen_of_isIntegral (K := A) z
  have c : Continuous fun s : B ≃ₐ[A] B => t⁻¹ * s := continuous_const_mul _
  have : ∀ᶠ s in 𝓝 t, t⁻¹ * s ∈ MulAction.stabilizer (B ≃ₐ[A] B) z :=
    (o.preimage c).mem_nhds (by simp)
  refine this.mono fun s hs => ?_
  have : t⁻¹ (s z) = z := hs
  exact t.symm_apply_eq.1 this

section
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] {M : IntermediateField k F}
def conjByStabilizingAut (γ : RingAut F) (hγ : ∀ z, γ z ∈ M ↔ z ∈ M) (s : Ge M) : Ge M :=
  ⟨AlgEquiv.ofRingEquiv (f := γ * s.1.toRingEquiv * γ⁻¹) fun z => by
      have : γ.symm z ∈ M := (hγ _).1 (by simp)
      have := s.1.commutes ⟨_, this⟩
      show γ (s.1 (γ.symm z)) = z
      erw [this]; exact γ.apply_symm_apply _,
    (_root_.mem_fixingSubgroup_iff _).2 fun y hy => by
      have hy : IsAlgebraic k y := hy
      obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k y
        (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hy.isIntegral))
      exact AlgEquiv.commutes _ (⟨_, M.algebraMap_mem c⟩ : M)⟩
theorem conjGeometric_apply (γ : RingAut F) (hγ : ∀ z, γ z ∈ M ↔ z ∈ M) (s : Ge M) (z : F) : (conjByStabilizingAut γ hγ s).1 z = γ (s.1 (γ.symm z)) := rfl
end

theorem isAlgebraic_adjoin_simple_of_le_adjoin {k Q F : Type} [Field k] [Field Q] [Field F] [Algebra k Q] [Algebra Q F] [Algebra k F] [IsScalarTower k Q F] [Algebra.IsAlgebraic k Q]
    (M : IntermediateField Q F) (x : F) (le : M ≤ Q⟮x⟯) [Algebra.IsAlgebraic M F] : Algebra.IsAlgebraic k⟮x⟯ F := by
  let N := algebraicClosure k⟮x⟯ F
  have hQ : ∀ c : Q, algebraMap Q F c ∈ N := fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := k) c).algebraMap (A := F)).tower_top _)
  have hN : ∀ z ∈ M, z ∈ N := fun z hz => by
    have : Q⟮x⟯ ≤ N.toSubfield.toIntermediateField hQ :=
      adjoin_simple_le_iff.2 (N.algebraMap_mem ⟨x, mem_adjoin_simple_self k x⟩)
    exact this (le hz)
  let i : M →+* N := (algebraMap M F).codRestrict N fun z => hN z z.2
  have : Algebra.IsAlgebraic N F := ⟨fun z => (Algebra.IsAlgebraic.isAlgebraic (R := M) z).ringHom_of_comp_eq i (RingHom.id F) i.injective rfl⟩
  exact Algebra.IsAlgebraic.trans k⟮x⟯ N F

theorem localGroupMapsToExtension_of_embedding (em : EmbeddingInActions) : LocalGroupMapsToExtension := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 κ ι u ζ ka _ F _ _ _ M C h w mc _ L k x lk le lo
  have emb := em p n K Ω P E X p2 κ ka
  have : Algebra.IsAlgebraic M F := mc.1.2.2.2.1
  have := isAlgebraic_adjoin_simple_of_le_adjoin (k := k) M x le
  let π : (F ≃ₐ[k⟮x⟯] F) →* RingAut (PadicAlgCl p) :=
    (MulSemiringAction.toRingAut (PadicAlgCl p ≃ₐ[k] PadicAlgCl p) (PadicAlgCl p)).comp ((AlgEquiv.restrictNormalHom (PadicAlgCl p)).comp
      { toFun := fun γ => γ.restrictScalars k, map_one' := rfl, map_mul' := fun _ _ => rfl })
  have og : ∀ γ, Og γ.toRingEquiv (π γ) := fun γ c => (AlgEquiv.restrictNormal_commutes (γ.restrictScalars k) (PadicAlgCl p) c).symm
  have inj := (algebraMap (PadicAlgCl p) F).injective
  have ex : ∀ γ : F ≃ₐ[k⟮x⟯] F, ∃ e, ExtendsGaloisImage X ι e (π γ) ∧ ActsByCuspidalAut h γ.toRingEquiv (κ e) := fun γ =>
    lo _ _ (og γ) (fun y hy => inj ((og γ y).symm.trans ((γ.restrictScalars k).commutes ⟨y, lk hy⟩)))
      fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact γ.commutes ⟨x, mem_adjoin_simple_self k x⟩
  choose f pa xr using ex
  have cj : ∀ γ s, (κ (f γ)).1.1 (h s) = h (conjByStabilizingAut _ (xr γ).1 s) := fun γ s =>
    ((xr γ).2 s _ fun z => by rw [conjGeometric_apply, RingEquiv.symm_apply_apply]).symm
  have mul : ∀ a b, f (a * b) = f a * f b := fun a b => emb.injective <| Prod.ext
    (AlgEquiv.ext fun y => ι.injective <| by
      show ι (X.π _ y) = ι (X.π _ y)
      rw [pa, map_mul, map_mul, AlgEquiv.mul_apply, pa, pa]; rfl)
    (funext fun q => by
      obtain ⟨s, rfl⟩ := mc.2.2.1 q
      show (κ _).1.1 _ = (κ _).1.1 _
      rw [map_mul]
      show _ = (κ _).1.1 ((κ _).1.1 _)
      rw [cj, cj, cj]; rfl)
  have loc : ∀ t z, ∀ᶠ γ in 𝓝 t, π γ z = π t z := fun t z =>
    (eventually_algEquiv_apply_eq₂ t (algebraMap _ F z)).mono fun γ e => inj ((og γ z).symm.trans (e.trans (og t z)))
  refine ⟨MonoidHom.mk' f mul, π, emb.continuous_iff.2 (Continuous.prodMk ?_ (continuous_pi fun q => ?_)), fun z => ?_, fun γ => ⟨og γ, pa γ, xr γ⟩⟩
  · exact continuous_to_galoisGroup_of_eventually_eq _ fun t z => (loc t (ι z)).mono fun γ e => ι.injective ((pa γ z).trans (e.trans (pa t z).symm))
  · obtain ⟨s, rfl⟩ := mc.2.2.1 q
    have : Continuous fun γ => conjByStabilizingAut _ (xr γ).1 s := by
      refine Continuous.subtype_mk (continuous_to_galoisGroup_of_eventually_eq (fun γ => (conjByStabilizingAut _ (xr γ).1 s).1) fun t z => ?_) _
      filter_upwards [eventually_algEquiv_apply_eq₂ t (t.symm z), eventually_algEquiv_apply_eq₂ t (s.1 (t.symm z))] with γ a b
      have : γ.symm z = t.symm z := by rw [AlgEquiv.symm_apply_eq, a, t.apply_symm_apply]
      show γ (s.1 (γ.symm z)) = t (s.1 (t.symm z))
      rw [this, b]
    exact (mc.2.1.comp this).congr fun γ => (cj γ s).symm
  · exact isOpen_iff_mem_nhds.2 fun t ht => (loc t z).mono fun γ e => e.trans ht
end ProPGrothendieck.AbsoluteGenusZero
