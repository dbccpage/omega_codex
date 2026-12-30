import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.EtalePath
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.FieldOfCurve
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Composition

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
open CategoryTheory AlgebraicGeometry

namespace Compare

theorem exists_restriction {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra F Ω]
    [Normal F E] [Normal F Ω] (j : E →ₐ[F] Ω) : ∃ ρ : (Ω ≃ₐ[F] Ω) →* (E ≃ₐ[F] E),
      Continuous ρ ∧ Function.Surjective ρ ∧ ∀ s x, j (ρ s x) = s (j x) := by
  let _ := j.toAlgebra
  have := IsScalarTower.of_algHom j
  have h (s : Ω ≃ₐ[F] Ω) (x) : j (AlgEquiv.restrictNormalHom E s x) = s (j x) :=
    s.restrictNormal_commutes E x
  refine ⟨_, ?_, AlgEquiv.restrictNormalHom_surjective Ω, h⟩
  refine continuous_of_continuousAt_one _ (continuousAt_def.2 fun U hU => ?_)
  rw [map_one, krullTopology_mem_nhds_one_iff] at hU
  obtain ⟨L, _, hL⟩ := hU
  rw [krullTopology_mem_nhds_one_iff]
  exact ⟨L.map j, (L.equivMap j).toLinearEquiv.finiteDimensional, fun s hs =>
    hL fun x => j.injective ((h s x).trans (hs ⟨j x, x, x.2, rfl⟩))⟩

theorem trans_conj {𝒞 : Type*} [Category 𝒞] {A B C : 𝒞} {q : A ≅ B} {p : A ≅ C} {a : A ≅ A}
    {b : B ≅ B} {c : C ≅ C} (hb : a ≪≫ q = q ≪≫ b) (hc : c = p.symm ≪≫ a ≪≫ p) :
    (q.symm ≪≫ p) ≪≫ c = b ≪≫ q.symm ≪≫ p := by
  rw [hc, ← q.symm_self_id_assoc b, ← hb]
  simp

variable {k : Type} [Field k] {D : FieldCurve k}

section transport
variable {L : Type} [Field L] [Algebra D.F L] (e : L ≃ₐ[D.F] D.Ω) (V : ValuationSubring D.Ω)

theorem apply_mem_iff {s : D.Ω ≃ₐ[D.F] D.Ω} (hs : s ∈ D.inertia V) (x : D.Ω) :
    s x ∈ V ↔ x ∈ V := by
  have h {t} (ht : t ∈ Join.inertiaSubgroup V) {y} (hy : y ∈ V) : t y ∈ V := by
    simpa using add_mem ((V.valuation_le_one_iff _).1 (ht y hy).le) hy
  exact ⟨fun hx => by simpa using h ((Join.inertiaSubgroup V).inv_mem hs) hx, h hs⟩

theorem inertial_iff (σ : L ≃ₐ[D.F] L) :
    SectionsAndComplements.FunctionField₂.Inertial (V.comap (e : L →+* D.Ω)) σ ↔ e.autCongr σ ∈ D.inertia V := by
  have hσ (x) : e.autCongr σ (e x) = e (σ x) := by simp
  have h : e.autCongr σ ∈ D.inertia V ↔
      ∀ x ∈ V.comap (e : L →+* D.Ω), σ x - x ∈ (V.comap (e : L →+* D.Ω)).nonunits := by
    refine e.surjective.forall.trans (forall_congr' fun x => imp_congr Iff.rfl ?_)
    rw [hσ, ← map_sub, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
      ValuationSubring.mem_nonunits_iff_or, map_eq_zero, ← map_inv₀]
    rfl
  refine ⟨fun hs => h.2 hs.2, fun hs => ⟨fun x => ?_, h.1 hs⟩⟩
  have := apply_mem_iff V hs (e x)
  rwa [hσ] at this

theorem isPlace_iff [Algebra k L] [IsScalarTower k D.F L] :
    SectionsAndComplements.FunctionField₂.IsPlace k (V.comap (e : L →+* D.Ω)) ↔ V ∈ D.places := by
  have htop : V.comap (e : L →+* D.Ω) = ⊤ ↔ V = ⊤ :=
    ⟨fun h => top_unique <| e.surjective.forall.2 fun x _ => h.ge (ValuationSubring.mem_top x),
      fun h => h ▸ rfl⟩
  have hk (c : k) : algebraMap k L c ∈ V.comap (e : L →+* D.Ω) ↔ algebraMap k D.Ω c ∈ V :=
    iff_of_eq (congrArg (· ∈ V) ((e.restrictScalars k).commutes c))
  exact ⟨fun h => ⟨htop.not.1 h.ne, fun x hx =>
      Cusps.mem_of_isIntegral (fun c => (hk c).1 (h.mem c)) hx.isIntegral⟩,
    fun h => ⟨htop.not.2 h.1, fun c => (hk c).2 (h.2 _ (isAlgebraic_algebraMap c))⟩⟩

end transport

theorem mem_unr_iff (e : AlgebraicClosure D.F ≃ₐ[D.F] D.Ω) (x : AlgebraicClosure D.F) :
    x ∈ SectionsAndComplements.FunctionField₂.unr k D.F D.cusps ↔ ∀ s ∈ D.kernel, s (e x) = e x := by
  have hV (V : ValuationSubring D.Ω) : (V.comap (e : AlgebraicClosure D.F →+* D.Ω)).comap
      (algebraMap D.F _) = V.comap (algebraMap D.F D.Ω) :=
    SetLike.ext fun a => iff_of_eq (congrArg (· ∈ V) (e.commutes a))
  rw [SectionsAndComplements.FunctionField₂.mem_unr_iff]
  refine ⟨fun h => ?_, fun h w σ hw hc hσ => ?_⟩
  · refine Subgroup.topologicalClosure_minimal (t := MulAction.stabilizer _ (e x)) _
      ((Subgroup.closure_le _).2 ?_)
      (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral _))
    rintro s ⟨V, hp, hc, hs⟩
    obtain ⟨σ, rfl⟩ := e.autCongr.surjective s
    simpa using h _ σ ((isPlace_iff e V).2 hp) (by rwa [hV]) ((inertial_iff e V σ).2 hs)
  · obtain ⟨V, rfl⟩ : ∃ V : ValuationSubring D.Ω, V.comap (e : _ →+* D.Ω) = w :=
      ⟨w.comap (e.symm : D.Ω →+* AlgebraicClosure D.F), by ext; simp⟩
    simpa using h (e.autCongr σ) (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure
      ⟨V, (isPlace_iff e V).1 hw, by rwa [← hV], (inertial_iff e V σ).1 hσ⟩))

theorem mem_kernel_iff [CharZero k] (e : AlgebraicClosure D.F ≃ₐ[D.F] D.Ω) (s : D.Ω ≃ₐ[D.F] D.Ω) :
    s ∈ D.kernel ↔ ∀ x : SectionsAndComplements.FunctionField₂.unr k D.F D.cusps, s (e x) = e x := by
  have := Join.isGalois D
  refine ⟨fun hs x => (mem_unr_iff e x).1 x.2 s hs, fun h =>
    (InfiniteGalois.fixingSubgroup_fixedField
      ⟨D.kernel, Subgroup.isClosed_topologicalClosure _⟩).le ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact h ⟨x, (mem_unr_iff e x).2 fun t ht => hy ⟨t, ht⟩⟩

open SectionsAndComplements.SchemesToFields in
theorem exists_fibre_iso {F Ω : Type} [Field F] [Algebra k F] [Field Ω] [Algebra F Ω] [CharZero k]
    {C : Over (Spec (.of k))} [IsSeparated C.hom] (G : Generic C F) {S} (hS : G.Cusps S)
    (e : AlgebraicClosure F ≃ₐ[F] Ω) : ∃ q : fib (G.ext (SectionsAndComplements.FunctionField₂.unr k F S)) ≅ fib (G.ext Ω),
      ∀ Y y, lft (q.hom.app Y y) =
        sp (e.toAlgHom.comp (SectionsAndComplements.FunctionField₂.unr k F S).val : SectionsAndComplements.FunctionField₂.unr k F S →+* Ω) ≫ lft y := by
  let q := fibMap _ (G.specMap_comp_ext (e.toAlgHom.comp (SectionsAndComplements.FunctionField₂.unr k F S).val))
  suffices IsIso q from ⟨asIso q, fun _ _ => rfl⟩
  refine isIso_of_bijective _ fun Y => ⟨fibMap_injective_of_local _ _ Y, fun y => ?_⟩
  obtain ⟨z, hz⟩ := G.split hS Y ((fibMap _ (G.specMap_comp_ext e.symm.toAlgHom)).app Y y)
  refine ⟨z, fibMap_injective_of_local _ (G.specMap_comp_ext e.symm.toAlgHom) Y (.trans (fibre_point_ext ?_) hz)⟩
  rw [lift_fibMap, lift_fibMap, lift_fibMap, specMap_comp_assoc₂]
  congr 2
  exact RingHom.ext fun x => e.symm_apply_apply _

end Compare

open SectionsAndComplements.SchemesToFields in
theorem comparisonExists : ComparisonExists := by
  rintro k _ _ C D ⟨η, hη, _, _, hcusps⟩ hC
  obtain ⟨G, rfl⟩ := Compare.exists_generic hC η hη
  obtain ⟨_, _, -, _⟩ := hC
  have := SmoothOfRelativeDimension.smooth 1 C.hom
  have := GeometricallyConnected.connectedSpace_of_subsingleton C.hom
  refine ⟨nonempty_geomPoint, fun ξ => ?_⟩
  have : IsAlgClosure D.F D.Ω := ⟨inferInstance, inferInstance⟩
  have hS : G.Cusps D.cusps := fun v hv => hcusps v hv.ne hv.mem
  obtain ⟨ι⟩ := SectionsAndComplements.FunctionField₂.nonempty_ι (k := k) D.cusps
  obtain ⟨w, h⟩ := exists_lies G G.isCurve ι hS ξ
  obtain ⟨f, hf⟩ := G.exists_equiv G.isCurve hS h.path
  have e := IsAlgClosure.equiv D.F (AlgebraicClosure D.F) D.Ω
  let j := e.toAlgHom.comp (SectionsAndComplements.FunctionField₂.unr k D.F D.cusps).val
  obtain ⟨ρ, hc, hs, hρ⟩ := Compare.exists_restriction j
  have hj (s x y) : ρ s x = y ↔ s (j x) = j y := hρ s x ▸ j.injective.eq_iff.symm
  obtain ⟨q, hq⟩ := Compare.exists_fibre_iso G hS e
  have hact (s : D.Ω ≃ₐ[D.F] D.Ω) : galAut _ G.η (ρ s) ≪≫ q = q ≪≫ galAut _ G.η s := by
    ext Y y
    refine fibre_point_ext ?_
    change lft (q.hom.app Y ((galAut _ G.η (ρ s)).hom.app Y y)) = sp _ ≫ lft (q.hom.app Y y)
    rw [hq, hq, lift_galAut, specMap_comp_assoc₂, specMap_comp_assoc₂]
    congr 2
    exact RingHom.ext (hρ s)
  refine ⟨(j.restrictScalars k).comp ι, q.symm ≪≫ h.path, f.toMonoidHom.comp ρ,
    fun s Y y y' hy => ?_, f.continuous.comp hc, f.surjective.comp hs, Subgroup.ext fun s => ?_,
    fun s σ => ?_⟩
  · obtain rfl : y' = (galAut _ G.η s).hom.app Y y := fibre_point_ext hy
    exact congr($(Compare.trans_conj (hact s) (hf (ρ s))).hom.app Y y)
  · rw [Compare.mem_kernel_iff e]
    exact f.map_eq_one_iff.trans (AlgEquiv.ext_iff.trans (forall_congr' fun x => hj s x x))
  · change SectionsAndComplements.Above (f (ρ s)) σ ↔ _
    rw [hf, h.above_iff h, SectionsAndComplements.FunctionField₂.constantProjection_eq_iff]
    exact forall_congr' fun y => hj s _ _

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Schemes
