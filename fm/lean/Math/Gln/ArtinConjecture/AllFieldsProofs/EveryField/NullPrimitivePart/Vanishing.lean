import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.CharacterPartDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PrimitiveNullHomotopy
open CategoryTheory CategoryTheory.Limits IsLocalRing ArtinAllFields.EF.RankInduction₂.Ex Function

variable {B K : Type} {Ω : Type*} [CommRing B] [Field K]

theorem exists_lift {f : B →+* K} (su : Surjective f) (z' : Ω →₀ K) :
    ∃ z : Ω →₀ B, emap f z = z' ∧ z.support ⊆ z'.support := by
  classical
  choose s hs using su
  let s' : K → B := fun k => if k = 0 then 0 else s k
  have h0 : s' 0 = 0 := by simp [s']
  refine ⟨z'.mapRange s' h0, ?_, Finsupp.support_mapRange⟩
  ext T
  simp only [emap, Finsupp.mapRange_apply, s']
  split_ifs with hT
  · simp [hT]
  · exact hs _

theorem coeffComplexFunctor_map_smul_hom {f : B →+* K} (C : ArtinAllFields.OperatorCalculus.Coeff f) {Y Y' : ArtinAllFields.OperatorCalculus.Cx B} (a : B) (g : Y ⟶ Y') :
    C.cx.map (a • g) = f a • C.cx.map g := by
  ext i : 1
  simp only [Functor.mapHomologicalComplex_map_f, HomologicalComplex.smul_f_apply]
  exact C.smul a (g.f i)

variable [IsLocalRing B]

theorem ker_eq {f : B →+* K} (su : Surjective f) : RingHom.ker f = maximalIdeal B :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective f su)

theorem isUnit_of_map {f : B →+* K} (su : Surjective f) {b : B} (h : IsUnit (f b)) : IsUnit b := by
  by_contra hb
  have : b ∈ RingHom.ker f := (ker_eq su) ▸ (mem_maximalIdeal b).2 hb
  rw [RingHom.mem_ker] at this
  rw [this] at h
  exact not_isUnit_zero h

omit [IsLocalRing B] in
theorem ordinaryComplexParts_baseChange_act (X : OrdinaryComplexParts B Ω) (f : B →+* K) (z : Ω →₀ B) :
    (X.bc f).act (emap f z) = (ArtinAllFields.OperatorCalculus.tens f).cx.map (X.act z) := by
  simp only [OrdinaryComplexParts.act, Finsupp.linearCombination_apply, emap]
  rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, Functor.map_sum]
  exact Finset.sum_congr rfl fun T _ => (coeffComplexFunctor_map_smul_hom _ _ _).symm

theorem baseChange_d_eq_zero_of_minimal {f : B →+* K} (su : Surjective f) {P : ArtinAllFields.CyclicPatchedModules.Cx B} (min : ArtinAllFields.OperatorCalculus.Minimal P) (i j : ℤ) :
    ((ArtinAllFields.OperatorCalculus.tens f).cx.obj P).d i j = 0 := by
  have hk : ∀ r ∈ maximalIdeal B, f r = 0 := fun r hr => by
    rw [← RingHom.mem_ker, ker_eq su]; exact hr
  let _ := f.toAlgebra
  have key : ∀ (k : K) (y : P.X j), y ∈ maximalIdeal B • (⊤ : Submodule B (P.X j)) →
      (k ⊗ₜ[B] y : TensorProduct B K (P.X j)) = 0 := by
    intro k y hy
    refine Submodule.smul_induction_on hy (fun r hr n _ => ?_) (fun x y hx hy => ?_)
    · rw [← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, hk r hr, zero_mul,
        TensorProduct.zero_tmul]
    · rw [TensorProduct.tmul_add, hx, hy, add_zero]
  simp only [Functor.mapHomologicalComplex_obj_d]
  change (ModuleCat.ofHom ((P.d i j).hom.baseChange K) : _ ⟶ _) = 0
  ext x
  simpa using key _ _ (min i j ⟨x, rfl⟩)

theorem baseChange_map_d_eq_zero_of_minimal {f : B →+* K} (su : Surjective f) {P : ArtinAllFields.CyclicPatchedModules.Cx B} (min : ArtinAllFields.OperatorCalculus.Minimal P) (i j : ℤ) :
    (ArtinAllFields.OperatorCalculus.tens f).F.map (P.d i j) = 0 := baseChange_d_eq_zero_of_minimal su min i j

theorem subsingleton_of_baseChange {f : B →+* K} (M : ModuleCat.{0} B) [Module.Free B M] [Module.Finite B M]
    (h : Subsingleton ((ArtinAllFields.OperatorCalculus.tens f).F.obj M)) : Subsingleton M := by
  let _ := f.toAlgebra
  have h' : Subsingleton (TensorProduct B K M) := h
  have e1 : Module.finrank K (TensorProduct B K M) = 0 := Module.finrank_zero_of_subsingleton
  rw [Module.finrank_baseChange] at e1
  exact (Module.finrank_eq_zero_iff_of_free B M).1 e1

theorem prim_null {X : OrdinaryComplexParts B Ω} {𝔐 : Set Ω} {θ : Ω → B} {e : Ω →₀ B} (h : X.Prim 𝔐 θ e) {f : B →+* K}
    (su : Surjective f) (a : (X.bc f).Absent 𝔐 (f ∘ θ)) : ArtinAllFields.OperatorCalculus.Htpy (X.act e) 0 := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨z', uz', hz'⟩ := a
  obtain ⟨z, rfl, sz⟩ := exists_lift su z'
  have uz : Unital 𝔐 θ z := by
    refine ⟨fun T hT => uz'.supp T (sz hT), isUnit_of_map su ?_⟩
    have : f (Finsupp.linearCombination B θ z) = Finsupp.linearCombination K (f ∘ θ) (emap f z) := by
      simp only [Finsupp.linearCombination_apply, emap, map_finsuppSum, smul_eq_mul, map_mul]
      rw [Finsupp.sum_mapRange_index (by simp)]
      rfl
    rw [this]; exact uz'.unit
  have iso := hm z uz
  let F := (ArtinAllFields.OperatorCalculus.tens f).cx
  let c := F.map m.ι ≫ (X.bc f).act (emap f z) ≫ F.map m.π
  have ic : IsIso c := by
    have : c = F.map (m.ι ≫ X.act z ≫ m.π) := by
      simp only [c, ordinaryComplexParts_baseChange_act, Functor.map_comp]
      rfl
    rw [this]; exact Functor.map_isIso F _
  have hz : ∀ j, IsZero ((F.obj m.P).homology j) := fun j => by
    have h0 : HomologicalComplex.homologyMap c j = 0 := by
      simp only [c, HomologicalComplex.homologyMap_comp, hz' j, zero_comp, comp_zero]
    refine (IsZero.iff_id_eq_zero _).2 ?_
    obtain ⟨g, hg, -⟩ := (inferInstance : IsIso (HomologicalComplex.homologyMap c j)).out
    rw [h0, zero_comp] at hg
    exact hg.symm
  have sub : ∀ j, Subsingleton (m.P.X j) := fun j => by
    have := (m.ff j).1
    have := (m.ff j).2
    refine subsingleton_of_baseChange (f := f) _ ⟨fun y y' => ?_⟩
    have ex := ((F.obj m.P).exactAt_iff_isZero_homology j).2 (hz j)
    have key : ∀ y : (F.obj m.P).X j, y = 0 := fun y => by
      obtain ⟨x, hx⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex y (by
        simp [baseChange_map_d_eq_zero_of_minimal su m.min, F]; rfl)
      rw [← hx]
      simp [baseChange_map_d_eq_zero_of_minimal su m.min, F]; rfl
    exact (key y).trans (key y').symm
  have pz : m.π ≫ m.ι = 0 := by
    ext i y
    have : (m.π.f i) y = 0 := Subsingleton.elim _ _
    simp [this]
  exact ⟨(m.πι.some.symm).trans (Homotopy.ofEq pz)⟩

end ArtinAllFieldsProofs.PrimitiveNullHomotopy
