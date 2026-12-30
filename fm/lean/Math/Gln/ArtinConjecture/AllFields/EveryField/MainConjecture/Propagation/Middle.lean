import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Word
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {W A C : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (𝒪 : OrdTh E W) [CommRing A] [ArtinSoluble.CA.IsCNL A] [CommRing C] [ArtinSoluble.CA.IsCNL C] [Algebra A C] {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  [∀ j, Algebra W (R j)] {x : StageRingProduct R →+* A}
variable {D 𝒪} {y : Datum (n + 1 + 1) (StageRingProduct R) S} {δ : ArtinAllFields.Pt (OO W) (S.Tor (n + 1 + 1)) A} {𝒯 : Set (D.Ops (n + 1 + 1) S R × C)} {𝔭 𝔦 : Ideal C} [𝔭.IsPrime] [𝔦.IsPrime]
open Sh.OperatorProjectors

theorem onFace_eq (b) (T : D.Ops (n + 1 + 1) S R) : onFace D x b y T = D.onFace (n := n + 1) (n' := 1) x y b T :=
  have e := D.onFace_ι (n := n + 1) (n' := 1) x y b T
  (cancel_mono (Limits.kernel.ι _)).1 ((Classical.epsilon_spec (p := fun f => f ≫ Limits.kernel.ι _ = Limits.kernel.ι _ ≫ D.patchedOperatorEnd x _ T y) ⟨_, e⟩).trans e.symm)

theorem exists_flat_loc [Module.Flat A C] : ∃ k : Localization.AtPrime ((maximalIdeal C).under A) →+* C, k.Flat ∧ ∀ a, k (algebraMap A _ a) = algebraMap A C a := by
  have u (a : ((maximalIdeal C).under A).primeCompl) : IsUnit (algebraMap A C a) := not_not.1 a.2
  refine ⟨IsLocalization.lift u, ?_, IsLocalization.lift_eq u⟩
  let := (IsLocalization.lift (S := Localization.AtPrime ((maximalIdeal C).under A)) u).toAlgebra
  have : IsScalarTower A (Localization.AtPrime ((maximalIdeal C).under A)) C := .of_algebraMap_eq fun a => (IsLocalization.lift_eq u a).symm
  exact (Module.flat_iff_of_isLocalization _ ((maximalIdeal C).under A).primeCompl C).2 ‹_›

theorem AtSeed.eq_val (h : AtSeed C x y δ) (k : KatzLike D 𝒪 x δ 𝒯) (int : contributingFamilies δ 𝔭 = ∅) (o : OccursModPrime (D.patchedOperatorEnd x ⊥ · y) (top (n + 1 + 1) D.K) 𝒯 𝔭) :
    ∃ Z, CutsOutEnds D C 𝒪 x y δ Z ∧ ∀ Q I v c, Cut (algebraMap C 𝔭.ResidueField)
      (fun T => hm ((algebraMap C 𝔭.ResidueField).comp (algebraMap A C)) (top (n + 1 + 1) D.K) (D.patchedOperatorEnd x ⊥ T y)) Z Q I v c →
      ∀ w : FreeAlgebra C 𝒯, FreeAlgebra.lift C (·.1.2) w - v (freeAlgebraRename (·.1.1) w) ∈ 𝔭 := by
  obtain ⟨z, hz⟩ := h.exists_word 𝒪
  choose! la t ap mem un using fun l m => k l (hz.letter l m) (hz.unit l m)
  have ct := h.isCutter hz ap
  let g := algebraMap C 𝔭.ResidueField
  let ρ (i) := (hr (g.comp (algebraMap A C)) i _).toMonoidHom.comp (operatorMonoidHom D x y (𝒜 := ⊥) fun _ _ m _ _ => m)
  obtain ⟨w₀, a, b⟩ := List.prod_induction (l := z.map fun l => D.katz (n + 1 + 1) S (D.kr 𝒪) S (la l))
    (fun Z => ∃ w₀ : FreeAlgebra C 𝒯, (∀ i, act g (fun a : 𝒯 => hm (g.comp (algebraMap A C)) i (D.patchedOperatorEnd x ⊥ a.1.1 y)) w₀ = ρ i Z) ∧ IsUnit (FreeAlgebra.lift C (·.1.2) w₀))
    (fun _ _ ⟨w, a, b⟩ ⟨w', a', b'⟩ => ⟨w * w', fun i => by rw [map_mul, a, a', map_mul], by rw [map_mul]; exact b.mul b'⟩)
    ⟨1, fun i => by rw [map_one, map_one], by simp⟩
    (List.forall_mem_map.2 fun l m => ⟨.ι C ⟨_, mem l m⟩, fun i => act_ι .., by rw [FreeAlgebra.lift_ι_apply]; exact un l m⟩)
  obtain ⟨r, be⟩ := (D.betti_and_perf_ocx h.ok (factorsThroughGerm_of_isLim h.lim) (.inl rfl) h.nb).1
  refine ⟨_, ct, fun Q I v c => o.eq_val rfl be (h.disc.map _) (fun i pos => Tot.subsingleton_patF_obj_X_of_isZero x _ i fun _ => Tot.isZero_cx_X_of_pos _ pos) a b fun i lt ζ s u e => ?_⟩
  obtain ⟨Q, v, c, k, -⟩ := h.cut (g := g) (by rwa [Ideal.ker_algebraMap_residueField]) (defines_above (ct fun _ => true).choose_spec.1 lt)
  obtain ⟨r, sp⟩ := k.span s
  exact (k.fix ζ s u e).symm.trans (sp.trans ((k.ann r).2 (by simp [Ideal.map_top])))

theorem AtSeed.exists_occ_onFace_of_occ [Module.Flat A C] (h : AtSeed C x y δ) (k : KatzLike D 𝒪 x δ 𝒯) (le : 𝔭 ≤ 𝔦) (h0 : (p : C) ∉ 𝔦) (on : 𝒪.Th.sheet (δ.map (algebraMap A C)) ≤ 𝔦)
    (int : contributingFamilies δ 𝔭 = ∅) (edge : contributingFamilies δ 𝔦 = Set.range (faceFam S _ (n + 1))) (o : OccursModPrime (D.patchedOperatorEnd x ⊥ · y) (top (n + 1 + 1) D.K) 𝒯 𝔭) :
    ∃ b, OccursModPrime (onFace D x b y) (top (n + 1 + 1) D.K) 𝒯 𝔦 := by
  obtain ⟨Z, ct, val⟩ := h.eq_val k int o
  choose t df _ using ct
  obtain ⟨f, fl, ef⟩ := exists_flat_loc (A := A) (C := C)
  obtain ⟨a, na, ea⟩ := (cross 𝒪.real h.large h.seed (fun a m => (congrArg (algebraMap A C) (h.tf m)).trans (map_zero _))
    (by convert h.flat.comp fl; exact Ideal.Quotient.ringHom_ext (RingHom.ext fun a => (ef _).symm)) n.succ_pos le_rfl 𝔦 (.inl rfl) on h0
    fun I fa => ⟨fun k => (edge.le ⟨fa, k⟩).imp fun _ => .symm, fun ⟨b, e⟩ => (edge.ge ⟨b, e.symm⟩).2⟩).2 true
  obtain ⟨u, ne, ed⟩ := exists_edge (n := n + 1) (n' := 1) h.ok h.large.1 h.lim h.nb ((algebraMap C 𝔦.ResidueField).comp (algebraMap A C))
    (by rw [RingHom.comp_apply, Ne, Ideal.algebraMap_residueField_eq_zero, map_mul, map_natCast, Ideal.mul_unit_mem_iff_mem _ h.disc]; exact h0)
    fun J c => (edge.le (𝔦.ker_algebraMap_residueField ▸ h.mem_fams_ker_of_contributes _ c)).imp fun _ => .symm
  have nu : algebraMap A C u ∉ 𝔦 := mt Ideal.algebraMap_residueField_eq_zero.2 ne
  have un := IsLocalization.map_units (M := 𝔦.primeCompl) (Localization.AtPrime 𝔦) ⟨_, nu⟩
  obtain ⟨v, V, -, mo, cuts⟩ := ed.exists_cuts D fun b => df (endsAt (n + 1) b)
  obtain ⟨q, d⟩ := ArtinAllFields.OperatorCalculus.Mod.drazin_of_monic mo
  by_contra! no
  simp only [OccursModPrime, not_forall, onFace_eq] at no
  choose w zero nm using no
  obtain ⟨c, cp⟩ := ((h.interior (g := algebraMap C 𝔭.ResidueField) (by rwa [Ideal.ker_algebraMap_residueField]) (D.faces_isSupp (n := n + 1) (n' := 1) {true})).2 _).cut
    (cuts q d true _ (algebraMap C 𝔭.ResidueField) (Ne.isUnit fun e => nu (le (Ideal.algebraMap_residueField_eq_zero.1 e))))
  have m : v true (freeAlgebraRename (·.1.1) (w true * w false)) ∈ 𝔦 := Ideal.algebraMap_residueField_eq_zero.1 <|
    ed.occurs D true (residue _) un (cuts q d true _ _ un).choose_spec (cuts q d false _ _ un).choose_spec
      (fun l => na (sup_le le_rfl l (ea.ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)))))
      (by rw [act_rename₃, map_mul]; exact mul_eq_zero_of_left (zero true _ le_rfl) _)
      (by rw [act_rename₃, map_mul]; exact mul_eq_zero_of_right _ (zero false _ (by omega)))
  have := add_mem (le (val _ _ _ c cp (w true * w false))) m
  rw [sub_add_cancel, map_mul] at this
  exact (Ideal.IsPrime.mem_or_mem ‹_› this).elim (nm _) (nm _)

end ArtinAllFields.EF.MC.MainConjecturePropagation
