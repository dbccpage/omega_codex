import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.ReductionSystems
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
section
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace SpecMapAffineFactorization
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm)
open MiddleDegreeVanishing.SG

theorem specMap_comp_ringHom₃ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spm (g.comp f) = spm g ≫ spm f := by
  simp only [spm, CommRingCat.ofHom_comp, Spec.map_comp]

theorem specMap_injective₁₀ {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spm f = spm g) : f = g := by
  have := Spec.map_injective h
  exact CommRingCat.hom_ext_iff.1 this |> fun e => by simpa using e

theorem ring_loc₀ {B V T₀ : Type} [CommRing B] [CommRing V] [IsLocalRing V] [CommRing T₀] [IsLocalRing T₀] [IsNoetherianRing T₀]
    [Algebra B T₀] (ψ : B →+* V) (M : Submonoid B) [IsLocalization M T₀] (hM : ∀ b, b ∈ M ↔ IsUnit (ψ b)) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T) (ρ : T →+* V) (_ : IsLocalHom ρ)
      (π : B →+* T), Function.Injective ρ ∧ ρ.comp π = ψ ∧ ∀ t, ∃ b b', IsUnit (ψ b') ∧ ρ t * ψ b' = ψ b := by
  have hg : ∀ y : M, IsUnit (ψ y) := fun y => (hM _).1 y.2
  let ψ₀ : T₀ →+* V := IsLocalization.lift hg
  have hs : ∀ (a : B) (s : M), ψ₀ (IsLocalization.mk' T₀ a s) * ψ s = ψ a := fun a s => by
    rw [mul_comm]
    exact ((IsLocalization.lift_mk'_spec _ _ _ _).1 rfl).symm
  have : Nontrivial (T₀ ⧸ RingHom.ker ψ₀) := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top ψ₀)
  have : IsLocalRing (T₀ ⧸ RingHom.ker ψ₀) := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hloc : IsLocalHom (RingHom.kerLift ψ₀) := ⟨fun t ht => by
    obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M t₀
    have h1 : IsUnit (ψ₀ (IsLocalization.mk' T₀ a s)) := ht
    have h2 : IsUnit (ψ a) := by rw [← hs]; exact h1.mul (hg s)
    have h5 : IsUnit (algebraMap B T₀ a) := IsLocalization.map_units T₀ (⟨a, (hM a).2 h2⟩ : M)
    rw [← IsLocalization.mk'_spec T₀ a s] at h5
    exact (isUnit_of_mul_isUnit_left h5).map (Ideal.Quotient.mk _)⟩
  refine ⟨T₀ ⧸ RingHom.ker ψ₀, inferInstance, inferInstance, inferInstance, RingHom.kerLift ψ₀, hloc,
    (Ideal.Quotient.mk _).comp (algebraMap B T₀), RingHom.kerLift_injective _, ?_, fun t => ?_⟩
  · ext b
    exact IsLocalization.lift_eq hg b
  · obtain ⟨t₀, rfl⟩ := Ideal.Quotient.mk_surjective t
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M t₀
    exact ⟨a, s, hg s, hs a s⟩

theorem ring_loc {B V : Type} [CommRing B] [IsNoetherianRing B] [CommRing V] [IsLocalRing V] (ψ : B →+* V) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T) (ρ : T →+* V) (_ : IsLocalHom ρ)
      (π : B →+* T), Function.Injective ρ ∧ ρ.comp π = ψ ∧ ∀ t, ∃ b b', IsUnit (ψ b') ∧ ρ t * ψ b' = ψ b := by
  have : ((maximalIdeal V).comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have : IsNoetherianRing (Localization.AtPrime ((maximalIdeal V).comap ψ)) :=
    IsLocalization.isNoetherianRing ((maximalIdeal V).comap ψ).primeCompl _ inferInstance
  refine ring_loc₀ (T₀ := Localization.AtPrime ((maximalIdeal V).comap ψ)) ψ ((maximalIdeal V).comap ψ).primeCompl fun b => ?_
  show ¬ ψ b ∈ maximalIdeal V ↔ _
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem inNumberField_of_finiteType {O₀ B Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} [CommRing O₀] [CommRing B]
    (hΩ : Algebra.IsAlgebraic ℚ Ω) (r : O₀ →+* 𝒪) (hr : HasValuesInNumberField r) (b : O₀ →+* B) (hb : b.FiniteType) (ψ : B →+* 𝒪)
    (h : ψ.comp b = r) : HasValuesInNumberField ψ := by
  obtain ⟨K₀, hf, hK⟩ := hr
  letI := b.toAlgebra
  obtain ⟨S, hS⟩ := (show Algebra.FiniteType O₀ B from hb).out
  let Sf : Set Ω := (fun x => (ψ x : Ω)) '' (S : Set B)
  have : Finite Sf := (S.finite_toSet.image _).to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ Sf) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (hΩ.isAlgebraic x).isIntegral
  refine ⟨K₀ ⊔ IntermediateField.adjoin ℚ Sf, inferInstance, fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin O₀ (S : Set B) := by rw [hS]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact (le_sup_right : _ ≤ K₀ ⊔ _) (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
  | algebraMap a =>
    have : ψ (algebraMap O₀ B a) = r a := by rw [← h]; rfl
    rw [this]
    exact (le_sup_left : K₀ ≤ _) (hK a)
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul x y _ _ h1 h2 => rw [map_mul]; exact mul_mem h1 h2

theorem factor_aff {V O : Type} [CommRing V] [IsLocalRing V] [CommRing O] {Y : SmallScheme₄} (h : Y ⟶ Sp O)
    [LocallyOfFiniteType h] [IsNoetherianRing O] (y : Sp V ⟶ Y) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsNoetherianRing B) (b : O →+* B) (ψ : B →+* V) (e : Sp B ⟶ Y),
      b.FiniteType ∧ spm ψ ≫ e = y ∧ e ≫ h = spm b := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := y (closedPoint V)) (U := ⊤) trivial
  have H : Set.range y ⊆ Set.range hU.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]
    rintro _ ⟨p, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint p).map y.continuous).mem_open U.isOpen hx
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian h
  have : IsNoetherianRing Γ(Y, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine ⟨Γ(Y, U), inferInstance, inferInstance, ((Scheme.ΓSpecIso (.of O)).inv ≫ h.appLE ⊤ U le_top).hom,
    (Spec.preimage (IsOpenImmersion.lift hU.fromSpec y H)).hom, hU.fromSpec, ?_, ?_, UnitaryShimuraModels.ShimuraModelExistence.fromSpec_f h hU⟩
  · have h1 := h.finiteType_appLE (isAffineOpen_top _) hU le_top
    have h2 : ((Scheme.ΓSpecIso (.of O)).inv).hom.FiniteType := RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of O)).symm.commRingCatIsoToRingEquiv.surjective
    exact h1.comp h2
  · refine Eq.trans ?_ (IsOpenImmersion.lift_fac hU.fromSpec y H)
    congr 1
    exact Spec.map_preimage _

theorem loc_ex {O₀ Ω : Type} [Field Ω] [CharZero Ω] {𝒪 : ValuationSubring Ω} [CommRing O₀] [IsNoetherianRing O₀]
    (hΩ : Algebra.IsAlgebraic ℚ Ω) (r : O₀ →+* 𝒪) (hr : HasValuesInNumberField r) {Y : SmallScheme₄} (h : Y ⟶ Sp O₀) [LocallyOfFiniteType h]
    (y : Sp 𝒪 ⟶ Y) (hy : y ≫ h = spm r) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : IsLocalRing T) (ρ : T →+* 𝒪) (_ : IsLocalHom ρ)
      (sT : O₀ →+* T) (yT : Sp T ⟶ Y), Function.Injective ρ ∧ HasValuesInNumberField ρ ∧ ρ.comp sT = r ∧ spm ρ ≫ yT = y ∧ yT ≫ h = spm sT := by
  obtain ⟨B, _, _, b, ψ, e, hb, he, hh⟩ := factor_aff h y
  have hc : ψ.comp b = r := specMap_injective₁₀ (by rw [specMap_comp_ringHom₃, ← hh, ← hy, ← he, Category.assoc])
  obtain ⟨K, hf, hK⟩ := inNumberField_of_finiteType hΩ r hr b hb ψ hc
  obtain ⟨T, iT, nT, lT, ρ, hl, π, hi, hρ, hu⟩ := ring_loc ψ
  refine ⟨T, iT, nT, lT, ρ, hl, π.comp b, spm π ≫ e, hi, ⟨K, hf, fun t => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨a, a', h1, h2⟩ := hu t
    have h3 : (ψ a' : Ω) ≠ 0 := fun e0 => h1.ne_zero (Subtype.ext e0)
    have h4 : (ρ t : Ω) * ψ a' = ψ a := congrArg Subtype.val h2
    rw [eq_div_of_mul_eq h3 h4]
    exact div_mem (hK a) (hK a')
  · rw [← RingHom.comp_assoc, hρ, hc]
  · rw [← Category.assoc, ← specMap_comp_ringHom₃, hρ, he]
  · rw [Category.assoc, hh, ← specMap_comp_ringHom₃]
end SpecMapAffineFactorization
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace CorrespondencePointTransport
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T] {g : ℕ}

def IsObjectIso₂ (u v : NaiveModuliObject₃ i T) (θ : Hom u.X v.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom u.ι v.ι θ ∧ LocallyIsomorphicOnBase u.X (pb (Hom.m θ) v.u.pol) u.u.pol ∧
    (∀ j, (u.u.P j).1 ≫ Hom.m θ = (v.u.P j).1) ∧ ∀ s, (u.Q s).1 ≫ Hom.m θ = (v.Q s).1

theorem IsObjectIso₂.nbc {u v : NaiveModuliObject₃ i T} {θ : Hom v.X u.X} (h : IsObjectIso₂ v u θ) : IsBaseChangeUpToBundles (RingHom.id T) u v (Hom.m θ) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨_root_.UnitaryShimuraModels.Hf.isBaseChange_of_isIso θ, fun b => congrArg Hom.m (h1 b), h2,
    fun j => by rw [_root_.UnitaryShimuraModels.Hf.specMap_ringHom_id₅, Category.id_comp]; exact h3 j,
    fun s => by rw [_root_.UnitaryShimuraModels.Hf.specMap_ringHom_id₅, Category.id_comp]; exact h4 s⟩

theorem rep_move {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j) {T : Type} [CommRing T] [IsNoetherianRing T]
    {s : c.O₀ →+* T} {z : Sp T ⟶ J.C} {u u' v v' : NaiveModuliObject₃ c.i T} {θ : Hom u.X v.X} {θ' : Hom u'.X v'.X}
    (h : IsObjectIso₂ u v θ) (h' : IsObjectIso₂ u' v' θ') {ψ : Hom v.X v'.X} {ψ' : Hom u.X u'.X}
    (e : Hom.m ψ' ≫ Hom.m θ' = Hom.m θ ≫ Hom.m ψ) (r : J.Rep s z v v' ψ) : J.Rep s z u u' ψ' := by
  have := J.bc (RingHom.id T) u u' ψ' (Hom.m θ) (Hom.m θ') r h.nbc h'.nbc e
  rwa [RingHom.id_comp, _root_.UnitaryShimuraModels.Hf.specMap_ringHom_id₅, Category.id_comp] at this

theorem linear_of_inverse {X Y : AbS T g} {O : Type} [Ring O] {a : O →+* End X} {b : O →+* End Y} {θ : Hom X Y} {ι : Hom Y X}
    (h₁ : Hom.m ι ≫ Hom.m θ = 𝟙 _) (h₂ : Hom.m θ ≫ Hom.m ι = 𝟙 _) (h : IsOrderLinearHom a b θ) : IsOrderLinearHom b a ι := fun c => by
  have e := congrArg Hom.m (h c)
  simp only [Hom.comp_m] at e
  apply Hom.ext'
  simp only [Hom.comp_m]
  symm
  calc Hom.m ι ≫ Hom.m (End.h (a c)) = Hom.m ι ≫ (Hom.m (End.h (a c)) ≫ Hom.m θ) ≫ Hom.m ι := by
        rw [Category.assoc, h₂, Category.comp_id]
    _ = Hom.m (End.h (b c)) ≫ Hom.m ι := by
        rw [e, Category.assoc, reassoc_of% h₁]

theorem loc_move {Q V U : SmallScheme₄} {R : Type} [CommRing R] (fQ : Q ⟶ Sp R) (fU : U ⟶ Sp R) (a : Q ⟶ V) (ι : V ⟶ U) (θ : U ⟶ V)
    (cv : _root_.UnitaryShimuraModels.Cl.Pic V) (cu : _root_.UnitaryShimuraModels.Cl.Pic U) (t : _root_.UnitaryShimuraModels.Cl.Pic Q) (h : ι ≫ θ = 𝟙 _) (w : (a ≫ ι) ≫ fU = fQ)
    (c1 : _root_.UnitaryShimuraModels.Cl.pbc θ cv - cu ∈ _root_.UnitaryShimuraModels.Cl.Loc fU) (c2 : _root_.UnitaryShimuraModels.Cl.pbc a cv - t ∈ _root_.UnitaryShimuraModels.Cl.Loc fQ) :
    _root_.UnitaryShimuraModels.Cl.pbc (a ≫ ι) cu - t ∈ _root_.UnitaryShimuraModels.Cl.Loc fQ := by
  have c3 := _root_.UnitaryShimuraModels.Cl.picPullback_mem_loc_of_mem_loc fQ (a ≫ ι) (𝟙 _) (by rw [Category.comp_id, w]) c1
  have c4 := sub_mem c2 c3
  rw [map_sub, _root_.UnitaryShimuraModels.Cl.picPullback_comp, Category.assoc, h, Category.comp_id] at c4
  convert c4 using 1
  abel

theorem pt_move {Q S S' V U : SmallScheme₄} (x : S' ⟶ Q) (a : Q ⟶ V) (ι : V ⟶ U) (θ : U ⟶ V) (e : S' ⟶ S) (y : S ⟶ V)
    (y' : S ⟶ U) (h : θ ≫ ι = 𝟙 _) (l : y' ≫ θ = y) (ha : x ≫ a = e ≫ y) : x ≫ a ≫ ι = e ≫ y' := by
  rw [← Category.assoc, ha, Category.assoc, ← l, Category.assoc, h, Category.comp_id]

theorem isLevelImageBy_comp_inverse {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} {q : InfiniteLevelPoint₃ D s} {u v : NaiveModuliObject₃ i Ω} {θ : Hom u.X v.X}
    {ϑ : Hom q.X v.X} {ι : Hom v.X u.X} (h : IsObjectIso₂ u v θ) (h₁ : Hom.m ι ≫ Hom.m θ = 𝟙 _)
    (h₂ : Hom.m θ ≫ Hom.m ι = 𝟙 _) (a : IsLevelImageBy i q v ϑ) : IsLevelImageBy i q u (Hom.comp ι ϑ) := by
  obtain ⟨h0, l1, l2, l3, l4⟩ := h
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  have c1 := (_root_.UnitaryShimuraModels.Cl.locIso_iff u.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ v.u.pol_isInvertible) u.u.pol_isInvertible).1 l2
  have c2 := (_root_.UnitaryShimuraModels.Cl.locIso_iff q.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ v.u.pol_isInvertible)
    (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower q.inv _)).1 a2
  have : IsIso (Hom.m ι) := ⟨Hom.m θ, h₁, h₂⟩
  refine ⟨by rw [Hom.comp_m]; infer_instance, _root_.UnitaryShimuraModels.HeckeRelationCalculus.oLinear_comp a1 (linear_of_inverse h₁ h₂ l1),
    (_root_.UnitaryShimuraModels.Cl.locIso_iff q.X.f (_root_.UnitaryShimuraModels.Cl.invertible_pullback _ u.u.pol_isInvertible) (_root_.UnitaryShimuraModels.Cl.invertible_tensorPower q.inv _)).2 ?_,
    fun j => ?_, fun r => ?_⟩
  · rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ v.u.pol_isInvertible] at c1 c2
    rw [_root_.UnitaryShimuraModels.Cl.cl_pullback₂ _ u.u.pol_isInvertible]
    exact loc_move q.X.f u.X.f (Hom.m ϑ) (Hom.m ι) (Hom.m θ) _ _ _ h₁ (by rw [Category.assoc, Hom.over, Hom.over]) c1 c2
  · exact pt_move _ (Hom.m ϑ) (Hom.m ι) (Hom.m θ) _ _ _ h₂ (l3 j) (a3 j)
  · exact pt_move _ (Hom.m ϑ) (Hom.m ι) (Hom.m θ) _ _ _ h₂ (l4 r) (a4 r)

theorem move {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme₂ c w j) {Ω : Type} [Field Ω] {s : c.O₀ →+* Ω}
    {z : Sp Ω ⟶ J.C} {q q' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)} {m : ℕ} {δ : c.D.G} {u u' v v' : NaiveModuliObject₃ c.i Ω} {ψ : Hom v.X v'.X}
    (e : u.Iso v) (e' : u'.Iso v') (a : IsAttachedIsogeny₂ m δ q q' v v' ψ) (r : J.Rep s z v v' ψ) :
    ∃ ψ' : Hom u.X u'.X, IsAttachedIsogeny₂ m δ q q' u u' ψ' ∧ J.Rep s z u u' ψ' := by
  obtain ⟨θ, hθ⟩ := e
  obtain ⟨θ', hθ'⟩ := e'
  have h : IsObjectIso₂ u v θ := hθ
  have h' : IsObjectIso₂ u' v' θ' := hθ'
  have := h.1
  have := h'.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ι', hι'⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ'
  obtain ⟨ϑ, ϑ', b, b', f⟩ := a
  have k₁ : Hom.m ι ≫ Hom.m θ = 𝟙 _ := by simp [hι]
  have k₂ : Hom.m θ ≫ Hom.m ι = 𝟙 _ := by simp [hι]
  have k₁' : Hom.m ι' ≫ Hom.m θ' = 𝟙 _ := by simp [hι']
  have k₂' : Hom.m θ' ≫ Hom.m ι' = 𝟙 _ := by simp [hι']
  refine ⟨Hom.comp ι' (Hom.comp ψ θ), ⟨Hom.comp ι ϑ, Hom.comp ι' ϑ', isLevelImageBy_comp_inverse h k₁ k₂ b, isLevelImageBy_comp_inverse h' k₁' k₂' b', fun y => ?_⟩,
    rep_move J h h' (by simp [hι']) r⟩
  have k : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) (x : v.X.Pt t), Hom.app θ t (Hom.app ι t x) = x := fun t x =>
    Subtype.ext (by simp [hι])
  simp only [Hom.comp_app, k]
  rw [f y]

end CorrespondencePointTransport
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace TypeSetDoubleCoset
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG

theorem exists_doubleCoset_eq_of_mem_tset {E : Type} [Field E] [NumberField E] {w : AutomorphyLiftingStatement.Pl E} {N j : ℕ} {a b : UnitarySimilitudeShimura.GLw w N}
    (h : a ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w N j) (h' : b ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ w N j) :
    ∃ x ∈ UnitarySimilitudeShimura.KOs w N, ∃ y ∈ UnitarySimilitudeShimura.KOs w N, b = x * a * y := by
  obtain ⟨p, hp, q, hq, t, ht, e⟩ := h
  obtain ⟨p', hp', q', hq', t', ht', e'⟩ := h'
  have ht0 : t ≠ 0 := fun h0 => by rw [h0, map_zero] at ht; exact WithZero.zero_ne_coe ht
  have ht0' : t' ≠ 0 := fun h0 => by rw [h0, map_zero] at ht'; exact WithZero.zero_ne_coe ht'
  have v1 : Valued.v (t' / t) = 1 := by rw [map_div₀, ht, ht', div_self (by simp)]
  have v2 : Valued.v (t / t') = 1 := by rw [map_div₀, ht, ht', div_self (by simp)]
  let d : UnitarySimilitudeShimura.GLw w N := ⟨Matrix.diagonal fun i : Fin N => if i.val < j then t' / t else 1,
    Matrix.diagonal fun i : Fin N => if i.val < j then t / t' else 1,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      split_ifs <;> field_simp,
    by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
      split_ifs <;> field_simp⟩
  have hd : d ∈ UnitarySimilitudeShimura.KOs w N := by
    rw [UnitarySimilitudeShimura.LocalHeckeLift.mem_kos]
    have key : ∀ (x : DefiniteUnitaryGroup.Ew E w) , Valued.v x = 1 → ∀ a b : Fin N,
        Valued.v (Matrix.diagonal (fun i : Fin N => if i.val < j then x else 1) a b) ≤ 1 := fun x hx a b => by
      rw [Matrix.diagonal_apply]
      split_ifs <;> simp [hx]
    exact ⟨key _ v1, key _ v2⟩
  have ka := (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos p).2 hp
  have kb := (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos q).2 hq
  have ka' := (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos p').2 hp'
  have kb' := (UnitarySimilitudeShimura.LocalHeckeLift.mem_kos q').2 hq'
  refine ⟨p' * p⁻¹, mul_mem ka' (inv_mem ka), q⁻¹ * d * q', mul_mem (mul_mem (inv_mem kb) hd) kb', Units.ext ?_⟩
  have hDD : (Matrix.diagonal fun i : Fin N => if i.val < j then t' else 1) =
      (Matrix.diagonal fun i : Fin N => if i.val < j then t else 1) * d.val := by
    show _ = _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
    split_ifs <;> field_simp
  have hp1 : (p⁻¹).val * p.val = 1 := by rw [← Units.val_mul]; simp
  have hq1 : q.val * (q⁻¹).val = 1 := by rw [← Units.val_mul]; simp
  simp only [Units.val_mul]
  rw [e, e', hDD]
  calc _ = p'.val * ((p⁻¹).val * p.val) * (Matrix.diagonal fun i : Fin N => if i.val < j then t else 1) *
        (q.val * (q⁻¹).val) * d.val * q'.val := by rw [hp1, hq1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end TypeSetDoubleCoset
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG CorrespondencePointTransport TypeSetDoubleCoset

theorem heckeCorrGeometricPoints_of (hD : IsogenyLatticeDictionary₂) (hO : ObjAt) (hR : RelCalc) (hA : Act) (hE : Entry) (hL : LevelStructureCalculus) : HeckeCorrGeometricPoints := by
  intro c w j J E _ _ v lw Ω _ _ _ s h1 h4 hinj δ hδ
  have hdis : IsUnit ((s.comp c.s₀) c.D.dis) := c.ok.2.2.map s
  obtain ⟨d1, -, d3, d4, d5, d6⟩ := hD c.k c.D c.i c.L w E v lw Ω (s.comp c.s₀) j c.hn c.ht c.hm hdis h1 h4
  obtain ⟨r1, r2, r3, -, -, -⟩ := hR c.k c.D Ω (s.comp c.s₀)
  obtain ⟨l1, -, l3⟩ := hL c.k c.D Ω (s.comp c.s₀) c.i hdis
  have ad : ∀ {x : Sp Ω ⟶ c.S.X} {u : NaiveModuliObject₃ c.i Ω}, c.At s x u → u.Adm (s.comp c.s₀) :=
    fun {x u} h => (c.S.adm s u hinj).1 ⟨x, h⟩
  have ie : ∀ {x : Sp Ω ⟶ c.S.X} {u v : NaiveModuliObject₃ c.i Ω}, c.At s x u → c.At s x v → u.Iso v :=
    fun {x u v} h h' => (c.S.pt_iff s u v).1 (Eq.trans (Eq.symm h) h')
  have pe : ∀ (a b : c.D.G) (z z' : Sp Ω ⟶ J.C) (p p' q q' : InfiniteLevelPoint₃ c.D (s.comp c.s₀)), IsPt J s a z p p' →
      IsPt J s b z' q q' → (z = z' ↔ ∃ e ∈ c.i.K, Rel e p q ∧ a⁻¹ * e * b ∈ c.i.K) := by
    rintro a b z z' p p' q q' ⟨ra, u, u', φ, aa, Ra⟩ ⟨rb, v₁, v₂, ψ, ab, Rb⟩
    obtain ⟨θ₁, θ₂, b₁, b₂, -⟩ := id aa
    obtain ⟨θ₃, θ₄, b₃, b₄, -⟩ := id ab
    constructor
    · rintro rfl
      obtain ⟨ψ', a3, R3⟩ := move J (ie (J.at₂ Ra) (J.at₂ Rb)) (ie (J.at₁ Ra) (J.at₁ Rb)) ab Rb
      exact (d6 p p' q q' u u' φ ψ' a b ra rb aa a3).1 ((J.eq_iff Ra R3).1 rfl)
    · rintro ⟨e, he, re, hb⟩
      have i1 : u.Iso v₁ := (l3 p q u v₁ ⟨θ₁, b₁⟩ ⟨θ₃, b₃⟩).2 ⟨e, he, re⟩
      have i2 : u'.Iso v₂ := (l3 p' q' u' v₂ ⟨θ₂, b₂⟩ ⟨θ₄, b₄⟩).2
        ⟨_, hb, r2 _ _ _ _ _ (r2 _ _ _ _ _ (r3 _ _ _ ra) re) rb⟩
      obtain ⟨ψ', a3, R3⟩ := move J i1 i2 ab Rb
      exact (J.eq_iff Ra R3).2 ((d6 p p' q q' u u' φ ψ' a b ra rb aa a3).2 ⟨e, he, re, hb⟩)
  have ex : ∀ δ₀ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∀ p p', Rel (lw.inc δ₀) p p' → ∃ z, IsPt J s (lw.inc δ₀) z p p' := by
    intro δ₀ h₀ p p' r
    obtain ⟨u, lu⟩ := hE c.k c.D Ω (s.comp c.s₀) c.i p
    obtain ⟨u', lu'⟩ := hE c.k c.D Ω (s.comp c.s₀) c.i p'
    obtain ⟨φ, a⟩ := d3 p p' u u' δ₀ h₀ r lu lu'
    obtain ⟨x, hx⟩ := (c.S.adm s u hinj).2 ((l1 u).2 ⟨p, lu⟩)
    obtain ⟨x', hx'⟩ := (c.S.adm s u' hinj).2 ((l1 u').2 ⟨p', lu'⟩)
    obtain ⟨z, rz⟩ := J.gen s x x' u u' φ hinj hx hx' (d4 p p' u u' φ δ₀ h₀ r a)
    exact ⟨z, r, u, u', φ, a, rz⟩
  have ofp : ∀ (z : Sp Ω ⟶ J.C) p, c.IsImageOfInfiniteLevelPoint s p (z ≫ J.c₂) → ∃ δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v 4 j, ∃ p', IsPt J s (lw.inc δ') z p p' := by
    rintro z p ⟨u, lp, au⟩
    have ov : (z ≫ J.c₂) ≫ c.S.f = spm s := (hO c).2.1 Ω s _ u au
    obtain ⟨u', au'⟩ := (hO c).1 Ω s (z ≫ J.c₁) (by rw [Category.assoc, J.ov, ← Category.assoc, ov])
    obtain ⟨φ, rz⟩ := J.ex s z u u' au au'
    obtain ⟨δ', h', p', r, a⟩ := d5 p u u' φ lp (ad au') (J.typ rz)
    exact ⟨δ', h', p', r, u, u', φ, a, rz⟩
  refine ⟨fun p p' r => ?_, ?_, fun z hz => ?_, ofp, fun δ' _ z z' p p' q q' a b => pe _ _ _ _ _ _ _ _ a b⟩
  · obtain ⟨z, hz⟩ := ex δ hδ p p' r
    exact ⟨z, hz, fun y hy => (pe _ _ _ _ _ _ _ _ hy hz).2 ⟨1, one_mem _, r1 p, by
      rw [mul_one, inv_mul_cancel]; exact one_mem _⟩⟩
  · rintro z p p' ⟨-, u, u', φ, ⟨θ, θ', b₁, b₂, -⟩, rz⟩
    exact ⟨⟨u, ⟨θ, b₁⟩, J.at₂ rz⟩, ⟨u', ⟨θ', b₂⟩, J.at₁ rz⟩⟩
  · obtain ⟨u, au⟩ := (hO c).1 Ω s (z ≫ J.c₂) (by rw [Category.assoc]; exact hz)
    obtain ⟨p, lp⟩ := (l1 u).1 (ad au)
    obtain ⟨δ', hδ', p₁, pt⟩ := ofp z p ⟨u, lp, au⟩
    obtain ⟨x, hx, y, hy, e⟩ := exists_doubleCoset_eq_of_mem_tset hδ' hδ
    obtain ⟨q, rq⟩ := hA c.k c.D Ω (s.comp c.s₀) p (lw.inc x⁻¹) hdis
    obtain ⟨q', rq'⟩ := hA c.k c.D Ω (s.comp c.s₀) q (lw.inc δ) hdis
    obtain ⟨z₂, pt₂⟩ := ex δ hδ q q' rq'
    have ee : (lw.inc δ')⁻¹ * lw.inc x⁻¹ * lw.inc δ = lw.inc y := by
      rw [e, map_mul, map_mul, map_inv]; group
    have := (pe _ _ _ _ _ _ _ _ pt pt₂).2 ⟨lw.inc x⁻¹, (d1 _).2 (inv_mem hx), rq, by rw [ee]; exact (d1 _).2 hy⟩
    exact ⟨q, q', this ▸ pt₂⟩

end MiddleDegreeVanishing.HeckeCorrespondence
end
end
