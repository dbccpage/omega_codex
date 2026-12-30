import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points.UnionOfGoodReductions
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points.Conjugates
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Points.Boundedness
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Fields
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.LocalModels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve
open Transfer Points

variable {p g : ℕ} {P : ProfiniteGrp.{0}} {𝒳 𝒴 : GenericCurve g P} {N : OpenNormalSubgroup P}
  {w : Point 𝒳.K} {v : Point 𝒴.K} {X Y : MarkedCurve g P}

theorem LocalModel.mapsTo_iff_presentation (M : 𝒳.LocalModel N) (σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K) :
    (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N) ↔
      Nonempty ((𝒴.curve.level N).Presentation (M.fibre (σ.toAlgHom.comp M.embed))) := by
  rw [M.presentation.mapsTo_iff M.chart.isStable.pos, Cover.map_map]
  rfl

abbrev LocalModel.conjugate (M : 𝒳.LocalModel N) {σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K}
    (h : (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N)) : 𝒴.LocalModel N :=
  ⟨M.toSlice, σ.toAlgHom.comp M.embed, σ.injective.comp M.injective, ((M.mapsTo_iff_presentation σ).1 h).some⟩

variable (hg : 2 ≤ g)
include hg

variable (𝒳 N) in
theorem isGalois_over_moduliField : IsGalois (𝒳.moduliField N) 𝒳.K :=
  have := 𝒳.isAlgebraic_moduliField N hg
  have : Normal (𝒳.moduliField N) 𝒳.K := ⟨fun _ => IsAlgClosed.splits _⟩
  {}

theorem mapsTo_restrictScalars (σ : 𝒳.K ≃ₐ[𝒳.moduliField N] 𝒳.K) :
    (𝒳.curve.level N).MapsTo (σ.restrictScalars Qbar : 𝒳.K →+* 𝒳.K) (𝒳.curve.level N) :=
  (𝒳.mapsTo_iff_fixes N hg _).2 fun a ha => σ.commutes ⟨a, ha⟩

theorem mapsTo_iff_eqOn {σ τ : 𝒳.K ≃ₐ[Qbar] 𝒴.K} (h : (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N)) :
    (𝒳.curve.level N).MapsTo (τ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N) ↔ ∀ a ∈ 𝒳.moduliField N, τ a = σ a := by
  refine .trans ⟨fun h' => h'.trans (h.symm (σ := σ.toRingEquiv)), fun h' => ?_⟩
    ((𝒳.mapsTo_iff_fixes N hg (τ.trans σ.symm)).trans (forall₂_congr fun _ _ => σ.symm_apply_eq))
  convert h'.trans h
  exact RingHom.ext fun a => (σ.apply_symm_apply (τ a)).symm

theorem LocalModel.exists_mapsTo_of_reduction (M : 𝒳.LocalModel N) {t : M.A →ₐ[Qbar] Qbar} (ht : t M.boundary ≠ 0)
    {C : GaloisCurve Qbar g (Deck N)} (j : C.Presentation (M.fibre t)) (r : (𝒴.curve.level N).Reduction v.trait C) :
    ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K, (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N) ∧
      ∀ a, σ (M.embed a) ∈ v.ring ∧ v (σ (M.embed a)) = t a := by
  obtain ⟨η, hv, hη, ⟨j'⟩⟩ := exists_presentation_generic hg r ht j
  obtain ⟨σ, rfl⟩ := exists_algEquiv_comp
    ((M.isGeneric_iff hg ((map_ne_zero_iff _ M.injective).2 M.boundary_ne_zero) M.presentation).1
      ((𝒳.curve.isGeneric_level_iff N Qbar).2 𝒳.isGeneric))
    ((M.isGeneric_iff hg hη j').1 ((𝒴.curve.isGeneric_level_iff N Qbar).2 𝒴.isGeneric))
  exact ⟨σ, (M.mapsTo_iff_presentation σ).2 ⟨j'⟩, hv⟩

theorem Specialization.mapsTo_iff_presentation (r : 𝒳.Specialization w X) {M : 𝒳.LocalModel N} {t}
    (ht : M.HasCentre w t) {C : GaloisCurve Qbar g (Deck N)} :
    (X.toProCurve.level N).MapsTo (.id _) C ↔ Nonempty (C.Presentation (M.fibre t)) := by
  obtain ⟨-, j, -⟩ := r.exists_presentation hg ht
  rw [j.mapsTo_iff M.chart.isStable.pos, Cover.map_id]

theorem Specialization.exists_mapsTo {𝒴 : GenericCurve g P} {v} (r : 𝒳.Specialization w X)
    (r' : 𝒴.Specialization v Y) (h : (X.toProCurve.level N).MapsTo (.id _) (Y.toProCurve.level N))
    {M : 𝒳.LocalModel N} {t} (ht : M.HasCentre w t) : ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K,
      (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N) ∧
      ∀ a, σ (M.embed a) ∈ v.ring ∧ v (σ (M.embed a)) = t a :=
  M.exists_mapsTo_of_reduction hg (r.exists_presentation hg ht).1 ((r.mapsTo_iff_presentation hg ht).1 h).some
    (r'.exists_reduction N).choose

theorem exists_forall_mapsTo
    (h : ∀ N, ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K, (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N)) :
    ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K, ∀ N, (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N) := by
  choose σ hσ using h
  have hle {N N'} (h : N' ≤ N) : ∀ a ∈ 𝒳.moduliField N, σ N' a = σ N a :=
    (mapsTo_iff_eqOn hg (hσ N)).1 (ProCurve.mapsTo_of_le (σ := (σ N').toRingEquiv) h (hσ N'))
  have := 𝒳.isGalois_over_moduliField (baseLevel P) hg
  have := Nonempty.intro (baseLevel P)
  let S (N) : Set (𝒳.K ≃ₐ[𝒳.moduliField (baseLevel P)] 𝒳.K) :=
    {τ | ∀ a ∈ 𝒳.moduliField N, σ (baseLevel P) (τ a) = σ N a}
  have hS (N) : IsClosed (S N) := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_biInter fun a _ => ((isLocallyConstant_apply _ a).comp _).isClosed_fiber _
  have hm : Monotone S := fun N' N h τ hτ a ha => (hτ a (𝒳.moduliField_antitone h ha)).trans (hle h a ha)
  obtain ⟨τ, hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S hm.directed_ge
    (fun N => ⟨.ofRingEquiv (f := ((σ N).trans (σ (baseLevel P)).symm).toRingEquiv)
      fun a => (σ _).symm_apply_eq.2 (hle (N := baseLevel P) (fun _ _ => trivial) a a.2),
      fun a _ => (σ _).apply_symm_apply _⟩)
    (fun N => (hS N).isCompact) hS
  exact ⟨(τ.restrictScalars Qbar).trans (σ (baseLevel P)), fun N => (mapsTo_iff_eqOn hg (hσ N)).2 (Set.mem_iInter.1 hτ N)⟩

def HasSmoothFibre (𝒳 : GenericCurve g P) {L : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Qbar L]
    (C : GaloisCurve L g (Deck N)) : Prop :=
  ∃ (M : 𝒳.LocalModel N) (η : M.A →ₐ[Qbar] L), η M.boundary ≠ 0 ∧ Nonempty (C.Presentation (M.fibre η))

variable (𝒳 N) in
theorem exists_hasSmoothFibre : ∃ C : GaloisCurve Qbar g (Deck N), 𝒳.HasSmoothFibre C := by
  obtain ⟨M, -⟩ := 𝒳.exists_localModel N (Classical.arbitrary _) hg
  obtain ⟨-, t, -, ht, -⟩ := exists_centre_ne_zero ((map_ne_zero_iff _ M.injective).2 M.boundary_ne_zero) Set.finite_empty
  exact (isSmooth_fibre ht).exists_galoisCurve.imp fun _ h => ⟨M, t, ht, h⟩

section fibres
variable {L : Type} [Field L] [IsAlgClosed L] [CharZero L] [Algebra Qbar L]

theorem HasSmoothFibre.exists_mapsTo {C : GaloisCurve L g (Deck N)} (h : 𝒳.HasSmoothFibre C) (h' : 𝒴.HasSmoothFibre C) :
    ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K, (𝒳.curve.level N).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level N) := by
  obtain ⟨M, η, hη, ⟨j⟩⟩ := h
  obtain ⟨M', η', -, ⟨j'⟩⟩ := h'
  obtain ⟨T, hT, H⟩ := exists_finite_centre η'
  obtain ⟨z, t, hz, ht, h⟩ := exists_centre_ne_zero hη hT
  obtain ⟨t', hz'⟩ := H z h
  obtain ⟨C₀, ⟨j₀⟩⟩ := (isSmooth_fibre ht).exists_galoisCurve
  obtain ⟨r⟩ := nonempty_reduction hz (isSmooth_fibre ht) j j₀
  obtain ⟨ht', j₀', -⟩ := exists_presentation_special hg hz' j' r
  obtain ⟨v, hv⟩ := M'.exists_hasCentre t'
  obtain ⟨r'⟩ := nonempty_reduction hv (isSmooth_fibre ht') M'.presentation j₀'
  exact (M.exists_mapsTo_of_reduction hg ht j₀ r').imp fun _ h => h.1

theorem HasSmoothFibre.generize {R : Type} [CommRing R] [Algebra Qbar R] {n : ℕ} {W : Cover (Deck N) n R}
    {η : R →ₐ[Qbar] L} {t : R →ₐ[Qbar] Qbar} {C₀ : GaloisCurve Qbar g (Deck N)} (h : 𝒳.HasSmoothFibre C₀)
    (hη : ∀ a, η a = 0 → t a = 0) (hW : (W.map (t : R →+* Qbar)).IsSmooth g)
    (j₀ : C₀.Presentation (W.map (t : R →+* Qbar))) : (W.map (η : R →+* L)).IsSmooth g ∧
      ∀ C : GaloisCurve L g (Deck N), C.Presentation (W.map (η : R →+* L)) → 𝒳.HasSmoothFibre C := by
  obtain ⟨z, hz⟩ := Point.exists_of_specializes η t hη
  obtain ⟨M, u, hu, ⟨j₁⟩⟩ := h
  refine ⟨?_, fun C j => ⟨M, (exists_presentation_generic hg (nonempty_reduction hz hW j j₀).some hu j₁).imp
    fun _ h => h.2⟩⟩
  obtain ⟨ψ, rfl, rfl⟩ := (z.exists_lift_trait_iff η t).2 hz
  rw [AlgHom.comp_toRingHom, ← Cover.map_map] at hW ⊢
  exact (isSmooth_of_isLocalHom _ hW).map _

end fibres

variable (P) in
theorem exists_finite_invariant : ∃ (I : Type) (_ : Finite I) (c : GenericCurve g P → I), ∀ 𝒳 𝒴, c 𝒳 = c 𝒴 →
    ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K, (𝒳.curve.level (baseLevel P)).MapsTo (σ : 𝒳.K →+* 𝒴.K) (𝒴.curve.level _) := by
  obtain ⟨R, _, _, _, V, hV⟩ := exists_bounded_family Qbar (Deck (baseLevel P)) g (2 * g + 3)
  choose C hC using fun 𝒳 : GenericCurve g P => 𝒳.exists_hasSmoothFibre (baseLevel P) hg
  choose W hW j using fun 𝒳 => (C 𝒳).exists_presentation_of_le hg le_rfl
  choose t ht using fun 𝒳 => hV _ (hW 𝒳)
  obtain rfl := funext ht
  choose I hI hle using fun 𝒳 => have := RingHom.ker_isPrime (t 𝒳)
    Ideal.exists_minimalPrimes_le (bot_le (a := RingHom.ker (t 𝒳)))
  refine ⟨minimalPrimes R, minimalPrimes.finite_of_isNoetherianRing R, fun 𝒳 => ⟨I 𝒳, hI 𝒳⟩, fun 𝒳 𝒴 h => ?_⟩
  have := (hI 𝒳).1.1
  obtain ⟨L, _, _, _, _, η, hη, -⟩ := exists_geometricGenericPoint (R ⧸ I 𝒳)
  have H (𝒵) (h : I 𝒳 = I 𝒵) := (hC 𝒵).generize hg (η := η.comp (Ideal.Quotient.mkₐ Qbar _))
    (fun a ha => hle 𝒵 (h.le (Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero_iff η hη).1 ha)))) (hW 𝒵) (j 𝒵).some
  obtain ⟨C', ⟨j'⟩⟩ := (H 𝒳 rfl).1.exists_galoisCurve
  exact ((H 𝒳 rfl).2 C' j').exists_mapsTo hg ((H 𝒴 (congrArg Subtype.val h)).2 C' j')

variable [Rigidity.RiemannExistence] (hP : IsProSurfaceGroup p g P)
include hP

omit hg in
theorem exists_proCurve_of_baseLevel {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (C : GaloisCurve K g (Deck (baseLevel P))) : ∃ X : ProCurve K g P, C.MapsTo (.id K) (X.level _) := by
  obtain ⟨X, ⟨e⟩⟩ := ProCurve.exists_base_equiv K hP C.F <| by
    simpa only [Nat.card_unique, Nat.cast_one, one_mul, sub_left_inj, Nat.cast_inj] using C.genus_eq
  have h : X.base = (X.inclusion (baseLevel P)).fieldRange := SetLike.ext fun y =>
    .trans (a := ∀ γ : P, γ • y = y) ⟨fun h γ _ => h γ, fun h γ => h γ trivial⟩ (X.mem_range_inclusion _).symm
  exact ⟨X, GaloisCurve.mapsTo_id_iff.2 ⟨e.trans ((IntermediateField.equivOfEq h).trans
    (AlgEquiv.ofInjectiveField (X.inclusion _)).symm), fun γ f => by rw [Subsingleton.elim γ 1, one_smul, one_smul]⟩⟩

variable (X) in
theorem exists_specialization : ∃ (𝒳 : GenericCurve g P) (w : _), Nonempty (𝒳.Specialization w X) := by
  obtain ⟨S, h₀, j₀⟩ := (X.toProCurve.level (baseLevel P)).exists_slice hg
  have hb : S.boundary = 1 := Finset.prod_eq_one fun e => (e.cast h₀).elim0
  obtain ⟨K, _, _, _, _, η, hη⟩ := exists_geometricGenericPoint S.A
  have hs : η S.boundary ≠ 0 := by simp [hb]
  obtain ⟨C, ⟨j⟩⟩ := (isSmooth_fibre hs).exists_galoisCurve
  obtain ⟨Z, hZ⟩ := exists_proCurve_of_baseLevel hP C
  rw [j.mapsTo_iff S.chart.isStable.pos, Cover.map_id] at hZ
  obtain ⟨j⟩ := hZ
  let 𝒳 : GenericCurve g P := ⟨K, Z, (Z.isGeneric_level_iff _ Qbar).1 ((S.isGeneric_iff hg hs j).2 hη)⟩
  let M : 𝒳.LocalModel (baseLevel P) := ⟨S, η, hη.1, j⟩
  obtain ⟨w, hw⟩ := M.exists_hasCentre S.centre
  obtain ⟨Y, ⟨r⟩⟩ := (LocalModel.exists_specialization_iff hg hw).2 (show S.centre S.boundary ≠ 0 by simp [hb])
  obtain ⟨α, hα, -⟩ := (ProCurve.mapsTo_iff (σ := .refl Qbar) hP).1 ((r.mapsTo_iff_presentation hg hw).2 j₀)
  obtain ⟨e, he⟩ := MarkedCurve.toProCurve_induces.1 hα
  exact ⟨𝒳.twist α, w, r.nonempty_twist he⟩

theorem Specialization.exists_induces [Fact p.Prime] {𝒴 : GenericCurve g P} {v} (r : 𝒳.Specialization w X)
    (r' : 𝒴.Specialization v X) : ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K, 𝒳.curve.Induces 𝒴.curve (.refl P) σ.toRingEquiv := by
  refine (exists_forall_mapsTo hg fun N => ?_).imp fun σ h => (ProCurve.induces_refl_iff hP hg).2 h
  obtain ⟨M, hM⟩ := 𝒳.exists_localModel N w hg
  exact (r.exists_mapsTo hg r' (.refl _) hM).imp fun _ h => h.1

theorem Specialization.exists_induces_of_induces [Fact p.Prime] {𝒴 : GenericCurve g P} {v e α}
    (r : 𝒳.Specialization w X) (r' : 𝒴.Specialization v Y) (h : X.Induces Y e α (.refl Qbar)) :
    ∃ σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K, 𝒳.curve.Induces 𝒴.curve α σ.toRingEquiv :=
  let ⟨σ, hσ⟩ := (r.nonempty_twist h).some.exists_induces hg hP r'
  ⟨σ, (𝒳.induces_twist α).trans hσ⟩

theorem exists_components : ∃ (r : ℕ) (𝒳 : Fin r → GenericCurve g P), ∀ 𝒴 : GenericCurve g P,
    ∃! i, ∃ (α : _) (σ : (𝒳 i).K ≃ₐ[Qbar] 𝒴.K), (𝒳 i).curve.Induces 𝒴.curve α σ.toRingEquiv := by
  let s : Setoid (GenericCurve g P) :=
    ⟨fun 𝒳 𝒴 => ∃ (α : _) (σ : 𝒳.K ≃ₐ[Qbar] 𝒴.K), 𝒳.curve.Induces 𝒴.curve α σ.toRingEquiv,
      fun _ => ⟨_, .refl, .refl _⟩, fun ⟨_, σ, h⟩ => ⟨_, σ.symm, h.symm⟩,
      fun ⟨_, σ, h⟩ ⟨_, τ, h'⟩ => ⟨_, σ.trans τ, h.trans h'⟩⟩
  obtain ⟨I, _, c, hc⟩ := exists_finite_invariant P hg
  have : Finite (Quotient s) := .of_injective (fun x => c x.out) fun x y h => by
    obtain ⟨σ, hσ⟩ := hc _ _ h
    obtain ⟨α, hα, -⟩ := (ProCurve.mapsTo_iff (σ := σ.toRingEquiv) hP).1 hσ
    exact Quotient.out_equiv_out.1 ⟨α, σ, hα⟩
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient s)
  exact ⟨r, fun i => (e.symm i).out, fun 𝒴 =>
    (existsUnique_congr fun _ => Quotient.eq_mk_iff_out).1 (e.symm.bijective.existsUnique ⟦𝒴⟧)⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.GenericCurve
