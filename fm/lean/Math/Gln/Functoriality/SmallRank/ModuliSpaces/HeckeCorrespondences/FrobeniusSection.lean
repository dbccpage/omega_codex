import Gln.Functoriality.SmallRank.ModuliSpaces.HeckeCorrespondences.LegsMonomorphism
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusFinite
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse orderActionOnPoints IsFrob)
open _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG
namespace FrobeniusSectionData
open TopCorrLegsMono IdempotentKernelIdeal

section
variable (c : Cy) {T : Type} [CommRing T]

theorem l_ring (ρ : c.κ →+* T) : (c.L.l : T) = 0 := by
  rw [← map_natCast ρ, SpecialFibrePullbackSquares.l_zero, map_zero]

theorem loc_hom {K : Type} [Field K] (ψ : c.κ →+* K) : IsLocalHom (ψ.comp c.sκ) := ⟨fun a ha => by
  have h1 : IsUnit (residue c.𝒪 (c.r a)) := by
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    have e : (ψ.comp c.sκ) a = 0 := by
      show ψ (residue c.𝒪 (c.r a)) = 0
      rw [h0, map_zero]
    rw [e] at ha
    exact not_isUnit_zero ha
  exact isUnit_of_map_unit c.r _ (isUnit_of_map_unit (residue c.𝒪) _ h1)⟩

section deg
variable [IsNoetherianRing T] [IsLocalRing T] (hK : LocalIsogenyCalculus₂) (hO : ObjAt)
include hK hO

theorem frobenius_degree_two_aux (K : Type) [Field K] [IsAlgClosed K] (π : T →+* K) (ρ : c.κ →+* T) {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T}
    (A : c.toCx.At (ρ.comp c.sκ) x u) (w : c.D.I) {X' : AbelianSchemeWithAction₂ c.D.O T c.D.g} (τ : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction u) X') : c.L.HasDegreeAtPlace w τ.F 2 := by
  have hl := l_ring c ρ
  have hlK : (c.L.l : K) = 0 := by rw [← map_natCast π, hl, map_zero]
  have hf : (spm π ≫ x) ≫ c.S.f = spm (π.comp (ρ.comp c.sκ)) := by
    rw [Category.assoc, (hO c.toCx).2.1 T _ x u A]
    exact (AbS.specMap_comp₂₈ _ _).symm
  obtain ⟨v, hv⟩ := (hO c.toCx).1 K _ _ hf
  obtain ⟨g, hg⟩ := ((hO c.toCx).2.2.1 T K _ π x u v A).1 hv
  obtain ⟨X'', a', hX⟩ := (hK.bc _ _ c.L c.D.g T K π).1 X'
  have ob : IsActionBaseChange₂ π (underlyingSchemeWithAction u) (underlyingSchemeWithAction v) g := ⟨hg.1, hg.2.1⟩
  obtain ⟨X₃, ⟨τ'⟩⟩ := (hK.tw _ _ c.L c.D.g K hlK).1 1 (underlyingSchemeWithAction v)
  obtain ⟨e', he, -, hF, -⟩ := ((hK.bc _ _ c.L c.D.g T K π).2 (underlyingSchemeWithAction u) X' X' (underlyingSchemeWithAction v) X'' X'' g a' a' ob hX hX).2.1 hl 1 τ X₃ τ'
  have hbc := (hK.bc _ _ c.L c.D.g T K π).2 (underlyingSchemeWithAction u) X' X' (underlyingSchemeWithAction v) X₃ X₃ g e' e' ob he he
  have qF := ((hK.tw _ _ c.L c.D.g T hl).2.2 1 (underlyingSchemeWithAction u) X' τ).1
  have qF' := ((hK.tw _ _ c.L c.D.g K hlK).2.2 1 (underlyingSchemeWithAction v) X₃ τ').1
  obtain ⟨d, hd⟩ := (hK.dg _ _ c.L c.D.g T w (underlyingSchemeWithAction u) X' X' τ.F qF).1
  have h1 := (hbc.2.2 τ.F τ'.F hF).2.2.2.1 w d inferInstance hd
  have : IsLocalHom (π.comp (ρ.comp c.sκ)) := loc_hom c (π.comp ρ)
  have h2 := (((hO c.toCx).2.2.2.2.2.2 K _ _ v hv) w).2 X₃ τ'
  obtain rfl := (hK.dg _ _ c.L c.D.g K w (underlyingSchemeWithAction v) X₃ X₃ τ'.F qF').2.1 d 2 h1 h2
  exact hd

theorem frobenius_degree_two (ρ : c.κ →+* T) {x : Sp T ⟶ c.S.X} {u : NaiveModuliObject₃ c.i T} (A : c.toCx.At (ρ.comp c.sκ) x u) (w : c.D.I)
    {X' : AbelianSchemeWithAction₂ c.D.O T c.D.g} (τ : c.L.FrobeniusTwist₂ 1 (underlyingSchemeWithAction u) X') : c.L.HasDegreeAtPlace w τ.F 2 :=
  frobenius_degree_two_aux c hK hO (AlgebraicClosure (ResidueField T))
    ((algebraMap (ResidueField T) (AlgebraicClosure (ResidueField T))).comp (residue T)) ρ A w τ

variable {w : c.D.I} (J : HeckeCorrespondenceScheme₂ c.toCx w 2)

theorem frobeniusType_of_killsFrobeniusKernel (ρ : c.κ →+* T) {z : Sp T ⟶ J.C} {u u' : NaiveModuliObject₃ c.i T} {φ : Hom u.X u'.X} (R : J.Rep (ρ.comp c.sκ) z u u' φ)
    (h : KillsFrobeniusKernel J z) : FTy c.toCx w u u' φ := by
  obtain ⟨ty, -⟩ := J.typ R
  refine ⟨ty, fun X' τ => ?_⟩
  have tw := (hK.tw _ _ c.L c.D.g T (l_ring c ρ)).2.2 1 (underlyingSchemeWithAction u) X' τ
  have qφ := isLinearWithQuasiInverse_of_isogenyAtPlace hK ty.toAtW
  have d := dividesAt_of_kills hK tw.1 qφ.1 (h _ u u' φ R X' τ)
  exact ⟨((hK.dg _ _ c.L c.D.g T w (underlyingSchemeWithAction u) X' (underlyingSchemeWithAction u') τ.F tw.1).2.2.2.1 φ 2 2 qφ (frobenius_degree_two c hK hO ρ (J.at₂ R) w τ) ty.dg d).2 rfl, d⟩

theorem uniq_pt (hF : FrobeniusAtPlaceCalculus) (ρ : c.κ →+* T) {z z' : Sp T ⟶ J.C} (hz : (z ≫ J.c₂) ≫ c.S.f = spm (ρ.comp c.sκ))
    (h2 : z ≫ J.c₂ = z' ≫ J.c₂) (q : KillsFrobeniusKernel J z) (q' : KillsFrobeniusKernel J z') : z = z' := by
  have hl := l_ring c ρ
  obtain ⟨u, a, φ, -, -, R⟩ := rep_ex hK hO J hl _ z hz
  have U := J.at₂ R
  have A := J.at₁ R
  have f₁ : (z' ≫ J.c₁) ≫ c.S.f = spm (ρ.comp c.sκ) := by
    rw [← hz, h2, Category.assoc, Category.assoc, J.ov]
  obtain ⟨b, B⟩ := (hO c.toCx).1 T _ _ f₁
  obtain ⟨φ', R'⟩ := J.ex _ z' u b (h2 ▸ U) B
  obtain ⟨θ, ti, tl, tm, tc⟩ := (hF _ _ c.L c.D.g T hl w c.i.t (underlyingSchemeWithAction u) (underlyingSchemeWithAction a) (underlyingSchemeWithAction b) (pcl u) (pcl a) (pcl b) c.ht
    (pol_at hO U) (pol_at hO A) (pol_at hO B)).1 φ φ' (frobeniusType_of_killsFrobeniusKernel c hK hO J ρ R q) (frobeniusType_of_killsFrobeniusKernel c hK hO J ρ R' q')
  have lvv := lvl_two tc (c.L.l ^ 1) (by rw [pow_one]; exact (J.typ R).2) (by rw [pow_one]; exact (J.typ R').2)
  obtain ⟨-, nb⟩ := (hO c.toCx).2.2.2.2.1 T _ _ _ a b θ 1 A B ti tl tm lvv
  exact (J.eq_iff R (rep_tr R' (naiveBaseChange_id_self hO (h2 ▸ U)) nb (by rw [Category.id_comp, ← tc]; rfl))).2 rfl
end deg

variable {w : c.D.I} (J : HeckeCorrespondenceScheme₂ c.toCx w 2)

theorem killsFrobeniusKernel_of_frobeniusType [IsNoetherianRing T] (hK : LocalIsogenyCalculus₂) (hO : ObjAt) (hl : (c.L.l : T) = 0) {s : c.O₀ →+* T} {z : Sp T ⟶ J.C}
    {u u' : NaiveModuliObject₃ c.i T} {φ : Hom u.X u'.X} (R : J.Rep s z u u' φ) (h : FTy c.toCx w u u' φ) : KillsFrobeniusKernel J z := by
  obtain ⟨X', ⟨τ⟩⟩ := (hK.tw _ _ c.L c.D.g T hl).1 1 (underlyingSchemeWithAction u)
  have tw := (hK.tw _ _ c.L c.D.g T hl).2.2 1 (underlyingSchemeWithAction u) X' τ
  have qφ : IsLinearWithQuasiInverse (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') φ := isLinearWithQuasiInverse_of_isogenyAtPlace (c := c.toCx) (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') hK h.1.toAtW
  have dv : c.L.DividesAtPlace₂ (Y₁ := X') (Y₂ := underlyingSchemeWithAction u') w τ.F φ := (h.2 X' τ).2
  exact killsFrobeniusKernel_of_twist hK hO J hl R τ (kills_of_dividesAt (c := c.toCx) (X := underlyingSchemeWithAction u) (Y := underlyingSchemeWithAction u') hK tw.1 qφ.1 τ.VF dv)
end

variable (c : Cy) {w : c.D.I} (J : HeckeCorrespondenceScheme₂ c.toCx w 2)

theorem over_pt {T : Type} [CommRing T] (ρ : c.κ →+* T) (z : Sp T ⟶ J.C) (x : Sp T ⟶ c.A.Xs) (e : z ≫ J.c₂ = x ≫ c.ia)
    (h : x ≫ c.A.fs = spm ρ) : (z ≫ J.c₂) ≫ c.S.f = spm (ρ.comp c.sκ) := by
  rw [e, Category.assoc, (SpecialFibrePullbackSquares.isPullback_specialFibre₄ c).w, ← Category.assoc, h]
  exact (AbS.specMap_comp₂₈ _ _).symm

theorem cond_pt {T : SmallScheme₄} (y : T ⟶ pullback J.c₂ c.ia) :
    (y ≫ pullback.fst _ _) ≫ J.c₂ = (y ≫ pullback.snd _ _) ≫ c.ia := by
  rw [Category.assoc, Category.assoc, pullback.condition]

theorem noeth_fs : IsLocallyNoetherian c.A.Xs := by
  have := SpecialFibreSmooth.locallyOfFiniteType_specialFibre c.A
  exact LocallyOfFiniteType.isLocallyNoetherian c.A.fs

theorem ex_sub (hK : LocalIsogenyCalculus₂) (hO : ObjAt) (p₂ : IsProper J.c₂) : ∃ (H : SmallScheme₄) (ι : H ⟶ pullback J.c₂ c.ia), IsClosedImmersion ι ∧
    ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ pullback J.c₂ c.ia),
      (∃ y', y' ≫ ι = y) ↔ KillsFrobeniusKernel J (y ≫ pullback.fst _ _) := by
  have := noeth_fs c
  have : IsLocallyNoetherian (pullback J.c₂ c.ia) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd J.c₂ c.ia)
  refine NoetherianPointIdeal.cutOutN (fun y => KillsFrobeniusKernel J (y ≫ pullback.fst _ _)) fun {T _ _} y => ?_
  obtain ⟨ρ, hρ⟩ := exists_ring ((y ≫ pullback.snd _ _) ≫ c.A.fs)
  obtain ⟨I, hI⟩ := exists_ideal_killsFrobeniusKernel_iff hK hO J (l_ring c ρ) _ _ (over_pt c J ρ _ _ (cond_pt c J y) hρ.symm)
  exact ⟨I, fun A _ _ σ => by rw [Category.assoc]; exact hI A σ⟩

variable {c J}

theorem iso_sub (hK : LocalIsogenyCalculus₂) (hF : FrobeniusAtPlaceCalculus) (hO : ObjAt) (p₂ : IsProper J.c₂)
    (hd : Dense (RationalPointOver.pt '' {x : RationalPointOver c.A.fs | ∃ z u u' φ, J.Rep c.sκ z u u' φ ∧ FTy c.toCx w u u' φ ∧ z ≫ J.c₂ = x.1 ≫ c.ia}))
    {H : SmallScheme₄} (ι : H ⟶ pullback J.c₂ c.ia) [IsClosedImmersion ι]
    (cut : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ pullback J.c₂ c.ia),
      (∃ y', y' ≫ ι = y) ↔ KillsFrobeniusKernel J (y ≫ pullback.fst _ _)) : IsIso (ι ≫ pullback.snd J.c₂ c.ia) := by
  have := noeth_fs c
  have hsm := SpecialFibreSmooth.smooth_fs c.A
  have mo : Mono (ι ≫ pullback.snd J.c₂ c.ia) := etCount.1 _ _ _ fun T _ _ _ z z' e => by
    obtain ⟨ρ, hρ⟩ := exists_ring (((z ≫ ι) ≫ pullback.snd _ _) ≫ c.A.fs)
    have q : KillsFrobeniusKernel J ((z ≫ ι) ≫ pullback.fst _ _) := (cut _).1 ⟨z, rfl⟩
    have q' : KillsFrobeniusKernel J ((z' ≫ ι) ≫ pullback.fst _ _) := (cut _).1 ⟨z', rfl⟩
    have e' : (z ≫ ι) ≫ pullback.snd _ _ = (z' ≫ ι) ≫ pullback.snd _ _ := by
      simpa only [Category.assoc] using e
    have eq := uniq_pt c hK hO J hF ρ (over_pt c J ρ _ _ (cond_pt c J _) hρ.symm)
      (by rw [cond_pt, cond_pt, e']) q q'
    exact (cancel_mono ι).1 (pullback.hom_ext eq e')
  have : IsClosedImmersion (ι ≫ pullback.snd J.c₂ c.ia) :=
    (IsClosedImmersion.iff_isProper_and_mono _).2 ⟨inferInstance, mo⟩
  have : IsReduced c.A.Xs := DerivedPatching.FrobeniusClosedPointReduction.red_smooth c.A.fs (SmoothOfRelativeDimension.smooth c.D.g c.A.fs)
  have sub : RationalPointOver.pt '' {x : RationalPointOver c.A.fs | ∃ z u u' φ, J.Rep c.sκ z u u' φ ∧ FTy c.toCx w u u' φ ∧ z ≫ J.c₂ = x.1 ≫ c.ia} ⊆
      Set.range (ι ≫ pullback.snd J.c₂ c.ia) := by
    rintro _ ⟨x, ⟨z, u, u', φ, R, ft, e⟩, rfl⟩
    have q := killsFrobeniusKernel_of_frobeniusType c J hK hO (SpecialFibrePullbackSquares.l_zero c) R ft
    obtain ⟨y, hy⟩ := (cut (pullback.lift z x.1 e)).2 (by rwa [pullback.lift_fst])
    have e₂ : y ≫ ι ≫ pullback.snd _ _ = x.1 := by rw [← Category.assoc, hy, pullback.lift_snd]
    refine ⟨y (closedPoint c.κ), ?_⟩
    have h₃ := Scheme.Hom.comp_apply y (ι ≫ pullback.snd J.c₂ c.ia) (closedPoint c.κ)
    rw [e₂] at h₃
    exact h₃.symm
  have hr : IsClosed (Set.range (ι ≫ pullback.snd J.c₂ c.ia)) :=
    (ι ≫ pullback.snd J.c₂ c.ia).isClosedEmbedding.isClosed_range
  have hu := closure_minimal sub hr
  rw [hd.closure_eq, Set.univ_subset_iff] at hu
  have : Surjective (ι ≫ pullback.snd J.c₂ c.ia) := ⟨Set.range_eq_univ.1 hu⟩
  exact isIso_of_isClosedImmersion_of_surjective _

theorem mk_data (hK : LocalIsogenyCalculus₂) (hO : ObjAt) (p₁ : IsProper J.c₁) {H : SmallScheme₄} (ι : H ⟶ pullback J.c₂ c.ia) [IsClosedImmersion ι]
    (cut : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (y : Sp T ⟶ pullback J.c₂ c.ia),
      (∃ y', y' ≫ ι = y) ↔ KillsFrobeniusKernel J (y ≫ pullback.fst _ _)) [IsIso (ι ≫ pullback.snd J.c₂ c.ia)] : Nonempty (FrobeniusSectionData₃ c w J) := by
  have W₂ := (IsPullback.of_hasPullback J.c₂ c.ia).paste_vert (SpecialFibrePullbackSquares.isPullback_specialFibre₄ c)
  have W₁ := (IsPullback.of_hasPullback J.c₁ c.ia).paste_vert (SpecialFibrePullbackSquares.isPullback_specialFibre₄ c)
  rw [J.ov] at W₁
  obtain ⟨e, he, e₁, e₂⟩ : ∃ e : pullback J.c₂ c.ia ⟶ pullback J.c₁ c.ia, IsIso e ∧ e ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      e ≫ pullback.snd _ _ ≫ c.A.fs = pullback.snd _ _ ≫ c.A.fs :=
    ⟨(W₂.isoIsPullback _ _ W₁).hom, inferInstance, W₂.isoIsPullback_hom_fst _ _ W₁, W₂.isoIsPullback_hom_snd _ _ W₁⟩
  have hb : inv (ι ≫ pullback.snd J.c₂ c.ia) ≫ ι ≫ pullback.snd J.c₂ c.ia = 𝟙 _ := IsIso.inv_hom_id _
  refine ⟨{ F := (inv (ι ≫ pullback.snd J.c₂ c.ia) ≫ ι ≫ e) ≫ pullback.snd _ _
            ov := ?_, frobeniusIsProper := inferInstance, sF := inv (ι ≫ pullback.snd J.c₂ c.ia) ≫ ι ≫ pullback.fst _ _
            s₂ := ?_, s₁ := ?_, ft := ?_, uniq := ?_ }⟩
  · simp only [Category.assoc, e₂]
    rw [← Category.assoc ι, ← Category.assoc (inv _), hb, Category.id_comp]
  · simp only [Category.assoc, pullback.condition]
    rw [← Category.assoc ι, ← Category.assoc (inv _), hb, Category.id_comp]
  · simp only [Category.assoc, pullback.condition (f := J.c₁), ← e₁]
  · intro T _ _ _ _ x u u' φ R
    have q : KillsFrobeniusKernel J ((x ≫ inv (ι ≫ pullback.snd J.c₂ c.ia) ≫ ι) ≫ pullback.fst _ _) :=
      (cut _).1 ⟨x ≫ inv (ι ≫ pullback.snd J.c₂ c.ia), Category.assoc _ _ _⟩
    refine frobeniusType_of_killsFrobeniusKernel c hK hO J (algebraMap c.κ T) R ?_
    simpa only [Category.assoc] using q
  · intro T _ _ _ _ x z u u' φ R h e
    have q := killsFrobeniusKernel_of_frobeniusType c J hK hO (l_ring c (algebraMap c.κ T)) R h
    obtain ⟨y, hy⟩ := (cut (pullback.lift z x e)).2 (by rwa [pullback.lift_fst])
    have y₁ : y ≫ ι ≫ pullback.snd _ _ = x := by rw [← Category.assoc, hy, pullback.lift_snd]
    have y₂ : y = x ≫ inv (ι ≫ pullback.snd J.c₂ c.ia) := by rw [← y₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have y₃ : y ≫ ι ≫ pullback.fst _ _ = z := by rw [← Category.assoc, hy, pullback.lift_fst]
    rw [← y₃, y₂]
    simp only [Category.assoc]
end FrobeniusSectionData

theorem fEx (hK : LocalIsogenyCalculus₂) (hF : FrobeniusAtPlaceCalculus) (hO : ObjAt) (hP : HeckeCorrLegsProper) : FEx := by
  intro c w J hd
  obtain ⟨p₁, p₂⟩ := hP c.toCx w 2 J
  obtain ⟨H, ι, hι, cut⟩ := FrobeniusSectionData.ex_sub c J hK hO p₂
  have := FrobeniusSectionData.iso_sub hK hF hO p₂ hd ι cut
  exact FrobeniusSectionData.mk_data hK hO p₁ ι cut
end MiddleDegreeVanishing.HeckeCorrespondence
