import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.HeckeWordOnStage
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Propagation.Lowering.Rigid
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open scoped Classical
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
open CategoryTheory IsLocalRing Sh _root_.ArtinAllFields.Cx
open _root_.ArtinAllFields.OperatorCalculus (tens)
open _root_.ArtinAllFields.Pat.RankOne₂ (NullMapsInDegree comp_mem_null_of_right comp_mem_null_of_left)
open _root_.ArtinAllFields.EF.Sh.OperatorProjectors (HAt hm hr)
variable {p n n' N : ℕ} [hp : Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Sh.Num F) {S : F.Lev} {A L : Type} [CommRing A] [ArtinSoluble.CA.IsCNL A] [Field L]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {x : StageRingProduct R →+* A} (g : A →+* L) {j : ℤ}
variable (y : Datum N (StageRingProduct R) S)

abbrev stageComplex₃ (i : StageIndex₂) := functionChainComplex D.X (D.lev S i.2) (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) ∅

def stOp (i : StageIndex₂) : D.Ops N S R →+* CategoryTheory.End (stageComplex₃ D y i) :=
  (onAlg D.X _).toRingHom.comp (Pi.evalRingHom (fun i : StageIndex₂ => Oper N (R i.1) D.X (D.lev S i.2)) i)

theorem stOp_smul (i) (a : StageRingProduct R) (T : D.Ops N S R) : stOp D y i (a • T) = a i • stOp D y i T := map_smul (onAlg D.X _) (a i) (T i)

theorem on_hecke (i : StageIndex₂) {v} (hv : v ∉ D.lev S i.2) (k) : (Oper.hecke D.X (D.lev S i.2) v k).on (D.X.principalSeriesAt (R i.1) (D.lev S i.2) (D.stageCharacter₂ y i)) ∅ =
    ArtinAllFields.Ch.IsDifferentialGraded.toHom _ _ (hecke v k _) := (dif_pos (supp_empty D.X)).trans (Oper.hecke_apply D.X (D.isLev S _) hv k _)

variable (x) in
def patchEndHom (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) : (∀ i, CategoryTheory.End (Y i)) →+* CategoryTheory.End ((patchingFunctor x).obj Y) :=
  (RingHom.mk' ((tens x).cx.mapEnd (ArtinAllFields.OperatorCalculus.pi Y)) fun _ _ => (tens x).cx.map_add).comp (ArtinAllFields.OperatorCalculus.piEnd Y)

variable (x j) in
theorem exists_hom (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (s : ∀ i, D.Ops N S R →+* CategoryTheory.End (Y i)) (sm : ∀ i (a : StageRingProduct R) T, s i (a • T) = a i • s i T) :
    ∃ ρ : D.Ops N S R →+* Module.End L (HAt g j ((patchingFunctor x).obj Y)), (∀ T, hm g j ((patchingFunctor x).map (X := Y) (Y := Y) fun i => s i T) = ρ T) ∧
      ∀ (a : StageRingProduct R) T, ρ (a • T) = g (x a) • ρ T := by
  refine ⟨(hr g j _).comp ((patchEndHom x Y).comp (RingHom.pi s)), fun _ => rfl, fun a T => ?_⟩
  have : patchEndHom x Y (RingHom.pi s (a • T)) = x a • patchEndHom x Y (RingHom.pi s T) := (congrArg (patchEndHom x Y) (funext fun i => sm i a T)).trans
    (HomologicalComplex.hom_ext _ _ fun k => (tens x).smul a ((ArtinAllFields.OperatorCalculus.piMap (Y := Y) (Y' := Y) fun i => s i T).f k))
  rw [RingHom.comp_apply, RingHom.comp_apply, this, Algebra.smul_def, map_mul, Sh.OperatorProjectors.hr_algebraMap₂]; rfl

variable (x j) in
theorem exists_ringHom_hm_oop_eq : ∃ ρ : D.Ops N S R →+* Module.End L (HAt g j (D.patchedFlagComplex x ⊥ y)), (∀ T, hm g j (D.patchedOperatorEnd x ⊥ T y) = ρ T) ∧ ∀ (a : StageRingProduct R) T, ρ (a • T) = g (x a) • ρ T :=
  (exists_hom D x g j (stageComplex₃ D y) (stOp D y) (stOp_smul D y) :)

variable (x j) in
def rep : D.Ops N S R →+* Module.End L (HAt g j (D.patchedFlagComplex x ⊥ y)) := (exists_ringHom_hm_oop_eq D x g j y).choose

theorem hm_oop_eq_rep (T) : hm g j (D.patchedOperatorEnd x ⊥ T y) = rep D x g j y T := (exists_ringHom_hm_oop_eq D x g j y).choose_spec.1 T

theorem rep_smul (a : StageRingProduct R) (T : D.Ops N S R) : rep D x g j y (a • T) = g (x a) • rep D x g j y T := (exists_ringHom_hm_oop_eq D x g j y).choose_spec.2 a T

attribute [irreducible] rep

theorem patF_map_mem_nl_of_eventually (l : Pat.IsLim StageUltrafilter₃ x) (Y : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)) (f : ∀ i, Y i ⟶ Y i) (h : ∀ᶠ i in StageUltrafilter₃, f i ∈ NullMapsInDegree (Y i) (Y i) ⊥ j) :
    (patchingFunctor x).map (X := Y) (Y := Y) f ∈ NullMapsInDegree _ _ ⊥ j :=
  (Pat.RankOne₂.patchedMap_mem_null (X := Y) (Y := Y) (f := f) l (𝔞 := fun _ => ⊥) (𝔟 := ⊥) (fun _ z => (congrArg x (funext z)).trans x.map_zero) h :)

theorem ocx_oop_of_patF_stCx (P : ∀ Y : ArtinAllFields.OperatorCalculus.Cx A, (Y ⟶ Y) → Prop) {T}
    (h : P ((patchingFunctor x).obj (stageComplex₃ D y)) ((patchingFunctor x).map (X := stageComplex₃ D y) (Y := stageComplex₃ D y) fun i => (stOp D y i T).asHom)) : P (D.patchedFlagComplex x ⊥ y) (D.patchedOperatorEnd x ⊥ T y).asHom := h

theorem oop_mem_nl_of_eventually_stOp (l : Pat.IsLim StageUltrafilter₃ x) {T} (h : ∀ᶠ i in StageUltrafilter₃, (stOp D y i T).asHom ∈ NullMapsInDegree (stageComplex₃ D y i) (stageComplex₃ D y i) ⊥ j) :
    (D.patchedOperatorEnd x ⊥ T y).asHom ∈ NullMapsInDegree (D.patchedFlagComplex x ⊥ y) (D.patchedFlagComplex x ⊥ y) ⊥ j :=
  ocx_oop_of_patF_stCx D y (fun Y f => f ∈ NullMapsInDegree Y Y ⊥ j) (patF_map_mem_nl_of_eventually l (stageComplex₃ D y) (fun i => (stOp D y i T).asHom) h)

theorem hm_eq_zero_of_mem_nl {Y Z : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Z} (h : (tens g).cx.map f ∈ NullMapsInDegree _ _ ⊥ j) : hm g j f = 0 := congrArg ModuleCat.Hom.hom (homologyMap_eq_zero_of_mem_nl h)

theorem hm_eq_zero_of_null {Y Z : ArtinAllFields.OperatorCalculus.Cx A} {f : Y ⟶ Z} (h : ArtinAllFields.OperatorCalculus.Null g f) : hm g j f = 0 := by
  obtain ⟨u, un, a, b, s, t, m⟩ := h j
  have := ArtinAllFields.OperatorCalculus.CoefficientChange.map_mem (ArtinAllFields.OperatorCalculus.CoefficientChange.hom (tens g)) (I := RingHom.ker g) (J := ⊥) (fun _ m => m) m
  rw [(ModuleCat.isZero_of_subsingleton _).eq_of_src t 0, Limits.comp_zero, sub_zero, Submodule.bot_smul, Submodule.mem_bot, sub_sub, map_sub, sub_eq_zero,
    LinearMap.map_smulₛₗ, ← eq_inv_smul_iff₀ un.ne_zero] at this
  have : (tens g).F.map (f.f j) = ((g u)⁻¹ • (tens g).F.map a) ≫ (tens g).F.map (Z.d _ _) + (tens g).F.map (Y.d _ _) ≫ ((g u)⁻¹ • (tens g).F.map b) := by
    simpa [ArtinAllFields.OperatorCalculus.CoefficientChange.hom] using this
  exact hm_eq_zero_of_mem_nl g (mem_nullHomotopic_iff.2 ⟨_, _, this⟩)

theorem rep_congr (l : Pat.IsLim StageUltrafilter₃ x) {T T'} (h : ∀ᶠ i in StageUltrafilter₃, stOp D y i T = stOp D y i T') : rep D x g j y T = rep D x g j y T' := by
  rw [← sub_eq_zero, ← map_sub, ← hm_oop_eq_rep]
  exact hm_eq_zero_of_mem_nl g (coeff_map_mem_nl _ (oop_mem_nl_of_eventually_stOp D y l (h.mono fun i e => by rw [map_sub, e, sub_self]; exact Submodule.zero_mem _)))

theorem rep_comm (v k w k') : Commute (rep D x g j y (D.hecke N S R v k)) (rep D x g j y (D.hecke N S R w k')) :=
  have : Commute (D.hecke N S R v k) (D.hecke N S R w k') :=
    .pi fun i => Oper.hecke_comm (N := N) (R := R i.1) D.X (D.isLev S i.2) (D.pl v i.2) (D.pl w i.2) k k'
  this.map _

theorem hecke_top (v) : D.hecke N S R v (N + 1) = 0 := funext fun i => by
  by_cases hv : D.pl v i.2 ∈ D.lev S i.2
  · exact if_pos hv
  refine Oper.injective_operator_ch ((Oper.ch_hecke_eq_hecke_sy (D.isLev S _) hv _).trans (Eq.trans (funext fun C => ArtinAllFields.Ch.Sys.hom_ext fun s _ f m => ?_) (map_zero _).symm))
  rw [ExactFreeChains.hecke_of (D.isLev S _) hv C _ m, show heckeP (D.pl v i.2) (N + 1) f = 0 by ext; simp [heckeP, heckeT]]
  simp

theorem admissible_rank_one_stage {y : Datum 1 (StageRingProduct R) S} (ok : y.Ok) (i : StageIndex₂) : Zeta.RankOneChains.Ok p (D.lev S i.2) (D.stageCharacter₂ y i 0) :=
  have c := D.isChar ok i
  ⟨c.lev, c.nil, fun _ => c.smooth 0⟩

theorem stOp_one {y : Datum 1 (StageRingProduct R) S} (ok : y.Ok) {v} (hv : v ∉ S.primes) : ∀ᶠ i in StageUltrafilter₃, stOp D y i (D.hecke 1 S R v 0) = 1 ∧ ∀ k, stOp D y i (D.hecke 1 S R v (k + 2)) = 0 := by
  refine (Pat.StageUltrafilter₃.of_forall fun _ => D.mem_lev S v : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, D.pl v i.2 ∈ D.lev S i.2 ↔ _).mono fun i e => ?_
  have hv := e.not.2 hv
  have key {Ψ} (e : Ψ = D.X.one (D.lev S i.2) (D.stageCharacter₂ y i 0)) (h : ArtinAllFields.Ch.IsDifferentialGraded (R i.1) (ArtinAllFields.Ch.Sys.Ch Ψ)) :
      h.toHom h (hecke (D.pl v i.2) 0 Ψ) = 𝟙 _ ∧ ∀ k, h.toHom h (hecke (D.pl v i.2) (k + 2) Ψ) = 0 := by
    subst e
    have e := Zeta.RankOneChains.hecke_eq D.X (admissible_rank_one_stage D ok i) hv
    exact ⟨by rw [e, if_pos rfl]; exact h.toHom_id, fun k => by rw [e, if_neg (by omega), if_neg (by omega), h.toHom_zero]⟩
  have k := key (Pat.RankOne₂.ord_one D.X _ (D.stageCharacter₂ y i) ∅) D.X.valid_sys.isDifferentialGraded₂
  exact ⟨(on_hecke D y i hv _).trans k.1, fun a => (on_hecke D y i hv _).trans (k.2 a)⟩

theorem subsingleton_ocx_of_pos : ∀ k > 0, Subsingleton ((D.patchedFlagComplex x ⊥ y).X k) := fun k l =>
  Sh.OperatorProjectors.sub_tens (Y := ArtinAllFields.OperatorCalculus.pi (stageComplex₃ D y)) x ⟨fun _ _ => funext fun _ => (Pat.RankOne₂.cx_pos _ l).elim _ _⟩

end ArtinAllFields.EF.MC.MainConjecturePropagation.Lw
