import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.CountablyManyConjugates
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian
noncomputable section
namespace UnitaryShimuraModels.Md
open AbS Cl
section
variable {R S : Type} [CommRing R] [CommRing S] {g : ℕ} {X : AbS R g} {X' : AbS S g} {φ : R →+* S}
  {gA : X'.A ⟶ X.A}
abbrev em (u : End X) : X.A ⟶ X.A := Hom.m (End.h u)
abbrev ea (u : End X) {T : SmallScheme₄} {t : T ⟶ Sp R} (x : X.Pt t) : X.Pt t := Hom.app (End.h u) t x
theorem push_inj (hb : IsBC φ X X' gA) {T : SmallScheme₄} (t' : T ⟶ Sp S) : Function.Injective (push hb t') := fun x y h =>
  Subtype.ext (hb.pb.hom_ext (congrArg Subtype.val h) (by rw [x.2, y.2]))
theorem end_ext (hb : IsBC φ X X' gA) {u v : End X'} (h : em u ≫ gA = em v ≫ gA) : u = v :=
  Hom.ext' (hb.pb.hom_ext h ((Hom.over (End.h u)).trans (Hom.over (End.h v)).symm))
theorem exists_end_ringHom_baseChange (bh : HomBaseChange) (hb : IsBC φ X X' gA) :
    ∃ e : End X →+* End X', ∀ u, em (e u) ≫ gA = gA ≫ em u := by
  obtain ⟨b, hbb⟩ := bh R S φ g g X X' gA X X' gA hb hb
  refine ⟨⟨⟨⟨fun u => b u, ?_⟩, ?_⟩, b.map_zero, b.map_add⟩, fun u => (hbb u).1⟩
  · exact ((hbb (1 : End X)).2 (1 : End X') ((Category.id_comp gA).trans (Category.comp_id gA).symm)).symm
  · intro u v
    refine ((hbb (u * v)).2 (@HMul.hMul (End X') (End X') (End X') _ (b u) (b v)) ?_).symm
    show (Hom.m (b v) ≫ Hom.m (b u)) ≫ gA = gA ≫ (Hom.m (End.h v) ≫ Hom.m (End.h u))
    rw [Category.assoc, (hbb u).1, ← Category.assoc, (hbb v).1, Category.assoc]
def bcE (bh : HomBaseChange) (hb : IsBC φ X X' gA) : End X →+* End X' := (exists_end_ringHom_baseChange bh hb).choose
theorem endBaseChange_comp (bh : HomBaseChange) (hb : IsBC φ X X' gA) (u : End X) : em (bcE bh hb u) ≫ gA = gA ≫ em u :=
  (exists_end_ringHom_baseChange bh hb).choose_spec u
theorem push_end_app (bh : HomBaseChange) (hb : IsBC φ X X' gA) (u : End X) {T : SmallScheme₄} (t' : T ⟶ Sp S) (x : X'.Pt t') :
    push hb t' (ea (bcE bh hb u) x) = ea u (push hb t' x) := Subtype.ext (by
  change (x.1 ≫ em _) ≫ gA = (x.1 ≫ gA) ≫ em u
  rw [Category.assoc, endBaseChange_comp, Category.assoc])
def bcP (hb : IsBC φ X X' gA) (Q : X.Pt (𝟙 _)) : X'.Pt (𝟙 _) :=
  ⟨hb.pb.lift (spm φ ≫ Q.1) (𝟙 _) (by rw [Category.assoc, Q.2]; simp), hb.pb.lift_snd _ _ _⟩
theorem pointBaseChange_comp (hb : IsBC φ X X' gA) (Q : X.Pt (𝟙 _)) : (bcP hb Q).1 ≫ gA = spm φ ≫ Q.1 := hb.pb.lift_fst _ _ _
theorem pt_ext (hb : IsBC φ X X' gA) {Q Q' : X'.Pt (𝟙 _)} (h : Q.1 ≫ gA = Q'.1 ≫ gA) : Q = Q' :=
  push_inj hb _ (Subtype.ext h)
theorem torsion_nsmul_pointBaseChange_eq_zero (hb : IsBC φ X X' gA) {Q : X.Pt (𝟙 _)} {m : ℕ} (h : m • Q = 0) : m • bcP hb Q = 0 := by
  apply push_inj hb
  have : push hb _ (bcP hb Q) = Pt.res X (spm φ) (by simp) Q := Subtype.ext (pointBaseChange_comp hb Q)
  rw [map_nsmul, map_zero, this, ← map_nsmul, h, map_zero]
def IsRosatiFamily {O : Type} [Star O] (A : O → End X) (c : Pic X.A) : Prop :=
  ∀ (b : O) (T : SmallScheme₄) (t : T ⟶ Sp R) (x y : X.Pt t), bil c x (ea (A b) y) = bil c (ea (A (star b)) x) y
def PullbackClassesLocallyEqual (α β : End X) (c : Pic X.A) : Prop := pbc (em α) c - pbc (em β) c ∈ Loc X.f
def rq (α β : End X) (c : Pic X.A) : Pic (pullback X.f X.f) :=
  bil c (p1 X) (ea α (p2 X)) - bil c (ea β (p1 X)) (p2 X)
theorem pbc_pair_rq_eq_bil_sub_bil (α β : End X) (c : Pic X.A) {T : SmallScheme₄} {t : T ⟶ Sp R} (x y : X.Pt t) :
    pbc (pair x y) (rq α β c) = bil c x (ea α y) - bil c (ea β x) y := by
  rw [rq, map_sub, picPullback_bil_eq_bil_res _ (pair_over x y), picPullback_bil_eq_bil_res _ (pair_over x y), ← Hom.app_res, ← Hom.app_res,
    res_pair_p1, res_pair_p2]
theorem rosati_iff_isRosatiFamily {O : Type} [Ring O] [StarRing O] (i : O →+* End X) {M : X.A.Modules} (hM : Inv M) :
    Ros X i M ↔ IsRosatiFamily i (cl M hM) := forall_congr' fun b => by
  change Polarisation.LocIsoOnBase _ (pb (pair (p1 X) (ea (i b) (p2 X))) _)
    (pb (pair (ea (i (star b)) (p1 X)) (p2 X)) _) ↔ _
  rw [locIso_iff _ (invertible_pullback _ (inv_mumford hM)) (invertible_pullback _ (inv_mumford hM)), cl_pullback_mumfordBundle hM, cl_pullback_mumfordBundle hM,
    sub_sub_sub_cancel_right, ← rq, locallyTrivial_iff_eq_zero (by simp [pbc_pair_rq_eq_bil_sub_bil]), eq_zero_iff_pair]
  simp only [pbc_pair_rq_eq_bil_sub_bil, sub_eq_zero]
theorem nrm_iff {O : Type} [Ring O] [StarRing O] (i : O →+* End X) (a : O) {M : X.A.Modules} (hM : Inv M) :
    Nrm X i a M ↔ PullbackClassesLocallyEqual (-1) 1 (cl M hM) ∧ PullbackClassesLocallyEqual (i a) (i (star a)) (cl M hM) := by
  refine and_congr ?_ ?_
  · change Polarisation.LocIsoOnBase _ (pb (em (-1 : End X)) M) M ↔ _ - pbc (𝟙 _) _ ∈ _
    rw [locIso_iff _ (invertible_pullback _ hM) hM, cl_pullback₂ _ hM, picPullback_id]
  · rw [LocallyIsomorphicOnBase, locIso_iff _ (invertible_pullback _ hM) (invertible_pullback _ hM), cl_pullback₂ _ hM, cl_pullback₂ _ hM]; rfl
end
def IsClosedCondition (R : Type) [CommRing R] (P : ∀ (S : Type) [CommRing S], (R →+* S) → Prop) : Prop :=
  ∃ J : Ideal R, ∀ (S : Type) [CommRing S] (φ : R →+* S), P S φ ↔ J ≤ RingHom.ker φ
variable {R : Type} [CommRing R]
theorem IsClosedCondition.and {P P' : ∀ (S : Type) [CommRing S], (R →+* S) → Prop} (h : IsClosedCondition R P) (h' : IsClosedCondition R P') :
    IsClosedCondition R fun S _ φ => P S φ ∧ P' S φ := by
  obtain ⟨J, h⟩ := h; obtain ⟨J', h'⟩ := h'
  exact ⟨J ⊔ J', fun S _ φ => (and_congr (h S φ) (h' S φ)).trans sup_le_iff.symm⟩
theorem IsClosedCondition.all {I : Type} {P : I → ∀ (S : Type) [CommRing S], (R →+* S) → Prop} (h : ∀ i, IsClosedCondition R (P i)) :
    IsClosedCondition R fun S _ φ => ∀ i, P i S φ := by
  choose J h using h
  exact ⟨⨆ i, J i, fun S _ φ => by simp only [h, iSup_le_iff]⟩
theorem IsClosedCondition.congr {P P' : ∀ (S : Type) [CommRing S], (R →+* S) → Prop} (h : IsClosedCondition R P)
    (e : ∀ (S : Type) [CommRing S] (φ : R →+* S), P' S φ ↔ P S φ) : IsClosedCondition R P' := by
  obtain ⟨J, h⟩ := h
  exact ⟨J, fun S _ φ => (e S φ).trans (h S φ)⟩
theorem IsClosedCondition.of_closed {Z : SmallScheme₄} (ι : Z ⟶ Sp R) (hι : IsClosedImmersion ι) :
    IsClosedCondition R fun _ _ φ => ∃ y, y ≫ ι = spm φ := by
  obtain ⟨I, e, rfl⟩ := IsClosedImmersion.Spec_iff.1 hι
  refine ⟨I, fun S _ φ => ⟨?_, fun h => ⟨spm (Ideal.Quotient.lift I φ h) ≫ e.inv, ?_⟩⟩⟩
  · rintro ⟨y, hy⟩ r hr
    obtain ⟨ψ, hψ⟩ := exists_specMap_eq (y ≫ e.hom)
    rw [← Category.assoc, ← hψ] at hy
    rw [← eq_of_specMap_eq₄ ((specMap_ringHom_comp₂ (Ideal.Quotient.mk I) ψ).trans hy)]
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 hr]
  · rw [Category.assoc, e.inv_hom_id_assoc, ← specMap_ringHom_comp₂]; rfl
theorem IsClosedCondition.eq {Z S : SmallScheme₄} (ζ : Z ⟶ S) [IsSeparated ζ] (a b : Sp R ⟶ Z) (h : a ≫ ζ = b ≫ ζ) :
    IsClosedCondition R fun _ _ φ => spm φ ≫ a = spm φ ≫ b := by
  refine (IsClosedCondition.of_closed (pullback.snd (pullback.diagonal ζ) (pullback.lift a b h)) inferInstance).congr
    fun S _ φ => ⟨fun e => ⟨pullback.lift (spm φ ≫ a) (spm φ) ?_, pullback.lift_snd _ _ _⟩, ?_⟩
  · apply pullback.hom_ext <;> simp [e, pullback.lift_fst, pullback.lift_snd]
  · rintro ⟨y, hy⟩
    have := pullback.condition (f := pullback.diagonal ζ) (g := pullback.lift a b h)
    have h1 := congrArg (· ≫ pullback.fst ζ ζ) this
    have h2 := congrArg (· ≫ pullback.snd ζ ζ) this
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, pullback.lift_fst,
      pullback.lift_snd] at h1 h2
    rw [← hy, Category.assoc, Category.assoc, ← h1, ← h2]
variable {g : ℕ} {X : AbS R g} (bh : HomBaseChange) (Y : ∀ (S : Type) [CommRing S], (R →+* S) → AbS S g)
  (gY : ∀ (S : Type) [CommRing S] (φ : R →+* S), (Y S φ).A ⟶ X.A)
  (hb : ∀ (S : Type) [CommRing S] (φ : R →+* S), IsBC φ X (Y S φ) (gY S φ)) (c : Pic X.A)
  (cY : ∀ (S : Type) [CommRing S] (φ : R →+* S), Pic (Y S φ).A)
  (hc : ∀ (S : Type) [CommRing S] (φ : R →+* S), pbc (gY S φ) c - cY S φ ∈ Loc (Y S φ).f)
include hc
theorem isClosedCondition_isRosatiFamily {O : Type} [Star O] (A : O → End X) :
    IsClosedCondition R fun S _ φ => IsRosatiFamily (fun b => bcE bh (hb S φ) (A b)) (cY S φ) := IsClosedCondition.all fun b => by
  refine IsClosedCondition.congr (exists_ideal (Q := rq (A b) (A (star b)) c) fun T t x => by simp [pbc_pair_rq_eq_bil_sub_bil]) fun S _ φ => ?_
  rw [trivOn_iff (hb S φ), eq_zero_iff_pair]
  have k : ∀ (T : SmallScheme₄) (t : T ⟶ Sp S) (x y : (Y S φ).Pt t), bil (cY S φ) x y =
      bil c (push (hb S φ) t x) (push (hb S φ) t y) := fun T t x y => by
    rw [← bil_push, eq_comm, ← sub_eq_zero, ← bil_sub]; exact bil_of_mem_loc (hc S φ) x y
  simp only [picPullback_comp, pair_g2, pbc_pair_rq_eq_bil_sub_bil, sub_eq_zero, k, push_end_app]
theorem isClosedCondition_pullbackClassesLocallyEqual (α β : End X) :
    IsClosedCondition R fun S _ φ => PullbackClassesLocallyEqual (bcE bh (hb S φ) α) (bcE bh (hb S φ) β) (cY S φ) := by
  have : ∀ d : Pic X.A, IsClosedCondition R fun S _ φ => pbc (gY S φ) d ∈ Loc (Y S φ).f := fun d => by
    induction d using cl_ind with
    | h M hM =>
    obtain ⟨Z, ι, hι, -, H⟩ := X.bundle.exists_isClosedImmersion_lfp_forall_iff_locIsoOnBase_pullback
      X.L M _ hM (inv_unit _)
    refine (IsClosedCondition.of_closed ι hι).congr fun S _ φ => ?_
    rw [H S φ _ (hb S φ).pb, locIso_iff _ (invertible_pullback _ hM) (invertible_pullback _ (inv_unit _)), cl_pullback₂ _ hM,
      cl_pullback₂ _ (inv_unit _), cl_unit, map_zero, sub_zero]
  refine (this (pbc (em α) c - pbc (em β) c)).congr fun S _ φ => ?_
  have k : ∀ γ : End X, pbc (gY S φ) (pbc (em γ) c) - pbc (em (bcE bh (hb S φ) γ)) (cY S φ) ∈ Loc (Y S φ).f :=
    fun γ => by
    rw [picPullback_comp, ← endBaseChange_comp bh (hb S φ), ← picPullback_comp, ← map_sub]
    exact picPullback_mem_loc_of_mem_loc _ _ (𝟙 _) ((Hom.over _).trans (Category.comp_id _).symm) (hc S φ)
  rw [← sub_mem_iff (a := pbc _ _) (sub_mem (k α) (k β)), map_sub, PullbackClassesLocallyEqual]
  congr! 1; abel
end UnitaryShimuraModels.Md
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace UnitaryShimuraModels.Md
open AbS Cl
structure Sys (S : SmallScheme₄) (g d : ℕ) : Type 1 where
  X : ∀ {T : Type} [CommRing T], (Sp T ⟶ S) → AbS T g
  L : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ S), (X x).A.Modules
  inv : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ S), Inv (L x)
  va : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ S), Scheme.Modules.ClosedImmersionBySections (L x) (X x).f
  h0 : ∀ {T : Type} [CommRing T] (x : Sp T ⟶ S) (k : Type) [Field k] [IsAlgClosed k] (sk : T →+* k),
    Scheme.Modules.geomFibreH0Finrank (X x).f (L x) k sk = d
  gm : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ S} {x' : Sp T' ⟶ S},
    spm ψ ≫ x = x' → ((X x').A ⟶ (X x).A)
  bc : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ S} {x' : Sp T' ⟶ S}
    (h : spm ψ ≫ x = x'), IsBC ψ (X x) (X x') (gm ψ h)
  localIso : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ S} {x' : Sp T' ⟶ S}
    (h : spm ψ ≫ x = x'), pbc (gm ψ h) (cl _ (inv x)) - cl _ (inv x') ∈ Loc (X x').f
  gm_id : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ S} (h : spm (RingHom.id T) ≫ x = x), gm _ h = 𝟙 _
  gm_comp : ∀ {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] (ψ : T →+* T') (ψ' : T' →+* T'')
    {x : Sp T ⟶ S} {x' : Sp T' ⟶ S} {x'' : Sp T'' ⟶ S} (h : spm ψ ≫ x = x') (h' : spm ψ' ≫ x' = x'')
    (h'' : spm (ψ'.comp ψ) ≫ x = x''), gm ψ' h' ≫ gm ψ h = gm (ψ'.comp ψ) h''
variable {S S' : SmallScheme₄} {g d : ℕ}
def Sys.loc (Y : Sys S g d) (m : S' ⟶ S) : Sys S' g d where
  X x := Y.X (x ≫ m)
  L x := Y.L (x ≫ m)
  inv _ := Y.inv _
  va _ := Y.va _
  h0 _ := Y.h0 _
  gm ψ _ _ h := Y.gm ψ (by rw [← h, Category.assoc])
  bc ψ _ _ _ := Y.bc ψ _
  localIso ψ _ _ _ := Y.localIso ψ _
  gm_id _ := Y.gm_id _
  gm_comp ψ ψ' _ _ _ _ _ _ := Y.gm_comp ψ ψ' _ _ _
def EndomorphismFunctor (bh : HomBaseChange) (Y : Sys S g d) : Fn S where
  obj x := End (Y.X x)
  map ψ _ _ h := bcE bh (Y.bc ψ h)
  map_id h a := end_ext (Y.bc _ h) (by rw [endBaseChange_comp, Y.gm_id]; simp)
  map_comp ψ ψ' _ _ _ h h' h'' a := end_ext (Y.bc _ h'') (by
    rw [endBaseChange_comp, ← Y.gm_comp ψ ψ' h h' h'', ← Category.assoc, endBaseChange_comp, Category.assoc, endBaseChange_comp, Category.assoc])
def PtF (Y : Sys S g d) : Fn S where
  obj x := (Y.X x).Pt (𝟙 _)
  map ψ _ _ h := bcP (Y.bc ψ h)
  map_id h a := pt_ext (Y.bc _ h) (by rw [pointBaseChange_comp, Y.gm_id, specMap_ringHom_id₆]; simp)
  map_comp ψ ψ' _ _ _ h h' h'' a := pt_ext (Y.bc _ h'') (by
    rw [pointBaseChange_comp, ← Y.gm_comp ψ ψ' h h' h'', ← Category.assoc, pointBaseChange_comp, Category.assoc, pointBaseChange_comp, specMap_ringHom_comp₂, Category.assoc])
def Fn.sub (G : Fn S) (P : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ S}, G.obj x → Prop)
    (hP : ∀ {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T') {x : Sp T ⟶ S} {x' : Sp T' ⟶ S}
      (h : spm ψ ≫ x = x') (a : G.obj x), P a → P (G.map ψ h a)) : Fn S where
  obj x := {a : G.obj x // P a}
  map ψ _ _ h a := ⟨G.map ψ h a.1, hP ψ h _ a.2⟩
  map_id h a := Subtype.ext (G.map_id h a.1)
  map_comp ψ ψ' _ _ _ h h' h'' a := Subtype.ext (G.map_comp ψ ψ' h h' h'' a.1)
def TorsionPointFunctor (Y : Sys S g d) (m : ℕ) : Fn S := (PtF Y).sub (fun {_ _ x} (Q : (Y.X x).Pt (𝟙 _)) => m • Q = 0)
  fun ψ _ _ h _ hQ => torsion_nsmul_pointBaseChange_eq_zero (Y.bc ψ h) hQ
variable {R : Type} [CommRing R]
def rm {T : Type} [CommRing T] (s : Sp T ⟶ Sp R) : R →+* T := (exists_specMap_eq s).choose
theorem specMap_ringHomOfSpec {T : Type} [CommRing T] (s : Sp T ⟶ Sp R) : spm (rm s) = s := (exists_specMap_eq s).choose_spec
theorem spm_rm_comp_id {T : Type} [CommRing T] (s : Sp T ⟶ Sp R) : spm (rm s) ≫ 𝟙 _ = s := by rw [specMap_ringHomOfSpec]; simp
def Sys.g0 (Y : Sys (Sp R) g d) {T : Type} [CommRing T] (s : Sp T ⟶ Sp R) : (Y.X s).A ⟶ (Y.X (𝟙 _)).A :=
  Y.gm (rm s) (spm_rm_comp_id s)
theorem Sys.b0 (Y : Sys (Sp R) g d) {T : Type} [CommRing T] (s : Sp T ⟶ Sp R) :
    IsBC (rm s) (Y.X (𝟙 _)) (Y.X s) (Y.g0 s) := Y.bc _ _
theorem Sys.g0_comp (Y : Sys (Sp R) g d) {T T' : Type} [CommRing T] [CommRing T'] (ψ : T →+* T')
    {s : Sp T ⟶ Sp R} {s' : Sp T' ⟶ Sp R} (h : spm ψ ≫ s = s') : Y.gm ψ h ≫ Y.g0 s = Y.g0 s' := by
  have e : rm s' = ψ.comp (rm s) := eq_of_specMap_eq₄ (by rw [specMap_ringHom_comp₂, specMap_ringHomOfSpec, specMap_ringHomOfSpec, h])
  have : ∀ φ (e : rm s' = φ) h, Y.gm φ h = Y.g0 s' := by rintro _ rfl _; rfl
  rw [Sys.g0, Y.gm_comp _ _ _ _ (e ▸ spm_rm_comp_id s'), this _ e]
theorem torsionPointFunctor_finitelyRepresented (io : IsogOf) [IsNoetherianRing R] (Y : Sys (Sp R) g d) {m : ℕ} (hm : 0 < m) :
    FinRep (TorsionPointFunctor Y m) := by
  let X := Y.X (𝟙 _)
  let μ : X.A ⟶ X.A := Hom.m (m • Hom.id X)
  have : IsFinite μ := (io R g X X (m • Hom.id X) (Hom.id X) m hm (Hom.ext' (Category.comp_id _))).1.1
  have key : ∀ {T : Type} [CommRing T] {s : Sp T ⟶ Sp R} (Q : (Y.X s).Pt (𝟙 _)),
      m • Q = 0 ↔ (Q.1 ≫ Y.g0 s) ≫ μ = s ≫ e0 X := by
    intro T _ s Q
    rw [← (push_inj (Y.b0 s) _).eq_iff, map_nsmul, map_zero, ← app_nsmul_id]
    have : (0 : X.Pt (𝟙 _ ≫ spm (rm s))).1 = s ≫ e0 X := by rw [zero_val, specMap_ringHomOfSpec, Category.id_comp]
    rw [← this]
    exact Subtype.ext_iff
  have hw : ∀ {T : Type} [CommRing T] (s : Sp T ⟶ Sp R), Y.g0 s ≫ X.f = (Y.X s).f ≫ s := fun s => by
    rw [(Y.b0 s).pb.w, specMap_ringHomOfSpec]
  refine ⟨_, pullback.snd μ (e0 X), inferInstance, ⟨⟨fun {_ _ s} Q => pullback.lift (Q.1.1 ≫ Y.g0 s) s
    ((key Q.1).1 Q.2), fun _ => pullback.lift_snd _ _ _, fun ψ _ _ h Q => ?_, fun Q Q' h => ?_,
    fun {T _ s} z hz => ?_⟩⟩⟩
  · apply pullback.hom_ext
    · simp only [pullback.lift_fst, Category.assoc]
      rw [← Y.g0_comp ψ h, ← Category.assoc, ← Category.assoc]; congr 1; exact pointBaseChange_comp (Y.bc ψ h) _
    · simp only [pullback.lift_snd, Category.assoc, h]
  · exact Subtype.ext (pt_ext (Y.b0 _) (by simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) h))
  · have w : (z ≫ pullback.fst μ (e0 X)) ≫ X.f = 𝟙 _ ≫ spm (rm s) := by
      rw [specMap_ringHomOfSpec, Category.id_comp, ← Hom.over (m • Hom.id X), Category.assoc, pullback.condition_assoc, e0_f,
        Category.comp_id, hz]
    let Q : (Y.X s).Pt (𝟙 _) := ⟨(Y.b0 s).pb.lift _ _ w, (Y.b0 s).pb.lift_snd _ _ _⟩
    have hQ : Q.1 ≫ Y.g0 s = z ≫ pullback.fst _ _ := (Y.b0 s).pb.lift_fst _ _ _
    refine ⟨⟨Q, (key Q).2 (by rw [hQ, Category.assoc, pullback.condition, ← Category.assoc, hz])⟩, ?_⟩
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, hQ]
    · simp only [pullback.lift_snd, hz]
section
variable {T T' : Type} [CommRing T] [CommRing T'] {X : AbS R g} {X' : AbS T g} {φ : R →+* T} {gA : X'.A ⟶ X.A}
def toF (hb : IsBC φ X X' gA) (α : End X') : pullback X.f (spm φ) ⟶ X.A := hb.pb.isoPullback.inv ≫ em α ≫ gA
theorem endOnPullback_comp_structureMap (hb : IsBC φ X X' gA) (α : End X') : toF hb α ≫ X.f = pullback.snd X.f (spm φ) ≫ spm φ := by
  rw [toF, Category.assoc, Category.assoc, hb.pb.w, ← Category.assoc (em α), Hom.over, ← Category.assoc,
    hb.pb.isoPullback_inv_snd]
def IsHomOnPullback (X : AbS R g) (s : Sp T ⟶ Sp R) (F : pullback X.f s ⟶ X.A) (hF : F ≫ X.f = pullback.snd X.f s ≫ s) : Prop :=
  ∀ (W : Scheme.{0}) (t' : W ⟶ Sp T) (P Q : SchemeHomOver (t' ≫ s) X.f),
    pullback.lift (X.L.mul (t' ≫ s) P Q).1 t' (X.L.mul (t' ≫ s) P Q).2 ≫ F =
      (X.L.mul (t' ≫ s)
        ⟨pullback.lift P.1 t' P.2 ≫ F, by rw [Category.assoc, hF, ← Category.assoc, pullback.lift_snd]⟩
        ⟨pullback.lift Q.1 t' Q.2 ≫ F, by rw [Category.assoc, hF, ← Category.assoc, pullback.lift_snd]⟩).1
theorem lift_push (hb : IsBC φ X X' gA) {W : SmallScheme₄} (t' : W ⟶ Sp T) (x : X'.Pt t') :
    pullback.lift (push hb t' x).1 t' (push hb t' x).2 = x.1 ≫ hb.pb.isoPullback.hom := by
  apply pullback.hom_ext
  · simp [pullback.lift_fst, push_val]
  · simp [pullback.lift_snd, x.2]
theorem lift_comp_endOnPullback (hb : IsBC φ X X' gA) (α : End X') {W : SmallScheme₄} (t' : W ⟶ Sp T) (x : X'.Pt t') :
    pullback.lift (push hb t' x).1 t' (push hb t' x).2 ≫ toF hb α = (push hb t' (ea α x)).1 := by
  rw [lift_push, toF]; simp [push_val]
theorem isHomOnPullback_endOnPullback (hb : IsBC φ X X' gA) (α : End X') : IsHomOnPullback X _ (toF hb α) (endOnPullback_comp_structureMap hb α) := by
  intro W t' P Q
  obtain ⟨x, rfl⟩ := push_surj hb t' P
  obtain ⟨y, rfl⟩ := push_surj hb t' Q
  have h := lift_comp_endOnPullback hb α t' (x + y)
  simp only [ea, map_add] at h
  exact h.trans (AbelianSchemeRigidity.mul_congr' X.L rfl _ _ _ _ (lift_comp_endOnPullback hb α t' x).symm (lift_comp_endOnPullback hb α t' y).symm)
theorem endOnPullback_injective (hb : IsBC φ X X' gA) {α β : End X'} (h : toF hb α = toF hb β) : α = β :=
  end_ext hb ((cancel_epi _).1 h)
theorem exists_endOnPullback_eq (hb : IsBC φ X X' gA) (F) (hF) (h : IsHomOnPullback X (spm φ) F hF) : ∃ α, toF hb α = F := by
  have w : (hb.pb.isoPullback.hom ≫ F) ≫ X.f = X'.f ≫ spm φ := by
    rw [Category.assoc, hF, hb.pb.isoPullback_hom_snd_assoc]
  let m : X'.Pt X'.f := ⟨hb.pb.lift _ _ w, hb.pb.lift_snd _ _ _⟩
  have hm : m.1 ≫ gA = hb.pb.isoPullback.hom ≫ F := hb.pb.lift_fst _ _ _
  have k : ∀ {W : SmallScheme₄} (t : W ⟶ Sp T) (x : X'.Pt t), (push hb t (Pt.res X' x.1 x.2 m)).1 =
      pullback.lift (push hb t x).1 t (push hb t x).2 ≫ F := fun t x => by
    rw [lift_push, push_val, Pt.res_val, Category.assoc, hm, Category.assoc]
  refine ⟨⟨m, fun t x y => push_inj hb t (Subtype.ext ?_)⟩, ?_⟩
  · rw [k]
    simp only [map_add]
    exact (h _ t (push hb t x) (push hb t y)).trans (AbelianSchemeRigidity.mul_congr' X.L rfl _ _ _ _ (k t x).symm (k t y).symm)
  · change _ ≫ m.1 ≫ gA = F
    rw [hm, Iso.inv_hom_id_assoc]
theorem endOnPullback_naturality (bh : HomBaseChange) (hb : IsBC φ X X' gA) {X'' : AbS T' g} {ψ : T →+* T'} {g' : X''.A ⟶ X'.A}
    (hb' : IsBC ψ X' X'' g') {φ'' : R →+* T'} {g'' : X''.A ⟶ X.A} (hb'' : IsBC φ'' X X'' g'') (e : g' ≫ gA = g'')
    (α : End X') (w) : toF hb'' (bcE bh hb' α) =
      pullback.lift (pullback.fst X.f (spm φ'')) (pullback.snd X.f (spm φ'') ≫ spm ψ) w ≫ toF hb α := by
  have : hb''.pb.isoPullback.hom ≫ pullback.lift (pullback.fst X.f (spm φ'')) (pullback.snd X.f (spm φ'') ≫ spm ψ) w
      = g' ≫ hb.pb.isoPullback.hom := by
    apply pullback.hom_ext
    · simp [pullback.lift_fst, e]
    · simp [pullback.lift_snd, hb'.pb.w]
  rw [← cancel_epi hb''.pb.isoPullback.hom, ← Category.assoc _ _ (toF hb α), this, toF, toF, Iso.hom_inv_id_assoc,
    Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc g', ← endBaseChange_comp bh hb', Category.assoc, e]
end
end UnitaryShimuraModels.Md
end
end
