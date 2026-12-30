import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.StageRings
import Gln.ArtinConjecture.AllFields.EveryField.OrdinaryHypotheses
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open ArtinSoluble (NatHyperfilter Iwasawa IsFiniteZpModule)
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [∀ j, Algebra W (R j)]

section
variable (W) {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ]
def Datum.iwasawaCharacterDatum (δ : S.Tor N →ₜ* Γ) : Datum N (StageRingProduct (Pat.StageRing W Γ)) S :=
  ⟨fun k => MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.pi fun _ => (Pat.StageRing.of W).comp ((QuotientGroup.mk' _).comp (δ.comp (S.emb k)).toMonoidHom)), 0, 0⟩

theorem Datum.ok_iw_of_isDeep (dp : S.IsDeep) (δ : S.Tor N →ₜ* Γ) : (Datum.iwasawaCharacterDatum W δ).Ok := by
  have st := StageRingComparison.isStage_stageRing W Γ
  have k (j) (g : Pat.Qt Γ j) : ¬ IsUnit ((Pat.StageRing.of W g).val - 1) :=
    (FixedFieldPlaces.nil_iff (st j) _).1 (FixedFieldPlaces.nil_of_pow (st j) (k := j + 1) (by rw [← Units.val_pow_eq_pow_val, ← map_pow, Pat.Qt.pow_eq_one, map_one, Units.val_one]))
  exact ⟨dp, st, fun i => ⟨fun _ _ => k _ _, fun _ _ => (FixedFieldPlaces.nil_iff (st _) _).1 .zero⟩⟩
end

def Datum.Under (y : Datum N (StageRingProduct R) S) (x : StageRingProduct R →+* A) (δ : ArtinAllFields.Pt (OO W) (S.Tor N) A) : Prop :=
  ∃ φ : ∀ i : StageIndex₂, Pat.StageRing W (S.Tor N) i.1 →ₐ[W] R i.1, (∀ i k h, φ i (Pat.StageRing.of W (S.emb k h : Pat.Qt (S.Tor N) i.1)).val = (y.δ k h).val i) ∧
    ∀ a, δ (Pat.lim W _ a) = x fun i => φ i (a i)

variable (W) in
theorem Datum.Ok.exists_under [IsLocalRing A] [IsNoetherianRing A] {y : Datum N (StageRingProduct R) S} (ok : y.Ok) {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x)
    (h : ∀ j, nilradical (R j) ^ (j + 1) = ⊥) : ∃! δ : ArtinAllFields.Pt (OO W) (S.Tor N) A, y.Under x δ := by
  have ex (i : StageIndex₂) : ∃! φ : Pat.StageRing W (S.Tor N) i.1 →ₐ[W] R i.1, ∀ k h, φ (Pat.StageRing.of W (S.emb k h : Pat.Qt (S.Tor N) i.1)).val = (y.δ k h).val i := by
    obtain ⟨n, o⟩ := FixedFieldPlaces.exists_order ok i.1
    let χ : S.Tor N →* R i.1 := (Units.coeHom _).comp (∏ k, ((y.at_ i).δ k).comp (Pi.evalMonoidHom _ k))
    have e (k h) : χ (Pi.mulSingle k h) = (y.at_ i).δ k h := congrArg Units.val (by simp [Pi.mulSingle_apply, apply_ite])
    replace o : ∀ k a, (y.at_ i).δ k a ^ p ^ n = 1 := o i.2
    refine (existsUnique_congr fun φ => ⟨fun a k h => (a _).trans (e k h), fun a g => ?_⟩).1 (StageRingComparison.existsUnique_stageRing_algHom W (ok.ring _).nil (h _) χ fun g =>
      FixedFieldPlaces.nil_of_pow (ok.ring _) (k := n) (by simp [χ, ← Finset.prod_pow, ← Units.val_pow_eq_pow_val, o]))
    rw [← Finset.univ_prod_mulSingle g, QuotientGroup.mk_prod, map_prod, Units.coe_prod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun k _ => (a k _).trans (e k _).symm
  choose φ e u using ex
  obtain ⟨δ, k⟩ := StageRingComparison.exists_limMap (R := Pat.StageRing W (S.Tor N)) (Pat.isLim W _) l (StageRingComparison.isStage_stageRing W _) ok.ring fun i => (φ i).toRingHom
  refine ⟨δ, ⟨φ, e, k⟩, fun δ' ⟨ψ, a, b⟩ => ?_⟩
  obtain rfl : ψ = φ := funext fun i => u i _ (a i)
  exact RingHom.ext ((Pat.isLim W _).surj.forall.2 fun c => (b c).trans (k c).symm)

namespace Num
variable (W) in
abbrev KroneckerClassFamily₂ := ℕ → D.X.KroneckerData W

variable (S N) in
def katz (κ : D.KroneckerClassFamily₂ W) (T : F.Lev) (la : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1) : D.Ops N S R := fun i =>
  Oper.zeta _ _ (D.lev T i.2) (fun s U => algebraMap W _ (Zeta.kernel (κ i.2) N N s U)) (la i)

structure Approx (x : StageRingProduct R →+* A) {T : F.Lev} (l : T.LevelClassGroup → A) (la : ∀ i : StageIndex₂, (Af D.K)ˣ → R i.1) : Prop where
  cls : ∀ i : StageIndex₂, IsClassFn (D.lev T i.2) (la i)
  lim : ∀ a : StageIndex₂ → (Af D.K)ˣ, x (fun i => la i (a i)) = l (Filter.limUnder NatHyperfilter fun j => D.limCl T fun m => a (j, m))

theorem exists_approx [IsLocalRing A] [IsNoetherianRing A] {x : StageRingProduct R →+* A} (h : Pat.IsLim StageUltrafilter₃ x) {T : F.Lev} {l : T.LevelClassGroup → A} (hl : CyclicPatchedModules.IsLetter l) :
    ∃ la, D.Approx x l la := by
  obtain ⟨la, c, e⟩ := StageRingComparison.exists_approx h hl
  refine ⟨fun i => if IsClassFn (D.lev T i.2) (la i ∘ FixedFieldPlaces.up F D.fld i.2) then la i ∘ FixedFieldPlaces.up F D.fld i.2 else 0, fun i => ?_, fun a => ?_⟩
  · split_ifs with k; exacts [k, Pat.cls_const 0]
  simp only [limCl_eq]
  exact (h.congr ((StageRingComparison.cls_up D c).mono fun i k => congrFun (if_pos k) (a i))).trans (e fun i => FixedFieldPlaces.up F D.fld i.2 (a i))

variable {D} in
theorem Approx.lim_up {x : StageRingProduct R →+* A} {T : F.Lev} {l : T.LevelClassGroup → A} {la} (h : D.Approx x l la) (a : StageIndex₂ → (Af D.K)ˣ) :
    x (fun i => la i (a i)) = l (Pat.limCl T fun i => FixedFieldPlaces.up F D.fld i.2 (a i)) := by simp only [h.lim, limCl_eq, Pat.limCl]

def IsEventuallySameKroneckerClass (κ₀ : Pat.KroneckerClassFamily E W) (κ : D.KroneckerClassFamily₂ W) : Prop := ∀ᶠ m in NatHyperfilter,
  (⟨F.field m, inferInstance, F.side m, κ₀ F m⟩ : Σ' (K : IntermediateField ℚ ArtinSoluble.Qb) (_ : NumberField K) (X : Side p (FieldType₂ K)), X.KroneckerData W) = ⟨D.fld, D.nf, D.X, κ m⟩

theorem exists_isEventuallySameKernel (κ₀ : Pat.KroneckerClassFamily E W) : ∃ κ, D.IsEventuallySameKroneckerClass κ₀ κ := by
  have k {K L : IntermediateField ℚ ArtinSoluble.Qb} [a : NumberField K] [b : NumberField L] (e : L = K) {X X'} (h : HEq X' X) (κ') :
      ∃ κ, (⟨L, b, X', κ'⟩ : Σ' (K : IntermediateField ℚ ArtinSoluble.Qb) (_ : NumberField K) (X : Side p (FieldType₂ K)), X.KroneckerData W) = ⟨K, a, X, κ⟩ := by
    subst e; cases h; exact ⟨κ', rfl⟩
  exact ((FixedFieldPlaces.ae D).mono fun m e => k e (X := D.X) (X' := F.side m) (FixedFieldPlaces.side_heq D e) (κ₀ F m)).choice

variable {D} in
theorem IsEventuallySameKroneckerClass.same {κ₀ : Pat.KroneckerClassFamily E W} {κ} (h : D.IsEventuallySameKroneckerClass κ₀ κ) : ∀ᶠ m in NatHyperfilter, StageRingComparison.SameKroneckerClass (κ m) (F.side m) (κ₀ F m) (FixedFieldPlaces.up F D.fld m) (FixedFieldPlaces.placeToStage F D.fld m) := by
  have k {K L : IntermediateField ℚ ArtinSoluble.Qb} {a : NumberField K} {b : NumberField L} {X : Side p (FieldType₂ K)} {X' : Side p (FieldType₂ L)} {κ κ'}
      (e : (⟨L, b, X', κ'⟩ : Σ' (K : IntermediateField ℚ ArtinSoluble.Qb) (_ : NumberField K) (X : Side p (FieldType₂ K)), X.KroneckerData W) = ⟨K, a, X, κ⟩) :
      StageRingComparison.SameKroneckerClass κ X' κ' (FieldType₂.ideleTransport K L) (FieldType₂.placeTransport₂ K L) := by
    cases e; rw [FieldType₂.idl_self_eq_id, FieldType₂.plc_self_eq_id]; exact .refl
  exact Filter.Eventually.mono h fun m e => (k e :)

def kr (𝒪 : OrdTh E W) : D.KroneckerClassFamily₂ W := (D.exists_isEventuallySameKernel 𝒪.κ).choose

variable {D} {κ₀ : Pat.KroneckerClassFamily E W} {κ : D.KroneckerClassFamily₂ W} (h : D.IsEventuallySameKroneckerClass κ₀ κ) {𝒮 : Set (S.Fam (N + 1))} {𝒜 : ℕ → Set (Pos D.K)} (su : 𝒜 = D.supp 𝒮 ∨ 𝒮 = .univ ∧ 𝒜 = ⊤)
include h su

theorem IsEventuallySameKroneckerClass.iso (dp : S.IsDeep) {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (δ : S.Tor (N + 1) →ₜ* Γ) :
    ∃ e : ((Pat.real κ₀).ch δ).Y 𝒮 ≅ D.patchedFlagComplex (Pat.lim W Γ) 𝒜 (.iwasawaCharacterDatum W δ),
      (∀ T ≥ S, ∀ l la, D.Approx (Pat.lim W Γ) l la → ((Pat.real κ₀).ch δ).Z 𝒮 T l ≫ e.hom = e.hom ≫ D.patchedOperatorEnd _ 𝒜 (D.katz _ S κ T la) _) ∧
      ∀ v ∉ S.primes, ∀ k, ((Pat.real κ₀).ch δ).hecke 𝒮 v k ≫ e.hom = e.hom ≫ D.patchedOperatorEnd _ 𝒜 (D.hecke _ S _ v k) _ := by
  obtain ⟨e, z, t⟩ := StageRingComparison.exists_iso (R := Pat.StageRing W Γ) D (Pat.isLim W Γ) h.same su (Datum.ok_iw_of_isDeep W dp δ) (Pat.chr W δ) fun i k a c e => by
    simp only [Pat.chr, MonoidHom.comp_apply, e]; rfl
  refine ⟨e, fun T le l la ap => ?_, t⟩
  have cl : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, IsClassFn (T.st i.2) (la i ∘ FixedFieldPlaces.down F D.fld i.2) := Pat.StageUltrafilter₃.of_forall fun j => by
    filter_upwards [FixedFieldPlaces.ae_same D, FixedFieldPlaces.placeToStage_lev D T] with m s e
    rw [← e, s.classFn]; simpa only [Function.comp_def, s.left] using ap.cls (j, m)
  have a : Pat.Approx l (Pat.approx l) := by
    refine .approx (la := fun i => if IsClassFn (T.st i.2) (la i ∘ FixedFieldPlaces.down F D.fld i.2) then la i ∘ FixedFieldPlaces.down F D.fld i.2 else 0) ⟨fun i => ?_, fun a => ?_⟩
    · split_ifs with k; exacts [k, Pat.cls_const 0]
    exact ((Pat.isLim W Γ).congr (cl.mono fun i k => congrFun (if_pos k) (a i))).trans ((ap.lim_up fun i => FixedFieldPlaces.down F D.fld i.2 (a i)).trans
      (congrArg (fun f : ℕ → T.LevelClassGroup => l (Filter.limUnder (NatHyperfilter : Filter ℕ) f)) (funext fun j => FixedFieldPlaces.recCl_congr T ((FixedFieldPlaces.ae_same D).mono fun m s => s.right (a (j, m))))))
  exact z T le _ _ a.cls ap.cls fun b => (a.lim _).trans (ap.lim_up b).symm

theorem IsEventuallySameKroneckerClass.lift [IsLocalRing A] [IsNoetherianRing A] [∀ j, Module.Finite W (R j)] {y : Datum (N + 1) (StageRingProduct R) S} (ok : y.Ok) {x : StageRingProduct R →+* A} (l : Pat.IsLim StageUltrafilter₃ x)
    {δ : ArtinAllFields.Pt (OO W) (S.Tor (N + 1)) A} (un : y.Under x δ) : ∃ L : ArtinAllFields.OperatorCalculus.Lift δ (((Pat.real κ₀).ch (.id _)).Y 𝒮) (D.patchedFlagComplex x 𝒜 y),
      (∀ T ≥ S, ∀ l la, CyclicPatchedModules.IsLetter l → D.Approx x (δ ∘ l) la → L.map (((Pat.real κ₀).ch (.id _)).Z 𝒮 T l) = D.patchedOperatorEnd x 𝒜 (D.katz _ S κ T la) y) ∧
      ∀ v ∉ S.primes, ∀ k, L.map (((Pat.real κ₀).ch (.id _)).hecke 𝒮 v k) = D.patchedOperatorEnd x 𝒜 (D.hecke _ S _ v k) y := by
  obtain ⟨φ, eφ, eδ⟩ := un
  obtain ⟨χ, eχ⟩ : ∃ χ : ∀ i : StageIndex₂, Fin (N + 1) → Pat.StageIdeles F i →* (R i.1)ˣ, ∀ i k a, χ i k a = φ i (Pat.chr W (.id (S.Tor (N + 1))) i k a) :=
    ⟨fun i k => (Units.map (φ i).toMonoidHom).comp (Pat.chr W (.id _) i k), fun _ _ _ => rfl⟩
  obtain ⟨e, z, t⟩ := StageRingComparison.exists_iso D l h.same su ok χ fun i k a c e => Units.ext (by
    simp only [eχ, Pat.chr, MonoidHom.comp_apply, e]; exact eφ i k c)
  obtain ⟨M, z', t'⟩ := StageRingComparison.exists_lift l ok.ring κ₀ _ 𝒮 φ eδ eχ
  obtain ⟨L, k⟩ := StageRingComparison.lift_iso M e
  refine ⟨L, fun T le f la hf ap => ?_, fun v n i => k _ _ _ (t' v n i) (t v n i)⟩
  have a := Pat.approx_spec hf
  exact k _ _ _ (z' T le f hf) (z T le _ _ (fun i => Pat.cls_comp (a.cls i) (φ i)) ap.cls fun b => by rw [← eδ, a.lim, ap.lim_up, Function.comp_apply])

end ArtinAllFields.EF.Sh.Num
