import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.UniversalRing
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory _root_.ArtinAllFields.Cx HomotopyMultiplicities ArtinSoluble.CA
open ArtinAllFields.OperatorCalculus (tens)
variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A B Λ U L : Type} [CommRing A] [CommRing B] [CommRing Λ]
  [CommRing U] [IsCNL U] [Algebra ℤ_[p] U] [Field L] {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] [∀ j, CommRing (R' j)] [∀ j, Algebra ℤ_[p] (R' j)]

namespace HomotopyMultiplicities
theorem small_map {y : Datum N A S} (h : y.Small) (f : A →+* B) [IsLocalHom f] : (y.map f).Small :=
  ⟨fun i a u => h.δ i a (.of_map f _ (by rwa [map_sub, map_one])), fun v i u => h.η v i (.of_map f _ u)⟩

theorem map_map (y : Datum N A S) (f : A →+* B) (g : B →+* Λ) : (y.map f).map g = y.map (g.comp f) := rfl

structure Comes (y : Datum N (StageRingProduct R) S) (y' : Datum N (StageRingProduct R') S) (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) : Prop where
  ok : y.Ok
  ok' : (y.map (sqMap φ)).Ok
  alike : (y.map (sqMap φ)).Alike y'

theorem comes_of [∀ j, Algebra U (R j)] (st : ∀ j, IsSt p (R j)) {u : Datum N U S} (h : u.IsUniv) {y : Datum N (StageRingProduct R') S} (ok : y.Ok)
    (H : ∀ i : StageIndex₂, ∃ φ : R i.1 →+* R' i.1, (u.map (φ.comp (algebraMap U _))).Alike (y.at_ i)) {x : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x) :
    ∃ φ, Comes (u.map (algebraMap U (StageRingProduct R))) y φ ∧ FactorsThroughGerm (x.comp (sqMap φ)) ∧ (u.map ((x.comp (sqMap φ)).comp (algebraMap U _))).Alike (y.map x) := by
  choose φ e using H
  have al : ((u.map (algebraMap U _)).map (sqMap φ)).Alike y := ⟨fun k a => funext fun i => (e i).δ k a, fun k a => funext fun i => (e i).η k a⟩
  have l (i : StageIndex₂) : IsLocalHom ((φ i).comp (algebraMap U _)) := have := (ok.ring i.1).isLocal; h.isLocalHom (ok.ring i.1).nil.not_isUnit (e i) (ok.small i)
  refine ⟨φ, ⟨⟨ok.deep, st, fun i => ?_⟩, ⟨ok.deep, ok.ring, fun i => small_map h.small ((φ i).comp (algebraMap U _))⟩, al⟩,
    fun a z => ae _ (z.mono fun i z => (congrArg (φ i) z).trans (map_zero _)), al.map x⟩
  have := isLocalHom_of_comp (algebraMap U _) (φ i)
  exact small_map h.small (algebraMap U (R i.1))

theorem exists_common [IsLocalRing A] [IsNoetherianRing A] (hp : ¬ IsUnit (p : A)) {x : StageRingProduct R →+* A} {x' : StageRingProduct R' →+* A} {y : Datum N (StageRingProduct R) S} {y' : Datum N (StageRingProduct R') S}
    (ae : FactorsThroughGerm x) (ae' : FactorsThroughGerm x') (ok : y.Ok) (ok' : y'.Ok) {z : Datum N A S} (sm : z.Small) (a : (y.map x).Alike z) (a' : (y'.map x').Alike z) :
    ∃ (R₀ : ℕ → Type) (_ : ∀ j, CommRing (R₀ j)) (_ : ∀ j, Algebra ℤ_[p] (R₀ j)) (y₀ : Datum N (StageRingProduct R₀) S) (φ : _) (φ' : _),
      Comes y₀ y φ ∧ Comes y₀ y' φ' ∧ x.comp (sqMap φ) = x'.comp (sqMap φ') := by
  obtain ⟨U, _, _, _, u, h⟩ := exists_univ N S
  obtain ⟨m, H⟩ := h.exists_stages ok
  obtain ⟨m', H'⟩ := h.exists_stages ok'
  obtain ⟨n, l, l'⟩ := exists_ge_ge m m'
  obtain ⟨φ, c, b, e⟩ := comes_of (R := fun j => TruncatedStageRing U (n j)) (fun _ => isSt_st h.p_mem _) h ok (H n l) ae
  obtain ⟨φ', c', b', e'⟩ := comes_of (R := fun j => TruncatedStageRing U (n j)) (fun _ => isSt_st h.p_mem _) h ok' (H' n l') ae'
  exact ⟨fun j => TruncatedStageRing U (n j), _, inferInstance, _, φ, φ', c, c', h.lim_ext hp b b' sm (e.trans a) (e'.trans a')⟩

theorem part_wild_lim_eq_wildPartLimit (a) : S.part {v | Gal.Wild v.1} (D.lim S fun _ => a) = D.toH S a := by
  rw [FixedFieldPlaces.wildPartLimit_apply, D.lim_part S (fun _ => wild p D.K)]; simp only [(D.stagePlace_wild _ _).1, Filter.eventually_const]

theorem ordWild_congr {S'} {y : Datum N (StageRingProduct R) S} {z : Datum N (StageRingProduct R) S'} (ok : y.Ok) (ok' : z.Ok) (h : ∀ i a, y.δ i (D.toH S a) = z.δ i (D.toH S' a)) :
    D.ordWild y = D.ordWild z := funext fun i => by
  have e : D.X.wt (wild p _) (D.stageCharacter₂ y i) = D.X.wt (wild p _) (D.stageCharacter₂ z i) := Finset.prod_congr rfl fun k _ => MonoidHom.ext fun t => by
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.mul_apply, D.stageCharacter_part_wild ok, D.stageCharacter_part_wild ok', Datum.map, h]
  exact congrArg (fun 𝔅 => one.obj ((ind 𝔅).obj (.trivial (R i.1) Unit (R i.1)))) (by rw [psRel, psRel, e])

variable (Λ) in
theorem exists_point [IsLocalRing Λ] [IsNoetherianRing Λ] (𝔭 : Ideal Λ) [𝔭.IsPrime] :
    ∃ (L : Type) (_ : Field L) (f : OO Λ →+* L), RingHom.ker (f.comp ((Pat.ultraLimitHom Λ).comp (Pi.constRingHom StageIndex₂ Λ))) = 𝔭 := by
  obtain ⟨q, e⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := Λ) (B := ArtinSoluble.UltraRing Λ) ⟨𝔭, ‹_›⟩
  obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ)) q
  have s {A : Type} [CommRing A] (q : PrimeSpectrum A) : ∃ (L : Type) (_ : Field L) (f : A →+* L), ∀ a, f a = 0 ↔ a ∈ q.1 :=
    ⟨q.1.ResidueField, inferInstance, algebraMap _ _, fun _ => Ideal.algebraMap_residueField_eq_zero⟩
  obtain ⟨L, i, f, h⟩ := s q
  refine ⟨L, i, f, .trans ?_ (congrArg PrimeSpectrum.asIdeal e)⟩
  exact Ideal.ext fun a => h (algebraMap _ _ (algebraMap Λ (ArtinSoluble.UltraRing Λ) a))

variable (Λ) in
theorem ae_lim [IsLocalRing Λ] [IsNoetherianRing Λ] : FactorsThroughGerm (lim Λ) := factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ)) (isLim_lim Λ)

theorem above_tens {Y : ArtinAllFields.OperatorCalculus.Cx A} {i} (h : Subsingleton (Y.X i)) (f : A →+* B) : Subsingleton (((tens f).cx.obj Y).X i) :=
  ModuleCat.subsingleton_of_isZero ((tens f).F.map_isZero (ModuleCat.isZero_iff_subsingleton.2 h))

section
variable {G ι κ : Type} [Group G] {Φ Φ' : (∀ i : StageIndex₂, RepCochainComplex (R i.1) G) ⥤ ArtinAllFields.OperatorCalculus.Cx A} (op : κ → End Φ) {C C' : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G} (u : ι → (C ⟶ C)) (c : Comm u)

def hkG : HeckeKoszulComplex A ι κ := ⟨⟨Φ.obj C, fun a => Φ.map (u a), c.map Φ⟩, fun a => ⟨(op a).app C, fun _ => (op a).naturality _⟩⟩
def stage (i : StageIndex₂) : Kos ι (Rep.{0} (R i.1) G) := ⟨C i, fun a => u a i, fun a b => congrFun (c a b) i⟩
def less (K : Kos ι (Rep.{0} B G)) (s : ι → B) : Kos ι (Rep.{0} B G) := ⟨K.C, fun a => K.U a - s a • 𝟙 _, fun a b => by
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, K.comm a b]
  module⟩
open MonoidalCategory in
def times (M : Rep.{0} B G) (σ : ι → (M ⟶ M)) (V : RepCochainComplex B G) : Kos ι (Rep.{0} B G) :=
  ⟨(onComplexes (tensorRight M)).obj V, fun a => (NatTrans.mapHomologicalComplex ((tensoringRight _).map (commOr σ a)) _).app V,
    fun a b => HomologicalComplex.hom_ext _ _ fun k => Comm.map (commOr_comm σ) (tensorLeft (V.X k)) a b⟩

theorem hkG_congr {u' : ι → (C' ⟶ C')} {c'} (h : stage u c = stage u' c') : hkG op u c = hkG op u' c' :=
  congrArg (fun Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) G) => hkG op (C := fun i => (Z i).C) (fun a i => (Z i).U a) fun a b => funext fun i => (Z i).comm a b) h

variable [Fintype ι]
theorem HeckeKoszulComplex.op_facts (Z : HeckeKoszulComplex A ι κ) (s) (b : ∃ r, Betti 1 Z.K.C r) {q} (pf : Perf q Z.K.C) (ab : ∀ i > 0, Subsingleton (Z.K.C.X i)) (c : Comm Z.T) :
    (∃ r, Betti 1 (kos.obj (Z.sub s)) r) ∧ Perf q (kos.obj (Z.sub s)) ∧ (∀ i > 0, Subsingleton ((kos.obj (Z.sub s)).X i)) ∧ Comm (Z.op s) :=
  have : Comm (Z.operatorOnSub s) := fun a b => Subtype.ext (congrArg Subtype.val (c a b) :)
  ⟨betti_cones (K := Z.sub s) b _, perf_kos (K := Z.sub s) pf, above_kos (K := Z.sub s) ab, this.map kos⟩

structure IsTens (f : A →+* B) {Ψ : (∀ i : StageIndex₂, RepCochainComplex (R i.1) G) ⥤ ArtinAllFields.OperatorCalculus.Cx B} (op' : κ → End Ψ) : Prop where
  out : ∀ s, Like (((hkG op u c).map f).op s) ((hkG op' u c).op s)

theorem isTens_patch {K : Type} [Field K] [NumberField K] (X : Side p K) (S : ℕ → Set (Pl K)) (x : StageRingProduct R →+* A) (𝔅 : ∀ i : StageIndex₂, Set (GA K N × G × R i.1)) (𝒜)
    (T : κ → ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2)) (f : A →+* B) :
    IsTens (fun a => patchOp X S x 𝔅 𝒜 (T a)) u c f fun a => patchOp X S (f.comp x) 𝔅 𝒜 (T a) := by
  have k {Θ : (∀ i : StageIndex₂, RepCochainComplex (R i.1) G) ⥤ ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)} (t : κ → (Θ ⟶ Θ)) {P : _ ⥤ ArtinAllFields.OperatorCalculus.Cx A} {P'} (e : P ⋙ (tens f).cx ≅ P') :
      IsTens (fun a => Functor.whiskerRight (t a) P) u c f fun a => Functor.whiskerRight (t a) P' :=
    ⟨fun s => HeckeKoszulComplex.like _ _ s (f := e.hom.app (Θ.obj C)) ⟨.ofIso (e.app _), rfl⟩ (fun _ => e.hom.naturality _) fun _ => e.hom.naturality _⟩
  exact k _ (nonempty_patF_comp_tens_iso x f).some

structure IsKos (W : ∀ i : StageIndex₂, RepCochainComplex (R i.1) G) (s : ι → A) : Prop where out : Like (fun a => (op a).app W) ((hkG op u c).op s)

theorem isKos_patch {K : Type} [Field K] [NumberField K] (X : Side p K) (S : ℕ → Set (Pl K)) (x : StageRingProduct R →+* A) (𝔅 : ∀ i : StageIndex₂, Set (GA K N × G × R i.1)) (𝒜)
    (T : κ → ∀ i : StageIndex₂, Oper N (R i.1) X (S i.2)) (s : ι → StageRingProduct R) {W} (h : W = fun i => kos.obj (less (stage u c i) (s · i))) :
    IsKos (fun a => patchOp X S x 𝔅 𝒜 (T a)) u c W fun a => x (s a) := by
  subst h
  have k {Φ : (∀ i : StageIndex₂, RepCochainComplex (R i.1) G) ⥤ ArtinAllFields.OperatorCalculus.Cx A} (op : κ → End Φ)
      (l : ∀ (f g : C ⟶ C) (a b : StageRingProduct R), Φ.map (X := C) (Y := C) (fun i => a i • f i + b i • g i) = x a • Φ.map f + x b • Φ.map g)
      (h : ∀ Z : ∀ i : StageIndex₂, Kos ι (Rep.{0} (R i.1) G), HomotopyMultiplicities.Conj (fun a => (op a).app fun i => kos.obj (Z i))
        fun a => kos.map (X := patchKos Φ Z) (Y := patchKos Φ Z) ⟨(op a).app _, fun _ => (op a).naturality _⟩) :
      IsKos op u c (fun i => kos.obj (less (stage u c i) (s · i))) fun a => x (s a) := by
    refine ⟨((h fun i => less (stage u c i) (s · i)).trans ?_).like⟩
    unfold HeckeKoszulComplex.op
    refine HomotopyMultiplicities.Conj.map ?_ kos
    refine conj_kos (.refl (Φ.obj C)) (HeckeKoszulComplex.carries_refl fun a => ?_) (HeckeKoszulComplex.carries_refl fun _ => rfl)
    have := l (u a) (𝟙 C) 1 (-s a)
    simp only [Pi.one_apply, Pi.neg_apply, map_one, map_neg, one_smul, neg_smul, ← sub_eq_add_neg, CategoryTheory.Functor.map_id] at this
    exact this
  obtain ⟨e, h, -⟩ := patch_kos (ι := ι) X S x 𝔅 𝒜
  exact k _ (patch_linear X S x 𝔅 𝒜) fun Z => ⟨e Z, fun a => h Z (T a)⟩
end
end HomotopyMultiplicities

namespace Num
variable (𝒜 : ℕ → Set (Pos D.K)) (x : StageRingProduct R →+* A) (y : Datum N (StageRingProduct R) S)

theorem sym_app_comm (V : Tower N D.K R) : Comm fun a => (D.sym y a).app V := fun a b => funext fun i => NatTrans.congr_app (D.symAt_comm y i a b) (V i)

def heckeKoszulOfTower (V : Tower N D.K R) : HeckeKoszulComplex A (Tame S × Fin N) (F.Prime × ℕ) := hkG (fun a => D.op x 𝒜 (D.hecke N S R a.1 a.2)) _ (D.sym_app_comm y V)

theorem stage_sym (V : Tower N D.K R) (i) : stage _ (D.sym_app_comm y V) i =
    times (chart p N (fun v : Tame S => D.gen v i.2) (y.at_ i).poly) (fun a => chartT p N _ _ a.1 a.2) (V i) := rfl
theorem sharp_less (V : Tower N D.K R) : (D.sharp y).obj V = fun i => kos.obj (less (stage _ (D.sym_app_comm y V) i) fun a => y.s a.1 a.2 i) := by
  have e (i) : less (stage _ (D.sym_app_comm y V) i) (fun a => y.s a.1 a.2 i) = (Kos.ofNat (D.symAt y i) (D.symAt_comm y i) fun a => y.s a.1 a.2 i).obj (V i) := rfl
  funext i
  rw [e, sharp, Functor.pi_obj, Functor.comp_obj]

abbrev hkx := D.heckeKoszulOfTower 𝒜 x y (D.ordWild y)

theorem op_hecke_comm (V : Tower N D.K R) : Comm fun a : F.Prime × ℕ => (D.op x 𝒜 (D.hecke N S R a.1 a.2)).app V := fun a b => by
  have m (T T' : D.Ops N S R) : D.op x 𝒜 (T * T') = D.op x 𝒜 T * D.op x 𝒜 T' := patchOp_mul ..
  have : D.hecke N S R b.1 b.2 * D.hecke N S R a.1 a.2 = D.hecke N S R a.1 a.2 * D.hecke N S R b.1 b.2 := funext fun i => ExactFreeChains.hecke_comm (D.isLev S i.2) ..
  exact NatTrans.congr_app ((m _ _).symm.trans ((congrArg _ this).trans (m _ _))) V

theorem heckeComplex_comm : Comm (D.hkx 𝒜 x y).T := fun a b => Subtype.ext (D.op_hecke_comm 𝒜 x _ a b)

theorem heckeComplex_above : ∀ i > 0, Subsingleton ((D.hkx 𝒜 x y).K.C.X i) := patch_above _ _ _ _ _ fun i k h =>
  (MonoidalCategory.tensorRight (D.chartMod y i)).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ k h.ne')

theorem like_sop_hecke_hkx_op : Like (fun a : F.Prime × ℕ => D.sop 𝒜 x y (D.hecke N S R a.1 a.2)) ((D.hkx 𝒜 x y).op fun a => x (y.s a.1 a.2)) := by
  have : IsKos (fun a : F.Prime × ℕ => D.op x 𝒜 (D.hecke N S R a.1 a.2)) _ (D.sym_app_comm y (D.ordWild y)) ((D.sharp y).obj (D.ordWild y)) fun a => x (y.s a.1 a.2) :=
    isKos_patch _ _ D.X (D.lev S) x _ 𝒜 _ _ (D.sharp_less y _)
  rw [hkx, heckeKoszulOfTower]
  exact this.1

theorem like_point (f : A →+* B) (s) : Like (((D.hkx 𝒜 x y).map f).op s) ((D.hkx 𝒜 (f.comp x) y).op s) := by
  have : IsTens (fun a : F.Prime × ℕ => D.op x 𝒜 (D.hecke N S R a.1 a.2)) _ (D.sym_app_comm y (D.ordWild y)) f fun a => D.op (f.comp x) 𝒜 (D.hecke N S R a.1 a.2) :=
    isTens_patch _ _ D.X (D.lev S) x _ 𝒜 _ f
  rw [hkx, hkx, heckeKoszulOfTower, heckeKoszulOfTower]
  exact this.1 s

theorem like_tens (f : A →+* B) (s) : Like (fun a => (tens f).cx.map ((D.hkx 𝒜 x y).op s a)) ((D.hkx 𝒜 (f.comp x) y).op (f ∘ s)) :=
  ((D.hkx 𝒜 x y).op_map s f).like.trans (D.like_point 𝒜 x y f (f ∘ s))

variable {𝒜 x y} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤)

theorem heckeComplex_congr {z} (ok : y.Ok) (ok' : z.Ok) (h : y.Alike z) : D.hkx 𝒜 x y = D.hkx 𝒜 x z := by
  rw [hkx, hkx, HomotopyMultiplicities.ordWild_congr D ok ok' fun i a => Units.ext (by rw [← part_wild_lim_eq_wildPartLimit, h.δ]), heckeKoszulOfTower, heckeKoszulOfTower]
  refine hkG_congr _ _ _ (funext fun i => ?_)
  rw [stage_sym, stage_sym, show (y.at_ i).poly = (z.at_ i).poly from funext fun v => by simp only [Datum.poly, Datum.map, Function.comp_apply, h.η]]

include h𝒜 in
theorem like_change (ok : y.Ok) [∀ j, IsSt p (R' j)] (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) {x : StageRingProduct R' →+* A} (ae : FactorsThroughGerm x) (s) :
    Like ((D.hkx 𝒜 (x.comp (sqMap φ)) y).op s) ((D.hkx 𝒜 x (y.map (sqMap φ))).op s) := by
  obtain ⟨c, k, a, b, i⟩ : ∃ (c : (D.cx S (x.comp (sqMap φ)) 𝒜).obj ((D.charted y).obj (D.ordWild y)) ⟶ (D.cx S x 𝒜).obj ((D.charted (y.map (sqMap φ))).obj (D.ordWild (y.map (sqMap φ))))) (k : ℕ),
      (Carries c (fun T : D.Ops N S R => (D.op _ 𝒜 T).app _) fun T => (D.op x 𝒜 (D.push S φ T)).app _) ∧
      (Carries c (fun a => (D.cx S _ 𝒜).map ((D.sym y a).app _)) fun a => (D.cx S x 𝒜).map ((D.sym _ a).app _)) ∧ Isog (((1 : ℕ) : A) ^ k) c :=
    D.change_charted φ ok ae h𝒜 .ord fun i => (D.nonempty_baseChange_ordWild φ ok i).some
  refine HeckeKoszulComplex.like _ _ s (f := c) (i.isHomotopyEquivalence_of_isog_of_isUnit (by simp)) b fun v => ?_
  have e : D.push S φ (D.hecke N S R v.1 v.2) = D.hecke N S R' v.1 v.2 := funext fun i => by
    by_cases h : D.pl v.1 i.2 ∈ D.lev S i.2
    · simpa only [push, hecke, Oper.hecke, if_pos h, map_zero] using Oper.push_algebraMap (N := N) (X := D.X) (S := D.lev S i.2) (φ i) le_rfl 0
    · exact Oper.push_hecke (φ i) le_rfl (D.isLev S _) (D.isLev S _) _ h _
  have := a (D.hecke N S R v.1 v.2)
  simp only [e] at this
  exact this

include h𝒜 in
theorem like_heckeComplex [IsLocalRing A] [IsNoetherianRing A] (hp : ¬ IsUnit (p : A)) {x' : StageRingProduct R' →+* A} {y' : Datum N (StageRingProduct R') S} (ae : FactorsThroughGerm x) (ae' : FactorsThroughGerm x')
    (ok : y.Ok) (ok' : y'.Ok) {z : Datum N A S} (sm : z.Small) (a : (y.map x).Alike z) (a' : (y'.map x').Alike z) (f : A →+* B) (s) :
    Like ((D.hkx 𝒜 (f.comp x) y).op s) ((D.hkx 𝒜 (f.comp x') y').op s) := by
  obtain ⟨R₀, _, _, y₀, φ, φ', c, c', e⟩ := exists_common hp ae ae' ok ok' sm a a'
  have := ok.ring; have := ok'.ring
  have l := D.like_change h𝒜 c.ok φ (ae.comp f) s
  have l' := D.like_change h𝒜 c.ok φ' (ae'.comp f) s
  rw [RingHom.comp_assoc, e, D.heckeComplex_congr c.ok' ok c.alike] at l
  rw [RingHom.comp_assoc, D.heckeComplex_congr c'.ok' ok' c'.alike] at l'
  exact l.symm.trans l'

variable (𝒜) in
structure IsModel (e : Datum N Λ S) {Y : ArtinAllFields.OperatorCalculus.Cx Λ} (T : F.Prime × ℕ → (Y ⟶ Y)) : Prop where
  deep : S.IsDeep
  p_mem : ¬ IsUnit (p : Λ)
  small : e.Small
  betti : ∃ r, Betti 1 Y r
  perf : Perf (p : Λ) Y
  above : ∀ i > 0, Subsingleton (Y.X i)
  comm : Comm T
  like : ∀ {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)] {A B : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing B]
    {x : StageRingProduct R →+* A} {y : Datum N (StageRingProduct R) S} (b : Λ →+* A) [IsLocalHom b], FactorsThroughGerm x → y.Ok → (y.map x).Same (e.map b) → ∀ f : A →+* B,
      Like (fun a : F.Prime × ℕ => D.sop 𝒜 (f.comp x) y (D.hecke N S R a.1 a.2)) fun a => (tens (f.comp b)).cx.map (T a)

section
include h𝒜
theorem heckeComplex_betti (ok : y.Ok) (ae : FactorsThroughGerm x) : ∃ r, Betti 1 (D.hkx 𝒜 x y).K.C r := by
  rw [← Nat.cast_one]; exact IsFin.betti_charted .ord ok ae h𝒜
theorem heckeComplex_perf (ok : y.Ok) (ae : FactorsThroughGerm x) : Perf (p : A) (D.hkx 𝒜 x y).K.C := IsFin.perf_charted .ord ok ae h𝒜

theorem isModel_univ (dp : S.IsDeep) (hp : ¬ IsUnit (p : Λ)) {e : Datum N Λ S} (sm : e.Small) {u : Datum N U S} (h : u.IsUniv) {ξ : StageRingProduct (TruncatedStageRing U) →+* U}
    (hξ : FactorsThroughGerm ξ ∧ ξ.comp (algebraMap U _) = .id U) {g : U →+* Λ} (a : (u.map g).Alike e) :
    D.IsModel 𝒜 e ((D.hkx 𝒜 (g.comp ξ) u.st).op fun a => e.s a.1 a.2) := by
  have o := h.small.ok dp h.p_mem
  obtain ⟨h1, h2, h3, h4⟩ := (D.hkx 𝒜 (g.comp ξ) u.st).op_facts (fun a => e.s a.1 a.2) (D.heckeComplex_betti h𝒜 o (hξ.1.comp g)) (D.heckeComplex_perf h𝒜 o (hξ.1.comp g))
    (D.heckeComplex_above _ _ _) (D.heckeComplex_comm _ _ _)
  refine ⟨dp, hp, sm, h1, h2, h3, h4, ?_⟩
  intro R _ _ A B _ _ _ _ x y b _ ae ok same f
  have e₁ : u.st.map (b.comp (g.comp ξ)) = (u.map g).map b := congrArg (fun i => ((u.map i).map g).map b) hξ.2
  have e₂ : (fun a : Tame S × Fin N => f.comp x (y.s a.1 a.2)) = f.comp b ∘ fun a => e.s a.1 a.2 := funext fun a => congrArg f (congrFun₂ same.s a.1 a.2)
  refine (D.like_sop_hecke_hkx_op 𝒜 _ y).trans (.trans ?_ (D.like_tens 𝒜 (g.comp ξ) u.st (f.comp b) fun a => e.s a.1 a.2).symm)
  rw [e₂, RingHom.comp_assoc]
  exact D.like_heckeComplex h𝒜 (fun k => hp (.of_map b _ (by rwa [map_natCast]))) ae ((hξ.1.comp g).comp b) ok o (small_map sm b)
    ⟨fun i a => congrArg _ (same.δ i a), congrFun₂ same.η⟩ (e₁ ▸ a.map b) f _

theorem exists_model [IsCNL Λ] (dp : S.IsDeep) (hp : ¬ IsUnit (p : Λ)) {e : Datum N Λ S} (sm : e.Small) : ∃ Y T, D.IsModel 𝒜 e (Y := Y) T := by
  obtain ⟨U, _, _, _, u, h⟩ := exists_univ N S
  obtain ⟨ξ, l⟩ := h.exists_lim
  obtain ⟨g, a⟩ := h.ex hp sm
  exact ⟨_, _, D.isModel_univ h𝒜 dp hp sm h l a⟩
end

variable [IsLocalRing Λ] [IsNoetherianRing Λ] [Algebra ℤ_[p] Λ] {e : Eig N S Λ}

namespace IsModel
variable {D} {Y : ArtinAllFields.OperatorCalculus.Cx Λ} {T : F.Prime × ℕ → (Y ⟶ Y)} (m : D.IsModel 𝒜 e.toDatum T) (V : Set F.Prime)
include m

theorem like_st (f : OO Λ →+* B) : Like (fun a : F.Prime × ℕ => D.sop 𝒜 (f.comp (Sh.lim Λ)) e.st (D.hecke N S _ a.1 a.2))
    fun a => (tens (f.comp ((Pat.ultraLimitHom Λ).comp (Pi.constRingHom StageIndex₂ Λ)))).cx.map (T a) := by
  have : IsLocalRing (OO Λ) := inferInstanceAs (IsLocalRing (ArtinSoluble.UltraRing _))
  have : IsNoetherianRing (OO Λ) := inferInstanceAs (IsNoetherianRing (ArtinSoluble.UltraRing _))
  have : IsLocalHom ((Pat.ultraLimitHom Λ).comp (Pi.constRingHom StageIndex₂ Λ)) :=
    RingHom.isLocalHom_comp (algebraMap _ (ArtinSoluble.UltraRing (ArtinSoluble.UltraRing Λ))) (algebraMap Λ (ArtinSoluble.UltraRing Λ))
  refine m.like _ (ae_lim Λ) (m.small.ok m.deep m.p_mem) ?_ f
  rw [← show (Sh.lim Λ).comp (algebraMap Λ _) = (Pat.ultraLimitHom Λ).comp (Pi.constRingHom StageIndex₂ Λ) from RingHom.ext fun a => lim_red Λ fun _ => a]
  exact ⟨fun _ _ => rfl, rfl, rfl⟩

theorem mult_eq (f : Λ →+* L) (k) :
    D.mult 𝒜 V e (RingHom.ker f) k = muAt (fun a : (V \ S.primes : Set _) × ℕ => T (a.1, a.2)) (fun a => (e.hecke a.1).coeff a.2) f k := by
  have := RingHom.ker_isPrime f
  obtain ⟨K, i, f', h⟩ := exists_point Λ (RingHom.ker f)
  have inf {s : Set ℕ} {n} (ne : s.Nonempty) (h : ∀ m ∈ s, m = n) : sInf s = n := h _ (Nat.sInf_mem ne)
  refine inf ⟨_, K, i, f', _, fun _ => rfl, h, rfl⟩ ?_
  rintro _ ⟨K, _, f', g, hg, h, rfl⟩
  obtain ⟨r, b⟩ := m.betti
  have c : Comm fun a : (V \ S.primes : Set _) × ℕ => T (a.1, a.2) := fun _ _ => m.comm _ _
  refine .trans ?_ ((muAt_le b ⟨0, m.above⟩ (c.map _) _ (by simp) h.le k).antisymm (muAt_le b ⟨0, m.above⟩ (c.map _) _ (by simp) h.ge k))
  obtain rfl : g = f'.comp ((Pat.ultraLimitHom Λ).comp (Pi.constRingHom StageIndex₂ Λ)) := RingHom.ext hg
  simp only [muAt, ← Polynomial.coeff_map]
  exact ((m.like_st f').comp fun a : (V \ S.primes : Set _) × ℕ => (a.1.1, a.2)).mu _ k
end IsModel

include h𝒜 in
theorem mult_univ (dp : S.IsDeep) (hp : ¬ IsUnit (p : Λ)) (sm : e.Small) {u : Datum N U S} (h : u.IsUniv) {ξ : StageRingProduct (TruncatedStageRing U) →+* U}
    (hξ : FactorsThroughGerm ξ ∧ ξ.comp (algebraMap U _) = .id U) {g : U →+* Λ} (a : (u.map g).Alike e.toDatum) (V : Set F.Prime) (f : Λ →+* L) (k) :
    D.mult 𝒜 V e (RingHom.ker f) k = mu (fun a : (V \ S.primes : Set _) × ℕ => ((D.hkx 𝒜 ξ u.st).map (f.comp g)).op (fun a => f (e.s a.1 a.2)) (a.1, a.2))
      (fun a => f ((e.hecke a.1).coeff a.2)) k := by
  have l := D.like_tens 𝒜 (g.comp ξ) u.st f fun a => e.s a.1 a.2
  rw [← RingHom.comp_assoc, Function.comp_def] at l
  replace l := l.trans (D.like_point 𝒜 ξ u.st (f.comp g) fun a => f (e.s a.1 a.2)).symm
  exact ((D.isModel_univ h𝒜 dp hp sm h hξ a).mult_eq V f k).trans ((l.comp fun a : (V \ S.primes : Set _) × ℕ => (a.1.1, a.2)).mu _ k)

end ArtinAllFields.EF.Sh.Num
