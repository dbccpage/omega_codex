import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Line
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.ValueDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicities.Semicontinuity
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.LValueAlgebra
open CategoryTheory ArtinSoluble.CA IsLocalRing RankInduction₂ GeneralisedEigenspace₂ RingHom
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (ActsBy fixedPrimes)
open scoped RankInduction₂.Fr
variable {p n : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W C R Λ K L : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing C] [CommRing R]
  [CommRing Λ] [Field K] [Field L] {S : F.Lev} (𝔣 : Frame W n S) (𝔫 : Sh.Num F) {V : Set F.Prime} {d : ℤ}

theorem scal {Y : ArtinAllFields.OperatorCalculus.Cx C} {Y' : ArtinAllFields.OperatorCalculus.Cx K} {f} {r : End Y →+* End Y'} (h : Fibre f r) (d) (a : C) : (hm d).toRingHom.comp r (a • 1) = f a • 1 :=
  show hm d (r _) = _ by rw [h.smul, map_smul, map_one, map_one]

theorem line_vec {Y : ArtinAllFields.OperatorCalculus.Cx K} {U : Submodule K (Y.homology d)} (h : Module.finrank K U = 1) {e : End Y} (fix : ∀ v ∈ U, hm d e v = v) (im : ∀ v, hm d e v ∈ U)
    (up : ∀ i > d, ∀ x, hm i e x = 0) : ∃ c : Vec Y d, c.IsProj e ∧ ∀ T (t : K), Commute T e → (∀ v ∈ U, hm d T v = t • v) →
      ∀ x : End Y, c.val (x * T : End Y) = t * c.val x ∧ c.val (T * x : End Y) = t * c.val x := by
  let b := Module.basisUnique Unit h
  obtain ⟨v, m, ne, l, he⟩ : ∃ v ∈ U, v ≠ 0 ∧ ∃ l : _ →ₗ[K] K, ∀ x, hm d e x = l x • v := ⟨b (), (b ()).2, by simpa using b.ne_zero (),
    b.coord () ∘ₗ (hm d e).codRestrict U im, fun x => congrArg Subtype.val ((b.sum_repr ⟨_, im x⟩).symm.trans (Fintype.sum_unique _))⟩
  obtain ⟨c, pr, val⟩ := to_vec (l := l) (smul_left_injective K ne (by simp only [← he, fix v m, one_smul]) : l v = 1) he up
  refine ⟨c, pr, fun T t cm k x => ?_⟩
  have val : ∀ T : End Y, c.val T = l (hm d T v) := val
  rw [val, val, val, map_mul, map_mul, Module.End.mul_apply, k v m, map_smul, map_smul]
  refine ⟨rfl, smul_left_injective K ne ?_⟩
  simp only [mul_smul, ← he]
  exact (LinearMap.congr_fun (cm.map (hm d)).eq _).symm.trans (k _ (im _))

theorem cones_zero {ι G : Type} [Group G] (Z : Sh.Kos ι (Rep.{0} C G)) (h : ∀ i > 0, Limits.IsZero (Z.C.X i)) : ∀ l, ∀ i > 0, Limits.IsZero (((Sh.Kos.cones l).obj Z).C.X i)
  | [] => h
  | _ :: l => fun i k => (CochainComplex.mappingCone.isZero_X_iff ..).2 ⟨cones_zero Z h l _ (by omega), cones_zero Z h l _ k⟩

theorem p_Λ : ¬ IsUnit (p : 𝔣.Λ) := fun h => IsScal.p_mem (O := W) (by simpa using h.map MvPowerSeries.constantCoeff)
instance local_ι : IsLocalHom 𝔣.ι := ⟨fun a u => by
  obtain ⟨e, h⟩ := RankInduction₂.Fr.frame_equiv 𝔣
  rw [h] at u
  exact isUnit_of_map_unit e _ (isUnit_of_map_unit _ _ u)⟩
theorem x_const (a : 𝔣.Λ) : 𝔣.x (algebraMap _ _ a) = 𝔣.ι (RankInduction₂.Fr.const _ a) := congrArg 𝔣.ι (Sh.lim_red _ fun _ => a)
theorem ae : Sh.FactorsThroughGerm (Sh.lim 𝔣.Λ) := Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) (Sh.isLim_lim _)
theorem ae' (g : 𝕋 (OO W) F n →+* R) : Sh.FactorsThroughGerm (g.comp 𝔣.x) := ((ae 𝔣).comp _).comp g

theorem small (g : 𝕋 (OO W) F n →+* R) [IsLocalHom g] : ¬ IsUnit (p : R) ∧ (eig 𝔣 g).Small :=
  have (a : 𝔣.Λ) (h : IsUnit (g (𝔣.x (algebraMap _ _ a)))) : IsUnit a :=
    isUnit_of_map_unit (RankInduction₂.Fr.const _) _ (isUnit_of_map_unit 𝔣.ι _ (x_const 𝔣 a ▸ isUnit_of_map_unit g _ h))
  ⟨fun h => p_Λ 𝔣 (this _ (by simpa only [map_natCast])), fun i a h => 𝔣.small.δ i a (this _ (by simp only [map_sub, map_one]; exact h)), fun i a h => 𝔣.small.η i a (this _ h)⟩

theorem betti (dp : S.IsDeep) {x : _ →+* R} (h : Sh.FactorsThroughGerm x) : ∃ r, Sh.Betti 1 (𝔫.borelChartComplex ⊥ x 𝔣.y.st) r := by
  have := (Sh.Num.IsFin.ord (D := 𝔫)).betti (𝔣.small.ok dp (p_Λ 𝔣)) h (.inl rfl)
  rwa [Nat.cast_one] at this
theorem above (dp : S.IsDeep) (x : _ →+* R) : ∃ b, ∀ i > b, Subsingleton ((𝔫.borelChartComplex ⊥ x 𝔣.y.st).X i) := 
  have (i : StageIndex₂) : ∀ k > 0, Limits.IsZero (((𝔫.sharp 𝔣.y.st).obj (𝔫.ordWild 𝔣.y.st) i).X k) :=
    cones_zero ((Sh.Kos.ofNat _ (𝔫.symAt_comm 𝔣.y.st i) fun a => 𝔣.y.st.s a.1 a.2 i).obj (𝔫.ordWild 𝔣.y.st i))
      (fun k l => (MonoidalCategory.tensorRight (𝔫.chartMod 𝔣.y.st i)).map_isZero (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ k l.ne')) _
  ⟨0, Sh.patch_above _ _ _ _ _ this⟩
theorem fin (dp : S.IsDeep) (g : _ →+* K) (d) : FiniteDimensional K ((𝔣.cx (𝔣.ord 𝔫) g).homology d) :=
  (betti 𝔣 𝔫 dp (ae' 𝔣 g)).elim fun _ h => (Sh.HomotopyMultiplicities.finite_homology h one_ne_zero d).1

def ρ (g : 𝕋 (OO W) F n →+* R) : 𝔣.Ops 𝔫 →+* End (𝔣.cx (𝔣.ord 𝔫) g) := 
  .mk' ⟨⟨𝔣.op _ g, NatTrans.congr_app (Sh.patchOp_one (𝒜 := ⊥) (h := fun _ _ h => h.elim) ..) _⟩, fun _ _ => NatTrans.congr_app (Sh.patchOp_mul ..) _⟩
    fun _ _ => NatTrans.congr_app (Sh.patchOp_add ..) _

structure Chg {ι : Type 1} (φ : C →+* R) (Y : ArtinAllFields.OperatorCalculus.Cx C) (Y' : ArtinAllFields.OperatorCalculus.Cx R) (a : ι → End Y) (b : ι → End Y') : Prop where
  out : ∃ e : (ArtinAllFields.OperatorCalculus.tens φ).cx.obj Y ≅ Y', ∀ T, (ArtinAllFields.OperatorCalculus.tens φ).cx.map (a T) ≫ e.hom = e.hom ≫ b T

theorem Chg.fibre {ι φ Y Y' a b} (h : Chg (C := C) (R := K) (ι := ι) φ Y Y' a b) : ∃ r, Fibre φ r ∧ ∀ T, r (a T) = b T :=
  h.1.elim fun e h => (exists_fibre e).imp fun _ k => ⟨k.1, fun T => k.2 _ _ (h T)⟩
theorem Chg.vec {ι φ Y Y' a b} (h : Chg (C := C) (R := R) (ι := ι) φ Y Y' a b) (c : Vec Y d) : ∃ c' : Vec Y' d, ∀ T, c'.val (b T) = φ (c.val (a T)) := by
  obtain ⟨e, k⟩ := h
  obtain ⟨c₁, h₁⟩ := InductionComplexes.vec_tens c φ
  exact (InductionComplexes.vec_iso c₁ e).imp fun _ h₂ T => (h₂ _ _ (k T)).1.trans (h₁ _).1
theorem Chg.null {ι φ Y Y' a b} (h : Chg (C := C) (R := R) (ι := ι) φ Y Y' a b) (T) (k : ArtinAllFields.OperatorCalculus.Htpy (b T) 0) : ArtinAllFields.OperatorCalculus.Htpy ((ArtinAllFields.OperatorCalculus.tens φ).cx.map (a T)) 0 := by
  obtain ⟨e, h⟩ := h
  exact ⟨(Homotopy.ofEq (e.eq_comp_inv.2 (h T))).trans (((k.some.compLeft _).compRight _).trans (.ofEq (by simp)))⟩

theorem chg {N} {B : ℕ → Type} [∀ j, CommRing (B j)] [∀ j, Algebra ℤ_[p] (B j)] (y : Sh.Datum N (Sh.StageRingProduct B) S) (x : Sh.StageRingProduct B →+* C) (φ : C →+* R) {z} (e : φ.comp x = z) :
    Chg φ _ _ (𝔫.sop ⊥ x y) (𝔫.sop ⊥ z y) := by
  subst e
  obtain ⟨e⟩ := Sh.nonempty_patF_comp_tens_iso x φ
  exact ⟨e.app _, fun T => e.hom.naturality _⟩

theorem same {α : Sort*} (g : 𝕋 (OO W) F n →+* R) (Φ : ∀ Y : ArtinAllFields.OperatorCalculus.Cx R, (𝔣.Ops 𝔫 → End Y) → α) : Φ _ (𝔫.sop ⊥ (g.comp 𝔣.x) 𝔣.y.st) = Φ _ (𝔣.op (𝔣.ord 𝔫) g) := by
  delta Frame.op Frame.cx Frame.ord Sh.Num.sop Sh.Num.borelChartComplex; rfl

set_option maxHeartbeats 600000

theorem fibre (x : _ →+* C) (φ : C →+* K) {g : 𝕋 (OO W) F n →+* K} (e : φ.comp x = g.comp 𝔣.x) : ∃ r, Fibre φ r ∧ ∀ T, r (𝔫.sop ⊥ x 𝔣.y.st T) = ρ 𝔣 𝔫 g T :=
  ((same 𝔣 𝔫 g fun Y b => Chg φ _ Y (𝔫.sop ⊥ x 𝔣.y.st) b).mp (chg 𝔫 _ x φ e)).fibre

theorem spec (dp : S.IsDeep) (c : 𝕋 (OO W) F n →+* C) {f : C →+* K} {g : C →+* L} (le : ker f ≤ ker g) {f' g'} (ef : f.comp c = f') (eg : g.comp c = g') (d) :
    ∃ (A 𝓔 : Type) (_ : CommRing A) (_ : Ring 𝓔) (f₁ : A →+* K) (g₁ : A →+* L) (r : 𝓔 →+* Module.End K ((𝔣.cx (𝔣.ord 𝔫) f').homology d))
      (σ : 𝓔 →+* Module.End L ((𝔣.cx (𝔣.ord 𝔫) g').homology d)) (o : 𝔣.Ops 𝔫 → 𝓔) (s : C → 𝓔), GeneralisedEigenspace₂.Spec f₁ g₁ r σ ∧
      (∀ T, r (o T) = hm d (ρ 𝔣 𝔫 f' T) ∧ σ (o T) = hm d (ρ 𝔣 𝔫 g' T)) ∧ (∀ a, r (s a) = f a • 1 ∧ σ (s a) = g a • 1) ∧ ∀ a, (f₁ a, g₁ a) ∈ graph f g := by
  obtain ⟨A, _, _, i, f₁, g₁, rfl, rfl, mx, gr⟩ : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (i : C →+* A) (f₁ : A →+* K) (g₁ : A →+* L),
      f₁.comp i = f ∧ g₁.comp i = g ∧ maximalIdeal A ≤ ker g₁ ∧ ∀ a, (f₁ a, g₁ a) ∈ graph f g := by
    have := ker_isPrime g
    refine ⟨Localization.AtPrime (ker g), inferInstance, inferInstance, _, _, _, IsLocalization.lift_comp fun a : (ker g).primeCompl => .mk0 _ fun h => a.2 (le h),
      IsLocalization.lift_comp fun a : (ker g).primeCompl => .mk0 _ a.2, ?_, fun x => ?_⟩
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap, comap_ker, IsLocalization.lift_comp]
    obtain ⟨a, c, rfl⟩ := IsLocalization.exists_mk'_eq (ker g).primeCompl x
    exact ⟨a, c, c.2, ((IsLocalization.lift_mk'_spec ..).1 rfl).symm, ((IsLocalization.lift_mk'_spec ..).1 rfl).symm⟩
  obtain ⟨r, h, a⟩ := fibre 𝔣 𝔫 ((i.comp c).comp 𝔣.x) f₁ (g := f') (ef ▸ rfl)
  obtain ⟨σ, k, b⟩ := fibre 𝔣 𝔫 ((i.comp c).comp 𝔣.x) g₁ (g := g') (eg ▸ rfl)
  exact ⟨A, _, _, _, f₁, g₁, _, _, 𝔫.sop ⊥ _ 𝔣.y.st, (i · • 1), h.spec k (betti 𝔣 𝔫 dp (ae' 𝔣 _)).choose_spec (above 𝔣 𝔫 dp _) mx d,
    fun T => ⟨congrArg (hm d) (a T), congrArg (hm d) (b T)⟩, fun a => ⟨scal h d _, scal k d _⟩, gr⟩

abbrev hk (a : (V \ S.primes : Set _) × ℕ) : 𝔣.Ops 𝔫 := 𝔫.hecke _ S _ a.1 a.2
theorem tame {v : F.Prime} (h : v ∉ S.primes) : ¬ Gal.Wild v := fun w => h (S.mem_primes.2 (S.isLevel.2 w))
def tv (a : (V \ S.primes : Set _) × ℕ) : 𝕋 (OO W) F n := (uT _ F n).rev ⟨a.1, tame a.1.2.2⟩ a.2
theorem comm {V'} (a b) : Commute (hk (V := V) 𝔣 𝔫 a) (hk (V := V') 𝔣 𝔫 b) := funext fun _ => Sh.Oper.hecke_comm (lev := 𝔫.isLev S _) ..

variable (f : 𝕋 (OO W) F n →+* K) {g : 𝕋 (OO W) F n →+* L}

def pt (V d) := Sh.genEig _ (fun a => ρ 𝔣 𝔫 f (hk (V := V) 𝔣 𝔫 a)) (fun a => f (tv a)) d

theorem part_eq : 𝔫.heckePart V (𝔣.op (𝔣.ord 𝔫) f) (eig 𝔣 f).hecke d = pt 𝔣 𝔫 f V d := by
  have (a : (V \ S.primes : Set _) × ℕ) : ((eig 𝔣 f).hecke a.1).coeff a.2 = f (tv a) :=
    (congrArg (Polynomial.coeff · a.2) (dif_neg (tame a.1.2.2))).trans (Polynomial.coeff_map ..)
  simp only [Sh.Num.heckePart, this]; rfl

def Tight : Prop := S.IsDeep ∧ ∀ V, fixedPrimes F ⊆ V → ∀ d, Module.finrank K (pt 𝔣 𝔫 f V d) =
  if d ≤ Sh.top (n + 1) 𝔫.K then (Sh.codim (n + 1) S).choose (Sh.top (n + 1) 𝔫.K - d).toNat else 0
def ActsByScalar₂ (T : 𝔣.Ops 𝔫) (θ : K) : Prop := ∀ d, ∀ v ∈ pt 𝔣 𝔫 f .univ d, hm d (ρ 𝔣 𝔫 f T) v = θ • v

variable {𝔣 𝔫 f} {T T' : 𝔣.Ops 𝔫} {θ θ' : K} {val : 𝔣.Ops 𝔫 → K}

theorem ActsByScalar₂.add (h : ActsByScalar₂ 𝔣 𝔫 f T θ) (k : ActsByScalar₂ 𝔣 𝔫 f T' θ') : ActsByScalar₂ 𝔣 𝔫 f (T + T') (θ + θ') := fun d v m => by
  rw [map_add, map_add, LinearMap.add_apply, h d v m, k d v m, add_smul]
theorem ActsByScalar₂.mul (h : ActsByScalar₂ 𝔣 𝔫 f T θ) (k : ActsByScalar₂ 𝔣 𝔫 f T' θ') : ActsByScalar₂ 𝔣 𝔫 f (T * T') (θ * θ') := fun d v m => by
  rw [map_mul, map_mul, Module.End.mul_apply, k d v m, map_smul, h d v m, mul_comm, mul_smul]
theorem sc_one : ActsByScalar₂ 𝔣 𝔫 f 1 1 := fun d v _ => by rw [map_one, map_one, one_smul, Module.End.one_apply]
theorem ActsByScalar₂.pow (h : ActsByScalar₂ 𝔣 𝔫 f T θ) : ∀ k : ℕ, ActsByScalar₂ 𝔣 𝔫 f (T ^ k) (θ ^ k)
  | 0 => by rw [pow_zero, pow_zero]; exact sc_one
  | k + 1 => by rw [pow_succ, pow_succ]; exact (h.pow k).mul h
theorem sc_scalar (a : Sh.StageRingProduct (Sh.TruncatedStageRing 𝔣.Λ)) : ActsByScalar₂ 𝔣 𝔫 f (fun i => algebraMap _ _ (a i)) (f (𝔣.x a)) := fun d v m => by
  have : ρ 𝔣 𝔫 f (fun i => a i • 1) = f (𝔣.x a) • ρ 𝔣 𝔫 f 1 := NatTrans.congr_app (Sh.patchOp_smul (T := 1) (a := a) ..) _
  simp only [Algebra.algebraMap_eq_smul_one]
  rw [this, map_smul, LinearMap.smul_apply, sc_one d v m, one_smul]

theorem central_comm (c : Central 𝔫 T) (a) : Commute (hm d (ρ 𝔣 𝔫 f T)) (hm d (ρ 𝔣 𝔫 f (hk (V := fixedPrimes F) 𝔣 𝔫 a))) := by
  obtain ⟨P, e⟩ := a.1.2.1
  obtain ⟨t⟩ : ArtinAllFields.OperatorCalculus.Htpy (ρ 𝔣 𝔫 f (T * hk 𝔣 𝔫 a)) (ρ 𝔣 𝔫 f (hk 𝔣 𝔫 a * T)) := Sh.patchOp_htpy (h := ae' 𝔣 f) (e := (c (Sh.FieldType₂.under _ P) a.2).mono fun i h => by
    rw [← 𝔫.gen_const P i.2, show F.prime _ = _ from e] at h; exact h) ..
  rw [commute_iff_eq, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg ModuleCat.Hom.hom (t.homologyMap_eq d)

theorem fixed_le : fixedPrimes F ⊆ {v | v.place.IsFixed} := by
  rintro _ ⟨P, rfl⟩
  exact ⟨P.char, by dsimp only; rw [← F.mover_smul, ArtinSoluble.Place.char_smul]; first | exact ArtinSoluble.Place.char_ofSeq .. | simp [ArtinSoluble.Place.ofQ]⟩

theorem has_map (h : 𝔣.Has (𝔣.ord 𝔫) f val) (φ : K →+* L) : 𝔣.Has (𝔣.ord 𝔫) (φ.comp f) (φ ∘ val) := by
  have k := (same 𝔣 𝔫 (φ.comp f) fun Y b => Chg φ _ Y (𝔫.sop ⊥ (f.comp 𝔣.x) 𝔣.y.st) b).mp (chg 𝔫 _ _ φ rfl)
  obtain ⟨ei, c, h⟩ := h
  obtain ⟨c₂, h₂⟩ := ((same 𝔣 𝔫 f fun Y a => Chg φ Y _ a (𝔣.op (𝔣.ord 𝔫) (φ.comp f))).mp k).vec c
  exact ⟨fun v m i T => by simp only [Function.comp, ei v m i T, map_mul, RingHom.comp_apply, and_self], c₂,
    fun T => (h₂ T).trans (congrArg φ (h T))⟩

namespace Tight
variable (t : Tight 𝔣 𝔫 f)
include t

theorem eq (le : fixedPrimes F ⊆ V) (d) : pt 𝔣 𝔫 f V d = pt 𝔣 𝔫 f .univ d :=
  have := fin 𝔣 𝔫 t.1 f d
  .symm <| Submodule.eq_of_le_of_finrank_eq (le_iInf fun a => iInf_le_of_le (⟨a.1, trivial, a.1.2.2⟩, a.2) le_rfl) ((t.2 _ (Set.subset_univ _) d).trans (t.2 V le d).symm)
theorem one : Module.finrank K (pt 𝔣 𝔫 f .univ (Sh.top (n + 1) 𝔫.K)) = 1 := (t.2 _ (Set.subset_univ _) _).trans (by simp)
theorem ne : pt 𝔣 𝔫 f .univ (Sh.top (n + 1) 𝔫.K) ≠ ⊥ := have := fin 𝔣 𝔫 t.1 f; Submodule.one_le_finrank_iff.1 t.one.ge
theorem hecke (a) : ∀ v ∈ pt 𝔣 𝔫 f .univ (Sh.top (n + 1) 𝔫.K), hm _ (ρ 𝔣 𝔫 f (hk (V := .univ) 𝔣 𝔫 a)) v = f (tv a) • v :=
  have := fin 𝔣 𝔫 t.1 f; actsBy_line (fun a b => (comm 𝔣 𝔫 a b).map (ρ 𝔣 𝔫 f)) t.one a

theorem val_eq (h : 𝔣.Has (𝔣.ord 𝔫) f val) (s : ActsByScalar₂ 𝔣 𝔫 f T θ) : val T = θ := by
  have := fin 𝔣 𝔫 t.1 f
  obtain ⟨e, c, h⟩ := h
  obtain rfl := funext h
  exact GeneralisedEigenspace₂.val_eq (Y := 𝔣.cx (𝔣.ord 𝔫) f) (above 𝔣 𝔫 t.1 _) (ρ 𝔣 𝔫 f) (comm 𝔣 𝔫) t.ne c (fun a x => (e ⟨a.1, tame a.1.2.2⟩ a.1.2.2 a.2 x).1) (s _) t.hecke

theorem rigid (u : Tight 𝔣 𝔫 g) (le : ker f ≤ ker g) (c : Central 𝔫 T) (h : ActsByScalar₂ 𝔣 𝔫 f T θ) : ∃ y, (θ, y) ∈ graph f g ∧ ActsByScalar₂ 𝔣 𝔫 g T y := by
  suffices ∀ d, pt 𝔣 𝔫 g .univ d ≠ ⊥ → ∃ y, (θ, y) ∈ graph f g ∧ ∀ v ∈ pt 𝔣 𝔫 g .univ d, hm d (ρ 𝔣 𝔫 g T) v = y • v from
    (this _ u.ne).imp fun y k => ⟨k.1, fun d v m => by
      obtain rfl | ne := eq_or_ne v 0
      · rw [map_zero, smul_zero]
      obtain ⟨z, a, b⟩ := this d ((Submodule.ne_bot_iff _).2 ⟨v, m, ne⟩)
      rw [b v m, show z = y from graph_eq le a k.1 rfl]⟩
  intro d ne
  replace h := h d
  rw [← u.eq subset_rfl] at ne ⊢; rw [← t.eq subset_rfl] at h
  obtain ⟨A, 𝓔, _, _, f₁, g₁, r, σ, o, s, sp, ho, hs, gr⟩ := spec 𝔣 𝔫 t.1 (.id _) le f.comp_id g.comp_id d
  obtain ⟨b, c, ne, e, k⟩ := sp.rigid (n := fun a => o (hk (V := fixedPrimes F) 𝔣 𝔫 a) - s (tv a))
    (fun a => (r.map_sub ..).trans (congrArg₂ _ (ho _).1 (hs _).1)) (fun a => (σ.map_sub ..).trans (congrArg₂ _ (ho _).2 (hs _).2))
    (fun a b => ((comm 𝔣 𝔫 a b).map _).map _) ((u.2 _ subset_rfl d).trans (t.2 _ subset_rfl d).symm).le ne (x := o T) (θ := θ)
    (by rw [(ho T).2]; exact central_comm c) (by rw [(ho T).1]; exact h)
  obtain ⟨b₁, b₂, n₁, i, j⟩ := gr b
  obtain ⟨c₁, c₂, n₂, l, m⟩ := gr c
  rw [(ho T).2] at k
  refine ⟨_, ⟨b₁ * c₂, c₁ * b₂, ?_⟩, k⟩
  simp only [map_mul, ← i, ← j, ← l, ← m, ← e]
  exact ⟨mul_ne_zero (mul_ne_zero n₂ ne) n₁, by ring, by field_simp⟩

theorem bounded : letI := (f.comp 𝔣.ι).toAlgebra
    ∃ N : Submodule (OO 𝔣.Λ) K, N.FG ∧ ∀ T θ, ActsByScalar₂ 𝔣 𝔫 f T θ → θ ∈ N ∧
      ∀ I : Ideal (OO 𝔣.Λ), ArtinAllFields.OperatorCalculus.Htpy (𝔫.sop ⊥ ((Ideal.Quotient.mk I).comp (Sh.lim 𝔣.Λ)) 𝔣.y.st T) 0 → θ ∈ I • N := by
  obtain ⟨r, h, e⟩ := fibre 𝔣 𝔫 (Sh.lim _) (f.comp 𝔣.ι) (g := f) rfl
  obtain ⟨v, m, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot t.ne
  refine (h.bounded (betti 𝔣 𝔫 t.1 (ae 𝔣)).choose_spec (above 𝔣 𝔫 t.1 _) ne).imp fun N k => ⟨k.1, fun T θ s =>
    (k.2 (𝔫.sop ⊥ _ 𝔣.y.st T) θ (by rw [e]; exact s _ v m)).imp_right fun k I h => k I ?_⟩
  exact (chg 𝔫 𝔣.y.st (Sh.lim 𝔣.Λ) (Ideal.Quotient.mk I) rfl).null T h

theorem exists_on : ∃ e val, 𝔣.CutsOutRankOneEigenmodule (𝔣.ord 𝔫) f e val ∧ ∀ T ∈ e.support, T ∈ Submonoid.closure (Set.range (hk (V := fixedPrimes F) 𝔣 𝔫)) := by
  have := fin 𝔣 𝔫 t.1 f
  obtain ⟨e, m, fix, im⟩ := exists_proj (Y := 𝔣.cx (𝔣.ord 𝔫) f) (above 𝔣 𝔫 t.1 _) (fun a b => (comm (V := fixedPrimes F) (V' := fixedPrimes F) 𝔣 𝔫 a b).map (ρ 𝔣 𝔫 f))
    (fun a => f (tv a)) (Sh.top (n + 1) 𝔫.K)
  obtain ⟨c, pr, k⟩ := line_vec t.one (fun v m => fix v ((t.eq subset_rfl _).ge m)) (fun v => (t.eq subset_rfl _).le (im _ le_rfl v))
    fun i l x => (Submodule.finrank_eq_zero.1 ((t.2 _ subset_rfl i).trans (if_neg l.not_ge))).le (im i l.le x)
  replace k (a) := k _ _ (Algebra.commute_of_mem_adjoin_of_forall_mem_commute m (Set.forall_mem_range.2 fun b => (comm 𝔣 𝔫 a b).map _)) (t.hecke a)
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Set.range_comp' (ρ 𝔣 𝔫 f), ← MonoidHom.map_mclosure] at m
  obtain ⟨w, su, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 m
  refine ⟨w, fun T => c.val (ρ 𝔣 𝔫 f T), ⟨fun v m i T => ?_, c, pr, fun _ => rfl⟩, su⟩
  simp only [map_mul]; exact k (⟨v, trivial, m⟩, i) _
end Tight

theorem occurs (c : 𝕋 (OO W) F n →+* C) {φ : C →+* K} {ψ : C →+* L} (le : ker φ ≤ ker ψ) (ef : φ.comp c = f) (eg : ψ.comp c = g) (t : Tight 𝔣 𝔫 f)
    (e : 𝔣.Ops 𝔫 →₀ L) (y : 𝔣.Ops 𝔫 → L) (h : ∀ T ∈ e.support, ∃ a b, ψ a = e T ∧ ψ b = y T ∧ ActsByScalar₂ 𝔣 𝔫 f T (φ b)) :
    (hm (Sh.top (n + 1) 𝔫.K) (∑ T ∈ e.support, e T • ρ 𝔣 𝔫 g T)).HasEigenvalue (∑ T ∈ e.support, e T * y T) := by
  choose! a b ha hb h using h
  obtain ⟨A, 𝓔, _, _, f₁, g₁, r, σ, o, s, sp, ho, hs, -⟩ := spec 𝔣 𝔫 t.1 c le ef eg (Sh.top (n + 1) 𝔫.K)
  have := sp.singular (T := ∑ T ∈ e.support, s (a T) * (o T - s (b T))) (ne_bot_of_le_ne_bot t.ne fun v m => by
    rw [LinearMap.mem_ker, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun T k => ?_
    rw [map_mul, Module.End.mul_apply, map_sub, (ho _).1, (hs (b T)).1, LinearMap.sub_apply, h T k _ v m, LinearMap.smul_apply, Module.End.one_apply, sub_self, map_zero])
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, map_sum] at this
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine ne_of_eq_of_ne (congrArg LinearMap.ker (Finset.sum_congr rfl fun T m => ?_)) this
  rw [map_mul, map_sub, (hs _).2, (hs _).2, (ho _).2, ha T m, hb T m, smul_one_mul, map_smul, smul_sub, mul_smul]

variable [IsCNL Λ] [Algebra ℤ_[p] Λ] (dp : S.IsDeep) (c : 𝕋 (OO W) F n →+* Λ) [IsLocalHom c]
theorem ample : Sh.Ample (fixedPrimes F) := by simp [Sh.Ample, fixedPrimes]
theorem eig_map (φ : Λ →+* R) : (eig 𝔣 c).map φ = eig 𝔣 (φ.comp c) := Sh.Eig.ext rfl rfl rfl (funext fun v => by
  simp only [Sh.Eig.map, eig]; split_ifs; exacts [Polynomial.map_zero _, Polynomial.map_map ..])
include dp

theorem tight_of (φ : Λ →+* K) (r : 𝔫.MultiplicityLowerBound (eig 𝔣 c) (ker φ))
    (h : ∀ s : Finset ℤ, ∑ k ∈ s, 𝔫.mult ⊥ (fixedPrimes F) (eig 𝔣 c) (ker φ) k ≤ 2 ^ Sh.codim (n + 1) S) : Tight 𝔣 𝔫 (φ.comp c) := by
  obtain ⟨hp, sm⟩ := small 𝔣 c
  have := ker_isPrime φ
  refine ⟨dp, fun V le d => Eq.trans ?_ (r.mult_eq 𝔫 dp hp sm (.inl rfl) fun s => (Finset.sum_le_sum fun _ _ => 𝔫.mult_mono dp hp sm (.inl rfl) le_rfl le).trans (h s))⟩
  rw [← part_eq, ← eig_map]
  refine (same 𝔣 𝔫 (φ.comp c) fun _ a => Module.finrank K (𝔫.heckePart V a ((eig 𝔣 c).map φ).hecke d)).symm.trans ?_
  generalize e : (φ.comp c).comp 𝔣.x = x
  obtain rfl : (φ.comp (c.comp 𝔣.ι)).comp (Sh.lim 𝔣.Λ) = x := e
  exact 𝔫.mult_eq (A := OO 𝔣.Λ) (x := Sh.lim 𝔣.Λ) dp hp sm (.inl rfl) (Sh.isLim_lim _) (𝔣.small.ok dp (p_Λ 𝔣)) (c.comp 𝔣.ι) (.id Λ) ⟨fun _ _ => rfl, rfl, rfl⟩ φ

theorem mult_map [IsCNL R] [IsDomain R] [Algebra ℤ_[p] R] (s : Function.Surjective c) (φ : Λ →+* R) [IsLocalHom (φ.comp c)] {𝒜} (h : 𝒜 = ⊥ ∨ 𝒜 = ⊤) :
    𝔫.mult 𝒜 V (eig 𝔣 (φ.comp c)) ⊥ d = 𝔫.mult 𝒜 V (eig 𝔣 c) (ker φ) d :=
  have : IsLocalHom φ := ⟨s.forall.2 fun a u => (isUnit_of_map_unit (φ.comp c) a u).map c⟩
  𝔫.mult_map dp (small 𝔣 c).1 (small 𝔣 c).2 h φ (e' := eig 𝔣 (φ.comp c)) ⟨fun _ _ => rfl, rfl, rfl⟩ (fun _ _ _ => by rw [← eig_map]; rfl) ⊥ (small 𝔣 _).2

end ArtinAllFields.EF.MC.LValueAlgebra
