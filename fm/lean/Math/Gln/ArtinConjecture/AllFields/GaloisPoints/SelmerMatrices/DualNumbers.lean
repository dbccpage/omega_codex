import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Gal.Mx
open ArtinSoluble Matrix
variable {A R X Y T G Ω ι m l : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
  [TopologicalSpace T] [Fintype ι] [DecidableEq ι] [Fintype m] [Group G] [TopologicalSpace G] [MulAction G Ω] (d : Derivation ℤ A R)

def Bdd : Prop := ∃ N : Submodule A R, N.FG ∧ ∀ a, d a ∈ N

def TwistedDualNumbers (_ : Derivation ℤ A R) : Type := DualNumber R
instance instCommRingTw : CommRing (TwistedDualNumbers d) := inferInstanceAs (CommRing (DualNumber R))
def twHom : A →+* DualNumber R where
  toFun a := .inl (algebraMap A R a) + .inr (d a)
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [Algebra.smul_def, mul_comm, TrivSqZeroExt.algebraMap_eq_inl]
instance instAlgebraTw : Algebra A (TwistedDualNumbers d) := RingHom.toAlgebra (S := TwistedDualNumbers d) (twHom d)
def re : TwistedDualNumbers d →ₐ[A] R := ⟨(TrivSqZeroExt.fstHom R R R).toRingHom, fun _ => add_zero _⟩
def im : TwistedDualNumbers d →+ R := (TrivSqZeroExt.sndHom R R).toAddMonoidHom
def tw (x y : R) : TwistedDualNumbers d := (x, y)
def blk (M : Matrix l m A) : Matrix (l ⊕ l) (m ⊕ m) R := fromBlocks (M.map (algebraMap A R)) (M.map d) 0 (M.map (algebraMap A R))
def parts : (l → TwistedDualNumbers d) ≃+ (l ⊕ l → R) where
  toFun x := Sum.elim (im d ∘ x) (re d ∘ x)
  invFun x i := tw d (x (.inr i)) (x (.inl i))
  left_inv _ := rfl
  right_inv _ := by ext (i | i) <;> rfl
  map_add' _ _ := by ext (i | i) <;> rfl

variable {d}
@[simp] theorem re_tw (x y) : re d (tw d x y) = x := rfl
@[simp] theorem im_tw (x y) : im d (tw d x y) = y := rfl
@[ext] theorem TwistedDualNumbers.ext {x y : TwistedDualNumbers d} (a : re d x = re d y) (b : im d x = im d y) : x = y := Prod.ext a b
@[simp] theorem im_smul (a : A) (x) : im d (a • x) = a • im d x + d a * re d x := by
  show (algebraMap A R a + 0) * im d x + (0 + d a) * re d x = _
  simp [Algebra.smul_def]

@[simp] theorem parts_inl (x : l → TwistedDualNumbers d) (i) : parts d x (.inl i) = im d (x i) := rfl
@[simp] theorem parts_inr (x : l → TwistedDualNumbers d) (i) : parts d x (.inr i) = re d (x i) := rfl
theorem parts_mvec_eq_blk_mulVec (M : Matrix l m A) (x) : parts d (mvec M x) = blk d M *ᵥ parts d x := by
  ext (i | i) <;> simp [blk, mvec, mulVec, dotProduct, Finset.sum_add_distrib, ← Algebra.smul_def]

theorem map_mulVec (M : Matrix l m A) (x : m → R) : M.map (algebraMap A R) *ᵥ x = mvec M x := matVec_map_algebraMap (R' := R) M x

theorem Bdd.cont (hd : Bdd d) (f : X →+ Y) (β : R →ₗ[A] X →ₗ[A] Y) (hf : ∀ (a : A) x, f (a • x) = a • f x + β (d a) x) {h : T → X}
    (hh : IsCont A h) : IsCont A fun t => f (h t) := by
  obtain ⟨D, fD, hD⟩ := hd
  obtain ⟨N, ⟨s, hs⟩, mem, c⟩ := hh
  let P := Submodule.span A (f '' s) ⊔ Submodule.map₂ β D N
  have hβ (a) (x) (hx : x ∈ N) : β (d a) x ∈ P := Submodule.mem_sup_right (Submodule.apply_mem_map₂ β (hD a) hx)
  have K0 (x) (hx : x ∈ N) : f x ∈ P := by
    rw [← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, rfl⟩)
    | zero => simp
    | add x y _ _ a b => rw [_root_.map_add]; exact add_mem a b
    | smul a x hx b => rw [hf]; exact add_mem (P.smul_mem a b) (hβ a x (hs ▸ hx))
  have K (I : Ideal A) (n : ℕ) : ∀ x ∈ I ^ (n + 1) • N, f x ∈ I ^ n • P := by
    induction n with
    | zero => exact fun x hx => by simpa using K0 x (Submodule.smul_le_right hx)
    | succ n ih =>
      intro x hx
      rw [pow_succ', mul_smul] at hx
      refine Submodule.smul_induction_on hx (fun a ha y hy => ?_) fun x y a b => by rw [_root_.map_add]; exact add_mem a b
      rw [hf]
      exact add_mem (by rw [pow_succ', mul_smul]; exact Submodule.smul_mem_smul ha (ih y hy)) (IsCont.map_mem_smul _ (hβ a) hy)
  exact ⟨P, (Submodule.fg_span (Set.toFinite _)).sup (fD.map₂ β ⟨s, hs⟩), fun t => K0 _ (mem t),
    fun n t => (c (n + 1) t).mono fun _ a => by rw [← _root_.map_sub]; exact K _ n _ a⟩

theorem Bdd.cont_parts (hd : Bdd d) {h : T → ι → TwistedDualNumbers d} : (IsCont A fun t => parts d (h t)) ↔ IsCont A h := by
  refine ⟨fun a => .pi fun i => ?_, fun a => .pi (Sum.rec (fun i => hd.cont (im d) ((LinearMap.mul A R).compl₂ (re d).toLinearMap) im_smul (a.apply i))
    fun i => (a.apply i).map (re d).toLinearMap)⟩
  let ε : R →ₗ[A] TwistedDualNumbers d := ⟨⟨tw d 0, fun _ _ => by ext <;> simp⟩, fun _ _ => by ext <;> simp⟩
  refine ((hd.cont (.mk' (tw d · 0) fun _ _ => by ext <;> simp) (-(LinearMap.mul A R).compr₂ ε) (fun _ _ => ?_) (a.apply (.inr i))).add
    ((a.apply (.inl i)).map ε)).congr fun t => ?_
  all_goals ext <;> simp [ε]

section
variable (d) in
def tv (x y : l → R) (i : l) : TwistedDualNumbers d := tw d (x i) (y i)
variable {x y x' y' : l → R}
theorem tangentVector_add : tv d x y + tv d x' y' = tv d (x + x') (y + y') := by ext <;> rfl
theorem tv_sub_tv : tv d x y - tv d x' y' = tv d (x - x') (y - y') := by ext <;> rfl
theorem tangentVector_inj : tv d x y = tv d x' y' ↔ x = x' ∧ y = y' := by simp [funext_iff, tv, TwistedDualNumbers.ext_iff, forall_and]
theorem tangentVector_eq_zero_iff : tv d x y = 0 ↔ x = 0 ∧ y = 0 := tangentVector_inj (x' := 0) (y' := 0)
theorem exists_eq_tv (z : l → TwistedDualNumbers d) : ∃ x y, z = tv d x y := ⟨re d ∘ z, im d ∘ z, rfl⟩
theorem mvec_tv_eq_tv (M : Matrix l m A) (x y) : mvec M (tv d x y) = tv d (mvec M x) (mvec M y + M.map d *ᵥ x) := by
  ext <;> simp [tv, mvec, mulVec, dotProduct, Finset.sum_add_distrib]
theorem Bdd.isCont_tangentVector_iff (hd : Bdd d) {x y : T → ι → R} : (IsCont A fun t => tv d (x t) (y t)) ↔ IsCont A x ∧ IsCont A y :=
  hd.cont_parts.symm.trans ⟨fun h => ⟨.pi fun i => h.apply (.inr i), .pi fun i => h.apply (.inl i)⟩, fun h => .pi (Sum.rec h.2.apply h.1.apply)⟩
end

variable (d) in
def jet (ρ : MatRep G ι A) : MatRep G (ι ⊕ ι) R where
  toFun g := blk d (ρ g)
  map_one' := ext_iff_mulVec.2 ((parts d).surjective.forall.2 fun x => by simp [← parts_mvec_eq_blk_mulVec])
  map_mul' g h := ext_iff_mulVec.2 ((parts d).surjective.forall.2 fun x => by
    simp only [← mulVec_mulVec, ← parts_mvec_eq_blk_mulVec, _root_.map_mul, matVec_mul])

variable {ρ : MatRep G ι A} {J : Set G} {Z : Set Ω}
theorem jet_apply (g) : jet d ρ g = blk d (ρ g) := rfl
theorem jet_parts (g x) : jet d ρ g *ᵥ parts d x = parts d (ρ.base (TwistedDualNumbers d) g *ᵥ x) := by
  rw [MatRep.map_apply, map_mulVec, parts_mvec_eq_blk_mulVec]; rfl

theorem Bdd.symbol (hd : Bdd d) {b : Ω × Ω → ι → TwistedDualNumbers d} :
    IsSymbol A (jet d ρ).lin J Z (fun g => parts d (b g)) ↔ IsSymbol A (ρ.base (TwistedDualNumbers d)).lin J Z b := by
  constructor <;> rintro ⟨a, b, c, e, f⟩ <;> constructor <;>
    simp only [MatRep.lin_apply, jet_parts, ← _root_.map_add, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.map_eq_zero_iff,
      hd.cont_parts] at a b c e f ⊢ <;> assumption

variable (A J Z) in
def PresAt (ρ : MatRep G ι R) (B : Matrix m m R) (u : Ω × Ω → Matrix ι m R) : Prop :=
  Set.BijOn (fun x t => u t *ᵥ x) {x | B *ᵥ x = 0} {b | IsSymbol A ρ.lin J Z b}
variable (ρ J Z) in
def PresAll (B : Matrix m m A) (u : Ω × Ω → Matrix ι m A) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra A R], PresAt A J Z (ρ.base R) (B.map (algebraMap A R)) fun t => (u t).map (algebraMap A R)

variable {B : Matrix m m A} {u : Ω × Ω → Matrix ι m A}
theorem presAll (h : Presents (ρ.symbolFam A J Z) B u) : PresAll ρ J Z B u := fun R _ _ => h.base_symbol R R

theorem PresAt.finrank {ρ : MatRep G ι R} {B : Matrix m m R} {u} (h : PresAt A J Z ρ B u) :
    Module.finrank R (ρ.symbolFam A J Z R) = Module.finrank R (LinearMap.ker B.mulVecLin) :=
  (LinearEquiv.ofBijective ((LinearMap.pi fun t => (u t).mulVecLin).restrict (p := LinearMap.ker B.mulVecLin) (q := ρ.symbolFam A J Z R)
    fun _ a => h.mapsTo a) h.bijective).finrank_eq.symm

theorem PresAll.deriv (h : PresAll ρ J Z B u) (hd : Bdd d) : PresAt A J Z (jet d ρ) (blk d B) fun t => blk d (u t) := by
  have H := h (TwistedDualNumbers d)
  simp only [PresAt, map_mulVec] at H
  have a : Set.BijOn (parts d).symm {x | blk d B *ᵥ x = 0} {x | mvec B x = 0} :=
    (parts d).symm.toEquiv.bijOn fun x => (parts d).map_eq_zero_iff.symm.trans (by rw [parts_mvec_eq_blk_mulVec]; simp)
  have b := (Equiv.piCongrRight fun _ : Ω × Ω => (parts (l := ι) d).toEquiv).bijOn (s := {b | IsSymbol A (ρ.base (TwistedDualNumbers d)).lin J Z b})
    (t := {b | IsSymbol A (jet d ρ).lin J Z b}) fun b => hd.symbol
  exact (b.comp (H.comp a)).congr fun x _ => funext fun t => by simp [parts_mvec_eq_blk_mulVec]

variable (R) in
def push (d : Derivation ℤ A A) : Derivation ℤ A R := (Algebra.linearMap A R).compDer d
@[simp] theorem push_apply (d : Derivation ℤ A A) (a) : push R d a = algebraMap A R (d a) := rfl
theorem blk_map (d : Derivation ℤ A A) (M : Matrix l m A) : (blk d M).map (algebraMap A R) = blk (push R d) M := by
  ext (i | i) (j | j) <;> simp [blk]
theorem jet_base (d : Derivation ℤ A A) : (jet d ρ).base R = jet (push R d) ρ := MonoidHom.ext fun _ => blk_map d _

theorem PresAll.jet (h : PresAll ρ J Z B u) (d : Derivation ℤ A A) : PresAll (jet d ρ) J Z (blk d B) fun t => blk d (u t) := fun R _ _ => by
  simp only [blk_map, jet_base]
  exact h.deriv ⟨_, Submodule.fg_range (Algebra.linearMap A R), fun a => ⟨d a, rfl⟩⟩

end ArtinAllFields.Gal.Mx
