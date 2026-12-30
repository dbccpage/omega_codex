import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCalculus
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.GeometricMeans
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] {B : I → Type} [∀ j, AddCommGroup (B j)] [∀ j, Mean p (B j)]

variable (p A) in
structure MeanDiagram extends Dg A where
  isMean : ∀ {i j} (φ : i ⟶ j), IsMean p (map φ)

namespace MeanDiagram

variable (p J) in
abbrev const (M : Type) [AddCommGroup M] [Mean p M] : MeanDiagram p fun _ : J => M := ⟨.const J M, fun _ => .id⟩

abbrev comap (X : MeanDiagram p A) (u : I ⥤ J) : MeanDiagram p fun i => A (u.obj i) := ⟨X.toDg.comap u, fun _ => X.isMean _⟩

abbrev ofRep {R G M : Type} [CommRing R] [Monoid G] [AddCommGroup M] [Module R M] [Mean p M] (ρ : Representation R G M)
    (h : ∀ g, IsMean p (ρ g)) : MeanDiagram p fun _ : SingleObj G => M := ⟨.ofRep ρ, h⟩

abbrev line [Fact p.Prime] {G : Type} [Monoid G] (χ : G →* (ZMod p)ˣ) : MeanDiagram p fun _ : SingleObj G => ZMod p where
  map g := AddMonoidHom.mulLeft (χ g).1
  map_id _ x := by simp [SingleObj.id_as_one]
  map_comp _ _ x := by simp [SingleObj.comp_as_mul, mul_assoc]
  isMean _ := IsMean₂.mul.right _

variable [∀ j, Module (ZMod p) (A j)] [∀ j, Module (ZMod p) (B j)]

def tensor [Fact p.Prime] {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)] (X : MeanDiagram p A) (Y : MeanDiagram p C) :
    MeanDiagram p fun j => A j ⊗[ZMod p] C j where
  map φ := (TensorProduct.map ((X.map φ).toZModLinearMap p) ((Y.map φ).toZModLinearMap p)).toAddMonoidHom
  map_id j x := by induction x <;> simp_all [Dg.map_id]
  map_comp φ ψ x := by induction x <;> simp_all [Dg.map_comp]
  isMean φ := IsMean.tensor (X.isMean φ) (Y.isMean φ)

@[simp] theorem tensor_map [Fact p.Prime] {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)] (X : MeanDiagram p A)
    (Y : MeanDiagram p C) {i j} (φ : i ⟶ j) (a b) : (X.tensor Y).map φ (a ⊗ₜ b) = X.map φ a ⊗ₜ Y.map φ b := rfl

abbrev cx (X : MeanDiagram p A) : Cx p J := X.toDg.cx p

def means (X : MeanDiagram p A) : X.cx.Means := ⟨fun j => mean (A := A j), fun _ _ => Dg.mem_complex_degree_iff.2 (.inl rfl), X.isMean, fun j => Mean.emb (A := A j)⟩

variable [StableData p]

def lift (X : MeanDiagram p A) : Lift X.cx := witt X.means

variable [Stable p]

theorem sph (X : MeanDiagram p B) (Y : MeanDiagram p A) (u : I ⥤ J) (f : ∀ i, B i → A (u.obj i)) (add : ∀ i x y, f i (x + y) = f i x + f i y)
    (nat : ∀ {i j} (φ : i ⟶ j) x, f j (X.map φ x) = Y.map (u.map φ) (f i x)) (m : ∀ i, IsMean p (f i)) : Sph u X.lift Y.lift 0 f :=
  (Stable.witt I J).map X.means Y.means (Dg.isMap f add nat) m

theorem sph_comap (X : MeanDiagram p A) (u : I ⥤ J) : Sph u (X.comap u).lift X.lift 0 fun _ x => x :=
  sph _ _ u _ (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ => .id

theorem comap_lift (X : MeanDiagram p A) (u : I ⥤ J) : X.lift.comap u = (X.comap u).lift := StableData.Lift.comap_eq (X.sph_comap u)

end MeanDiagram

variable [Fact p.Prime]

variable (p J) in
abbrev Cx.one : Cx p J := (Dg.const J (ZMod p)).cx p

variable (p J) in
def Cx.oneUnit : (Cx.one p J).Unit :=
  ⟨(MeanDiagram.const p J (ZMod p)).means, fun _ => (1 : ZMod p), fun _ => (1 : (ZMod p)ˣ).mulRight_bijective, fun _ => rfl, fun _ => mean_const (1 : ZMod p)⟩

def Cx.oneTens (X : Cx p J) : (Cx.one p J).Tens X X where
  mul j := LinearMap.lsmul (ZMod p) (X.M j)
  isTensorProduct j := (TensorProduct.lid (ZMod p) (X.M j)).bijective
  deg j m n r x a b := by
    obtain rfl | rfl := Dg.mem_complex_degree_iff.1 a
    exacts [(X.isDG j).smul_mem r (by simpa), by rw [LinearMap.map_zero₂]; exact zero_mem _]
  d_mul j m r x a := by
    rw [Dg.groupDiagram_complex_d_eq_zero, LinearMap.map_zero₂, zero_add]
    obtain rfl | rfl := Dg.mem_complex_degree_iff.1 a
    exacts [((X.isDG j).d_smul r x).trans (one_smul ℤˣ _).symm, by simp only [LinearMap.map_zero₂, map_zero, smul_zero, LinearMap.zero_apply]]
  nat φ r x := ZMod.map_smul (n := p) (X.map φ) r x

def Cx.tensOne (X : Cx p J) : X.Tens (Cx.one p J) X where
  mul j := (X.oneTens.mul j).flip
  isTensorProduct j := IsTensorProduct.of_equiv (TensorProduct.rid (ZMod p) (X.M j)) fun _ _ => rfl
  deg j m n _ _ a b := add_comm n m ▸ X.oneTens.deg j b a
  d_mul j m x r _ := by rw [Dg.groupDiagram_complex_d_eq_zero, map_zero, smul_zero, add_zero]; exact (X.isDG j).d_smul r x
  nat φ x r := X.oneTens.nat φ r x

variable [StableData p]

variable (p J) in
def OrientedSphereDiagram : Type 1 := Lift (Cx.one p J)

variable (p) in
abbrev Pic (G : Type) [Group G] : Type 1 := OrientedSphereDiagram p (SingleObj G)

variable [Stable p] {X Y Z : Cx p J}

namespace OrientedSphereDiagram

theorem tens_one (a : Lift X) : tens X.oneTens (MeanDiagram.const p J (ZMod p)).lift a = a :=
  ((Stable.tens J J).one (Cx.oneUnit p J) X.oneTens a fun _ => one_smul (ZMod p)).eq

theorem tens_assoc (β : X.Tens Y Z) (L a b) : tens β (tens X.oneTens L a) b = tens Z.oneTens L (tens β a b) :=
  ((Stable.tens J J).assoc X.oneTens β β Z.oneTens L a b fun j => (β.mul j).map_smul₂).eq

theorem tens_comm (L) (a : Lift X) : tens X.oneTens L a = tens X.tensOne a L := by
  refine ((Stable.tens J J).comm X.oneTens X.tensOne L a fun j m n r h x _ => ?_).eq
  obtain rfl | rfl := Dg.mem_complex_degree_iff.1 h
  · rw [zero_mul, Int.negOnePow_zero, one_smul]; rfl
  · simp

theorem comm (L M : Lift (Cx.one p J)) : tens (Cx.oneTens _) L M = tens (Cx.oneTens _) M L := by
  rw [tens_comm]
  congr 1
  unfold Cx.tensOne Cx.oneTens
  congr 1
  exact funext fun _ => LinearMap.ext₂ fun (a b : ZMod p) => mul_comm b a

instance : CommMonoid (OrientedSphereDiagram p J) where
  mul L M := tens (Cx.oneTens _) L M
  one := (MeanDiagram.const p J (ZMod p)).lift
  mul_assoc := tens_assoc _
  one_mul := tens_one
  mul_one L := (comm L _).trans (tens_one L)
  mul_comm := comm

instance : MulAction (OrientedSphereDiagram p J) (Lift X) where
  smul L a := tens X.oneTens L a
  one_smul := tens_one
  mul_smul := tens_assoc _

theorem smul_unit (L : OrientedSphereDiagram p J) : L • (MeanDiagram.const p J (ZMod p)).lift = L := mul_one L

end OrientedSphereDiagram

theorem smul_tens (β : X.Tens Y Z) (L : OrientedSphereDiagram p J) (a b) : tens β (L • a) b = L • tens β a b := OrientedSphereDiagram.tens_assoc β L a b

theorem tens_smul (β : X.Tens Y Z) (L : OrientedSphereDiagram p J) (a b) : tens β a (L • b) = L • tens β a b := by
  rw [← smul_tens, show L • a = _ from OrientedSphereDiagram.tens_comm L a]
  exact ((Stable.tens J J).assoc X.tensOne β Y.oneTens β a L b fun j x r y => ((β.mul j).map_smul₂ r x y).trans ((β.mul j x).map_smul r y).symm).eq.symm

variable {u : I ⥤ J} {W : Cx p I} {a : Lift W} {b : Lift Y} {e : ℤ} {f : ∀ i, W.M i → Y.M (u.obj i)}

theorem OrientedSphereDiagram.sph (L : Lift (Cx.one p J)) (h : Sph u a b e f) : Sph u (tens W.oneTens (L.comap u) a) (tens Y.oneTens L b) e f :=
  (Stable.tens I J).map W.oneTens Y.oneTens (L.sph_comap u) h h.isMap h.isMap.map_smul

def OrientedSphereDiagram.comap (u : I ⥤ J) : OrientedSphereDiagram p J →* OrientedSphereDiagram p I where
  toFun L := StableData.Lift.comap L u
  map_one' := (MeanDiagram.const p J (ZMod p)).comap_lift u
  map_mul' L M := StableData.Lift.comap_eq (OrientedSphereDiagram.sph L (StableData.Lift.sph_comap M u))

@[simp] theorem OrientedSphereDiagram.comap_id (L : OrientedSphereDiagram p J) : OrientedSphereDiagram.comap (𝟭 J) L = L := StableData.Lift.comap_id L

theorem OrientedSphereDiagram.comap_comp (u : I ⥤ J) (v : J ⥤ K) (L : OrientedSphereDiagram p K) : OrientedSphereDiagram.comap (u ⋙ v) L = OrientedSphereDiagram.comap u (OrientedSphereDiagram.comap v L) := StableData.Lift.comap_comp L u v

theorem StableData.Sph.twist (h : Sph u a b e f) (L : OrientedSphereDiagram p J) : Sph u (OrientedSphereDiagram.comap u L • a) (L • b) e f := OrientedSphereDiagram.sph L h

theorem StableData.Sph.twist' {a : Lift X} {f} (h : Sph (𝟭 J) a b e f) (L : OrientedSphereDiagram p J) : Sph (𝟭 J) (L • a) (L • b) e f := by
  simpa only [OrientedSphereDiagram.comap_id] using h.twist L

theorem StableData.Lift.comap_smul (b : Lift Y) (L : OrientedSphereDiagram p J) (u : I ⥤ J) : (L • b).comap u = OrientedSphereDiagram.comap u L • b.comap u :=
  comap_eq ((b.sph_comap u).twist L)

theorem sph_twist_iff {L : OrientedSphereDiagram p J} (h : IsUnit L) : Sph u (OrientedSphereDiagram.comap u L • a) (L • b) e f ↔ Sph u a b e f := by
  obtain ⟨M, h⟩ := h.exists_left_inv
  exact ⟨fun k => by simpa only [smul_smul, ← map_mul, h, map_one, one_smul] using k.twist M, fun k => k.twist L⟩

theorem OrientedSphereDiagram.comap_eq_of_hom {w : I ⥤ J} (α : u ⟶ w) (L : OrientedSphereDiagram p J) : OrientedSphereDiagram.comap w L = OrientedSphereDiagram.comap u L :=
  StableData.Lift.comap_eq ((StableData.Lift.sph_comap L u).whisker α)

theorem existsUnique_tw {t} (a : Lift X) (m : IsMap (𝟭 J) X (Cx.one p J) e t) (q : ∀ j, IsQuasiIsomorphism (t j)) :
    ∃! L : OrientedSphereDiagram p J, Sph (𝟭 J) a (L • (MeanDiagram.const p J (ZMod p)).lift) e t := by
  simp only [OrientedSphereDiagram.smul_unit]
  exact ⟨_, a.sph_target m q, fun L h => h.target_eq (a.sph_target m q) q⟩

namespace Pic
variable {G H N : Type} [Group G] [Group H] [Group N]

theorem exists_inv (L : Pic p G) : ∃ M, M * L = 1 :=
  ((Stable.pic G).exists_inv (Cx.oneUnit p _) (Cx.oneTens _) L fun _ => one_smul (ZMod p)).imp fun _ h => (mul_comm _ _).trans h.eq

instance : CommGroup (Pic p G) where
  inv L := (exists_inv L).choose
  inv_mul_cancel L := (exists_inv L).choose_spec

theorem eq_one_of_sq {L : Pic p G} (h : L ^ 2 = 1) : L = 1 := by
  refine ((Stable.pic G).sqrt (Cx.oneUnit p _) (Cx.oneTens _) L (fun _ => one_smul (ZMod p)) ?_).eq
  rw [show tens (Cx.oneTens _) L L = witt (Cx.oneUnit p _).toMeans from (sq L).symm.trans h]
  exact sph_id _

theorem sq_injective {L M : Pic p G} (h : L ^ 2 = M ^ 2) : L = M := div_eq_one.1 (eq_one_of_sq (by rw [div_pow, h, div_self']))

abbrev comap (q : G →* H) : Pic p H →* Pic p G := OrientedSphereDiagram.comap q.toFunctor

theorem comap_id (L : Pic p G) : comap (.id G) L = L := OrientedSphereDiagram.comap_id L

theorem comap_comp (q : G →* H) (r : H →* N) (L : Pic p N) : comap (r.comp q) L = comap q (comap r L) := OrientedSphereDiagram.comap_comp q.toFunctor r.toFunctor L

end Pic
end ArtinAllFields.SphereSpectrum
