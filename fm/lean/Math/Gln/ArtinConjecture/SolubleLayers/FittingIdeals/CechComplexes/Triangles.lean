import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Truncation
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Stages
noncomputable section
namespace ArtinSoluble.R.Glue
open Function Cx ArtinSoluble.Cech Bundle
variable {R S P G ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] [Preorder ι] {u : R} {f : Fin 5 → R}

variable (S G ι) in
structure CubeSys where
  obj : ι → Cube S Face
  map : ∀ {a b}, a ≤ b → G → Map (obj a) (obj b)
  map_id : ∀ a I n x, ((map (le_refl a) 1).app I).f n x = x
  map_map : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c) g g' I n x,
    ((map h' g').app I).f n (((map h g).app I).f n x) = ((map (h.trans h') (g' * g)).app I).f n x

namespace CubeSys
variable (X : CubeSys S G ι)

@[simp] theorem cech_map_id (a n x) : (X.map (le_refl a) 1).cech.f n x = x := cech_id (X.map_id a) x
@[simp] theorem cech_map_map {a b c} (h : a ≤ b) (h' : b ≤ c) (g g' n x) :
    (X.map h' g').cech.f n ((X.map h g).cech.f n x) = (X.map (h.trans h') (g' * g)).cech.f n x :=
  cech_tri (X.map_map h h' g g') x

@[reducible] def term (n : ℕ) : Sys S G ι where
  obj a := (cech (X.obj a)).X n
  ρ a := ⟨⟨fun g => (X.map (le_refl a) g).cech.f n, by ext; simp⟩, fun _ _ => by ext; simp⟩
  res h := (X.map h 1).cech.f n
  res_refl := by simp
  res_res := by simp
  res_ρ := by simp

@[reducible] def cocycles : Sys S G ι where
  obj a := LinearMap.ker ((cech (X.obj a)).d 2)
  ρ a := ⟨⟨fun g => (truncMap (X.map (le_refl a) g).cech).z, LinearMap.ext fun x => Subtype.ext (X.cech_map_id a 2 x.1)⟩,
    fun g g' => LinearMap.ext fun x => Subtype.ext (X.cech_map_map le_rfl le_rfl g' g 2 x.1).symm⟩
  res h := (truncMap (X.map h 1).cech).z
  res_refl x := Subtype.ext ((X.term 2).res_refl x.1)
  res_res h h' x := Subtype.ext ((X.term 2).res_res h h' x.1)
  res_ρ h g x := Subtype.ext ((X.term 2).res_ρ h g x.1)

@[reducible] protected def two : Two S G ι :=
  ⟨X.term 1, X.cocycles, fun a => (trunc (cech (X.obj a))).d, fun h x => ((truncMap (X.map h 1).cech).comm x).symm,
    fun g x => ((truncMap (X.map le_rfl g).cech).comm x).symm⟩

protected structure Hom (X Y : CubeSys S G ι) where
  app : ∀ a, Map (X.obj a) (Y.obj a)
  nat : ∀ {a b} (h : a ≤ b) g I n x,
    ((Y.map h g).app I).f n (((app a).app I).f n x) = ((app b).app I).f n (((X.map h g).app I).f n x)

variable {X} {Y X' Y' : CubeSys S G ι} (φ : X.Hom Y)

theorem Hom.cech_nat {a b} (h : a ≤ b) (g n x) :
    (φ.app b).cech.f n ((X.map h g).cech.f n x) = (Y.map h g).cech.f n ((φ.app a).cech.f n x) :=
  (cech_sq (φ.nat h g) x).symm

@[reducible] protected def Hom.two : X.two.Hom Y.two where
  c := ⟨fun a => (φ.app a).cech.f 1, fun h => φ.cech_nat h 1 1, fun g => φ.cech_nat le_rfl g 1⟩
  z := ⟨fun a => (truncMap (φ.app a).cech).z, fun h x => Subtype.ext (φ.cech_nat h 1 2 x.1),
    fun g x => Subtype.ext (φ.cech_nat le_rfl g 2 x.1)⟩
  comm := (truncMap (φ.app _).cech).comm

protected def Hom.coker : CubeSys S G ι where
  obj a := (φ.app a).coker
  map h g := .cokerMap (X.map h g) (Y.map h g) (Map.ext (φ.nat h g))
  map_id a I n x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; exact congrArg (Submodule.mkQ _) (Y.map_id a I n x)
  map_map h h' g g' I n x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; exact congrArg (Submodule.mkQ _) (Y.map_map h h' g g' I n x)

protected def Hom.toCoker : Y.Hom φ.coker := ⟨fun a => (φ.app a).toCoker, fun _ _ _ _ _ => rfl⟩

protected def Hom.cokerMap (φ' : X'.Hom Y') (α : X.Hom X') (β : Y.Hom Y')
    (h : ∀ a, (β.app a).comp (φ.app a) = (φ'.app a).comp (α.app a)) : φ.coker.Hom φ'.coker where
  app a := .cokerMap (α.app a) (β.app a) (h a)
  nat k g I n x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x; exact congrArg (Submodule.mkQ _) (β.nat k g I n x)

end CubeSys

variable (P G ι u f) in
structure Family where
  W : Option Bool → Bundle u P G
  le : ∀ t, W (some t) ≤ W none
  N : ι → Subgroup G
  Q : ι → Fin 5 → Finset P
  A : ι → Fin 5 → Set P
  antiN : Antitone N
  monoQ : Monotone Q
  antiA : Antitone A
  sub : ∀ a i, ∀ q ∈ Q a i, q ∈ A a i
  enlarge : ∀ w a (I : Face) (Q₁ Q₂ : Finset P), (∃ i ∈ I.set, Q a i ⊆ Q₁) → Q₁ ⊆ Q₂ →
    (∀ q ∈ Q₂, ∃ i ∈ I.set, q ∈ A a i) → (W w).EnlargeOn (N a) Q₁ Q₂ (mon f I)

@[simp] theorem cubeMap_cubeMap {a b c : Datum P G u f} {A B C : Coeff u f S} (h : a ≤ b) (g : G) (φ : A.Hom B)
    (h' : b ≤ c) (g' : G) (φ' : B.Hom C) (I n x) : ((cubeMap h' g' φ').app I).f n (((cubeMap h g φ).app I).f n x) =
      ((cubeMap (h.trans h') (g' * g) (φ'.comp φ)).app I).f n x :=
  pieceMap_pieceMap h le_rfl g _ (B.lives I) h' le_rfl g' _ (C.lives I) n x

namespace Family
variable (D : Family P G ι u f) (A : Coeff u f S)

@[reducible] def datum (w : Option Bool) (a : ι) : Datum P G u f := ⟨D.W w, D.N a, D.Q a, D.A a, D.sub a, D.enlarge w a⟩

theorem datum_mono (w) {a b : ι} (h : a ≤ b) : D.datum w a ≤ D.datum w b := ⟨le_rfl, D.antiN h, D.monoQ h, D.antiA h⟩
theorem datum_le (t a) : D.datum (some t) a ≤ D.datum none a := ⟨D.le t, le_rfl, le_rfl, le_rfl⟩

@[reducible] def sys (w : Option Bool) : CubeSys S G ι where
  obj a := (D.datum w a).cube A
  map h g := cubeMap (D.datum_mono w h) g A.id
  map_id _ I := pieceMap_id (A.lives I)
  map_map := by simp

@[reducible] def inc (t : Bool) : (D.sys A (some t)).Hom (D.sys A none) := ⟨fun a => cubeMap (D.datum_le t a) 1 A.id, by simp⟩

@[reducible] def tri : Tri S G ι where
  X := (D.sys A none).two
  S t := (D.sys A (some t)).two
  Y t := (D.inc A t).coker.two
  inc t := (D.inc A t).two
  loc t := (D.inc A t).toCoker.two

variable {A} {B : Coeff u f S} (φ : A.Hom B)

@[reducible] def change (w : Option Bool) : (D.sys A w).Hom (D.sys B w) := ⟨fun _ => cubeMap le_rfl 1 φ, by simp⟩

def changeY (t : Bool) : (D.inc A t).coker.Hom (D.inc B t).coker :=
  .cokerMap _ _ (D.change φ _) (D.change φ _) fun _ => Map.ext (by simp)

theorem change_loc (t a) : ((D.changeY φ t).two.app a).comp (((D.tri A).loc t).app a) =
    (((D.tri B).loc t).app a).comp ((D.change φ none).two.app a) :=
  have h {n} := cech_sq (n := n) (φ := (D.inc A t).toCoker.app a) (ψ := (D.changeY φ t).app a)
    (φ' := (D.change φ none).app a) (ψ' := (D.inc B t).toCoker.app a) fun _ _ _ => rfl
  T2.Hom.ext h fun x => Subtype.ext (h x.1)

end Family

section Hat
variable {M M' : Type} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] {v : S} {m : ℕ}

def hatLift (φ : M →ₗ[S] M') (h : ∀ x : M', v ^ m • x = 0) : AdicCompletion (.span {v}) M →ₗ[S] M' :=
  Submodule.liftQ _ φ (fun x hx => by obtain ⟨y, rfl⟩ := mem_pow_smul.1 hx; simp [h]) ∘ₗ AdicCompletion.eval _ M m

theorem hat_bij {t : S} (h : Bijective fun x : M => t • x) : Bijective fun x : AdicCompletion (.span {v}) M => t • x := by
  convert (AdicCompletion.congr (.span {v}) (LinearEquiv.ofBijective (LinearMap.lsmul S M t) h)).bijective using 1
  funext x; obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective _ _ x; rfl

variable (u f) (S : Type) [CommRing S] [Algebra R S]

def Coeff.hat : Coeff u f S where
  M I := AdicCompletion (.span {algebraMap R S u}) (Loc f S S I)
  res h := (AdicCompletion.map _ (locRes S _ h)).restrictScalars S
  res_res h h' := LinearMap.ext fun x => by
    simp [AdicCompletion.map_comp_apply, show locRes S (algebraMap R S ∘ f) h' ∘ₗ locRes S _ h = _ from
      LinearMap.ext (locRes_locRes _ h h')]
  lives I := ⟨by
    rw [← IsAdicComplete.map_algebraMap_iff (S := S), Ideal.map_span, Set.image_singleton]
    exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _), fun t ht => by
    simpa only [algebraMap_smul] using hat_bij (v := algebraMap R S u) (t := algebraMap R S t) (M := Loc f S S I)
      (by simpa only [algebraMap_smul] using Loc.bij t ht)⟩

def Coeff.red : (Coeff.hat u f S).Hom (Coeff.bar u f S) where
  app I := hatLift (m := 1) (locMap _ (Submodule.mkQ _)) fun x => by
    rw [← map_pow, algebraMap_smul]; exact (Loc.lives kill_bar).kill x
  nat h := LinearMap.ext fun x => by
    obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective _ _ x
    exact locRes_locMap _ h _ (x 1)

end Hat

end ArtinSoluble.R.Glue
