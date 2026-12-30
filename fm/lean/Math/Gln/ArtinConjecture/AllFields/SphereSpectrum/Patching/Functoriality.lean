import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.DerivedTensor
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeResolutions
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]

section
variable {ι : Type} {X : ι → Cx p J} {P : Cx p J} {π : ∀ i j, P.M j → (X i).M j}

theorem IsPi.restrict (h : IsPi X P π) (u : I ⥤ J) : IsPi (fun i => (X i).comap u) (P.comap u) fun i j => π i (u.obj j) :=
  ⟨fun i => isMap_comap.2 ((IsMap.comap P u).comp (h.isMap i)), fun _ => h.surj _, fun _ => h.inj _⟩

variable [StableData p] [Stable p]

theorem IsPi.sph_to [StableOps p] (h : IsPi X P π) {a : ∀ i, Lift (X i)} {b : Lift P} (s : ∀ i, Sph (𝟭 J) b (a i) 0 (π i)) {u : I ⥤ J} {T : Cx p I}
    {t : Lift T} {f} (m : IsMap u T P 0 f) (k : ∀ i, Sph u t (a i) 0 fun j x => π i _ (f j x)) : Sph u t b 0 f := by
  obtain ⟨c, -, un⟩ := StableOps.pi (fun i => (a i).comap u) (h.restrict u)
  obtain rfl : b.comap u = c := (un _ (b.comap u) _ (.id _) fun i => (s i).comap u).eq
  exact sph_comap_iff.1 (un _ t f (isMap_comap.2 m) fun i => sph_comap_iff.2 (k i))

variable {u : I ⥤ J} {X : Cx p I} {Y : Cx p J} {f : ∀ i, X.M i → Y.M (u.obj i)}

theorem Univ.exists_sph [Fact p.Prime] [StableUniv p] (h : Univ u X Y Y f) (hf : IsMap u X Y 0 f) (a : Lift X) : ∃ b : Lift Y, Sph u a b 0 f := by
  obtain ⟨R, S, g, m, n, r⟩ := h
  have r' : Rigid u R.P S.P S.P g := by
    refine ⟨fun n h mh => ?_, fun n k mk z => S.free.null_of_comp S.isMap S.qis mk (r.inj n _ (mk.comp S.isMap) (z.comp S.isMap))⟩
    obtain ⟨k, mk, z⟩ := r.surj n _ (mh.comp S.isMap)
    obtain ⟨l, ml, z'⟩ := S.free.exists_lift (u := 𝟭 J) (e := n) S.isMap S.qis mk
    exact ⟨l, ml, R.free.null_of_comp S.isMap S.qis (mh.sub (m.comp ml))
      ((z.plus (m.comp_null z')).congr fun i x => (sub_add_sub_cancel _ _ _).trans (S.isMap.map_sub _ _ _).symm)⟩
  obtain ⟨t, s⟩ := StableUniv.univ (a.res R) R.free S.free m r'
  exact ⟨_, (a.sph_res R).cancel_source R.qis hf ((s.post (n := 0) (t.sph_target S.isMap S.qis)).of_null n)⟩

theorem Univ.sph_from {v : J ⥤ K} {N : Cx p K} (h : Univ u X Y (N.comap v) f) {a : Lift X} {b : Lift Y} {c : Lift N} (s : Sph u a b 0 f) {g}
    (hg : IsMap v Y N 0 g) (k : Sph (u ⋙ v) a c 0 fun i x => g _ (f i x)) : Sph v b c 0 g := by
  obtain ⟨R, S, l, m, n, r⟩ := h
  have n' : Null u R.P Y 0 fun i x => S.ε _ (l i x) - f i (R.ε i x) := n.neg.congr fun _ _ => neg_sub _ _
  have sl : Sph u (a.res R) (b.res S) 0 l := (b.sph_res S).cancel_target (n := 0) S.qis m ((s.pre (n := 0) (a.sph_res R)).of_null n')
  have k' : Sph (u ⋙ v) (a.res R) c 0 fun i x => g _ (S.ε _ (l i x)) :=
    (k.pre (a.sph_res R)).of_null ((n'.comp hg).congr fun i x => hg.map_sub _ _ _)
  refine (b.sph_res S).cancel_source (n := 0) S.qis hg (sph_comap_iff.1 ?_)
  refine (Stable.kan I J).rigid S.free R.free sl ((c.comap v).sph_comap u) (sph_id _) (fun n _ h mh => ?_)
    (fun n _ g mg z => r.inj n g mg (null_comap.1 z)) (isMap_comap.2 (S.isMap.comp hg)) ?_
  · obtain ⟨g, mg, z⟩ := r.surj n h (isMap_comap.1 mh)
    exact ⟨g, mg, null_comap.2 z⟩
  · rw [← c.comap_comp]; exact sph_comap_iff.2 k'
end

section
variable {R B : Type} [CommRing R] [Algebra (ZMod p) R] [Monoid B] {u : I ⥤ J} {X : LinearComplexDiagram R I} {Y : LinearComplexDiagram R J} {f : ∀ i, X.obj i →ₗ[R] Y.obj (u.obj i)}

variable (u X Y f) in
structure IsLinearDiagramMap : Prop where
  isHom : ∀ i, IsHom 0 (f i)
  nat : ∀ {i j} (φ : i ⟶ j) x, f j (X.map φ x) = Y.map (u.map φ) (f i x)

variable (p) in
theorem IsLinearDiagramMap.isMap (h : IsLinearDiagramMap u X Y f) (β : B →* R) : IsMap (ix B u) (X.cx p β) (Y.cx p β) 0 fun i => f i.1 :=
  ⟨⟨fun i => (f i.1).map_add, fun i => (h.isHom i.1).deg, fun φ x => ((f _).map_smul _ _).trans (congrArg (β φ.2 • ·) (h.nat φ.1 x))⟩,
    fun i => (h.isHom i.1).comm⟩

theorem IsLinearDiagramMap.of {β : B →* R} (h : IsMap (ix B u) (X.cx p β) (Y.cx p β) 0 fun i => f i.1) : IsLinearDiagramMap u X Y f :=
  ⟨fun i => ⟨h.deg (i, .star _), h.comm (i, .star _)⟩, fun {i j} φ x => by
    have : f j (β 1 • X.map φ x) = β 1 • Y.map (u.map φ) (f i x) := h.nat (i := (i, .star _)) (j := (j, .star _)) (φ, (1 : B)) x
    rwa [map_one, one_smul, one_smul] at this⟩
end

variable {ι κ G : Type} {A B : ι → Type} [∀ i, CommRing (A i)] [CommRing κ] (ξ : (∀ i, A i) →+* κ)

theorem IsLinearDiagramMap.pat {u : I ⥤ J} {X : ∀ i, LinearComplexDiagram (A i) I} {Y : ∀ i, LinearComplexDiagram (A i) J} {f : ∀ i j, (X i).obj j →ₗ[A i] (Y i).obj (u.obj j)}
    (h : ∀ i, IsLinearDiagramMap u (X i) (Y i) (f i)) : IsLinearDiagramMap u (.pat ξ X) (.pat ξ Y) fun j => Pat.pat.map ξ 0 (f · j) :=
  ⟨fun j => Pat.pat.isHom_map fun i => (h i).isHom j, fun φ x => (Pat.pat.map_map (fun i => ((X i).isHom φ).deg) _ x).trans
    (.trans (Pat.pat.map_congr rfl (fun i => (h i).nat φ) x) (Pat.pat.map_map (fun i => ((h i).isHom _).deg) _ x).symm)⟩

namespace Fn
open pat
variable {M N : ∀ i, DGModule (A i)} {e : ℤ} {f : ∀ i, M i →ₗ[A i] N i}

theorem exists_mk {n} {y : Patched (.id _) M} (m : y ∈ DifferentialGrading.X n) : ∃ x : ∀ i, M i, (∀ i, x i ∈ DifferentialGrading.X n) ∧ mk _ M n x = y := by
  refine induct_deg m (fun c x m => ⟨c • x, fun i => (M i).isDG.smul_mem _ (m i), (mk (.id _) M n).map_smul c x⟩) ?_
  rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
  exact ⟨x + y, fun i => add_mem (a i) (b i), map_add _ _ _⟩

theorem proj_map (h : ∀ i, Deg e (f i)) (i x) : proj N i (map _ e f x) = f i (proj M i x) := by
  induction x using induct with
  | of n c x m => simp only [LinearMap.map_smulₛₗ, map_mk _ _ m, proj_mk i m, proj_mk i fun i => h i (m i), RingHom.id_apply]
  | add x y a b => simp only [map_add, a, b]

theorem ofPi_map (h : ∀ i, Deg e (f i)) (x) : ofPi ξ N (map _ e f x) = map ξ e f (ofPi ξ M x) := by
  induction x using induct with
  | of n c x m => simp only [LinearMap.map_smulₛₗ, map_mk _ _ m, ofPi_mk ξ m, ofPi_mk ξ fun i => h i (m i), RingHom.id_apply]
  | add x y a b => simp only [map_add, a, b]

variable [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)] [CommGroup G] (β : ∀ i, B i →* A i) (γ : G →* κ) (X : ∀ i, LinearComplexDiagram (A i) J)

theorem isPi : IsPi (fun i => ((X i).cx p (withZero (β i))).comap (sc J (monAt β γ ξ i))) (productLiftComplex p β γ ξ X) fun i j => proj (fun i => (X i).obj j.1) i where
  isMap i := by
    refine ⟨⟨fun j => (proj _ i).map_add, fun j n y m => ?_, fun φ x => ((proj _ i).map_smulₛₗ _ _).trans
      (congrArg (pullbackMonoidToRings β γ ξ φ.2 i • ·) (proj_map (fun i => ((X i).isHom φ.1).deg) i x))⟩, fun j x => (proj_map (fun i => ((X i).obj j.1).deg_D) i x).symm⟩
    obtain ⟨x, a, rfl⟩ := exists_mk m
    rw [proj_mk i a, add_zero]; exact a i
  surj j n x m := ⟨mk _ (fun i => (X i).obj j.1) n x, mk_mem _ _, fun i => proj_mk (M := fun i => (X i).obj j.1) i m⟩
  inj j n y m z := by
    obtain ⟨x, a, rfl⟩ := exists_mk m
    rw [show x = 0 from funext fun i => (proj_mk i a).symm.trans (z i), map_zero]

theorem isMap_ofPi [Algebra (ZMod p) κ] : IsMap (sc J (pullbackMonoidSnd β γ ξ)) (productLiftComplex p β γ ξ X) (patchedComplex p γ ξ X) 0 fun j => ofPi ξ fun i => (X i).obj j.1 := by
  refine ⟨⟨fun j => (ofPi ξ _).map_add, fun j n y m => ?_, fun φ x => ((ofPi ξ _).map_smulₛₗ _ _).trans
    (congrArg₂ (· • ·) (map_pullbackMonoidToRings β γ ξ φ.2) (ofPi_map ξ (fun i => ((X i).isHom φ.1).deg) x))⟩, fun j x => (ofPi_map ξ (fun i => ((X i).obj j.1).deg_D) x).symm⟩
  obtain ⟨x, a, rfl⟩ := exists_mk m
  rw [ofPi_mk ξ a, add_zero]; exact mk_mem _ _

theorem univ_zero [Fact p.Prime] [Algebra (ZMod p) κ] (Y N : LinearComplexDiagram κ J) :
    Univ (sc J WithZero.coeMonoidHom) (Y.cx p γ) (Y.cx p (withZero γ)) (N.cx p (withZero γ)) fun _ x => x :=
  univ_withZero (Y.cx p (withZero γ)) _ (fun j x => (Y.action_complex_eq_smul p _ j 0 x).trans (zero_smul κ x)) fun j x => (N.action_complex_eq_smul p _ j 0 x).trans (zero_smul κ x)
end Fn

variable {ξ} [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)] [CommGroup G] [Algebra (ZMod p) κ] {β : ∀ i, B i →* A i} {γ : G →* κ}
  [StableData p] [Stable p] {X : ∀ i, LinearComplexDiagram (A i) J} {a : ∀ i, Lift ((X i).cx p (β i))} {b : Lift (patchedComplex p γ ξ X)}

theorem sphereSpectrum_comap_index {S T : Type} [Monoid S] [Monoid T] {v : S →* T} {X : Cx p (J × SingleObj S)} {Y : Cx p (J × SingleObj T)} {a : Lift X} {b : Lift Y} {f}
    (h : Sph (sc J v) a b 0 f) (u : I ⥤ J) : Sph (sc I v) (a.comap (ix S u)) (b.comap (ix T u)) 0 fun i => f ((ix S u).obj i) :=
  (b.sph_comap _).cancel_target (n := 0) (fun _ => quasiIso_id)
    ⟨⟨fun _ => h.isMap.add _, fun _ => h.isMap.deg _, fun φ => h.isMap.nat ((ix S u).map φ)⟩, fun _ => h.isMap.comm _⟩ ((a.sph_comap (ix S u)).comp h)

theorem IsLiftPatch.restrict (h : IsLiftPatch γ ξ a b) (u : I ⥤ J) :
    IsLiftPatch γ ξ (β := β) (X := fun i => (X i).comap u) (fun i => (a i).comap (ix _ u)) (b.comap (ix _ u)) := by
  obtain ⟨a₀, c, x, y, z⟩ := h
  exact ⟨fun i => (a₀ i).comap (ix _ u), c.comap (ix _ u), fun i => sphereSpectrum_comap_index (x i) u, fun i => sphereSpectrum_comap_index (y i) u, sphereSpectrum_comap_index z u⟩

variable [Fact p.Prime] [StableOps p] (pt : Patchable p β γ ξ) (proj : ∀ i j, Module.Projective (A i) ((X i).obj j))
include pt proj

variable (a) in
theorem Patchable.exists_isLiftPatch [StableUniv p] : ∃ b, IsLiftPatch γ ξ a b := by
  choose a₀ x using fun i => (Fn.univ_zero (p := p) (β i) (X i) (X i)).exists_sph (IsMap.comap ((X i).cx p (withZero (β i))) _) (a i)
  obtain ⟨c, y, -⟩ := StableOps.pi (fun i => (a₀ i).comap _) (Fn.isPi ξ β γ X)
  obtain ⟨b, z⟩ := (pt J X proj _ ((LinearComplexDiagram.pat ξ X).scalar p γ)).exists_sph (Fn.isMap_ofPi ξ β γ X) c
  exact ⟨b, a₀, c, x, fun i => sph_comap_iff.1 (y i), z⟩

theorem IsLiftPatch.sph (h : IsLiftPatch γ ξ a b) {Y : ∀ i, LinearComplexDiagram (A i) K} {a' : ∀ i, Lift ((Y i).cx p (β i))} {b'} (h' : IsLiftPatch γ ξ a' b') {u : J ⥤ K}
    (f : ∀ i j, (X i).obj j →ₗ[A i] (Y i).obj (u.obj j)) (s : ∀ i, Sph (ix _ u) (a i) (a' i) 0 fun j => f i j.1) :
    Sph (ix G u) b b' 0 fun j => pat.map ξ 0 (f · j.1) := by
  obtain ⟨a₀, c, x, y, z⟩ := h
  obtain ⟨a₁, c', x', y', z'⟩ := h'
  have m i : IsLinearDiagramMap u (X i) (Y i) (f i) := .of (s i).isMap
  have s₀ i : Sph (ix _ u) (a₀ i) (a₁ i) 0 fun j => f i j.1 :=
    Univ.sph_from (Fn.univ_zero (β i) (X i) ((Y i).comap u)) (x i) ((m i).isMap p _) ((s i).comp (x' i))
  have s₁ : Sph (ix _ u) c c' 0 fun j => pat.map (.id _) 0 (f · j.1) := by
    have m' := (IsLinearDiagramMap.pat (.id _) m).isMap p (pullbackMonoidToRings β γ ξ)
    have pi := Fn.isPi (p := p) ξ β γ Y
    refine pi.sph_to (fun i => sph_comap_iff.2 (y' i)) m' fun i => ?_
    exact ((a₁ i).sph_comap _).cancel_target (n := 0) (fun _ => quasiIso_id) (m'.comp (pi.isMap i))
      (((y i).comp (n := 0) (s₀ i)).congr fun j w => (Fn.proj_map (fun i => ((m i).isHom j.1).deg) i w).symm)
  exact Univ.sph_from (pt J X proj _ (((LinearComplexDiagram.pat ξ Y).comap u).scalar p γ)) z ((IsLinearDiagramMap.pat ξ m).isMap p γ)
    ((s₁.comp (n := 0) z').congr fun j w => Fn.ofPi_map ξ (fun i => ((m i).isHom j.1).deg) w)

end ArtinAllFields.SphereSpectrum.Pat
