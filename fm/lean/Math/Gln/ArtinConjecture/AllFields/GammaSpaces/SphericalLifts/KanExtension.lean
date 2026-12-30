import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Comparison
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.BarKanExtension
open CategoryTheory Limits AlgebraicTopology
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p : ℕ} {I J : Type} [SmallCategory I] [SmallCategory J] {u : I ⥤ J} {X : Cx p I} {Y Z : Cx p J} {f : ∀ i, X.M i → Y.M (u.obj i)}
  {B : Type} {o : B → I} {x : ∀ b, X.M (o b)} {e : ℤ}

namespace SphericalLifts

theorem gen_ext (h : X.IsBasis o x) (g : ∀ i, X.M i → Z.M (u.obj i)) (add : ∀ i x y, g i (x + y) = g i x + g i y)
    (nat : ∀ {i j} (φ : i ⟶ j) x, g j (X.map φ x) = Z.map (u.map φ) (g i x)) (z : ∀ b, g _ (x b) = 0) (i y) : g i y = 0 :=
  basis_ext h ((AddMonoidHom.mk' _ (add i)).toZModLinearMap p) 0 (fun b φ => by simp [nat, z]) y

theorem gen_ext' {Z : Cx p I} (h : X.IsBasis o x) (g : ∀ i, X.M i → Z.M i) (add : ∀ i x y, g i (x + y) = g i x + g i y)
    (nat : ∀ {i j} (φ : i ⟶ j) x, g j (X.map φ x) = Z.map φ (g i x)) (z : ∀ b, g _ (x b) = 0) (i y) : g i y = 0 :=
  gen_ext (u := 𝟭 I) h g add nat z i y

theorem nat_map {G : ∀ j, Y.M j → Z.M j} (h : IsNat (𝟭 J) Y Z e G) {i j} (φ : i ⟶ j) (y) : G j (Y.map φ y) = Z.map φ (G i y) := h.nat φ y

variable (hf : IsMap u X Y 0 f) (hX : X.IsBasis o x) (hY : Y.IsBasis (fun b => u.obj (o b)) fun b => f _ (x b))
include hf hX hY

theorem extend_nat {g} (h : IsNat u X Z e g) : ∃ G : ∀ j, Y.M j → Z.M j, IsNat (𝟭 J) Y Z e G ∧ ∀ i y, G _ (f i y) = g i y := by
  obtain ⟨G, k, nat⟩ : ∃ G : ∀ j, Y.M j →ₗ[ZMod p] Z.M j, (∀ b, G _ (f _ (x b)) = g _ (x b)) ∧
    ∀ {i j} (φ : i ⟶ j) y, G j (Y.map φ y) = Z.map φ (G i y) := basis_extend hY (total Z) fun b => g _ (x b)
  have deg (j) : Deg e (G j) := fun n y m => by
    have := gen_ext' hY (fun j y => G j ((Y.isDG j).part n y) - (Z.isDG j).part (n + e) (G j y)) (fun _ _ _ => by simp only [map_add]; abel)
      (fun φ y => by simp only [← map_part, nat, map_sub]) (fun b => ?_) j y
    · rw [(Y.isDG j).part_self m, sub_eq_zero] at this
      exact this ▸ (Z.isDG j).part_mem _ _
    obtain ⟨l, m⟩ := hX.deg b
    rw [(Y.isDG _).part_apply _ (hf.deg _ m), k, (Z.isDG _).part_apply _ (h.deg _ m)]
    by_cases c : l = n <;> simp [c, k]
  exact ⟨fun j => G j, ⟨fun j => (G j).map_add, deg, nat⟩, fun i y => sub_eq_zero.1 <| gen_ext hX (fun i y => G _ (f i y) - g i y)
    (fun _ _ _ => by simp only [hf.add, h.add, map_add]; abel) (by simp [hf.nat, h.nat, nat]) (by simp [k]) i y⟩

theorem extend_map {g} (h : IsMap u X Z 0 g) : ∃ G : Y ⟶ Z, ∀ i y, G.fn _ (f i y) = g i y :=
  let ⟨G, k, e⟩ := extend_nat hf hX hY h.1
  ⟨⟨G, k, fun j y => sub_eq_zero.1 <| gen_ext' hY (fun j y => d (G j y) - G j (d y)) (fun _ _ _ => by simp only [nat_add k, map_add]; abel)
    (by simp [nat_map k, Cx.d_map]) (by simp [hf.comm, e, h.comm]) j y⟩, e⟩

theorem extend_htpy (G : Y ⟶ Y) (g : X ⟶ X) (c : ∀ i y, G.fn _ (f i y) = f i (g.fn i y)) (h : (cxD p I).map g = 𝟙 _) : (cxD p J).map G = 𝟙 _ := by
  obtain ⟨t, k, e⟩ : Null u X Y 0 fun i y => f i (g.fn i y - y) :=
    (null_of_complexToDerived_map_eq ⟨_, _, _, hX⟩ (h.trans ((cxD p I).map_id X).symm)).comp (n := 0) hf
  obtain ⟨T, k, e'⟩ := extend_nat hf hX hY k
  refine (complexToDerived_map_eq_of_null (f := G) (g := 𝟙 Y) ⟨T, k, fun j y => sub_eq_zero.1 ?_⟩).trans ((cxD p J).map_id Y)
  exact gen_ext' hY (fun j y => G.fn j y - y - (d (T j y) + T j (d y))) (fun _ _ _ => by simp only [nat_add k, map_add, fn_add]; abel)
    (by simp [nat_map k, nat_map G.2.1, Cx.d_map]) (fun b => by simp only [c, hf.comm, e', ← e, hf.map_sub, sub_self]) j y

end SphericalLifts

variable [Fact p.Prime]

theorem SphericalLifts.kan_transfer {X' : Cx p I} {Y' : Cx p J} (a : GammaLift X) {a' : GammaLift X'} {b' : GammaLift Y'} {f'} {B' : Type} {o' : B' → I} {x'}
    (hf : IsMap u X Y 0 f) (hX : X.IsBasis o x) (hY : Y.IsBasis (fun b => u.obj (o b)) fun b => f _ (x b))
    (s : GSph a' (b'.comap u) 0 f') (hX' : X'.IsBasis o' x') (hY' : Y'.IsBasis (fun b => u.obj (o' b)) fun b => f' _ (x' b))
    (ε : a'.sp ⟶ a.sp) (w : stableHomologyEquivalences p I ε) : ∃ b : GammaLift Y, GSph a (b.comap u) 0 f := by
  rw [stableHomologyEquivalences_iff_isIso_derivedChains] at w
  have hf' := isMap_comap.1 s.isMap
  let θ := a.iso ≪≫ (asIso ((chD (ZMod p) I).map ε)).symm ≪≫ a'.iso.symm
  obtain ⟨q, eq⟩ := complexToDerived_map_surjective ⟨_, _, _, hX⟩ θ.hom
  obtain ⟨r, er⟩ := complexToDerived_map_surjective ⟨_, _, _, hX'⟩ θ.inv
  have sq : GSph a a' 0 q.fn := (gammaSpherical_iff_spherical q).2 (by simpa [eq, θ] using spherical_inv (spherical_derivedChains_map (p := p) ε))
  obtain ⟨Q, hQ⟩ := extend_map (Z := Y') (g := fun i y => f' i (q.fn i y)) hf hX hY (q.2.comp (n := 0) hf' :)
  obtain ⟨R, hR⟩ := extend_map (Z := Y) (g := fun i y => f i (r.fn i y)) hf' hX' hY' (r.2.comp (n := 0) hf :)
  have h₁ := extend_htpy hf hX hY (Q ≫ R) (q ≫ r) (fun i y => (congrArg (R.fn _) (hQ i y)).trans (hR i _)) (by simp [eq, er])
  have h₂ := extend_htpy hf' hX' hY' (R ≫ Q) (r ≫ q) (fun i y => (congrArg (Q.fn _) (hR i y)).trans (hQ i _)) (by simp [eq, er])
  rw [Functor.map_comp] at h₁ h₂
  have qis := (isIso_complexToDerived_map_iff Q).1 ⟨_, h₁, h₂⟩
  obtain ⟨b, h⟩ := GSph.exists_source b' Q.2 qis
  exact ⟨b, .cancel_target (isMap_comap.2 hf) (h.comap u) (fun _ => qis _) ((sq.comp s).congr fun i y => (hQ i y).symm)⟩

theorem GSph.exists_kan (a : GammaLift X) (hf : IsMap u X Y 0 f) (hX : X.IsBasis o x) (hY : Y.IsBasis (fun b => u.obj (o b)) fun b => f _ (x b)) :
    ∃ b : GammaLift Y, GSph a (b.comap u) 0 f :=
  let ⟨A, C, ε, η, _, _, _, w, h, k⟩ := exists_barKan p u a.sp
  SphericalLifts.kan_transfer (a' := .self p A) (b' := .self p C) a hf hX hY (GSph.strict η) h k ε w

def GammaLift.setoid (X : Cx p I) : Setoid (GammaLift X) :=
  ⟨fun a b => GSph a b 0 fun _ x => x, GSph.id, fun {a _} h => .cancel_source h (IsDiagramQuasiIso.id X).2 (.id X) (.id a), fun h k => (h.comp k :)⟩

def GammaLiftClass (X : Cx p I) : Type 1 := _root_.Quotient (GammaLift.setoid X)

def GammaLift.cls (a : GammaLift X) : GammaLiftClass X := Quot.mk _ a

variable (u) in
def LiftClassSpherical (a : GammaLiftClass X) (b : GammaLiftClass Y) (e : ℤ) (f : ∀ i, X.M i → Y.M (u.obj i)) : Prop :=
  Quotient.liftOn₂ (s₁ := GammaLift.setoid X) (s₂ := GammaLift.setoid Y) a b (fun a b => GSph a (b.comap u) e f) fun _ _ _ _ h k => by
    have t {a a' : GammaLift X} {b b' : GammaLift Y} (h : GSph a' a 0 fun _ x => x) (k : GSph b b' 0 fun _ x => x) (s : GSph a (b.comap u) e f) :
        GSph a' (b'.comap u) e f := by
      have := (h.comp s).comp (k.comap u)
      rwa [add_zero, zero_add] at this
    exact propext ⟨t ((GammaLift.setoid X).symm h) k, t h ((GammaLift.setoid Y).symm k)⟩

variable (t : ∀ {J : Type} [SmallCategory J] {X Y Z : Cx p J}, X.Tens Y Z → GammaLiftClass X → GammaLiftClass Y → GammaLiftClass Z)
  (w : ∀ {J : Type} [SmallCategory J] {X : Cx p J}, X.Means → GammaLiftClass X)

abbrev dataOf : StableData p := ⟨GammaLiftClass, fun u _ _ => LiftClassSpherical u, t, w⟩

variable (I J) in
theorem catLaws (K : Type) [SmallCategory K] : @CatLaws p (dataOf @t @w) I J K _ _ _ :=
  letI := dataOf @t @w
  { isMap := by rintro u X Y ⟨a⟩ ⟨b⟩ e f h; exact isMap_comap.1 (GSph.isMap h)
    id := by rintro X ⟨a⟩; exact GSph.id a
    ext := by rintro X ⟨a⟩ ⟨b⟩ h; exact Quot.sound h
    comp := by rintro u v X Y Z ⟨a⟩ ⟨b⟩ ⟨c⟩ e e' f g h k; exact (GSph.comp h (GSph.comap k u) :)
    add := by rintro u X Y ⟨a⟩ ⟨b⟩ e f g h k; exact GSph.add h k
    null := by rintro u X Y ⟨a⟩ ⟨b⟩ e f h; exact GSph.null a _ (null_comap.2 h)
    whisker := by
      rintro u v X Y ⟨a⟩ ⟨b⟩ e f α h
      have := GSph.comp h (.whisker b α)
      rwa [add_zero] at this
    exists_source := by
      rintro u X Y ⟨b⟩ e f h q
      obtain ⟨a, k⟩ := GSph.exists_source (b.comap u) (isMap_comap.2 h) q
      exact ⟨a.cls, k⟩
    exists_target := by
      rintro X Y ⟨a⟩ e f h q
      obtain ⟨b, k⟩ := GSph.exists_target a h q
      exact ⟨b.cls, k⟩
    cancel_target := by
      rintro u v X Y Z ⟨a⟩ ⟨b⟩ ⟨c⟩ e e' f g m h q k
      exact GSph.cancel_target (isMap_comap.2 m) (GSph.comap h u) (fun _ => q _) k
    cancel_source := by rintro u X Y Z ⟨a⟩ ⟨b⟩ ⟨c⟩ e e' f g h q m k; exact GSph.cancel_source h q (isMap_comap.2 m) k }

end ArtinAllFields.GammaSpaceModel
