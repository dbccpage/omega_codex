import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.DiagramsOfComplexes
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [StableData p] [Stable p]
variable {u : I ⥤ J} {v : J ⥤ K} {X X' : Cx p I} {Y Y' : Cx p J} {Z : Cx p K} {a a₁ : Lift X} {a' : Lift X'} {b b₁ : Lift Y} {b' : Lift Y'} {c : Lift Z}
  {e e' n : ℤ} {f f' : ∀ i, X.M i → Y.M (u.obj i)}

theorem sph_id (a : Lift X) : Sph (𝟭 I) a a 0 fun _ x => x := (Stable.cat I I I).id a

theorem Null.sph (h : Null u X Y e f) : Sph u a b e f := (Stable.cat I J J).null a b h

theorem sph_zero : Sph u a b e fun _ _ => 0 := Null.zero.sph

namespace StableData.Sph

theorem isMap (h : Sph u a b e f) : IsMap u X Y e f := (Stable.cat I J J).isMap h

theorem eq (h : Sph (𝟭 I) a a₁ 0 fun _ x => x) : a = a₁ := (Stable.cat I I I).ext h

theorem congr (h : Sph u a b e f) (k : ∀ i x, f i x = f' i x) : Sph u a b e f' := funext₂ k ▸ h

theorem cast (h : Sph u a b e f) (k : e = e' := by omega) : Sph u a b e' f := k ▸ h

theorem comp {g} (h : Sph u a b e f) (k : Sph v b c e' g) (s : e + e' = n := by omega) : Sph (u ⋙ v) a c n fun i x => g _ (f i x) :=
  s ▸ (Stable.cat I J K).comp h k

theorem post {g} (h : Sph u a b e f) (k : Sph (𝟭 J) b b' e' g) (s : e + e' = n := by omega) : Sph u a b' n fun i x => g _ (f i x) := h.comp k s

theorem pre {g} (h : Sph u a b e f) (k : Sph (𝟭 I) a' a e' g) (s : e' + e = n := by omega) : Sph u a' b n fun i x => f i (g i x) := k.comp h s

theorem whisker {w : I ⥤ J} (h : Sph u a b e f) (α : u ⟶ w) : Sph w a b e fun i x => Y.map (α.app i) (f i x) := (Stable.cat I J J).whisker α h

theorem plus (h : Sph u a b e f) (k : Sph u a b e f') : Sph u a b e fun i x => f i x + f' i x := (Stable.cat I J J).add h k

theorem nsmul (h : Sph u a b e f) (r : ℕ) : Sph u a b e fun i x => r • f i x := by
  induction r with
  | zero => exact sph_zero.congr (by simp)
  | succ r k => exact (k.plus h).congr (by simp [succ_nsmul])

theorem smul [NeZero p] (h : Sph u a b e f) (r : ZMod p) : Sph u a b e fun i x => r • f i x :=
  (h.nsmul r.val).congr fun i x => by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

theorem zsmul [NeZero p] (h : Sph u a b e f) (r : ℤ) : Sph u a b e fun i x => r • f i x := (h.smul r).congr fun _ _ => Int.cast_smul_eq_zsmul _ _ _

theorem neg [NeZero p] (h : Sph u a b e f) : Sph u a b e fun i x => -f i x := (h.zsmul (-1)).congr (by simp)

theorem sub [NeZero p] (h : Sph u a b e f) (k : Sph u a b e f') : Sph u a b e fun i x => f i x - f' i x :=
  (h.plus k.neg).congr (by simp [sub_eq_add_neg])

theorem of_null (h : Sph u a b e f) (k : Null u X Y e fun i x => f' i x - f i x) : Sph u a b e f' := (h.plus k.sph).congr (by simp)

theorem cancel_target {g} (h : Sph v b c e' g) (q : ∀ j, IsQuasiIsomorphism (g j)) (m : IsMap u X Y e f) (k : Sph (u ⋙ v) a c n fun i x => g _ (f i x))
    (s : e + e' = n := by omega) : Sph u a b e f := (Stable.cat I J K).cancel_target m h q (s ▸ k)

theorem cancel_source {g} (h : Sph (𝟭 I) a' a e' g) (q : ∀ i, IsQuasiIsomorphism (g i)) (m : IsMap u X Y e f) (k : Sph u a' b n fun i x => f i (g i x))
    (s : e' + e = n := by omega) : Sph u a b e f := (Stable.cat I J J).cancel_source h q m (s ▸ k)

theorem source_eq (h : Sph u a b e f) (k : Sph u a₁ b e f) (q : ∀ i, IsQuasiIsomorphism (f i)) : a = a₁ := (k.cancel_target q (.id X) h).eq

theorem target_eq {g} (h : Sph (𝟭 J) b' b e g) (k : Sph (𝟭 J) b' b₁ e g) (q : ∀ j, IsQuasiIsomorphism (g j)) : b = b₁ := (h.cancel_source q (.id Y) k).eq

end StableData.Sph

namespace StableData.Lift

def source (b : Lift Y) (m : IsMap u X Y e f) (q : ∀ i, IsQuasiIsomorphism (f i)) : Lift X := ((Stable.cat I J J).exists_source b m q).choose

theorem sph_source (b : Lift Y) (m : IsMap u X Y e f) (q : ∀ i, IsQuasiIsomorphism (f i)) : Sph u (b.source m q) b e f :=
  ((Stable.cat I J J).exists_source b m q).choose_spec

def target {g} (a : Lift X) (m : IsMap (𝟭 I) X X' e g) (q : ∀ i, IsQuasiIsomorphism (g i)) : Lift X' := ((Stable.cat I I I).exists_target a m q).choose

theorem sph_target {g} (a : Lift X) (m : IsMap (𝟭 I) X X' e g) (q : ∀ i, IsQuasiIsomorphism (g i)) : Sph (𝟭 I) a (a.target m q) e g :=
  ((Stable.cat I I I).exists_target a m q).choose_spec

def comap (b : Lift Y) (u : I ⥤ J) : Lift (Y.comap u) := b.source (.comap Y u) fun _ => quasiIso_id

theorem sph_comap (b : Lift Y) (u : I ⥤ J) : Sph u (b.comap u) b 0 fun _ x => x := b.sph_source _ _

theorem comap_eq {w : Lift (Y.comap u)} (h : Sph u w b 0 fun _ x => x) : b.comap u = w := (b.sph_comap u).source_eq h fun _ => quasiIso_id

@[simp] theorem comap_id (a : Lift X) : a.comap (𝟭 I) = a := comap_eq (sph_id a)

theorem comap_comp (c : Lift Z) (u : I ⥤ J) (v : J ⥤ K) : c.comap (u ⋙ v) = (c.comap v).comap u :=
  comap_eq (((c.comap v).sph_comap u).comp (c.sph_comap v))

def res (a : Lift X) (R : X.Res) : Lift R.P := a.source R.isMap R.qis

theorem sph_res (a : Lift X) (R : X.Res) : Sph (𝟭 I) (a.res R) a 0 R.ε := a.sph_source _ _

end StableData.Lift

theorem sph_comap_iff : Sph (𝟭 I) a (b.comap u) e f ↔ Sph u a b e f :=
  ⟨fun h => (b.sph_comap u).pre h, fun h => (b.sph_comap u).cancel_target (fun _ => quasiIso_id) (isMap_comap.2 h.isMap) h⟩

theorem StableData.Sph.comap {g} (h : Sph (𝟭 J) b b' e g) (u : I ⥤ J) : Sph (𝟭 I) (b.comap u) (b'.comap u) e fun i => g (u.obj i) :=
  sph_comap_iff.2 ((b.sph_comap u).post h)

end ArtinAllFields.SphereSpectrum
