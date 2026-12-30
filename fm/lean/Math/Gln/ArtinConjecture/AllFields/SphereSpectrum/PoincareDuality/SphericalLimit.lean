import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.Cech
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.ZigzagRigidity
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCochains
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {P Q J Y : Type} [Group P] [Group Q] [MulAction P J] [MulAction P Y] [TopologicalSpace Y]
  [ContinuousConstSMul P Y] {q : P →* Q} {T X : Cx p (SingleObj Q)} {W : Cx p (SimplexObject J (.id P))} {C : Cover P J Y}

theorem exists_aug {X : Cx p (SimplexObject J (.id P))} (β : (simplex p P J).cx.Tens X W) (x : Lift X) :
    ∃ r : ∀ i, W.M i → X.M i, Sph (𝟭 _) (tens β (simplex p P J).lift x) x 0 r ∧ (∀ i, IsQuasiIsomorphism (r i)) ∧
      ∀ i a z, r i (β.mul i a z) = (simplex p P J).ev (C := fun _ => ZMod p) 0 (fun _ _ a => a) i a • z := by
  have s := (Fam.Spherical.of_mean (F := simplex p P J) (X := .const p _ (ZMod p)) aug_isCocycle fun _ _ _ _ => rfl).sph
  rw [one_smul] at s
  obtain ⟨r, sr, e⟩ := β.exists_sph X.oneTens s (sph_id x)
  rw [OrientedSphereDiagram.tens_one] at sr
  exact ⟨r, sr, fun i => β.qis X.oneTens s.isMap (.id X) sr.isMap (e i) (augmentation_quasiIso i) quasiIso_id, e⟩

theorem IsLimit.sph {D : ℕ} {Θ : Sp X →+ List J → Y → ZMod p} (lim : IsLimit q C.Z D Θ) (hΘ : ToCech q Θ) (su : Surjective q) (fr : (simplex p P J).cx.Free)
    {β' : (simplex p P J).cx.Tens (X.comap (SimplexObject.to J _ q)) W} {c : ∀ x, W.M x → (C.dg p).cx.M x} (cur : IsCechCurrying β' c Θ) {x : Lift X} {t : Lift T}
    (sc : Sph (𝟭 _) (tens β' (simplex p P J).lift (x.comap _)) (C.dg p).lift (-D) c) {ε f}
    (se : Sph (𝟭 _) t (MeanDiagram.const p _ (ZMod p)).lift 0 ε) (qe : ∀ i, IsQuasiIsomorphism (ε i)) (m : IsMap (𝟭 _) T X D f) : Sph (𝟭 _) t x D f := by
  wlog fT : T.Free generalizing T
  · exact (t.sph_res T.res).cancel_source (n := D) T.res.qis m
      (this (se.pre (t.sph_res T.res)) (fun i => T.res.isMap.quasiIso_comp_of_isMap₂ se.isMap (T.res.qis i) (qe i)) (T.res.isMap.comp m) T.res.free)
  obtain ⟨S, ⟨β⟩⟩ : ∃ S, Nonempty ((simplex p P J).cx.Tens (T.comap (SimplexObject.to J _ q)) S) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨a, sa, qa, ea⟩ := exists_aug β (t.comap _)
  obtain ⟨r, sr, qr, er⟩ := exists_aug β' (x.comap _)
  have sq {n} {g : Sp T → Sp X} {g' : ∀ i, S.M i → W.M i} (m : IsMap (𝟭 _) T X n fun _ => g) (m' : IsMap (𝟭 _) S W n g')
      (e : ∀ i a t, g' i (β.mul i a t) = β'.mul i a (g t)) (i) : ∀ y, r i (g' i y) = g (a i y) :=
    β.ext' _ _ (fun _ _ => by rw [m'.add, sr.isMap.add]) (fun _ _ => by rw [sa.isMap.add]; exact m.add (SingleObj.star Q) _ _) fun _ _ => by
      rw [e, er, ea]; exact (m.map_smul (SingleObj.star Q) _ _).symm
  refine rigid_zigzag fT (free_tensor β fr fT) (sph_comap_iff.1 sa) sr qr sc (fun n h mh => ?_) (fun n g mg => ?_) ?_ m
  · obtain ⟨g, g', m, m', e, z⟩ := lim.surj β β' hΘ cur fT su sc.isMap mh
    exact ⟨_, g', m, m', sq m m' e, z⟩
  · obtain ⟨g, rfl⟩ : ∃ k : Sp T → Sp X, g = fun _ => k := ⟨g (SingleObj.star Q), rfl⟩
    obtain ⟨g', m', e⟩ := exists_one_tensor β β' mg
    exact ⟨g', m', sq mg m' e, lim.inj β β' hΘ cur fT su mg e⟩
  · have s := se.comap (SimplexObject.to J (.id P) q)
    rw [MeanDiagram.comap_lift] at s
    rw [sub_self]
    exact fun h => sph_of_unit _ (sa.post s) fun i => sa.isMap.quasiIso_comp_of_isMap₂ s.isMap (qa i) (qe _)

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
