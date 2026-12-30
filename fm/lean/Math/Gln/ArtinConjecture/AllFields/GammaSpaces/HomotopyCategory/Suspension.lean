import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.SuspensionFormal
import Gln.ArtinConjecture.AllFields.GammaSpaces.HomotopyCategory.Fractions
import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.SpecialGroups
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Basic
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.DegreeBockstein
open CategoryTheory Limits Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.HoSusp
set_option backward.isDefEq.respectTransparency false
open Dual.DegreeExistence MonoidalCategory Simplicial
variable {p : ℕ} [Fact p.Prime] {I : Type} [SmallCategory I] {A B : I ⥤ GSp}

omit [Fact p.Prime] in
theorem isIso_iff (f : A ⟶ B) : IsIso ((toHo p I).map f) ↔ stableHomologyEquivalences p I f :=
  ⟨fun _ => (isIso_complexToDerived_iff _ _ _).1 ((NatIso.isIso_map_iff (homotopyChainsFac p I) f).1 ((homotopyChains p I).map_isIso ((toHo p I).map f))), (stableHomologyEquivalences p I).Q_inverts f⟩

omit [Fact p.Prime] in
theorem stableHomologyEquivalences_iff_eqv_homology (f : A ⟶ B) : stableHomologyEquivalences p I f ↔ Eqv (H (ZMod p)) f := forall_congr' fun _ => isEqv_iff_isIso _ _

theorem div_of_eqv {X Z : GSp} (z : IsZero ((H ℤ 0).obj X)) {s : X ⟶ Z} (e : IsEqv (ZMod p) s) : Div p ((H ℤ 0).obj Z) := by
  have z := ModuleCat.subsingleton_of_isZero z
  have := (isEqv_iff_isIso _ _).1 e
  have s1 := ((bockstein_sequence p X).2 0).2.2 fun _ _ => z.elim _ _
  have s2 := ((bockstein_sequence p Z).2 0).2.1 fun w => by
    obtain ⟨w, rfl⟩ := (bij ((H (ZMod p) _).map s)).2 w
    obtain ⟨w, rfl⟩ := s1 w
    exact ⟨_, red_map p _ s w⟩
  refine ⟨fun x y h => sub_eq_zero.1 (s2 _ (by rw [smul_sub]; exact sub_eq_zero.2 h)), fun x => ((bockstein_sequence p Z).2 0).1 x ?_⟩
  obtain ⟨w, hw⟩ := (bij ((H (ZMod p) _).map s)).2 (Dual.DegreeExistence.red p 0 Z x)
  obtain ⟨w, rfl⟩ := (bockstein_sequence p X).1 w
  rw [← hw, z.elim w 0, map_zero, map_zero]

def arrows {𝒞 : Type*} [Category* 𝒞] {A B : I ⥤ 𝒞} (f : A ⟶ B) : I ⥤ Arrow 𝒞 where
  obj i := .mk (f.app i)
  map a := Arrow.homMk' (A.map a) (B.map a) (f.naturality a)

theorem exists_cone (f : A ⟶ B) : ∃ (C : _) (g : B ⟶ C), ∀ (R : Type) [CommRing R], HasNaturalLongExactSequence (H R) f g := by
  obtain ⟨Z, f, j, r, _, rfl, w, hr⟩ := exists_cylinder f
  have : Mono f := coprod.inl_desc f j ▸ mono_comp coprod.inl (coprod.desc f j)
  let π : Z ⟶ arrows f ⋙ collapse := ⟨fun i => collapse.π (f.app i), fun _ _ a => (collapse.π_map _ ((arrows f).map a)).symm⟩
  exact ⟨_, j ≫ π, fun R _ => HasNaturalLongExactSequence.middle (g := π) ⟨fun n i => collapse.δ R (f.app i) n,
    fun n i j a => collapse.δ_naturality R (f.app i) (g := f.app j) ((arrows f).map a) n, fun n i => collapse.stable_homology_long_exact_sequence R (f.app i) n⟩ w
    fun i => (isEqv_iff_isIso _ _).1 ((hr i).of_algebra ℤ R)⟩

open CartesianMonoidalCategory in
theorem exists_mul (G : SimplicialGammaGroup) : ∃ (e : 𝟙_ _ ⟶ ofGrp.obj G) (μ : ofGrp.obj G ⊗ ofGrp.obj G ⟶ ofGrp.obj G),
    lift (𝟙 _) (toUnit _ ≫ e) ≫ μ = 𝟙 _ ∧ lift (toUnit _ ≫ e) (𝟙 _) ≫ μ = 𝟙 _ :=
  ⟨{ app n := ⟨fun K => ↾fun _ => (1 : (G.obj n).obj K), fun _ _ f => ConcreteCategory.hom_ext _ _ fun _ => ((G.obj n).map f).hom.map_one.symm⟩
     naturality _ _ θ := GammaSet₂.hom_ext fun K _ => ((G.map θ).app K).hom.map_one.symm },
   { app n := ⟨fun K => ↾fun x => Mul.mul (α := (G.obj n).obj K) x.1 x.2,
       fun _ _ f => ConcreteCategory.hom_ext _ _ fun x => (((G.obj n).map f).hom.map_mul x.1 x.2).symm⟩
     naturality _ _ θ := GammaSet₂.hom_ext fun K x => (((G.map θ).app K).hom.map_mul x.1 x.2).symm },
   GSp.hom_ext fun n K => mul_one (M := (G.obj n).obj K), GSp.hom_ext fun n K => one_mul (M := (G.obj n).obj K)⟩

theorem exists_desuspension_of_divisible (h : ∀ i, Div p ((H ℤ 0).obj (A.obj i))) :
    ∃ Y : I ⥤ GSp, Nonempty ((toHo p I).obj (Y ⋙ susp 1) ≅ (toHo p I).obj A) := by
  obtain ⟨Q, Ω, q, ε, _, L⟩ := exists_loop
  exact ⟨A ⋙ Ω, ⟨Localization.isoOfHom _ (stableHomologyEquivalences p I) (Functor.whiskerLeft A ε) (fun i => (L _).2.2.2 p (h i)) ≪≫
    (Localization.isoOfHom _ (stableHomologyEquivalences p I) (Functor.whiskerLeft A q) fun i => (L _).1.of_algebra ℤ _).symm⟩⟩

theorem exists_desusp (h : ∀ i, IsZero ((H (ZMod p) 0).obj (A.obj i))) :
    ∃ Y : I ⥤ GSp, Nonempty ((toHo p I).obj (Y ⋙ susp 1) ≅ (toHo p I).obj A) := by
  obtain ⟨T, o, w, onto⟩ : ∃ (T : Type) (o : T → I) (w : freeOn sphere o ⟶ A), ∀ i (z : sphere ⟶ _), ∃ y, y ≫ w.app i = z :=
    ⟨Σ i, ((A.obj i) _⦋0⦌).obj .one, Sigma.fst, freeDesc fun t => vert t.2, fun i z =>
      (freeDesc_onto (A := A) (o := Sigma.fst) (fun t : Σ i, ((A.obj i) _⦋0⦌).obj .one => vert t.2) ⟨i, pt z⟩).imp fun _ e => e.trans (vert_pt z)⟩
  obtain ⟨C, g, l⟩ := exists_cone w
  have zC (i) := (exists_one ℤ).elim fun _ hu => (l ℤ).isZero (fun Z => (hu Z).1) i (onto i)
  obtain ⟨u, gen⟩ : ∃ u : (H (ZMod p) 0).obj sphere, Gen _ u := (exists_one _).imp fun _ hu Z => (hu Z).1
  obtain ⟨Y, e, rep⟩ : ∃ (Y : I ⥤ GSp) (_ : (toHo p I).obj (Y ⋙ susp 1) ≅ (toHo p I).obj C), ∀ i, ∃ G, Y.obj i = ofGrp.obj G ∧ Reduced (ofGrp.obj G) := by
    obtain ⟨Y, ⟨e⟩⟩ := exists_desuspension_of_divisible (A := C) fun i => div_of_eqv (zC i) ((stableHomologyEquivalences p I).id_mem C i)
    obtain ⟨Q, η, hQ⟩ := exists_fibrant
    exact ⟨Y ⋙ Q ⋙ ofGrp, (Localization.isoOfHom _ (stableHomologyEquivalences p I) (Functor.whiskerRight (Functor.whiskerLeft Y η) (susp 1))
      fun i => (isEqv_susp_iff _ 1 _).2 ((hQ _).2.of_algebra ℤ _)).symm ≪≫ e, fun i => ⟨_, rfl, (hQ _).1.reduced⟩⟩
  obtain ⟨C', f, t, -, ht, ef⟩ := exists_roof e.hom
  have := (isIso_iff t).2 ht
  obtain ⟨b, hb⟩ := exists_circles (h := H (ZMod p)) (gen.span (acyclic_point _ 0) (CartesianMonoidalCategory.toUnit _) base fun x => by
      rcases hx : pt x with _ | _
      · exact .inl (LeftInverse.injective vert_pt hx)
      · exact .inr (LeftInverse.injective vert_pt hx))
    (isZero_sphere _) (HSuspIso _ 1) (isZero_H_susp _ one_pos) ((l _).right ((stableHomologyEquivalences_iff_eqv_homology t).1 ht)) h (Y := Y) (fun i => by
      obtain ⟨G, e, red⟩ := rep i
      obtain ⟨one, μ, l, r⟩ := exists_mul G
      rw [e]
      exact exists_rep gen ZMod.natCast_zmod_surjective (acyclic_point _ 0) one μ l r ((isEqv_iff_isIso _ _).1 (isEqv_sum_prod _ red red one one) 0))
    ((stableHomologyEquivalences_iff_eqv_homology f).1 ((isIso_iff f).1 (ef ▸ inferInstance)))
  obtain ⟨C'', c, l'⟩ := exists_cone b
  obtain ⟨Z, ⟨e⟩⟩ := exists_desuspension_of_divisible (A := C'') fun i => (div_of_eqv (zC i) (ht i)).of_iso ((l' ℤ).isIso i (isZero_H_susp ℤ one_pos _))
  exact ⟨Z, ⟨e ≪≫ (Localization.isoOfHom _ (stableHomologyEquivalences p I) _ ((stableHomologyEquivalences_iff_eqv_homology _).2 (hb _ c (l' _)))).symm⟩⟩

theorem full_faithful {F : HomotopyCategoryOfSpectra p I ⥤ HomotopyCategoryOfSpectra p I} (e : toHo p I ⋙ F ≅ each I (susp 1) ⋙ toHo p I) : F.Full ∧ F.Faithful := by
  have := Localization.essSurj (toHo p I) (stableHomologyEquivalences p I)
  have loop := exists_loop
  have refl := @isEqv_susp_iff (ZMod p) _ 1
  have zero := isZero_H_susp ℤ Nat.one_pos
  generalize susp 1 = S at *
  obtain ⟨Q, Ω, q, ε, η, L⟩ := loop
  let adj {X Z : I ⥤ GSp} (f : (each I S).obj X ⟶ Z) : X ⟶ (each I Ω).obj Z := Functor.whiskerLeft X η ≫ Functor.whiskerRight f Ω
  let ε' (Z : I ⥤ GSp) : (each I S).obj ((each I Ω).obj Z) ⟶ Z ⋙ Q := Functor.whiskerLeft Z ε
  let q' (Z : I ⥤ GSp) : Z ⟶ Z ⋙ Q := Functor.whiskerLeft Z q
  have hq (Z) : stableHomologyEquivalences p I (q' Z) := fun i => (L _).1.of_algebra ℤ _
  have tri {X Z} (f : (each I S).obj X ⟶ Z) : (each I S).map (adj f) ≫ ε' Z = f ≫ q' Z := NatTrans.ext (funext fun i =>
    (S.map_comp_assoc (η.app (X.obj i)) (Ω.map (f.app i)) (ε.app _)).trans <| (_ ≫= ε.naturality (f.app i)).trans <|
      (Category.assoc _ _ _).symm.trans <| ((L (X.obj i)).2.2.1 =≫ _).trans (q.naturality (f.app i)).symm)
  have iso {X Z} (s : (each I S).obj X ⟶ Z) (hs : IsIso ((toHo p I).map s)) : IsIso ((toHo p I).map (adj s)) := by
    rw [isIso_iff] at hs ⊢
    exact fun i => (refl _).1 ((stableHomologyEquivalences p I).of_postcomp (W' := stableHomologyEquivalences p I) ((each I S).map (adj s)) (ε' Z) (fun i => (L _).2.2.2 p (div_of_eqv (zero _) (hs i)))
      (tri s ▸ (stableHomologyEquivalences p I).comp_mem _ _ hs (hq Z)) i)
  have roof {X Y} (φ : (toHo p I).obj X ⟶ (toHo p I).obj Y) :
      ∃ (Z : _) (f : X ⟶ Z) (s : Y ⟶ Z), IsIso ((toHo p I).map s) ∧ φ ≫ (toHo p I).map s = (toHo p I).map f :=
    let ⟨Z, f, s, _, w, e⟩ := exists_roof φ; ⟨Z, f, s, (isIso_iff s).2 w, e⟩
  refine ⟨full e roof adj iso fun Z => ?_, faithful e roof adj iso (fun f g => NatTrans.ext (funext fun i => ?_))
    (fun f g => NatTrans.ext (funext fun i => ?_)) fun f g w => ?_⟩
  · have := (isIso_iff _).2 (hq Z)
    exact ⟨(toHo p I).map (ε' Z) ≫ inv ((toHo p I).map (q' Z)), fun X f => by rw [← Functor.map_comp_assoc, tri, IsIso.comp_inv_eq, Functor.map_comp]⟩
  · exact (_ ≫= Ω.map_comp (S.map (f.app i)) (g.app i)).trans (η.naturality_assoc (f.app i) _).symm
  · exact (η.app _ ≫= Ω.map_comp (f.app i) (g.app i)).trans (Category.assoc _ _ _).symm
  · obtain ⟨C, Z, i, j, r, s, h, -, a, b, hr, hs, -, c⟩ := (toHo_map_eq_iff f g).1 w
    exact ⟨C, Z, i, j, r, s, h, a, b, (isIso_iff _).2 hr, (isIso_iff _).2 hs, c⟩

theorem main : ∃ F : HomotopyCategoryOfSpectra p I ⥤ HomotopyCategoryOfSpectra p I, Nonempty (toHo p I ⋙ F ≅ each I (susp 1) ⋙ toHo p I) ∧ F.Full ∧ F.Faithful ∧
    ∀ X : I ⥤ GSp, (∀ i, IsZero ((H (ZMod p) 0).obj (X.obj i))) → F.essImage ((toHo p I).obj X) := by
  have e := Localization.fac (W := stableHomologyEquivalences p I) (each I (susp 1) ⋙ toHo p I)
    (fun _ _ f w => (isIso_iff ((each I (susp 1)).map f)).2 fun i => (isEqv_susp_iff _ 1 _).2 (w i)) (toHo p I)
  exact ⟨_, ⟨e⟩, (full_faithful e).1, (full_faithful e).2, fun X h => let ⟨Y, ⟨i⟩⟩ := exists_desusp h; ⟨_, ⟨e.app Y ≪≫ i⟩⟩⟩

end ArtinAllFields.GammaSpaceModel.HoSusp
