import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctors.FunctorsWithLetters
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace PatchedFunctors
open CategoryTheory Limits ArtinAllFields.CyclicPatchedModules Sh
variable {p : ℕ} {I ι A : Type} [CommRing A] {𝒞 𝒟 : I → Type 1} [∀ i, Category.{0} (𝒞 i)] [∀ i, Preadditive (𝒞 i)] [∀ i, Category.{0} (𝒟 i)] [∀ i, Preadditive (𝒟 i)]

scoped instance instPreadditiveForall_artinConjecture : Preadditive (∀ i, 𝒞 i) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ _ _ _ := funext fun _ => Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := funext fun _ => Preadditive.comp_add ..

scoped instance instAdditiveForallPi (Φ : ∀ i, 𝒞 i ⥤ 𝒟 i) [∀ i, (Φ i).Additive] : (Functor.pi Φ).Additive := ⟨funext fun i => (Φ i).map_add⟩

def piCochainComplex₃ : (∀ i, CochainComplex (𝒞 i) ℤ) ⥤ CochainComplex (∀ i, 𝒞 i) ℤ :=
  ⟨fun Y => ⟨fun n i => (Y i).X n, fun n m i => (Y i).d n m, fun n m h => funext fun i => (Y i).shape n m h, fun n m k _ _ => funext fun i => (Y i).d_comp_d n m k⟩,
    fun f => ⟨fun n i => (f i).f n, fun n m _ => funext fun i => (f i).comm n m⟩, fun _ => rfl, fun _ _ => rfl⟩
instance : (piCochainComplex₃ (𝒞 := 𝒞)).Additive := ⟨rfl⟩

theorem isZero_pi {V : ∀ i, 𝒞 i} (h : ∀ i, IsZero (V i)) : IsZero V := (IsZero.iff_id_eq_zero _).2 (funext fun i => (h i).eq_of_src _ _)

theorem sq_pi {ℰ : Type*} [Category ℰ] (Φ : (∀ i, 𝒞 i) ⥤ ℰ) {W X Y Z : ∀ i, 𝒞 i} {a : ∀ i, W i ⟶ X i} {b : ∀ i, X i ⟶ Z i} {c : ∀ i, W i ⟶ Y i} {d : ∀ i, Y i ⟶ Z i}
    (h : ∀ i, a i ≫ b i = c i ≫ d i) : Φ.map (X := W) (Y := X) a ≫ Φ.map (Y := Z) b = Φ.map (X := W) (Y := Y) c ≫ Φ.map d := (CommSq.map Φ ⟨funext h⟩).w

theorem exists_totalComplex_projections {ℰ : Type*} [Category ℰ] [Preadditive ℰ] (Φ : ℰ ⥤ CyclicPatchedModules.Cx A) [Φ.Additive] {V b} (w : Within b V) (n) : ∃ pr : ∀ a, _ ⟶ (Φ.obj (V.X a)).X (n - a),
    (∀ a, totOf Φ V a (n - a) n ≫ pr a = 𝟙 _) ∧ (∀ a, ∀ a' ≠ a, totOf Φ V a (n - a) n ≫ pr a' = 0) ∧ ∑ a ∈ Finset.Icc (-b : ℤ) b, pr a ≫ totOf Φ V a _ n = 𝟙 _ := by
  obtain ⟨pr, o, z⟩ : ∃ pr : ∀ a, ((tot Φ).obj V).X n ⟶ (Φ.obj (V.X a)).X (n - a), (∀ a, totOf Φ V a (n - a) n ≫ pr a = 𝟙 _) ∧ ∀ a, ∀ a' ≠ a, totOf Φ V a (n - a) n ≫ pr a' = 0 :=
    ⟨fun a => totDesc Φ n fun a' c => if h : a = a' ∧ c = n - a then eqToHom (by rw [h.2, h.1]) else 0, by simp +contextual [totOf_desc]⟩
  refine ⟨pr, o, z, tot_ext fun a c e => ?_⟩
  obtain rfl : c = n - a := by omega
  rw [Preadditive.comp_sum, Finset.sum_eq_single a (fun a' _ h => by simp [reassoc_of% z a a' h]) fun h => (Tot.isZero_obj (w a (by simp at h; omega))).eq_of_src _ _]
  simp [reassoc_of% o a]

variable {R : I → Type} [∀ i, CommRing (R i)] (𝓕 : (∀ i, ModuleCat.{0} (R i)) ⥤ ModuleCat.{0} A) [𝓕.Additive]

abbrev pat : (∀ i, CyclicPatchedModules.Cx (R i)) ⥤ CyclicPatchedModules.Cx A := piCochainComplex₃ ⋙ onComplexes 𝓕

section
variable (Φ : ∀ i, 𝒞 i ⥤ CyclicPatchedModules.Cx (R i)) [∀ i, (Φ i).Additive] {Ψ : ∀ i, 𝒞 i ⥤ CyclicPatchedModules.Cx (R i)} [∀ i, (Ψ i).Additive] (π : ∀ i, CochainComplex (𝒞 i) ℤ)

def piOf (a b n : ℤ) : (piCochainComplex₃.obj fun i => (Φ i).obj ((π i).X a)).X b ⟶ (piCochainComplex₃.obj fun i => (tot (Φ i)).obj (π i)).X n := fun i => totOf (Φ i) (π i) a b n

def toPatched (a b n : ℤ) : ((Functor.pi Φ ⋙ pat 𝓕).obj ((piCochainComplex₃.obj π).X a)).X b ⟶ ((pat 𝓕).obj fun i => (tot (Φ i)).obj (π i)).X n := 𝓕.map (piOf Φ π a b n)

def totPatchComparison : (tot (Functor.pi Φ ⋙ pat 𝓕)).obj (piCochainComplex₃.obj π) ⟶ (pat 𝓕).obj fun i => (tot (Φ i)).obj (π i) where
  f n := totDesc _ n fun a b => toPatched 𝓕 Φ π a b n
  comm' n m (e : _ = _) := tot_ext fun a b h => by
    rw [totOf_desc_assoc h, totOf_d_assoc h rfl rfl e, Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, Category.assoc, totOf_desc (by omega), totOf_desc (by omega)]
    have : piOf Φ π a b n ≫ HomologicalComplex.d _ n m = (piCochainComplex₃.map fun i => (Φ i).map ((π i).d a (a + 1))).f b ≫ piOf Φ π _ b m +
      a.negOnePow.val • HomologicalComplex.d _ b (b + 1) ≫ piOf Φ π a _ m := funext fun _ => totOf_d h rfl rfl e
    have := congrArg 𝓕.map this
    simp only [𝓕.map_comp, 𝓕.map_add, 𝓕.map_zsmul] at this
    exact this

@[reassoc] theorem totOf_totPatchComparison {a b n} (h : a + b = n) : totOf _ _ a b n ≫ (totPatchComparison 𝓕 Φ π).f n = toPatched 𝓕 Φ π a b n := totOf_desc h _

theorem totPatchComparison_nat (T : ∀ i, Φ i ⟶ Ψ i) : (totMap (Functor.whiskerRight (NatTrans.pi T) (pat 𝓕))).app _ ≫ totPatchComparison 𝓕 Ψ π =
    totPatchComparison 𝓕 Φ π ≫ (pat 𝓕).map fun i => (totMap (T i)).app (π i) := HomologicalComplex.hom_ext _ _ fun n => tot_ext fun a b h => by
  simp only [HomologicalComplex.comp_f, totOf_totMap_assoc, totOf_totPatchComparison _ _ _ h, totOf_totPatchComparison_assoc _ _ _ h]
  exact sq_pi 𝓕 fun i => (totOf_totMap (T i)).symm

theorem isIso_totPatchComparison {b} (w : ∀ i, Within b (π i)) : IsIso (totPatchComparison 𝓕 Φ π) := by
  suffices ∀ n, IsIso ((totPatchComparison 𝓕 Φ π).f n) from HomologicalComplex.Hom.isIso_of_components _
  intro n
  obtain ⟨pr, o, z, s⟩ : ∃ pr : ∀ a, _ ⟶ _, (∀ a, toPatched 𝓕 Φ π a (n - a) n ≫ pr a = 𝟙 _) ∧ (∀ a, ∀ a' ≠ a, toPatched 𝓕 Φ π a (n - a) n ≫ pr a' = 0) ∧
      ∑ a ∈ Finset.Icc (-b : ℤ) b, pr a ≫ toPatched 𝓕 Φ π a _ n = 𝟙 _ := by
    obtain ⟨pr, o, z, s⟩ : ∃ pr : ∀ a, _ ⟶ _, (∀ a, piOf Φ π a (n - a) n ≫ pr a = 𝟙 _) ∧ (∀ a, ∀ a' ≠ a, piOf Φ π a (n - a) n ≫ pr a' = 0) ∧
        ∑ a ∈ Finset.Icc (-b : ℤ) b, pr a ≫ piOf Φ π a _ n = 𝟙 _ := by
      choose pr o z s using fun i => exists_totalComplex_projections (Φ i) (w i) n
      exact ⟨fun a i => pr i a, fun a => funext (o · a), fun a c h => funext (z · a c h), funext fun i => (Finset.sum_apply i _ _).trans (s i)⟩
    have s := congrArg 𝓕.map s
    simp only [𝓕.map_sum, 𝓕.map_comp, 𝓕.map_id] at s
    exact ⟨fun a => 𝓕.map (pr a), fun a => (𝓕.map_comp ..).symm.trans ((congrArg _ (o a)).trans (𝓕.map_id _)),
      fun a c h => (𝓕.map_comp ..).symm.trans ((congrArg _ (z a c h)).trans (𝓕.map_zero ..)), s⟩
  refine ⟨∑ a ∈ Finset.Icc (-b : ℤ) b, pr a ≫ totOf _ _ a _ n, tot_ext fun a c e => ?_, by simp only [Preadditive.sum_comp, Category.assoc, totOf_totPatchComparison _ _ _ (add_sub_cancel ..), s]⟩
  obtain rfl : c = n - a := by omega
  rw [totOf_totPatchComparison_assoc _ _ _ e, Preadditive.comp_sum, Finset.sum_eq_single a, reassoc_of% o a, Category.comp_id]
  exacts [fun a' _ h => by rw [reassoc_of% z a a' h, Limits.zero_comp],
    fun h => (Tot.isZero_obj (Φ := Functor.pi Φ ⋙ pat 𝓕) (V := piCochainComplex₃.obj π) (isZero_pi fun i => w i a (by simp at h; omega))).eq_of_src _ _]
end

theorem isSplit_pat_map {X Y Z : ∀ i, CyclicPatchedModules.Cx (R i)} {f : X ⟶ Y} {g : Y ⟶ Z} (h : ∀ i, IsSplit (f i) (g i)) : IsSplit ((pat 𝓕).map f) ((pat 𝓕).map g) := by
  refine ⟨by rw [← Functor.map_comp, show f ≫ g = 0 from funext fun i => (h i).1, Functor.map_zero], fun n => ?_⟩
  obtain ⟨r, s, a⟩ : ∃ r s, (piCochainComplex₃.map f).f n ≫ r = 𝟙 _ ∧ s ≫ (piCochainComplex₃.map g).f n = 𝟙 _ ∧ r ≫ (piCochainComplex₃.map f).f n + (piCochainComplex₃.map g).f n ≫ s = 𝟙 _ := by
    choose r s a b c using fun i => (h i).2 n
    exact ⟨r, s, funext a, funext b, funext c⟩
  have a := a.imp (congrArg 𝓕.map) (And.imp (congrArg 𝓕.map) (congrArg 𝓕.map))
  simp only [𝓕.map_comp, 𝓕.map_add, 𝓕.map_id] at a
  exact ⟨_, _, a⟩

abbrev Fn.pi (Y : ∀ i, Fn ι (R i) (𝒞 i)) : Fn ι A (∀ i, 𝒞 i) := ⟨Functor.pi (fun i => (Y i).Φ) ⋙ pat 𝓕, fun ν => Functor.whiskerRight (NatTrans.pi fun i => (Y i).op ν) _,
  fun V n h => 𝓕.map_isZero (isZero_pi fun i => (Y i).above (V i) n h)⟩

abbrev Pre.pi (Y : ∀ i, Pre ι (R i) (𝒞 i)) : Pre ι A (∀ i, 𝒞 i) := ⟨.pi 𝓕 fun i => (Y i).E, .pi 𝓕 fun i => (Y i).B, .pi 𝓕 fun i => (Y i).W, .pi 𝓕 fun i => (Y i).X,
  Functor.whiskerRight (NatTrans.pi fun i => (Y i).incl) _, Functor.whiskerRight (NatTrans.pi fun i => (Y i).proj) _,
  fun ν => NatTrans.ext (funext fun V => sq_pi (pat 𝓕) fun i => ((Y i).op (V i) ν).incl), fun ν => NatTrans.ext (funext fun V => sq_pi (pat 𝓕) fun i => ((Y i).op (V i) ν).proj)⟩

theorem Pre.Res.pi {Y : ∀ i, Pre ι (R i) (𝒞 i)} {P : ∀ i, ModuleCat.{0} (R i) → Prop} {𝔅 : ∀ i, Set (𝒞 i)} {π : ∀ i, ℤ → 𝒞 i} (h : ∀ i, (Y i).Res p (P i) (𝔅 i) (π i))
    (Q : ModuleCat.{0} A → Prop) (k : ∀ (M N : ∀ i, ModuleCat (R i)) (f : M ⟶ N), (∀ i, P i (M i) ∧ Quo p (f i).hom) → Q (𝓕.obj M) ∧ Quo p (𝓕.map f).hom) :
    (Pre.pi 𝓕 Y).Res p Q {V | ∀ i, V i ∈ 𝔅 i} fun n i => π i n := by
  have red {V V' : ∀ i, 𝒞 i} (h : ∀ i, (Y i).Red p (P i) (V i) (V' i)) : (Pre.pi 𝓕 Y).Red p Q V V' := by
    choose s f a b c d using h
    exact ⟨isSplit_pat_map 𝓕 s, f, fun n => k _ _ _ (a · n), fun n => k _ _ _ (b · n), fun n => k _ _ _ (c · n), fun n => k _ _ _ (d · n)⟩
  choose 𝒬 a b using h
  refine ⟨{V | ∀ i, V i ∈ 𝒬 i}, fun n => ?_, fun V m => ?_⟩
  · choose V m r using (a · n)
    exact ⟨V, m, red r⟩
  choose s V₂ m₂ V₁ m₁ f g e V₀ m₀ r using fun i => b i _ (m i)
  choose e₁ e₂ e₃ e₄ using e
  exact ⟨isSplit_pat_map 𝓕 s, V₂, m₂, V₁, m₁, f, g, ⟨isSplit_pat_map 𝓕 e₁, isSplit_pat_map 𝓕 e₂, isSplit_pat_map 𝓕 e₃, isSplit_pat_map 𝓕 e₄⟩, V₀, m₀, red r⟩

end PatchedFunctors

end ArtinAllFields.EF.BlockStep₂
