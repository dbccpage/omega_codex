import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.SuspensionCounit
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.Products
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.Coefficients
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Steenrod
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Basic
open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Moore
variable (R : Type) [CommRing R]

def GammaGroupHomology (i : ℕ) : SimplicialGammaGroup ⥤ ModuleCat.{0} R := ofGrp ⋙ H R i

lemma nonempty_delta (F : ℕ → GSp ⥤ ModuleCat.{0} R) (δ : ∀ {A B : GSp} (f : A ⟶ B), Mono f → ∀ i, (F (i + 1)).obj (collapse.obj (.mk f)) ⟶ (F i).obj A)
    (les : ∀ {A B : GSp} (f : A ⟶ B) m i, Exact (δ f m i) ((F i).map f) ∧ Exact ((F i).map f) ((F i).map (collapse.π f)) ∧
      Exact ((F (i + 1)).map (collapse.π f)) (δ f m i) ∧ Surjective ((F 0).map (collapse.π f)))
    (nat : ∀ {A B A' B' : GSp} (f : A ⟶ B) (g : A' ⟶ B') m m' (u : Arrow.mk f ⟶ .mk g) i,
      (F (i + 1)).map (collapse.map u) ≫ δ g m' i = δ f m i ≫ (F i).map u.left)
    (iso : ∀ {A B : GSp} (f : A ⟶ B), IsEqv R f → ∀ i, IsIso ((F i).map f)) : Nonempty (Delta fun i => ofGrp ⋙ F i) := by
  have key {A B C : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} (h : IsShortExactGammaGroups f g) : ∃ u : collapse.obj (.mk (ofGrp.map f)) ⟶ ofGrp.obj C,
      collapse.π _ ≫ u = ofGrp.map g ∧ collapse.pt _ ≫ u = one C ∧ ∀ i, IsIso ((F i).map u) :=
    ⟨pushout.desc _ _ h.w, pushout.inl_desc _ _ _, pushout.inr_desc _ _ _, iso _ h.eqv⟩
  choose u h1 h2 h3 using @key
  refine ⟨fun h i => inv ((F (i + 1)).map (u h)) ≫ δ _ (mono_of_inj h.inj) i, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B C f g h i x
    exact ((les _ (mono_of_inj (f := ofGrp.map f) h.inj) i).1 x).trans (ConcreteCategory.bijective_of_isIso (inv ((F (i + 1)).map (u h)))).2.exists
  · intro A B C f g h i x
    refine Iff.trans ?_ ((les _ (mono_of_inj (f := ofGrp.map f) h.inj) i).2.1 x)
    rw [Functor.comp_map, ← h1 h, Functor.map_comp]
    exact (asIso ((F i).map (u h))).toLinearEquiv.map_eq_zero_iff
  · intro A B C f g h i x
    refine ((les _ (mono_of_inj (f := ofGrp.map f) h.inj) i).2.2.1 _).trans (exists_congr fun y => ?_)
    rw [Functor.comp_map, ← h1 h, Functor.map_comp]
    exact (asIso ((F (i + 1)).map (u h))).toLinearEquiv.eq_symm_apply
  · intro A B C f g h
    rw [Functor.comp_map, ← h1 h, Functor.map_comp]
    exact (asIso ((F 0).map (u h))).toLinearEquiv.surjective.comp (les _ (mono_of_inj (f := ofGrp.map f) h.inj) 0).2.2.2
  · intro A B C A' B' C' f g f' g' h h' a b c wf wg i
    let v : Arrow.mk (ofGrp.map f) ⟶ .mk (ofGrp.map f') := Arrow.homMk' (ofGrp.map a) (ofGrp.map b) (congrArg ofGrp.map wf)
    have e : u h ≫ ofGrp.map c = collapse.map v ≫ u h' := (collapse.isPushout _).hom_ext
      (by rw [← Category.assoc, ← Category.assoc, collapse.π_map, h1]
          exact (congrArg ofGrp.map wg).symm.trans (congrArg (ofGrp.map b ≫ ·) (h1 h').symm))
      (by rw [← Category.assoc, ← Category.assoc, collapse.pt_map, h2, h2, one_comp])
    have : (F (i + 1)).map (ofGrp.map c) ≫ inv ((F (i + 1)).map (u h')) ≫ δ _ (mono_of_inj h'.inj) i =
        inv ((F (i + 1)).map (u h)) ≫ δ _ (mono_of_inj h.inj) i ≫ (F i).map (ofGrp.map a) := by
      rw [IsIso.eq_inv_comp, ← Functor.map_comp_assoc, e, Functor.map_comp_assoc, IsIso.hom_inv_id_assoc]
      exact nat _ _ _ _ v i
    exact this

def delta : Delta (GammaGroupHomology R) := (nonempty_delta R (H R) (fun f _ => collapse.δ R f) (fun f _ => collapse.stable_homology_long_exact_sequence R f)
  (fun f _ _ _ u => collapse.δ_naturality R f u) fun f => (isEqv_iff_isIso R f).1).some

lemma GH_nsmul (p : ℕ) (A : Type) [AddCommGroup A] (i) : (GammaGroupHomology (ZMod p) i).map (emMap (nsmulAddMonoidHom (α := A) p)) = 0 := by
  have key (F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod p)) (_ : F.Additive) : F.map (p • 𝟙 (.of ℤ A)) = 0 := by
    rw [F.map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have k2 (F : GSp ⥤ ModuleCat.{0} (ZMod p)) (h : (em ℤ ⋙ disc ⋙ F).Additive) : (ofGrp ⋙ F).map (emMap (nsmulAddMonoidHom (α := A) p)) = 0 := key _ h
  exact k2 _ (Cross.additive_H_em (ZMod p) ℤ i)

lemma bijective_linCounit (V : ModuleCat.{0} ℤ) : Bijective (linCounit ℤ V) := by
  let m (v : FinPt.one →₀ V) := linMk ℤ (X := (em ℤ).obj V) v
  let s : V →+ (lin ℤ).obj ((em ℤ).obj V) := .mk' (fun a => m (.single () a)) fun a b => by
    have : m (push V _ _) = m (push V _ _) + m (push V _ _) := linMk_rel ℤ (X := (em ℤ).obj V) (.single true a + .single false b : FinPt.of Bool →₀ V)
    simpa [push_single (K := .of Bool), FinPt.ind] using this
  let s' : V ⟶ (lin ℤ).obj ((em ℤ).obj V) := ConcreteCategory.ofHom (C := ModuleCat ℤ)
    (@LinearMap.mk ℤ ℤ _ _ (.id _) _ _ _ _ (ModuleCat.isModule _) (ModuleCat.isModule _) s.toAddHom
      fun n x => @map_intCast_smul _ _ _ _ _ _ _ s ℤ ℤ _ _ (ModuleCat.isModule _) (ModuleCat.isModule _) n x)
  have : linCounit ℤ V ≫ s' = 𝟙 _ := lin_hom_ext fun v => (congrArg s (linCounit_mk ℤ V v)).trans (congrArg m (Finsupp.unique_single (α := Unit) v).symm)
  exact bijective_iff_has_inverse.2 ⟨s, ConcreteCategory.congr_hom this, fun a => (linCounit_mk ℤ V _).trans Finsupp.single_eq_same⟩

lemma GH_zero (A : Type) [AddCommGroup A] : Nonempty ((GammaGroupHomology ℤ 0).obj (emG A) ≃+ A) := by
  have := (ConcreteCategory.isIso_iff_bijective _).2 (bijective_linCounit (.of ℤ A))
  have key (F : GSp ⥤ ModuleCat.{0} ℤ) (e : disc ⋙ F ≅ lin ℤ) : (ofGrp ⋙ F).obj (emG A) ≃+ A :=
    ((forget₂ _ Ab).mapIso (e.app _ ≪≫ asIso (linCounit ℤ (.of ℤ A)))).addCommGroupIsoToAddEquiv
  exact ⟨key _ (H0Iso ℤ)⟩

variable {R}
section
variable {T : ℕ → SimplicialGammaGroup ⥤ ModuleCat.{0} R} (D : Delta T) {A B C E F : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} {u : C ⟶ E} {c : E ⟶ F}
include D

lemma Delta.zero (h : IsShortExactGammaGroups f g) (h' : IsShortExactGammaGroups u c) (z : IsZero ((T 0).obj B)) : Nonempty ((T 0).obj E ≃+ (T 0).obj F) :=
  have := (ModuleCat.epi_iff_surjective _).2 (D.surj h)
  ⟨.ofBijective ((T 0).map c).hom ⟨inj_of_exact (D.exact₂ h' 0) ((z.of_epi ((T 0).map g)).eq_of_src _ _), D.surj h'⟩⟩

lemma Delta.isIso (h : IsShortExactGammaGroups u c) (z : ∀ i, IsZero ((T i).obj F)) (i) : IsIso ((T i).map u) := (ConcreteCategory.isIso_iff_bijective _).2
  ⟨inj_of_exact (D.exact₁ h i) ((z _).eq_of_src _ _), surj_of_exact (D.exact₂ h i) ((z _).eq_of_tgt _ _)⟩

lemma Delta.isZero (h : IsShortExactGammaGroups f g) (z : ∀ i, IsZero ((T i).obj B)) (i) (hC : IsZero ((T (i + 1)).obj C)) : IsZero ((T i).obj A) :=
  have := (ModuleCat.epi_iff_surjective _).2 (D.bijective h z i).2
  hC.of_epi (D.δ h i)
end

def Div (p : ℕ) (A : Type) [AddCommGroup A] : Prop := Bijective fun x : A => p • x

lemma Div.equiv {p : ℕ} {A B : Type} [AddCommGroup A] [AddCommGroup B] (h : Div p A) (e : A ≃+ B) : Div p B := by
  simpa [Div, comp_def] using (e.bijective.comp h).comp e.symm.bijective

lemma Div.iso {p : ℕ} {A B : ModuleCat.{0} R} (e : A ≅ B) (h : Div p A) : Div p B := h.equiv e.toLinearEquiv.toAddEquiv

lemma div_zero {A : ModuleCat.{0} R} (h : IsZero A) : Div 0 A :=
  have := ModuleCat.subsingleton_of_isZero h
  bijective_of_subsingleton _

variable {G : SimplicialGammaGroup}

lemma step (hG : Special (ofGrp.obj G)) (p n : ℕ) (h : Div p ((GammaGroupHomology ℤ 0).obj ((loop n).obj G))) :
    (IsEqv (ZMod p) ((loopCounit n).app G) → IsEqv (ZMod p) ((loopCounit (n + 1)).app G)) ∧
    (∀ i, IsZero ((GammaGroupHomology (ZMod p) (i + 1)).obj ((loop n).obj G)) → IsZero ((GammaGroupHomology (ZMod p) i).obj ((loop (n + 1)).obj G))) ∧
    (p = 0 → ∀ K, ExactAt ((groupLevel K).obj G) n) := by
  obtain ⟨A, _, C, g, u, c, e, h1, h2⟩ := exists_seq hG n
  have hA : Div p A := (h.equiv ((delta ℤ).zero h1 h2 ((contr_path G n).acyclic 0)).some).equiv (GH_zero A).some
  have : IsIso (emMap (nsmulAddMonoidHom (α := A) p)) := by
    simp only [NatTrans.isIso_iff_isIso_app]
    exact fun m K => (ConcreteCategory.isIso_iff_bijective _).2 (Finsupp.mapRange_bijective (α := K) _ (smul_zero p) hA)
  have hu := (delta (ZMod p)).isIso h2 fun i => IsZero.of_mono_eq_zero _ (GH_nsmul p A i)
  refine ⟨fun ih => eqv_counit_succ e h1 ((eqv_comp_left ((isEqv_susp_iff _ n _).2 ((isEqv_iff_isIso _ (ofGrp.map u)).2 hu)) _).2 ih),
    fun i hi => (delta _).isZero h1 (contr_path G n).acyclic i (hi.of_iso (asIso ((GammaGroupHomology _ _).map u))), ?_⟩
  rintro rfl K
  refine exactAt_of_path G n K ?_
  rw [← e]
  exact Surjective.comp (g := (u.app _).app K) (fun x => (h2.exact _ K x).1 (Finsupp.ext fun _ => hA.1 (by simp))) (h1.surj _ K)

lemma steps (hG : Special (ofGrp.obj G)) (N : ℕ) (h : ∀ i < N, IsZero ((GammaGroupHomology ℤ i).obj G)) (n : ℕ) (hn : n ≤ N) :
    IsEqv ℤ ((loopCounit n).app G) ∧ (∀ i, i + n < N → IsZero ((GammaGroupHomology ℤ i).obj ((loop n).obj G))) ∧ ∀ K, Fill (SimplicialGroup.toSSet.obj ((groupLevel K).obj G)) n := by
  induction n with
  | zero => exact ⟨eqv_counit_zero G, fun i hi => (h i hi).of_iso ((GammaGroupHomology ℤ i).mapIso (asIso (loopZero G))), fun _ => fill_zero _⟩
  | succ n ih =>
    obtain ⟨a, b, -⟩ := ih (by omega)
    obtain ⟨s1, s2, s3⟩ := step hG 0 n (div_zero (b 0 (by omega)))
    exact ⟨s1 a, fun i hi => s2 i (b _ (by omega)), fun K => (fill_succ_iff _ n).2 (s3 rfl K)⟩

lemma eqv_counit_one (hG : Special (ofGrp.obj G)) (p : ℕ) {X : GSp} (q : X ⟶ ofGrp.obj G) (hq : IsEqv ℤ q) (h : Div p ((H ℤ 0).obj X)) :
    IsEqv (ZMod p) ((loopCounit 1).app G) :=
  have := (isEqv_iff_isIso _ _).1 hq 0
  (step hG p 0 (Div.iso (asIso ((H ℤ 0).map q) ≪≫ (GammaGroupHomology ℤ 0).mapIso (asIso (loopZero G)).symm) h)).1 (eqv_counit_zero G)

lemma cmp_of_sum {J : Type} (F : ModuleCat.{0} R ⥤ ModuleCat.{0} R) {a : ℕ} (e : F ≅ ∐ fun _ : Fin a => 𝟭 _) (V : J → ModuleCat.{0} R) :
    Bijective (cmp F (P := .of R (∀ j, V j)) (X := V) fun j => ModuleCat.ofHom (.proj j)) := by
  have : HasFiniteBiproducts (ModuleCat.{0} R ⥤ ModuleCat.{0} R) := .of_hasFiniteCoproducts
  obtain ⟨u, v, h⟩ : ∃ (u : Fin a → (F ⟶ 𝟭 _)) (v : Fin a → (𝟭 _ ⟶ F)), ∑ k, u k ≫ v k = 𝟙 F := by
    have e := e ≪≫ (biproduct.isoCoproduct _).symm
    refine ⟨fun k => e.hom ≫ biproduct.π _ k, fun k => biproduct.ι (fun _ : Fin a => 𝟭 _) k ≫ e.inv, ?_⟩
    have := congrArg (e.hom ≫ · ≫ e.inv) (biproduct.total (f := fun _ : Fin a => 𝟭 (ModuleCat.{0} R)))
    simpa only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp, e.hom_inv_id] using this
  have t M (x : F.obj M) : ∑ k, (v k).app M ((u k).app M x) = x := by simpa using congrArg (fun t : F ⟶ F => (t.app M).hom x) h
  refine bijective_iff_has_inverse.2 ⟨fun y => ∑ k, (v k).app (.of R (∀ j, V j)) fun j => (u k).app _ (y j), fun x => ?_, fun y => funext fun j => ?_⟩
  · exact Eq.trans (Finset.sum_congr rfl fun k _ => congrArg _ (funext fun j => ConcreteCategory.congr_hom ((u k).naturality _) x)) (t _ x)
  · exact (map_sum (F.map _).hom _ _).trans (Eq.trans (Finset.sum_congr rfl fun k _ => (ConcreteCategory.congr_hom ((v k).naturality _) _).symm) (t _ (y j)))

theorem bijective_pi (p a : ℕ) [Fact p.Prime] {J : Type} (G : J → SimplicialGammaGroup) (hG : ∀ j, Special (ofGrp.obj (G j))) (i : ℕ) :
    Bijective fun x j => (H (ZMod (p ^ a)) i).map (piProj (fun j => ofGrp.obj (G j)) j) x := by
  have k1 (F : GSp ⥤ ModuleCat.{0} (ZMod p)) (h : Bijective (cmp (ofGrp ⋙ F) (gammaGroupProj G))) :
    Bijective fun x j => F.map (piProj (fun j => ofGrp.obj (G j)) j) x := h
  refine bijective_pow _ p (NeZero.ne p) (fun i => k1 _ ?_) a i
  refine (delta (ZMod p)).cmp_special (fun _ h => h.acyclic) ((delta _).cmp_em p (NeZero.ne p) (GH_nsmul p) fun V _ hV i => ?_) i G hG
  let m j : Module (ZMod p) (V j) := AddCommGroup.zmodModule (hV j)
  obtain ⟨a, -, ⟨e⟩⟩ := exists_steenrod p i
  have k2 (F : GSp ⥤ ModuleCat.{0} (ZMod p)) (e : em (ZMod p) ⋙ disc ⋙ F ≅ ∐ fun _ : Fin a => 𝟭 _) : Bijective (cmp (ofGrp ⋙ F) (eproj V)) :=
    cmp_of_sum _ e fun j => .of _ (V j)
  exact k2 _ e

end ArtinAllFields.GammaSpaceModel.Moore
