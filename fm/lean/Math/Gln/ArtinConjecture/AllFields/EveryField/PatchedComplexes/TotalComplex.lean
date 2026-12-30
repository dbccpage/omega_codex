import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz
noncomputable section
namespace ArtinAllFields.EF.Sh
open CategoryTheory Limits
open ArtinAllFields.OperatorCalculus (Htpy RankAt)

section
variable {R : Type} [CommRing R] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] (Φ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R) [Φ.Additive] {Ψ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Ψ.Additive]
  {V V' V'' : CochainComplex 𝒞 ℤ} {a b n a' b' n' : ℤ} {M : ModuleCat.{0} R}

theorem Tot.htpy_iff {f g : V ⟶ V'} : Nonempty (Homotopy f g) ↔ ∃ h : ∀ i j, V.X i ⟶ V'.X j,
    ∀ i j k, i + 1 = j → j + 1 = k → f.f j = V.d j k ≫ h k j + h j i ≫ V'.d i j + g.f j := by
  refine ⟨fun ⟨h⟩ => ⟨h.hom, fun i j k a b => ?_⟩, fun ⟨h, e⟩ => ⟨fun i j => if j + 1 = i then h i j else 0, fun _ _ k => if_neg k, fun j => ?_⟩⟩
  · rw [h.comm, dNext_eq (i' := k) _ b, prevD_eq (j' := i) _ a]
  · rw [dNext_eq (i' := j + 1) _ rfl, prevD_eq (j' := j - 1) _ (by simp)]
    simpa using e (j - 1) j _ (by simp) rfl

variable (V a b n) in
def totOf : (Φ.obj (V.X a)).X b ⟶ ((tot Φ).obj V).X n := HomologicalComplex₂.ιTotalOrZero ((onComplexes Φ).obj V) (.up ℤ) a b n

variable (n) in
def totDesc (f : ∀ a b, (Φ.obj (V.X a)).X b ⟶ M) : ((tot Φ).obj V).X n ⟶ M :=
  HomologicalComplex₂.totalDesc (c₁₂ := .up ℤ) ((onComplexes Φ).obj V) fun a b _ => f a b

variable {Φ}

theorem totOf_eq (h : a + b = n) : totOf Φ V a b n = HomologicalComplex₂.ιTotal ((onComplexes Φ).obj V) (.up ℤ) a b n h :=
  HomologicalComplex₂.ιTotalOrZero_eq ..

@[reassoc] theorem totOf_desc (h : a + b = n) (f : ∀ a b, (Φ.obj (V.X a)).X b ⟶ M) : totOf Φ V a b n ≫ totDesc Φ n f = f a b := by
  rw [totOf_eq h]; exact HomologicalComplex₂.ι_totalDesc ..

theorem tot_ext {f g : ((tot Φ).obj V).X n ⟶ M} (h : ∀ a b, a + b = n → totOf Φ V a b n ≫ f = totOf Φ V a b n ≫ g) : f = g :=
  HomologicalComplex₂.total.hom_ext (K := (onComplexes Φ).obj V) (.up ℤ) fun a b e => by
    have := h a b e
    rwa [totOf_eq (a := a) (b := b) e] at this

@[reassoc (attr := simp)] theorem totOf_map (f : V ⟶ V') : totOf Φ V a b n ≫ ((tot Φ).map f).f n = (Φ.map (f.f a)).f b ≫ totOf Φ V' a b n :=
  HomologicalComplex₂.ιTotalOrZero_map _ _ ((onComplexes Φ).map f) (.up ℤ) a b n

@[reassoc (attr := simp)] theorem totOf_totMap (T : Φ ⟶ Ψ) : totOf Φ V a b n ≫ ((totMap T).app V).f n = (T.app _).f b ≫ totOf Ψ V a b n :=
  HomologicalComplex₂.ιTotalOrZero_map _ _ ((NatTrans.mapHomologicalComplex T _).app V) (.up ℤ) a b n

@[reassoc] theorem totOf_d (h : a + b = n) (ha : a + 1 = a') (hb : b + 1 = b') (hn : n + 1 = n') : totOf Φ V a b n ≫ ((tot Φ).obj V).d n n' =
    (Φ.map (V.d a a')).f b ≫ totOf Φ V a' b n' + a.negOnePow • (Φ.obj _).d b b' ≫ totOf Φ V a b' n' := by
  have h₁ : a' + b = n' := by omega
  have h₂ : a + b' = n' := by omega
  rw [totOf_eq h, totOf_eq h₁, totOf_eq h₂]
  let K : HomologicalComplex₂ _ _ _ := (onComplexes Φ).obj V
  exact (Preadditive.comp_add _ _ _ (K.ιTotal (.up ℤ) a b n h) (K.D₁ (.up ℤ) n n') (K.D₂ (.up ℤ) n n')).trans (congrArg₂ _
    ((K.ι_D₁ (.up ℤ) n n' a b h).trans ((K.d₁_eq (.up ℤ) ha b n' h₁).trans (one_smul _ _))) ((K.ι_D₂ (.up ℤ) n n' a b h).trans (K.d₂_eq (.up ℤ) a hb n' h₂)))

@[elab_as_elim] theorem tot_induction {P : ((tot Φ).obj V).X n → Prop} (v) (of : ∀ a b, a + b = n → ∀ y, P ((totOf Φ V a b n).hom y))
    (add : ∀ u v, P u → P v → P (u + v)) : P v := by
  let N := ⨆ a, LinearMap.range (totOf Φ V a (n - a) n).hom
  have : (ModuleCat.ofHom N.mkQ : ((tot Φ).obj V).X n ⟶ _) = 0 := tot_ext fun a b h => by
    obtain rfl : b = n - a := by omega
    ext y
    exact (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_iSup_of_mem a ⟨y, rfl⟩)
  exact Submodule.iSup_induction _ (motive := P) ((Submodule.Quotient.mk_eq_zero N).1 congr(($this).hom v))
    (fun a _ ⟨y, e⟩ => e ▸ of a _ (by omega) y) (by simpa using of 0 n (by omega) 0) add

theorem Tot.isZero_obj (h : IsZero (V.X a)) : IsZero ((Φ.obj (V.X a)).X b) := (HomologicalComplex.eval _ _ b).map_isZero (Φ.map_isZero h)

theorem isZero_tot (h : ∀ a b, a + b = n → IsZero ((Φ.obj (V.X a)).X b)) : IsZero (((tot Φ).obj V).X n) :=
  (IsZero.iff_id_eq_zero _).2 (tot_ext fun a b e => (h a b e).eq_of_src _ _)

instance tot_additive : (tot Φ).Additive := ⟨HomologicalComplex.hom_ext _ _ fun _ => tot_ext fun _ _ _ => by simp⟩

instance tot_linear [Linear R 𝒞] [Φ.Linear R] : (tot Φ).Linear R := ⟨fun _ _ => HomologicalComplex.hom_ext _ _ fun _ => tot_ext fun _ _ _ => by simp⟩

theorem totMap_id : totMap (𝟙 Φ) = 𝟙 _ := by ext : 3; exact tot_ext fun _ _ _ => by simp
theorem totMap_comp {Θ : 𝒞 ⥤ ArtinAllFields.OperatorCalculus.Cx R} [Θ.Additive] (T : Φ ⟶ Ψ) (T' : Ψ ⟶ Θ) : totMap (T ≫ T') = totMap T ≫ totMap T' := by
  ext : 3; exact tot_ext fun _ _ _ => by simp
theorem totMap_zero : totMap (0 : Φ ⟶ Ψ) = 0 := by ext : 3; exact tot_ext fun _ _ _ => by simp
theorem totMap_add (T T' : Φ ⟶ Ψ) : totMap (T + T') = totMap T + totMap T' := by ext : 3; exact tot_ext fun _ _ _ => by simp
theorem totMap_smul (r : R) (T : Φ ⟶ Ψ) : totMap (r • T) = r • totMap T := by ext : 3; exact tot_ext fun _ _ _ => by simp

def totIso (e : Φ ≅ Ψ) : tot Φ ≅ tot Ψ := ⟨totMap e.hom, totMap e.inv, by simp [← totMap_comp, totMap_id], by simp [← totMap_comp, totMap_id]⟩

theorem isIso_totOf (z : ∀ i ≠ a, IsZero (V.X i)) (h : a + b = n) : IsIso (totOf Φ V a b n) := by
  refine ⟨totDesc Φ n (Pi.single a (Pi.single b (𝟙 _))), by simp [totOf_desc h], tot_ext fun i j e => ?_⟩
  by_cases k : i = a
  · obtain rfl : j = b := by omega
    subst k; simp [totOf_desc_assoc h]
  · exact (Tot.isZero_obj (z i k)).eq_of_src _ _

variable (Φ) in
def Tot.atZero (z : ∀ i ≠ 0, IsZero (V.X i)) : Φ.obj (V.X 0) ≅ (tot Φ).obj V :=
  HomologicalComplex.Hom.isoOfComponents (fun n => have := isIso_totOf (Φ := Φ) z (zero_add n); asIso (totOf Φ V 0 n n)) fun n n' h => by
    have : V.d 0 1 = 0 := (z 1 one_ne_zero).eq_of_tgt _ _
    simp [totOf_d (a' := 1) (zero_add n) rfl h h, this]

@[simp] theorem Tot.atZero_f (z : ∀ i ≠ 0, IsZero (V.X i)) : (Tot.atZero Φ z).hom.f n = totOf Φ V 0 n n := rfl

section
open HomologicalComplex
variable [HasZeroObject 𝒞]

variable (Φ) in
def totOne : Φ ≅ single 𝒞 (.up ℤ) 0 ⋙ tot Φ := Functor.isoWhiskerRight (singleCompEvalIsoSelf 𝒞 (.up ℤ) 0).symm Φ ≪≫
  NatIso.ofComponents (fun W => Tot.atZero Φ (isZero_single_obj_X _ 0 W)) fun f => hom_ext _ _ fun _ => (totOf_map ((single 𝒞 _ 0).map f)).symm

theorem totOne_totMap (T : Φ ⟶ Ψ) (W : 𝒞) : (totOne Φ).hom.app W ≫ (totMap T).app _ = T.app W ≫ (totOne Ψ).hom.app W := by
  have k {V : CochainComplex 𝒞 ℤ} (z) (f : W ⟶ V.X 0) :
      (Φ.map f ≫ (Tot.atZero Φ z).hom) ≫ (totMap T).app V = T.app W ≫ Ψ.map f ≫ (Tot.atZero Ψ z).hom := by
    rw [← T.naturality_assoc]; ext : 1; simp [-NatTrans.naturality_assoc]
  exact k (isZero_single_obj_X _ 0 W) _
end

variable (Φ) in
def totMat (f : ∀ a a', V.X a ⟶ V'.X a') (n n' : ℤ) : ((tot Φ).obj V).X n ⟶ ((tot Φ).obj V').X n' :=
  totDesc Φ n fun a b => (Φ.map (f a (n' - b))).f b ≫ totOf Φ V' _ b n'

@[reassoc] theorem totOf_mat (h : a + b = n) (h' : a' + b = n') (f : ∀ a a', V.X a ⟶ V'.X a') :
    totOf Φ V a b n ≫ totMat Φ f n n' = (Φ.map (f a a')).f b ≫ totOf Φ V' a' b n' := by
  obtain rfl : a' = n' - b := by omega
  exact totOf_desc h _

variable (Φ) in
theorem totMat_d {f g : V ⟶ V'} {h : ∀ i j, V.X i ⟶ V'.X j}
    (e : ∀ i j k, i + 1 = j → j + 1 = k → f.f j = V.d j k ≫ h k j + h j i ≫ V'.d i j + g.f j) (i j k) (hi : i + 1 = j) (hk : j + 1 = k) :
    ((tot Φ).map f).f j = ((tot Φ).obj V).d j k ≫ totMat Φ h k j + totMat Φ h j i ≫ ((tot Φ).obj V').d i j + ((tot Φ).map g).f j :=
  tot_ext fun a b s => by
    obtain ⟨c, rfl⟩ : ∃ c, c + 1 = a := ⟨a - 1, by simp⟩
    have s₁ : c + b = i := by omega
    simp [totOf_d_assoc s rfl rfl hk, totOf_mat_assoc s s₁, totOf_d s₁ rfl rfl hi, totOf_mat (show c + 1 + 1 + b = k by omega) s,
      totOf_mat (show c + 1 + (b + 1) = k by omega) (show c + (b + 1) = j by omega), e c _ _ rfl rfl, Int.negOnePow_succ]
    abel

variable (Φ) in
theorem tot_htpy {f g : V ⟶ V'} (h : Nonempty (Homotopy f g)) : Htpy ((tot Φ).map f) ((tot Φ).map g) :=
  let ⟨_, e⟩ := Tot.htpy_iff.1 h; Tot.htpy_iff.2 ⟨_, totMat_d Φ e⟩

theorem NaturallyHomotopic.tot {T T' : Φ ⟶ Ψ} (h : NaturallyHomotopic T T') (V) : Htpy ((totMap T).app V) ((totMap T').app V) := by
  obtain ⟨h, nat⟩ := h
  obtain ⟨H, e⟩ : ∃ H : ∀ n n', ((Sh.tot Φ).obj V).X n ⟶ ((Sh.tot Ψ).obj V).X n', ∀ {a b b' n n'}, a + b = n → a + b' = n' →
      totOf Φ V a b n ≫ H n n' = a.negOnePow • (h _).hom b b' ≫ totOf Ψ V a b' n' :=
    ⟨fun n n' => totDesc Φ n fun a b => a.negOnePow • (h _).hom b (n' - a) ≫ totOf Ψ V a _ n', fun {a b b' n n'} s t => by
      obtain rfl : b' = n' - a := by omega
      exact totOf_desc s _⟩
  refine Tot.htpy_iff.2 ⟨H, fun i j k hi hk => tot_ext fun a b s => ?_⟩
  obtain ⟨c, rfl⟩ : ∃ c, c + 1 = b := ⟨b - 1, by simp⟩
  have s₁ : a + c = i := by omega
  rw [totOf_totMap, (h _).comm, dNext_eq (i' := c + 1 + 1) _ rfl, prevD_eq (j' := c) _ rfl]
  simp [totOf_d_assoc s rfl rfl hk, reassoc_of% e s s₁, totOf_d s₁ rfl rfl hi, e (show a + (c + 1 + 1) = k by omega) s,
    e (show a + 1 + (c + 1) = k by omega) (show a + 1 + c = j by omega), Int.negOnePow_succ, smul_smul, reassoc_of% nat]
  abel

end

variable {A A' : Type} [CommRing A] [CommRing A'] {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A) {Y Y' : ∀ i : StageIndex₂, ArtinAllFields.OperatorCalculus.Cx (R i.1)}

theorem patF_map_add (f g : Y ⟶ Y') : (patchingFunctor x).map (X := Y) (Y := Y') (fun i => f i + g i) = (patchingFunctor x).map f + (patchingFunctor x).map g :=
  (ArtinAllFields.OperatorCalculus.tens x).cx.map_add (f := ArtinAllFields.OperatorCalculus.piMap f) (g := ArtinAllFields.OperatorCalculus.piMap g)

theorem patF_map_smul (a : StageRingProduct R) (f : Y ⟶ Y') : (patchingFunctor x).map (X := Y) (Y := Y') (fun i => a i • f i) = x a • (patchingFunctor x).map f :=
  (ArtinAllFields.OperatorCalculus.tens x).coeffComplex_map_smul a (ArtinAllFields.OperatorCalculus.piMap f)

theorem patF_map_scalar (a : StageRingProduct R) : (patchingFunctor x).map (X := Y) (Y := Y) (fun i => a i • 𝟙 _) = x a • 𝟙 _ :=
  (patF_map_smul x a (𝟙 Y)).trans (by rw [CategoryTheory.Functor.map_id])

namespace FactorsThroughGerm
variable {x} (h : FactorsThroughGerm x) {f g : Y ⟶ Y'}
include h

theorem exists_ind {P : StageIndex₂ → Prop} (e : ∀ᶠ i in StageUltrafilter₃, P i) : ∃ u, x u = 1 ∧ ∀ i, u i = 0 ∨ P i := by
  classical
  refine ⟨fun i => if P i then 1 else 0, ?_, fun i => by by_cases k : P i <;> simp [k]⟩
  rw [← map_one x, ← sub_eq_zero, ← map_sub]
  exact h _ (e.mono fun i k => by simp [k])

theorem map_congr (e : ∀ᶠ i in StageUltrafilter₃, f i = g i) : (patchingFunctor x).map f = (patchingFunctor x).map g := by
  obtain ⟨u, o, k⟩ := h.exists_ind e
  rw [← one_smul A ((patchingFunctor x).map f), ← one_smul A ((patchingFunctor x).map g), ← o, ← patF_map_smul, ← patF_map_smul]
  exact congrArg _ (funext fun i => by rcases k i with k | k <;> simp [k])

theorem map_htpy (e : ∀ᶠ i in StageUltrafilter₃, Htpy (f i) (g i)) : Htpy ((patchingFunctor x).map f) ((patchingFunctor x).map g) := by
  obtain ⟨u, o, k⟩ := h.exists_ind e
  rw [← one_smul A ((patchingFunctor x).map f), ← one_smul A ((patchingFunctor x).map g), ← o, ← patF_map_smul, ← patF_map_smul]
  exact ⟨(ArtinAllFields.OperatorCalculus.tens x).F.mapHomotopy (ArtinAllFields.OperatorCalculus.htpy_piMap (f := fun i => u i • f i) (g := fun i => u i • g i) fun i =>
    (k i).elim (fun k => ⟨.ofEq (by simp [k])⟩) fun k => ⟨k.some.smul _⟩).some⟩

theorem map_isog {u : StageRingProduct R} (e : ∀ᶠ i in StageUltrafilter₃, Isog (u i) (f i)) : Isog (x u) ((patchingFunctor x).map f) := by
  obtain ⟨g, e⟩ := Filter.skolem.1 e
  refine ⟨(patchingFunctor x).map (X := Y') (Y := Y) g, ?_, ?_⟩ <;> rw [← Functor.map_comp, ← patF_map_scalar]
  exacts [h.map_htpy (e.mono fun _ k => k.1), h.map_htpy (e.mono fun _ k => k.2)]

theorem map_isIso (e : ∀ᶠ i in StageUltrafilter₃, IsIso (f i)) : IsIso ((patchingFunctor x).map f) := by
  obtain ⟨g, e⟩ := Filter.skolem.1 (e.mono fun _ k => k.out)
  refine ⟨(patchingFunctor x).map (X := Y') (Y := Y) g, ?_, ?_⟩ <;> rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  exacts [h.map_congr (e.mono fun _ k => k.1), h.map_congr (e.mono fun _ k => k.2)]

theorem map_rankAt_mod (y : A →+* A') {𝔞 : Ideal (StageRingProduct R)} (fg : 𝔞.FG) (le : 𝔞 ≤ RingHom.ker (y.comp x)) {n r}
    (e : ∀ᶠ i in StageUltrafilter₃, RankAt (Ideal.Quotient.mk (𝔞.map (Pi.evalRingHom _ i))) (f i) n r) : RankAt y ((patchingFunctor x).map f) n r := by
  obtain ⟨u, o, k⟩ := h.exists_ind e
  exact (ArtinAllFields.OperatorCalculus.tens x).rankAt (ArtinAllFields.OperatorCalculus.rankAt_piMap (u := u) (by simp [o]) fg le fun i => (k i).resolve_left)

theorem map_rankAt {n r} (e : ∀ᶠ i in StageUltrafilter₃, RankAt (.id _) (f i) n r) : RankAt (.id A) ((patchingFunctor x).map f) n r :=
  h.map_rankAt_mod _ Submodule.fg_bot bot_le (e.mono fun _ k => k.of_ker (fun a (e : a = 0) => by rw [e, map_zero]) fun _ u => u.map _)

end FactorsThroughGerm
end ArtinAllFields.EF.Sh
