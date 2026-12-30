import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.FilteredColimitStalks
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.FilteredColimitSections
import Gln.Functoriality.SmallRank.EtaleCohomology.Cech.CechNerve
section
open CategoryTheory Limits Opposite Simplicial AlgebraicTopology WidePullbackShape
noncomputable section
namespace EtaleCohomologyTheory
section
variable {C : Type*} [Category* C] [HasFiniteLimits C] (G : C ⥤ Type) [PreservesFiniteLimits G]
  {V U : C} (a : V ⟶ U)

lemma δ_π (n : ℕ) (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (Arrow.mk a).cechNerve.δ i ≫ WidePullback.π (fun _ : Fin (n + 1) => a) k =
      WidePullback.π (fun _ : Fin (n + 2) => a) (i.succAbove k) := by
  dsimp [SimplicialObject.δ, Arrow.cechNerve]
  erw [WidePullback.lift_π]
  rfl

lemma cechNerve_face_comp_base (n : ℕ) (i : Fin (n + 2)) :
    (Arrow.mk a).cechNerve.δ i ≫ WidePullback.base (fun _ : Fin (n + 1) => a) =
      WidePullback.base (fun _ : Fin (n + 2) => a) := by
  dsimp [SimplicialObject.δ, Arrow.cechNerve]
  erw [WidePullback.lift_base]

def isLimitMapWidePullbackCone (n : ℕ) : IsLimit (G.mapCone (limit.cone (wideCospan U (fun _ : Fin (n + 1) => V) (fun _ => a)))) :=
  isLimitOfPreserves G (limit.isLimit _)

lemma map_widePullback_hom_ext {n : ℕ} {T : Type} {f g : T ⟶ G.obj (widePullback U (fun _ : Fin (n + 1) => V) (fun _ => a))}
    (h : ∀ j, f ≫ G.map (WidePullback.π _ j) = g ≫ G.map (WidePullback.π _ j))
    (hb : f ≫ G.map (WidePullback.base _) = g ≫ G.map (WidePullback.base _)) : f = g :=
  (isLimitMapWidePullbackCone G a n).hom_ext (by rintro (_ | j); exacts [hb, h j])

variable {G a} (σ : G.obj U ⟶ G.obj V)

def eCone (hσ : σ ≫ G.map a = 𝟙 _) (n : ℕ) : Cone (wideCospan U (fun _ : Fin (n + 2) => V) (fun _ => a) ⋙ G) :=
  mkCone (F := wideCospan U (fun _ : Fin (n + 2) => V) (fun _ => a) ⋙ G)
    (X := G.obj (widePullback U (fun _ : Fin (n + 1) => V) (fun _ => a)))
    (G.map (WidePullback.base (fun _ : Fin (n + 1) => a)))
    (fun j => Fin.cases (G.map (WidePullback.base (fun _ : Fin (n + 1) => a)) ≫ σ)
      (fun k => G.map (WidePullback.π (fun _ : Fin (n + 1) => a) k)) j) (by
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · show (G.map (WidePullback.base (fun _ : Fin (n + 1) => a)) ≫ σ) ≫ G.map a = _
        rw [Category.assoc, hσ, Category.comp_id]
      · show G.map (WidePullback.π (fun _ : Fin (n + 1) => a) k) ≫ G.map a = _
        rw [← G.map_comp, WidePullback.π_arrow])

def cE (hσ : σ ≫ G.map a = 𝟙 _) (n : ℕ) : G.obj (widePullback U (fun _ : Fin (n + 1) => V) (fun _ => a)) ⟶
    G.obj (widePullback U (fun _ : Fin (n + 2) => V) (fun _ => a)) :=
  (isLimitMapWidePullbackCone G a (n + 1)).lift (eCone σ hσ n)

lemma cE_comp_proj_zero (hσ : σ ≫ G.map a = 𝟙 _) (n : ℕ) : cE σ hσ n ≫ G.map (WidePullback.π (fun _ : Fin (n + 2) => a) 0) =
    G.map (WidePullback.base (fun _ : Fin (n + 1) => a)) ≫ σ :=
  (isLimitMapWidePullbackCone G a (n + 1)).fac (eCone σ hσ n) (some 0)

lemma cE_comp_proj_succ (hσ : σ ≫ G.map a = 𝟙 _) (n : ℕ) (k : Fin (n + 1)) : cE σ hσ n ≫ G.map (WidePullback.π (fun _ : Fin (n + 2) => a) k.succ) =
    G.map (WidePullback.π (fun _ : Fin (n + 1) => a) k) :=
  (isLimitMapWidePullbackCone G a (n + 1)).fac (eCone σ hσ n) (some k.succ)

lemma cE_comp_base (hσ : σ ≫ G.map a = 𝟙 _) (n : ℕ) : cE σ hσ n ≫ G.map (WidePullback.base (fun _ : Fin (n + 2) => a)) =
    G.map (WidePullback.base (fun _ : Fin (n + 1) => a)) :=
  (isLimitMapWidePullbackCone G a (n + 1)).fac (eCone σ hσ n) none

lemma cE_comp_face_zero (hσ : σ ≫ G.map a = 𝟙 _) (n : ℕ) : cE σ hσ n ≫ G.map ((Arrow.mk a).cechNerve.δ (0 : Fin (n + 2))) = 𝟙 _ := by
  apply map_widePullback_hom_ext G a
  · intro j
    rw [Category.assoc, ← G.map_comp, δ_π, Fin.succAbove_zero, cE_comp_proj_succ, Category.id_comp]
  · rw [Category.assoc, ← G.map_comp, cechNerve_face_comp_base, cE_comp_base, Category.id_comp]

lemma cE_comp_face_succ (hσ : σ ≫ G.map a = 𝟙 _) (n : ℕ) (i : Fin (n + 2)) :
    cE σ hσ (n + 1) ≫ G.map ((Arrow.mk a).cechNerve.δ i.succ) =
      G.map ((Arrow.mk a).cechNerve.δ i) ≫ cE σ hσ n := by
  apply map_widePullback_hom_ext G a
  · intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Category.assoc, ← G.map_comp, δ_π, Fin.succ_succAbove_zero, cE_comp_proj_zero, Category.assoc, cE_comp_proj_zero,
        ← Category.assoc, ← G.map_comp, cechNerve_face_comp_base]
    · rw [Category.assoc, ← G.map_comp, δ_π, Fin.succ_succAbove_succ, cE_comp_proj_succ, Category.assoc, cE_comp_proj_succ,
        ← G.map_comp, δ_π]
  · rw [Category.assoc, ← G.map_comp, cechNerve_face_comp_base, cE_comp_base, Category.assoc, cE_comp_base, ← G.map_comp, cechNerve_face_comp_base]

end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial
attribute [local simp] WidePullback.lift_π WidePullback.lift_base WidePullback.lift_π_assoc WidePullback.lift_base_assoc
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

theorem isSheaf_forget_etaleSheaf (P : Sh Λ X) : Presieve.IsSheaf X.smallEtaleTopology (P.obj ⋙ forget (ModuleCat.{0} Λ)) :=
  (isSheaf_iff_isSheaf_of_type _ _).1 ((sheafCompose _ (forget (ModuleCat.{0} Λ))).obj P).cond

theorem sh_arrows (P : Sh Λ X) {W : X.Etale} {I : Type} {Z : I → X.Etale} (f : ∀ i, Z i ⟶ W)
    (hcov : ⋃ i, Set.range (f i).left = Set.univ) (x : ∀ i, P.obj.obj (op (Z i)))
    (hx : ∀ i j (T : X.Etale) (gi : T ⟶ Z i) (gj : T ⟶ Z j), gi ≫ f i = gj ≫ f j →
      P.obj.map gi.op (x i) = P.obj.map gj.op (x j)) :
    ∃! t : P.obj.obj (op W), ∀ i, P.obj.map (f i).op t = x i :=
  (Presieve.isSheafFor_arrows_iff (P.obj ⋙ forget (ModuleCat.{0} Λ)) f).1
    ((isSheaf_forget_etaleSheaf P).isSheafFor _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff f).2 hcov)) x hx

theorem sh_empty (P : Sh Λ X) (T : X.Etale) (hT : IsEmpty T.left) : Subsingleton (P.obj.obj (op T)) := by
  obtain ⟨t, -, ht⟩ := sh_arrows P (W := T) (I := PEmpty) (Z := fun i => i.elim) (fun i => i.elim)
    (by ext y; exact hT.elim y) (fun i => i.elim) (fun i => i.elim)
  exact ⟨fun a b => (ht a (fun i => i.elim)).trans (ht b (fun i => i.elim)).symm⟩

theorem e_cancel4c {T V W : X.Etale} (w : W ⟶ V) [IsOpenImmersion w.left] {g h : T ⟶ W} (e : g ≫ w = h ≫ w) :
    g = h :=
  e_ext ((cancel_mono w.left).1 (congrArg (fun k => k.left) e))

theorem sh_glue (P : Sh Λ X) {V : X.Etale} {ι : Type} (W : ι → X.Etale) (w : ∀ i, W i ⟶ V)
    (ho : ∀ i, IsOpenImmersion (w i).left) (hu : ∀ x : V.left, ∃! i, x ∈ Set.range (w i).left)
    (x : ∀ i, P.obj.obj (op (W i))) : ∃! t : P.obj.obj (op V), ∀ i, P.obj.map (w i).op t = x i := by
  refine sh_arrows P w ?_ x ?_
  · ext y; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact (hu y).exists
  · intro i j T gi gj e
    by_cases hij : i = j
    · subst hij
      rw [e_cancel4c (w i) e]
    · have : IsEmpty T.left := ⟨fun t => hij ((hu ((w i).left (gi.left t))).unique ⟨_, rfl⟩ (by
        refine ⟨gj.left t, ?_⟩
        have := congrArg (fun k => k.left t) e
        simpa using this.symm))⟩
      have := sh_empty P T this
      exact Subsingleton.elim _ _

instance wp_π_one {C : Type*} [Category* C] [HasFiniteLimits C] {V U : C} (a : V ⟶ U) :
    IsIso (WidePullback.π (fun _ : Fin 1 => a) 0) :=
  ⟨⟨WidePullback.lift a (fun _ => 𝟙 V) (by simp), WidePullback.hom_ext _ _ _
    (fun j => by rw [Subsingleton.elim j 0]; simp) (by simp), by simp⟩⟩

theorem sh_desc (P : Sh Λ X) {V U : X.Etale} (a : V ⟶ U) [Surjective a.left]
    (x : P.obj.obj (op ((Arrow.mk a).cechNerve.obj (op ⦋0⦌))))
    (hx : P.obj.map ((Arrow.mk a).cechNerve.δ (0 : Fin 2)).op x = P.obj.map ((Arrow.mk a).cechNerve.δ (1 : Fin 2)).op x) :
    ∃! t : P.obj.obj (op U), P.obj.map (WidePullback.base (fun _ : Fin 1 => a)).op t = x := by
  have hs : Function.Surjective (WidePullback.base (fun _ : Fin 1 => a)).left := by
    intro y
    obtain ⟨v, rfl⟩ := a.left.surjective y
    refine ⟨(inv (WidePullback.π (fun _ : Fin 1 => a) 0)).left v, ?_⟩
    have key : (inv (WidePullback.π (fun _ : Fin 1 => a) 0) ≫ WidePullback.base (fun _ : Fin 1 => a)).left =
        a.left := by
      rw [← WidePullback.π_arrow (fun _ : Fin 1 => a) 0, IsIso.inv_hom_id_assoc]
    exact (Scheme.Hom.comp_apply (inv (WidePullback.π (fun _ : Fin 1 => a) 0)).left
      (WidePullback.base (fun _ : Fin 1 => a)).left v).symm.trans (congrArg (fun k => k v) key)
  obtain ⟨t, ht, hu⟩ := sh_arrows P (I := Unit) (fun _ => WidePullback.base (fun _ : Fin 1 => a))
    (by ext y; simpa using hs y) (fun _ => x) (by
      intro _ _ T g1 g2 e
      let l : T ⟶ widePullback U (fun _ : Fin 2 => V) (fun _ => a) :=
        WidePullback.lift (g1 ≫ WidePullback.base _)
          (fun j => Fin.cases (motive := fun _ => T ⟶ V) (g1 ≫ WidePullback.π _ 0) (fun _ => g2 ≫ WidePullback.π _ 0) j)
          (by intro j; refine Fin.cases ?_ (fun k => ?_) j <;> simp [e])
      have h1 : l ≫ (Arrow.mk a).cechNerve.δ (1 : Fin 2) = g1 := by
        refine WidePullback.hom_ext (fun _ : Fin 1 => a) _ _ ?_ ?_
        · intro j; obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0; rw [Category.assoc, δ_π]; simp [l]
        · rw [Category.assoc, cechNerve_face_comp_base]; simp [l]
      have h2 : l ≫ (Arrow.mk a).cechNerve.δ (0 : Fin 2) = g2 := by
        refine WidePullback.hom_ext (fun _ : Fin 1 => a) _ _ ?_ ?_
        · intro j; obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0; rw [Category.assoc, δ_π]; simp [l]; rfl
        · rw [Category.assoc, cechNerve_face_comp_base]; simp [l, e]
      show P.obj.map g1.op x = P.obj.map g2.op x
      rw [← h1, ← h2, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      exact congrArg _ hx.symm)
  exact ⟨t, ht (), fun y hy => hu y (fun _ => hy)⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Opposite Simplicial AlgebraicTopology
noncomputable section
namespace EtaleCohomologyTheory

theorem alternatingCofaceMapComplex_exactAt_iff {R : Type} [Ring R] (Z : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ) :
    ((alternatingCofaceMapComplex _).obj Z).ExactAt (n + 1) ↔
      ∀ x : Z.obj ⦋n + 1⦌, (AlternatingCofaceMapComplex.objD Z (n + 1)).hom x = 0 →
        ∃ y, (AlternatingCofaceMapComplex.objD Z n).hom y = x := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  have hd : ∀ m, ((alternatingCofaceMapComplex (ModuleCat.{0} R)).obj Z).d m (m + 1) =
      AlternatingCofaceMapComplex.objD Z m := fun m =>
    CochainComplex.of_d (fun n => Z.obj ⦋n⦌) (AlternatingCofaceMapComplex.objD Z) m
  show (∀ x₂, (((alternatingCofaceMapComplex (ModuleCat.{0} R)).obj Z).d (n + 1) (n + 1 + 1)).hom x₂ = 0 →
    ∃ x₁, (((alternatingCofaceMapComplex (ModuleCat.{0} R)).obj Z).d n (n + 1)).hom x₁ = x₂) ↔ _
  rw [hd, hd]
  rfl

theorem alternatingCoface_contraction {C : Type*} [Category* C] [Preadditive C] (Z : CosimplicialObject C)
    (h : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌)
    (h0 : ∀ n : ℕ, Z.δ (0 : Fin (n + 2)) ≫ h n = 𝟙 _)
    (hs : ∀ (n : ℕ) (i : Fin (n + 2)), Z.δ i.succ ≫ h (n + 1) = h n ≫ Z.δ i) (n : ℕ) :
    AlternatingCofaceMapComplex.objD Z (n + 1) ≫ h (n + 1) +
      h n ≫ AlternatingCofaceMapComplex.objD Z n = 𝟙 _ := by
  simp only [AlternatingCofaceMapComplex.objD, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, h0, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, hs,
    Finset.sum_neg_distrib]
  abel

theorem exact_of_contract {R : Type} [Ring R] (Z : CosimplicialObject (ModuleCat.{0} R))
    (h : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌)
    (h0 : ∀ n : ℕ, Z.δ (0 : Fin (n + 2)) ≫ h n = 𝟙 _)
    (hs : ∀ (n : ℕ) (i : Fin (n + 2)), Z.δ i.succ ≫ h (n + 1) = h n ≫ Z.δ i) (n : ℕ) :
    ((alternatingCofaceMapComplex _).obj Z).ExactAt (n + 1) := by
  rw [alternatingCofaceMapComplex_exactAt_iff]
  intro x hx
  refine ⟨(h n).hom x, ?_⟩
  have := congrArg (fun f => f.hom x) (alternatingCoface_contraction Z h h0 hs n)
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply, hx, map_zero,
    zero_add, ModuleCat.hom_id, LinearMap.id_apply] at this
  exact this

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Opposite Simplicial AlgebraicTopology
noncomputable section
namespace EtaleCohomologyTheory
section
variable {R : Type} [Ring R]

theorem objD_nat {Z Z' : CosimplicialObject (ModuleCat.{0} R)} (f : Z ⟶ Z') (n : ℕ) (x : Z.obj ⦋n⦌) :
    (f.app ⦋n + 1⦌).hom ((AlternatingCofaceMapComplex.objD Z n).hom x) =
      (AlternatingCofaceMapComplex.objD Z' n).hom ((f.app ⦋n⦌).hom x) := by
  have : AlternatingCofaceMapComplex.objD Z n ≫ f.app ⦋n + 1⦌ = f.app ⦋n⦌ ≫ AlternatingCofaceMapComplex.objD Z' n := by
    simp only [AlternatingCofaceMapComplex.objD, Preadditive.sum_comp, Preadditive.comp_sum,
      Preadditive.zsmul_comp, Preadditive.comp_zsmul, CosimplicialObject.δ_naturality]
  exact congrArg (fun g => g.hom x) this

theorem objD_objD (Z : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ) (x : Z.obj ⦋n⦌) :
    (AlternatingCofaceMapComplex.objD Z (n + 1)).hom ((AlternatingCofaceMapComplex.objD Z n).hom x) = 0 :=
  congrArg (fun g => g.hom x) (AlternatingCofaceMapComplex.d_squared Z n)

theorem objD_zero (Z : CosimplicialObject (ModuleCat.{0} R)) (x : Z.obj ⦋0⦌) :
    (AlternatingCofaceMapComplex.objD Z 0).hom x = (Z.δ 0).hom x - (Z.δ 1).hom x := by
  simp [AlternatingCofaceMapComplex.objD, Fin.sum_univ_two, sub_eq_add_neg]

variable {ZF ZG ZQ : CosimplicialObject (ModuleCat.{0} R)} (i : ZF ⟶ ZG) (p : ZG ⟶ ZQ)
  (hi : ∀ n, Function.Injective (i.app ⦋n⦌)) (hpi : ∀ n x, (p.app ⦋n⦌).hom ((i.app ⦋n⦌).hom x) = 0)
  (hex : ∀ n x, (p.app ⦋n⦌).hom x = 0 → ∃ y, (i.app ⦋n⦌).hom y = x)
include hi hpi hex

theorem alternatingCoface_exactAt_quotient (hp : ∀ n, Function.Surjective (p.app ⦋n⦌))
    (hF : ∀ n : ℕ, ((alternatingCofaceMapComplex _).obj ZF).ExactAt (n + 1))
    (hG : ∀ n : ℕ, ((alternatingCofaceMapComplex _).obj ZG).ExactAt (n + 1)) (n : ℕ) :
    ((alternatingCofaceMapComplex _).obj ZQ).ExactAt (n + 1) := by
  rw [alternatingCofaceMapComplex_exactAt_iff]
  intro q hq
  obtain ⟨g, rfl⟩ := hp (n + 1) q
  obtain ⟨f, hf⟩ := hex (n + 2) ((AlternatingCofaceMapComplex.objD ZG (n + 1)).hom g) (by
    rw [objD_nat, hq])
  have hdf : (AlternatingCofaceMapComplex.objD ZF (n + 2)).hom f = 0 := hi (n + 3) (by
    rw [objD_nat, hf, objD_objD, map_zero])
  obtain ⟨f', hf'⟩ := (alternatingCofaceMapComplex_exactAt_iff ZF (n + 1)).1 (hF (n + 1)) f hdf
  obtain ⟨g'', hg''⟩ := (alternatingCofaceMapComplex_exactAt_iff ZG n).1 (hG n) (g - (i.app ⦋n + 1⦌).hom f') (by
    rw [map_sub, ← objD_nat, hf', hf, sub_self])
  refine ⟨(p.app ⦋n⦌).hom g'', ?_⟩
  rw [← objD_nat, hg'', map_sub, hpi, sub_zero]

theorem alternatingCoface_exists_cocycle_zero (hF : ((alternatingCofaceMapComplex _).obj ZF).ExactAt 1) (g : ZG.obj ⦋0⦌)
    (hd : (p.app ⦋1⦌).hom ((AlternatingCofaceMapComplex.objD ZG 0).hom g) = 0) :
    ∃ g' : ZG.obj ⦋0⦌, (AlternatingCofaceMapComplex.objD ZG 0).hom g' = 0 ∧
      (p.app ⦋0⦌).hom g' = (p.app ⦋0⦌).hom g := by
  obtain ⟨f, hf⟩ := hex 1 _ hd
  have hdf : (AlternatingCofaceMapComplex.objD ZF 1).hom f = 0 := hi 2 (by
    rw [objD_nat, hf, objD_objD, map_zero])
  obtain ⟨f', hf'⟩ := (alternatingCofaceMapComplex_exactAt_iff ZF 0).1 hF f hdf
  refine ⟨g - (i.app ⦋0⦌).hom f', ?_, ?_⟩
  · rw [map_sub, ← objD_nat, hf', hf, sub_self]
  · rw [map_sub, hpi, sub_zero]
end

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Opposite Simplicial AlgebraicTopology
noncomputable section
namespace EtaleCohomologyTheory

theorem exact_of_limit {R : Type} [Ring R] {S : Type} (Z : CosimplicialObject (ModuleCat.{0} R))
    (Zs : S → CosimplicialObject (ModuleCat.{0} R)) (q : ∀ s, Z ⟶ Zs s)
    (hl : ∀ n : ℕ, IsLimit (Fan.mk (Z.obj ⦋n⦌) (fun s => (q s).app ⦋n⦌)))
    (h : ∀ s (n : ℕ), (Zs s).obj ⦋n + 1⦌ ⟶ (Zs s).obj ⦋n⦌)
    (h0 : ∀ s (n : ℕ), (Zs s).δ (0 : Fin (n + 2)) ≫ h s n = 𝟙 _)
    (hs : ∀ s (n : ℕ) (i : Fin (n + 2)), (Zs s).δ i.succ ≫ h s (n + 1) = h s n ≫ (Zs s).δ i) (n : ℕ) :
    ((alternatingCofaceMapComplex _).obj Z).ExactAt (n + 1) := by
  let hF : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌ := fun n =>
    (hl n).lift (Fan.mk _ (fun s => (q s).app ⦋n + 1⦌ ≫ h s n))
  have fac : ∀ n s, hF n ≫ (q s).app ⦋n⦌ = (q s).app ⦋n + 1⦌ ≫ h s n := fun n s =>
    (hl n).fac (Fan.mk _ (fun s => (q s).app ⦋n + 1⦌ ≫ h s n)) ⟨s⟩
  refine exact_of_contract Z hF (fun n => ?_) (fun n i => ?_) n
  · refine (hl n).hom_ext (fun ⟨s⟩ => ?_)
    change (Z.δ 0 ≫ hF n) ≫ (q s).app ⦋n⦌ = 𝟙 _ ≫ (q s).app ⦋n⦌
    rw [Category.assoc, fac, ← Category.assoc, CosimplicialObject.δ_naturality, Category.assoc, h0,
      Category.comp_id, Category.id_comp]
  · refine (hl (n + 1)).hom_ext (fun ⟨s⟩ => ?_)
    change (Z.δ i.succ ≫ hF (n + 1)) ≫ (q s).app ⦋n + 1⦌ = (hF n ≫ Z.δ i) ≫ (q s).app ⦋n + 1⦌
    rw [Category.assoc, fac, ← Category.assoc, CosimplicialObject.δ_naturality, Category.assoc, hs,
      Category.assoc (hF n), CosimplicialObject.δ_naturality, ← Category.assoc (hF n), fac, Category.assoc]

section
variable {C : Type*} [Category* C] [HasFiniteLimits C] [LocallySmall.{0} C] {J : GrothendieckTopology C}
  (Φ : J.Point.{0}) {R : Type} [Ring R] (M : ModuleCat.{0} R) {V U : C} (a : V ⟶ U)
  (σ : Φ.fiber.obj U ⟶ Φ.fiber.obj V) (hσ : σ ≫ Φ.fiber.map a = 𝟙 _)

abbrev pmap4c {α β : Type} (p : β → α) : (∏ᶜ fun _ : α => M) ⟶ ∏ᶜ fun _ : β => M := Pi.map' p (fun _ ↦ 𝟙 M)

abbrev skyscraperCechObject : CosimplicialObject (ModuleCat.{0} R) := (Arrow.mk a).cechNerve.rightOp ⋙ Φ.skyscraperPresheaf M

def skyscraperCechContraction (n : ℕ) : (skyscraperCechObject Φ M a).obj ⦋n + 1⦌ ⟶ (skyscraperCechObject Φ M a).obj ⦋n⦌ :=
  pmap4c M (cE σ hσ n)

lemma skyscraperCechContraction_h0 (n : ℕ) : (skyscraperCechObject Φ M a).δ (0 : Fin (n + 2)) ≫ skyscraperCechContraction Φ M a σ hσ n = 𝟙 _ := by
  have e : ∀ t, Φ.fiber.map ((Arrow.mk a).cechNerve.δ (0 : Fin (n + 2))) (cE σ hσ n t) = t := fun t => by
    simpa using congrArg (fun f => f t) (cE_comp_face_zero σ hσ n)
  change pmap4c M (Φ.fiber.map ((Arrow.mk a).cechNerve.δ (0 : Fin (n + 2)))) ≫
    pmap4c M (cE σ hσ n) = 𝟙 _
  refine Pi.hom_ext _ _ (fun t => ?_)
  simp only [pmap4c, Category.assoc, Pi.map'_comp_π, Category.comp_id, Category.id_comp, e]
  rfl

lemma skyscraperCechContraction_hs (n : ℕ) (i : Fin (n + 2)) :
    (skyscraperCechObject Φ M a).δ i.succ ≫ skyscraperCechContraction Φ M a σ hσ (n + 1) = skyscraperCechContraction Φ M a σ hσ n ≫ (skyscraperCechObject Φ M a).δ i := by
  have e : ∀ t, Φ.fiber.map ((Arrow.mk a).cechNerve.δ i.succ) (cE σ hσ (n + 1) t) =
      cE σ hσ n (Φ.fiber.map ((Arrow.mk a).cechNerve.δ i) t) := fun t => by
    simpa using congrArg (fun f => f t) (cE_comp_face_succ σ hσ n i)
  change pmap4c M (Φ.fiber.map ((Arrow.mk a).cechNerve.δ i.succ)) ≫
    pmap4c M (cE σ hσ (n + 1)) =
      pmap4c M (cE σ hσ n) ≫ pmap4c M (Φ.fiber.map ((Arrow.mk a).cechNerve.δ i))
  refine Pi.hom_ext _ _ (fun t => ?_)
  simp only [pmap4c, Category.assoc, Pi.map'_comp_π, Category.comp_id, e]
  erw [Pi.map'_comp_π, Category.comp_id, Pi.map'_comp_π, Category.comp_id]
  rfl
end

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian Simplicial
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
def cech (F : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) {V U : X.Etale} (a : V ⟶ U) : CochainComplex (ModuleCat.{0} Λ) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj ((Arrow.mk a).cechNerve.rightOp ⋙ F)
def CechEx (F : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) {V U : X.Etale} (a : V ⟶ U) : Prop := ∀ n, (cech F a).ExactAt (n + 1)
def Refines {V U : X.Etale} (a : V ⟶ U) (S : Sieve U) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (W : ι → X.Etale) (w : ∀ i, W i ⟶ V), (∀ i, IsOpenImmersion (w i).left) ∧
    (∀ x : V.left, ∃! i, x ∈ Set.range (w i).left) ∧ ∀ i, S (w i ≫ a)

theorem fiber_surj (x : GPt X) {V U : X.Etale} (a : V ⟶ U) [Surjective a.left] :
    Function.Surjective ((Scheme.pointSmallEtale x.x).fiber.map a) := by
  intro u
  let ul : Spec (.of x.Ω) ⟶ U.left := u.left
  obtain ⟨v, hv⟩ := a.left.surjective (ul default)
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed a.left ul v hv
  have hw : l ≫ V.hom = x.x := by
    have h1 : a.left ≫ U.hom = V.hom := e_w a
    have h2 : ul ≫ U.hom = x.x := Over.w u
    rw [← h1, ← Category.assoc, hl]
    exact h2
  refine ⟨Over.homMk l hw, ?_⟩
  apply Over.OverMorphism.ext
  exact hl

theorem cechEx_prod_skyscraper {S : Type} (x : S → GPt X) (M : S → ModuleCat.{0} Λ) (F : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ)
    (p : ∀ s, F ⟶ (Scheme.pointSmallEtale (x s).x).skyscraperPresheaf (M s)) (hp : Nonempty (IsLimit (Fan.mk F p)))
    {V U : X.Etale} (a : V ⟶ U) [Surjective a.left] : CechEx F a := by
  intro n
  let σ : ∀ s, (Scheme.pointSmallEtale (x s).x).fiber.obj U ⟶ (Scheme.pointSmallEtale (x s).x).fiber.obj V :=
    fun s => TypeCat.ofHom (Function.surjInv (fiber_surj (x s) a))
  have hσ : ∀ s, σ s ≫ (Scheme.pointSmallEtale (x s).x).fiber.map a = 𝟙 _ := fun s => by
    ext u
    exact Function.surjInv_eq (fiber_surj (x s) a) u
  exact exact_of_limit ((Arrow.mk a).cechNerve.rightOp ⋙ F)
    (fun s => skyscraperCechObject (Scheme.pointSmallEtale (x s).x) (M s) a) (fun s => Functor.whiskerLeft _ (p s))
    (fun n => isLimitFanMkObjOfIsLimit ((evaluation _ _).obj _) _ _ hp.some)
    (fun s n => skyscraperCechContraction _ (M s) a (σ s) (hσ s) n) (fun s n => skyscraperCechContraction_h0 _ _ a _ (hσ s) n)
    (fun s n i => skyscraperCechContraction_hs _ _ a _ (hσ s) n i) n

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}
def etaleBaseChangeLift (f : X ⟶ Y) {W : X.Etale} {V : Y.Etale} (b : W.left ⟶ V.left) (h : b ≫ eh V = eh W ≫ f) :
    W ⟶ (bcE f).obj V := etaleHomMk ((etaleBaseChange_isPullback f V).lift b (eh W) h) ((etaleBaseChange_isPullback f V).lift_snd _ _ _)
@[reassoc] lemma etaleBaseChangeLift_fst (f : X ⟶ Y) {W : X.Etale} {V : Y.Etale} (b : W.left ⟶ V.left) (h) :
    (etaleBaseChangeLift f b h).left ≫ etaleBaseChangeFst f V = b := (etaleBaseChange_isPullback f V).lift_fst _ _ _
def sec {f : X ⟶ Y} {F : Sh Λ X} {G : Sh Λ Y} (φ : (pb Λ f).obj G ⟶ F) {W : X.Etale} {V : Y.Etale}
    (b : W.left ⟶ V.left) (h : b ≫ eh V = eh W ≫ f) : G.obj.obj (op V) ⟶ F.obj.obj (op W) :=
  ((etalePullbackPushAdj Λ f).homEquiv _ _ φ).hom.app (op V) ≫ F.obj.map (etaleBaseChangeLift f b h).op
section col
variable {J : Type} [SmallCategory J] {F : J ⥤ Sh Λ X} (c : Cocone F)
def IsLocallySurjectiveCocone : Prop := ∀ (W : X.Etale) (s : c.pt.obj.obj (op W)) (x : W.left), ∃ (W' : X.Etale) (p : W' ⟶ W) (j : J)
  (t : (F.obj j).obj.obj (op W')), x ∈ Set.range p.left ∧ (c.ι.app j).hom.app (op W') t = c.pt.obj.map p.op s
def IsLocallyInjectiveCocone : Prop := ∀ (W : X.Etale) (j : J) (s : (F.obj j).obj.obj (op W)), (c.ι.app j).hom.app (op W) s = 0 →
  ∀ x : W.left, ∃ (W' : X.Etale) (p : W' ⟶ W) (k : J) (a : j ⟶ k), x ∈ Set.range p.left ∧
    (F.map a).hom.app (op W') ((F.obj j).obj.map p.op s) = 0
end col
def IsCechExactQuasiCompactSep (F : Sh Λ X) : Prop :=
  ∀ ⦃V U : X.Etale⦄ (a : V ⟶ U), IsQuasiCompactSeparated V.left → IsQuasiCompactSeparated U.left → Surjective a.left → CechEx F.obj a
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

def geomPointOver (x : X) : GPt X where
  Ω := AlgebraicClosure (X.residueField x)
  x := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) ≫
    X.fromSpecResidueField x

lemma geomPointOver_cov (X : SmallScheme₂) : ⋃ x : X, Set.range (geomPointOver x).x = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  refine ⟨x, default, ?_⟩
  show (Spec.map _ ≫ X.fromSpecResidueField x) default = x
  rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

theorem embed4c (F : Sh Λ X) : ∃ (G : Sh Λ X) (ι : F ⟶ G), Mono ι ∧ Injective G ∧
    ∀ ⦃V U : X.Etale⦄ (a : V ⟶ U), Surjective a.left → CechEx G.obj a := by
  have : HasLimitsOfSize.{0, 0} (Sh Λ X) := inferInstance
  have : HasLimitsOfShape (Discrete X) (Sh Λ X) := HasLimitsOfSize.has_limits_of_shape _
  let Φ : X → (X.smallEtaleTopology).Point := fun x => Scheme.pointSmallEtale (geomPointOver x).x
  let I : X → ModuleCat.{0} Λ := fun x => Injective.under ((Φ x).sheafFiber.obj F)
  let j : ∀ x, (Φ x).sheafFiber.obj F ⟶ I x := fun x => Injective.ι _
  let sky : X → Sh Λ X := fun x => (Φ x).skyscraperSheafFunctor.obj (I x)
  have : HasProduct sky := HasLimitsOfShape.has_limit _
  let m : ∀ x, F ⟶ sky x := fun x => ((Φ x).skyscraperSheafAdjunction.homEquiv _ _) (j x)
  have hm : ∀ x, (Φ x).sheafFiber.map (m x) ≫ (Φ x).skyscraperSheafAdjunction.counit.app (I x) = j x := fun x => by
    exact ((Φ x).skyscraperSheafAdjunction.homEquiv_counit (g := m x)).symm.trans (Equiv.symm_apply_apply _ _)
  refine ⟨∏ᶜ sky, Pi.lift m, ?_, ?_, ?_⟩
  · have hP := Scheme.isConservative_pointSmallEtale (fun x : X => (geomPointOver x).x) (geomPointOver_cov X)
    refine @JointlyReflectMonomorphisms.mono _ _ _ _ _ _ (hP.jointlyReflectMonomorphisms (ModuleCat.{0} Λ)) _ _ _ ?_
    rintro ⟨_, ⟨x⟩⟩
    have h1 : Mono ((Φ x).sheafFiber.map (Pi.lift m) ≫ (Φ x).sheafFiber.map (Pi.π sky x) ≫
        (Φ x).skyscraperSheafAdjunction.counit.app (I x)) := by
      rw [← Category.assoc, ← Functor.map_comp, Pi.lift_comp_π, hm]; infer_instance
    exact mono_of_mono _ ((Φ x).sheafFiber.map (Pi.π sky x) ≫ (Φ x).skyscraperSheafAdjunction.counit.app (I x))
  · have : ∀ x, Injective (sky x) := fun x => (Φ x).skyscraperSheafAdjunction.map_injective _ inferInstance
    infer_instance
  · intro V U a ha
    exact cechEx_prod_skyscraper (fun x : X => geomPointOver x) I (∏ᶜ sky).obj (fun x => (Pi.π sky x).hom)
      ⟨isLimitFanMkObjOfIsLimit (sheafToPresheaf _ _) _ _ (productIsProduct sky)⟩ a

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial AlgebraicTopology
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

lemma nat_apply4c {P P' : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ} (φ : P ⟶ P') {A B : X.Etaleᵒᵖ} (f : A ⟶ B) (x : P.obj A) :
    (φ.app B).hom ((P.map f).hom x) = (P'.map f).hom ((φ.app A).hom x) :=
  congrArg (fun h => h.hom x) (φ.naturality f)

lemma map_comp_apply4c (P : X.Etaleᵒᵖ ⥤ ModuleCat.{0} Λ) {A B C : X.Etaleᵒᵖ} (f : A ⟶ B) (g : B ⟶ C) (x : P.obj A) :
    (P.map (f ≫ g)).hom x = (P.map g).hom ((P.map f).hom x) := by
  rw [Functor.map_comp]; rfl

variable {S : ShortComplex (Sh Λ X)} (hS : S.ShortExact)
include hS

theorem shortExact_sections_injective (W : X.Etaleᵒᵖ) : Function.Injective (S.f.hom.app W).hom := by
  have := hS.mono_f
  have : Mono S.f.hom := (sheafToPresheaf _ _).map_mono S.f
  exact (ModuleCat.mono_iff_injective _).1 inferInstance

omit hS in
theorem shortComplex_sections_comp_eq_zero (W : X.Etaleᵒᵖ) (x : S.X₁.obj.obj W) : (S.g.hom.app W).hom ((S.f.hom.app W).hom x) = 0 := by
  have h2 : (S.f ≫ S.g).hom.app W = 0 := by rw [S.zero]; rfl
  exact congrArg (fun h => h.hom x) h2

theorem shortExact_sections_exact (W : X.Etaleᵒᵖ) (x : S.X₂.obj.obj W) (hx : (S.g.hom.app W).hom x = 0) :
    ∃ y, (S.f.hom.app W).hom y = x := by
  have := hS.mono_f
  have h := hS.exact.map_of_mono_of_preservesKernel (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj W) inferInstance
    inferInstance
  exact (ShortComplex.moduleCat_exact_iff _).1 h x hx

theorem sec_surj {U : X.Etale} (hU : ∀ Sv ∈ X.smallEtaleTopology U, ∃ (V : X.Etale) (a : V ⟶ U),
    Surjective a.left ∧ CechEx S.X₁.obj a ∧ Refines a Sv) : Function.Surjective (S.g.hom.app (op U)).hom := by
  intro q
  have : Epi S.g := hS.epi_g
  have : Sheaf.IsLocallySurjective S.g := (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).2 inferInstance
  obtain ⟨V, a, hsurj, hcech, ι, -, W, w, ho, hu, hSv⟩ := hU _ (Presheaf.imageSieve_mem _ S.g.hom q)
  choose t ht using hSv
  obtain ⟨g, hg, -⟩ := sh_glue S.X₂ W w ho hu t
  have hgq : (S.g.hom.app (op V)).hom g = (S.X₃.obj.map a.op).hom q := by
    obtain ⟨_, -, hu3⟩ := sh_glue S.X₃ W w ho hu (fun i => (S.X₃.obj.map (w i ≫ a).op).hom q)
    refine (hu3 _ (fun i => ?_)).trans (hu3 _ (fun i => ?_)).symm
    · rw [← nat_apply4c]; exact (congrArg _ (hg i)).trans (ht i)
    · rw [← map_comp_apply4c]; rfl
  let N := (Arrow.mk a).cechNerve
  let i := Functor.whiskerLeft N.rightOp S.f.hom
  let p := Functor.whiskerLeft N.rightOp S.g.hom
  let g₀ := (S.X₂.obj.map (WidePullback.π (fun _ : Fin 1 => a) 0).op).hom g
  have hpg₀ : (p.app ⦋0⦌).hom g₀ = (S.X₃.obj.map (WidePullback.base (fun _ : Fin 1 => a)).op).hom q := by
    show (S.g.hom.app _).hom ((S.X₂.obj.map _).hom g) = _
    rw [nat_apply4c, hgq, ← map_comp_apply4c, ← op_comp, WidePullback.π_arrow]
  have hb : ∀ j : Fin 2, (S.X₃.obj.map (N.δ j).op).hom ((S.X₃.obj.map
      (WidePullback.base (fun _ : Fin 1 => a)).op).hom q) =
        (S.X₃.obj.map (WidePullback.base (fun _ : Fin 2 => a)).op).hom q := fun j => by
    rw [← map_comp_apply4c, ← op_comp, cechNerve_face_comp_base]
  have hd : (p.app ⦋1⦌).hom ((AlternatingCofaceMapComplex.objD (N.rightOp ⋙ S.X₂.obj) 0).hom g₀) = 0 := by
    refine (objD_nat p 0 g₀).trans ?_
    rw [hpg₀]
    refine (objD_zero _ _).trans ?_
    exact sub_eq_zero.2 ((hb 0).trans (hb 1).symm)
  obtain ⟨g', hg'0, hg'p⟩ := alternatingCoface_exists_cocycle_zero i p (fun n => shortExact_sections_injective hS _) (fun n x => shortComplex_sections_comp_eq_zero _ _)
    (fun n x hx => shortExact_sections_exact hS _ x hx) (hcech 0) g₀ hd
  have hg'1 := (objD_zero _ g').symm.trans hg'0
  rw [sub_eq_zero] at hg'1
  obtain ⟨g'', hg'', -⟩ := sh_desc S.X₂ a g' hg'1
  obtain ⟨_, -, huQ⟩ := sh_desc S.X₃ a _ ((hb 0).trans (hb 1).symm)
  refine ⟨g'', (huQ _ ?_).trans (huQ _ rfl).symm⟩
  refine (nat_apply4c S.g.hom _ g'').symm.trans ?_
  rw [hg'']
  exact hg'p.trans hpg₀

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y Z : SmallScheme₂} {f : X ⟶ Y} {F F' : Sh Λ X} {G G' : Sh Λ Y}
theorem etaleBaseChangeLift_self₂ (V : Y.Etale) : etaleBaseChangeLift f (etaleBaseChangeFst f V) (etaleBaseChange_isPullback f V).w = 𝟙 _ :=
  e_ext (etaleBaseChange_hom_ext f ((etaleBaseChangeLift_fst ..).trans (Category.id_comp _).symm) ((e_w _).trans (e_w _).symm))
theorem etaleBaseChangeLift_ext {W : X.Etale} {V : Y.Etale} {p q : W ⟶ (bcE f).obj V}
    (h : p.left ≫ etaleBaseChangeFst f V = q.left ≫ etaleBaseChangeFst f V) : p = q :=
  e_ext (etaleBaseChange_hom_ext f h ((e_w _).trans (e_w _).symm))
def adjointOnSections (φ : (pb Λ f).obj G ⟶ F) (V : Y.Etale) : G.obj.obj (op V) ⟶ F.obj.obj (op ((bcE f).obj V)) :=
  ((etalePullbackPushAdj Λ f).homEquiv _ _ φ).hom.app (op V)
variable {W W' : X.Etale} {V V' : Y.Etale}
theorem sec_eq (φ : (pb Λ f).obj G ⟶ F) (b : W.left ⟶ V.left) (h) :
    sec φ b h = adjointOnSections φ V ≫ F.obj.map (etaleBaseChangeLift f b h).op := rfl
theorem adjointOnSections_naturality (φ : (pb Λ f).obj G ⟶ F) (q : V ⟶ V') :
    G.obj.map q.op ≫ adjointOnSections φ V = adjointOnSections φ V' ≫ F.obj.map ((bcE f).map q).op :=
  ((etalePullbackPushAdj Λ f).homEquiv _ _ φ).hom.naturality q.op
theorem adjointOnSections_comp (φ : (pb Λ f).obj G ⟶ F) (g : F ⟶ F') (V) :
    adjointOnSections (φ ≫ g) V = adjointOnSections φ V ≫ g.hom.app (op ((bcE f).obj V)) :=
  congrArg (fun t => t.hom.app (op V)) ((etalePullbackPushAdj Λ f).homEquiv_naturality_right φ g)
theorem adjointOnSections_map_comp (φ : (pb Λ f).obj G ⟶ F) (g : G' ⟶ G) (V) :
    adjointOnSections ((pb Λ f).map g ≫ φ) V = g.hom.app (op V) ≫ adjointOnSections φ V :=
  congrArg (fun t => t.hom.app (op V)) ((etalePullbackPushAdj Λ f).homEquiv_naturality_left g φ)
theorem sec_fst (φ : (pb Λ f).obj G ⟶ F) (V : Y.Etale) :
    sec φ (etaleBaseChangeFst f V) (etaleBaseChange_isPullback f V).w = adjointOnSections φ V := by
  rw [sec_eq, etaleBaseChangeLift_self₂, op_id, F.obj.map_id, Category.comp_id]
theorem sec_ext {φ φ' : (pb Λ f).obj G ⟶ F}
    (h : ∀ V, sec φ (etaleBaseChangeFst f V) (etaleBaseChange_isPullback f V).w = sec φ' (etaleBaseChangeFst f V) (etaleBaseChange_isPullback f V).w) : φ = φ' := by
  apply ((etalePullbackPushAdj Λ f).homEquiv _ _).injective
  refine Sheaf.hom_ext (NatTrans.ext (funext fun V => ?_))
  exact (sec_fst φ V.unop).symm.trans ((h V.unop).trans (sec_fst φ' V.unop))
theorem sec_post (φ : (pb Λ f).obj G ⟶ F) (g : F ⟶ F') (b : W.left ⟶ V.left) (h) :
    sec (φ ≫ g) b h = sec φ b h ≫ g.hom.app (op W) := by
  rw [sec_eq, sec_eq, adjointOnSections_comp, Category.assoc, Category.assoc, g.hom.naturality]
theorem sec_pre (φ : (pb Λ f).obj G ⟶ F) (g : G' ⟶ G) (b : W.left ⟶ V.left) (h) :
    sec ((pb Λ f).map g ≫ φ) b h = g.hom.app (op V) ≫ sec φ b h := by
  rw [sec_eq, sec_eq, adjointOnSections_map_comp, Category.assoc]
theorem sec_W (φ : (pb Λ f).obj G ⟶ F) (b : W.left ⟶ V.left) (h) (p : W' ⟶ W) (b') (h') (hb : p.left ≫ b = b') :
    sec φ b h ≫ F.obj.map p.op = sec φ b' h' := by
  have : p ≫ etaleBaseChangeLift f b h = etaleBaseChangeLift f b' h' :=
    etaleBaseChangeLift_ext (by rw [e_comp_left, Category.assoc, etaleBaseChangeLift_fst, etaleBaseChangeLift_fst, hb])
  rw [sec_eq, sec_eq, Category.assoc, ← F.obj.map_comp, ← op_comp, this]
theorem sec_V (φ : (pb Λ f).obj G ⟶ F) (b : W.left ⟶ V.left) (h) (q : V ⟶ V') (b') (h') (hb : b ≫ q.left = b') :
    G.obj.map q.op ≫ sec φ b h = sec φ b' h' := by
  have : etaleBaseChangeLift f b h ≫ (bcE f).map q = etaleBaseChangeLift f b' h' :=
    etaleBaseChangeLift_ext (by rw [e_comp_left, Category.assoc, etaleBaseChange_map_fst, etaleBaseChangeLift_fst_assoc, etaleBaseChangeLift_fst, hb])
  rw [sec_eq, sec_eq, ← Category.assoc, adjointOnSections_naturality, Category.assoc, ← F.obj.map_comp, ← op_comp, this]
theorem adjointOnSections_homEquiv_symm (g : G ⟶ (push Λ f).obj F) (V) :
    adjointOnSections (((etalePullbackPushAdj Λ f).homEquiv _ _).symm g) V = g.hom.app (op V) :=
  congrArg (fun t => t.hom.app (op V)) (((etalePullbackPushAdj Λ f).homEquiv _ _).apply_symm_apply g)
def pullbackPushCounit (f : X ⟶ Y) (F : Sh Λ X) : (pb Λ f).obj ((push Λ f).obj F) ⟶ F := ((etalePullbackPushAdj Λ f).homEquiv _ _).symm (𝟙 _)
theorem sec_counit (b : W.left ⟶ V.left) (h) : sec (pullbackPushCounit f F) b h = F.obj.map (etaleBaseChangeLift f b h).op :=
  (congrArg (· ≫ F.obj.map (etaleBaseChangeLift f b h).op) (adjointOnSections_homEquiv_symm (𝟙 _) V)).trans (Category.id_comp _)
section abs
variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : B ⥤ C} {R₂ : C ⥤ B}
  {L : A ⥤ C} {R : C ⥤ A} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a : L ⊣ R) (e : L₁ ⋙ L₂ ≅ L) (e' : R ⟶ R₂ ⋙ R₁)
theorem conj_homEquiv (h : conjugateEquiv a (a₁.comp a₂) e.hom = e') {x : A} {y : B} {z : C}
    (β : L₁.obj x ⟶ y) (α : L₂.obj y ⟶ z) :
    a.homEquiv _ _ (e.inv.app x ≫ L₂.map β ≫ α) ≫ e'.app z = a₁.homEquiv _ _ β ≫ R₁.map (a₂.homEquiv _ _ α) := by
  have h1 := unit_conjugateEquiv a (a₁.comp a₂) e.hom x
  rw [h] at h1
  have h2 := a₂.unit.naturality β
  simp only [Functor.id_map, Functor.comp_map] at h2
  simp only [Adjunction.homEquiv_unit, Category.assoc]
  rw [e'.naturality, ← Category.assoc, h1, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc,
    Adjunction.comp_unit_app]
  have h3 := congrArg R₁.map h2
  simp only [Functor.map_comp] at h3
  simp [reassoc_of% h3]
end abs
theorem sec_comp {g : Y ⟶ Z} {H : Sh Λ Z} (α : (pb Λ f).obj G ⟶ F) (β : (pb Λ g).obj H ⟶ G) {fg} (e : f ≫ g = fg)
    {U : Z.Etale} (b₁ : W.left ⟶ V.left) (h₁) (b₂ : V.left ⟶ U.left) (h₂) (b) (h') (hb : b₁ ≫ b₂ = b) :
    sec β b₂ h₂ ≫ sec α b₁ h₁ = sec ((pbComp Λ f g fg e).inv.app H ≫ (pb Λ f).map β ≫ α) b h' := by
  have h := conj_homEquiv (etalePullbackPushAdj Λ g) (etalePullbackPushAdj Λ f) (etalePullbackPushAdj Λ fg) _ _ (conj_pbComp Λ f g fg e) β α
  have h2 : adjointOnSections ((pbComp Λ f g fg e).inv.app H ≫ (pb Λ f).map β ≫ α) U ≫
      F.obj.map ((etaleBaseChangeCompIso f g fg e).hom.app U).op = adjointOnSections β U ≫ adjointOnSections α ((bcE g).obj U) :=
    congrArg (fun t => t.hom.app (op U)) h
  have h3 : etaleBaseChangeLift f b₁ h₁ ≫ (bcE f).map (etaleBaseChangeLift g b₂ h₂) ≫ (etaleBaseChangeCompIso f g fg e).hom.app U = etaleBaseChangeLift fg b h' :=
    etaleBaseChangeLift_ext (by
    rw [etaleBaseChangeLift_fst, ← hb]
    refine (Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans
      (congrArg _ (etaleBaseChangeCompIso_hom_fst f g fg e U)))).trans ?_)
    rw [etaleBaseChange_map_fst_assoc, etaleBaseChangeLift_fst_assoc, etaleBaseChangeLift_fst])
  have h4 := adjointOnSections_naturality α (etaleBaseChangeLift g b₂ h₂)
  rw [sec_eq, sec_eq, sec_eq, ← h3, op_comp, op_comp, F.obj.map_comp, F.obj.map_comp, Category.assoc,
    reassoc_of% h4]
  simp only [← Category.assoc]
  exact congrArg (· ≫ _) (congrArg (· ≫ _) h2.symm)
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
namespace LB
universe w v
variable {C D : Type*} [Category* C] [Category* D] {K : GrothendieckTopology D}
  (Φ : GrothendieckTopology.Point.{w} K) (G : C ⥤ D) [RepresentablyFlat G] {J : GrothendieckTopology C}
  (hG : CoverPreserving J K G) [InitiallySmall (G ⋙ Φ.fiber).Elements]
  (A : Type*) [Category.{v} A] [HasProducts.{w} A] [Functor.IsContinuous G J K]
  [(G.sheafPushforwardContinuous A J K).IsRightAdjoint] [HasColimitsOfSize.{w, w} A]

theorem germ_comapIso (F : Sheaf J A) (X : C) (e : (G ⋙ Φ.fiber).obj X) :
    (Φ.comap G hG).toPresheafFiber X e F.obj ≫ ((Φ.sheafFiberComapIso G hG A).hom.app F) =
      ((G.sheafAdjunctionContinuous A J K).unit.app F).hom.app (op X) ≫
        Φ.toPresheafFiber (G.obj X) e ((G.sheafPullback A J K).obj F).obj := by
  rw [GrothendieckTopology.Point.sheafFiberComapIso_hom_app]
  simp
  have hc : ∀ M : A, ((Φ.comap G hG).skyscraperSheafAdjunction (A := A)).counit.app M =
      (((Φ.comap G hG).skyscraperSheafAdjunction (A := A)).homEquiv _ M).symm (𝟙 _) := by
    intro M; simp [Adjunction.homEquiv_counit]
  have hu : ∀ P : Sheaf K A, (Φ.skyscraperSheafAdjunction (A := A)).unit.app P =
      ((Φ.skyscraperSheafAdjunction (A := A)).homEquiv P _) (𝟙 _) := by
    intro P; simp [Adjunction.homEquiv_unit]
  rw [hc, hu]
  simp only [GrothendieckTopology.Point.sheafFiber, Functor.comp_map]
  erw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc,
    GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  simp [GrothendieckTopology.Point.skyscraperSheafFunctorCompSheafPushforwardContinuous]
  congr 1
  have h1 : ∀ (S : Sheaf J A) (M : A) (g : S ⟶ (Φ.comap G hG).skyscraperSheaf M),
      (Φ.comap G hG).toPresheafFiber X e S.obj ≫ (((Φ.comap G hG).skyscraperSheafAdjunction.homEquiv S M).symm g)
        = g.hom.app (op X) ≫ Pi.π _ e := fun S M g => by
    simp only [GrothendieckTopology.Point.skyscraperSheafAdjunction, Functor.FullyFaithful.homEquiv,
      Adjunction.mkOfHomEquiv_homEquiv]
    exact (Φ.comap G hG).toPresheafFiber_skyscraperPresheafHomEquiv_symm g.hom X e
  have h2 : ∀ (S : Sheaf K A) (M : A) (f : Φ.sheafFiber.obj S ⟶ M) (Y : D) (y : Φ.fiber.obj Y),
      ((Φ.skyscraperSheafAdjunction.homEquiv S M) f).hom.app (op Y) ≫ Pi.π _ y =
        Φ.toPresheafFiber Y y S.obj ≫ f := fun S M f Y y => by
    simp only [GrothendieckTopology.Point.skyscraperSheafAdjunction, Functor.FullyFaithful.homEquiv,
      Adjunction.mkOfHomEquiv_homEquiv]
    exact Φ.skyscraperPresheafHomEquiv_app_π f Y y
  erw [h1, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp]
  exact (h2 _ _ _ _ _).trans (Category.comp_id _)
end LB
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

lemma etaleBaseChangeLift_comp (f : X ⟶ Y) {W W' : X.Etale} {V V' : Y.Etale} (p : W' ⟶ W) (q : V' ⟶ V)
    (b : W.left ⟶ V.left) (h : b ≫ eh V = eh W ≫ f) (b' : W'.left ⟶ V'.left)
    (h' : b' ≫ eh V' = eh W' ≫ f) (hc : b' ≫ q.left = p.left ≫ b) :
    etaleBaseChangeLift f b' h' ≫ (bcE f).map q = p ≫ etaleBaseChangeLift f b h := by
  apply e_ext; apply etaleBaseChange_hom_ext
  · simp only [e_comp_left, Category.assoc, etaleBaseChange_map_fst, etaleBaseChangeLift_fst_assoc, etaleBaseChangeLift_fst, hc]
  · simp only [e_comp_left, Category.assoc, e_w]

lemma lb_sec_res_hom {f : X ⟶ Y} {F : Sh Λ X} {G : Sh Λ Y} (φ : (pb Λ f).obj G ⟶ F) {W W' : X.Etale}
    {V V' : Y.Etale} (p : W' ⟶ W) (q : V' ⟶ V) (b : W.left ⟶ V.left) (h : b ≫ eh V = eh W ≫ f)
    (b' : W'.left ⟶ V'.left) (h' : b' ≫ eh V' = eh W' ≫ f) (hc : b' ≫ q.left = p.left ≫ b) :
    G.obj.map q.op ≫ sec φ b' h' = sec φ b h ≫ F.obj.map p.op := by
  unfold sec
  have := ((etalePullbackPushAdj Λ f).homEquiv _ _ φ).hom.naturality q.op
  erw [← Category.assoc, this, Category.assoc, Category.assoc]
  exact congrArg (fun g => (((etalePullbackPushAdj Λ f).homEquiv G F) φ).hom.app (op V) ≫ g) (map_two F.obj (etaleBaseChangeLift_comp f p q b h b' h' hc))

lemma lb_sec_res {f : X ⟶ Y} {F : Sh Λ X} {G : Sh Λ Y} (φ : (pb Λ f).obj G ⟶ F) {W W' : X.Etale}
    {V V' : Y.Etale} (p : W' ⟶ W) (q : V' ⟶ V) (b : W.left ⟶ V.left) (h : b ≫ eh V = eh W ≫ f)
    (b' : W'.left ⟶ V'.left) (h' : b' ≫ eh V' = eh W' ≫ f) (hc : b' ≫ q.left = p.left ≫ b)
    (t : G.obj.obj (op V)) : sec φ b' h' (G.obj.map q.op t) = F.obj.map p.op (sec φ b h t) := by
  rw [← ConcreteCategory.comp_apply, lb_sec_res_hom φ p q b h b' h' hc, ConcreteCategory.comp_apply]

lemma lb_sec_unit {f : X ⟶ Y} (G : Sh Λ Y) {W : X.Etale} {V : Y.Etale} (b : W.left ⟶ V.left)
    (h : b ≫ eh V = eh W ≫ f) : sec (𝟙 ((pb Λ f).obj G)) b h =
      ((etalePullbackPushAdj Λ f).unit.app G).hom.app (op V) ≫ ((pb Λ f).obj G).obj.map (etaleBaseChangeLift f b h).op := by
  simp [sec, Adjunction.homEquiv_unit]

theorem lb_zero_of_local (F : Sh Λ X) {U : X.Etale} (s : F.obj.obj (op U))
    (h : ∀ x : U.left, ∃ (U' : X.Etale) (p : U' ⟶ U), x ∈ Set.range p.left ∧ F.obj.map p.op s = 0) :
    s = 0 := by
  choose U' p hx hp using h
  refine Sheaf.isSeparated F _ (Sieve.ofArrows _ p) ?_ s 0 ?_
  · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, hx x⟩
  · intro Z g hg
    obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hg
    rw [map_zero, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hp, map_zero]

abbrev geomPointField (T : SmallScheme₂) (x : T) : Type := AlgebraicClosure (T.residueField x)
def geomPointMap (T : SmallScheme₂) (x : T) : Spec (.of (geomPointField T x)) ⟶ T :=
  Spec.map (CommRingCat.ofHom (algebraMap (T.residueField x) (geomPointField T x))) ≫ T.fromSpecResidueField x
lemma geomPointMap_default (T : SmallScheme₂) (x : T) : geomPointMap T x default = x := by
  simp only [geomPointMap, Scheme.Hom.comp_apply]; exact Scheme.fromSpecResidueField_apply x _
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

lemma lb_sec_affine (f : X ⟶ Y) (G : Sh Λ Y) {U : X.Etale} {V : Y.Etale} (b : U.left ⟶ V.left)
    (h : b ≫ eh V = eh U ≫ f) (t : G.obj.obj (op V)) (u : U.left) :
    ∃ (U0 : X.Etale) (p0 : U0 ⟶ U) (V0 : Y.Etale) (_ : IsAffine V0.left) (b0 : U0.left ⟶ V0.left)
      (h0 : b0 ≫ eh V0 = eh U0 ≫ f) (t0 : G.obj.obj (op V0)), u ∈ Set.range p0.left ∧
      sec (𝟙 _) b0 h0 t0 = ((pb Λ f).obj G).obj.map p0.op (sec (𝟙 _) b h t) := by
  obtain ⟨O, hO, hbO, -⟩ := exists_isAffineOpen_mem_and_subset (x := b u) (U := ⊤) trivial
  let V0 : Y.Etale := Scheme.Etale.mk (O.ι ≫ eh V)
  let q : V0 ⟶ V := etaleHomMk O.ι rfl
  let P := b ⁻¹ᵁ O
  let U0 : X.Etale := Scheme.Etale.mk (P.ι ≫ eh U)
  let p0 : U0 ⟶ U := etaleHomMk P.ι rfl
  have hr : b.resLE O P le_rfl ≫ O.ι = P.ι ≫ b := Scheme.Hom.resLE_comp_ι b le_rfl
  have h0 : b.resLE O P le_rfl ≫ eh V0 = eh U0 ≫ f := by
    show _ ≫ O.ι ≫ eh V = (P.ι ≫ eh U) ≫ f
    rw [← Category.assoc, hr, Category.assoc, h, Category.assoc]
  refine ⟨U0, p0, V0, hO, b.resLE O P le_rfl, h0, G.obj.map q.op t, ?_, ?_⟩
  · show u ∈ Set.range P.ι
    rw [Scheme.Opens.range_ι]; exact hbO
  · exact lb_sec_res (𝟙 _) p0 q b h _ h0 hr t

lemma etaleBaseChangeLift_self (f : X ⟶ Y) {U : X.Etale} {V : Y.Etale} (r : U ⟶ (bcE f).obj V) :
    etaleBaseChangeLift f (r.left ≫ etaleBaseChangeFst f V) (by rw [Category.assoc, (etaleBaseChange_isPullback f V).w, ← Category.assoc, e_w]) = r := by
  apply e_ext; apply etaleBaseChange_hom_ext
  · rw [etaleBaseChangeLift_fst]
  · rw [e_w, e_w]
theorem pullback_section_locally_surjective (f : X ⟶ Y) (G : Sh Λ Y) (W : X.Etale) (s : ((pb Λ f).obj G).obj.obj (op W)) (x : W.left) :
    ∃ (W' : X.Etale) (p : W' ⟶ W) (V : Y.Etale) (_ : IsAffine V.left) (b : W'.left ⟶ V.left) (h : b ≫ eh V = eh W' ≫ f)
      (t : G.obj.obj (op V)), x ∈ Set.range p.left ∧ sec (𝟙 _) b h t = ((pb Λ f).obj G).obj.map p.op s := by
  let Φ := Scheme.pointSmallEtale (geomPointMap W.left x ≫ eh W)
  let e0 : Φ.fiber.obj W := Over.homMk (geomPointMap W.left x) rfl
  let ι := (Φ.sheafFiberComapIso (bcE f) (etaleBaseChange_coverPreserving f) (ModuleCat.{0} Λ)).app G
  obtain ⟨V, e, t, ht⟩ := (Φ.comap (bcE f) (etaleBaseChange_coverPreserving f)).toPresheafFiber_jointly_surjective
    (ι.inv (Φ.toPresheafFiber W e0 ((pb Λ f).obj G).obj s))
  have h1 : Φ.toPresheafFiber W e0 ((pb Λ f).obj G).obj s = Φ.toPresheafFiber ((bcE f).obj V) e
      ((pb Λ f).obj G).obj (((etalePullbackPushAdj Λ f).unit.app G).hom.app (op V) t) := by
    have := congrArg (fun g => g t) (LB.germ_comapIso Φ (bcE f) (etaleBaseChange_coverPreserving f) (ModuleCat.{0} Λ) G V e)
    refine Eq.trans ?_ this
    refine (Iso.inv_hom_id_apply ι _).symm.trans ?_
    rw [← ht]; rfl
  let a : Φ.fiber.Elements := Φ.fiber.elementsMk W e0
  let c : Φ.fiber.Elements := Φ.fiber.elementsMk ((bcE f).obj V) e
  let ml := IsCofiltered.minToLeft a c
  let mr := IsCofiltered.minToRight a c
  have h2 : Φ.toPresheafFiber _ (IsCofiltered.min a c).2 ((pb Λ f).obj G).obj (((pb Λ f).obj G).obj.map ml.1.op s) =
      Φ.toPresheafFiber _ (IsCofiltered.min a c).2 ((pb Λ f).obj G).obj
        (((pb Λ f).obj G).obj.map mr.1.op (((etalePullbackPushAdj Λ f).unit.app G).hom.app (op V) t)) := by
    erw [GrothendieckTopology.Point.toPresheafFiber_w_apply, GrothendieckTopology.Point.toPresheafFiber_w_apply,
      ml.2, mr.2]
    exact h1
  obtain ⟨U', g, u, hu, hg⟩ := (GrothendieckTopology.Point.toPresheafFiber_eq_iff' _ _ _ _ _).1 h2
  let p : U' ⟶ W := g ≫ ml.1
  let r : U' ⟶ (bcE f).obj V := g ≫ mr.1
  have hb : (r.left ≫ etaleBaseChangeFst f V) ≫ eh V = eh U' ≫ f := by
    rw [Category.assoc, (etaleBaseChange_isPullback f V).w, ← Category.assoc, e_w]
  have hs : sec (𝟙 ((pb Λ f).obj G)) (r.left ≫ etaleBaseChangeFst f V) hb t = ((pb Λ f).obj G).obj.map p.op s := by
    have e1 := congrArg (fun k => k t) (lb_sec_unit (Λ := Λ) (f := f) G (r.left ≫ etaleBaseChangeFst f V) hb)
    refine e1.trans ?_
    simp only [etaleBaseChangeLift_self]
    simp only [p, r, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] at hg ⊢
    exact hg.symm
  have hx : u.left ≫ p.left = geomPointMap W.left x := by
    have : Φ.fiber.map p u = e0 := by
      simp only [p, Functor.map_comp_apply, hu]; exact ml.2
    exact congrArg CommaMorphism.left this
  obtain ⟨U0, p0, V0, hV0, b0, h0, t0, ⟨z, hz⟩, hs0⟩ :=
    lb_sec_affine f G (r.left ≫ etaleBaseChangeFst f V) hb t (u.left (default : Spec (.of (geomPointField W.left x))))
  refine ⟨U0, p0 ≫ p, V0, hV0, b0, h0, t0, ⟨z, ?_⟩, ?_⟩
  · have := congrArg (fun k => k (default : Spec (.of (geomPointField W.left x)))) hx
    show p.left (p0.left z) = x
    rw [hz]; exact this.trans (geomPointMap_default _ _)
  · rw [hs0, hs]; simp only [p, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂}

lemma lb_germ_sec (f : X ⟶ Y) (G : Sh Λ Y) {W : X.Etale} {V : Y.Etale} (b : W.left ⟶ V.left)
    (h : b ≫ eh V = eh W ≫ f) {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X)
    (e0 : (Scheme.pointSmallEtale s).fiber.obj W) (t : G.obj.obj (op V)) :
    (Scheme.pointSmallEtale s).toPresheafFiber W e0 ((pb Λ f).obj G).obj (sec (𝟙 _) b h t) =
    ((Scheme.pointSmallEtale s).sheafFiberComapIso (bcE f) (etaleBaseChange_coverPreserving f) (ModuleCat.{0} Λ)).hom.app G
      (((Scheme.pointSmallEtale s).comap (bcE f) (etaleBaseChange_coverPreserving f)).toPresheafFiber V
        ((Scheme.pointSmallEtale s).fiber.map (etaleBaseChangeLift f b h) e0) G.obj t) := by
  have e1 : sec (𝟙 ((pb Λ f).obj G)) b h t =
      ((pb Λ f).obj G).obj.map (etaleBaseChangeLift f b h).op (((etalePullbackPushAdj Λ f).unit.app G).hom.app (op V) t) := by
    rw [lb_sec_unit]; rfl
  rw [e1]
  erw [GrothendieckTopology.Point.toPresheafFiber_w_apply]
  have := congrArg (fun g => g t) (LB.germ_comapIso (Scheme.pointSmallEtale s) (bcE f) (etaleBaseChange_coverPreserving f)
    (ModuleCat.{0} Λ) G V ((Scheme.pointSmallEtale s).fiber.map (etaleBaseChangeLift f b h) e0))
  exact this.symm

theorem pullback_section_locally_injective (f : X ⟶ Y) (G : Sh Λ Y) {W : X.Etale} {V : Y.Etale} (b : W.left ⟶ V.left)
    (h : b ≫ eh V = eh W ≫ f) (t : G.obj.obj (op V)) (ht : sec (𝟙 ((pb Λ f).obj G)) b h t = 0) (x : W.left) :
    ∃ (V' : Y.Etale) (q : V' ⟶ V), b x ∈ Set.range q.left ∧ G.obj.map q.op t = 0 := by
  let Φ := Scheme.pointSmallEtale (geomPointMap W.left x ≫ eh W)
  let e0 : Φ.fiber.obj W := Over.homMk (geomPointMap W.left x) rfl
  have h1 := (lb_germ_sec (Λ := Λ) f G b h _ e0 t).symm.trans (by rw [ht, map_zero])
  have h2 : ((Φ.comap (bcE f) (etaleBaseChange_coverPreserving f)).toPresheafFiber V (Φ.fiber.map (etaleBaseChangeLift f b h) e0) G.obj) t =
      ((Φ.comap (bcE f) (etaleBaseChange_coverPreserving f)).toPresheafFiber V (Φ.fiber.map (etaleBaseChangeLift f b h) e0) G.obj) 0 := by
    rw [map_zero]
    exact (Iso.toLinearEquiv ((Φ.sheafFiberComapIso (bcE f) (etaleBaseChange_coverPreserving f) (ModuleCat.{0} Λ)).app G)).injective
      (h1.trans (map_zero _).symm)
  obtain ⟨V', q, y, hy, hq⟩ := (GrothendieckTopology.Point.toPresheafFiber_eq_iff' _ _ _ _ _).1 h2
  rw [map_zero] at hq
  refine ⟨V', q, ⟨etaleBaseChangeFst f V' (y.left (default : Spec (.of (geomPointField W.left x)))), ?_⟩, hq⟩
  have hl : y.left ≫ ((bcE f).map q).left = geomPointMap W.left x ≫ (etaleBaseChangeLift f b h).left :=
    congrArg CommaMorphism.left hy
  have := congrArg (fun g => (g ≫ etaleBaseChangeFst f V) (default : Spec (.of (geomPointField W.left x)))) hl
  simp only [Category.assoc, etaleBaseChangeLift_fst, Scheme.Hom.comp_apply, geomPointMap_default] at this
  have this' : etaleBaseChangeFst f V (((bcE f).map q).left (y.left (default : Spec (.of (geomPointField W.left x))))) = b x := this
  have k := congrArg (fun g => g (y.left (default : Spec (.of (geomPointField W.left x))))) (etaleBaseChange_map_fst f q)
  simp only [Scheme.Hom.comp_apply] at k
  exact k.symm.trans this'
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

def etaleGeomPoint (W : X.Etale) (x : W.left) : Spec (.of (AlgebraicClosure (W.left.residueField x))) ⟶ W.left :=
  Spec.map (CommRingCat.ofHom (algebraMap (W.left.residueField x) (AlgebraicClosure (W.left.residueField x)))) ≫
    W.left.fromSpecResidueField x
lemma etaleGeomPoint_apply (W : X.Etale) (x : W.left) (z) : etaleGeomPoint W x z = x := by
  rw [etaleGeomPoint, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
def smallEtaleSitePoint (W : X.Etale) (x : W.left) := Scheme.pointSmallEtale (etaleGeomPoint W x ≫ eh W)
def etaleGeomFiberPoint (W : X.Etale) (x : W.left) : (smallEtaleSitePoint W x).fiber.obj W := Over.homMk (etaleGeomPoint W x) rfl
lemma mem_range_of_fiber_map_eq {W W' : X.Etale} {x : W.left} (p : W' ⟶ W) (w' : (smallEtaleSitePoint W x).fiber.obj W')
    (h : (smallEtaleSitePoint W x).fiber.map p w' = etaleGeomFiberPoint W x) : x ∈ Set.range p.left := by
  let q : Spec (.of (AlgebraicClosure (W.left.residueField x))) ⟶ W'.left := w'.left
  have e : q ≫ p.left = etaleGeomPoint W x := congrArg (fun a => CommaMorphism.left a) h
  exact ⟨q default, by rw [← Scheme.Hom.comp_apply, e, etaleGeomPoint_apply]⟩

theorem sec_zero_of_local (F : Sh Λ X) (W : X.Etale) (s : F.obj.obj (op W))
    (h : ∀ x : W.left, ∃ (W' : X.Etale) (p : W' ⟶ W), x ∈ Set.range p.left ∧ F.obj.map p.op s = 0) : s = 0 := by
  choose V p hx hp using h
  have hS : Sieve.ofArrows V p ∈ X.smallEtaleTopology W := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, hx x⟩
  refine F.isSeparated _ _ hS s 0 ?_
  rintro Y f ⟨Z, g, _, ⟨i⟩, rfl⟩
  simp [hp]

variable {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Sh Λ X} (c : Cocone F)
theorem isLocallySurjectiveCocone_of_isColimit (hc : IsColimit c) : IsLocallySurjectiveCocone c := fun W s x => by
  obtain ⟨W', p, w', j, t, hw, ht⟩ := exists_section_lift_at_point (smallEtaleSitePoint W x) hc W (etaleGeomFiberPoint W x) s
  exact ⟨W', p, j, t, mem_range_of_fiber_map_eq p w' hw, ht⟩
theorem isLocallyInjectiveCocone_of_isColimit (hc : IsColimit c) : IsLocallyInjectiveCocone c := fun W j s hs x => by
  obtain ⟨W', p, w', k, a, hw, h⟩ := exists_map_eq_zero_at_point (smallEtaleSitePoint W x) hc W (etaleGeomFiberPoint W x) j s hs
  exact ⟨W', p, k, a, mem_range_of_fiber_map_eq p w' hw, h⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

lemma lc_cov {W : X.Etale} (S : Sieve W)
    (h : ∀ x : W.left, ∃ (W' : X.Etale) (p : W' ⟶ W), x ∈ Set.range p.left ∧ S p) : S ∈ X.smallEtaleTopology W := by
  choose V p hx hp using h
  refine GrothendieckTopology.superset_covering _ ?_ ((Scheme.ofArrows_mem_smallEtaleTopology_iff p).2
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, hx x⟩))
  rintro Y f ⟨Z, g, _, ⟨i⟩, rfl⟩
  exact S.downward_closed (hp i) g

variable {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Sh Λ X} (c : Cocone F)

lemma lc_desc_ι {V : X.Etale} (j : J) (t : (F.obj j).obj.obj (op V)) :
    (colimit.desc F c).hom.app (op V) ((colimit.ι F j).hom.app (op V) t) = (c.ι.app j).hom.app (op V) t :=
  congrArg (fun φ => φ.hom.app (op V) t) (colimit.ι_desc c j)
lemma lc_ι_map {V : X.Etale} {j k : J} (a : j ⟶ k) (t : (F.obj j).obj.obj (op V)) :
    (colimit.ι F k).hom.app (op V) ((F.map a).hom.app (op V) t) = (colimit.ι F j).hom.app (op V) t :=
  congrArg (fun φ => φ.hom.app (op V) t) (colimit.w F a)

theorem isColimit_of_loc (h₁ : IsLocallySurjectiveCocone c) (h₂ : IsLocallyInjectiveCocone c) : Nonempty (IsColimit c) := by
  have : IsIso ((colimit.isColimit F).desc c) := by
    refine (Sheaf.isLocallyBijective_iff_isIso (colimit.desc F c)).1 ⟨?_, ?_⟩
    · constructor
      intro W a b hab
      apply lc_cov
      intro x
      obtain ⟨W', p, j, t, hx, ht⟩ := isLocallySurjectiveCocone_of_isColimit _ (colimit.isColimit F) W.unop (a - b) x
      obtain ⟨x', rfl⟩ := hx
      replace ht : (colimit.ι F j).hom.app (op W') t = (colimit F).obj.map p.op (a - b) := ht
      have h0 : (c.ι.app j).hom.app (op W') t = 0 := by
        rw [← lc_desc_ι, ht, NatTrans.naturality_apply, map_sub, hab, sub_self, map_zero]
      obtain ⟨W'', q, k, a', ⟨y, rfl⟩, hz⟩ := h₂ W' j t h0 x'
      refine ⟨W'', q ≫ p, ⟨y, rfl⟩, ?_⟩
      show (colimit F).obj.map (q ≫ p).op a = (colimit F).obj.map (q ≫ p).op b
      rw [← sub_eq_zero, ← map_sub, op_comp, Functor.map_comp, ModuleCat.comp_apply, ← ht,
        ← NatTrans.naturality_apply, ← lc_ι_map a', hz, map_zero]
    · constructor
      intro W s
      apply lc_cov
      intro x
      obtain ⟨W', p, j, t, hx, ht⟩ := h₁ W s x
      exact ⟨W', p, hx, (colimit.ι F j).hom.app _ t, (lc_desc_ι c j t).trans ht⟩
  exact ⟨IsColimit.ofPointIso (colimit.isColimit F)⟩

theorem col_sec_inj (hc : IsColimit c) (U : X.Etale) [CompactSpace U.left] (j : J) (s : (F.obj j).obj.obj (op U))
    (h : (c.ι.app j).hom.app (op U) s = 0) : ∃ (k : J) (a : j ⟶ k), (F.map a).hom.app (op U) s = 0 := by
  classical
  choose V p k a hx hz using isLocallyInjectiveCocone_of_isColimit c hc U j s h
  have ho : ∀ x, IsOpen (Set.range (p x).left) := fun x => (p x).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (p x).left) ho
    (fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩)
  let O : Finset J := insert j (t.image k)
  have hj : j ∈ O := Finset.mem_insert_self _ _
  have hk : ∀ x ∈ t, k x ∈ O := fun x hx => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  let H : Finset (Σ' (Y Z : J) (_ : Y ∈ O) (_ : Z ∈ O), Y ⟶ Z) :=
    t.attach.image (fun x => ⟨j, k x.1, hj, hk x.1 x.2, a x.1⟩)
  refine ⟨IsFiltered.sup O H, IsFiltered.toSup O H hj, ?_⟩
  apply sec_zero_of_local
  intro y
  obtain ⟨x, hxt, hy⟩ : ∃ x ∈ t, y ∈ Set.range (p x).left := by simpa using ht (Set.mem_univ y)
  refine ⟨V x, p x, hy, ?_⟩
  have e : a x ≫ IsFiltered.toSup O H (hk x hxt) = IsFiltered.toSup O H hj :=
    IsFiltered.toSup_commutes O H hj (hk x hxt) (Finset.mem_image.2 ⟨⟨x, hxt⟩, Finset.mem_attach _ _, rfl⟩)
  rw [← NatTrans.naturality_apply, ← e, Functor.map_comp]
  exact (congrArg ((F.map (IsFiltered.toSup O H (hk x hxt))).hom.app (op (V x))) (hz x)).trans (map_zero _)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}
variable {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Sh Λ X} (c : Cocone F)

theorem col_sec_surj (hc : IsColimit c) (U : X.Etale) [IsQuasiCompactSeparated U.left] (s : c.pt.obj.obj (op U)) :
    ∃ (j : J) (t : (F.obj j).obj.obj (op U)), (c.ι.app j).hom.app (op U) t = s := by
  classical
  have h1 : ∀ x : U.left, ∃ (W : X.Etale) (g : W ⟶ U) (j : J) (t : (F.obj j).obj.obj (op W)),
      IsAffine W.left ∧ x ∈ Set.range g.left ∧ (c.ι.app j).hom.app (op W) t = c.pt.obj.map g.op s := by
    intro x
    obtain ⟨V, p, j, t, ⟨x', rfl⟩, ht⟩ := isLocallySurjectiveCocone_of_isColimit c hc U s x
    obtain ⟨W, q, hW, ⟨y, rfl⟩⟩ := lc_aff V x'
    refine ⟨W, q ≫ p, j, (F.obj j).obj.map q.op t, hW, ⟨y, rfl⟩, ?_⟩
    rw [NatTrans.naturality_apply, ht, op_comp, Functor.map_comp, ModuleCat.comp_apply]
    rfl
  choose W g j t hW hx ht using h1
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => Set.range (g x).left)
    (fun x => (g x).left.isOpenMap.isOpen_range) (fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩)
  obtain ⟨j0, hj0⟩ := IsFiltered.sup_objs_exists (T.image j)
  have b : ∀ x : T, j x ⟶ j0 := fun x => (hj0 (Finset.mem_image_of_mem j x.2)).some
  let u : ∀ x : T, (F.obj j0).obj.obj (op (W x)) := fun x => (F.map (b x)).hom.app _ (t x)
  have hu : ∀ x : T, (c.ι.app j0).hom.app _ (u x) = c.pt.obj.map (g x).op s := fun x =>
    (congrArg (fun φ => φ.hom.app (op (W x)) (t x)) (c.w (b x))).trans (ht x)
  let d : ∀ xy : T × T, (F.obj j0).obj.obj (op (etaleFibreProduct (g xy.1) (g xy.2))) := fun xy =>
    (F.obj j0).obj.map (etaleFibreProductFst (g xy.1) (g xy.2)).op (u xy.1) - (F.obj j0).obj.map (etaleFibreProductSnd (g xy.1) (g xy.2)).op (u xy.2)
  obtain ⟨k, a, hk⟩ := lc_filt_fin j0 (ι := T × T) (fun xy k a => (F.map a).hom.app _ (d xy) = 0)
    (fun xy k k' a b' h => by
      rw [Functor.map_comp]
      show (F.map b').hom.app _ ((F.map a).hom.app _ (d xy)) = 0
      rw [h, map_zero])
    (fun xy => by
      have : CompactSpace (W xy.1).left := by have := hW xy.1; infer_instance
      have : CompactSpace (W xy.2).left := by have := hW xy.2; infer_instance
      have := etaleFibreProduct_compact (g xy.1) (g xy.2)
      refine col_sec_inj c hc _ j0 (d xy) ?_
      simp only [d, map_sub]
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hu, hu]
      change c.pt.obj.map (etaleFibreProductFst (g xy.1) (g xy.2)).op (c.pt.obj.map (g xy.1).op s) -
        c.pt.obj.map (etaleFibreProductSnd (g xy.1) (g xy.2)).op (c.pt.obj.map (g xy.2).op s) = 0
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, etaleFibreProduct_w, sub_self])
  obtain ⟨τ, hτ⟩ := glue_4lc (F.obj k) (fun x : T => g x)
    (fun y => by obtain ⟨x, hxT, hy⟩ : ∃ x ∈ T, y ∈ Set.range (g x).left := by simpa using hT (Set.mem_univ y)
                 exact ⟨⟨x, hxT⟩, hy⟩)
    (fun x => (F.map a).hom.app _ (u x))
    (fun x x' => by
      have n1 := NatTrans.naturality_apply (F.map a).hom (etaleFibreProductFst (g x) (g x')).op (u x)
      have n2 := NatTrans.naturality_apply (F.map a).hom (etaleFibreProductSnd (g x) (g x')).op (u x')
      rw [← n1, ← n2, ← sub_eq_zero, ← map_sub]
      exact hk (x, x'))
  refine ⟨k, τ, ?_⟩
  rw [← sub_eq_zero]
  apply sec_zero_of_local
  intro y
  obtain ⟨x, hxT, hy⟩ : ∃ x ∈ T, y ∈ Set.range (g x).left := by simpa using hT (Set.mem_univ y)
  refine ⟨W x, g x, hy, ?_⟩
  rw [map_sub, ← NatTrans.naturality_apply, hτ ⟨x, hxT⟩, sub_eq_zero]
  exact (congrArg (fun φ => φ.hom.app (op (W x)) (u ⟨x, hxT⟩)) (c.w a)).trans (hu ⟨x, hxT⟩)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X : SmallScheme₂}

lemma lc_exact_col {ι' : Type} {cs : ComplexShape ι'} {J : Type} [SmallCategory J] [IsFiltered J]
    (K : J → HomologicalComplex (ModuleCat.{0} Λ) cs) (L : HomologicalComplex (ModuleCat.{0} Λ) cs)
    (Km : ∀ {j k : J}, (j ⟶ k) → (K j ⟶ K k)) (ι : ∀ j, K j ⟶ L) {i m k : ι'} (hi : cs.prev m = i)
    (hk : cs.next m = k)
    (hw : ∀ {j j' : J} (a : j ⟶ j') (y : (K j).X m), (ι j').f m ((Km a).f m y) = (ι j).f m y)
    (hs : ∀ x : L.X m, ∃ (j : J) (y : (K j).X m), (ι j).f m y = x)
    (hn : ∀ j (y : (K j).X k), (ι j).f k y = 0 → ∃ (j' : J) (a : j ⟶ j'), (Km a).f k y = 0)
    (he : ∀ j, (K j).ExactAt m) : L.ExactAt m := by
  rw [HomologicalComplex.exactAt_iff' L i m k hi hk, ShortComplex.moduleCat_exact_iff]
  intro z hz
  obtain ⟨j, y, rfl⟩ := hs z
  have h1 : (ι j).f k ((K j).d m k y) = 0 := by
    rw [← ModuleCat.comp_apply, ← (ι j).comm, ModuleCat.comp_apply]; exact hz
  obtain ⟨j', a, ha⟩ := hn j _ h1
  have h2 : (K j').d m k ((Km a).f m y) = 0 := by
    rw [← ModuleCat.comp_apply, (Km a).comm, ModuleCat.comp_apply, ha]
  have he' := he j'
  rw [HomologicalComplex.exactAt_iff' _ i m k hi hk, ShortComplex.moduleCat_exact_iff] at he'
  obtain ⟨w, hw'⟩ := he' _ h2
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : (K j').X i, (K j').d i m w₀ = (Km a).f m y := ⟨w, hw'⟩
  refine ⟨(ι j').f i w₀, ?_⟩
  show L.d i m ((ι j').f i w₀) = (ι j).f m y
  rw [← ModuleCat.comp_apply, (ι j').comm, ModuleCat.comp_apply, hw₀, hw a y]

variable {J : Type} [SmallCategory J] [IsFiltered J] {F : J ⥤ Sh Λ X} (c : Cocone F)

theorem col_isCechExactQuasiCompactSep (hc : IsColimit c) (h : ∀ j, IsCechExactQuasiCompactSep (F.obj j)) : IsCechExactQuasiCompactSep c.pt := by
  intro V U a hV hU ha n
  refine lc_exact_col (fun j => cech (F.obj j).obj a) (cech c.pt.obj a)
    (fun f => (AlgebraicTopology.alternatingCofaceMapComplex _).map (Functor.whiskerLeft _ (F.map f).hom))
    (fun j => (AlgebraicTopology.alternatingCofaceMapComplex _).map (Functor.whiskerLeft _ (c.ι.app j).hom))
    (i := n) (k := n + 2) (by simp) (by simp) ?_ ?_ ?_ (fun j => h j a hV hU ha n)
  · intro j j' f y
    exact congrArg (fun φ => φ.hom.app _ y) (c.w f)
  · intro x
    have := cechNerve_isQuasiCompactSeparated a (n + 1)
    exact col_sec_surj c hc ((Arrow.mk a).cechNerve.obj (op ⦋n + 1⦌)) x
  · intro j y hy
    have := cechNerve_isQuasiCompactSeparated a (n + 2)
    exact col_sec_inj c hc ((Arrow.mk a).cechNerve.obj (op ⦋n + 2⦌)) j y hy

end EtaleCohomologyTheory
end
end
