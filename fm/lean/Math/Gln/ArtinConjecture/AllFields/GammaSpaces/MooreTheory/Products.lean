import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.ConnectedComponents
open CategoryTheory Limits Opposite Function
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Moore
variable {R : Type} [CommRing R] {J : Type}

def piGrp (J : Type) : (J → GrpCat.{0}) ⥤ GrpCat.{0} where
  obj X := .of (∀ j, X j)
  map f := GrpCat.ofHom (MonoidHom.mk' (fun x j => f j (x j)) fun _ _ => funext fun _ => map_mul _ _ _)
  map_id _ := rfl
  map_comp _ _ := rfl

def gammaGroupProduct : (J → SimplicialGammaGroup) ⥤ SimplicialGammaGroup :=
  famFlip J _ _ ⋙ (Functor.whiskeringRight _ _ _).obj (famFlip J FinPt _ ⋙ (Functor.whiskeringRight _ _ _).obj (piGrp J))

def gammaGroupProj (G : J → SimplicialGammaGroup) (j : J) : gammaGroupProduct.obj G ⟶ G j where
  app n := { app K := GrpCat.ofHom (Pi.evalMonoidHom (fun j => ((G j).obj n).obj K) j), naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

def glift {P : SimplicialGammaGroup} {G : J → SimplicialGammaGroup} (π : ∀ j, P ⟶ G j) : P ⟶ gammaGroupProduct.obj G :=
  ({ app n := { app K := GrpCat.ofHom (Pi.constMonoidHom J ((P.obj n).obj K)), naturality _ _ _ := rfl }
     naturality _ _ _ := rfl } : P ⟶ gammaGroupProduct.obj fun _ : J => P) ≫ gammaGroupProduct.map π

lemma IsShortExactGammaGroups.pi {A B C : J → SimplicialGammaGroup} {f : ∀ j, A j ⟶ B j} {g : ∀ j, B j ⟶ C j} (h : ∀ j, IsShortExactGammaGroups (f j) (g j)) :
    IsShortExactGammaGroups (gammaGroupProduct.map (X := A) (Y := B) f) (gammaGroupProduct.map (X := B) (Y := C) g) where
  red n _ := funext fun j => (h j).red n _
  inj n K := Injective.piMap fun j => (h j).inj n K
  surj n K := Surjective.piMap fun j => (h j).surj n K
  exact n K x := funext_iff.trans <| (forall_congr' fun j => (h j).exact n K (x j)).trans <|
    Classical.skolem.trans (exists_congr fun _ => funext_iff.symm)

lemma isCycle_pi {G : J → SimplicialGammaGroup} {K n} {x : ((groupLevel K).obj (gammaGroupProduct.obj G)).obj (op (.mk n))} (h : IsCycle x) (j) :
    IsCycle (G := (groupLevel K).obj (G j)) (n := n) (x j) := by
  cases n
  exacts [trivial, fun i => congrFun (h i) j]

lemma Contr.pi {G : J → SimplicialGammaGroup} (h : ∀ j, Contr (G j)) : Contr (gammaGroupProduct.obj G) := fun K n x hx => by
  choose y hy using fun j => h j K n (x j) (isCycle_pi hx j)
  exact ⟨y, funext fun j => (hy j).1, fun i => funext fun j => (hy j).2 i⟩

lemma special_pi {G : J → SimplicialGammaGroup} (h : ∀ j, Special (ofGrp.obj (G j))) : Special (ofGrp.obj (gammaGroupProduct.obj G)) := by
  simp only [special_iff] at h ⊢
  refine ⟨fun n _ => funext fun j => (h j).1 n _, fun K L => ⟨fun n x => ?_, fun n x h1 hx => ?_⟩⟩
  · choose y hy using fun j => ((h j).2 K L).1 n (x.1 j, x.2 j)
    exact ⟨y, Prod.ext (funext fun j => congrArg Prod.fst (hy j)) (funext fun j => congrArg Prod.snd (hy j))⟩
  · choose y e hy using fun j => ((h j).2 K L).2 n (x j)
      (Prod.ext (congrFun (congrArg Prod.fst h1) j) (congrFun (congrArg Prod.snd h1) j)) (isCycle_pi hx j)
    exact ⟨y, Prod.ext (funext fun j => congrArg Prod.fst (e j)) (funext fun j => congrArg Prod.snd (e j)),
      funext fun j => (hy j).1, fun i => funext fun j => (hy j).2 i⟩

lemma ex_em {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (f : A →+ B) (g : B →+ C) (hf : Injective f)
    (hg : Surjective g) (h : Exact f g) : IsShortExactGammaGroups (emMap f) (emMap g) where
  red _ _ := Finsupp.ext fun k => k.elim
  inj _ _ := Finsupp.mapRange_injective f f.map_zero hf
  surj _ _ := Finsupp.mapRange_surjective g g.map_zero hg
  exact _ K := fun x : K →₀ B => by
    refine ⟨fun e => ?_, fun ⟨y, e⟩ => Finsupp.ext fun k => (h (x k)).2 ⟨_, Finsupp.ext_iff.1 e k⟩⟩
    choose y hy using fun k => (h (x k)).1 (Finsupp.ext_iff.1 e k)
    exact ⟨Finsupp.equivFunOnFinite.symm y, Finsupp.ext hy⟩

structure Delta (T : ℕ → SimplicialGammaGroup ⥤ ModuleCat.{0} R) where
  δ {A B C : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} : IsShortExactGammaGroups f g → ∀ i, (T (i + 1)).obj C ⟶ (T i).obj A
  exact₁ {A B C : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} (h : IsShortExactGammaGroups f g) (i) : Exact (δ h i) ((T i).map f)
  exact₂ {A B C : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} (h : IsShortExactGammaGroups f g) (i) : Exact ((T i).map f) ((T i).map g)
  exact₃ {A B C : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} (h : IsShortExactGammaGroups f g) (i) : Exact ((T (i + 1)).map g) (δ h i)
  surj {A B C : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} (h : IsShortExactGammaGroups f g) : Surjective ((T 0).map g)
  nat {A B C A' B' C' : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'} (h : IsShortExactGammaGroups f g) (h' : IsShortExactGammaGroups f' g') {a b c} :
    a ≫ f' = f ≫ b → b ≫ g' = g ≫ c → ∀ i, (T (i + 1)).map c ≫ δ h' i = δ h i ≫ (T i).map a

section
variable {L M N : ModuleCat.{0} R} {f : L ⟶ M} {g : M ⟶ N}
lemma inj_of_exact (h : Exact f g) (z : f = 0) : Injective g := (LinearMap.exact_zero_iff_injective L g.hom).1 (by subst z; exact h)
lemma surj_of_exact (h : Exact f g) (z : g = 0) : Surjective f := fun x => (h x).1 (by subst z; rfl)
end

variable {T : ℕ → SimplicialGammaGroup ⥤ ModuleCat.{0} R}

lemma Delta.bijective (D : Delta T) {A B C : SimplicialGammaGroup} {f : A ⟶ B} {g : B ⟶ C} (h : IsShortExactGammaGroups f g) (z : ∀ i, IsZero ((T i).obj B)) (i) :
    Bijective (D.δ h i) := ⟨inj_of_exact (D.exact₃ h i) ((z _).eq_of_src _ _), surj_of_exact (D.exact₁ h i) ((z _).eq_of_tgt _ _)⟩

section
variable {𝒞 : Type*} [Category* 𝒞] (F : 𝒞 ⥤ ModuleCat.{0} R) {P Q : 𝒞} {X Y : J → 𝒞}
def cmp (π : ∀ j, P ⟶ X j) : F.obj P →ₗ[R] ∀ j, F.obj (X j) := .pi fun j => (F.map (π j)).hom

def pm {M N : J → ModuleCat.{0} R} (f : ∀ j, M j ⟶ N j) : (∀ j, M j) →ₗ[R] ∀ j, N j := .pi fun j => (f j).hom ∘ₗ .proj j

lemma exact_piMap {L M N : J → Type} [∀ j, Zero (N j)] {f : ∀ j, L j → M j} {g : ∀ j, M j → N j} (h : ∀ j, Exact (f j) (g j)) :
    Exact (Pi.map f) (Pi.map g) := fun x =>
  funext_iff.trans <| (forall_congr' fun j => h j (x j)).trans <| Classical.skolem.trans (exists_congr fun _ => funext_iff.symm)

lemma exact_piMap₂ {L M N : J → ModuleCat.{0} R} {f : ∀ j, L j ⟶ M j} {g : ∀ j, M j ⟶ N j} (h : ∀ j, Exact (f j) (g j)) :
    Exact (pm f) (pm g) := exact_piMap h

lemma cmp_sq {a : ∀ j, P ⟶ X j} {b : ∀ j, Q ⟶ Y j} {f : P ⟶ Q} {f' : ∀ j, X j ⟶ Y j} (w : ∀ j, a j ≫ f' j = f ≫ b j) :
    (pm fun j => F.map (f' j)) ∘ₗ cmp F a = cmp F b ∘ₗ (F.map f).hom := LinearMap.ext fun x => funext fun j => by
  have := congrArg F.map (w j)
  simp only [F.map_comp] at this
  exact ConcreteCategory.congr_hom this x

lemma cmp_iso {a : ∀ j, P ⟶ X j} {b : ∀ j, Q ⟶ Y j} (f : P ≅ Q) (f' : ∀ j, X j ≅ Y j) (w : ∀ j, a j ≫ (f' j).hom = f.hom ≫ b j)
    (h : Bijective (cmp F a)) : Bijective (cmp F b) := by
  have : Bijective ((pm fun j => F.map (f' j).hom) ∘ₗ cmp F a) := (Bijective.piMap fun j => (F.mapIso (f' j)).toLinearEquiv.bijective).comp h
  rw [cmp_sq F w] at this
  exact (Bijective.of_comp_iff _ (F.mapIso f).toLinearEquiv.bijective).1 this
end

structure ExCone {A B C : SimplicialGammaGroup} {A' B' C' : J → SimplicialGammaGroup} (a : ∀ j, A ⟶ A' j) (b : ∀ j, B ⟶ B' j) (c : ∀ j, C ⟶ C' j) where
  {f : A ⟶ B}
  {g : B ⟶ C}
  {f' : ∀ j, A' j ⟶ B' j}
  {g' : ∀ j, B' j ⟶ C' j}
  h : IsShortExactGammaGroups f g
  h' : ∀ j, IsShortExactGammaGroups (f' j) (g' j)
  wf : ∀ j, a j ≫ f' j = f ≫ b j
  wg : ∀ j, b j ≫ g' j = g ≫ c j

namespace ExCone
variable {A B C : SimplicialGammaGroup} {A' B' C' : J → SimplicialGammaGroup} {a : ∀ j, A ⟶ A' j} {b : ∀ j, B ⟶ B' j} {c : ∀ j, C ⟶ C' j} (S : ExCone a b c) (D : Delta T)
include S D

lemma sq (i) : (pm fun j => D.δ (S.h' j) i) ∘ₗ cmp (T (i + 1)) c = cmp (T i) a ∘ₗ (D.δ S.h i).hom :=
  LinearMap.ext fun x => funext fun j => ConcreteCategory.congr_hom (D.nat S.h (S.h' j) (S.wf j) (S.wg j) i) x

lemma mid (i) (ha : ∀ k ≤ i, Bijective (cmp (T k) a)) (hc : ∀ k, Bijective (cmp (T k) c)) : Bijective (cmp (T i) b) := by
  refine ⟨LinearMap.injective_of_surjective_of_injective_of_injective _ _ _ _ _ _ _ _ _ _ (S.sq D i) (cmp_sq _ S.wf) (cmp_sq _ S.wg)
    (D.exact₁ S.h i) (D.exact₂ S.h i) (exact_piMap₂ fun j => D.exact₁ (S.h' j) i) (hc _).2 (ha i le_rfl).1 (hc _).1, ?_⟩
  rcases i with _ | i
  · exact LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ 0 _ _ 0 _ _ _ (.id (M := R)) (cmp_sq _ S.wf) (cmp_sq _ S.wg) rfl
      ((LinearMap.exact_zero_iff_surjective _ _).2 (D.surj S.h)) (exact_piMap₂ fun j => D.exact₂ (S.h' j) _)
      ((LinearMap.exact_zero_iff_surjective _ _).2 (Surjective.piMap fun j => D.surj (S.h' j))) (ha _ le_rfl).2 (hc _).2 injective_id
  · exact LinearMap.surjective_of_surjective_of_surjective_of_injective _ _ _ _ _ _ _ _ _ _ (cmp_sq _ S.wf) (cmp_sq _ S.wg) (S.sq D i)
      (D.exact₃ S.h i) (exact_piMap₂ fun j => D.exact₂ (S.h' j) _) (exact_piMap₂ fun j => D.exact₃ (S.h' j) i) (ha _ le_rfl).2 (hc _).2 (ha i i.le_succ).1

lemma right (ha : ∀ k, Bijective (cmp (T k) a)) (hb : ∀ k, Bijective (cmp (T k) b)) : ∀ i, Bijective (cmp (T i) c)
  | 0 => LinearMap.bijective_of_surjective_of_bijective_of_right_exact _ _ _ _ _ _ _ (cmp_sq _ S.wf) (cmp_sq _ S.wg) (D.exact₂ S.h _)
      (exact_piMap₂ fun j => D.exact₂ (S.h' j) _) (ha _).2 (hb _) (D.surj S.h) (Surjective.piMap fun j => D.surj (S.h' j))
  | i + 1 => LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _ (cmp_sq _ S.wf) (cmp_sq _ S.wg)
      (S.sq D i) (cmp_sq _ S.wf) (D.exact₂ S.h _) (D.exact₃ S.h _) (D.exact₁ S.h _) (exact_piMap₂ fun j => D.exact₂ (S.h' j) _)
      (exact_piMap₂ fun j => D.exact₃ (S.h' j) _) (exact_piMap₂ fun j => D.exact₁ (S.h' j) _) (ha _).2 (hb _) (ha _) (hb _).1

lemma shift (z : ∀ i, IsZero ((T i).obj B)) (z' : ∀ j i, IsZero ((T i).obj (B' j))) (i) (ha : ∀ k < i, Bijective (cmp (T k) a)) :
    Bijective (cmp (T i) c) := by
  rcases i with _ | i
  · simp only [ModuleCat.isZero_iff_subsingleton] at z z'
    exact ⟨fun _ _ _ => (D.surj S.h).subsingleton.elim _ _, fun _ => ⟨0, funext fun j => (D.surj (S.h' j)).subsingleton.elim _ _⟩⟩
  · have : Bijective (cmp (T i) a ∘ₗ (D.δ S.h i).hom) := (ha i i.lt_succ_self).comp (D.bijective S.h z i)
    rw [← S.sq] at this
    exact ((Bijective.piMap fun j => D.bijective (S.h' j) (z' j) i).of_comp_iff' _).1 this

lemma null (z : ∀ i, (T i).map S.f = 0) (z' : ∀ j i, (T i).map (S.f' j) = 0) (hc : ∀ k, Bijective (cmp (T k) c)) (i) :
    Injective (cmp (T i) b) ∧ Surjective (cmp (T i) a) := by
  have h1 : Injective (cmp (T i) c ∘ₗ ((T i).map S.g).hom) := (hc i).1.comp (inj_of_exact (D.exact₂ S.h i) (z i))
  have h2 : Surjective ((pm fun j => D.δ (S.h' j) i) ∘ₗ cmp (T (i + 1)) c) :=
    (Surjective.piMap fun j => surj_of_exact (D.exact₁ (S.h' j) i) (z' j i)).comp (hc _).2
  rw [← cmp_sq _ S.wg, LinearMap.coe_comp] at h1
  rw [S.sq, LinearMap.coe_comp] at h2
  exact ⟨h1.of_comp, h2.of_comp⟩
end ExCone

def piCone {A B C : J → SimplicialGammaGroup} {f : ∀ j, A j ⟶ B j} {g : ∀ j, B j ⟶ C j} (h : ∀ j, IsShortExactGammaGroups (f j) (g j)) : ExCone (gammaGroupProj A) (gammaGroupProj B) (gammaGroupProj C) :=
  ⟨IsShortExactGammaGroups.pi h, h, fun _ => rfl, fun _ => rfl⟩

def eproj (A : J → Type) [∀ j, AddCommGroup (A j)] (j : J) : emG (∀ j, A j) ⟶ emG (A j) := emMap (Pi.evalAddMonoidHom A j)

def emCone {A B C : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] [∀ j, AddCommGroup (C j)] (f : ∀ j, A j →+ B j)
    (g : ∀ j, B j →+ C j) (hf : ∀ j, Injective (f j)) (hg : ∀ j, Surjective (g j)) (h : ∀ j, Exact (f j) (g j)) :
    ExCone (eproj A) (eproj B) (eproj C) :=
  ⟨ex_em (.pi fun j => (f j).comp (Pi.evalAddMonoidHom A j)) (.pi fun j => (g j).comp (Pi.evalAddMonoidHom B j)) (Injective.piMap hf)
    (Surjective.piMap hg) (exact_piMap h), fun j => ex_em _ _ (hf j) (hg j) (h j), fun _ => hom_ext fun _ _ _ => Finsupp.ext fun _ => rfl,
    fun _ => hom_ext fun _ _ _ => Finsupp.ext fun _ => rfl⟩

theorem Delta.cmp_em (D : Delta T) (p : ℕ) (p0 : p ≠ 0) (hp : ∀ (A : Type) [AddCommGroup A] i, (T i).map (emMap (nsmulAddMonoidHom (α := A) p)) = 0)
    (hV : ∀ (V : J → Type) [∀ j, AddCommGroup (V j)], (∀ j (x : V j), p • x = 0) → ∀ i, Bijective (cmp (T i) (eproj V)))
    (A : J → Type) [∀ j, AddCommGroup (A j)] : ∀ i, Bijective (cmp (T i) (eproj A)) := by
  have tf (F : J → Type) [∀ j, AddCommGroup (F j)] [∀ j, IsAddTorsionFree (F j)] i : Bijective (cmp (T i) (eproj F)) :=
    (emCone (fun j => nsmulAddMonoidHom (α := F j) p) (fun j => QuotientAddGroup.mk' (nsmulAddMonoidHom (α := F j) p).range)
      (fun _ => nsmul_right_injective p0) (fun _ => QuotientAddGroup.mk_surjective) fun _ => QuotientAddGroup.eq_zero_iff).null D (hp _) (fun _ => hp _)
      (hV _ (by rintro j ⟨x⟩; exact (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩)) i
  let g j : (A j →₀ ℤ) →+ A j := (Finsupp.linearCombination ℤ id).toAddMonoidHom
  exact (emCone (fun j => (g j).ker.subtype) g (fun _ => Subtype.val_injective) (fun j => Finsupp.linearCombination_id_surjective ℤ (A j))
    fun j x => by simp).right D (tf _) (tf _)

theorem Delta.cmp_special (D : Delta T) (z : ∀ G, Contr G → ∀ i, IsZero ((T i).obj G))
    (hA : ∀ (A : J → Type) [∀ j, AddCommGroup (A j)] i, Bijective (cmp (T i) (eproj A))) (i : ℕ) (G : J → SimplicialGammaGroup)
    (hG : ∀ j, Special (ofGrp.obj (G j))) : Bijective (cmp (T i) (gammaGroupProj G)) := by
  induction i using Nat.strong_induction_on generalizing G with | _ i ih
  choose A _ C g u c _ h1 h2 using fun j => exists_seq (hG j) 0
  let e j := asIso (loopZero (G j))
  refine cmp_iso _ (a := gammaGroupProj fun j => (loop 0).obj (G j)) (gammaGroupProduct.mapIso (Pi.isoMk e)) e (fun _ => rfl) ?_
  refine (piCone h2).mid D i (fun k hk => ?_) fun k => ?_
  · exact (piCone h1).shift D (z _ (.pi fun j => contr_path _ _)) (fun j => z _ (contr_path _ _)) k
      fun l hl => ih l (hl.trans_le hk) _ fun j => special_mapGrp (hG j) _
  · have : IsIso (glift (eproj A)) := by
      simp only [NatTrans.isIso_iff_isIso_app]
      exact fun m K => (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun _ _ h =>
        Finsupp.ext (α := K) (M := ∀ j, A j) fun k => funext fun j => Finsupp.ext_iff.1 (congrFun h j) k,
        fun x : ∀ j, K →₀ A j => ⟨Finsupp.equivFunOnFinite.symm fun k j => x j k, funext fun _ => Finsupp.ext fun _ => rfl⟩⟩
    exact cmp_iso _ (asIso (glift (eproj A))) (fun _ => .refl _) (fun _ => rfl) (hA A k)

end ArtinAllFields.GammaSpaceModel.Moore
