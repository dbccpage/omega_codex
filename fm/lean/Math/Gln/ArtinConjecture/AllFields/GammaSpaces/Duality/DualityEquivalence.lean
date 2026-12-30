import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.SmashProduct
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.MappingSpaces
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.PerfectSimplicialModules
import Gln.ArtinConjecture.AllFields.GammaSpaces.MooreTheory.TotalComplex
import Gln.ArtinConjecture.AllFields.GammaSpaces.FibrantReplacement.SpecialGroups
open CategoryTheory Limits Opposite Simplicial MonoidalCategory AlgebraicTopology ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A S 𝕜 Λ J : Type} [CommGroup A] [MulAction A S] [CommRing 𝕜] [CommRing Λ] {p k : ℕ} [Fact p.Prime]

section products
variable {P P' T T' : SimplicialModule₂ 𝕜}

def hg (i : ℕ) : SimplicialModule₂ 𝕜 ⥤ ModuleCat.{0} 𝕜 := AlternatingFaceComplex ⋙ HomologicalComplex.homologyFunctor _ _ i

lemma quasiIso_iff_bijective_homology (f : P ⟶ T) : IsSimplicialQuasiIso f ↔ ∀ i, Function.Bijective ((hg i).map f) :=
  (quasiIso_iff _).trans (forall_congr' fun _ => (quasiIsoAt_iff_isIso_homologyMap _ _).trans (ConcreteCategory.isIso_iff_bijective _))

def IsHomologyPower (π : J → (P ⟶ P')) : Prop := ∀ i, Function.Bijective fun x j => (hg i).map (π j) x

variable {π : J → (P ⟶ P')} {ρ : J → (T ⟶ T')} {a : P ⟶ T} {b : P' ⟶ T'}

lemma hp_comm (w : ∀ j, π j ≫ b = a ≫ ρ j) (i : ℕ) :
    ((hg i).map b ∘ ·) ∘ (fun x j => (hg i).map (π j) x) = (fun x j => (hg i).map (ρ j) x) ∘ (hg i).map a :=
  funext₂ fun x j => ConcreteCategory.congr_hom ((CommSq.mk (w j)).map (hg i)).w x

lemma IsHomologyPower.square (h : IsHomologyPower ρ) (hb : IsSimplicialQuasiIso b) (w : ∀ j, π j ≫ b = a ≫ ρ j) : IsHomologyPower π ↔ IsSimplicialQuasiIso a := by
  rw [quasiIso_iff_bijective_homology] at hb ⊢
  refine forall_congr' fun i => ?_
  rw [← (h i).of_comp_iff' ((hg i).map a), ← hp_comm w, (hb i).comp_left.of_comp_iff']

lemma IsHomologyPower.retract (h : IsHomologyPower ρ) {a' b'} (w : ∀ j, π j ≫ b = a ≫ ρ j) (w' : ∀ j, ρ j ≫ b' = a' ≫ π j) (ha : SimplicialObjectHomotopy (a ≫ a') (𝟙 _))
    (hb : SimplicialObjectHomotopy (b ≫ b') (𝟙 _)) : IsHomologyPower π := fun i => by
  have inv {P T : SimplicialModule₂ 𝕜} {a : P ⟶ T} {a'} (ha : SimplicialObjectHomotopy (a ≫ a') (𝟙 _)) : Function.LeftInverse ((hg i).map a') ((hg i).map a) := fun x => by
    have : (hg i).map (a ≫ a') = (hg i).map (𝟙 _) := ha.homologyMap_eq i
    simpa using ConcreteCategory.congr_hom this x
  have h1 := (h i).1.comp (inv ha).injective
  have h2 := (inv hb).surjective.comp_left.comp (h i).2
  rw [← hp_comm w] at h1
  rw [hp_comm w'] at h2
  exact ⟨h1.of_comp, h2.of_comp⟩

lemma IsHomologyPower.of_terms (h : ∀ n, Function.Bijective fun x j => (π j).app n x) : IsHomologyPower π := by
  have key {C D : ChainComplex (ModuleCat.{0} 𝕜) ℕ} (π : J → (C ⟶ D)) (h : ∀ n, Function.Bijective fun x j => (π j).f n x) :
      ∀ i, Function.Bijective fun x j => HomologicalComplex.homologyMap (π j) i x := by
    have c (j m n x) : (π j).f n (C.d m n x) = D.d m n ((π j).f m x) := (ConcreteCategory.congr_hom ((π j).comm m n) x).symm
    refine (Moore.bijective_iff_total π).2 ⟨fun x _ hx n => ?_, fun y hy => ?_⟩
    · choose y hy using (hx · n)
      obtain ⟨y, rfl⟩ := (h _).2 y
      exact ⟨y, (h n).1 (funext fun j => (c ..).trans (hy j))⟩
    · choose x hx using fun n => (h n).2 (y · n)
      have hx (n j) : (π j).f n (x n) = y j n := congrFun (hx n) j
      exact ⟨x, fun n => (h n).1 (funext fun j => by simp only [c, hx, hy, map_zero]), fun j n => ⟨0, by simp [hx]⟩⟩
  exact key (fun j => AlternatingFaceComplex.map (π j)) fun _ => h _

variable (σ : 𝕜 →+* Λ) {C C' L : SimplicialModule₂ Λ}

variable (J L) in
def power : SimplicialModule₂ Λ where
  obj n := .of Λ (J → L.obj n)
  map θ := ModuleCat.ofHom ((L.map θ).hom.compLeft J)
  map_id _ := by rw [L.map_id]; rfl
  map_comp _ _ := by rw [L.map_comp]; rfl

variable (L) in
def powerπ (j : J) : power J L ⟶ L := ⟨fun _ => ModuleCat.ofHom (LinearMap.proj j), fun _ _ _ => rfl⟩

def htpyRight (L : SimplicialModule₂ Λ) {u : C ⟶ C'} {v} (h : SimplicialObjectHomotopy (u ≫ v) (𝟙 _)) : SimplicialObjectHomotopy (u ▷ L ≫ v ▷ L) (𝟙 _) where
  h n α := h.h n α ▷ L.obj n
  nat θ α := ModuleCat.MonoidalCategory.tensor_ext fun x y => congrArg (· ⊗ₜ[Λ] L.map θ y) (ConcreteCategory.congr_hom (h.nat θ α) x)
  h₀ n := (congrArg (· ▷ L.obj n) (h.h₀ n)).trans (comp_whiskerRight (u.app n) (v.app n) _)
  h₁ n := (congrArg (· ▷ L.obj n) (h.h₁ n)).trans (id_whiskerRight _ _)

lemma bijective_tensor_pi (P L : Type) [AddCommGroup P] [Module Λ P] [Module.Free Λ P] [Module.Finite Λ P] [AddCommGroup L] [Module Λ L] :
    Function.Bijective fun x j => (LinearMap.proj (R := Λ) (φ := fun _ : J => L) j).lTensor P x := by
  classical
  let e (V : Type) [AddCommGroup V] [Module Λ V] := TensorProduct.equivFinsuppOfBasisLeft (N := V) (Module.Free.chooseBasis Λ P)
  have c (x i) (j : J) : e L ((LinearMap.proj (R := Λ) (φ := fun _ : J => L) j).lTensor P x) i = e (J → L) x i j := by
    induction' x with x y x y hx hy
    · simp
    · simp [e]
    · simp only [map_add, Finsupp.add_apply, Pi.add_apply, hx, hy]
  clear_value e
  refine ⟨fun x y h => (e _).injective (Finsupp.ext fun i => funext fun j => ?_),
    fun y => ⟨(e _).symm (Finsupp.equivFunOnFinite.symm fun i j => e L (y j) i), funext fun j => (e L).injective (Finsupp.ext fun i => ?_)⟩⟩
  · have := congrFun h j
    dsimp only at this
    rw [← c, ← c, this]
  · rw [c, LinearEquiv.apply_symm_apply]; rfl

lemma Dom.hp {F : C ⟶ C} {c : Λ} (h : Dom F c) : IsHomologyPower fun j : J => (Res σ).map (C ◁ powerπ L j) := by
  obtain ⟨P, u, v, hP, ⟨H⟩, -⟩ := h
  refine IsHomologyPower.retract (ρ := fun j : J => (Res σ).map (P ◁ powerπ L j)) (.of_terms fun n => ?_)
    (fun j => ((CommSq.mk (whisker_exchange u _)).map (Res σ)).w) (fun j => ((CommSq.mk (whisker_exchange v _)).map (Res σ)).w)
    ((htpyRight _ H).whisker (ModuleCat.restrictScalars σ)) ((htpyRight _ H).whisker (ModuleCat.restrictScalars σ))
  obtain ⟨_, _⟩ := hP.ff n
  exact bijective_tensor_pi (Λ := Λ) (J := J) (P.obj n) (L.obj n)

variable (𝕜) in
def Small (Y : Space A) (E : Action GSp A) : Prop := ∀ (J : Type) (D : Action GSp A) (π : J → (D ⟶ E)),
  IsHomologyPower (fun j => (stableSimplicialChains 𝕜).map (π j).hom) → IsHomologyPower fun j => (stableSimplicialChains 𝕜).map (smashMap (𝟙 Y) (π j)).hom

theorem Dom.small {χ : A →* Λ} (hχ : Faithful χ) {Y : Space A} {F : End ((linearize χ).obj Y)} {c : Λ} (hY : Dom F c) {E : Action GSp A}
    {w : (sl Λ).obj E.V ⟶ L} (hw : IsEquivariantForm₄ χ w) (hq : IsSimplicialQuasiIso (hur σ w)) : Small 𝕜 Y E := fun J D π h => by
  obtain ⟨w', hw', c⟩ : ∃ w' : (sl Λ).obj D.V ⟶ power J L, IsEquivariantForm₄ χ w' ∧ ∀ j, (sl Λ).map (π j).hom ≫ w = w' ≫ powerπ L j := by
    have (j : J) : IsEquivariantForm₄ χ ((sl Λ).map (π j).hom ≫ w) := fun n a x => by simp [hw n]
    exact ⟨mkForm (fun n => LinearMap.pi fun j => (((sl Λ).map (π j).hom ≫ w).app n).hom)
      fun _ _ θ x => funext fun j => form_app_simplicialOp ((sl Λ).map (π j).hom ≫ w) θ x, fun n a x => funext fun j => this j n a x, fun _ => rfl⟩
  have h1 : IsHomologyPower fun j : J => (Res σ).map (powerπ L j) := .of_terms fun _ => Function.bijective_id
  have h2 := (h1.square hq fun j => hurewicz_naturality σ (c j)).1 h
  exact ((hY.hp σ).square (quasiIso_hurewicz_smashForm σ hχ hw hq Y) fun j => hurewicz_naturality σ (smashForm_nat hχ hw' hw (𝟙 Y) (π j) _ (c j) |>.trans
    (by rw [CategoryTheory.Functor.map_id, id_tensorHom]))).2 (quasiIso_hurewicz_smashForm σ hχ hw' h2 Y)

end products

section triangles
open Moore
variable {E F G E' F' G' : GSp} {f : E ⟶ F} {g : F ⟶ G} {f' : E' ⟶ F'} {g' : F' ⟶ G'}

variable (𝕜) in
structure Cof (f : E ⟶ F) (g : F ⟶ G) : Prop where
  mono : Mono f
  null : f ≫ g ≫ nullEndomorphism G = f ≫ g
  tri : Tri 𝕜 f g (g ≫ nullEndomorphism G)

attribute [local irreducible] td tm rm in
lemma Cof.isEqv_iff (h : Cof 𝕜 f g) (h' : Cof 𝕜 f' g') {α β γ} (w₁ : f ≫ β = α ≫ f') (w₂ : g ≫ γ = β ≫ g') (hγ : IsEqv 𝕜 γ) :
    IsEqv 𝕜 α ↔ IsEqv 𝕜 β := by
  obtain ⟨⟨_, n, t⟩, _, n', t'⟩ := h, h'
  have z (x : Tot 𝕜 E) : rm g (g ≫ nullEndomorphism G) (tm f x) = 0 := by rw [reducedTotalMap_apply, totalMap_totalMap, totalMap_totalMap, n, sub_self]
  have z' (x : Tot 𝕜 E') : rm g' (g' ≫ nullEndomorphism G') (tm f' x) = 0 := by rw [reducedTotalMap_apply, totalMap_totalMap, totalMap_totalMap, n', sub_self]
  have c₁ (x : Tot 𝕜 E) : tm f' (tm α x) = tm β (tm f x) := by rw [totalMap_totalMap, totalMap_totalMap, w₁]
  have c₂ (x : Tot 𝕜 F) : tm γ (rm g (g ≫ nullEndomorphism G) x) = rm g' (g' ≫ nullEndomorphism G') (tm β x) := by
    simp only [reducedTotalMap_apply, map_sub, totalMap_totalMap, Category.assoc, nullEndomorphism_nat, w₂, reassoc_of% w₂]
  generalize g ≫ nullEndomorphism G = o at t z c₂
  generalize g' ≫ nullEndomorphism G' = o' at t' z' c₂
  simp only [isEqv_iff_totalChains_lift] at hγ ⊢
  refine ⟨fun hα x y hx hy => ?_, fun hβ x y hx hy => ?_⟩
  · obtain ⟨c, h1, c2, h2⟩ := hγ (rm g o x) (rm g' o' y) (by simp [hx]) (by simp [c₂, hy])
    obtain ⟨a, b, c', rfl, rfl⟩ := t 0 x c (by simp [hx]) h1.symm
    have e : td (y - tm β b) = tm f' (tm α a) := by simp [← hy, c₁]
    obtain ⟨a2, b2, -, h3, -⟩ := t' _ _ (tm γ c' + c2) e (by simp [h2, c₂]; abel)
    obtain ⟨a', rfl, a3, rfl⟩ := hα a a2 (totalMap_injective f (by simpa using hx)) (totalMap_injective f' (by rw [← e, h3]; simp))
    exact ⟨tm f a' + b, by simp, tm f' a3 + b2, by rw [sub_eq_iff_eq_add.1 h3]; simp [c₁]; abel⟩
  · obtain ⟨b, h1, b2, h2⟩ := hβ (tm f x) (tm f' y) (by simp [hx]) (by simp [← c₁, hy])
    obtain ⟨c, h3, c2, h4⟩ := hγ (rm g o b) (-rm g' o' b2) (by simp [h1, z]) (by simp [c₂, eq_sub_of_add_eq h2.symm, z'])
    obtain ⟨a, b', c', rfl, rfl⟩ := t x b c h1 h3.symm
    have e : td (tm β b' + b2) = tm f' (y - tm α a) := by simp [h2, c₁]; abel
    obtain ⟨a2, b3, -, h5, -⟩ := t' _ _ (-tm γ c' - c2) e (by simp [neg_eq_iff_eq_neg.1 h4, c₂]; abel)
    exact ⟨a, totalMap_injective f (by simpa using h1), a2, sub_eq_iff_eq_add'.1 (totalMap_injective f' (by rw [← e, h5]; simp))⟩

lemma cof_of_exact (Y : Space A) {E F G : Action SimplicialGammaGroup A} (f : E ⟶ F) (g : F ⟶ G) (hF : Reduced (un.obj F).V) (hf : Inj (un.map f).hom)
    (hg : Surj (un.map g).hom) (h : ∀ n K (x : GammaElement _ n K), ap (un.map g).hom x = 1 ↔ ∃ y, ap (un.map f).hom y = x) :
    Cof 𝕜 (un.map f).hom (un.map g).hom ∧ Cof 𝕜 (smashMap (𝟙 Y) (un.map f)).hom (smashMap (𝟙 Y) (un.map g)).hom := by
  have z (n K y) := (h n K _).2 ⟨y, rfl⟩
  have z' (n K) (x : GammaElement _ n K) : basePointUnder (ap (un.map g).hom x) = 1 := by rw [← ap_nul_comm, nul_eq_one_of_reduced hF, ap_one]
  let P : Action GSp A := Action.trivial A (𝟙_ GSp)
  let t : un.obj F ⟶ P := ⟨CartesianMonoidalCategory.toUnit _, fun _ => rfl⟩
  let o : P ⟶ un.obj G := ⟨one G.V, fun a => (one_comp (G.ρ a)).symm⟩
  have w : un.map f ≫ un.map g = (un.map f ≫ t) ≫ o := Action.hom_ext _ _ (ap_ext z)
  have aP : Acyclic 𝕜 P.V := fun _ => isZero_homology_of_forall_nul_eq 𝕜 fun _ _ => rfl
  have crit {E F G P C : GSp} {f : E ⟶ F} {t' : E ⟶ P} {l : F ⟶ C} {r} (s : IsPushout f t' l r) (hP : Acyclic 𝕜 P) (t : F ⟶ P) (u : C ⟶ G) {g}
      (e : f ≫ t = t') (e' : l ≫ u = g) (e'' : t ≫ r ≫ u = g ≫ nullEndomorphism G) : IsEqv 𝕜 u ↔ Tri 𝕜 f g (g ≫ nullEndomorphism G) := by
    subst e; rw [isEqv_iff_tri t s hP, e', e'']
  have T : Tri 𝕜 (un.map f).hom (un.map g).hom ((un.map g).hom ≫ nullEndomorphism _) := by
    have s := collapse.isPushout (un.map f).hom
    obtain ⟨u, h1, h2⟩ := s.exists_desc (un.map g).hom o.hom (ap_ext z)
    exact (crit s aP t.hom u rfl h1 (ap_ext fun n K x => (ap_congr h2 _).trans (z' n K x).symm)).1
      (isEqv_of_exact 𝕜 f.hom g.hom hF hf hg (fun n K => Subgroup.ext (h n K)) u h1)
  obtain ⟨C, l, r, s⟩ : ∃ (C : _) (l : _ ⟶ C) (r : _), IsPushout (un.map f) (un.map f ≫ t) l r := ⟨_, _, _, .of_hasPushout _ _⟩
  obtain ⟨u, h1, h2⟩ := s.exists_desc _ _ w
  have h1 : l.hom ≫ u.hom = (un.map g).hom := congrArg Action.Hom.hom h1
  have h2 : t.hom ≫ r.hom ≫ u.hom = (un.map g).hom ≫ nullEndomorphism _ :=
    ap_ext fun n K x => (ap_congr (congrArg Action.Hom.hom h2) _).trans (z' n K x).symm
  have s : IsPushout (un.map f).hom (un.map f ≫ t).hom l.hom r.hom := s.map (Action.forget _ _)
  refine ⟨⟨hf.mono, ap_ext fun n K x => (z' ..).trans (z n K x).symm, T⟩, (inj_smash _ (fun _ _ _ h => h) hf).mono,
    smash_ext fun n K y x => congrArg (pair y) ((z' ..).trans (z n K x).symm), ?_⟩
  exact (crit (g := (smashMap (𝟙 Y) (un.map g)).hom) (smash_pushout Y s)
    (fun _ => isZero_homology_of_forall_nul_eq 𝕜 fun _ => pair_ind fun _ _ => rfl) (smashMap (𝟙 Y) t).hom (smashMap (𝟙 Y) u).hom
    (smash_ext fun _ _ _ _ => rfl) (smash_ext fun _ _ y x => congrArg (pair y) (ap_congr h1 x))
    (smash_ext fun _ _ y x => congrArg (pair y) (ap_congr h2 x))).1 (isEqv_smash Y ((crit s aP t.hom u.hom rfl h1 h2).2 T))

end triangles

variable {R : Action SimplicialGammaGroup A} {X X' Y : Space A} (Q : Fib)

variable (𝕜) in
lemma Fib.isEqv (E : Action GSp A) : IsEqv 𝕜 (Q.into E).hom :=
  Formal.isEqv_ringHom ℤ (Int.castRingHom 𝕜) (Formal.isEqv_of_terms ℤ _ (Q.terms _))

lemma mu_res {U U'} (f : X' ⟶ X) (h : ∀ n, ∀ x ∈ U' n, f.hom.app n x ∈ (U n : Set _)) :
    (smashMap (𝟙 Y) (un.map (res' R f h))).hom ≫ mu X' Y R Q U' = mu X Y R Q U ≫ (un.map (res' _ f h)).hom :=
  smash_ext fun _ _ y φ => val_ext (by simp)

lemma hp_corner (hR : Special (un.obj R).V) (r : Reps A S) : IsHomologyPower fun j => (stableSimplicialChains (ZMod p)).map (corner k R (r.rep j)).hom := by
  obtain ⟨f, h1, h2⟩ := exists_corners k R (ZMod p) r
  have h : ∀ q, q = p ^ 1 → IsHomologyPower fun j => (stableSimplicialChains (ZMod q)).map (piProj (fun _ : r.J => (un.obj R).V) j) := by
    rintro _ rfl; exact bijective_H_pi p 1 (fun _ => R.V) fun _ => hR
  exact ((h p (pow_one p).symm).square (a := (stableSimplicialChains _).map f) (.iso (Iso.refl _)) fun j => by rw [← Functor.map_comp, h2]; rfl).2 h1

lemma isEqv_mu_rel (hR : Reduced (un.obj R).V) (h₁ : Surj (un.map (res R (skι k X))).hom)
    (h₂ : Surj (un.map (res (Q.on.obj (smash Y (un.obj R))) (skι k X))).hom) (h : IsEqv 𝕜 (mu (sk k X) Y R Q)) :
    IsEqv 𝕜 (mu X Y R Q (low k X)) ↔ IsEqv 𝕜 (mu X Y R Q) := by
  have key (R : Action SimplicialGammaGroup A) (hR : Reduced (un.obj R).V) (h : Surj (un.map (res R (skι k X))).hom) :=
    cof_of_exact (𝕜 := 𝕜) Y (res' (U := low k X) (U' := ⊥) R (𝟙 X) fun _ _ => False.elim) (res R (skι k X))
      (fun n => ⟨⟨⟨(1 : GammaElement (un.obj (maps X R ⊥)).V n .nil)⟩, fun φ => val_ext fun m _ _ => ((hR m).some.uniq _).trans ((hR m).some.uniq _).symm⟩⟩)
      (fun n K φ ψ e => val_ext fun m α x => by have := congrArg (val · α x) e; simp only [val_res] at this; exact this) h
      fun n K φ => ⟨fun e => exists_rel φ fun m α x hx => by
          have := congrArg (val (X := sk k X) · α ⟨x, hx⟩) e
          exact (val_res (U' := ⊥) φ α (skι k X) (fun _ _ h => h) ⟨x, hx⟩).symm.trans this,
        by rintro ⟨ψ, rfl⟩; exact val_ext fun m α x => by rw [val_res, val_res]; exact val_eq_one _ _ _ (.inr x.2)⟩
  exact (key R hR h₁).2.isEqv_iff (key (Q.on.obj _) (Q.special _).1 h₂).1 (mu_res Q _ _) (mu_res Q _ _) h

lemma isZero_of_eqv {E F : GSp} {f : E ⟶ F} (h : IsEqv 𝕜 f) {i : ℕ} (z : IsZero ((H 𝕜 i).obj E)) : IsZero ((H 𝕜 i).obj F) :=
  have := (isEqv_iff_isIso 𝕜 f).1 h i
  z.of_iso (asIso ((H 𝕜 i).map f)).symm

theorem isEqv_mu (hR : Special (un.obj R).V) (hY : Small (ZMod p) Y (un.obj R))
    (hc : ∀ i < k, IsZero ((H ℤ i).obj (un.obj R).V) ∧ IsZero ((H ℤ i).obj (smash Y (un.obj R)).V))
    (hX : ∀ n (x : X.V.obj n), dm X.V x < k) : IsEqv (ZMod p) (mu X Y R Q) := by
  induction' k with k ih generalizing X
  · have z (R : Action SimplicialGammaGroup A) {n K} (φ : GammaElement (un.obj (maps X R ⊥)).V n K) : basePointUnder φ = φ := val_ext fun m _ x => (Nat.not_lt_zero _ (hX m x)).elim
    exact (isEqv_iff_isIso _ _).2 fun i => (isZero_homology_of_forall_nul_eq _ fun _ => pair_ind fun y φ => congrArg (pair y) (z _ φ)).isIso
      (isZero_homology_of_forall_nul_eq _ fun _ => z _) _
  have ih (X : Space A) := ih (X := sk k X) (fun i h => hc i (by omega)) fun n x => by
    obtain ⟨α, y, e⟩ := exists_map_eq_of_simplexDim_eq (rfl : dm X.V x.1 = _)
    exact lt_of_le_of_lt (Nat.sInf_le ⟨α, ⟨y, lt_of_le_of_lt (Nat.sInf_le ⟨𝟙 _, y, by simp⟩) x.2⟩, Subtype.ext e⟩) x.2
  obtain ⟨S, _, u, hu⟩ := exists_attach hX
  obtain ⟨r⟩ := nonempty_reps A S
  have s₁ := surj_cells (S := S) (R := R) (k := k) fun K => hurewicz (G := R.V) hR _ (fun i h => (hc i h).1) K k k.le_succ
  have s₂ := surj_cells (S := S) (R := Q.on.obj (smash Y (un.obj R))) (k := k) fun K =>
    hurewicz (Q.special _) _ (fun i h => isZero_of_eqv (Q.isEqv ℤ _) (hc i h).2) K k k.le_succ
  rw [← isEqv_mu_rel Q hR.1 (hu.onto s₁) (hu.onto s₂) (ih X),
    eqv_square (mu_res Q u (low_map u)).symm (isEqv_smash Y (eqv_iso (hu.isIso _))) (eqv_iso (hu.isIso _)), isEqv_mu_rel Q hR.1 s₁ s₂ (ih _)]
  refine ((hp_corner (k := k) (R := Q.on.obj (smash Y (un.obj R))) (Q.special _) r).square (a := (stableSimplicialChains _).map (mu _ Y R Q))
    (b := (stableSimplicialChains _).map (Q.into _).hom) (Q.isEqv _ _) fun j => ((CommSq.mk ?_).map (stableSimplicialChains _)).w).1 (hY _ _ _ (hp_corner (k := k) hR r))
  exact smash_ext fun n K y φ => congrArg (fun y => ap (Q.into _).hom (pair (Y := Y) y (ap (corner k R (r.rep j)).hom φ))) (Y.V.map_id_apply n y).symm

end ArtinAllFields.GammaSpaceModel.Dual
