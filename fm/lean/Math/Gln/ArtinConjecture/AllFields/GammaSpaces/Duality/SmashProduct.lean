import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.Cells
import Gln.ArtinConjecture.AllFields.GammaSpaces.Duality.EquivariantForms
import Gln.ArtinConjecture.AllFields.GammaSpaces.StableHomology.Properties
open CategoryTheory Limits Opposite Simplicial MonoidalCategory AlgebraicTopology ArtinAllFields.Tr
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Dual

variable {A S 𝕜 Λ : Type} [CommGroup A] [MulAction A S] [CommRing 𝕜] [CommRing Λ] {m n : SimplexCategoryᵒᵖ} {K : FinPt}

section plain
variable {E E' F F' : GSp}

variable (E) in
def nullEndomorphism : E ⟶ E := mkHom _ _ basePointUnder (by simp) (by simp)

lemma nullEndomorphism_nat (f : E ⟶ E') : nullEndomorphism E ≫ f = f ≫ nullEndomorphism E' := ap_ext fun _ _ => ap_nul_comm f

lemma homologyMap_congr {i : ℕ} {P Q : ChainComplex (ModuleCat.{0} 𝕜) ℕ} (f g : P ⟶ Q) (h : f.f i = g.f i) :
    HomologicalComplex.homologyMap f i = HomologicalComplex.homologyMap g i := by
  rw [← cancel_epi (P.homologyπ i), HomologicalComplex.homologyπ_naturality, HomologicalComplex.homologyπ_naturality]
  congr 1
  simp [← cancel_mono (Q.iCycles i), h]

variable (𝕜) in
lemma isZero_homology_of_forall_nul_eq {i : ℕ} (h : ∀ K (x : GammaElement E (op ⦋i⦌) K), basePointUnder x = x) : IsZero ((H 𝕜 i).obj E) := by
  let b : E ⟶ cst.obj ((level .nil).obj E) := mkHom _ _ (gm (E := E) (FinPt.null _ .nil)) (fun θ x => (fc_gm_comm θ _ x).symm)
    fun u x => (gm_gm u _ x).trans (congrArg (gm · x) (FinPt.comp_null u))
  let c : cst.obj ((level .nil).obj E) ⟶ E := Formal.baseIncl.app E
  have e : (H 𝕜 i).map (b ≫ c) = (H 𝕜 i).map (𝟙 _) := homologyMap_congr _ _ <|
    congrArg (fun t : E _⦋i⦌ ⟶ E _⦋i⦌ => (lin 𝕜).map ((bar.map t).app (op ⦋i⦌))) (GammaSet₂.hom_ext (f := (b ≫ c).app _) (g := 𝟙 _)
      fun K x => (gm_gm (E := E) (FinPt.null K .nil) (FinPt.null .nil K) x).trans (h K x))
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← e, Functor.map_comp,
    (acyclic_cst 𝕜 _ i).eq_of_src ((H 𝕜 i).map c) 0, comp_zero]

def IsElementwisePushout (f : E ⟶ E') (g : E ⟶ F) (u : E' ⟶ F') (v : F ⟶ F') : Prop := ∀ n K, (∀ x : GammaElement F' n K, (∃ b, ap u b = x) ∨ ∃ c, ap v c = x) ∧
  ∀ (T : Type) (φ : GammaElement E' n K → T) (ψ : GammaElement F n K → T), (∀ a, φ (ap f a) = ψ (ap g a)) →
    ∃ ξ : GammaElement F' n K → T, (∀ b, ξ (ap u b) = φ b) ∧ ∀ c, ξ (ap v c) = ψ c

variable {f : E ⟶ E'} {g : E ⟶ F} {u : E' ⟶ F'} {v : F ⟶ F'}

lemma IsElementwisePushout.of (s : IsPushout f g u v) : IsElementwisePushout f g u v := fun n K => by
  have s := (s.map ((evaluation _ _).obj n)).map ((evaluation _ _).obj K)
  refine ⟨Types.eq_or_eq_of_isPushout s, fun T φ ψ h => ?_⟩
  obtain ⟨ξ, h1, h2⟩ := s.exists_desc (↾φ) (↾ψ) (ConcreteCategory.hom_ext _ _ h)
  exact ⟨fun x => ξ x, ConcreteCategory.congr_hom h1, ConcreteCategory.congr_hom h2⟩

lemma IsElementwisePushout.isPushout (h : IsElementwisePushout f g u v) (w : f ≫ u = g ≫ v) : IsPushout f g u v := by
  refine IsPushout.of_forall_isPushout_app fun n => IsPushout.of_forall_isPushout_app fun K => ?_
  choose ξ h1 h2 using fun s : PushoutCocone ((f.app n).app K) ((g.app n).app K) =>
    (h n K).2 s.pt (fun x => s.inl x) (fun x => s.inr x) (ConcreteCategory.congr_hom s.condition)
  refine ⟨⟨congr_app (congr_app w n) K⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s => ↾ξ s) (fun s => ConcreteCategory.hom_ext _ _ (h1 s))
    (fun s => ConcreteCategory.hom_ext _ _ (h2 s)) fun s t e1 e2 => ConcreteCategory.hom_ext _ _ fun x => ?_⟩⟩
  rcases (h n K).1 x with ⟨b, rfl⟩ | ⟨b, rfl⟩
  exacts [(ConcreteCategory.congr_hom e1 b).trans (h1 s b).symm, (ConcreteCategory.congr_hom e2 b).trans (h2 s b).symm]

variable (𝕜) in
lemma Inj.isEqv (h : Inj f) (h' : ∀ n K (x : GammaElement E' n K), basePointUnder x = x ∨ ∃ y, ap f y = x) : IsEqv 𝕜 f := by
  have := h.mono
  refine (collapse.isEqv_iff 𝕜 f).2 fun i => isZero_homology_of_forall_nul_eq 𝕜 fun K x => ?_
  rcases (IsElementwisePushout.of (collapse.isPushout f) _ K).1 x with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rcases h' _ _ b with e | ⟨y, rfl⟩
    · rw [← ap_nul_comm, e]
    · rw [← ap_comp, (collapse.isPushout f).w, ← ap_nul_comm]; rfl
  · rw [← ap_nul_comm]; rfl

def IsSimplicialQuasiIso {P Q : SimplicialObject (ModuleCat.{0} 𝕜)} (f : P ⟶ Q) : Prop := QuasiIso ((alternatingFaceMapComplex _).map f)

lemma IsSimplicialQuasiIso.iso {P Q : SimplicialObject (ModuleCat.{0} 𝕜)} (e : P ≅ Q) : IsSimplicialQuasiIso e.hom := by unfold IsSimplicialQuasiIso; infer_instance

lemma IsSimplicialQuasiIso.square {P Q P' Q' : SimplicialObject (ModuleCat.{0} 𝕜)} {f : P ⟶ Q} {g : P ⟶ P'} {u : Q ⟶ Q'} {v : P' ⟶ Q'} (w : f ≫ u = g ≫ v)
    (hg : IsSimplicialQuasiIso g) (hu : IsSimplicialQuasiIso u) : IsSimplicialQuasiIso f ↔ IsSimplicialQuasiIso v := by
  unfold IsSimplicialQuasiIso at *
  rw [← quasiIso_iff_comp_right _ ((alternatingFaceMapComplex _).map u), ← Functor.map_comp, w, Functor.map_comp, quasiIso_iff_comp_left]

lemma eqv_square (w : f ≫ u = g ≫ v) (hg : IsEqv 𝕜 g) (hu : IsEqv 𝕜 u) : IsEqv 𝕜 f ↔ IsEqv 𝕜 v :=
  IsSimplicialQuasiIso.square ((CommSq.mk w).map (stableSimplicialChains 𝕜)).w hg hu

lemma eqv_iso (_ : IsIso f) : IsEqv 𝕜 f := by unfold IsEqv; infer_instance

variable (E) in
def copies (J : Type) : GSp := cst.obj ((Functor.const _).obj J) ⊗ E

variable (E) in
def copy {J : Type} (j : J) : E ⟶ copies E J := mkHom _ _ (fun x => (j, x)) (fun _ _ => rfl) fun _ _ => rfl

def copiesDesc {J : Type} (f : J → (E ⟶ F)) : copies E J ⟶ F :=
  mkHom _ _ (fun x => ap (f x.1) x.2) (fun θ x => app_simplicialOp (f x.1) θ x.2) fun u x => ap_gm (f x.1) u x.2

variable (E) in
def copiesColimit (J : Type) : IsColimit (Cofan.mk (copies E J) (copy E)) :=
  mkCofanColimit _ (fun t => copiesDesc t.inj) (fun _ _ => rfl) fun _ _ h => ap_ext fun _ _ x => ap_congr (h x.1) x.2

variable (σ : 𝕜 →+* Λ) {L L' : SimplicialObject (ModuleCat.{0} Λ)}

def Res : SimplicialObject (ModuleCat.{0} Λ) ⥤ SimplicialObject (ModuleCat.{0} 𝕜) := each _ (ModuleCat.restrictScalars σ)

def toSl : stableSimplicialChains 𝕜 ⟶ sl Λ ⋙ Res σ := resolvedToUnderivedChains 𝕜 ≫ (Functor.whiskeringRight _ _ _).map (linRestrict σ)

def hur (w : (sl Λ).obj E ⟶ L) : (stableSimplicialChains 𝕜).obj E ⟶ (Res σ).obj L := (toSl σ).app E ≫ (Res σ).map w

lemma hurewicz_naturality {w : (sl Λ).obj E ⟶ L} {w' : (sl Λ).obj E' ⟶ L'} {t : L ⟶ L'} (h : (sl Λ).map f ≫ w' = w ≫ t) :
    (stableSimplicialChains 𝕜).map f ≫ hur σ w' = hur σ w ≫ (Res σ).map t :=
  ((CommSq.mk ((toSl σ).naturality f)).vert_comp ((CommSq.mk h).map (Res σ))).w

end plain

variable {Y Y' : Space A} {E E' F F' : Action GSp A}

lemma inj_smash (u : Y ⟶ Y') (hu : ∀ n, Function.Injective (u.hom.app n)) {f : E ⟶ E'} (h : Inj f.hom) : Inj (smashMap u f).hom := by
  intro n K z z' e
  have st {y : Y.V.obj n} (hy : Stuck A (u.hom.app n y : Y'.V.obj n)) : Stuck A y := hy.imp fun a h => ⟨h.1, hu n ((hom_smul u a y).trans h.2)⟩
  let P : GammaElement (smash Y' E').V n K → Prop := pairLift
    (fun y' e' => ∃ y e, u.hom.app n y = y' ∧ pair y e = z ∧ (ap f.hom e = e' ∨ Stuck A y ∧ basePointUnder (ap f.hom e) = basePointUnder e'))
    (fun a y' e' => propext <| by
      rw [(MulAction.surjective a).exists]
      refine exists_congr fun y => .symm ?_
      have : Stuck A (a • y) ↔ Stuck A y := ⟨fun h => by simpa using h.smul a⁻¹, (·.smul a)⟩
      rw [(MulAction.surjective a).exists]
      simp [hom_smul, this])
    fun y' e' hy => propext <| exists₂_congr fun y e => and_congr_right fun h => and_congr_right fun _ => by
      simp only [st (h ▸ hy), true_and, nul_idempotent]
      rw [or_iff_right_of_imp fun h => by rw [h, nul_idempotent], or_iff_right_of_imp (congrArg basePointUnder)]
  have key : ∀ x, P (ap (smashMap u f).hom x) ↔ x = z := pair_ind fun y e => ⟨by
    rintro ⟨y', e', h1, h2, h3⟩
    obtain rfl := hu n h1
    rcases h3 with h3 | ⟨hy, h3⟩
    · rwa [h n K h3] at h2
    · rw [← ap_nul_comm, ← ap_nul_comm] at h3
      rwa [← pair_stuck hy, h n K h3, pair_stuck hy] at h2, fun h => ⟨y, e, rfl, h, .inl rfl⟩⟩
  exact ((key z').1 (e ▸ (key z).2 rfl)).symm

lemma smash_pushout (Y : Space A) {f : E ⟶ E'} {g : E ⟶ F} {u : E' ⟶ F'} {v : F ⟶ F'} (s : IsPushout f.hom g.hom u.hom v.hom) :
    IsPushout (smashMap (𝟙 Y) f).hom (smashMap (𝟙 Y) g).hom (smashMap (𝟙 Y) u).hom (smashMap (𝟙 Y) v).hom := by
  refine IsElementwisePushout.isPushout (fun n K => ?_) (smash_ext fun _ _ y e => congrArg (pair y) (ap_congr s.w e))
  obtain ⟨c, d⟩ := IsElementwisePushout.of s n K
  refine ⟨?_, fun T φ ψ h => ?_⟩
  · refine pair_ind fun y e => ?_
    rcases c e with ⟨b, rfl⟩ | ⟨b, rfl⟩
    exacts [.inl ⟨pair y b, rfl⟩, .inr ⟨pair y b, rfl⟩]
  choose ξ h1 h2 using fun y => d T (fun e => φ (pair y e)) (fun e => ψ (pair y e)) fun e => h (pair y e)
  refine ⟨pairLift ξ (fun a y e => ?_) fun y e hy => ?_, pair_ind h1, pair_ind h2⟩
  · rcases c e with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp only [← ap_smul, h1, h2, pair_smul, smul_pair]
  · rcases c e with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp only [← ap_nul_comm, h1, h2, pair_stuck hy]

variable (A S) in
def discr : Space A := spaceMk (fun _ => S) (fun _ x => x) (· • ·) (by simp) (by simp) (by simp) (by simp [mul_smul]) (by simp)

variable (Y) in
def rows : SimplicialObject (Space A) where
  obj m := discr A (Y.V.obj m)
  map θ := homMk (fun _ y => Y.V.map θ y) (fun _ _ => rfl) fun _ => face_smul (X := Y) θ
  map_id m := hom_ext' fun _ y => Y.V.map_id_apply m y
  map_comp θ η := hom_ext' fun _ y => Y.V.map_comp_apply θ η y

variable (E) in
def smashF : Space A ⥤ GSp where
  obj Y := (smash Y E).V
  map f := (smashMap f (𝟙 E)).hom
  map_id _ := smash_ext fun _ _ _ _ => rfl
  map_comp _ _ := smash_ext fun _ _ _ _ => rfl

variable (Y E) in
def smashDiag : (diagonal _).obj (rows Y ⋙ smashF E) ≅ (smash Y E).V :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => GammaSet₂.hom_ext (by rintro K ⟨x⟩; rfl)

variable (E) in
def slice (s : S) : E.V ⟶ (smash (discr A S) E).V := mkHom _ _ (pair (Y := discr A S) s) (fun _ _ => rfl) fun _ _ => rfl

variable (𝕜 E) in
lemma isEqv_slices (r : Reps A S) : IsEqv 𝕜 (copiesDesc fun j => slice E (r.rep j)) := by
  refine Inj.isEqv 𝕜 (fun n K => ?_) fun n K => pair_ind fun y e => ?_
  · obtain ⟨F, h1, h2⟩ := r.extend (fun a j (e : GammaElement E.V n K) => some (j, a • e)) fun _ => none
    have h3 (a : A) (s e) : F (a • s) e = F s (a • e) := by
      rcases r.cases s with hs | ⟨b, j, rfl⟩
      · rw [h2 _ hs, h2 _ (hs.smul a)]
      · simp [smul_smul, h1, mul_comm]
    have h4 (x : r.J × GammaElement E.V n K) : F (r.rep x.1) x.2 = some x := by simpa using congrFun (h1 1 x.1) x.2
    exact fun x y e => Option.some_injective _ <| (h4 x).symm.trans <|
      (congrArg (pairLift (Y := discr A S) F h3 fun y e hy => by rw [h2 y hy]) e).trans (h4 y)
  · rcases r.cases y with hs | ⟨a, j, rfl⟩
    · exact .inl (pair_stuck (Y := discr A S) hs e)
    · exact .inr ⟨(j, a • e), (smul_pair (Y := discr A S) a (r.rep j) e).symm⟩

theorem isEqv_smash (Y : Space A) {f : E ⟶ E'} (h : IsEqv 𝕜 f.hom) : IsEqv 𝕜 (smashMap (𝟙 Y) f).hom := by
  let t : smashF E ⟶ smashF E' := ⟨fun Y => (smashMap (𝟙 Y) f).hom, fun _ _ _ => smash_ext fun _ _ _ _ => rfl⟩
  refine (eqv_square (g := (smashDiag Y E).hom) (u := (smashDiag Y E').hom) (GSp.hom_ext fun _ _ _ => rfl) (eqv_iso inferInstance)
    (eqv_iso inferInstance) (f := (diagonal _).map (Functor.whiskerLeft (rows Y) t))).1 (Formal.isEqv_diagonal 𝕜 _ fun m => ?_)
  obtain ⟨r⟩ := nonempty_reps A (Y.V.obj m)
  exact (eqv_square (f := cst.obj ((Functor.const _).obj r.J) ◁ f.hom) (by rfl) (isEqv_slices 𝕜 E r) (isEqv_slices 𝕜 E' r)).1
    (ConnMap.quasiIso fun _ => connMap_cst_tensor 𝕜 _ (.of_quasiIso h))

variable (σ : 𝕜 →+* Λ) {χ : A →* Λ} {L : SimplicialObject (ModuleCat.{0} Λ)}

lemma quasiIso_hurewicz_sum {E Z : GSp} {L' : SimplicialObject (ModuleCat.{0} Λ)} {J : Type} {i : J → (E ⟶ Z)} {t : J → (L ⟶ L')} (hi : IsColimit (Cofan.mk _ i))
    (ht : IsColimit (Cofan.mk _ t)) {w : (sl Λ).obj E ⟶ L} {w'} (c : ∀ j, (sl Λ).map (i j) ≫ w' = w ≫ t j) (h : IsSimplicialQuasiIso (hur σ w)) : IsSimplicialQuasiIso (hur σ w') := by
  have : PreservesColimitsOfShape (Discrete J) (Res σ) := by unfold Res; infer_instance
  have : PreservesColimitsOfShape (Discrete J) (alternatingFaceMapComplex (ModuleCat.{0} 𝕜)) :=
    HomologicalComplex.preservesColimitsOfShape_of_eval _ fun n => inferInstanceAs (PreservesColimitsOfShape _ ((evaluation _ _).obj (op ⦋n⦌)))
  exact ConnMap.quasiIso fun _ => ConnMap.colimit (Discrete.natTrans (F := Discrete.functor fun _ : J => (ch 𝕜).obj E)
      (G := Discrete.functor fun _ : J => (Res σ ⋙ alternatingFaceMapComplex _).obj L) fun _ => (alternatingFaceMapComplex _).map (hur σ w))
    (isColimitCofanMkObjOfIsColimit (ch 𝕜) _ _ hi) (isColimitCofanMkObjOfIsColimit (Res σ ⋙ alternatingFaceMapComplex _) _ _ ht) _
    (fun j => congrArg (alternatingFaceMapComplex _).map (hurewicz_naturality σ (c j.1))) fun _ => .of_quasiIso h

lemma quasiIso_hurewicz_diagonal {E : SimplicialObject GSp} {L : SimplicialObject (SimplicialObject (ModuleCat.{0} Λ))} (w : E ⋙ sl Λ ⟶ L)
    (w' : (sl Λ).obj ((diagonal _).obj E) ⟶ (diagonal _).obj L) (c : ∀ n, (w.app n).app n = w'.app n) (h : ∀ n, IsSimplicialQuasiIso (hur σ (E := E.obj n) (w.app n))) :
    IsSimplicialQuasiIso (hur σ w') := by
  let τ : E ⋙ stableSimplicialChains 𝕜 ⟶ L ⋙ Res σ := ⟨fun n => hur σ (E := E.obj n) (w.app n), fun _ _ θ => hurewicz_naturality σ (w.naturality θ)⟩
  let e : (diagonal _).obj (E ⋙ stableSimplicialChains 𝕜) ≅ (stableSimplicialChains 𝕜).obj ((diagonal _).obj E) := NatIso.ofComponents (fun _ => Iso.refl _) fun {m n} θ =>
    (Category.comp_id _).trans (((lin 𝕜).map_comp ((flatResolution.map (E.map θ)).app m) ((flatResolution.obj (E.obj n)).map θ)).symm.trans (Category.id_comp _).symm)
  refine (IsSimplicialQuasiIso.square (f := (diagonal _).map τ) (NatTrans.ext (funext fun n => ?_)) (.iso e) (.iso (Iso.refl _))).1
    (ConnMap.quasiIso fun c => connMap_diagonal τ c fun _ => .of_quasiIso (h _))
  exact congrArg (((toSl σ).app (E.obj n)).app n ≫ (ModuleCat.restrictScalars σ).map ·) (c n)

theorem quasiIso_hurewicz_smashForm (hχ : Faithful χ) {w : (sl Λ).obj E.V ⟶ L} (hw : IsEquivariantForm₄ χ w) (h : IsSimplicialQuasiIso (hur σ w)) (Y : Space A) :
    IsSimplicialQuasiIso (hur σ (smashForm hχ hw Y)) := by
  have triv (S : Type) [MulAction A S] {m n} (θ : m ⟶ n) (x : TwistedCoefficientModule χ S) : ((linearize χ).obj (discr A S)).map θ x = x :=
    LinearMap.congr_fun (f := (((linearize χ).obj (discr A S)).map θ).hom) (g := .id) (gen_ext fun y => map_gen θ y) x
  have key (S : Type) [MulAction A S] : IsSimplicialQuasiIso (hur σ (smashForm hχ hw (discr A S))) := by
    obtain ⟨r⟩ := nonempty_reps A S
    obtain ⟨b, hb⟩ := hχ.exists_basis r.rep r.inj fun s hs => (r.cases s).resolve_left fun ⟨a, h1, h2⟩ => h1 (hs a h2)
    let t (j : r.J) : L ⟶ (linearize χ).obj (discr A S) ⊗ L := ⟨fun n => ModuleCat.ofHom (TensorProduct.mk Λ (TwistedCoefficientModule χ S) (L.obj n) (b j)),
      fun _ _ θ => ModuleCat.hom_ext (LinearMap.ext fun x => congrArg (· ⊗ₜ[Λ] L.map θ x) (triv S θ (b j)).symm)⟩
    refine quasiIso_hurewicz_sum σ (t := t) (copiesColimit E.V r.J) (w' := (sl Λ).map (copiesDesc fun j => slice E (r.rep j)) ≫ smashForm hχ hw _) ?_ ?_ h |>
      (IsSimplicialQuasiIso.square (hurewicz_naturality σ (Category.comp_id _).symm).symm (isEqv_slices 𝕜 E r) (.iso ((Res σ).mapIso (Iso.refl _)))).1
    · refine evaluationJointlyReflectsColimits _ fun n => (isColimitMapCoconeCofanMkEquiv _ _ _).symm ?_
      exact mkCofanColimit _ (fun s => ModuleCat.ofHom (TensorProduct.lift (b.constr Λ fun j => (s.inj j).hom)))
        (fun s j => ModuleCat.hom_ext (b.constr_basis Λ (fun j => (s.inj j).hom) j))
        fun s f e => ModuleCat.hom_ext <| TensorProduct.ext <| b.ext fun j =>
          (congrArg ModuleCat.Hom.hom (e j)).trans (b.constr_basis Λ (fun j => (s.inj j).hom) j).symm
    · refine fun j => sl_ext fun n x => ?_
      rw [← Functor.map_comp_assoc, NatTrans.comp_app, ModuleCat.comp_apply, app_lm]
      exact (smashForm_pair hχ hw (Y := discr A S) (r.rep j) x).trans (congrArg (· ⊗ₜ[Λ] w.app n (lm Λ x)) (hb j).symm)
  let τ : smashF E ⋙ sl Λ ⟶ linearize χ ⋙ tensorRight L :=
    ⟨smashForm hχ hw, fun _ _ f => smashForm_nat hχ hw hw f (𝟙 E) (𝟙 L) (by simp)⟩
  let e : (diagonal _).obj (rows Y ⋙ linearize χ ⋙ tensorRight L) ≅ (linearize χ).obj Y ⊗ L :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun {m n} θ => ModuleCat.MonoidalCategory.tensor_ext fun x y =>
      congrArg (· ⊗ₜ[Λ] L.map θ y) (triv (Y.V.obj n) θ (((linearize χ).obj Y).map θ x))
  refine (IsSimplicialQuasiIso.square (hurewicz_naturality σ (f := (smashDiag Y E).hom) (t := e.hom) (w := (sl Λ).map (smashDiag Y E).hom ≫ smashForm hχ hw Y ≫ e.inv)
    (by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])).symm (.iso ((stableSimplicialChains 𝕜).mapIso _)) (.iso ((Res σ).mapIso e))).1 ?_
  refine quasiIso_hurewicz_diagonal σ (E := rows Y ⋙ smashF E) (Functor.whiskerLeft (rows Y) τ) _ (fun n => ModuleCat.hom_ext ?_) fun n => key _
  refine lm_ext (E := (smash Y E).V) (pair_ind fun y x => (smashForm_pair hχ hw (Y := discr A (Y.V.obj n)) y x).trans ?_)
  exact (smashForm_pair hχ hw y x).symm.trans (congrArg ((smashForm hχ hw Y).app n) (app_lm (smashDiag Y E).hom (pair y x)).symm)

end ArtinAllFields.GammaSpaceModel.Dual
