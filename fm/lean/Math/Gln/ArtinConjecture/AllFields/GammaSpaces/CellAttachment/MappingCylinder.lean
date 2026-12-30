import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.Retractions
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

variable {Γ A R : Type} [Group Γ] [CommGroup A] [CommRing R] (χ : A →* R) {U V V' U₁ V₁ V₁' W : SimplicialGSet (Γ × A)} (s : U ⟶ V) (t : U ⟶ V')
  {m n : SimplexCategory}

inductive DoubleCylinderSimplex (s : U ⟶ V) (t : U ⟶ V') (n : SimplexCategory)
  | l (v : V.S n)
  | r (v : V'.S n)
  | mid (u : U.S n) (α : IntervalSimplex n) (h : α ≠ ⊥) (h' : α ≠ ⊤)

namespace DoubleCylinderSimplex
variable {s t}
open Classical in
def mk (u : U.S n) (α : IntervalSimplex n) : DoubleCylinderSimplex s t n := if h : α = ⊥ then l (s.f u) else if h' : α = ⊤ then r (t.f u) else mid u α h h'

@[simp] lemma mk_bot (u : U.S n) : (mk u ⊥ : DoubleCylinderSimplex s t n) = l (s.f u) := dif_pos rfl
@[simp] lemma mk_top (u : U.S n) : (mk u ⊤ : DoubleCylinderSimplex s t n) = r (t.f u) := (dif_neg top_ne_bot).trans (dif_pos rfl)
lemma mk_mid {α : IntervalSimplex n} (h h') (u : U.S n) : (mk u α : DoubleCylinderSimplex s t n) = mid u α h h' := (dif_neg h).trans (dif_neg h')

@[elab_as_elim] lemma ind {P : DoubleCylinderSimplex s t n → Prop} (l : ∀ v, P (l v)) (r : ∀ v, P (r v)) (mk : ∀ u α, α ≠ ⊥ → α ≠ ⊤ → P (mk u α)) : ∀ x, P x :=
  DoubleCylinderSimplex.rec l r fun u α h h' => by rw [← mk_mid]; exact mk u α h h'

section
variable {T : Type} (f : V.S n → T) (g : V'.S n → T) (k : U.S n → IntervalSimplex n → T)
def elim (_ : ∀ u, k u ⊥ = f (s.f u) ∧ k u ⊤ = g (t.f u)) : DoubleCylinderSimplex s t n → T := DoubleCylinderSimplex.rec f g fun u α _ _ => k u α

@[simp] lemma elim_l (h v) : (l v : DoubleCylinderSimplex s t n).elim f g k h = f v := rfl
@[simp] lemma elim_r (h v) : (r v : DoubleCylinderSimplex s t n).elim f g k h = g v := rfl
@[simp] lemma elim_mk (h u α) : (mk u α : DoubleCylinderSimplex s t n).elim f g k h = k u α := by
  unfold mk; split_ifs with h₁ h₂
  exacts [h₁ ▸ (h u).1.symm, h₂ ▸ (h u).2.symm, rfl]
end

instance : SMul (Γ × A) (DoubleCylinderSimplex s t n) := ⟨fun g => elim (fun v => l (g • v)) (fun v => r (g • v)) (fun u => mk (g • u)) (by simp)⟩
@[simp] lemma smul_l (g : Γ × A) (v) : g • (l v : DoubleCylinderSimplex s t n) = l (g • v) := rfl
@[simp] lemma smul_r (g : Γ × A) (v) : g • (r v : DoubleCylinderSimplex s t n) = r (g • v) := rfl
@[simp] lemma smul_mk (g : Γ × A) (u α) : g • (mk u α : DoubleCylinderSimplex s t n) = mk (g • u) α := elim_mk ..

instance : MulAction (Γ × A) (DoubleCylinderSimplex s t n) where
  one_smul x := by cases x using ind <;> simp
  mul_smul g h x := by cases x using ind <;> simp [mul_smul]
end DoubleCylinderSimplex

abbrev doubleMappingCylinder : SimplicialGSet (Γ × A) where
  S := DoubleCylinderSimplex s t
  face θ := DoubleCylinderSimplex.elim (fun v => .l (V.face θ v)) (fun v => .r (V'.face θ v)) (fun u α => .mk (U.face θ u) (α.face θ)) (by simp)
  face_id n x := by cases x using DoubleCylinderSimplex.ind <;> simp
  face_face θ η x := by cases x using DoubleCylinderSimplex.ind <;> simp
  face_smul θ g x := by cases x using DoubleCylinderSimplex.ind <;> simp

abbrev inl : V ⟶ doubleMappingCylinder s t := { f := .l }
abbrev inr : V' ⟶ doubleMappingCylinder s t := { f := .r }

variable {s t} {s₁ : U₁ ⟶ V₁} {t₁ : U₁ ⟶ V₁'}

abbrev cylinderDesc (b : V ⟶ W) (c : V' ⟶ W) (h : ∀ n (u : U.S n), b.f (s.f u) = c.f (t.f u)) : doubleMappingCylinder s t ⟶ W where
  f := DoubleCylinderSimplex.elim b.f c.f (fun u _ => b.f (s.f u)) fun u => ⟨rfl, h _ u⟩
  face θ x := by cases x using DoubleCylinderSimplex.ind <;> simp
  smul g x := by cases x using DoubleCylinderSimplex.ind <;> simp

abbrev cylinderMap (a : U ⟶ U₁) (b : V ⟶ V₁) (c : V' ⟶ V₁') (h : ∀ n (u : U.S n), s₁.f (a.f u) = b.f (s.f u))
    (h' : ∀ n (u : U.S n), t₁.f (a.f u) = c.f (t.f u)) : doubleMappingCylinder s t ⟶ doubleMappingCylinder s₁ t₁ where
  f := DoubleCylinderSimplex.elim (fun v => .l (b.f v)) (fun v => .r (c.f v)) (fun u => .mk (a.f u)) (by simp [h, h'])
  face θ x := by cases x using DoubleCylinderSimplex.ind <;> simp
  smul g x := by cases x using DoubleCylinderSimplex.ind <;> simp

lemma RelFree.cylinderMap {a : U ⟶ U₁} {b : V ⟶ V₁} {c : V' ⟶ V₁'} (ha : RelFree a) (hb : RelFree b) (hc : RelFree c) (h h') :
    RelFree (cylinderMap a b c h h' : doubleMappingCylinder s t ⟶ doubleMappingCylinder s₁ t₁) where
  inj n x y := by
    rcases x with x | x | ⟨x, α, h₁, h₂⟩ <;> rcases y with y | y | ⟨y, β, h₃, h₄⟩ <;>
      simp [DoubleCylinderSimplex.elim, DoubleCylinderSimplex.mk, (ha.inj n).eq_iff, (hb.inj n).eq_iff, (hc.inj n).eq_iff, *]
  free g y hg e := by
    cases y using DoubleCylinderSimplex.ind with
    | l v => exact (hb.free g v hg (by simpa using e)).imp (fun h a => by simp [h a]) fun ⟨x, h⟩ => ⟨.l x, by simp [h]⟩
    | r v => exact (hc.free g v hg (by simpa using e)).imp (fun h a => by simp [h a]) fun ⟨x, h⟩ => ⟨.r x, by simp [h]⟩
    | mk u α h₁ h₂ =>
      rw [DoubleCylinderSimplex.smul_mk, DoubleCylinderSimplex.mk_mid h₁ h₂, DoubleCylinderSimplex.mk_mid h₁ h₂] at e
      exact (ha.free g u hg (by simpa using e)).imp (fun h a => by simp [h a]) fun ⟨x, h⟩ => ⟨.mk x α, by simp [h]⟩

variable (s t)

lemma IntervalSimplex.factor (θ : n ⟶ m) (α : Fin (n.len + 1) →o Bool) :
    ∃ (η : n ⟶ ⦋m.len + 1⦌) (ζ : ⦋m.len + 1⦌ ⟶ m) (β : IntervalSimplex _), η ≫ ζ = θ ∧ β.face η = α := by
  let k := (Finset.univ.filter fun i => α i = false).sup θ.toOrderHom
  have h₀ (i) (h : α i = false) : θ.toOrderHom i ≤ k := Finset.le_sup (by simpa)
  have h₁ (i) (h : α i = true) : k ≤ θ.toOrderHom i :=
    Finset.sup_le fun j hj => θ.toOrderHom.monotone (α.monotone.reflect_lt (by simp_all)).le
  clear_value k
  let η (i) : Fin (m.len + 2) := bif α i then (θ.toOrderHom i).succ else (θ.toOrderHom i).castSucc
  have hη : Monotone η := fun i j h => by
    have : (θ.toOrderHom i).1 ≤ θ.toOrderHom j := θ.toOrderHom.monotone h
    have := Bool.le_iff_imp.1 (α.monotone h)
    revert this; simp only [η, Fin.le_def]
    cases α i <;> cases α j <;> simp [-Fin.val_fin_le] <;> omega
  refine ⟨SimplexCategory.Hom.mk ⟨η, hη⟩, SimplexCategory.σ k, ⟨fun j => decide (k.castSucc < j), fun _ _ h =>
    Bool.le_iff_imp.2 fun e => decide_eq_true ((of_decide_eq_true e).trans_le h)⟩, SimplexCategory.Hom.ext _ _ ?_, ?_⟩ <;>
    refine OrderHom.ext _ _ (funext fun i => ?_)
  · show k.predAbove (η i) = θ.toOrderHom i
    cases h : α i <;> simp only [η, h]
    exacts [Fin.predAbove_castSucc_of_le _ _ (h₀ i h), Fin.predAbove_succ_of_le _ _ (h₁ i h)]
  · show decide (k.castSucc < η i) = α i
    cases h : α i <;> simp [η, h, h₀, h₁]

lemma dim_mappingCylinder_succ {d : ℕ} (hU : Dim U d) (hV : Dim V (d + 1)) (hV' : Dim V' (d + 1)) : Dim (doubleMappingCylinder s t) (d + 1) := fun n x => by
  cases x using DoubleCylinderSimplex.ind with
  | l v => exact (hV n v).map (inl s t)
  | r v => exact (hV' n v).map (inr s t)
  | mk u α =>
    obtain ⟨m, θ, y, h, rfl⟩ := hU n u
    obtain ⟨η, ζ, β, rfl, rfl⟩ := IntervalSimplex.factor θ α
    exact ⟨_, η, .mk (U.face ζ y) β, Nat.succ_le_succ h, by simp⟩

abbrev cylinderProjection₃ : doubleMappingCylinder s (𝟙 U) ⟶ V := cylinderDesc (𝟙 V) s fun _ _ => rfl
abbrev cylinderGlue : doubleMappingCylinder s (𝟙 U) ⟶ doubleMappingCylinder s t := cylinderMap (𝟙 U) (𝟙 V) t (fun _ _ => rfl) fun _ _ => rfl

instance quasiIso_cylinderProjection₃ : QuasiIso ((C χ).map (cylinderProjection₃ s)) := by
  refine quasiIso_of_retract χ _ (fun _ => .l) (fun n β => DoubleCylinderSimplex.elim .l (fun u => .mk u β) (fun u α => .mk u (α ⊓ β)) (by simp))
    (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ <;> intro n x <;> cases x using DoubleCylinderSimplex.ind <;> simp

instance mono_inr : Mono ((C χ).map (inr s t)) :=
  mono_of_mono_f _ fun _ => (ModuleCat.mono_iff_injective _).2 (map_injective χ _ fun _ _ => DoubleCylinderSimplex.r.inj)

lemma isPushout_map_cylinderGlue : IsPushout ((C χ).map (inr s (𝟙 U))) ((C χ).map t) ((C χ).map (cylinderGlue s t)) ((C χ).map (inr s t)) := by
  have w : (C χ).map (inr s (𝟙 U)) ≫ (C χ).map (cylinderGlue s t) = (C χ).map t ≫ (C χ).map (inr s t) := by
    rw [← Functor.map_comp, ← Functor.map_comp]; rfl
  have (i : ℕ) : IsPushout (((C χ).map (inr s (𝟙 U))).f i) (((C χ).map t).f i) (((C χ).map (cylinderGlue s t)).f i) (((C χ).map (inr s t)).f i) := by
    refine IsPushout.mk' (congrArg (·.f i) w) (fun T a b h h' => ModuleCat.hom_ext (lin_ext fun x => ?_)) fun T a b h => ?_
    · cases x using DoubleCylinderSimplex.ind with
      | l v => simpa using congrArg (·.hom (gen χ (doubleMappingCylinder s (𝟙 U)) (.l v))) h
      | r v => simpa using congrArg (·.hom (gen χ _ v)) h'
      | mk u α => simpa using congrArg (·.hom (gen χ (doubleMappingCylinder s (𝟙 U)) (.mk u α))) h
    · obtain ⟨c, hc⟩ := exists_lift χ (doubleMappingCylinder s t) (i := i) (DoubleCylinderSimplex.elim (fun v => a (gen χ (doubleMappingCylinder s (𝟙 U)) (.l v))) (fun v => b (gen χ _ v))
        (fun u α => a (gen χ (doubleMappingCylinder s (𝟙 U)) (.mk u α))) fun u => by simpa using congrArg (·.hom (gen χ _ u)) h)
        fun a x => by cases x using DoubleCylinderSimplex.ind <;> simp [← map_smul, ← gen_smul]
      obtain ⟨c, rfl⟩ := ModuleCat.hom_surjective c
      exact ⟨c, ModuleCat.hom_ext (lin_ext fun x => by
          cases x using DoubleCylinderSimplex.ind with
          | r u => simpa [hc] using congrArg (·.hom (gen χ _ u)) h.symm
          | _ => simp [hc]),
        ModuleCat.hom_ext (lin_ext fun x => by simp [hc])⟩
  exact ⟨⟨w⟩, ⟨isColimitOfEval _ _ fun i => (isColimitMapCoconePushoutCoconeEquiv _ w).symm (this i).isColimit⟩⟩

lemma quasiIso_inr (hs : QuasiIso ((C χ).map s)) : QuasiIso ((C χ).map (inr s t)) := by
  refine mv_quasiIso (isPushout_map_cylinderGlue χ s t) ((quasiIso_iff_comp_right _ ((C χ).map (cylinderProjection₃ s))).1 ?_)
  rw [← Functor.map_comp]; exact hs

abbrev cone : SimplicialGSet (Γ × A) := doubleMappingCylinder (toPt U) t
abbrev unreducedSuspension (U : SimplicialGSet (Γ × A)) : SimplicialGSet (Γ × A) := cone (toPt U)

def coneδ (i : ℕ) : ((C χ).obj (cone t)).homology (i + 1) ⟶ ((C χ).obj U).homology i := mvδ (isPushout_map_cylinderGlue χ (toPt U) t) i

abbrev coneToSuspension (a : U ⟶ U₁) : cone t ⟶ unreducedSuspension U₁ := cylinderMap a (𝟙 _) (toPt _) (fun _ _ => rfl) fun _ _ => rfl

lemma coneδ_natural (a : U ⟶ U₁) (i : ℕ) :
    coneδ χ t i ≫ homologyMap ((C χ).map a) i = homologyMap ((C χ).map (coneToSuspension t a)) (i + 1) ≫ coneδ χ _ i := by
  let b : cone (𝟙 U) ⟶ cone (𝟙 U₁) := cylinderMap a (𝟙 _) a (fun _ _ => rfl) fun _ _ => rfl
  unfold coneδ
  refine mvδ_natural _ _ _ ((C χ).map b) ((C χ).map (toPt V')) _ ?_ ?_ ?_ ?_ i <;>
    rw [← Functor.map_comp, ← Functor.map_comp] <;> refine congrArg _ (SimplicialGSet.hom_ext fun n x => ?_)
  exacts [rfl, rfl, by cases x using DoubleCylinderSimplex.ind <;> simp [b], rfl]

variable [Nontriv χ]

lemma cone_kernel (ht : ∀ i, Function.Surjective (homologyMap ((C χ).map t) i)) : IsZero (((C χ).obj (cone t)).homology 0) ∧
    ∀ i, Function.Injective (coneδ χ t i) ∧ Function.Exact (coneδ χ t i) (homologyMap ((C χ).map t) i) :=
  mv_kernel _ (fun i => (isZero_twisted_homology_of_forall_dead χ fun _ _ => rfl).of_iso (isoOfQuasiIsoAt ((C χ).map (cylinderProjection₃ (toPt U))) i)) ht

lemma suspension_homology (U : SimplicialGSet (Γ × A)) : IsZero (((C χ).obj (unreducedSuspension U)).homology 0) ∧ ∀ i, Function.Bijective (coneδ χ (toPt U) i) :=
  have h (i) := ModuleCat.subsingleton_of_isZero (isZero_twisted_homology_of_forall_dead χ (Γ := Γ) (X := pt) (i := i) fun _ _ => rfl)
  (cone_kernel χ (toPt U) fun i _ => ⟨0, (h i).elim _ _⟩).imp id fun H i => ⟨(H i).1, fun x => ((H i).2 x).1 ((h i).elim _ _)⟩

end ArtinAllFields.GammaSpaceModel.Cell
