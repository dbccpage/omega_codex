import Gln.ArtinConjecture.AllFields.GammaSpaces.AdamsTower.RigidityDegreeZero
open CategoryTheory Limits
noncomputable section
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum

variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J]

namespace AdamsTower
section
variable {X Y : Cx p I} {a : GammaLift X} {b : GammaLift Y} {k : ℕ} {f : ∀ i, X.M i → Y.M i}

lemma exists_shLift (k : ℕ) (a : GammaLift X) : ∃ a' : GammaLift (shObj k X), GSph a a' k (toSh k X) :=
  GSph.exists_target a (isMap_toSh k X) (quasiIso_toShift k X)

lemma spherical_shift_right {b'} (h : GSph b b' k (toSh k Y)) (e e' : ℤ) (s : e' = e + k := by omega) : GSph a b' e' f ↔ GSph a b e f := by
  subst s
  exact ⟨fun g => .cancel_target ((isMap_shift_right k e (e + k)).1 g.isMap) h (quasiIso_toShift k Y) g, fun g => g.comp h⟩

lemma spherical_shift_left {a'} (h : GSph a a' k (toSh k X)) (e e' : ℤ) (s : e = k + e' := by omega) : GSph a' b e' f ↔ GSph a b e f := by
  subst s
  exact ⟨fun g => h.comp g, fun g => .cancel_source h (quasiIso_toShift k X) ((isMap_shift_left k (k + e') e').2 g.isMap) g⟩

lemma free_sh (h : X.Free) (k : ℕ) : (shObj k X).Free := by
  obtain ⟨B, o, x, hd, hb⟩ := h
  refine ⟨B, o, x, fun b => ?_, hb⟩
  obtain ⟨n, hn⟩ := hd b
  exact ⟨n + k, mem_cast (M := X.M (o b)) (n := n + k - k) hn (by omega)⟩
end

variable (p) in
def RigidAt (u : I ⥤ J) (e : ℤ) : Prop :=
  ∀ ⦃T X : Cx p J⦄ ⦃S U : Cx p I⦄ (t : GammaLift T) (x : GammaLift X) (s : GammaLift S) (w : GammaLift U) (a : ∀ i, S.M i → T.M (u.obj i))
    (c : ∀ i, X.M (u.obj i) → U.M i) (f : ∀ j, T.M j → X.M j), T.Free → S.Free → GSph s (t.comap u) 0 a → GSph (x.comap u) w 0 c →
    (∀ n ≤ e, ∀ h : ∀ i, S.M i → U.M i, IsMap (𝟭 I) S U n h →
      ∃ g, IsMap (𝟭 J) T X n g ∧ Null (𝟭 I) S U n fun i y => h i y - c i (g _ (a i y))) →
    (∀ n < e, ∀ g, IsMap (𝟭 J) T X n g → Null (𝟭 I) S U n (fun i y => c i (g _ (a i y))) → Null (𝟭 J) T X n g) →
    IsMap (𝟭 J) T X e f → GSph s w e (fun i y => c i (f _ (a i y))) → GSph t x e f

lemma isMap_diff {X Y : Cx p I} (f g : X ⟶ Y) : IsMap (𝟭 I) X Y 0 fun i x => f.fn i x - g.fn i x :=
  ⟨⟨fun i => (SphericalLifts.lm f.2.1 i - SphericalLifts.lm g.2.1 i).map_add, fun i => ((SphericalLifts.isHom f.2 i).sub (SphericalLifts.isHom g.2 i)).1,
    fun φ x => (congrArg₂ (· - ·) (f.2.nat φ x) (g.2.nat φ x)).trans (map_sub _ _ _).symm⟩,
    fun i => ((SphericalLifts.isHom f.2 i).sub (SphericalLifts.isHom g.2 i)).2⟩

lemma rigidAt_zero (u : I ⥤ J) : RigidAt p u 0 := by
  intro T X S U t x s w a c f hT hS ha hc surj inj hf h
  refine rigid_zero (a := complexHomMk ha.isMap) (c := complexHomMk hc.isMap) hT hS ha hc (fun k => ⟨fun ψ => ?_, fun g g' hk e => ?_⟩) (complexHomMk hf) h
  · obtain ⟨h, rfl⟩ := complexToDerived_map_surjective hS ψ
    obtain ⟨g, hg, e⟩ := surj (-k) (by omega) h.fn ((isMap_shift_right k (-k) 0).1 h.2)
    exact ⟨complexHomMk ((isMap_shift_right k (-k) 0).2 hg), Eq.symm (complexToDerived_map_eq_of_null ((null_shift_right k (-k) 0).2 e))⟩
  · refine complexToDerived_map_eq_of_null ((null_shift_right k (-k) 0).2 (inj _ (by omega) _ ((isMap_shift_right k (-k) 0).1 (isMap_diff g g')) ?_))
    obtain ⟨σ, hσ, e⟩ := (null_shift_right k (-k) 0).1 (null_of_complexToDerived_map_eq hS e)
    exact ⟨σ, hσ, fun i y => ((SphericalLifts.lm hc.isMap.1 i).map_sub _ _).trans (e i y)⟩

lemma rigidAt (u : I ⥤ J) (e : ℤ) : RigidAt p u e := by
  intro T X S U t x s w a c f hT hS ha hc surj inj hf h
  obtain ⟨k, hk | hk⟩ := e.eq_nat_or_neg
  · obtain ⟨t', ht⟩ := exists_shLift k t
    obtain ⟨s', hs⟩ := exists_shLift k s
    refine (spherical_shift_left ht e 0).1 (rigidAt_zero u t' x s' w a c f (free_sh hT k) (free_sh hS k)
      ((spherical_shift_left hs k 0).2 ((spherical_shift_right (Y := T.comap u) (k := k) (b' := t'.comap u) (ht.comap u) 0 k).2 ha)) hc
      (fun n hn h hh => ?_) (fun n hn g hg z => ?_) ((isMap_shift_left k e 0).2 hf) ((spherical_shift_left hs e 0).2 h))
    · obtain ⟨g, hg, z⟩ := surj (n + k) (by omega) h ((isMap_shift_left k (n + k) n).1 hh)
      exact ⟨g, (isMap_shift_left k (n + k) n).2 hg, (null_shift_left k (n + k) n).2 z⟩
    · exact (null_shift_left k (n + k) n).2 (inj _ (by omega) g ((isMap_shift_left k (n + k) n).1 hg) ((null_shift_left k (n + k) n).1 z))
  · obtain ⟨x', hx⟩ := exists_shLift k x
    obtain ⟨w', hw⟩ := exists_shLift k w
    refine (spherical_shift_right hx e 0).1 (rigidAt_zero u t x' s w' a c f hT hS ha
      ((spherical_shift_left (X := X.comap u) (k := k) (a' := x'.comap u) (hx.comap u) k 0).2 ((spherical_shift_right hw 0 k).2 hc))
      (fun n hn h hh => ?_) (fun n hn g hg z => ?_) ((isMap_shift_right k e 0).2 hf) ((spherical_shift_right hw e 0).2 h))
    · obtain ⟨g, hg, z⟩ := surj (n - k) (by omega) h ((isMap_shift_right k (n - k) n).1 hh)
      exact ⟨g, (isMap_shift_right k (n - k) n).2 hg, (null_shift_right k (n - k) n).2 z⟩
    · exact (null_shift_right k (n - k) n).2 (inj _ (by omega) g ((isMap_shift_right k (n - k) n).1 hg) ((null_shift_right k (n - k) n).1 z))

end AdamsTower

theorem GSph.rigid {u : I ⥤ J} {T X : Cx p J} {S U : Cx p I} {t : GammaLift T} {x : GammaLift X} {s : GammaLift S} {x' : GammaLift (X.comap u)}
    {w : GammaLift U} {a c e f} (hT : T.Free) (hS : S.Free) (ha : GSph s (t.comap u) 0 a) (hx : GSph x' (x.comap u) 0 fun _ y => y)
    (hc : GSph x' w 0 c) :
    (∀ n ≤ e, ∀ h : ∀ i, S.M i → U.M i, IsMap (𝟭 I) S U n h → ∃ g, IsMap (𝟭 J) T X n g ∧ Null (𝟭 I) S U n fun i y => h i y - c i (g _ (a i y))) →
    (∀ n < e, ∀ g, IsMap (𝟭 J) T X n g → Null (𝟭 I) S U n (fun i y => c i (g _ (a i y))) → Null (𝟭 J) T X n g) →
    IsMap (𝟭 J) T X e f → GSph s w e (fun i y => c i (f _ (a i y))) → GSph t x e f :=
  AdamsTower.rigidAt u e t x s w a c f hT hS ha (.cancel_source hx (IsDiagramQuasiIso.id _).2 hc.isMap hc)

end ArtinAllFields.GammaSpaceModel
