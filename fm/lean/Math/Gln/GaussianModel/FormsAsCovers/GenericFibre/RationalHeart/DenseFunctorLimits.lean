import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Rational
open CategoryTheory Limits Filter Topology RamanujanBound
open NullSerreQuotient (Q)
open scoped NNReal

variable {A B : Type*} [Category A] [Abelian A] [SemiLength A] [Category B] [Abelian B] [SemiLength B] (J : A ⥤ B) {ε : ℝ}

structure Near (ε : ℝ) : Prop where
  obj (X : B) : ∃ (Z : A) (f : J.obj Z ⟶ X), isoError f ≤ ε
  ker {Z : A} {X : B} (f : J.obj Z ⟶ X) : ∃ (Y : A) (k : Y ⟶ Z), J.map k ≫ f = 0 ∧ len Z ≤ rank k + rank f + ε

variable [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J] {J}

omit [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J] in
theorem Near.neglect (h : Near J ε) : Near (J ⋙ Q B) ε where
  obj X := by
    obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective X
    obtain ⟨Z, f, l⟩ := h.obj X
    exact ⟨Z, (Q B).map f, by rwa [isoError_map, one_mul]⟩
  ker {Z X} φ := by
    obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective X
    obtain ⟨_, f, s, _, e⟩ := NullSerreQuotient.exists_leftFraction φ
    obtain ⟨Y, k, z, l⟩ := h.ker f
    exact ⟨Y, k, by simp [← cancel_mono ((Q B).map s), e, ← Functor.map_comp, z], by rwa [← rank_comp_mono φ ((Q B).map s), e, NullSerreQuotient.rank_map]⟩

theorem Near.lift (h : Near J ε) (z) : Near (NullSerreQuotient.lift J z) ε where
  obj X := have ⟨Z, f, l⟩ := h.obj X; ⟨(Q A).obj Z, f, l⟩
  ker {Z X} f := by
    obtain ⟨Z, rfl⟩ := NullSerreQuotient.obj_surjective Z
    obtain ⟨Y, k, e, l⟩ := h.ker (Z := Z) f
    exact ⟨_, (Q A).map k, by simpa using e, by simpa using l⟩

theorem Near.isEquivalence {A B : Type*} [Category A] [Abelian A] [Length A] [Category B] [Abelian B] [Length B] {J : A ⥤ B} [J.Additive]
    [PreservesFiniteLimits J] [PreservesFiniteColimits J] [Scales J 1] (h : Near J 0) : J.IsEquivalence where
  faithful := faithful_of_scales J one_ne_zero
  essSurj := ⟨fun X => have ⟨Z, f, l⟩ := h.obj X; have := isoError_eq_zero_iff.1 (l.antisymm (isoError_nonneg f)); ⟨Z, ⟨asIso f⟩⟩⟩
  full := ⟨fun {Z Z'} f => by
    obtain ⟨Y, k, z, l⟩ := h.ker (J.map biprod.fst ≫ f - J.map biprod.snd)
    replace z : J.map (image.ι k ≫ biprod.fst) ≫ f = J.map (image.ι k ≫ biprod.snd) := by
      rw [← cancel_epi (J.map (factorThruImage k)), ← J.map_comp_assoc, ← J.map_comp, image.fac_assoc, image.fac_assoc]
      simpa [sub_eq_zero] using z
    have : Mono (image.ι k ≫ biprod.fst) := Preadditive.mono_of_cancel_zero _ fun t e => zero_of_comp_mono (image.ι k) <| biprod.hom_ext _ _
      (by simpa using e) ((faithful_of_scales J one_ne_zero).map_injective (by rw [Category.assoc, J.map_comp, ← z, ← J.map_comp_assoc, e]; simp))
    have := isIso_of_mono_of_len_le (image.ι k ≫ biprod.fst) (by
      rw [len_image]; linarith [len_biprod Z Z', rank_le_tgt (J.map biprod.fst ≫ f - J.map biprod.snd), len_obj J Z'])
    exact ⟨inv (image.ι k ≫ biprod.fst) ≫ image.ι k ≫ biprod.snd, by rw [J.map_comp, ← z, ← J.map_comp_assoc, IsIso.inv_hom_id]; simp⟩⟩

@[nolint unusedArguments] def Scaled (_ : ℝ≥0) (A : Type*) := A

section
variable (w : ℝ≥0) (J)
instance : Category (Scaled w A) := ‹Category A›
instance : Abelian (Scaled w A) := ‹Abelian A›
instance : SemiLength (Scaled w A) := ⟨fun X : A => w * len X, fun X : A => mul_nonneg w.2 (len_nonneg X), isAdditive_len.const_mul (C := A) w⟩

variable (A) in
def toScaled : A ⥤ Scaled w A := 𝟭 A

variable (A) in
def ofScaled : Scaled w A ⥤ A := 𝟭 A

instance : (toScaled A w).IsEquivalence := inferInstanceAs (𝟭 A).IsEquivalence
instance : (ofScaled A w).IsEquivalence := inferInstanceAs (𝟭 A).IsEquivalence
instance : (toScaled A w).Additive := ⟨rfl⟩
instance : (ofScaled A w).Additive := ⟨rfl⟩
instance : Scales (toScaled A w) w := ⟨fun _ => rfl⟩

theorem rank_scaled {X Y : Scaled w A} (f : X ⟶ Y) : rank f = w * rank ((ofScaled A w).map f) := rank_map (toScaled A w) ((ofScaled A w).map f)

end

variable {I : Type*} (𝒲 : Ultrafilter I) (w : I → ℝ≥0) (J)

variable (A) in
abbrev Limit := Ultra 𝒲 fun i => Scaled (w i) A

abbrev term (i : I) : (BddFamily 𝒲 fun i => Scaled (w i) A) ⥤ Scaled (w i) B := BddFamily.eval 𝒲 _ i ⋙ ofScaled A (w i) ⋙ J ⋙ toScaled B (w i)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
instance (i) : PreservesFiniteLimits (term J 𝒲 w i) := inferInstance

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits in
instance (i) : PreservesFiniteColimits (term J 𝒲 w i) := inferInstance

variable [Scales J 1]

omit [J.Additive] [PreservesFiniteLimits J] [PreservesFiniteColimits J] in
theorem len_term (i X) : len ((term J 𝒲 w i).obj X) = len (X.obj i) := congrArg ((w i : ℝ) * ·) ((len_obj J _).trans (one_mul _))

abbrev terms : (BddFamily 𝒲 fun i => Scaled (w i) A) ⥤ BddFamily 𝒲 fun i => Scaled (w i) B :=
  BddFamily.lift 𝒲 (term J 𝒲 w) fun X => X.2.imp fun _ h => h.mono fun i => (len_term J 𝒲 w i X).trans_le

instance : PreservesFiniteLimits (terms J 𝒲 w ⋙ Q _) := comp_preservesFiniteLimits ..
instance : PreservesFiniteColimits (terms J 𝒲 w ⋙ Q _) := comp_preservesFiniteColimits ..

instance : Scales (terms J 𝒲 w ⋙ Q _) 1 :=
  ⟨fun X => (tendsto_nhds_unique (((terms J 𝒲 w).obj X).tendsto_len.congr (len_term J 𝒲 w · X)) X.tendsto_len).trans (one_mul _).symm⟩

abbrev Limit.map : Limit A 𝒲 w ⥤ Limit B 𝒲 w := NullSerreQuotient.lift (terms J 𝒲 w ⋙ Q _) fun X z => isZero_of_len (by rw [len_obj (_ ⋙ _), z, mul_zero])

theorem Limit.isEquivalence (h : ∀ ε > 0, Near J ε) {ε : I → ℝ} (pos : ∀ i, 0 < ε i) (small : Tendsto (fun i => w i * ε i) 𝒲 (𝓝 0)) :
    (Limit.map J 𝒲 w).IsEquivalence := by
  refine Near.isEquivalence (Near.lift (Near.neglect ⟨fun X => ?_, fun {Z X} f => ?_⟩) _)
  · choose Z f l using fun i => (h _ (pos i)).obj ((ofScaled B (w i)).obj (X.obj i))
    replace l i : isoError ((toScaled B (w i)).map (f i)) ≤ w i * ε i := by rw [isoError_map]; exact mul_le_mul_of_nonneg_left (l i) (w i).2
    let Y : BddFamily 𝒲 fun i => Scaled (w i) A := ⟨fun i => (toScaled A (w i)).obj (Z i), _, ((X.tendsto_len.add small).eventually_le_const (lt_add_one _)).mono
      fun i => le_trans <| by
        have := (le_of_abs_le (abs_len_sub_le _)).trans (l i)
        rw [len_obj, len_obj J, one_mul] at this
        exact sub_le_iff_le_add'.1 this⟩
    let g : (terms J 𝒲 w).obj Y ⟶ X := BddFamily.homMk fun i => (toScaled B (w i)).map (f i)
    exact ⟨Y, g, by simpa only [isoError_map, one_mul] using le_of_tendsto_of_tendsto' (Ultra.tendsto_isoError g) small l⟩
  choose Y k z l using fun i => (h _ (pos i)).ker (Z := (ofScaled A (w i)).obj (Z.obj i)) ((ofScaled B (w i)).map (f.hom i))
  let j i : _ ⟶ Z.obj i := (toScaled A (w i)).map (image.ι (k i))
  let g : ⟨_, Z.2.imp fun _ h => h.mono fun i => (len_le_of_mono ((toScaled A (w i)).map (image.ι (k i)))).trans⟩ ⟶ Z := BddFamily.homMk j
  refine ⟨_, g, BddFamily.hom_ext fun i => zero_of_epi_comp (C := B) (J.map (factorThruImage (k i))) (g := J.map (image.ι (k i)) ≫ (ofScaled B (w i)).map (f.hom i))
    (by rw [← J.map_comp_assoc, image.fac, z]), le_of_tendsto_of_tendsto' Z.tendsto_len (((BddFamily.tendsto_rank g).add (BddFamily.tendsto_rank f)).add small) fun i => ?_⟩
  rw [rank_scaled, rank_scaled, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((l i).trans_eq (congrArg (· + _ + _) (rank_of_mono (image.ι (k i))).symm)) (w i).2

end FormsAsCovers.GenericFibreTheory.Rational
