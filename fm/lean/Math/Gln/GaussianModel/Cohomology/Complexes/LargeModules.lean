import Gln.GaussianModel.Ramanujan.Module.Large.Size
import Gln.GaussianModel.Ramanujan.Module.Large.Sums

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Filter RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large HomologicalComplex
open scoped ENNReal

section
variable {A D : Type*} [Category A] [Abelian A] [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : D ⥤ A) [F.IsHomological] {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem isIso_map_left (t : IsTri f g) (h : IsZero (F.obj (Z⟦(-1 : ℤ)⟧))) (h' : IsZero (F.obj Z)) : IsIso (F.map f) :=
  have : Mono (F.map f) := (F.map_distinguished_exact _ t.inv.choose_spec.choose_spec).mono_g (h.eq_of_src ..)
  have : Epi (F.map f) := (F.map_distinguished_exact _ t.choose_spec).epi_f (h'.eq_of_tgt ..)
  isIso_of_mono_of_epi _

theorem isIso_map_right (t : IsTri f g) (h : IsZero (F.obj X)) (h' : IsZero (F.obj (X⟦(1 : ℤ)⟧))) : IsIso (F.map g) :=
  isIso_map_left F t.rot.choose_spec (h.of_iso (F.mapIso (shiftShiftNeg X (1 : ℤ)))) h'

theorem exists_stupidTrunc (K : CochainComplex A ℤ) (n : ℤ) : ∃ (L M : CochainComplex A ℤ) (f : L ⟶ K) (g : K ⟶ M) (w : _), (ShortComplex.mk f g w).ShortExact ∧
    (∀ i < n, IsZero (L.X i) ∧ IsIso (g.f i)) ∧ ∀ i ≥ n, IsZero (M.X i) ∧ IsIso (f.f i) := by
  let e i : K.X i ⟶ K.X i := if i < n then 𝟙 _ else 0
  have z i (l : i < n) : IsZero (kernel (e i)) := have : Mono (e i) := by simp only [e, l, ite_true]; infer_instance
    isZero_kernel_of_mono _
  let L : CochainComplex A ℤ := ⟨fun i => kernel (e i), fun i j => kernel.lift _ (kernel.ι _ ≫ K.d i j) (by
    by_cases l : i < n
    · exact (z i l).eq_of_src ..
    by_cases m : j < n
    · simp [K.shape i j (by simp; omega)]
    · simp [show e j = 0 from ite_eq_right m]), fun i j h => by ext; simp [K.shape i j h], fun _ _ _ _ _ => by ext; simp⟩
  let f : L ⟶ K := ⟨fun i => kernel.ι (e i), fun _ _ _ => (kernel.lift_ι ..).symm⟩
  have : Mono f := mono_of_mono_f _ fun i => inferInstanceAs (Mono (kernel.ι (e i)))
  have s : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact := { exact := ShortComplex.exact_cokernel f }
  refine ⟨_, _, _, _, _, s, fun i l => ⟨z i l, (s.map_of_exact (eval _ _ i)).isIso_g_iff.2 (z i l)⟩, fun i l => ?_⟩
  have : IsIso (f.f i) := kernel.ι_of_zero (f := e i) (ite_eq_right l.not_gt)
  exact ⟨(s.map_of_exact (eval _ _ i)).isIso_f_iff.1 this, this⟩

end

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r}

section
variable {R : Type} [Ring R] {K L : GradedComplex 𝒜 R} {a : G}
attribute [local instance] HasDerivedCategory.standard
open DerivedCategory (Q)

theorem saturated_shift (h : 𝔸.Saturated K a) (n : ℤ) : 𝔸.Saturated (K⟦n⟧) a := by
  let τ := Functor.whiskerLeft Q (Functor.whiskerRight (𝔸.sat R).η (derivedGradedPart 𝒜 R a))
  have : IsIso (τ.app K) := 𝔸.saturated_iff.1 h
  refine 𝔸.saturated_iff.2 (show IsIso (τ.app _) from ?_)
  rw [NatTrans.app_shift]; infer_instance

theorem saturated_of_isZero (h : ∀ i, IsZero (K.X i)) : 𝔸.Saturated K a :=
  𝔸.saturated_of_loc (ObjectProperty.prop_of_isZero _ (Q.map_isZero ((IsZero.iff_id_eq_zero _).2 (hom_ext _ _ fun i => (h i).eq_of_src ..)))) a

theorem saturated_of_terms (h : ∀ i, 𝔸.Good (K.X i) a) : 𝔸.Saturated K a := by
  have iso {M N : GrMod 𝒜 (ModuleCat.{0} R)} (h : 𝔸.Good M a) (e : M ≅ N) : 𝔸.Good N a := Saturated.of_iso h (Functor.mapIso _ e)
  have zero {M : GrMod 𝒜 (ModuleCat.{0} R)} (z : IsZero M) : 𝔸.Good M a := saturated_of_isZero fun i => (single _ (.up ℤ) 0 ⋙ eval _ _ i).map_isZero z
  have split (K : GradedComplex 𝒜 R) (h : ∀ i, 𝔸.Good (K.X i) a) (n : ℤ) : ∃ (L M : GradedComplex 𝒜 R) (f : L ⟶ K) (g : K ⟶ M), IsTri (Q.map f) (Q.map g) ∧
      ∀ i, 𝔸.Good (L.X i) a ∧ 𝔸.Good (M.X i) a ∧ (i < n ∨ IsZero (K.X i) → IsZero (L.X i)) ∧ (n ≤ i ∨ IsZero (K.X i) → IsZero (M.X i)) := by
    obtain ⟨L, M, f, g, _, s, lo, hi⟩ := exists_stupidTrunc K n
    refine ⟨L, M, f, g, Serre.isTri_Q s, fun i => ?_⟩
    obtain l | l := lt_or_ge i n
    · obtain ⟨z, _⟩ := lo i l
      exact ⟨zero z, iso (h i) (asIso (g.f i)), fun _ => z, fun c => (c.resolve_left l.not_ge).of_iso (asIso (g.f i)).symm⟩
    · obtain ⟨z, _⟩ := hi i l
      exact ⟨iso (h i) (asIso (f.f i)).symm, zero z, fun c => (c.resolve_left l.not_gt).of_iso (asIso (f.f i)), fun _ => z⟩
  have bdd (d : ℕ) (n : ℤ) (K : GradedComplex 𝒜 R) (h : ∀ i, 𝔸.Good (K.X i) a) (z : ∀ i, i < n ∨ n + d ≤ i → IsZero (K.X i)) : 𝔸.Saturated K a := by
    induction d generalizing K with
    | zero => exact saturated_of_isZero fun i => z i (by omega)
    | succ d ih =>
      obtain ⟨L, M, f, g, t, c⟩ := split K h (n + d)
      refine (saturated_three t).2.1 ?_ (ih M (fun i => (c i).2.1) fun i l => (c i).2.2.2 (by grind))
      have := (L.isStrictlyGE_iff (n + d)).2 fun i l => (c i).2.2.1 (.inl l)
      have := (L.isStrictlyLE_iff (n + d)).2 fun i l => (c i).2.2.1 (.inr (z i (by omega)))
      obtain ⟨N, ⟨e⟩⟩ := L.exists_iso_single (n + d)
      exact (saturated_shift (iso (c _).1 ((eval _ _ (n + d)).mapIso e ≪≫ singleObjXSelf (.up ℤ) _ N)) (-(n + d))).of_iso
        (((CochainComplex.singleFunctors _).shiftIso (-(n + d)) (n + d) 0 (by omega)).app N ≪≫ e.symm)
  intro j
  let Φ := DerivedPartHomology 𝒜 R a j
  let Ψ := ((𝔸.sat R).F ⋙ derivedGradedPart 𝒜 R a) ⋙ DerivedCategory.homologyFunctor _ j
  let τ : Φ ⟶ Ψ := Functor.whiskerRight (𝔸.sat R).η Φ
  have e (K : GradedComplex 𝒜 R) : IsIso ((𝔸.toH R a j).app K) ↔ IsIso (τ.app (Q.obj K)) := by
    unfold Axes.toH
    exact (isIso_comp_left_iff ((PartHomologyIso 𝒜 R a j).hom.app K) _).trans
      (isIso_comp_right_iff ((Functor.whiskerLeft Q (Functor.whiskerRight (𝔸.sat R).η (DerivedPartHomology 𝒜 R a j))).app K) ((𝔸.HypercohomologyIso R a j).inv.app K))
  have van (K : GradedComplex 𝒜 R) (z : ∀ i, j - r ≤ i → i ≤ j → IsZero (K.X i)) : IsZero (Φ.obj (Q.obj K)) ∧ IsZero (Ψ.obj (Q.obj K)) :=
    ⟨(ExactAt.of_isZero (K := (Axes.part 𝒜 R a).obj K) (GrMod.isZero_iff.1 (z j (by omega) le_rfl) a)).isZero_homology.of_iso ((PartHomologyIso 𝒜 R a j).app K).symm,
      (𝔸.isZero_H_of_degrees a fun i l m => ObjectProperty.prop_of_isZero _ (ExactAt.of_isZero (z i l m)).isZero_homology).of_iso ((𝔸.HypercohomologyIso R a j).app K).symm⟩
  have van' (K : GradedComplex 𝒜 R) (n : ℤ) (z : ∀ i, j - r ≤ i → i ≤ j → IsZero (K.X (i + n))) : IsZero (Φ.obj ((Q.obj K)⟦n⟧)) ∧ IsZero (Ψ.obj ((Q.obj K)⟦n⟧)) :=
    have e := ((Q.commShiftIso n).app K).symm
    (van (K⟦n⟧) z).imp (·.of_iso (Φ.mapIso e)) (·.of_iso (Ψ.mapIso e))
  have move {X Y} (f : X ⟶ Y) (_ : IsIso (Φ.map f)) (_ : IsIso (Ψ.map f)) : IsIso (τ.app X) ↔ IsIso (τ.app Y) := by
    rw [← isIso_comp_right_iff _ (Ψ.map f), ← τ.naturality, isIso_comp_left_iff]
  obtain ⟨L, M, f, g, t, c⟩ := split K h (j - r - 2)
  obtain ⟨L', M', f', g', t', c'⟩ := split L (fun i => (c i).1) (j + 2)
  have z₁ := van M fun i _ _ => (c i).2.2.2 (.inl (by omega))
  have z₂ := van' M (-1) fun i _ _ => (c _).2.2.2 (.inl (by omega))
  have z₃ := van L' fun i _ _ => (c' i).2.2.1 (.inl (by omega))
  have z₄ := van' L' 1 fun i _ _ => (c' _).2.2.1 (.inl (by omega))
  rw [e, ← move _ (isIso_map_left Φ t z₂.1 z₁.1) (isIso_map_left Ψ t z₂.2 z₁.2), move _ (isIso_map_right Φ t' z₃.1 z₄.1) (isIso_map_right Ψ t' z₃.2 z₄.2), ← e]
  exact bdd (r + 4) (j - r - 2) M' (fun i => (c' i).2.1) (fun i l => (c' i).2.2.2 (l.symm.imp (by omega) fun l => (c i).2.2.1 (.inl l))) j

theorem isoModSerre_HP [BigLength R] (f : K ⟶ L) (h : 𝔸.Saturated K a) (h' : 𝔸.Saturated L a) (i : IsIso ((𝔸.Q R).map f)) (j : ℤ) :
    (BigLength.null R).isoModSerre ((homologyMap f j).app a) := by
  let P := (BigLength.null R).inverseImage (GrMod.eval 𝒜 _ a)
  obtain ⟨k, c⟩ := (Serre.isoMod_iff_cone (P := P) f).2 (fun j =>
    (objectLength_congr ((Serre.homologyIso (GrMod.eval 𝒜 _ a) j).app (CochainComplex.mappingCone f))).symm.trans <|
      (cohomologyLength_of_saturated₂ ((saturated_three (Serre.isTri_cone f)).2.2 h h') j).symm.trans (Large.isZero_iff.1 ((𝔸.isTri_cone f).isIso_left.1 i) a j)) j
  exact ⟨(BigLength.null R).prop_of_iso (PreservesKernel.iso (GrMod.eval 𝒜 _ a) _) k, (BigLength.null R).prop_of_iso (PreservesCokernel.iso (GrMod.eval 𝒜 _ a) _) c⟩

end

variable (𝔸)

private theorem cohomologyLength_ray_le (d : ℕ) (n : ℤ) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R) (j : ℤ) (c : ℝ≥0∞), VanishesAfterDifferences d E →
    (∀ i, |i - j| ≤ 2 * d → ∀ m < d, E.hl (m • 𝔸.h) i ≤ c) → E.hl (n • 𝔸.h) j ≤ C * c := by
  induction d generalizing n with
  | zero => exact ⟨0, fun R _ _ E j c z _ => by simp [Large.isZero_iff.1 z]⟩
  | succ d ih =>
    choose C ih using ih
    have k (n : ℤ) {R : Type} [Ring R] [BigLength R] {E K : 𝔸.Large R} {j : ℤ} {c} (t : IsExt E ((𝔸.twist R 𝔸.h).obj E) K) (z : VanishesAfterDifferences d K)
        (h : ∀ i, |i - j| ≤ 2 * (d + 1 : ℕ) → ∀ m < d + 1, E.hl (m • 𝔸.h) i ≤ c) (l) (b : |l - j| ≤ 1) : K.hl (n • 𝔸.h) l ≤ C n * (c + c) :=
      ih n R K l _ z fun i _ m _ => (cohomologyLength_le_add t.rot ..).trans <| add_le_add
        (by simpa [add_smul] using h i (by grind) (m + 1) (by omega)) (by simpa using h (i + 1) (by grind) m (by omega))
    induction n using Int.induction_on with
    | zero => exact ⟨1, fun R _ _ E j c _ h => by simpa using h j (by simp; omega) 0 (by omega)⟩
    | succ n p =>
      obtain ⟨D, p⟩ := p
      refine ⟨D + 2 * C n, fun R _ _ E j c z h => have ⟨K, t, w⟩ := z; le_trans (by simp [add_smul]) ((cohomologyLength_le_add t ((n : ℤ) • 𝔸.h) j).trans ?_)⟩
      exact (add_le_add (p R E j c z h) (k n t w h j (by simp))).trans_eq (by push_cast; ring)
    | pred n p =>
      obtain ⟨D, p⟩ := p
      refine ⟨D + 2 * C (-n - 1), fun R _ _ E j c z h => have ⟨K, t, w⟩ := z; (cohomologyLength_le_add t.inv _ j).trans ?_⟩
      rw [cohomologyLength_shift₂, cohomologyLength_twist₂, ← add_one_zsmul, sub_add_cancel]
      exact (add_le_add (k _ t w h _ (by simp)) (p R E j c z h)).trans_eq (by push_cast; ring)

private theorem cohomologyDim_le_of_nil_outside (a : G) (s : Finset (Fin (r + 1))) : ∃ (C : ℕ) (T : Finset ℤ), ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R) (j : ℤ) (c : ℝ≥0∞),
    (∀ i ∉ s, Nil (𝔸.form i) E) → (∀ i, |i - j| ≤ 2 * s.card → ∀ m ∈ T, E.hl (m • 𝔸.h) i ≤ c) → E.hl a j ≤ C * c := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, ∅, fun R _ _ E j c z _ => by simp [Large.isZero_iff.1 (isZero_of_nil (s := .range 𝔸.x) (fun i => ⟨1, Ideal.subset_span (by simp)⟩)
      (Set.forall_mem_range.2 fun i => ⟨𝔸.form i, rfl, z i (by simp)⟩))]⟩
  | insert i s out ih =>
    obtain ⟨C, T, ih⟩ := ih
    obtain ⟨n, m⟩ := 𝔸.strong (-a) i
    obtain ⟨d, v, u, e⟩ := Submodule.mem_span_set'.1 m
    choose p hp using fun k => Set.mem_iUnion.1 (u k).2
    refine ⟨C * 2 + d, T ∪ T.image (· + (n : ℤ)) ∪ .image p .univ, fun R _ _ E j c z h => ?_⟩
    rw [Finset.card_insert_of_notMem out] at h
    obtain ⟨K, g, t⟩ := IsTri.cone (E.times (𝔸.cen i ^ n) (n • 𝔸.h))
    obtain ⟨f, t'⟩ := t.inv
    rw [cohomologyLength_eq_hrank_add t', show ((C * 2 + d : ℕ) : ℝ≥0∞) * c = C * (c + c) + ∑ _ : Fin d, c by simp; ring]
    refine add_le_add ((hrank_le_src ..).trans ((cohomologyLength_shift₂ ..).trans_le (ih R K _ _ (fun l o => ?_) fun l _ m b => (cohomologyLength_le_add t.isExt.rot ..).trans ?_))) ?_
    · obtain rfl | ne := eq_or_ne l i
      · exact .cone t rfl rfl
      · have := z l (by simp [o, ne]); exact .ext t.isExt.rot this.twist this.shift
    · exact add_le_add (by simpa [add_smul] using h l (by grind) (m + n) (by simp [b])) (by simpa using h (l + 1) (by grind) m (by simp [b]))
    · obtain ⟨M, x, w⟩ := E.exists_module j
      rw [w, SubmonoidClass.coe_pow, ← e, map_sum]
      refine (imageLength_sum_le ..).trans (Finset.sum_le_sum fun k _ => ?_)
      grw [smul_eq_mul, M.act_mul _ _ (hp k) (b := p k • 𝔸.h) (by module), imageLength_comp_le_left, imageLength_le_tgt, ← x]
      exact h j (by simp; omega) _ (by simp)

theorem exists_cohomologyLength_le_near (a : G) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R) (j : ℤ) (c : ℝ≥0∞),
    (∀ i, |i - j| ≤ 4 * (r + 1) → ∀ m ≤ r, E.hl (m • 𝔸.h) i ≤ c) → E.hl a j ≤ C * c := by
  obtain ⟨C, T, h⟩ := cohomologyDim_le_of_nil_outside 𝔸 a .univ
  choose D k using cohomologyLength_ray_le 𝔸 (r + 1)
  refine ⟨C * T.sup D, fun R _ _ E j c b => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  refine h R E j _ (by simp) fun i l m t => (k m R E i c E.vanishesAfterDifferences_succ fun i' _ m _ => b i' (by simp at l; grind) m (by omega)).trans ?_
  grw [Finset.le_sup (f := D) t]

end GaussianCohomology.Cut
