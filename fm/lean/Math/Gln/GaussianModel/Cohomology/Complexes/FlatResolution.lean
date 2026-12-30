import Gln.GaussianModel.Cohomology.Complexes.Defs
import Gln.GaussianModel.Cohomology.Classes.ModuleProduct
import Mathlib.Algebra.Homology.Refinements

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Variety HomologicalComplex ZeroObject

namespace Left
variable {A : Type*} [Category A] [Abelian A] (C : A → Prop) (K : CochainComplex A ℤ)

structure Stage (i : ℤ) where
  (P Z : A)
  z : Z ⟶ P
  e : P ⟶ K.X i
  prop : C P

variable {C K}

structure Next {i : ℤ} (s : Stage C K i) (t : Stage C K (i + 1)) (d : s.P ⟶ t.Z) : Prop where
  comm : s.e ≫ K.d _ _ = d ≫ t.z ≫ t.e
  zero : s.z ≫ d ≫ t.z = 0
  ker {T : A} (p : T ⟶ s.P) : p ≫ d ≫ t.z = 0 → ∃ q, q ≫ s.z = p
  lift {T : A} (x : T ⟶ K.X i) (y : T ⟶ t.Z) : x ≫ K.d _ _ = y ≫ t.z ≫ t.e → ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (p : _), p ≫ s.e = π ≫ x ∧ p ≫ d = π ≫ y

def seq {α : ℤ → Type*} (n : ℤ) (z : ∀ i, α i) (f : ∀ i, α (i + 1) → α i) (i : ℤ) : α i := if n < i then z i else f i (seq n z f (i + 1))
termination_by (n + 1 - i).toNat

theorem exists_resolution (h₀ : C 0) (h : ∀ M, ∃ (P : A) (u : P ⟶ M), Epi u ∧ C P) (K : CochainComplex A ℤ) (n : ℤ) [K.IsStrictlyLE n] :
    ∃ (L : CochainComplex A ℤ) (u : L ⟶ K), QuasiIso u ∧ (∀ i, C (L.X i)) ∧ ∀ i > n, IsZero (L.X i) := by
  have step i (t : Stage C K (i + 1)) : ∃ s d, Next s t d := by
    obtain ⟨P, u, _, c⟩ := h (pullback (K.d i _) (t.z ≫ t.e))
    refine ⟨⟨P, _, kernel.ι ((u ≫ pullback.snd ..) ≫ t.z), u ≫ pullback.fst .., c⟩, u ≫ pullback.snd .., by simp [pullback.condition], kernel.condition _,
      fun p w => ⟨_, kernel.lift_ι _ p w⟩, fun x y w => ?_⟩
    obtain ⟨T, π, i, p, e⟩ := surjective_up_to_refinements_of_epi u (pullback.lift x y w)
    exact ⟨T, π, i, p, by simp [← reassoc_of% e, pullback.lift_fst], by simp [← reassoc_of% e, pullback.lift_snd]⟩
  choose f step using step
  obtain ⟨s, z, d⟩ : ∃ s : ∀ i, Stage C K i, (∀ i > n, IsZero (s i).P) ∧ ∀ i, ∃ d, Next (s i) (s (i + 1)) d := by
    let o i : Stage C K i := ⟨0, 0, 0, 0, h₀⟩
    have e i (l : n < i) : seq n o f i = o i := by rw [seq, ite_eq_left l]
    refine ⟨seq n o f, fun i l => e i l ▸ isZero_zero A, fun i => ?_⟩
    by_cases l : n < i
    · rw [e i l, e _ (by omega)]
      exact ⟨0, by simp [o], by simp, fun _ _ => ⟨0, (isZero_zero A).eq_of_tgt ..⟩, fun _ _ _ =>
        ⟨_, 𝟙 _, inferInstance, 0, (K.isZero_of_isStrictlyLE n i).eq_of_tgt .., (isZero_zero A).eq_of_tgt ..⟩⟩
    · rw [seq, ite_eq_right l]; apply step
  choose d w using d
  obtain ⟨D, shape, e⟩ : ∃ D : ∀ i j, (s i).P ⟶ (s j).P, (∀ i j, i + 1 ≠ j → D i j = 0) ∧ ∀ i, D i (i + 1) = d i ≫ (s _).z :=
    ⟨fun i j => if e : i + 1 = j then e ▸ d i ≫ (s _).z else 0, by simp +contextual, by simp⟩
  let L : CochainComplex A ℤ := ⟨fun i => (s i).P, D, shape, by rintro i _ _ rfl rfl; simp [e, (w _).zero]⟩
  let u : L ⟶ K := ⟨fun i => (s i).e, by rintro i _ rfl; simp [L, e, (w i).comm]⟩
  refine ⟨L, u, ⟨fun j => ?_⟩, fun i => (s i).prop, z⟩
  obtain ⟨i, rfl⟩ : ∃ i, i + 1 = j := ⟨j - 1, by omega⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, isIso_iff_mono_and_epi, mono_homologyMap_iff_up_to_refinements u i _ (i + 1 + 1) (by simp) (by simp),
    epi_homologyMap_iff_up_to_refinements u i _ (i + 1 + 1) (by simp) (by simp)]
  dsimp only [L, u]
  refine ⟨fun T x c y b => ?_, fun T y c => ?_⟩
  · obtain ⟨x, rfl⟩ := (w _).ker x (e _ ▸ c)
    obtain ⟨T, π, o, p, -, q⟩ := (w i).lift y x (by simpa using b.symm)
    exact ⟨T, π, o, p, by rw [e, reassoc_of% q]⟩
  · obtain ⟨T, π, o, p, a, q⟩ := (w _).lift y 0 (by simpa)
    exact ⟨T, π, o, p, by simp [e, reassoc_of% q], 0, by simp [a]⟩

end Left

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R] {K L : CochainComplex (X.Rep R) ℤ} {j n : ℤ}

theorem exists_flat_cover (M : X.Rep R) : ∃ (P : X.Rep R) (u : P ⟶ M), Epi u ∧ Module.Projective X.A P := by
  suffices ∀ (F : X.G → X.Rep R) (u : ∀ g, F g ⟶ M), (∀ g, Module.Projective X.A (F g)) → (∀ g, ∀ m ∈ M.deg g, ∃ x, u g x = m) →
      ∃ (P : X.Rep R) (u : P ⟶ M), Epi u ∧ Module.Projective X.A P from
    this (fun g => X.freeOn R (M.Part g) (-g)) (fun _ => M.fromFree .id) (fun g => inferInstanceAs (Module.Projective X.A (TensorProduct k X.A (M.Part g))))
      fun g m h => ⟨(1 : X.A) ⊗ₜ ⟨m, h⟩, one_smul X.A m⟩
  intro F u _ s
  refine ⟨⟨.sum fun g => (F g).toMod, Variety.Rep.actOf (fun c => DirectSum.lmap fun g => (F g).act c) ?_ ?_ ?_, fun c => (Mod.sumMap fun g => (F g).op c).map_mem⟩,
    ⟨Mod.sumDesc fun g => (u g).mod, fun c x => ?_⟩, (epi_rep _).2 ((Mod.surjective_iff _).2 fun g m h => ?_), (inferInstance : Module.Projective X.A (DirectSum X.G fun g => F g))⟩
  iterate 3 intros; ext; simp [DirectSum.smul_apply]
  · change DirectSum.toModule X.A _ M (fun g => (u g).hom) (DirectSum.lmap (fun g => (F g).act c) x) = M.act c (DirectSum.toModule X.A _ M (fun g => (u g).hom) x)
    exact DirectSum.induction_on x (by simp) (fun g x => by rw [← DirectSum.lof_eq_of X.A]; simp) (by simp +contextual)
  · obtain ⟨x, rfl⟩ := s g m h
    exact ⟨DirectSum.lof X.A _ (fun g => F g) g x, DirectSum.toModule_lof ..⟩

structure IsFlatComplex (K : CochainComplex (X.Rep R) ℤ) : Prop where
  flat (i : ℤ) : Module.Projective X.A (K.X i)
  bdd : ∃ n, ∀ i > n, IsZero (K.X i)

theorem projective_add {M N P : X.Rep R} {p : P ⟶ M} {s : M ⟶ P} {p' : P ⟶ N} {s' : N ⟶ P} (e : p ≫ s + p' ≫ s' = 𝟙 _)
    (_ : Module.Projective X.A M) (_ : Module.Projective X.A N) : Module.Projective X.A P :=
  .of_split (p.hom.prod p'.hom) (s.hom.coprod s'.hom) congr(($e).hom)

theorem IsFlatComplex.cone (h : IsFlatComplex K) (h' : IsFlatComplex L) (u : K ⟶ L) : IsFlatComplex (CochainComplex.mappingCone u) :=
  have ⟨⟨m, a⟩, n, b⟩ := And.intro h.bdd h'.bdd
  ⟨fun i => projective_add (CochainComplex.mappingCone.id_X u i _ rfl) (h.flat _) (h'.flat _),
    max m n, fun i _ => (CochainComplex.mappingCone.isZero_X_iff u i).2 ⟨a _ (by omega), b _ (by omega)⟩⟩

theorem projective_free (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] (g : X.G) : Module.Projective X.A (X.freeOn R V g) :=
  inferInstanceAs (Module.Projective X.A (TensorProduct k X.A V))

theorem IsFlatComplex.single {M : X.Rep R} (h : Module.Projective X.A M) (n : ℤ) : IsFlatComplex ((single _ _ n).obj M) := by
  refine ⟨fun i => ?_, n, fun i l => isZero_single_obj_X _ _ _ _ l.ne'⟩
  obtain rfl | e := eq_or_ne i n
  · exact .of_equiv (LinearEquiv.ofBijective _ (Variety.Rep.bijective_iso (singleObjXSelf (.up ℤ) i M).symm))
  · have := isZero_rep.1 (isZero_single_obj_X (.up ℤ) _ M _ e); infer_instance

theorem exists_isFlatComplex (K : CochainComplex (X.Rep R) ℤ) (n : ℤ) [K.IsStrictlyLE n] : ∃ (L : _) (u : L ⟶ K), QuasiIso u ∧ IsFlatComplex L :=
  have := isZero_rep.1 (isZero_zero (X.Rep R))
  have ⟨L, u, q, f, z⟩ := Left.exists_resolution (C := fun M : X.Rep R => Module.Projective X.A M) inferInstance exists_flat_cover K n
  ⟨L, u, q, f, n, z⟩

variable [X.Projective] [Norm R] [Neumann R]

theorem exists_flat_model (h : ∀ j > n, ((Cx.Q X R).obj K).ExactAt j) : ∃ (L : _) (u : L ⟶ K), IsIso ((Cx.Q X R).map u) ∧ IsFlatComplex L := by
  have := Derived.isIso_truncLE (P := negligible X R) (K := K) h
  obtain ⟨L, u, _, f⟩ := exists_isFlatComplex (K.truncLE n) n
  exact ⟨L, u ≫ K.ιTruncLE n, by rw [Functor.map_comp]; infer_instance, f⟩

theorem exactAt_of_term (z : IsZero (K.X j)) : ((Cx.Q X R).obj K).ExactAt j := (negligible X R).prop_of_isZero (ExactAt.of_isZero z).isZero_homology

theorem exactAt_sigma {ι : Type} {E : ι → Cx X R} (h : ∀ i, (E i).ExactAt j) : Derived.ExactAt (∐ E) j := by
  choose K e using fun i => Derived.exists_Q (E i)
  obtain rfl := funext e
  refine .of_iso ((polar X).negligible_iff.1 ?_) (PreservesCoproduct.iso (Cx.Q X R) K)
  exact ObjectProperty.prop_of_iso _ (preservesColimitIso (homologyFunctor _ _ j ⋙ parts X R) (Discrete.functor K)).symm
    fun l => Axes.faint_colimit _ fun i => (polar X).negligible_iff.2 (h i.as) l

end GaussianCohomology.Cut
