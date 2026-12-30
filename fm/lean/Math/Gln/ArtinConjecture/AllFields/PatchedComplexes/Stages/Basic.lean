import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Defs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.ClassFunctions
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata
import Gln.ArtinConjecture.AllFields.Chains.Index
noncomputable section
open scoped Classical
open CategoryTheory
namespace ArtinAllFields.Pat
open ArtinAllFields.Cx Ch

section
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N]
  [AddCommGroup P] [Module R P] [DifferentialGrading P] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R N) (l : IsDifferentialGraded R P)

theorem isSplit_toHom [Module.Projective R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hf : IsHom 0 f) (hg : IsHom 0 g) (inj : Function.Injective f)
    (ex : Function.Exact f g) (su : Function.Surjective g) : CyclicPatchedModules.IsSplit (h.toHom k f) (k.toHom l g) := by
  have z : h.toHom k f ≫ k.toHom l g = 0 := by rw [← h.toHom_comp k l hf hg, ex.linearMap_comp_eq_zero, IsDifferentialGraded.toHom_zero]
  refine ⟨z, fun i => ?_⟩
  have pre : ∀ {M N : Type} [AddCommGroup M] [Module R M] [DifferentialGrading M] [AddCommGroup N] [Module R N] [DifferentialGrading N] (h : IsDifferentialGraded R M) (k : IsDifferentialGraded R N)
      {f : M →ₗ[R] N}, IsHom 0 f → ∀ y, (∃ x, f x = k.val i y) → ∃ x, ((h.toHom k f).f i).hom x = y := fun h k f hf y ⟨x, e⟩ =>
    ⟨⟨h.part (-i) x, h.part_mem _ _⟩, k.val_injective ((h.val_toHom k hf _).trans ((hf.deg.map_part h k (-i) x).trans
      (by rw [e, add_zero, k.part_self (k.val_mem y)])))⟩
  let C := ShortComplex.mk ((h.toHom k f).f i) ((k.toHom l g).f i) congr(($z).f i)
  have : Module.Projective R C.X₃ := .of_split (l.val i) ((l.part (-i)).codRestrict (l.term i) (l.part_mem _))
    (LinearMap.ext fun x => Subtype.ext (l.part_self x.2))
  have e : C.ShortExact :=
    { exact := C.moduleCat_exact_iff.2 fun y e => pre h k hf y ((ex _).1 ((k.val_toHom l hg y).symm.trans (congrArg (l.val i) e)))
      mono_f := (ModuleCat.mono_iff_injective _).2 fun a b e => h.val_injective (inj
        ((h.val_toHom k hf a).symm.trans ((congrArg (k.val i) e).trans (h.val_toHom k hf b))))
      epi_g := (ModuleCat.epi_iff_surjective _).2 fun y => pre k l hg y (su _) }
  have s := e.splittingOfProjective
  exact ⟨s.r, s.s, s.f_r, s.s_g, s.id⟩

theorem subsingleton_complex_of_pos {j : ℤ} (pos : 0 < j) : Subsingleton (h.cx.X j) :=
  subsingleton_of_forall_eq 0 fun x => Subtype.ext ((h.neg (-j) (by omega)).le x.2)

theorem htpy_scalar {r : R} (H : Htpy R 0 (fun x : M => r • x) 0) : OperatorCalculus.Htpy (r • 𝟙 h.cx) 0 := h.homotopy h H (fun _ _ => rfl) fun _ _ => rfl

theorem htpy_sum_comp {ι : Type} (s : Finset ι) {z : Module.End R M} {f g : ι → Module.End R M} (hz : IsHom 0 z) (hf : ∀ i, IsHom 0 (f i))
    (hg : ∀ i, IsHom 0 (g i)) (H : Htpy R 0 z ⇑(∑ i ∈ s, f i * g i)) (c : ∀ i, Htpy R 0 ⇑(g i * f i) ⇑(f i * g i)) :
    OperatorCalculus.Htpy (h.toHom h z) (∑ i ∈ s, h.toHom h (f i) ≫ h.toHom h (g i)) := by
  refine h.homotopy h ((H.trans (.of_eq (LinearMap.sum_apply _ _))).trans (.sum fun i _ => (c i).symm)) (fun _ => h.val_toHom h hz) fun j x => ?_
  refine (map_sum (AddMonoidHom.mk' (fun a : h.cx ⟶ h.cx => h.val j ((a.f j).hom x)) fun _ _ => rfl) _ s).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact (h.val_toHom h (hg i) _).trans (congrArg (g i) (h.val_toHom h (hf i) x))

theorem htpy_comm {f g : Module.End R M} (hf : IsHom 0 f) (hg : IsHom 0 g) (H : Htpy R 0 ⇑(g * f) ⇑(f * g)) :
    OperatorCalculus.Htpy (h.toHom h f ≫ h.toHom h g) (h.toHom h g ≫ h.toHom h f) :=
  h.homotopy h H (fun _ x => (h.val_toHom h hg _).trans (congrArg g (h.val_toHom h hf x)))
    fun _ x => (h.val_toHom h hf _).trans (congrArg f (h.val_toHom h hg x))

theorem toHom_square {f : M →ₗ[R] N} {a : M →ₗ[R] M} {b : N →ₗ[R] N} (hf : IsHom 0 f) (ha : IsHom 0 a) (hb : IsHom 0 b) (e : b ∘ₗ f = f ∘ₗ a) :
    h.toHom h a ≫ h.toHom k f = h.toHom k f ≫ k.toHom k b := by rw [← h.toHom_comp h k ha hf, ← h.toHom_comp k k hf hb, e]

end

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K}
  {S T : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} {A A₀ : Set (Pos K)} {v : Pl K} {c : Ker N N K R} {la : (Af K)ˣ → R}
  (h : IsChar p S δ) (hA : X.IsSupp S A)
include h hA

theorem isMap_T (hv : v ∉ S) (k) : (X.ord S δ A R).IsMap (X.ord S δ A R) id id (heckeP v k) := X.isMap_hecke h.lev hv hA k

theorem isHom_T (hv : v ∉ S) (k) : IsHom 0 (hecke v k (X.ord S δ A R)) := (isMap_T h hA hv k).isHom X.valid_sys X.valid_sys

theorem hecke_of (hv : v ∉ S) (k s) {f} (m : f ∈ X.ps R S δ) : hecke v k (X.ord S δ A R) (Sys.of _ s f) = Sys.of _ s (heckeP v k f) := by
  rw [hecke, (isMap_T h hA hv k).map_of (s := s) m, List.map_id]

theorem heckeP_mem (hv : v ∉ S) (k) {f} (m : f ∈ X.ps R S δ) : heckeP v k f ∈ X.ps R S δ := by
  apply (isMap_T h hA hv k).sub (s := [default]) <;> first | exact m | simp

theorem ordinaryHeckeOperator_zero (hv : v ∉ S) : ordinaryHeckeOperator X S δ A v 0 = 𝟙 _ := by
  rw [ordinaryHeckeOperator, show hecke v 0 (X.ord S δ A R) = .id from Sys.hom_ext fun s _ f m => by
    rw [hecke_of h hA hv _ _ m, (heckeP_comm h.lev hv hv 0 0 m).2, LinearMap.id_apply], IsDifferentialGraded.toHom_id]

theorem ordinaryHeckeOperator_eq_zero_of_lt (hv : v ∉ S) {k} (l : N < k) : ordinaryHeckeOperator X S δ A v k = 0 := by
  rw [ordinaryHeckeOperator, show hecke v k (X.ord S δ A R) = 0 from Sys.hom_ext fun s _ f m => by
    rw [hecke_of h hA hv _ _ m, show heckeP v k f = 0 by ext; simp [heckeP, heckeT, l.not_ge]]; exact Sys.of_null (zero_mem _), IsDifferentialGraded.toHom_zero]

theorem isOrd_ord (le : S ⊆ T) (lev : IsLev p T) : X.IsOrd T (X.ord S δ A R) := Side.IsPair.mono (.sys _ _ hA) le lev.finite (by apply isLv_congruence_group)

variable (hc : X.IsKernel c)
include hc

theorem isHom_Z (le : S ⊆ T) (lev : IsLev p T) (cl : IsClassFn T la) : IsHom 0 (X.zeta T c la (X.ord S δ A R)) :=
  (Side.isStdZ lev h.nil hc cl).isHom (isOrd_ord h hA le lev)

theorem ord_comm (hv : v ∉ S) (k) (a : StName p R S S) :
    OperatorCalculus.Htpy ((ord X S δ A c).op a ≫ ordinaryHeckeOperator X S δ A v k) (ordinaryHeckeOperator X S δ A v k ≫ (ord X S δ A c).op a) := by
  obtain ⟨T, le, lev, la, cl⟩ | ⟨w, hw, j⟩ := a <;> dsimp only [StChains.op, ordinaryHeckeOperator, ordinaryZetaOperator]
  · exact htpy_comm _ (isHom_Z h hA hc le lev cl) (isHom_T h hA hv k) (Side.hecke_zeta (Side.isStdZ lev h.nil hc cl) h.lev le (.sys _ _ hA) hv k)
  · refine htpy_comm _ (isHom_T h hA hw j) (isHom_T h hA hv k) (.of_eq (LinearMap.congr_fun (Sys.hom_ext fun s _ f m => ?_)))
    rw [Module.End.mul_apply, Module.End.mul_apply, hecke_of h hA hv _ _ m, hecke_of h hA hw _ _ m, hecke_of h hA hv _ _ (heckeP_mem h hA hw _ m),
      hecke_of h hA hw _ _ (heckeP_mem h hA hv _ m), (heckeP_comm h.lev hv hw k j m).1]

theorem ord_euler (le : S ⊆ T) (lev : IsLev p T) (cl : IsClassFn T la) (hv : v ∉ T) : OperatorCalculus.Htpy (ordinaryZetaOperator X S δ A (insert v T) c la)
    (∑ i ∈ Finset.range (N + 1), ordinaryZetaOperator X S δ A T c (fun x => la (x * unif v ^ i)) ≫ ordinaryHeckeOperator X S δ A v i) := by
  have k := fun i : ℕ => Zeta.RankOneMeasure.classFn_mul cl (unif v ^ i)
  have o := isOrd_ord h hA le lev
  unfold ordinaryZetaOperator ordinaryHeckeOperator
  exact htpy_sum_comp _ _ (isHom_Z h hA hc (le.trans (Set.subset_insert ..)) ⟨lev.finite.insert v, lev.wild.trans (Set.subset_insert ..)⟩
    (Zeta.RankOneMeasure.classFn_insert cl v)) (fun i => isHom_Z h hA hc le lev (k i)) (isHom_T h hA fun m => hv (le m))
    (Side.euler (Side.isStdZ lev h.nil hc cl) o hv) fun i => Side.hecke_zeta (Side.isStdZ lev h.nil hc (k i)) lev le_rfl o hv i

theorem ord_split (h₀ : X.IsSupp S A₀) (le : A₀ ⊆ A) : ∃ (C : CyclicPatchedModules.Cx R) (f : C ⟶ ordinaryComplex X S δ A) (g : ordinaryComplex X S δ A ⟶ ordinaryComplex X S δ A₀),
    CyclicPatchedModules.IsSplit f g ∧ (∀ a : StName p R S S, (ord X S δ A c).op a ≫ g = g ≫ (ord X S δ A₀ c).op a) ∧
      ∀ r : R, Htpy R 0 (fun x : (X.rel (X.ps R S δ) A₀ A).Ch => r • x) 0 → OperatorCalculus.Htpy (r • 𝟙 C) 0 := by
  obtain ⟨hf, hg, inj, ex, su⟩ := X.exact_rel (S := S) (U := cong p K N) (π := X.principalSeriesAt R S δ) le
  have : Module.Projective R (X.ord S δ A₀ R).Ch := X.valid_sys.projective fun s _ => have := (X.free_stalk h h₀ h₀ s).1; .of_free
  have M : (X.ord S δ A R).IsMap (X.ord S δ A₀ R) id id id := 
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun _ _ _ _ _ => rfl, fun _ _ _ m => m, fun _ _ _ _ z => by
      rw [List.map_id]; exact fun a m => z a fun F s => (m F s).imp_right (.imp_right (le ·))⟩
  refine ⟨_, _, _, isSplit_toHom X.valid_rel.isDifferentialGraded₂ (isDG_ordinaryChains X S δ A) (isDG_ordinaryChains X S δ A₀) hf hg inj ex su, ?_, fun _ => htpy_scalar _⟩
  rintro (⟨T, le, lev, la, cl⟩ | ⟨w, hw, j⟩) <;> dsimp only [StChains.op, ordinaryHeckeOperator, ordinaryZetaOperator]
  · have n := (Side.isStdZ lev h.nil hc cl).natural (isOrd_ord h hA le lev) (isOrd_ord h h₀ le lev) le (φ := fun f => f 1)
    rw [show (locOp S fun f : GA K N → R => f 1) = id by ext; simp [locOp]] at n
    exact toHom_square _ _ hg (isHom_Z h hA hc le lev cl) (isHom_Z h h₀ hc le lev cl) (n M M)
  · refine toHom_square _ _ hg (isHom_T h hA hw j) (isHom_T h h₀ hw j) (Sys.hom_ext fun s _ f m => ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, M.map_of m, hecke_of h hA hw _ _ m, M.map_of (s := s) (heckeP_mem h hA hw j m)]
    exact hecke_of h h₀ hw _ _ m

end ArtinAllFields.Pat
