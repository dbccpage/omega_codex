import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Class
import Gln.GaussianModel.Ramanujan.Module.Large.OrdinaryCohomology
import Gln.GaussianModel.Ramanujan.Sheaf.SaturatedModules

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function Filter RamanujanBound RamanujanBound.Variety Cx CochainComplex ZeroObject
open HomologicalComplex (single)
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R] {K L : CochainComplex (X.Rep R) ℤ} {M : X.Rep R} {n : ℤ} {g h : X.G}

theorem short_of_shortExact {S : ShortComplex (X.Rep R)} (h : S.ShortExact) : S.X₁.Short S.X₂ S.X₃ :=
  have ⟨i, e, s⟩ := (shortExact_rep S).1 h
  .of_exact S.f S.g i e s

theorem short_biprod (K L : CochainComplex (X.Rep R) ℤ) (n : ℤ) : (K.X n).Short ((K ⊞ L).X n) (L.X n) :=
  (short_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct (K.X n) (L.X n)).shortExact).congr (.refl _)
    (Variety.Rep.like_of_iso (HomologicalComplex.biprodXIso K L n).symm) (.refl _)

theorem short_cone (f : K ⟶ L) (n : ℤ) : (K.X (n + 1)).Short ((mappingCone f).X n) (L.X n) :=
  (short_of_shortExact (ShortComplex.Splitting.ofHasBinaryBiproduct (K.X (n + 1)) (L.X n)).shortExact).congr (.refl _)
    (Variety.Rep.like_of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod f n (n + 1) rfl).symm) (.refl _)

variable [X.Projective] [Norm R] [Neumann R]

def singleIso (M : X.Rep R) (n : ℤ) : (Q X R).obj ((single _ _ n).obj M) ≅ ((of X R).obj M)⟦-n⟧ :=
  (Q X R).mapIso (((singleFunctors (X.Rep R)).shiftIso (-n) n 0 (by simp)).app M).symm ≪≫ ((Q X R).commShiftIso (-n)).app _

theorem exists_peel (z : IsZero (K.X (n - 1))) :
    ∃ L, IsExt ((Q X R).obj L) ((Q X R).obj K) (((of X R).obj (K.X n))⟦-n⟧) ∧ IsZero (L.X n) ∧ ∀ i ≠ n, Nonempty (L.X i ≅ K.X i) := by
  let p : K ⟶ (single _ _ n).obj (K.X n) := HomologicalComplex.mkHomToSingle (𝟙 _) fun i (e : i + 1 = n) => IsZero.eq_of_src (by simpa [← e] using z) ..
  have i : IsIso (p.f n) := by rw [HomologicalComplex.mkHomToSingle_f]; infer_instance
  have o := HomologicalComplex.isZero_single_obj_X (.up ℤ) n (K.X n)
  have : Epi p := HomologicalComplex.epi_of_epi_f _ fun j => by obtain rfl | e := eq_or_ne j n; exacts [inferInstance, (o j e).epi _]
  have s : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact := ⟨ShortComplex.exact_kernel p⟩
  have s' j := s.map_of_exact (HomologicalComplex.eval _ _ j)
  exact ⟨_, (Derived.isTri_Q _ s).isExt.iso₃ (singleIso ..), (s' n).isIso_g_iff.1 i, fun j e => ⟨@asIso _ _ _ _ _ ((s' j).isIso_f_iff.2 (o j e))⟩⟩

namespace OfSheaves

private theorem spec (s : OfSheaves K) : isFin _ ((Q X R).obj K) ∧ ((Q X R).obj K).cl = ∑ᶠ n : ℤ, (-1 : ℝ) ^ n • (K.X n).cl := by
  obtain ⟨s, N, z⟩ := s
  obtain ⟨T, z⟩ : ∃ T : Finset ℤ, ∀ n ∉ T, IsZero (K.X n) := ⟨.Icc (-N) N, fun n m => z n (by grind)⟩
  rw [finsum_eq_sum_of_support_subset (s := T) _ (support_subset_iff'.2 fun n m => by rw [← cl_of (s n), cl_of_isZero ((of X R).map_isZero (z n m)), smul_zero])]
  clear * - s z
  induction T using Finset.induction_on_min generalizing K with
  | empty =>
    have z : IsZero ((Q X R).obj K) := Derived.isZero_Q_iff.2 (Serre.within_of_terms fun n => ObjectProperty.prop_of_isZero _ (z n (by simp)))
    exact ⟨.of_isZero z, cl_of_isZero z⟩
  | insert n T l ih =>
    obtain ⟨L, t, o, e⟩ := exists_peel (z (n - 1) (by grind))
    obtain ⟨f, c⟩ := ih (K := L) (fun i => (eq_or_ne i n).elim (· ▸ isSheaf_of_isZero o) fun h => (Variety.Rep.like_of_iso (e i h).some.symm).isSheaf (s i))
      fun i m => (eq_or_ne i n).elim (· ▸ o) fun h => (z i (by grind)).of_iso (e i h).some
    have f' := (isFin_shift (n := -n)).2 (isFin_of (s n))
    refine ⟨t.fin₂ f f', ?_⟩
    rw [t.cl f f', c, cl_shift, cl_of (s n), Finset.sum_insert (by grind), add_comm, ← inv_zpow', inv_neg_one]
    exact congrArg _ (Finset.sum_congr rfl fun i m => by rw [(Variety.Rep.like_of_iso (e i (l i m).ne').some).cl])

protected theorem isFin (s : OfSheaves K) : isFin _ ((Q X R).obj K) := s.spec.1

protected theorem cl (s : OfSheaves K) : ((Q X R).obj K).cl = ∑ᶠ n : ℤ, (-1 : ℝ) ^ n • (K.X n).cl := s.spec.2

theorem zero (z : IsZero K) : OfSheaves K :=
  have z n : IsZero (K.X n) := (HomologicalComplex.eval _ _ n).map_isZero z
  ⟨fun n => isSheaf_of_isZero (z n), 0, fun n _ => z n⟩

protected theorem single (s : M.IsSheaf) (n : ℤ) : OfSheaves ((single _ (.up ℤ) n).obj M) :=
  have o := HomologicalComplex.isZero_single_obj_X (.up ℤ) n M
  ⟨fun i => (eq_or_ne i n).elim (· ▸ (Variety.Rep.like_of_iso (HomologicalComplex.singleObjXSelf ..).symm).isSheaf s) fun e => isSheaf_of_isZero (o i e),
    n.natAbs, fun i _ => o i (by grind)⟩

theorem cone (s : OfSheaves K) (s' : OfSheaves L) (f : K ⟶ L) : OfSheaves (mappingCone f) :=
  have ⟨N, z⟩ := s.bounded
  have ⟨N', z'⟩ := s'.bounded
  ⟨fun n => (short_cone f n).isSheaf₂ (s.sheaf _) (s'.sheaf _), N + N' + 1, fun n _ => (mappingCone.isZero_X_iff f n).2 ⟨z _ (by grind), z' _ (by grind)⟩⟩

protected theorem biprod (s : OfSheaves K) (s' : OfSheaves L) : OfSheaves (K ⊞ L) :=
  have ⟨N, z⟩ := s.bounded
  have ⟨N', z'⟩ := s'.bounded
  ⟨fun n => (short_biprod K L n).isSheaf₂ (s.sheaf _) (s'.sheaf _), N + N', fun n _ =>
    ((biprod_isZero_iff ..).2 ⟨z n (by omega), z' n (by omega)⟩).of_iso (HomologicalComplex.biprodXIso K L n)⟩

theorem twist (s : OfSheaves K) (g : X.G) : OfSheaves (((twistF R g).mapHomologicalComplex _).obj K) :=
  ⟨fun n => (s.sheaf n).twist g, s.bounded.imp fun _ z n l => (twistF R g).map_isZero (z n l)⟩

theorem eventually (s : OfSheaves K) (hh : X.Ample h) (g : X.G) : ∀ᶠ t : ℕ in atTop, ∀ n, (K.X n).RegularFrom h (g + t • h) := by
  obtain ⟨N, z⟩ := s.bounded
  filter_upwards [(eventually_all_finset (.Icc (-N : ℤ) (N + 1))).2 fun n _ => (s.sheaf n).eventually hh g] with t r n
  obtain l | l := le_or_gt |n| N
  exacts [r n (by grind), (Variety.Rep.like_of_iso ((z (N + 1) (by grind)).iso (z n l))).regularFrom (r _ (by grind))]

theorem saturate (s : OfSheaves K) : ∃ (L : _) (u : K ⟶ L), IsIso ((Q X R).map u) ∧ OfSheaves L ∧ ∀ n, L.X n = (K.X n).H 0 := by
  let F : X.Rep R ⥤ X.Rep R := ⟨(·.H 0), (Variety.Rep.mapH · 0), fun _ => Variety.Rep.mod_injective ((Mod.functorH X 0).map_id _),
    fun _ _ => Variety.Rep.mod_injective ((Mod.functorH X 0).map_comp ..)⟩
  have : F.Additive := ⟨Variety.Rep.mod_injective (Mod.functorH X 0).map_add⟩
  let τ : 𝟭 _ ⟶ F := ⟨(·.toH), fun _ _ _ => rfl⟩
  exact ⟨(F.mapHomologicalComplex _).obj K, (τ.mapHomologicalComplex _).app K,
    (Derived.isIso_Q_iff _).2 (Serre.isoMod_of_terms fun n => isoMod_of_isoOn (K.X n).toH (X.isoOn_toH (K.X n) _)),
    ⟨fun n => (K.X n).like_H.isSheaf (s.sheaf n), s.bounded.imp fun _ z n l => F.map_isZero (z n l)⟩, fun _ => rfl⟩

variable (R) in
private def nil (x : X.A) : ObjectProperty (X.Rep R) := fun M => ∀ m : M, ∃ n : ℕ, x ^ n • m = 0

private instance (x : X.A) : (nil R x).IsSerreClass := isSerreClass_of_exact (fun _ => ⟨0, (isZero_rep.1 (isZero_zero _)).elim ..⟩) fun {S} e h h' t => by
  obtain ⟨n, w⟩ := h' (S.g t)
  obtain ⟨s, w⟩ := ((exact_rep S).1 e (x ^ n • t)).1 ((map_smul ..).trans w)
  obtain ⟨l, z⟩ := h s
  exact ⟨l + n, by rw [pow_add, mul_smul, ← w, ← map_smul, z, map_zero]⟩

attribute [local instance] HasDerivedCategory.standard in
open Serre in
private theorem koszul (s : OfSheaves K) {p : ℕ} (r : ∀ n, (K.X n).RegularFrom h (g + p • h)) (T : Finset X.A) (m : ∀ x ∈ T, x ∈ X.deg (p • h)) :
    ∃ (L : _) (u : K ⟶ L), OfSheaves L ∧ (∀ n, (L.X n).RegularFrom h g) ∧ ∀ x ∈ T, IsoMod (nil R x) u := by
  let F := (twistF R (p • h)).mapHomologicalComplex (.up ℤ)
  replace r n : ((F.obj K).X n).RegularFrom h g := Variety.Rep.regularFrom_twist.2 (r n)
  induction T using Finset.cons_induction with
  | empty =>
    obtain ⟨N, z⟩ := (s.twist (p • h)).bounded
    exact ⟨0, 0, .zero (isZero_zero _), fun n => (Variety.Rep.like_of_iso ((z (N + 1) (by grind)).iso
      ((HomologicalComplex.eval _ _ n).map_isZero (isZero_zero _)))).regularFrom (r _), by simp⟩
  | cons x T _ ih =>
    obtain ⟨hx, m⟩ := (Finset.forall_mem_cons ..).1 m
    obtain ⟨L, u, s', r', i⟩ := ih m
    let τ : 𝟭 _ ⟶ twistF R (p • h) := ⟨fun M => Variety.Rep.mul M ⟨_, x, hx⟩, fun _ _ u => Variety.Rep.hom_ext fun m => (u.hom.map_smul x m).symm⟩
    obtain ⟨η, nat, a⟩ : ∃ η : ∀ K, K ⟶ F.obj K, u ≫ η L = η K ≫ F.map u ∧ ∀ K, IsoMod (nil R x) (η K) :=
      ⟨(τ.mapHomologicalComplex _).app, (τ.mapHomologicalComplex _).naturality u, fun K => isoMod_of_terms fun n =>
        ⟨(nil R x).prop_of_iso (Cut.kernelIso (τ.app (K.X n))).symm fun m => ⟨1, by rw [pow_one]; exact Subtype.ext m.2⟩,
          (nil R x).prop_of_iso (Cut.cokernelIso (τ.app (K.X n))).symm ((Submodule.mkQ_surjective _).forall.2 fun m =>
            ⟨1, by rw [pow_one]; exact (Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩⟩)⟩⟩
    let d : L ⊞ F.obj K ⟶ F.obj L := biprod.desc (η L) (-F.map u)
    obtain ⟨v, e⟩ : ∃ v : K ⟶ mappingCocone d, v ≫ mappingCocone.fst d = biprod.lift u (η K) :=
      ⟨mappingCocone.lift d _ 0 (by simp [d, nat]), mappingCocone.lift_fst ..⟩
    obtain ⟨c, N, z⟩ := (s'.biprod (s.twist _)).cone (s'.twist _) d
    refine ⟨_, v, ⟨fun n => c (n + -1), N + 1, fun n _ => z (n + -1) (by grind)⟩, fun n t => (short_cone d (n + -1)).fine₂
      ((short_biprod ..).fine₂ (r' _ t) (r _ t)) (Variety.Rep.regularFrom_twist.2 ((r' _).add p) t), (Finset.forall_mem_cons ..).2 ⟨?_, fun y m => ?_⟩⟩
    · have := (isTri_cocone d).trW_cross (derived (nil R x)) (isTri_inl ..)
      simp only [← Functor.map_comp, trW_Q] at this
      exact .of_comp (this (by rw [biprod.inl_desc]; exact a _)) (by rw [reassoc_of% e, biprod.lift_snd]; exact a _)
    · have := (isTri_cocone d).trW_cross (derived (nil R y)) (isTri_inr ..).neg_left
      simp only [← Functor.map_neg, ← Functor.map_comp, trW_Q] at this
      exact .of_comp (this (by simpa [d] using (i y m).map (P' := nil R y) (twistF R (p • h)) fun _ => id)) (by rw [reassoc_of% e, biprod.lift_fst]; exact i y m)

theorem exists_regular (s : OfSheaves K) (hh : X.Ample h) (g : X.G) :
    ∃ (L : _) (u : K ⟶ L), IsIso ((Q X R).map u) ∧ OfSheaves L ∧ ∀ n, (L.X n).RegularFrom h g ∧ Bijective (X.toH (L.X n)) := by
  obtain ⟨p, r, gen⟩ := ((s.eventually hh g).and (hh.eventually_generated 0)).exists
  obtain ⟨T, e⟩ := X.fg_deg (p • h)
  obtain ⟨L, u, s, r, i⟩ := s.koszul r T fun x m => e.le (Submodule.subset_span m)
  rw [zero_add, generated_iff, ← e, Ideal.span, Submodule.span_span_of_tower] at gen
  have key (M : X.Rep R) (z : ∀ x ∈ T, nil R x M) : negligible X R M := negligible_of_torsion fun m =>
    mem_torsion_iff_radical.2 (gen.trans (Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 fun x l => z x l m)))
  have : IsIso ((Q X R).map u) := (Derived.isIso_Q_iff u).2 fun j => ⟨key _ fun x m => (i x m j).1, key _ fun x m => (i x m j).2⟩
  obtain ⟨N, v, _, s, e⟩ := s.saturate
  refine ⟨N, u ≫ v, by rw [Functor.map_comp]; infer_instance, s, fun n => ?_⟩
  rw [e]
  exact ⟨(L.X n).like_H.regularFrom (r n), (saturated_H _).bijective_toH_of_saturatedOn⟩

end OfSheaves
end GaussianCohomology.Cut
