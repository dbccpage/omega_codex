import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Bounded

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function Filter RamanujanBound RamanujanBound.Variety Cx CochainComplex Set
open HomologicalComplex (single)
open RamanujanBound.Variety.Rep (part_exact part_injective part_surjective)
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X : Variety k} {R : Type} [Ring R] [Algebra k R] {K : CochainComplex (X.Rep R) ℤ} {M N : X.Rep R} {j m n : ℤ} {a h : X.G} {b : ℕ}
  {V : Type} [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [Module.Projective R V]

private theorem lift_free (u : M ⟶ N) (s : Surjective (u.part a)) (x : X.freeOn R V (-a) ⟶ N) : ∃ y, y ≫ u = x := by
  let i : V →ₗ[R] (X.freeOn R V (-a)).Part a := ⟨⟨fun v => ⟨(1 : X.A) ⊗ₜ v, Mod.tmul_mem_times (M := X.O) (by simpa using X.one_mem) v⟩,
    fun _ _ => Variety.Rep.Part.ext (TensorProduct.tmul_add ..)⟩, fun _ _ => rfl⟩
  obtain ⟨l, e⟩ := Module.projective_lifting_property _ (x.part a ∘ₗ i) s
  refine ⟨M.fromFree l, Variety.Rep.hom_ext fun t => t.inductionOn (fun c v => ?_) fun _ _ p q => by simp only [map_add, p, q]⟩
  exact (u.hom.map_smul c _).trans (congr(c • ($e v).val).trans ((x.hom.map_smul ..).symm.trans (congrArg _ (TensorProduct.tmul_eq_smul_one_tmul c v).symm)))

variable [X.Projective] [Norm R] [Neumann R] {E F G : Cx X R}

private theorem toCohomology_bijective_of_fine (s : ∀ n, ∃ M : X.Rep R, M.Fine a ∧ K.X n = M.H 0) (j : ℤ) : Bijective (((toH X R j).app K).part a) := by
  have s n : (K.X n).Good a ∧ Module.Finite R ((K.X n).Part a) ∧ Module.Projective R ((K.X n).Part a) := by
    obtain ⟨M, f, e⟩ := s n; rw [e]; exact ⟨f.good, f.finite, f.projective⟩
  choose g _ _ using s
  have i := part_injective ((mono_rep (K.iCycles j)).1 inferInstance) a
  have e := part_exact ((exact_rep ⟨_, _, K.iCycles_d j _⟩).1 (ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel j _ rfl))) a
  have : Module.Finite R ((K.cycles j).Part a) := .equiv (.ofEq _ _ e.linearMap_ker_eq ≪≫ₗ (LinearEquiv.ofInjective _ i).symm)
  have := projective_of_injective _ i
  have e := (part_exact (u := K.toCycles _ j) (v := K.homologyπ j) ((exact_rep ⟨_, _, K.toCycles_comp_homologyπ _ j⟩).1
    (ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel _ j rfl))) a).linearEquivOfSurjective (part_surjective ((epi_rep _).1 inferInstance) a)
  have := Module.Finite.equiv e
  have := Module.Projective.of_equiv e
  exact toCohomology_part_bijective g

open HomologicalComplex in
private theorem exists_strict (s : Surjective (((toH X R n).app K).part a)) (φ : (Q X R).obj ((single _ _ n).obj (X.freeOn R V (-a))) ⟶ (Q X R).obj K) :
    ∃ ψ, (Q X R).map ψ = φ := by
  let e := singleObjCyclesSelfIso (.up ℤ) n (X.freeOn R V (-a))
  obtain ⟨y, w⟩ := lift_free (K.homologyπ n ≫ (toH X R n).app K) (s.comp (part_surjective ((epi_rep (K.homologyπ n)).1 inferInstance) a))
    (e.inv ≫ homologyπ _ n ≫ (toH X R n).app _ ≫ (H X R n).map φ)
  let ψ : (single _ _ n).obj _ ⟶ K := mkHomFromSingle (y ≫ K.iCycles n) (by simp)
  have c : cyclesMap ψ n = e.hom ≫ y := (cancel_mono (K.iCycles n)).1 (by simp [ψ, e, singleObjCyclesSelfIso_hom])
  refine ⟨ψ, toCohomology_comp_injective _ n _ (((toH X R n).naturality ψ).symm.trans ((cancel_epi (homologyπ _ n)).1 ?_))⟩
  rw [homologyFunctor_map, homologyπ_naturality_assoc, c, Category.assoc, w, e.hom_inv_id_assoc]

theorem bijective_H {f : E ⟶ F} {g : F ⟶ G} (T : IsTri f g) (z : G.hl a (j - 1) = 0) (z' : G.hl a j = 0) : Bijective (((H X R j).map f).part a) := by
  obtain ⟨δ, -, e⟩ := exists_δ T (sub_add_cancel j 1)
  rw [cohomologyDim_eq_zero_iff] at z z'
  refine ⟨(injective_iff_map_eq_zero _).2 fun x o => ?_, fun x => (part_exact (H_exact T j) _ x).1 (Subsingleton.elim ..)⟩
  obtain ⟨y, rfl⟩ := (part_exact e _ x).1 o
  rw [Subsingleton.elim y 0, map_zero]

namespace OfSheaves

private theorem exists_good (s : OfSheaves K) :
    ∃ (L : _) (u : K ⟶ L), IsIso ((Q X R).map u) ∧ OfSheaves L ∧ ∃ b : ℕ, ∀ t ≥ b, ∀ j, Bijective (((toH X R j).app L).part (t • X.pol)) :=
  have ⟨L, u, i, s', e⟩ := s.saturate
  ⟨L, u, i, s', eventually_atTop.1 ((s.eventually X.ample_pol 0).mono fun _ r => toCohomology_bijective_of_fine fun n => ⟨_, by simpa using (r n).fine, e n⟩)⟩

theorem opcycles (s : OfSheaves K) (h : ∀ j < n, (K.homology j).IsSheaf) : (K.opcycles n).IsSheaf := by
  obtain ⟨N, z⟩ := s.bounded
  have low (n : ℤ) (l : n < -N) : (K.opcycles n).IsSheaf := isSheaf_of_isZero (.of_epi (K.pOpcycles n) (z n (by grind)))
  induction n using Int.inductionOn' (b := -N - 1) with
  | zero | pred => exact low _ (by omega)
  | succ n _ ih =>
    let u := K.fromOpcycles n (n + 1)
    have e := (exact_rep ⟨_, _, K.homologyι_comp_fromOpcycles n (n + 1)⟩).1 (ShortComplex.exact_of_f_is_kernel _ (K.homologyIsKernel n _ (by simp)))
    have e' : Exact (K.d n (n + 1)).hom (K.pOpcycles (n + 1)).hom :=
      (exact_rep ⟨_, _, K.d_pOpcycles n (n + 1)⟩).1 (ShortComplex.exact_of_g_is_cokernel _ (K.opcyclesIsCokernel n _ (by simp)))
    rw [← K.p_fromOpcycles] at e'
    have i := (Variety.Rep.Short.of_exact (K.homologyι n) (Variety.Rep.toImage u) ((mono_rep _).1 inferInstance) (fun x => Subtype.ext_iff.trans (e x))
      (Mod.toImage_surjective u.mod)).isSheaf₃ (h n (by omega)) (ih fun j _ => h j (by omega))
    exact (Variety.Rep.Short.of_exact (Variety.Rep.fromImage u) (K.pOpcycles _) Subtype.val_injective (fun x => (e' x).trans
      (((Mod.toImage_surjective u.mod).comp ((epi_rep (K.pOpcycles n)).1 inferInstance)).exists (p := (·.1 = x))).symm) ((epi_rep _).1 inferInstance)).isSheaf₃ i (s.sheaf _)

private def Done (f : (Q X R).obj K ⟶ E) : Prop := ∃ (L : _) (u : K ⟶ L) (i : (Q X R).obj L ≅ E), (Q X R).map u ≫ i.hom = f ∧ OfSheaves L

private theorem Done.comp {L} {f : (Q X R).obj L ⟶ E} (u : K ⟶ L) : Done f → Done ((Q X R).map u ≫ f) :=
  fun ⟨_, v, i, e, s⟩ => ⟨_, u ≫ v, i, by simp [e], s⟩

private theorem done_of_good (s : OfSheaves K) {ι : F ⟶ (Q X R).obj K} {f : _ ⟶ E} (T : IsTri ι f)
    (h : ∀ L (ι : F ⟶ (Q X R).obj L) (f : _ ⟶ E), IsTri ι f → OfSheaves L → ∀ b : ℕ, (∀ t ≥ b, ∀ j, Bijective (((toH X R j).app L).part (t • X.pol))) → Done f) :
    Done f := by
  obtain ⟨L, u, _, s, b, g⟩ := s.exists_good
  simpa using (h L (ι ≫ (Q X R).map u) (inv ((Q X R).map u) ≫ f) (T.of_iso (.refl _) (asIso ((Q X R).map u)) (.refl _)) s b g).comp u

private theorem done_of_sheaf (s : OfSheaves K) {ι : F ⟶ (Q X R).obj K} {f : _ ⟶ E} (T : IsTri ι f) (fin : isFin _ F) (d : F.Degrees b {m})
    (e : E.Degrees 0 (Ioi m)) : Done f := s.done_of_good T fun K ι f T s b' g => by
  have o := s.opcycles (n := m + 1) fun j l =>
    ((Variety.Rep.like_of_ray ((H X R j).map ι) X.ample_pol (g := 0) fun t => by
      rw [zero_add]; exact bijective_H T (e t (by omega) _ (by grind)) (e t (by omega) _ (by grind))).trans
      (Variety.Rep.like_of_ray ((toH X R j).app K) X.ample_pol (g := b' • X.pol) fun t => by rw [← add_smul]; exact g _ (by omega) j).symm).isSheaf (isSheaf_H fin d j)
  have T' : IsTri ((Q X R).map (K.ιTruncLE m)) ((Q X R).map (K.πTruncGE (m + 1))) := by
    rw [← K.g_shortComplexTruncLEX₃ToTruncGE m _ rfl, Functor.map_comp]; exact (Derived.isTri_Q _ (K.shortComplexTruncLE_shortExact m)).comp_iso _
  have lo j (l : m < j) : ((Q X R).obj (K.truncLE m)).ExactAt j := (negligible X R).prop_of_isZero ((K.truncLE m).isZero_of_isLE m j l)
  obtain ⟨i, rfl⟩ := T'.desc f (Derived.perp m lo (fun _ _ => e.exactAt (by grind)) _)
  obtain ⟨G, _, t⟩ := IsTri.cocone i
  obtain ⟨_, _, t', -⟩ := T'.octahedral_cocone t T
  have : IsIso i := t.isIso_right.2 <| Derived.isZero_iff_exactAt.2 fun j => (le_or_gt j m).elim
    (fun l => .ext t.isExt.inv (Derived.exactAt_shift.2 (e.exactAt (by grind))) ((negligible X R).prop_of_isZero ((K.truncGE (m + 1)).isZero_of_isGE (m + 1) j)))
    fun l => .ext t'.isExt.rot (d.exactAt (by grind)) (Derived.exactAt_shift.2 (lo _ (by omega)))
  obtain ⟨N, z⟩ := s.bounded
  have z' j (l : j < m + 1) := (K.truncGE (m + 1)).isZero_of_isStrictlyGE (m + 1) j l
  refine ⟨_, _, asIso i, rfl, fun j => ?_, N + (m + 1).natAbs, fun j _ => ?_⟩ <;> obtain l | rfl | l := lt_trichotomy j (m + 1)
  exacts [isSheaf_of_isZero (z' j l), (Variety.Rep.like_of_iso (K.truncGEXIsoOpcycles _).symm).isSheaf o,
    (Variety.Rep.like_of_iso (K.truncGEXIso _ j l).symm).isSheaf (s.sheaf j), z' j l, by grind, (z j (by omega)).of_iso (K.truncGEXIso _ j l)]

private theorem done (l : m ≤ n) (e : E.Degrees 0 (Ioi m)) (s : OfSheaves K) {ι : F ⟶ (Q X R).obj K} {f : _ ⟶ E} (T : IsTri ι f) (fin : isFin _ F)
    (d : F.Degrees b (Icc m n)) : Done f := by
  induction n, l using Int.leInduction generalizing K F b with
  | base => exact s.done_of_sheaf T fin (d.mono le_rfl) e
  | succ n l ih =>
    refine s.done_of_good T fun K ι f T s b' g => ?_
    have o := cohomologyLength_ne_top fin ((b + gap X + b') • X.pol) (n + 1)
    obtain ⟨_, _⟩ := space_H o
    obtain ⟨G, p, t⟩ := IsTri.cone (F.fromCover o)
    obtain ⟨ψ, w⟩ := exists_strict (g _ (Nat.le_add_left ..) _).2 (((singleIso ..).hom ≫ F.fromCover o) ≫ ι)
    obtain ⟨_, v, t', -, rfl⟩ := (t.iso_comp (singleIso ..).hom).exists_octahedron T (w ▸ Derived.isTri_cone _ ψ)
    exact (ih ((OfSheaves.single (isSheaf_freeOn ..) _).cone s ψ) t' (t.isExt.fin₃ (isFin_shift.2 (isFin_of (isSheaf_freeOn ..))) fin)
      (((degrees_cone (d.mono le_rfl) (by omega) t).inter (.ext₃ t.isExt ((degrees_cover o).shift (J := {n + 1}) _) (d.mono (J := Ici m)) (L := Ici m))).mono le_rfl)).comp _

theorem exists_map (s : OfSheaves K) (f : (Q X R).obj K ⟶ E) (e : isFin _ E) (hh : X.Ample h) (g : X.G) :
    ∃ (K' : _) (u : K ⟶ K') (i : (Q X R).obj K' ≅ E), (Q X R).map u ≫ i.hom = f ∧ OfSheaves K' ∧
      ∀ n, (K'.X n).RegularFrom h g ∧ Bijective (X.toH (K'.X n)) := by
  obtain ⟨F, ι, T⟩ := IsTri.cocone f
  have fin := T.isExt.fin₁ s.isFin e
  obtain ⟨N, d⟩ := e.degrees
  obtain ⟨N', d'⟩ := fin.degrees
  obtain ⟨L, u, i, w, s⟩ := s.done (m := -N - N' - 1) (n := N') (by omega) d.mono T fin (d'.mono le_rfl)
  obtain ⟨L, v, _, r⟩ := s.exists_regular hh g
  exact ⟨L, u ≫ v, (asIso ((Q X R).map v)).symm ≪≫ i, by simpa, r⟩

end OfSheaves
end GaussianCohomology.Cut
