import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Defs

noncomputable section
namespace GaussianCohomology.Cx
open CategoryTheory Limits Function Filter RamanujanBound RamanujanBound.Variety Cut Set
open scoped ENNReal

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E F G : Cx X R}
  {L M N : X.Rep R} {K : CochainComplex (X.Rep R) ℤ} {b t t' : ℕ} {j n : ℤ} {a h : X.G}

theorem isoMod_of_isoOn (u : M ⟶ N) (i : X.IsoOn .univ u.hom) : (negligible X R).isoModSerre u :=
  have h := (Mod.isoOn_univ u.mod).1 i
  ⟨(negligible X R).prop_of_iso (Cut.kernelIso u).symm (negligible_of_torsion (M := .ker u) h.1),
    (negligible X R).prop_of_iso (Cut.cokernelIso u).symm (negligible_of_torsion (M := .coker u) h.2)⟩

theorem iso_of_like (e : M.Like N) : Nonempty ((of X R).obj M ≅ (of X R).obj N) :=
  have i (M : X.Rep R) := @asIso _ _ _ _ _ ((Derived.isIso_of_iff M.toH).2 (isoMod_of_isoOn _ (X.isoOn_toH M _)))
  e.map fun e => i M ≪≫ (of X R).mapIso e ≪≫ (i N).symm

theorem isExt_of_short (s : L.Short M N) : IsExt ((of X R).obj L) ((of X R).obj M) ((of X R).obj N) := by
  obtain ⟨_, _, _, u, v, ⟨i, e, s⟩, a, b, c⟩ := s
  exact (Derived.isTri_of _ ((shortExact_rep ⟨u, v, Cut.comp_eq_zero e⟩).2 ⟨i, e, s⟩)).isExt.of_iso (iso_of_like a.symm).some (iso_of_like b.symm).some
    (iso_of_like c.symm).some

theorem cohomologyDim_of_sheaf (s : M.IsSheaf) (a) (i : ℕ) : ((of X R).obj M).hl a i = .ofReal (M.dimH i a) :=
  have := s.finite i a
  (cohomologyLength_of ..).trans (moduleDim_eq_realDim ..)

theorem cohomologyDim_of_fine (f : M.Fine a) (j) : ((of X R).obj M).hl a j = if j = 0 then .ofReal (M.dimH 0 a) else 0 := by
  have := f.finite
  rw [cohomologyLength_congr (iso_of_like M.like_H).some, cohomologyLength_of_good f.good, moduleDim_eq_realDim]; rfl

theorem degrees_of (r : M.RegularFrom X.pol (b • X.pol)) : ((of X R).obj M).Degrees b {0} := fun t l j n => by
  obtain ⟨t, rfl⟩ := exists_add_of_le l
  rw [add_smul, cohomologyDim_of_fine (r t), ite_eq_right (by exact n)]

theorem exists_degrees_of (s : M.IsSheaf) : ∃ b, ((of X R).obj M).Degrees b {0} :=
  (s.eventually X.ample_pol 0).exists.imp fun _ r => degrees_of (by simpa using r)

theorem esize_of (s : M.IsSheaf) : esize ((of X R).obj M) = .ofReal (∑ n ∈ .range (X.width + 1 + 1), M.total (n • X.pol)) := by
  have p i a : 0 ≤ M.dimH i a := realModuleDim_nonneg
  have z a (j : ℤ) (l : j < 0 ∨ X.width ≤ j) : ((of X R).obj M).hl a j = 0 := by
    refine l.elim (cohomologyDim_of_eq_zero_of_neg _ _) fun l => ?_
    lift j to ℕ using by omega
    rw [cohomologyDim_of_sheaf s, M.dimH_of_width (by omega), ENNReal.ofReal_zero]
  refine (Axes.Large.esize_eq X.width fun j l n _ => (Polar.cohomologyDim_toLarge ..).trans (z _ j (by grind))).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => show 0 ≤ M.total (n • X.pol) from Finset.sum_nonneg fun _ _ => p ..]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Polar.cohomologyDim_toLarge]
  rw [tsum_eq_sum (s := (Finset.range X.width).map Nat.castEmbedding) fun j m => z _ j (by
    by_contra c; exact m (Finset.mem_map.2 ⟨j.toNat, by grind, by simp; omega⟩)), Variety.Rep.total, ENNReal.ofReal_sum_of_nonneg fun _ _ => p .., Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => cohomologyDim_of_sheaf s _ i

theorem isFin_of (s : M.IsSheaf) : isFin _ ((of X R).obj M) := (esize_of s).trans_lt ENNReal.ofReal_lt_top

variable (X) in
theorem exists_esize_of_le : ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (M : X.Rep R), M.IsSheaf →
    (esize ((of X R).obj M)).toReal ≤ C * M.size ∧ M.size ≤ (esize ((of X R).obj M)).toReal := by
  choose C p h using Variety.Rep.exists_total_le (X := X)
  refine ⟨∑ n ∈ .range (X.width + 1 + 1), C (n • X.pol), Finset.sum_nonneg fun _ _ => p _, fun R _ _ _ _ M s => ?_⟩
  have p a : 0 ≤ M.total a := Finset.sum_nonneg fun _ _ => realModuleDim_nonneg
  rw [esize_of s, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => p _), Finset.sum_mul]
  exact ⟨Finset.sum_le_sum fun _ _ => h _ R M s, Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => p _⟩

theorem like_H_of (s : M.IsSheaf) : M.Like ((H X R 0).obj ((of X R).obj M)) := by
  obtain ⟨h, g, a, r⟩ := s
  refine M.like_H.trans (.trans (Variety.Rep.like_of_ray ((toΓ X R).app (M.H 0)) a (g := g) fun n => ?_)
    (Variety.Rep.like_of_iso ((Γ X R).mapIso (iso_of_like M.like_H.symm).some ≪≫ ((CohomologyZeroIsoSections X R).app _).symm)))
  have := (r n).finite; have := (r n).projective
  exact toΓ_part (r n).good

theorem short_H (T : IsExt E F G) (d : E.Degrees b {0}) (d' : G.Degrees b {0}) : ((H X R 0).obj E).Short ((H X R 0).obj F) ((H X R 0).obj G) := by
  obtain ⟨f, g, T⟩ := T
  obtain ⟨δ, -, e⟩ := exists_δ T (i := -1) (j := 0) rfl
  obtain ⟨δ', e', -⟩ := exists_δ T (i := 0) (j := 1) rfl
  refine .of_ray ((H X R 0).map f) ((H X R 0).map g) X.ample_pol (g := b • X.pol) fun n => ?_
  rw [← add_smul]
  have := cohomologyDim_eq_zero_iff.1 (d (b + n) (by omega) 1 (by simp))
  have := cohomologyDim_eq_zero_iff.1 (d' (b + n) (by omega) (-1) (by simp))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x z => ?_, Variety.Rep.part_exact (H_exact T 0) _, fun x => (Variety.Rep.part_exact e' _ x).1 (Subsingleton.elim ..)⟩
  obtain ⟨y, rfl⟩ := (Variety.Rep.part_exact e _ x).1 z
  rw [Subsingleton.elim y 0, map_zero]

theorem iso_H (d : E.Degrees b {0}) : Nonempty (E ≅ (of X R).obj ((H X R 0).obj E)) := nonempty_iso_H fun _ => d.exactAt

theorem degrees_of_exactAt (h : ∀ j > n, E.ExactAt j) : E.Degrees b (Iic (n + X.width + 1)) :=
  fun _ _ _ l => (polar X).cohomologyLength_eq_zero_of_exactAt (fun i _ _ => h i (by grind)) _

variable (X) in
theorem exists_cohomologyLength_le_esize (a : X.G) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R) (j), E.hl a j ≤ C * esize E :=
  ((polar X).axes.exists_tsum_cohomologyLength_le a).imp fun _ h R _ _ _ _ E j => ((polar X).cohomologyDim_toLarge E a j).ge.trans ((ENNReal.le_tsum j).trans (h R _))

section
variable (V : Type) [AddCommGroup V] [Module k V] [Module R V] [IsScalarTower k R V] [Module.Finite R V] [Module.Projective R V]

theorem isSheaf_freeOn (a : X.G) : (X.freeOn R V a).IsSheaf := Variety.Rep.IsFree.isSheaf ⟨V, _, _, _, _, ‹_›, ‹_›, a, .refl _⟩

private theorem coherent : X.Coherent X.O := ⟨⊤, Module.Finite.fg_top, fun m => Subsingleton.elim 0 m ▸ zero_mem _⟩

theorem fine_freeOn {g : X.G} (h : X.O.Good (g + a)) : (X.freeOn R V a).Fine g := Variety.Rep.fine_twist.2 (Variety.Rep.fine_times V coherent h.higher)

theorem regularFrom_freeOn (l : t + gap X ≤ b) : (X.freeOn R V (-(t • X.pol))).RegularFrom X.pol (b • X.pol) := fun n => fine_freeOn V <| by
  obtain ⟨b, rfl⟩ := exists_add_of_le l
  convert (exists_gap X).choose_spec.2 (gap X + (b + n)) (Nat.le_add_right ..) using 1; module

end

variable (X) in
theorem exists_esize_freeOn_le (a : X.G) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (V : Type) [AddCommGroup V] [Module k V]
    [Module R V] [IsScalarTower k R V] [Module.Finite R V] [Module.Projective R V], esize ((of X R).obj (X.freeOn R V a)) ≤ C * moduleLength R V := by
  refine ⟨∑ n ∈ .range (X.width + 1 + 1), ∑ i ∈ .range X.width, X.O.h i (n • X.pol + a), fun R _ _ _ _ V _ _ _ _ _ _ => le_of_eq ?_⟩
  rw [esize_of (isSheaf_freeOn V a), moduleDim_eq_realDim, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' realModuleDim_nonneg]
  simp only [Nat.cast_sum, Finset.sum_mul, ← Variety.Rep.dimH_times V coherent, ← Variety.Rep.dimH_twist]; rfl

end GaussianCohomology.Cx
