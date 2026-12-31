import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.ExactComplex
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.SplicedComplex
import Gln.GaussianModel.Cohomology.GenericBundles.LineBundleSum
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines
import Gln.GaussianModel.Ramanujan.Module.Scale
import Gln.GaussianModel.Ramanujan.Module.Symmetric.Defs

noncomputable section

namespace GaussianCohomology.Angles.Sheaf

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Pairing FormsAsCovers.Hall.Angles.Free Real

variable {R : Type} [Ring R] [BigLength R] {r : ℕ} {F : ℕ → GrMod (spaceDeg r) (ModuleCat.{0} R)} {d : ∀ n, F (n + 1) ⟶ F n}

variable (F d) in
structure Resolves : Prop where
  finite : ∃ N, ∀ n ≥ N, IsZero (F n)
  sq (n : ℕ) : d (n + 1) ≫ d n = 0
  exact (n i t) : Tot.map (d n) t = 0 → ∃ (m : ℕ) (s : _), Tot.map (d (n + 1)) s = (space r).x i ^ m • t

theorem tot_comp {M N P : GrMod (spaceDeg r) (ModuleCat.{0} R)} (f : M ⟶ N) (g : N ⟶ P) (t) : Tot.map g (Tot.map f t) = Tot.map (f ≫ g) t := by simp

theorem Resolves.torsion (h : Resolves F d) {n M K} (p : F (n + 1) ⟶ M) [Epi p] {f} (e : p ≫ f = d n) (z : d (n + 1) ≫ p = 0) (g : K ⟶ M) [Mono g] (c : g ≫ f = 0) :
    (space r).torsion R K := fun i => nilp_iff.2 fun t => by
  obtain ⟨s, k⟩ := Tot.map_surjective p (Tot.map g t)
  obtain ⟨m, w, l⟩ := h.exact n i s (by rw [← e, ← tot_comp, k, tot_comp, c, tot_zero])
  exact ⟨m, Tot.map_injective g (by rw [Tot.map_smul, ← k, ← Tot.map_smul, ← l, tot_comp, z, tot_zero, map_zero])⟩

theorem isTri_of_epi {S : ShortComplex (GrMod (spaceDeg r) (ModuleCat.{0} R))} (h : S.Exact) (_ : Epi S.g) {M} (p : _ ⟶ M) [Epi p] {f} (e : p ≫ f = S.f)
    (z : (space r).torsion R (kernel f)) : IsTri (((space r).of R).map f) (((space r).of R).map S.g) := by
  refine isTri_of_short _ (S := .mk f S.g (by rw [← cancel_epi p, reassoc_of% e, S.zero, comp_zero])) ⟨negligible_of_torsion z,
    ObjectProperty.prop_of_isZero _ ((ShortComplex.exact_iff_isZero_homology _).1 ((exact_iff_tot _).2 fun t k => ?_)),
    ObjectProperty.prop_of_isZero _ (isZero_cokernel_of_epi S.g)⟩
  obtain ⟨s, l⟩ := (exact_iff_tot _).1 h t k
  exact ⟨_, (tot_comp p f s).trans (e ▸ l)⟩

theorem Resolves.isTri (h : Resolves F d) (n) : IsTri (((space r).of R).map (cokernel.desc _ _ (h.sq n))) (((space r).of R).map (cokernel.π (d n))) :=
  have e := cokernel.π_desc _ _ (h.sq n)
  (isTri_of_epi (ShortComplex.exact_cokernel (d n)) (inferInstanceAs (Epi (cokernel.π (d n)))) (cokernel.π (d (n + 1))) e
    (h.torsion _ e (cokernel.condition _) _ (kernel.condition _)) :)

def Low (E : (space r).Large R) : Prop := isFin _ E ∧ ∀ b ≥ 0, ∀ j > 0, E.hl b j = 0

theorem Resolves.low (h : Resolves F d) (k : ∀ n, Low (((space r).of R).obj (F n))) (n) : Low (((space r).of R).obj (cokernel (d n))) := by
  obtain ⟨N, z⟩ := h.finite
  induction e : N - n generalizing n with
  | zero =>
    have := ((space r).of R).map_isZero ((z n (by omega)).of_epi (cokernel.π (d n)))
    exact ⟨.of_isZero this, fun _ _ _ _ => isZero_iff.1 this ..⟩
  | succ m ih =>
    have l := ih (n + 1) (by omega)
    refine ⟨(h.isTri n).isExt.fin₃ l.1 (k n).1, fun b p j q => nonpos_iff_eq_zero.1 ((cohomologyLength_le_add (h.isTri n).isExt.rot b j).trans ?_)⟩
    rw [cohomologyLength_shift₂, (k n).2 b p j q, l.2 b p _ (by omega), add_zero]

theorem low_sum {ι : Type} [Fintype ι] {α : ι → ℤ} (h : ∀ a, α a ≤ 0) (W : Val R) : Low (((space r).of R).obj (⨁ fun a => (Fr _ (α a)).obj W.obj)) := by
  let e := sumIso ((space r).of R) fun a => (Fr _ (α a)).obj W.obj
  refine ⟨(⨁ fun a => (O (space r) R (α a)).obj W).2.of_iso (sumIso (isFin _).ι _ ≪≫ e.symm), fun b p j q => ?_⟩
  rw [cohomologyLength_congr₂ e, cohomologyLength_biproduct]
  exact Finset.sum_eq_zero fun a _ => cohomologyLength_O_of_ne_zero (𝔸 := space r) W (le_add_ρ _ ((h a).trans p)) q.ne'

variable [NeZero r] {s : Scale r} (start : s.b₀ = 0)
include start

theorem Low.narrow {M} (h : Low (((space r).of R).obj M)) : (s.lines R).Between (-(π / 12)) (π / 12) ((FinPart.map (up r R)).obj ⟨_, h.1⟩) := by
  obtain ⟨C, k⟩ := exists_cohomologyLength_up_le r
  have z {c j : ℤ} (p : 0 ≤ c) (n : j ≠ 0) {a} (m : a ∈ Lines.box r c) : ((up r R).obj (((space r).of R).obj M)).hl a j = 0 := by
    refine nonpos_iff_eq_zero.1 ((k R _ c j a m).trans (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ => ?_)).le)
    exact n.lt_or_gt.elim (fun l => cohomologyLength_of_obj_eq_zero _ _ (.inl l)) (h.2 _ (by omega) j)
  have := s.le; have := two_le_pi; have := s.le_far
  exact ⟨Slicing.upper_obj.1 (s.upper_of_box (j := 0) (fun _ m _ l => z (by omega) l.ne m) (by simp; linarith)),
    s.below_of_box (j := 0) (fun _ m _ l => z start.ge l.ne' m) (by simp; linarith)⟩

theorem splices {ι : ℕ → Type} [∀ n, Fintype (ι n)] {α : ∀ n, ι n → ℤ} (neg : ∀ n a, α n a ≤ 0) (W : Val R)
    {f : ∀ n a b, (Fr (fun _ : Fin (r + 1) => (1 : ℤ)) (α (n + 1) a)).obj W.obj ⟶ (Fr _ (α n b)).obj W.obj}
    (h : Resolves (fun n => ⨁ fun a => (Fr _ (α n a)).obj W.obj) fun n => biproduct.matrix (f n)) :
    Splices ((s.lines R).Between (-(π / 12)) (π / 12)) (fun n => ⨁ fun a => (FinPart.map (up r R)).obj ((O (space r) R (α n a)).obj W))
      fun n => biproduct.matrix fun a b => (FinPart.map (up r R)).map (ObjectProperty.homMk (((space r).of R).map (f n a b))) := by
  have k (n) := low_sum (r := r) (neg n) W
  have : Splices (D := (space r).Mod R) (fun E => (s.lines R).Between (-(π / 12)) (π / 12) ((FinPart.map (up r R)).obj E)) (fun n => ⟨_, (k n).1⟩)
      fun n => ObjectProperty.homMk (((space r).of R).map (biproduct.matrix (f n))) :=
    ⟨fun n => ⟨_, (h.low k n).1⟩, fun _ => ObjectProperty.homMk _, fun _ => ObjectProperty.homMk _, fun n => FinPart.isTri_iff.2 (h.isTri n),
      fun n => ObjectProperty.hom_ext _ ((((space r).of R).map_comp ..).symm.trans (((space r).of R).congr_map (cokernel.π_desc _ _ (h.sq n))) :),
      fun n => (h.low k n).narrow start⟩
  refine ((this.of_iso (Y := fun n => ⨁ fun a => (O (space r) R (α n a)).obj W)
    (fun n => ObjectProperty.isoMk _ (sumIso ((space r).of R) _ ≪≫ (sumIso (isFin _).ι fun a => (O (space r) R (α n a)).obj W).symm))
    (f := fun n => biproduct.matrix fun a b => ObjectProperty.homMk (((space r).of R).map (f n a b))) fun n => ?_).map (FinPart.map (up r R)) fun _ => id).of_iso
      (fun n => sumIso _ _) fun n => ?_
  · refine (isFin _).ι.map_injective (.trans ?_ (map_matrix ..).symm)
    have e := ((Iso.inv_comp_eq _).2 ((Iso.eq_comp_inv _).1 ((map_matrix ((space r).of R) (f n)).trans (Category.assoc ..).symm)))
    exact (Category.assoc ..).trans (_ ≫= (reassoc_of% e) _)
  · rw [map_matrix]; simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

end GaussianCohomology.Angles.Sheaf
