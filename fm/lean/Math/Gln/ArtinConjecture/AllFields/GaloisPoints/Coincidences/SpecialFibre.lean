import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints
noncomputable section
namespace ArtinAllFields.Gal.GaloisCoincidences
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {J : Finset F.Prime} {v : F.Prime}
  {i l : Fin (n + 1)} {z : Point (Y n b S)}
  {R R' : Type} [CommRing R] [CommRing R'] {P : GPt F n R} {g : F.G}

theorem ratio_map (P : GPt F n R) (f : R →+* R') (i l g) : (P.map f).ratio i l g = f (P.ratio i l g) := (f.map_mul _ _).symm
theorem entry_map (P : GPt F n R) (f : R →+* R') (i l g) : (P.map f).entry i l g = f (P.entry i l g) := (f.map_mul _ _).symm
theorem slope_map (P : GPt F n R) (f : R →+* R') (i l w) : (P.map f).slope b i l w = f (P.slope b i l w) := by
  simp [GPt.slope, ratio_map]
theorem slope_zero (h : P.η v = 0) : P.slope b i l v = 0 := by simp [GPt.slope, h]

theorem orderMul_isUni_apply_of_not_out {s : Bool} {k : Mat n R} (hk : IsUni (!s) k) (h : ¬ Out s i l) (y) :
    triangularAlgebraMul 0 y k i l = y i l ∧ triangularAlgebraMul 0 k y i l = y i l := by
  rw [orderMul_apply, orderMul_apply, Fintype.sum_eq_single l, Fintype.sum_eq_single i]
  · simp [hk.2]
  all_goals
    intro m ne
    rw [cst_zero]
    split_ifs with c
    · rw [hk.1 _ _ (by cases s <;> simp [Out] at h ⊢ <;> omega)]; simp
    · simp

variable (P) in
structure SpecialFibreEquations : Prop where
  one : ∀ i, P.χ i 1 = 1
  mul : ∀ i g h, P.χ i (g * h) = P.χ i g * P.χ i h
  loc : ∀ v g i l, ¬ Out (up v) i l → (P.loc v g).y i l = (P.x g).y i l
  tau : ∀ w, Deep w → P.η w = 0 → ∀ i, P.χ i (tau w) = 1

theorem isZ (f : Y n b S →+* R) (h : ∀ j, f ((upt n b S).t j) = 0) : SpecialFibreEquations ((upt n b S).map f) := by
  let _ := f.toAlgebra
  have H : IsPt b S (Y n b S) ((upt n b S).map f) := (isLocPt_universalPoint n b S).toIsPt.map (.id _) le_rfl f fun _ => rfl
  have t : ((upt n b S).map f).t = 0 := funext h
  generalize (upt n b S).map f = P at *
  refine ⟨by simp [GPt.χ, H.one], fun i g h => ?_, fun v g i l o => ?_, fun w d e i => by simp [GPt.χ, H.chart w d, e, orderPolyShift]⟩
  · rw [GPt.χ, H.mul, t, groupMul_y_eq_algebraMul, orderMul_apply, Fintype.sum_eq_single i fun m ne => by rw [cst_zero, if_neg (by omega)]; simp]
    simp [GPt.χ]
  · simp only [GPt.loc, unipotentConj, groupMul_y_eq_algebraMul, t, (orderMul_isUni_apply_of_not_out (H.uni v) o _).1, (orderMul_isUni_apply_of_not_out ((H.uni v).uinv 0).1 o _).2]

theorem t_mem (j) : (upt n b S).t j ∈ I0 n b S := Ideal.subset_span (.inr ⟨j, rfl⟩)
theorem specialFibreEquations_pt (h0 : I0 n b S ≤ z.ker) : SpecialFibreEquations z.pt := isZ _ fun j => h0 (t_mem j)
theorem specialFibreEquations_map_mk : SpecialFibreEquations ((upt n b S).map (Ideal.Quotient.mk (I0 n b S))) := isZ _ fun j => Ideal.Quotient.eq_zero_iff_mem.2 (t_mem j)

namespace SpecialFibreEquations
variable (h : SpecialFibreEquations P)
include h
theorem inv (i g) : P.χ i g * P.χ i g⁻¹ = 1 := by simp [← h.mul, h.one]
theorem δ (v i g) : P.δ v i g = P.χ i g := h.loc v g i i (by simp [Out])
theorem ratio_one : P.ratio i l 1 = 1 := by simp [GPt.ratio, h.one]
theorem ratio_mul (i l g g') : P.ratio i l (g * g') = P.ratio i l g * P.ratio i l g' := by simp [GPt.ratio, h.mul]; ring
theorem ne [Nontrivial R] (i g) : P.χ i g ≠ 0 := left_ne_zero_of_mul_eq_one (h.inv i g)
theorem ratio_ne [IsDomain R] (i l g) : P.ratio i l g ≠ 0 := mul_ne_zero (h.ne _ _) (h.ne _ _)
theorem ratio_eq : P.ratio i l g = 1 ↔ P.χ i g = P.χ l g := by
  unfold GPt.ratio
  exact ⟨fun e => by linear_combination P.χ l g * e - P.χ i g * h.inv l g, fun e => e ▸ h.inv l g⟩
end SpecialFibreEquations

theorem cont_ratio (i l) : IsCont (Y n b S) ((upt n b S).ratio i l) :=
  ((isLocPt_universalPoint n b S).cont_y i i).mul (((isLocPt_universalPoint n b S).cont_y l l).comp continuous_inv)
theorem ratio_unr (h : g ∈ inertiaOff F.G S.set) : (upt n b S).ratio i l g = 1 := by
  simp [GPt.ratio, GPt.χ, (isLocPt_universalPoint n b S).unr g h, (isLocPt_universalPoint n b S).unr g⁻¹ (h.imp fun w a => ⟨a.1, w.I.inv_mem a.2⟩)]

section
open TrivSqZeroExt
variable {f : R →+* R'} {s : Set R} {d : R → R'} (hd : d ∈ Der f s)
include hd
theorem d_zero : d 0 = 0 := by simpa using hd.1 0 0
theorem d_one : d 1 = 0 := by simpa using hd.2.1 1 1
def dual : R →+* DualNumber R' where
  toFun a := inl (f a) + inr (d a)
  map_one' := by simp [d_one hd]
  map_zero' := by simp [d_zero hd]
  map_add' _ _ := by ext <;> simp [hd.1]
  map_mul' _ _ := by ext <;> simp [hd.2.1, mul_comm]
@[simp] theorem fst_dual (a) : (dual hd a).fst = f a := by simp [dual]
@[simp] theorem snd_dual (a) : (dual hd a).snd = d a := by simp [dual]
theorem dual_eq {a} : dual hd a = (algebraMap R' (DualNumber R')).comp f a ↔ d a = 0 := by
  simp [TrivSqZeroExt.ext_iff, algebraMap_eq_inl]
end

theorem root_not_out (α : Root F n) : ¬ Out (up α.v) α.i α.k := by
  unfold Root.i Root.k Out; split_ifs <;> simp [Fin.le_def]
theorem root_adj (α : Root F n) : α.i.1 + 1 = α.k.1 ∨ α.k.1 + 1 = α.i.1 := by unfold Root.i Root.k; split_ifs <;> simp
theorem root_ne (α : Root F n) : α.i ≠ α.k := by have := root_adj α; omega
theorem root_up (α : Root F n) : up α.v = decide (α.i < α.k) := by
  unfold Root.i Root.k; split_ifs with h <;> simp [Fin.le_def, h]
theorem root_le_iff {α : Root F n} (f : R →+* R') : P.rootIdeal α ≤ RingHom.ker f ↔
    (∀ g ∈ Dec α.v, (P.map f).δ α.v α.i g = (P.map f).δ α.v α.k g) ∧ ∀ g ∈ Tors α.v, ((P.map f).loc α.v g).y α.i α.k = 0 := by
  simp only [GPt.rootIdeal, Ideal.span_le, Set.union_subset_iff, Set.image_subset_iff]
  simp [Set.subset_def, sub_eq_zero]
theorem root_le_at {α : Root F n} (h : S ≤ T) : (upt n b T).rootIdeal α ≤ (z.at h).ker ↔ (upt n b S).rootIdeal α ≤ z.ker := by
  refine (root_le_iff (z.f.comp (lower n b h))).trans (.trans ?_ (root_le_iff z.f).symm)
  rw [show (upt n b T).map (z.f.comp (lower n b h)) = (upt n b S).map z.f from z.pt_at h]

variable (h0 : I0 n b S ≤ z.ker)
include h0

theorem root_χ {α : Root F n} (hα : (upt n b S).rootIdeal α ≤ z.ker) (hg : g ∈ Dec α.v) : z.pt.χ α.i g = z.pt.χ α.k g := by
  rw [← (specialFibreEquations_pt h0).δ α.v, ← (specialFibreEquations_pt h0).δ α.v]; exact ((root_le_iff z.f).1 hα).1 g hg

variable {d : (Y n b S → z.k) × (F.Prime → Mat n z.k)} (hd : d ∈ (upt n b S).fib z.f J)
include hd

theorem specialFibreEquations_map_dual : SpecialFibreEquations ((upt n b S).map (dual hd.1)) :=
  isZ _ fun j => by ext; exacts [(fst_dual ..).trans (h0 (t_mem j)), (snd_dual ..).trans (hd.1.2.2 _ ⟨j, rfl⟩)]

theorem fib_x (hv : Wild v ∨ v ∈ J) (hg : g ∈ Dec v) (o : ¬ Out (up v) i l) :
    d.1 (((upt n b S).x g).y i l) = algebraCommutator 0 (d.2 v) (z.pt.loc v g).y i l := by
  have t : z.f ∘ (upt n b S).t = 0 := funext fun j => h0 (t_mem j)
  simpa [hd.2.2.2.2 v hv g hg, t, Point.pt] using congrArg TrivSqZeroExt.snd ((specialFibreEquations_map_dual h0 hd).loc v g i l o).symm

theorem fib_χ (hv : Wild v ∨ v ∈ J) (hg : g ∈ Dec v) (i) : d.1 ((upt n b S).χ i g) = 0 := by
  rw [GPt.χ, fib_x h0 hd hv hg (by simp [Out]), algebraCommutator, Matrix.sub_apply, sub_eq_zero, orderMul_apply, orderMul_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cst_zero]
  split_ifs with c
  · rw [show m = i by omega]; ring
  · simp

theorem fib_ratio (hv : Wild v ∨ v ∈ J) (hg : g ∈ Dec v) (i l) : d.1 ((upt n b S).ratio i l g) = 0 := by
  simp [GPt.ratio, hd.1.2.1, fib_χ h0 hd hv hg, fib_χ h0 hd hv (inv_mem hg)]

theorem fib_slope (hv : v ∈ J) (dp : Deep v) (i l) : d.1 ((upt n b S).slope b i l v) = 0 := by
  have c {g} (hg : g ∈ Dec v) (i) := (dual_eq hd.1).2 (fib_χ h0 hd (.inr hv) hg i)
  have e (i) := (dual_eq hd.1).2 (hd.2.2.2.1 v hv i)
  rw [← dual_eq hd.1]
  simp only [GPt.slope, GPt.ratio, map_mul, map_sum, map_pow, map_sub, map_one, e, c (frob_mem v), c (pow_mem (frob_mem v) _),
    c (inv_mem (frob_mem v)), c (inv_mem (tau_mem dp.not_wild))]

variable {α : Root F n} (hα : (upt n b S).rootIdeal α ≤ z.ker)
include hα

theorem fib_root_x (hg : g ∈ Dec α.v) :
    d.1 (((upt n b S).x g).y α.i α.k) = (z.pt.x g).y α.i α.k * (d.2 α.v α.i α.i - d.2 α.v α.k α.k) := by
  have := root_adj α
  have H (x y : Mat n z.k) : triangularAlgebraMul 0 x y α.i α.k = x α.i α.i * y α.i α.k + x α.i α.k * y α.k α.k := by
    rw [orderMul_apply, Fintype.sum_eq_add α.i α.k (root_ne α) fun m ne => by rw [cst_zero, if_neg (by omega)]; simp]; simp
  have e : (z.pt.loc α.v g).y α.i α.i = (z.pt.loc α.v g).y α.k α.k := ((root_le_iff z.f).1 hα).1 g hg
  rw [fib_x h0 hd (.inl α.wild) hg (root_not_out α), algebraCommutator, Matrix.sub_apply, H, H, e, (specialFibreEquations_pt h0).loc _ _ _ _ (root_not_out α)]; ring

theorem fib_entry (hg : g ∈ Dec α.v) :
    d.1 ((upt n b S).entry α.i α.k g) = z.pt.entry α.i α.k g * (d.2 α.v α.i α.i - d.2 α.v α.k α.k) := by
  rw [GPt.entry, GPt.entry, hd.1.2.1, fib_χ h0 hd (.inl α.wild) (inv_mem hg), fib_root_x h0 hd hα hg, Point.pt, GPt.χ_map]; ring

theorem fib_root {a} (ha : a ∈ (upt n b S).rootIdeal α) : d.1 a = 0 := by
  have Z := specialFibreEquations_map_dual h0 hd
  suffices dual hd.1 a = 0 by simpa using congrArg TrivSqZeroExt.snd this
  refine (root_le_iff (dual hd.1)).2 ⟨fun g hg => ?_, fun g hg => ?_⟩ ha
  · rw [Z.δ, Z.δ]
    ext
    · simpa [Point.pt] using root_χ h0 hα hg
    · simp [fib_χ h0 hd (.inl α.wild) hg]
  · have := ((specialFibreEquations_pt h0).loc _ g _ _ (root_not_out α)).symm.trans (((root_le_iff z.f).1 hα).2 g hg)
    rw [Z.loc _ _ _ _ (root_not_out α)]
    ext
    · simpa [Point.pt] using this
    · simp [fib_root_x h0 hd hα hg.1, this]

end ArtinAllFields.Gal.GaloisCoincidences
