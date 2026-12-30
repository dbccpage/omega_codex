import Gln.ArtinConjecture.AllFields.EveryField.Operators.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.TwoFrames.LocalTrace
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.Op.Bd.Two
open Matrix Ch ArtinAllFields.Cx Lc Md
open Kron (IsTest IsDist)
open Zeta (lat)
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S S' : Set (Pl K)) (b : Bool)

def slice (f : GA K (n + n') → W) (a : GA K (n + n')) (w : supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) : W :=
  if cell X b w.1 1 ∈ lat p _ S' then f (a * part S' (cell X b w.1 1)) else 0

variable {X S b} (T : List (GA K (n + n')) → Set (supportedOnPlaces (Fin n × Fin n') (X.cellPlaces S b)) → R)

def blockLocalTrace (l : List (GA K (n + n'))) (f : GA K (n + n') → W) (a : GA K (n + n')) : W :=
  if part S' a ∈ adelicParabolic n n' X b then integ (T (l.map fun v => part S' (a⁻¹ * v))) (slice X S S' b f a) else 0

variable {S' T} {f : GA K (n + n') → W} {l l' : List (GA K (n + n'))}

theorem localTrace_left_translate {t} (m : t ∈ adelicParabolic n n' X b) (e : l'.map (part S') = l.map fun v => part S' (t * v)) (a) :
    blockLocalTrace S' T l' (fun a => f (t⁻¹ * a)) a = blockLocalTrace S' T l f (t⁻¹ * a) := by
  refine if_congr (by rw [_root_.map_mul, mul_mem_cancel_left (part_mem_adelicParabolic S' (inv_mem m))]) (congrArg₂ (fun l => integ (T l)) ?_ ?_) rfl
  · simpa only [List.map_map, Function.comp_def, _root_.mul_inv_rev, inv_inv, _root_.map_mul, mul_assoc] using congrArg (List.map (part S' a⁻¹ * ·)) e
  · ext; simp only [slice, mul_assoc]

theorem localTrace_right_invariant (inv : ∀ u ∈ cong p K _, ∀ a, f (a * part S'ᶜ u) = f a) : ∀ u ∈ cong p K _, ∀ a, blockLocalTrace S' T l f (a * part S'ᶜ u) = blockLocalTrace S' T l f a := by
  intro u m a
  have : slice X S S' b f (a * part S'ᶜ u) = slice X S S' b f a := by
    ext; rw [slice, (part_commute S'ᶜ S' disjoint_compl_left _ _).right_comm, inv u m, slice]
  simp only [blockLocalTrace, this, _root_.map_mul, map_inv, part_part, Set.inter_compl_self, part_empty, mul_one]

export ArtinAllFields.Bd.Two (smooth_alg)

theorem zdata {N : ℕ} {la : (Af K)ˣ → R} {χ} (lev : IsLev p S') (nil : IsNilpotent (p : R)) (h : IsTwFn S' χ la) :
    IsZData p S' χ (cong p K N) (cong p K N) stdTest la :=
  { ArtinAllFields.Bd.Two.zdata (N := N) (la := 1) lev nil ⟨.const _, by simp, by simp⟩ with lambda_isLocallyConstant := h.1, lambda_mul_principal := h.2, lambda_unramified := h.3 }

theorem localTrace_zetaKernel_comm {Φ} {la : (Af K)ˣ → R} {χ} (z : IsZData p S' χ (cong p K (n + n')) (cong p K _) Φ la) (d : ∀ l, IsDist .univ (T l))
    (inv : ∀ u ∈ cong p K _, ∀ a, f (a * part S'ᶜ u) = f a) (fin : ∃ F : Finset (GA K (n + n') ⧸ lat p _ S'), ∀ a : GA K _, ↑a ∉ F → f a = 0)
    (sch : ∀ a, part S' a ∈ adelicParabolic n n' X b → IsSch .univ (slice X S S' b f a)) {y g} (r : Tr.Rel S' y g) (m : g ∈ adelicParabolic n n' X b)
    (ν : (SubspaceFlagVertex K (n + n') → Set (GA K (n + n'))) → ℤ) (a) :
    blockLocalTrace S' T (l.map (g⁻¹ * ·)) (fun a => ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) Φ la f (a, y)) a =
      ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) Φ la (blockLocalTrace S' T l f) (a, y) := by
  obtain ⟨F, hF⟩ := fin
  have reps {f : GA K (n + n') → W} (h : ∀ a : GA K _, ↑a ∉ F → f a = 0) : Tr.Reps S' (cong p K _) (fun i : F => i.1.out) f :=
    ⟨fun i j e => Subtype.ext (by simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq (s := lat p _ S')).2 e),
      fun x n => ⟨⟨x, not_not.1 (mt (h x) n)⟩, (QuotientGroup.eq (s := lat p _ S')).1 (QuotientGroup.out_eq' _)⟩⟩
  have e1 (u : GA K (n + n')) := Tr.zker_mul_eq_sum_over_lattice X z (a := a) inv (reps hF) r (Tr.part_mem_off (a := u) subset_rfl)
  have e2 := Tr.zker_mul_eq_sum_over_lattice X z (a := a) (localTrace_right_invariant (T := T) (l := l) inv) (reps fun a h => by
    have : slice X S S' b f a = fun _ => 0 := funext fun w =>
      ite_eq_right_iff.2 fun _ => hF _ (by rwa [QuotientGroup.mk_mul_of_mem _ (part_mem_lat subset_rfl _)])
    rw [blockLocalTrace, this, integ_zero (d _).empty, ite_self]) r (one_mem _)
  have e3 (u j) : X.zetaLattice S' (cong p K _) j (a * part S' u, y) = X.zetaLattice S' (cong p K _) j (a, y) := by
    simp only [r.zetaLattice_eq_smul X, mix_eq, _root_.map_mul, part_part, Set.compl_inter_self, part_empty, mul_one]
  simp only [_root_.map_one, mul_one, part_part, Set.inter_self] at e1 e2
  have e4 (x) : part S' (mix S' (g * a, x)) ∈ adelicParabolic n n' X b ↔ part S' a ∈ adelicParabolic n n' X b := by
    rw [Tr.part_mix, _root_.map_mul, mul_mem_cancel_left (part_mem_adelicParabolic S' m)]
  rw [e2]
  by_cases h : part S' a ∈ adelicParabolic n n' X b
  swap; · simp only [blockLocalTrace, e4, if_neg h, smul_zero, Finset.sum_const_zero]
  have s (x) := sch _ ((e4 x).2 h)
  simp only [blockLocalTrace, e4, if_pos h]
  simp only [List.map_map, Function.comp_def, _root_.map_mul, map_inv, Tr.part_mix, _root_.mul_inv_rev, mul_assoc, ← Int.cast_smul_eq_zsmul R,
    ← integ_smul (d _) (s _)]
  rw [← integ_sum (d _) fun i _ => (s _).const_smul _, ← integ_smul (d _) (.sum fun i _ => (s _).const_smul _)]
  refine congrArg _ (funext fun w => ?_)
  simp only [slice, e1, e3]
  split_ifs <;> simp only [smul_zero, Finset.sum_const_zero]

variable (S') in
def un (y : Mat K (n + n') (n + n')) : GA K (n + n') := part S' (Classical.epsilon (Tr.Rel S' y))

theorem un_eq_part_of_rel {y : Mat K (n + n') (n + n')} {g} (r : Tr.Rel S' y g) : un S' y = part S' g :=
  part_eq_iff.2 ((Classical.epsilon_spec ⟨g, r⟩).symm.trans r)

theorem un_mem_adelicParabolic {y : Mat K (n + n') (n + n')} {g} (r : Tr.Rel S' y g) (t : y ∈ tri n n' X b) : un S' y ∈ adelicParabolic n n' X b := by
  refine val_mem_tri.1 (mem_tri.2 fun v => ?_)
  rw [un_eq_part_of_rel r, map_part]
  by_cases m : v ∈ S'
  · rw [if_pos m, ← r.map m]; exact mem_tri.1 t v
  · rw [if_neg m]; exact fun i => by simp [cast_ne]

open Sh.Face in
theorem continuous_coord {Z B : Type} [TopologicalSpace Z] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] {w : Z → Fin n × Fin n' → B} {m : Z → LeviGroup n n' B}
    (c : Continuous fun z => rad b (w z) * levi (m z)) : Continuous w ∧ Continuous m := by
  have k {w : Z → Fin n × Fin n' → B} {m : Z → LeviGroup n n' B} (c : Continuous fun z => rad b (w z) * levi (m z)) :
      (Continuous fun z => (m z).1.val) ∧ Continuous fun z => (m z).2.val :=
    ⟨((continuous_toBlockMatrix.comp c).matrix_submatrix Sum.inl Sum.inl).congr fun z => (diagonalBlocks_radical_mul_levi (b := b) (w z) (m z)).1,
      ((continuous_toBlockMatrix.comp c).matrix_submatrix Sum.inr Sum.inr).congr fun z => (diagonalBlocks_radical_mul_levi (b := b) (w z) (m z)).2⟩
  have i := k (c.inv.congr fun z => par_inv (w z) (m z))
  have cm : Continuous m := continuous_prodMk.2 ⟨Units.continuous_iff.2 ⟨(k c).1, i.1⟩, Units.continuous_iff.2 ⟨(k c).2, i.2⟩⟩
  have r : Continuous fun z => rad b (w z) := (c.mul (continuous_levi.comp cm).inv).congr fun z => mul_inv_cancel_right _ _
  have u : Continuous (radicalCoordinate (n := n) (n' := n') (B := B) b) := continuous_pi fun i =>
    .if_const _ (continuous_toBlockMatrix.matrix_elem _ _) (continuous_toBlockMatrix.matrix_elem _ _)
  exact ⟨(u.comp r).congr fun z => unrad_rad _, cm⟩

end ArtinAllFields.EF.Op.Bd.Two
