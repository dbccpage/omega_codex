import Gln.ArtinConjecture.AllFields.Complexes.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaCorrespondence
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Bd.Two
open Matrix Ch ArtinAllFields.Cx Lc Md
open Kron (IsTest IsDist)
open Zeta (lat)
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S S' : Set (Pl K)) (b : Bool)

def slice (f : GA K (n + 1) → W) (a : GA K (n + 1)) (w : supportedOnPlaces (Fin n) (X.cellPlaces S b)) : W :=
  if X.cell b w.1 1 ∈ lat p _ S' then f (a * part S' (X.cell b w.1 1)) else 0

variable {X S b} (T : List (GA K (n + 1)) → Set (supportedOnPlaces (Fin n) (X.cellPlaces S b)) → R)

def twoFrameLocalTrace (l : List (GA K (n + 1))) (f : GA K (n + 1) → W) (a : GA K (n + 1)) : W :=
  if part S' a ∈ adelicParabolic₂ n X b then integ (T (l.map fun v => part S' (a⁻¹ * v))) (slice X S S' b f a) else 0

variable {S' T} {f : GA K (n + 1) → W} {l l' : List (GA K (n + 1))}

theorem localTrace_mul_left {t} (m : t ∈ adelicParabolic₂ n X b) (e : l'.map (part S') = l.map fun v => part S' (t * v)) (a) :
    twoFrameLocalTrace S' T l' (fun a => f (t⁻¹ * a)) a = twoFrameLocalTrace S' T l f (t⁻¹ * a) := by
  refine if_congr (by rw [_root_.map_mul, mul_mem_cancel_left (part_mem_adelicParabolic₂ S' (inv_mem m))]) (congrArg₂ (fun l => integ (T l)) ?_ ?_) rfl
  · simpa only [List.map_map, Function.comp_def, _root_.mul_inv_rev, inv_inv, _root_.map_mul, mul_assoc] using congrArg (List.map (part S' a⁻¹ * ·)) e
  · ext; simp only [slice, mul_assoc]

theorem localTrace_invariant_right (inv : ∀ u ∈ cong p K _, ∀ a, f (a * part S'ᶜ u) = f a) : ∀ u ∈ cong p K _, ∀ a, twoFrameLocalTrace S' T l f (a * part S'ᶜ u) = twoFrameLocalTrace S' T l f a := by
  intro u m a
  have : slice X S S' b f (a * part S'ᶜ u) = slice X S S' b f a := by
    ext; rw [slice, (part_commute S'ᶜ S' disjoint_compl_left _ _).right_comm, inv u m, slice]
  simp only [twoFrameLocalTrace, this, _root_.map_mul, map_inv, part_part, Set.inter_compl_self, part_empty, mul_one]

theorem zdata {N : ℕ} {la : (Af K)ˣ → R} (lev : IsLev p S') (nil : IsNilpotent (p : R)) (h : IsClassFn S' la) :
    IsZData p S' 1 (cong p K N) (cong p K N) stdTest la := by
  have c := (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles (k := K)).matrix (m := Fin N) (n := Fin N)
  have s : IsSch .univ (stdTest : Mat K N N → R) := by
    convert IsSch.ite (O := .univ) ⟨c, ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.matrix, Set.subset_univ _⟩ (1 : R) using 2
    exact if_congr Iff.rfl rfl rfl
  have i : ∀ u ∈ cong p K N, u.val ∈ (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).matrix := by rintro _ ⟨u, -, rfl⟩ i j; exact (u.val i j).2
  refine ⟨lev, nil, isLv_congruence_group, isLv_congruence_group, s.1, s.2, fun u a v b y => if_congr ?_ rfl rfl, h.1, by simp [h.2], h.3⟩
  show v.val * y * u.val ∈ (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).matrix ↔ y ∈ (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K).matrix
  refine ⟨fun m => ?_, fun m => mul_mem (mul_mem (i v b) m) (i u a)⟩
  simpa only [Units.mul_inv_cancel_right, Units.inv_mul_cancel_left] using mul_mem (i _ (inv_mem b)) (mul_mem m (i _ (inv_mem a)))

theorem localTrace_zetaKernel_comm₂ {Φ} {la : (Af K)ˣ → R} {χ} (z : IsZData p S' χ (cong p K (n + 1)) (cong p K _) Φ la) (d : ∀ l, IsDist .univ (T l))
    (inv : ∀ u ∈ cong p K _, ∀ a, f (a * part S'ᶜ u) = f a) (fin : ∃ F : Finset (GA K (n + 1) ⧸ lat p _ S'), ∀ a : GA K _, ↑a ∉ F → f a = 0)
    (sch : ∀ a, part S' a ∈ adelicParabolic₂ n X b → IsSch .univ (slice X S S' b f a)) {y g} (r : Tr.Rel S' y g) (m : g ∈ adelicParabolic₂ n X b)
    (ν : (SubspaceFlagVertex K (n + 1) → Set (GA K (n + 1))) → ℤ) (a) :
    twoFrameLocalTrace S' T (l.map (g⁻¹ * ·)) (fun a => ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) Φ la f (a, y)) a =
      ν (X.zetaLattice S' (cong p K _) · (a, y)) • X.zetaKernel S' (cong p K _) Φ la (twoFrameLocalTrace S' T l f) (a, y) := by
  obtain ⟨F, hF⟩ := fin
  have reps {f : GA K (n + 1) → W} (h : ∀ a : GA K _, ↑a ∉ F → f a = 0) : Tr.Reps S' (cong p K _) (fun i : F => i.1.out) f :=
    ⟨fun i j e => Subtype.ext (by simpa only [QuotientGroup.out_eq'] using (QuotientGroup.eq (s := lat p _ S')).2 e),
      fun x n => ⟨⟨x, not_not.1 (mt (h x) n)⟩, (QuotientGroup.eq (s := lat p _ S')).1 (QuotientGroup.out_eq' _)⟩⟩
  have e1 (u : GA K (n + 1)) := Tr.zker_mul_eq_sum_over_lattice X z (a := a) inv (reps hF) r (Tr.part_mem_off (a := u) subset_rfl)
  have e2 := Tr.zker_mul_eq_sum_over_lattice X z (a := a) (localTrace_invariant_right (T := T) (l := l) inv) (reps fun a h => by
    have : slice X S S' b f a = fun _ => 0 := funext fun w =>
      ite_eq_right_iff.2 fun _ => hF _ (by rwa [QuotientGroup.mk_mul_of_mem _ (part_mem_lat subset_rfl _)])
    rw [twoFrameLocalTrace, this, integ_zero (d _).empty, ite_self]) r (one_mem _)
  have e3 (u j) : X.zetaLattice S' (cong p K _) j (a * part S' u, y) = X.zetaLattice S' (cong p K _) j (a, y) := by
    simp only [r.zetaLattice_eq_smul X, mix_eq, _root_.map_mul, part_part, Set.compl_inter_self, part_empty, mul_one]
  simp only [_root_.map_one, mul_one, part_part, Set.inter_self] at e1 e2
  have e4 (x) : part S' (mix S' (g * a, x)) ∈ adelicParabolic₂ n X b ↔ part S' a ∈ adelicParabolic₂ n X b := by
    rw [Tr.part_mix, _root_.map_mul, mul_mem_cancel_left (part_mem_adelicParabolic₂ S' m)]
  rw [e2]
  by_cases h : part S' a ∈ adelicParabolic₂ n X b
  swap; · simp only [twoFrameLocalTrace, e4, if_neg h, smul_zero, Finset.sum_const_zero]
  have s (x) := sch _ ((e4 x).2 h)
  simp only [twoFrameLocalTrace, e4, if_pos h]
  simp only [List.map_map, Function.comp_def, _root_.map_mul, map_inv, Tr.part_mix, _root_.mul_inv_rev, mul_assoc, ← Int.cast_smul_eq_zsmul R,
    ← integ_smul (d _) (s _)]
  rw [← integ_sum (d _) fun i _ => (s _).const_smul _, ← integ_smul (d _) (.sum fun i _ => (s _).const_smul _)]
  refine congrArg _ (funext fun w => ?_)
  simp only [slice, e1, e3]
  split_ifs <;> simp only [smul_zero, Finset.sum_const_zero]

variable (S') in
def un (y : Mat K (n + 1) (n + 1)) : GA K (n + 1) := part S' (Classical.epsilon (Tr.Rel S' y))

theorem unitLift_eq_part {y : Mat K (n + 1) (n + 1)} {g} (r : Tr.Rel S' y g) : un S' y = part S' g :=
  part_eq_iff.2 ((Classical.epsilon_spec ⟨g, r⟩).symm.trans r)

theorem unitLift_mem_parabolic {y : Mat K (n + 1) (n + 1)} {g} (r : Tr.Rel S' y g) (t : y ∈ tri n X b) : un S' y ∈ adelicParabolic₂ n X b := by
  refine val_mem_tri.1 (mem_tri.2 fun v => ?_)
  rw [unitLift_eq_part r, map_part]
  by_cases m : v ∈ S'
  · rw [if_pos m, ← r.map m]; exact mem_tri.1 t v
  · rw [if_neg m]; exact fun i => by simp [(Fin.castSucc_ne_last i).symm]

open Blk in
theorem continuous_coord {Z B : Type} [TopologicalSpace Z] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] {w : Z → Fin n → B} {m : Z → LeviBlockGroup n B}
    (c : Continuous fun z => rad b (w z) * levi (m z)) : Continuous w ∧ Continuous m := by
  have k {w : Z → Fin n → B} {m : Z → LeviBlockGroup n B} (c : Continuous fun z => rad b (w z) * levi (m z)) :
      (Continuous fun z => (m z).1.val) ∧ Continuous fun z => (m z).2.val :=
    ⟨((continuous_blocks₂.comp c).matrix_submatrix Sum.inl Sum.inl).congr fun z => (blocks_rad_mul_levi_diagonal (b := b) (w z) (m z)).1,
      ((continuous_blocks₂.comp c).matrix_submatrix Sum.inr Sum.inr).congr fun z => (blocks_rad_mul_levi_diagonal (b := b) (w z) (m z)).2⟩
  have i := k (c.inv.congr fun z => par_inv (w z) (m z))
  have cm : Continuous m := continuous_prodMk.2 ⟨Units.continuous_iff.2 ⟨(k c).1, i.1⟩, Units.continuous_iff.2 ⟨(k c).2, i.2⟩⟩
  have r : Continuous fun z => rad b (w z) := (c.mul (continuous_levi.comp cm).inv).congr fun z => mul_inv_cancel_right _ _
  have u : Continuous (radicalCoordinates (n := n) (B := B) b) := continuous_pi fun i =>
    .if_const _ (continuous_blocks₂.matrix_elem _ _) (continuous_blocks₂.matrix_elem _ _)
  exact ⟨(u.comp r).congr fun z => unrad_rad _, cm⟩

theorem smooth_alg (h : IsNilpotent (p : R)) : IsLocallyConstant (algebraMap ℤ_[p] R) := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
  obtain ⟨n, hn⟩ := h
  filter_upwards [Metric.ball_mem_nhds x (ε := (p : ℝ) ^ (-n : ℤ)) (zpow_pos (mod_cast NeZero.pos p) _)] with y hy
  have := map_dvd (algebraMap ℤ_[p] R) (Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ n).1 (mem_ball_iff_norm.1 hy).le))
  rwa [_root_.map_pow, _root_.map_natCast, hn, zero_dvd_iff, _root_.map_sub, sub_eq_zero] at this

end ArtinAllFields.Bd.Two
