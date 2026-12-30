import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.MiddleChamberDetector
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.DualClasses
import Gln.GaussianModel.ArthurParameters.BottSamelson.HodgeLatticeDeterminantDegree
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.FunctorOfPoints

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Ramified
open Matrix Cartan Chevalley Word RamanujanBound Variety
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] {C : Cartan ι} {G : Chevalley C n} {w : List C.Node} (F : G.ConeData w k)
  (b : n) (r : ℕ) {j : ℕ} {m m' : Gal k}

theorem exists_twist {X : Variety k} {T : Cut.Cone k} (ψ : Cut.Natural X T) (τ : T.B.Form) (t : X.G →+ ℤ)
    (unit : ∀ {R : Type} [CommRing R] [Algebra k R] (v : T.Near R), IsUnit (v.eval τ.val)) : ∃ φ : Cut.Natural X T, (∀ g, φ.deg g = ψ.deg g + t g • τ.deg) ∧
      ∀ {R : Type} [CommRing R] [Algebra k R] (v : T.Near R), ∃ χ, φ.val v = Variety.scale (ψ.val v) χ := by
  let power {R : Type} [CommRing R] [Algebra k R] (v : T.Near R) : AddChar X.G R := ⟨fun g => ((unit v).unit ^ t g).1, by simp, by simp [_root_.zpow_add]⟩
  have ext {R : Type} [CommRing R] [Algebra k R] {f g : X.A →ₐ[k] R} (h : ∀ s : X.Form, f s.val = g s.val) : f = g :=
    AlgHom.ext (DirectSum.Decomposition.inductionOn X.deg (by simp) (fun a => h ⟨_, a, a.2⟩) (by simp +contextual))
  refine ⟨⟨ψ.deg + (zmultiplesHom _ τ.deg).comp t, fun v => Variety.scale (ψ.val v) (power v), fun f u v e => ext fun s => ?_, fun u v χ e => ext fun s => ?_, fun v h => ?_,
    fun u v χ e => ψ.injective u v ((power v)⁻¹ * χ * power u) (ext fun s => ?_), fun v h => ψ.immersion v fun s e => ?_, ψ.dim_eq⟩, fun _ => rfl, fun _ => ⟨_, rfl⟩⟩
  · simp only [AlgHom.comp_apply, Variety.scale_apply _ _ s.mem, map_mul, power, AddChar.coe_mk]
    refine congrArg₂ _ ?_ congr($(ψ.map f u v e) _)
    rw [show (unit v).unit = Units.map f.toMonoidHom (unit u).unit from Units.ext congr($e _), ← map_zpow]; rfl
  · simp only [ψ.scale u v χ e, Variety.scale_apply _ _ s.mem, power, AddChar.coe_mk]
    rw [show (unit v).unit = χ.toMonoidHom.toHomUnits (.ofAdd τ.deg) * (unit u).unit from Units.ext (congr($e _).trans (Variety.scale_apply _ _ τ.mem)),
      mul_zpow, Units.val_mul, ← map_zpow, mul_mul_mul_comm, mul_comm (Units.val _) (χ.compAddMonoidHom _ _)]
    exact congrArg (· * _) (χ.map_add_eq_mul ..).symm
  · exact ψ.relevant v fun a m => (Coords.mem_zeros ⟨_, ψ.relevant v⟩).1 (fun a m => (Point.homog _).out.mem_iff.2 fun g => (Coords.mem_pt _ (DirectSum.decompose X.deg a g).2).2
      (((power v).val_isUnit g).mul_right_eq_zero.1 ((Variety.scale_apply _ _ (Subtype.prop _)).symm.trans (h (X.irr_homog g m))))) a m
  · have := congr(power v (-s.deg) * $e s.val)
    simp only [Variety.scale_apply _ _ s.mem, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul] at this ⊢
    exact this
  have := h s
  rw [Variety.scale_apply _ _ s.mem, ((power v).val_isUnit _).mul_right_eq_zero] at this
  exact this (mul_eq_zero_of_right _ e)

def minor (l : j ≤ w.length) (S : G.Rows w k j b) : F.model.A := ⟨_, F.pull_mem ((G.exists_model w k).choose_spec.2 j l b S)⟩

theorem wedge_eq (l : j ≤ w.length) (S) : F.wedge l S = ∏ b, minor F b l (S b) := Subtype.ext (by simp [ConeData.wedge, minor, wedge])

theorem minor_mem (l : j ≤ w.length) (S) : minor F b l S ∈ F.scaling.part (F.map.deg (plain _ _ (G.hodge w k j b)), F.q * F.ξ ((G.hodge w k j b).2 + G.excess S)) := by
  have (g : Degree ι) (p) : fine w.length F.ξ (F.deg (g + (0, p))) = (plain _ _ (F.deg g), F.q * F.ξ (g.2 + p)) :=
    Prod.ext (by simp [fine, plain, Twist.deg]) ((map_nsmul F.ξ ..).trans (nsmul_eq_mul ..))
  rw [F.map_deg, ← this, show (0, G.excess S) = ∑ i, (G.rowWt (S i) - G.rowWt i.1) from Prod.ext (by simp [Prod.fst_sum, rowWt]) rfl]
  exact (forms_comp (fine w.length F.ξ) ((G.rational_tower w F.toTwist).pull_mem_forms (G.plucker_mem_forms w k j b S)) :)

def heavy : F.model.X.G := F.lam + r • plain _ _ (G.hodge w k F.len b)

theorem smul_coneClass_eq_map_deg : F.q • heavy F b r = F.map.deg (heavy F b r) := by
  rw [heavy, smul_add, map_add, F.smul_lam, map_nsmul, smul_comm]; congr 2; refine funext fun j => ?_
  change F.q • (G.hodge w k F.len b).1 j = (if j < F.len then F.q else 1 : ℤ) * (G.hodge w k F.len b).1 j
  have := (G.hodge_eq (k := k) b F.len_le).2 j j.2
  split_ifs at this ⊢ <;> simp_all

def segre (S : (∀ b, G.Rows w k F.len b) × G.Rows w k F.len b) : F.model.A := F.wedge F.len_le S.1 * minor F b F.len_le S.2 ^ r

variable (G w k) in
def segreWeight (j) (S : (∀ b, G.Rows w k j b) × G.Rows w k j b) := (∑ b, G.hodge w k j b).2 + ∑ b, G.excess (S.1 b) + r • ((G.hodge w k j b).2 + G.excess S.2)

theorem segre_mem (S) : segre F b r S ∈ F.scaling.part (F.q • heavy F b r, F.q * F.ξ (segreWeight k G w b r _ S)) := by
  have := F.scaling.graded
  convert SetLike.mul_mem_graded (A := F.scaling.part) (F.wedge_mem F.len_le S.1) (SetLike.pow_mem_graded (A := F.scaling.part) r (minor_mem F b F.len_le S.2)) using 2
  · exact Prod.ext (by rw [smul_coneClass_eq_map_deg, heavy, map_add, map_nsmul, ← F.map_deg]; rfl) (by rw [segreWeight, map_add F.ξ, map_nsmul]; simp [-map_add]; ring)
  · rfl

theorem exists_segre (y : F.model.X.Point) : ∃ S, segre F b r S ∉ y.ideal :=
  have ⟨S, ne, _⟩ := F.exists_wedge F.len_le y
  ⟨(S, S b), y.isPrime.mul_notMem ne fun m => ne (wedge_eq F .. ▸ Ideal.prod_mem _ (Finset.mem_univ b) (y.isPrime.mem_of_pow_mem _ m))⟩

variable (G w k) in
def segreWeightSup (j : ℕ) (ξ : (ι → ℤ) × ℤ →+ ℤ) : ℕ := Finset.univ.sup fun S => (ξ (segreWeight k G w b r j S)).natAbs

@[instance_reducible] def cone : Cut.Cone k :=
  { F.cone with
    lam := F.q • heavy F b r
    spread := segreWeightSup k G w b r F.len F.ξ
    free y := by
      obtain ⟨S, ne⟩ := exists_segre F b r y
      refine ⟨1, _, one_pos, ?_, _, (one_nsmul (F.q • heavy F b r)).symm ▸ segre_mem F b r S, ne⟩
      rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs, Nat.cast_one, one_mul, mul_comm]
      norm_cast
      refine Nat.mul_le_mul_right _ ?_
      exact Finset.le_sup_of_le (Finset.mem_univ S) le_rfl }

theorem dual_cone : (cone F b r).Dual := ⟨F.dual.1, F.dual.2⟩

def system : F.model.X.System ((∀ b, G.Rows w k F.len b) × G.Rows w k F.len b) where
  deg := F.q • heavy F b r
  val := segre F b r
  mem S := (F.scaling.part_le _ (segre_mem F b r S) :)
  irr_le := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨le, _⟩ => by_contra fun no => ?_
    obtain ⟨S, ne⟩ := exists_segre F b r (.of p no)
    exact ne ((Variety.mem_core (X := F.model.X) (F.scaling.part_le _ (segre_mem F b r S))).2 (le (Ideal.subset_span ⟨S, rfl⟩)))

def middle {K : Type} [Field K] [Algebra k K] (m : Gal K) := (F.model.coords m).map (system F b r).map

variable (one : F.q = 1)
include one

theorem eval_middle (S) : (middle F b r m).eval (MvPolynomial.X S) = value m (G.wedge w k F.len S.1) * value m (G.plucker w k F.len b S.2) ^ r := by
  refine (congrArg (F.model.coords m).eval (MvPolynomial.aeval_X ..)).trans (?_ : value m (F.pull _ * F.pull _ ^ r) = _)
  rw [map_mul, map_pow, F.value_pull, F.value_pull, F.gal_eq one]

theorem middle_eq_iff : (middle F b r m).pt = (middle F b r m').pt ↔ (G.chamber w m' F.len)⁻¹ * G.chamber w m F.len ∈ G.I (loop k) := by
  obtain ⟨S, ne⟩ := G.exists_wedge w k F.len m ⊥
  have ne' : value m (G.plucker w k F.len b (S b)) ≠ 0 := fun e => ne (by rw [wedge, map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ b) e)
  refine ⟨fun h => (Coords.pt_eq_iff.1 h).elim fun χ h => G.mem_of_wedge k
    (c := χ (1 : ℤ) * value m' (G.plucker w k F.len b (S b)) ^ r / value m (G.plucker w k F.len b (S b)) ^ r) fun T => ?_, fun h => ?_⟩
  · have := h (1 : ℤ) (MvPolynomial.X (T, S b)) (MvPolynomial.isWeightedHomogeneous_X k _ _)
    simp only [eval_middle F b r one] at this
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ne'), this]; ring
  obtain ⟨⟨c, e⟩, d, f⟩ := And.intro (G.wedge_of_mem k h)
    (G.plucker_of_le k (m' := m') (w := w) (j := F.len) (b := b) (m := m) (by simpa using (G.lattice_mul b (G.chamber w m' F.len) h).le))
  let χ : AddChar ℤ k := ⟨((c * d ^ r) ^ ·), zpow_zero _, zpow_add₀ (mul_ne_zero (right_ne_zero_of_mul (e S ▸ ne)) (pow_ne_zero _ (right_ne_zero_of_mul (f _ ▸ ne'))))⟩
  have : (middle F b r m).eval = Variety.scale (middle F b r m').eval χ := MvPolynomial.algHom_ext fun S =>
    ((eval_middle F b r one S).trans (by rw [eval_middle F b r one, e, f]; simp [χ]; ring)).trans
      (Variety.scale_apply (X := space k _) _ χ (MvPolynomial.isWeightedHomogeneous_X k _ S)).symm
  exact Coords.pt_eq_iff.2 ⟨χ, fun _ _ h => this ▸ Variety.scale_apply _ _ h⟩

theorem exists_stratum {e v} (pos : path w e F.len = v) : ∃ a : Variety.Point _, a.dim ≤ v.length ∧
    ∀ m : Gal k, G.pos (loop k) (G.chamber w m F.len) = v → a ≤ (middle F b r m).pt := by
  obtain ⟨l, h⟩ := G.exists_sweep k F.len_le pos
  let A := MvPolynomial (Fin v.length) k
  let u := middle F b r (l.map (IsScalarTower.toAlgHom k A (FractionRing A) : A →+* FractionRing A))
  refine ⟨u.pt, Nat.cast_le.1 ((Chow.trdeg_field u).ge.trans ((trdeg_le_of_injective (IntermediateField.val _) Subtype.val_injective).trans ?_)), fun m pos => ?_⟩
  · have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
    rw [← trdeg_add_eq k A (A := FractionRing A), trdeg_eq_zero (R := A)]; simp [A]
  obtain ⟨φ, h⟩ := h _ (pos ▸ G.inCell_pos _ (G.chamber_mem w m F.len))
  rw [(middle_eq_iff F b r one).2 h]
  refine Word.le_of_forms fun g f p z => (Coords.mem_pt _ p).2 ((map_value φ l _).symm.trans ?_)
  rw [(IsFractionRing.to_map_eq_zero_iff (K := FractionRing A)).1 ((map_value (IsScalarTower.toAlgHom k A (FractionRing A)) l _).trans ((u.mem_pt p).1 z)), map_zero]

omit one

def detector [IsAlgClosed k] {D : List C.Node} (F : G.ConeData (D ++ D.reverse) k) (one : F.q = 1) : (cone F b r).Detector where
  z := (F.detector one).z
  mem := (F.detector one).mem
  smooth := (F.detector one).smooth
  σ := _
  η := system F b r
  η_deg := ⟨1, one_pos, (one_nsmul _).symm⟩
  strata := ((finite_path _ F.len).dependent_image fun _ h => (exists_stratum F b r one h.choose_spec).choose).toFinset
  cover y le c := by
    have gal {y : F.model.X.Point} (le : F.scaling.point (F.model.retracing F.ξ) ≤ y) (c : IsMax y) :
        ∃ m : Gal k, G.last (D ++ D.reverse) m ∈ G.I (loop k) ∧ (F.model.coords m).pt = y := by
      obtain ⟨v, rfl⟩ := y.exists_coords c
      obtain ⟨m, rfl⟩ := F.model.coords_surjective v
      exact ⟨m, by simpa only [chamber_zero, inv_one, one_mul, Nat.sub_zero] using (G.retracing_le (F.tower_eq one) F.model F.ξ).1 le 0 (Nat.zero_le _), rfl⟩
    obtain ⟨m, last, rfl⟩ := gal le c
    have mem : G.pos (loop k) (G.chamber (D ++ D.reverse) m F.len) ∈ Set.range (path (D ++ D.reverse) · F.len) :=
      (G.exists_retracts _ m).imp fun _ h => (h _ F.len_le).symm
    obtain ⟨dim, cover⟩ := (exists_stratum F b r one mem.choose_spec).choose_spec
    obtain ⟨U, rank, all⟩ := exists_covectors (G := G) (π := fun i : F.cone.ι => i.1)
      (fun _ _ _ m => by simpa only [F.value_π one, F.gal_eq one] using F.core_iff (m := m)) F.len_le last
    refine ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, mem, rfl⟩, (cover m rfl).trans (Coords.pt_map ..).le, U, (Nat.add_le_add_right dim _).trans rank.le,
      fun x le c eq ξ h => ?_⟩
    obtain ⟨m', last, rfl⟩ := gal le c
    obtain ⟨A, _, _, ε, l, sq, same, mem⟩ := all m' ((middle_eq_iff F b r one).1 ((Coords.pt_map ..).trans (eq.trans (Coords.pt_map ..).symm))) last
    obtain ⟨a, ne, z⟩ := F.exists_mul_eq_zero one sq (F.pt_eq_of_same one same) h
    exact mem a ξ ne z

end ArthurParameters.Ramified
