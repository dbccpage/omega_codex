import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.RetracingGalleries
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.Tangent
import Gln.GaussianModel.ArthurParameters.Chow.FunctionField

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} {G : Chevalley C n}
open Word RamanujanBound Variety

theorem exists_squareZero (k B : Type) [Field k] [DecidableEq B] : ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (ε : A →ₐ[k] k) (d : A →ₗ[k] B → k) (t : B → A),
    (∀ x y, ε y = 0 → x * y = ε x • y) ∧ (∀ b, ε (t b) = 0) ∧ ∀ b, d (t b) = Pi.single b 1 :=
  ⟨TrivSqZeroExt k (B → k), inferInstance, inferInstance, TrivSqZeroExt.fstHom k k _, TrivSqZeroExt.sndHom k _, fun b => .inr (Pi.single b 1),
    fun x y (h : y.fst = 0) => by ext1 <;> simp [h], fun _ => rfl, fun _ => rfl⟩

theorem exists_covectors {w : List C.Node} {k L : Type} [Field k] [Fintype L] {π : L → ∀ b, G.Rows w k w.length b}
    (core : ∀ (A : Type) [CommRing A] [Algebra k A] (m : Gal A), (∀ i, value m (G.wedge w k _ (π i)) = 0) ↔ G.last w m ∈ G.I (loop A))
    {j} (le : j ≤ w.length) {m : Gal k} (last : G.last w m ∈ G.I (loop k)) :
    ∃ U : Submodule k (L → k), (G.pos (loop k) (G.chamber w m j)).length + Module.finrank k U = Fintype.card L ∧
      ∀ m' : Gal k, (G.chamber w m j)⁻¹ * G.chamber w m' j ∈ G.I (loop k) → G.last w m' ∈ G.I (loop k) →
        ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (ε : A →ₐ[k] k) (l : Gal A), (∀ x y, ε x = 0 → ε y = 0 → x * y = 0) ∧
          G.SameChambers w (l.map (ε : A →+* k)) m' w.length ∧ ∀ a (ξ : L → k), ε a ≠ 0 → a * ∑ i, ξ i • value l (G.wedge w k _ (π i)) = 0 → ξ ∈ U := by
  classical
  have cell := G.inCell_pos (loop k) (G.chamber_mem w m j)
  generalize G.pos (loop k) _ = v at cell
  have := v.finite_inversions.fintype
  obtain ⟨A, _, _, ε, d, t, mul, small, basis⟩ := exists_squareZero k v.inversions
  have sq (x y) (p : ε x = 0) (q : ε y = 0) : x * y = 0 := by rw [mul x y q, p, zero_smul]
  obtain ⟨h, gen, all⟩ := G.exists_deformation k le cell sq small
  obtain ⟨l, same, near⟩ := all m (by simp) last
  have fst (i) : ε (value l (G.wedge w k _ (π i))) = 0 := (map_value ε l _).trans ((core k _).2 (by simpa using mul_mem last (inv_mem (same _ le_rfl))) i)
  let φ := Fintype.linearCombination k fun i => d (value l (G.wedge w k _ (π i)))
  refine ⟨φ.ker, ?_, fun m' mid last => ?_⟩
  · suffices φ.range = ⊤ by
      rw [← Module.finrank_pi k (ι := L), ← φ.finrank_range_add_finrank_ker, this]; simp [AffWeyl.length]
    refine top_unique ((Pi.basisFun k _).span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun b => ?_)))
    let J := Ideal.span (.range fun i => value l (G.wedge w k _ (π i)))
    have := (core _ (l.map (Ideal.Quotient.mk J))).1 fun i =>
      (map_value (Ideal.Quotient.mkₐ k J) l _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨c, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (gen J (by simpa [map_chamber] using mul_mem this (G.map_mem_I_loop (Ideal.Quotient.mk J) near)) b)
    exact ⟨fun i => ε (c i), by simpa [φ, Fintype.linearCombination_apply, mul _ _ (fst _), basis] using congr(d $e)⟩
  obtain ⟨l', same', near'⟩ := all m' mid last
  obtain ⟨c, e⟩ := G.wedge_of_mem k (w := w) (j := w.length) (m := l) (m' := l') (by simpa [mul_assoc] using mul_mem near' (inv_mem near))
  refine ⟨A, _, _, ε, l', sq, same', fun a ξ ne z => ?_⟩
  have : a * ∑ i, ξ i • value l (G.wedge w k _ (π i)) = 0 := by simp only [e, ← smul_mul_assoc, ← Finset.sum_mul, ← mul_assoc, z, zero_mul]
  rw [mul _ _ (by simp [fst]), smul_eq_zero_iff_right ne] at this
  simpa [φ, Fintype.linearCombination_apply] using congr(d $this)

namespace ConeData
variable {w : List C.Node} {k : Type} [Field k] [Algebra k R] (F : G.ConeData w k) {m m' : Gal k}

def system : F.model.X.System (∀ b, G.Rows w k F.len b) where
  deg := F.map.deg F.lam
  val := F.wedge F.len_le
  mem := F.wedge_mem_deg F.len_le
  irr_le := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun p ⟨le, _⟩ => by_contra fun no => ?_
    obtain ⟨S, ne, -⟩ := F.exists_wedge F.len_le (.of p no)
    exact ne ((Variety.mem_core (F.wedge_mem_deg F.len_le S)).2 (le (Ideal.subset_span ⟨S, rfl⟩)))

def middle {K : Type} [Field K] [Algebra k K] (m : Gal K) : (space k (∀ b, G.Rows w k F.len b)).Coords K := (F.model.coords m).map F.system.map

theorem eval_middle (S) : (F.middle m).eval (MvPolynomial.X S) = value (F.gal m) (G.wedge w k F.len S) :=
  (congrArg (F.model.coords m).eval (MvPolynomial.aeval_X ..)).trans (F.value_wedge F.len_le S m)

variable (one : F.q = 1)
include one

theorem middle_eq_iff : (F.middle m).pt = (F.middle m').pt ↔ (G.chamber w m' F.len)⁻¹ * G.chamber w m F.len ∈ G.I (loop k) := by
  refine ⟨fun h => (Coords.pt_eq_iff.1 h).elim fun χ h => G.mem_of_wedge k (c := χ (1 : ℤ)) fun S => ?_, fun h => ?_⟩
  · simpa only [eval_middle, F.gal_eq one] using h (1 : ℤ) (MvPolynomial.X S) (MvPolynomial.isWeightedHomogeneous_X k _ S)
  obtain ⟨c, e⟩ := G.wedge_of_mem k h
  have ne : c ≠ 0 := (G.exists_wedge w k F.len m ⊥).elim fun S h => right_ne_zero_of_mul (e S ▸ h)
  let χ : AddChar ℤ k := ⟨(c ^ ·), zpow_zero c, zpow_add₀ ne⟩
  have : (F.middle m).eval = Variety.scale (F.middle m').eval χ := MvPolynomial.algHom_ext fun S =>
    ((F.eval_middle S).trans (by rw [eval_middle, F.gal_eq one, F.gal_eq one, e]; simp [χ, mul_comm])).trans
      (Variety.scale_apply (X := space k _) _ χ (MvPolynomial.isWeightedHomogeneous_X k _ S)).symm
  exact Coords.pt_eq_iff.2 ⟨χ, fun _ _ h => this ▸ Variety.scale_apply _ _ h⟩

theorem exists_stratum {e v} (pos : path w e F.len = v) : ∃ a : Variety.Point _, a.dim ≤ v.length ∧
    ∀ m : Gal k, G.pos (loop k) (G.chamber w m F.len) = v → a ≤ (F.middle m).pt := by
  obtain ⟨l, h⟩ := G.exists_sweep k F.len_le pos
  let A := MvPolynomial (Fin v.length) k
  let u := F.middle (l.map (IsScalarTower.toAlgHom k A (FractionRing A) : A →+* FractionRing A))
  refine ⟨u.pt, Nat.cast_le.1 ((Chow.trdeg_field u).ge.trans ((trdeg_le_of_injective (IntermediateField.val _) Subtype.val_injective).trans ?_)), fun m pos => ?_⟩
  · have := IsLocalization.isAlgebraic (FractionRing A) (nonZeroDivisors A)
    rw [← trdeg_add_eq k A (A := FractionRing A), trdeg_eq_zero (R := A)]; simp [A]
  obtain ⟨φ, h⟩ := h _ (pos ▸ G.inCell_pos _ (G.chamber_mem w m F.len))
  rw [(F.middle_eq_iff one).2 h]
  refine Word.le_of_forms fun g f p z => (Coords.mem_pt _ p).2 ((map_value φ l _).symm.trans ?_)
  rw [(IsFractionRing.to_map_eq_zero_iff (K := FractionRing A)).1 ((map_value (IsScalarTower.toAlgHom k A (FractionRing A)) l _).trans ((u.mem_pt p).1 z)), map_zero]

theorem pt_eq_of_same (h : G.SameChambers w m m' w.length) : (F.model.coords m').pt = (F.model.coords m).pt := by
  have {T} (eq : T = G.tower w k) (M : T.Model w.length) : (M.coords m').pt = (M.coords m).pt := by subst eq; exact (G.pt_eq_iff M le_rfl).2 h
  exact this (F.tower_eq one) _

theorem value_π (m : Gal R) (i : F.cone.ι) : value m (F.cone.π i).1 = value m (G.wedge w k _ i.1) := (F.value_wedge le_rfl i.1 m).trans (by rw [F.gal_eq one])

theorem exists_mul_eq_zero {ε : R →ₐ[k] k} {l : Gal R} (sq : ∀ x y, ε x = 0 → ε y = 0 → x * y = 0) {x : F.cone.B.Point} (eq : x = (F.model.coords (l.map (ε : R →+* k))).pt)
    {ξ : F.cone.ι → k} (h : ∃ b ∉ x.ideal, b * ∑ i, ξ i • F.cone.π i ∈ x.ideal ^ 2) : ∃ a, ε a ≠ 0 ∧ a * ∑ i, ξ i • value l (G.wedge w k _ i.1) = 0 := by
  have (T : Cut.Cone k) (v : T.B.Coords k) (val : T.B.A →ₐ[k] R) (red : ∀ f, ε (val f) = v.eval f) (ξ : T.ι → k) :
      (∃ b ∉ v.pt.ideal, b * ∑ i, ξ i • T.π i ∈ v.pt.ideal ^ 2) → ∃ a, ε a ≠ 0 ∧ a * ∑ i, ξ i • val (T.π i) = 0 := fun ⟨b, no, mem⟩ => by
    obtain ⟨s, no, mem⟩ := T.B.O.exists_form_smul_mem (S := v.pt.ideal ^ 2) (g := T.θ.deg.1)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (ξ i) ((T.π_mem i).elim fun _ h => (T.part_le _ h.2 :))) no mem
    have le : v.pt.ideal ^ 2 ≤ RingHom.ker val := (pow_two _).trans_le (Ideal.mul_le.2 fun a p b q =>
      (map_mul val a b).trans (sq _ _ ((red a).trans (core_le p)) ((red b).trans (core_le q))))
    exact ⟨val s.val, (red _).trans_ne (mt (v.mem_pt s.mem).2 no), by simpa using le mem⟩
  subst eq
  simp only [← F.value_π one]
  exact this F.cone (F.model.coords (l.map (ε : R →+* k))) ((value l).comp F.model.A.val) (fun f => map_value ε l f.1) ξ h

omit one

def detector [IsAlgClosed k] {D : List C.Node} (F : G.ConeData (D ++ D.reverse) k) (one : F.q = 1) : F.cone.Detector where
  z := F.model.retracing F.ξ
  mem S pos := (F.model.form_mem_retracing F.ξ (F.wedge_mem le_rfl S)).2 <| F.core_iff.2 (by
    rw [F.gal_eq one]; simpa only [chamber_zero, inv_one, one_mul, Nat.sub_zero] using G.retraces_back (D := D) (univ k) 0 (Nat.zero_le _)) ⟨S, pos⟩
  smooth := G.smooth_retracing (F.tower_eq one) F.model F.ξ (z := F.scaling.point (F.model.retracing F.ξ)) rfl
  σ := ∀ b, G.Rows (D ++ D.reverse) k F.len b
  η := F.system
  η_deg := ⟨1, one_pos, F.smul_lam.symm.trans (one_nsmul _).symm⟩
  strata := ((finite_path _ F.len).dependent_image fun _ h => (F.exists_stratum one h.choose_spec).choose).toFinset
  cover y le c := by
    have gal {y : F.model.X.Point} (le : F.scaling.point (F.model.retracing F.ξ) ≤ y) (c : IsMax y) :
        ∃ m : Gal k, G.last (D ++ D.reverse) m ∈ G.I (loop k) ∧ (F.model.coords m).pt = y := by
      obtain ⟨v, rfl⟩ := y.exists_coords c
      obtain ⟨m, rfl⟩ := F.model.coords_surjective v
      exact ⟨m, by simpa only [chamber_zero, inv_one, one_mul, Nat.sub_zero] using (G.retracing_le (F.tower_eq one) F.model F.ξ).1 le 0 (Nat.zero_le _), rfl⟩
    obtain ⟨m, last, rfl⟩ := gal le c
    have mem : G.pos (loop k) (G.chamber (D ++ D.reverse) m F.len) ∈ Set.range (path (D ++ D.reverse) · F.len) :=
      (G.exists_retracts _ m).imp fun _ h => (h _ F.len_le).symm
    obtain ⟨dim, cover⟩ := (F.exists_stratum one mem.choose_spec).choose_spec
    obtain ⟨U, rank, all⟩ := exists_covectors (G := G) (π := fun i : F.cone.ι => i.1)
      (fun _ _ _ m => by simpa only [F.value_π one, F.gal_eq one] using F.core_iff (m := m)) F.len_le last
    refine ⟨_, (Set.Finite.mem_toFinset _).2 ⟨_, mem, rfl⟩, (cover m rfl).trans (Coords.pt_map ..).le, U, (Nat.add_le_add_right dim _).trans rank.le,
      fun x le c eq ξ h => ?_⟩
    obtain ⟨m', last, rfl⟩ := gal le c
    obtain ⟨A, _, _, ε, l, sq, same, mem⟩ := all m' ((F.middle_eq_iff one).1 ((Coords.pt_map ..).trans (eq.trans (Coords.pt_map ..).symm))) last
    obtain ⟨a, ne, z⟩ := F.exists_mul_eq_zero one sq (F.pt_eq_of_same one same) h
    exact mem a ξ ne z

end ConeData
end ArthurParameters.Chevalley
