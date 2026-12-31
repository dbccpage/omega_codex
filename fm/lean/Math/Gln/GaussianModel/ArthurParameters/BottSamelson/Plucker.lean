import Gln.GaussianModel.ArthurParameters.BottSamelson.Birkhoff
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Word
open Matrix
open scoped MatrixGroups Polynomial
variable {k R P Γ : Type} [Field k] [CommRing R] [Algebra k R] [AddCommGroup P] [AddCommGroup Γ] {T : Tower k P} {d : ℕ} {f : StepCoordinateRing k}

theorem Tower.mem_invariants (h : ∀ (K : Type) [Field K] [Algebra k K] (m m' : Gal K), T.Same d m m' → value m f = value m' f) : f ∈ T.invariants d := by
  obtain ⟨M⟩ := T.nonempty_model d
  refine fun R _ _ m m' same => M.ext m fun s mem => ?_
  obtain ⟨n, p⟩ : ∃ n : ℕ, s.1 ^ n * f ∈ M.A := by
    by_cases ne : s.1 = 0
    · exact ⟨1, by simp [ne]⟩
    have le := powers_le_nonZeroDivisors_of_noZeroDivisors ne
    have := IsLocalization.isDomain_localization le
    obtain ⟨m, φ, c, same⟩ := M.exists_section mem
    obtain ⟨n, a, e⟩ := IsLocalization.Away.surj s (value m f)
    have := h _ _ _ (same.map (IsScalarTower.toAlgHom k _ (FractionRing (Localization.Away s.1))))
    simp only [← map_value, value_univ] at this
    replace e := congr(φ $e)
    rw [map_mul, map_pow, c, c, IsFractionRing.injective _ (FractionRing (Localization.Away s.1)) this, IsScalarTower.toAlgHom_apply, ← map_pow, ← map_mul] at e
    exact ⟨n, by rw [mul_comm, IsLocalization.injective _ le e]; exact a.2⟩
  exact ⟨n, by simpa only [map_mul, map_pow, ← M.le s.2 R _ _ same] using M.le p R _ _ same⟩

theorem exists_upper {m m' : SL(2, R)} {a} (h : m 1 0 = m' 1 0 ∧ m 0 0 = m' 0 0 + a * m' 1 0) : ∃ c, m' = SL2.upper (-a) * m * SL2.upper c := by
  use m 1 1 * (m' 0 1 + a * m' 1 1) - m 0 1 * m' 1 1
  have := SL2.det_eq m; have := SL2.det_eq m'
  apply SL2.ext <;> simp only [SL2.mul_apply] <;> simp <;> grind only

theorem shear (m : SL(2, R)) (a c : R) : letI m' := SL2.upper (-a) * m * SL2.upper c
    m 1 0 = m' 1 0 ∧ m 0 0 = m' 0 0 + a * m' 1 0 := by simp only [SL2.mul_apply]; simp

theorem Tower.Same.exists_path [IsLocalRing R] {m m' : Gal R} (h : T.Same d m m') : ∃ p : Gal R[X], T.Same d (m.map Polynomial.C) p ∧
    p.map (Polynomial.evalRingHom 0) = m ∧ p.map (Polynomial.evalRingHom 1) = m' := by
  have const (c) (m : SL(2, R)) : (m.map Polynomial.C).map (Polynomial.evalRingHom c) = m := by ext; simp
  induction d with
  | zero =>
    choose a b c d e using fun j => SL2.exists_word ((m j)⁻¹ * m' j)
    let l (c : R) : R[X] := Polynomial.C c * Polynomial.X
    have e₀ (c) : Polynomial.evalRingHom 0 (l c) = 0 := by simp [l]
    have e₁ (c) : Polynomial.evalRingHom 1 (l c) = c := by simp [l]
    refine ⟨fun j => (m j).map Polynomial.C * (SL2.lower (l (a j)) * (SL2.upper (l (b j)) * SL2.lower (l (c j)) * SL2.upper (l (d j)))),
      fun _ => nofun, funext fun j => ?_, funext fun j => ?_⟩ <;>
      simp only [Gal.map, map_mul, const, SL2.map_lower, SL2.map_upper, e₀, e₁, ← e, SL2.lower_zero, SL2.upper_zero, mul_one, mul_inv_cancel_left]
  | succ d ih =>
    obtain ⟨p, same, e₀, e₁⟩ := ih (h.mono d.le_succ)
    obtain ⟨c, e⟩ := exists_upper (h d d.lt_succ_self)
    obtain ⟨q, new, old⟩ : ∃ q : Gal R[X], q d = SL2.upper (-T.coef d (m.map Polynomial.C) p) * (m d).map Polynomial.C * SL2.upper (Polynomial.C c * .X) ∧
      ∀ i ≠ d, q i = p i := ⟨Function.update p d _, Function.update_self .., fun _ h => Function.update_of_ne h ..⟩
    have eq (i) (l : i < d) : p i = q i := (old i l.ne).symm
    have val (x) : (T.coef d (m.map Polynomial.C) p).eval x = T.coef d m (p.map (Polynomial.evalRingHom x)) :=
      (T.map_coef ((Polynomial.aeval (R := R) x).restrictScalars k) d _ _).trans (congrArg₂ _ (funext fun _ => const x _) rfl)
    have at' (x) {n} (hx : p.map (Polynomial.evalRingHom x) = n) (e : n d = SL2.upper (-T.coef d m n) * m d * SL2.upper (c * x)) :
        q.map (Polynomial.evalRingHom x) = n := funext fun j => by
      obtain rfl | ne := eq_or_ne j d
      · rw [Gal.map, new, map_mul, map_mul, const, SL2.map_upper, SL2.map_upper, Polynomial.coe_evalRingHom, Polynomial.eval_neg, val, hx, e,
          Polynomial.eval_mul_X, Polynomial.eval_C]
      · rw [← hx, Gal.map, old j ne]; rfl
    refine ⟨q, Nat.forall_lt_succ_right.2 ⟨same.trans (.of_eq eq), ?_⟩, at' 0 e₀ ?_, at' 1 e₁ (by rwa [mul_one])⟩
    · rw [T.cocycle same (Same.of_eq eq), T.coef_eq_zero eq, add_zero, new]; exact shear ((m d).map Polynomial.C) _ _
    · rw [T.coef_eq_zero fun _ _ => rfl, neg_zero, mul_zero, SL2.upper_zero, one_mul, mul_one]

theorem Tower.mem_invariants_of_unit (h : ∀ (R : Type) [CommRing R] [Algebra k R] (m m' : Gal R), T.Same d m m' → value m' f ∣ value m f) : f ∈ T.invariants d :=
  mem_invariants fun K _ _ m m' same => by
    obtain ⟨p, s, e₀, e₁⟩ := same.exists_path
    obtain ⟨u, e⟩ := associated_of_dvd_dvd (h _ _ _ s.symm) (h _ _ _ s)
    obtain ⟨c, -, e'⟩ := Polynomial.isUnit_iff.1 u.isUnit
    have (x : _) : value (p.map (Polynomial.evalRingHom x)) f = value m f * c := (map_value ((Polynomial.aeval (R := K) x).restrictScalars k) p f).symm.trans <| by
      rw [← e, ← e', show value (m.map Polynomial.C) f = _ from (map_value (IsScalarTower.toAlgHom k K K[X]) m f).symm]; simp
    exact (e₀ ▸ this 0).trans (e₁ ▸ this 1).symm

theorem mem_forms_of_orbit {γ : ℕ → Fin 2 → Γ} {g c} (e : value (orbit γ (univ k)) f = .single g c) : f ∈ forms k γ g := fun R _ _ χ m => by
  have (χ : AddChar Γ R) : value (scale γ χ m) f = χ g * value m c := by
    have := congr(AddMonoidAlgebra.liftNCAlgHom (value (k := k) m) χ.toMonoidHom (fun _ _ => .all _ _) $e)
    rw [map_value] at this
    convert this using 1
    · congr 2; funext j; apply SL2.ext <;> simp [orbit, scale, genericChar, AddMonoidAlgebra.single_mul_single, mul_comm]
    · simp [mul_comm]
  rw [this, show value m c = _ from ((this 1).trans (one_mul _)).symm]
  congr 3; funext j; apply SL2.ext <;> simp [scale]

theorem eq_single_of_mul [IsDomain R] [TwoUniqueSums Γ] {x y : AddMonoidAlgebra R Γ} {g c} (ne : c ≠ 0) (e : x * y = .single g c) :
    ∃ i j a b, x = .single i a ∧ y = .single j b := by
  have z : x * y ≠ 0 := by simpa [e]
  have one : x.coeff.support.card * y.coeff.support.card = 1 := le_antisymm (not_lt.1 fun l => by
    obtain ⟨p, m, q, m', ne, u, v⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card l
    have key {p : Γ × Γ} (m : p ∈ x.coeff.support ×ˢ y.coeff.support) (u : UniqueAdd x.coeff.support y.coeff.support p.1 p.2) : g = p.1 + p.2 :=
      by_contra fun no => by have := AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd u; simp_all
    exact ne (Prod.ext_iff.2 (v (Finset.mem_product.1 m).1 (Finset.mem_product.1 m).2 ((key m u).symm.trans (key m' v)))))
    (Nat.one_le_iff_ne_zero.2 (by simp [left_ne_zero_of_mul z, right_ne_zero_of_mul z]))
  simp only [mul_eq_one, Finsupp.card_support_eq_one] at one
  obtain ⟨⟨i, -, p⟩, j, -, q⟩ := one
  exact ⟨i, j, x.coeff i, y.coeff j, AddMonoidAlgebra.coeff_injective p, AddMonoidAlgebra.coeff_injective q⟩

theorem exists_degree [TwoUniqueSums Γ] {γ : ℕ → Fin 2 → Γ} {J : Type} {η : J → StepCoordinateRing k} {wt : J → Γ} {u}
    (h : ∀ i, value (orbit γ (univ k)) (η i) * u = .single (wt i) (η i)) : ∃ g, ∀ i, η i ∈ forms k γ (g + wt i) := by
  by_cases! z : ∀ i, η i = 0
  · simp [z]
  obtain ⟨i, ne⟩ := z
  obtain ⟨-, g, -, c, -, rfl⟩ := eq_single_of_mul ne (h i)
  refine ⟨-g, fun i => (eq_or_ne (η i) 0).elim (· ▸ zero_mem _) fun ne => ?_⟩
  obtain ⟨l, -, a, -, e, -⟩ := eq_single_of_mul ne (h i)
  have : l + g = wt i := by_contra fun no => ne (by simpa [e, AddMonoidAlgebra.single_mul_single, no] using congr($(h i).coeff (wt i)).symm)
  simpa [← this] using mem_forms_of_orbit e
end ArthurParameters.Word

namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Loop
open scoped LaurentSeries
variable (w : List C.Node) (k : Type) [Field k] [Algebra k R] (j : ℕ) (b : n) {d : ℕ} {m m' : Gal R}

def rowWt (p : n × ℤ) : Degree ι := (0, G.wt p.1, p.2)

namespace IsBasis
variable {G w k j b} {N : ℕ}

theorem minors_of_le {g g' V V'} (p : G.IsBasis (R := R) b g N V) (p' : G.IsBasis b g' N V') (le : G.lattice b g ≤ G.lattice b g') :
    ∃ c, ∀ S, (V.submatrix S id).det = (V'.submatrix S id).det * c := by
  obtain ⟨A, rfl⟩ := p'.exists_mul (Y := V) fun c => le ((p.mem _).2 ⟨c, rfl⟩)
  exact ⟨A.det, fun S => by rw [← det_mul]; rfl⟩

variable {V : Matrix (window n N) (G.inside b N) (StepCoordinateRing k)} (h : G.IsBasis b (G.chamber w (univ k) j) N V)

theorem value_minor (m : Gal R) (S) : value m (V.submatrix S id).det = ((V.map (value m)).submatrix S id).det := AlgHom.map_det _ _

include h

theorem at_gal (m : Gal R) : G.IsBasis b (G.chamber w m j) N (V.map (value m)) := by simpa [map_chamber] using h.map (value (k := k) m : StepCoordinateRing k →+* R)

theorem minor_mem (l : j ≤ d) (S) : (V.submatrix S id).det ∈ (G.tower w k).invariants d := Tower.mem_invariants_of_unit fun R _ _ m m' s =>
  ((h.at_gal m).minors_of_le (h.at_gal m') (by
    rw [← G.lattice_mul b (G.chamber w m j) (G.proUnipotentIwahori_le _ (G.mem_proUnipotentIwahori_of_agree (s.mono l))), mul_inv_cancel_left])).imp fun _ e => by rw [value_minor, value_minor, e]

theorem minor_scale (χ : AddChar (Degree ι) R) (m : Gal R) : ∃ c, ∀ S : _ → window n N,
    value (scale (G.tower w k).γ χ m) (V.submatrix S id).det * c = χ (∑ i, G.rowWt (S i)) * value m (V.submatrix S id).det := by
  obtain ⟨A, f⟩ := (h.at_gal (scale (degrees (slope w)) χ m)).exists_mul (Y := diagonal (fun q : window n _ => χ (G.rowWt q)) * V.map (value m)) fun c => by
    have := ((h.at_gal m).mem _).2 ⟨c, rfl⟩
    rw [← mulVec_mulVec, chamber_scale, G.lattice_mul _ _ (G.loopTorus_mem _), mem_lattice, _root_.mul_inv_rev, inv_inv, ← act_act, ← map_inv]
    generalize V.map (value m) *ᵥ c = x at this
    set ρ := (χ.val_isUnit (0, 0, 1)).unit
    have e₁ : act (G.loopTorus (shiftAt w χ 0)) (embed _ (diagonal (fun q : window n _ => χ (G.rowWt q)) *ᵥ x)) = fun a => rotate ρ (embed _ x a) := by
      ext a i
      have : χ (charDeg w 0 (G.wt a)) * χ (G.rowWt (a, i)) = (ρ ^ i).1 := by simp [ρ, unit_zpow, ← χ.map_add_eq_mul, charDeg, rowWt, ← Pi.zero_def]
      simp [act, loopTorus_eq, coe_map, coe_torus, mulVec_diagonal, char_shiftAt, embed_apply, ← mul_assoc, this]
    have e₂ (g) (v : n → R⸨X⸩) : act (.map (rotate ρ) g) (fun a => rotate ρ (v a)) = fun a => rotate ρ (act g v a) := by ext1; simp [act, mulVec, dotProduct]
    rw [e₁, e₂]
    exact fun a i l => mul_eq_zero_of_right _ (this a i l)
  refine ⟨A.det, fun S => congr($(value_minor _ S) * _).trans ((det_mul _ _).symm.trans (congr((($f).submatrix S id).det).trans ?_))⟩
  rw [value_minor, show χ (∑ i, G.rowWt (S i)) = ∏ i, χ (G.rowWt (S i)) from map_sum χ.toAddMonoidHom _ _, ← det_mul_column]
  congr 1; ext; simp

theorem exists_degree : ∃ g, ∀ S : _ → window n N, (V.submatrix S id).det ∈ forms k (G.tower w k).γ (g + ∑ i, (G.rowWt (S i) - G.rowWt i.1)) := by
  let φ := IsScalarTower.toAlgHom k (StepCoordinateRing k) (AddMonoidAlgebra (StepCoordinateRing k) (Degree ι))
  obtain ⟨u, e⟩ := h.minor_scale (genericChar (StepCoordinateRing k) _) ((univ k).map φ)
  obtain ⟨g, h⟩ := Word.exists_degree (γ := (G.tower w k).γ) (η := fun S => (V.submatrix S id).det) (wt := fun S => ∑ i, G.rowWt (S i)) fun S => (e S).trans <| by
    rw [← map_value]; simp [φ, genericChar, AddMonoidAlgebra.single_mul_single]
  exact ⟨g + ∑ i : G.inside b N, G.rowWt i.1, fun S => by rw [Finset.sum_sub_distrib, add_add_sub_cancel]; exact h S⟩
end IsBasis

theorem exists_width : ∃ N, ∀ b, ∃ V, G.IsBasis b (G.chamber w (univ k) j) N V :=
  (Filter.eventually_all.2 fun b => (G.balanced_chamber b w (univ k) j).eventually).exists

@[irreducible] def width : ℕ := (G.exists_width w k j).choose

theorem exists_basis : ∃ V, G.IsBasis b (G.chamber w (univ k) j) (G.width w k j) V := by unfold width; exact (G.exists_width w k j).choose_spec b

abbrev Rows := G.inside b (G.width w k j) → window n (G.width w k j)

def plucker (S : G.Rows w k j b) : StepCoordinateRing k := ((G.exists_basis w k j b).choose.submatrix S id).det
abbrev tau : StepCoordinateRing k := G.plucker w k j b (G.top _ _)

theorem exists_isBasis (m : Gal R) : ∃ V, G.IsBasis b (G.chamber w m j) (G.width w k j) V ∧ ∀ S, value m (G.plucker w k j b S) = (V.submatrix S id).det :=
  ⟨(G.exists_basis w k j b).choose.map (value m), by simpa [map_chamber] using (G.exists_basis w k j b).choose_spec.map (value (k := k) m : StepCoordinateRing k →+* R),
    fun _ => AlgHom.map_det _ _⟩

variable {w j b} in
theorem plucker_of_le (le : G.lattice b (G.chamber w m j) ≤ G.lattice b (G.chamber w m' j)) :
    ∃ c, ∀ S, value m (G.plucker w k j b S) = value m' (G.plucker w k j b S) * c := by
  obtain ⟨⟨V, p, e⟩, V', p', e'⟩ := And.intro (G.exists_isBasis w k j b m) (G.exists_isBasis w k j b m')
  obtain ⟨A, rfl⟩ := p'.exists_mul (Y := V) fun c => le ((p.mem _).2 ⟨c, rfl⟩)
  exact ⟨A.det, fun S => by rw [e, e', ← det_mul]; rfl⟩

theorem plucker_mem (l : j ≤ d) (S) : G.plucker w k j b S ∈ (G.tower w k).invariants d := (G.exists_basis w k j b).choose_spec.minor_mem l S

theorem plucker_scale (χ : AddChar (Degree ι) R) (m : Gal R) :
    ∃ c, ∀ S, value (scale (G.tower w k).γ χ m) (G.plucker w k j b S) * c = χ (∑ i, G.rowWt (S i)) * value m (G.plucker w k j b S) :=
  (G.exists_basis w k j b).choose_spec.minor_scale χ m

theorem exists_hodge : ∃ g, ∀ S, G.plucker w k j b S ∈ forms k (G.tower w k).γ (g + ∑ i, (G.rowWt (S i) - G.rowWt i.1)) :=
  (G.exists_basis w k j b).choose_spec.exists_degree

def hodge : Degree ι := (G.exists_hodge w k j b).choose

theorem plucker_mem_forms (S) : G.plucker w k j b S ∈ forms k (G.tower w k).γ (G.hodge w k j b + ∑ i, (G.rowWt (S i) - G.rowWt i.1)) :=
  (G.exists_hodge w k j b).choose_spec S

theorem tau_mem_forms : G.tau w k j b ∈ forms k (G.tower w k).γ (G.hodge w k j b) := by simpa [top] using G.plucker_mem_forms w k j b (G.top _ _)

theorem birkhoff_iff : (∃ p, G.Birkhoff (G.chamber w m j) p) ↔ IsUnit (value m (∏ b, G.tau w k j b)) := by
  have key (R : Type) [CommRing R] [IsDomain R] [Algebra k R] (m : Gal R) (u : IsUnit (value m (∏ b, G.tau w k j b))) : ∃ p, G.Birkhoff (G.chamber w m j) p := by
    rw [map_prod, IsUnit.prod_univ_iff] at u
    choose V h e using fun b => G.exists_isBasis w k j b m
    choose v p q using fun b => (h b).exists_column (e b _ ▸ u b)
    exact G.exists_birkhoff (G.chamber_mem w m j) (X := (G.chamber w m j)⁻¹.1 * (of v)ᵀ) (fun a b => mem_above.1 (p b) a)
      (by rw [Units.mul_inv_cancel_left]; exact fun a b => q b a)
  refine ⟨fun ⟨p, B⟩ => ?_, fun u => ?_⟩
  · rw [map_prod, IsUnit.prod_univ_iff]
    exact fun b => have ⟨V, h, e⟩ := G.exists_isBasis w k j b m; e _ ▸ h.isUnit_top B
  generalize ∏ b, G.tau w k j b = τ at *
  cases subsingleton_or_nontrivial R
  · exact ⟨1, one_mem _, Set.mem_of_eq_of_mem (Subsingleton.elim _ _) (one_mem _)⟩
  have := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors (x := τ) (by rintro rfl; simp at u))
  let φ := IsScalarTower.toAlgHom k (StepCoordinateRing k) (Localization.Away τ)
  obtain ⟨p, B⟩ := key (Localization.Away τ) ((univ k).map φ) (by rw [← map_value, value_univ]; exact IsLocalization.Away.algebraMap_isUnit τ)
  have := B.map (IsLocalization.Away.lift τ (g := (value m).toRingHom) u)
  rw [map_chamber] at this
  exact ⟨_, by convert this; ext; simp [φ]⟩

end ArthurParameters.Chevalley
