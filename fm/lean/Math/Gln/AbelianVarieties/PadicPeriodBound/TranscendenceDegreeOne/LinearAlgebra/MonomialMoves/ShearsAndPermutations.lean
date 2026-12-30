import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LettersMovesCarriers
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Algebra.Register.SubstitutionMatrices
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.CyclicPolynomials

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {g δ J : ℕ} [NeZero J] {S S' C : Type} [CommRing S] [CommRing S'] {m m' : SignedMove} {B B' : Mx g ℤ} {μ μ' : Fin (g + g) → S}
abbrev LtJ (g δ J : ℕ) := LetterRow g δ × Fin J
theorem nil_nil : (SignedMove.nil [] B μ : Matrix (LtJ g δ J) _ S) = 0 := rfl
theorem nil_cons (x) : (SignedMove.nil (x :: m) B μ : Matrix (LtJ g δ J) _ S) =
    x.1 • arr x.2.1 x.2.2 (fun r' r => fill μ r' r + fill (μ ᵥ* B.map (↑)) r r') + m.nil B μ := List.sum_cons
theorem nil_append : (SignedMove.nil (m ++ m') B μ : Matrix (LtJ g δ J) _ S) = m.nil B μ + m'.nil B μ := by simp [SignedMove.nil]
theorem nil_hom (f : S →+ S') (μ : Fin (g + g) → S) : (m.nil B μ : Matrix (LtJ g δ J) _ S).map f = m.nil B (f ∘ μ) := by
  have a : ∀ (μ : Fin (g + g) → S) (r r' : LetterRow g δ), f (fill μ r r') = fill (f ∘ μ) r r' := fun μ r r' => by simp [fill, apply_ite f]
  have e : f ∘ (μ ᵥ* B.map (↑)) = (f ∘ μ) ᵥ* B.map (↑) := funext fun i => by
    simp only [Function.comp, vecMul, dotProduct, map_sum, map_apply, ← zsmul_eq_mul', map_zsmul]
  induction m with
  | nil => exact Matrix.map_zero _ f.map_zero
  | cons x m h =>
    rw [nil_cons, nil_cons, Matrix.map_add _ f.map_add, h]; congr 1; ext r r'
    simp only [map_apply, Matrix.smul_apply, map_zsmul, arr, apply_ite f, map_add, map_zero, a, e]
theorem nil_map (f : S →+* S') (μ : Fin (g + g) → S) : (m.nil B μ : Matrix (LtJ g δ J) _ S).map f = m.nil B (f ∘ μ) := nil_hom f.toAddMonoidHom μ
theorem nil_add : (m.nil B (μ + μ') : Matrix (LtJ g δ J) _ S) = m.nil B μ + m.nil B μ' := by
  have a : ∀ (μ μ' : Fin (g + g) → S) (r r' : LetterRow g δ), fill (μ + μ') r r' = fill μ r r' + fill μ' r r' := fun μ μ' r r' => by
    simp only [fill, ← Finset.sum_add_distrib, Pi.add_apply, ite_add_zero]
  induction m with
  | nil => exact (add_zero _).symm
  | cons x m h =>
    rw [nil_cons, nil_cons, nil_cons, h, add_add_add_comm, ← smul_add]; congr 2; ext r r'
    simp only [Matrix.add_apply, arr, add_vecMul, a, ← ite_add_zero, add_add_add_comm]
theorem nil_smul (s : S) : (m.nil B (s • μ) : Matrix (LtJ g δ J) _ S) = s • m.nil B μ := (nil_hom (AddMonoidHom.mulLeft s) μ).symm
theorem nil_zero : (m.nil B (0 : Fin (g + g) → S) : Matrix (LtJ g δ J) _ S) = 0 := by simpa using nil_smul (δ := δ) (J := J) (m := m) (B := B) (μ := 0) (0 : S)
theorem nil_sum : (m.nil B μ : Matrix (LtJ g δ J) _ S) = ∑ i, μ i • (m.nil B (Pi.single i 1 : Fin (g + g) → ℤ)).map (↑) := by
  have := map_sum (AddMonoidHom.mk' (fun μ => (m.nil B μ : Matrix (LtJ g δ J) _ S)) fun _ _ => nil_add) (fun i => μ i • (Int.castRingHom S ∘ (Pi.single i 1 : Fin (g + g) → ℤ))) Finset.univ
  rw [show ∑ i, μ i • (Int.castRingHom S ∘ (Pi.single i 1 : Fin (g + g) → ℤ)) = μ from funext fun a => by simp [Pi.single_apply]] at this
  exact this.trans (Finset.sum_congr rfl fun i _ => (nil_smul _).trans (congrArg _ (nil_map _ _).symm))
theorem nil_conj {h : Matrix (LtJ g δ J) (LtJ g δ J) ℤ} (e : ∀ μ, m.nil B μ * h = h * m'.nil B μ) (μ : Fin (g + g) → S) :
    m.nil B μ * h.map (↑) = h.map (↑) * m'.nil B μ := by
  rw [nil_sum, nil_sum (m := m'), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (Int.castRingHom S).mapMatrix (e (Pi.single i 1))
  rw [map_mul, map_mul] at this
  rw [smul_mul_assoc, mul_smul_comm]; exact congrArg _ this
theorem sh_map (f : S →+* S') : Aff.map f (m.sh B μ : Aff (LtJ g δ J) C S) = m.sh B (f ∘ μ) := Aff.ext (by
  change (1 + m.nil B μ).map f = 1 + _
  rw [Matrix.map_add _ f.map_add, nil_map, Matrix.map_one _ f.map_zero f.map_one]) (Matrix.map_zero _ f.map_zero)
theorem sh_zero : (m.sh B (0 : Fin (g + g) → S) : Aff (LtJ g δ J) C S) = 1 := by rw [SignedMove.sh, nil_zero, add_zero, map_one]
def SignedMove.LettersInRange (δ J : ℕ) (m : SignedMove) : Prop := ∀ x ∈ m, x.2.1.IsAdmissibleLetter₃ δ ∧ x.2.2.IsAdmissibleLetter₃ δ ∧ x.2.1.c < J ∧ x.2.2.c < J
theorem Lt.eq_of {y y' : Lt} {r : LetterRow g δ} (o : y.IsAdmissibleLetter₃ δ) (o' : y'.IsAdmissibleLetter₃ δ) (l : y.c < J) (l' : y'.c < J) (h : y.Has r) (h' : y'.Has r)
    (e : Fin.ofNat J y.c = Fin.ofNat J y'.c) : y = y' := by
  have a : ∀ {y y' : Lt}, y'.IsAdmissibleLetter₃ δ → y.Has r → y'.Has r → y'.i ≤ y.i := fun {y y'} o h h' => not_lt.1 fun n =>
    lt_irrefl _ ((h.2 ⟨y.i, n.trans_le o.1⟩).1 ((h'.2 _).2 n))
  have := congrArg Fin.val e
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt l, Nat.mod_eq_of_lt l'] at this
  cases y; cases y'; exact Lt.mk.injEq .. ▸ ⟨(a o h' h).antisymm (a o' h h'), h.1.symm.trans h'.1, this⟩
theorem nil_ne {r' r : LtJ g δ J} (h : m.nil B μ r' r ≠ 0) : ∃ x ∈ m, x.2.2.Has r'.1 ∧ x.2.1.Has r.1 ∧ r'.2 = Fin.ofNat J x.2.2.c ∧ r.2 = Fin.ofNat J x.2.1.c := by
  induction m with
  | nil => exact (h rfl).elim
  | cons x m k =>
    by_cases a : x.2.2.Has r'.1 ∧ x.2.1.Has r.1 ∧ r'.2 = Fin.ofNat J x.2.2.c ∧ r.2 = Fin.ofNat J x.2.1.c
    · exact ⟨x, List.mem_cons_self, a⟩
    · rw [nil_cons, Matrix.add_apply, Matrix.smul_apply, arr, if_neg a, _root_.smul_zero, zero_add] at h
      exact let ⟨y, p, q⟩ := k h; ⟨y, List.mem_cons_of_mem _ p, q⟩
theorem nil_mul (i : m.LettersInRange δ J) (i' : m'.LettersInRange δ J) (h : ∀ x ∈ m', ∀ x' ∈ m, x.2.2 ≠ x'.2.1) :
    (m.nil B μ * m'.nil B' μ' : Matrix (LtJ g δ J) _ S) = 0 := by
  ext r r'
  refine Finset.sum_eq_zero fun s _ => by_contra fun n => ?_
  obtain ⟨x, a, -, b, -, d⟩ := nil_ne (left_ne_zero_of_mul n)
  obtain ⟨y, a', b', -, d', -⟩ := nil_ne (right_ne_zero_of_mul n)
  exact h y a' x a (Lt.eq_of (i' y a').2.1 (i x a).1 (i' y a').2.2.2 (i x a).2.2.1 b' b (d'.symm.trans d))
theorem sh_mul (i : m.LettersInRange δ J) (i' : m'.LettersInRange δ J) (h : ∀ x ∈ m', ∀ x' ∈ m, x.2.2 ≠ x'.2.1) :
    (m.sh B μ * m'.sh B' μ' : Aff (LtJ g δ J) C S) = .lin (1 + (m.nil B μ + m'.nil B' μ')) := by
  rw [SignedMove.sh, SignedMove.sh, ← map_mul, add_mul, mul_add, mul_add, nil_mul i i' h]; congr 1; simp only [one_mul, mul_one]; abel
theorem sh_add (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ J) : (m.sh B (μ + μ') : Aff (LtJ g δ J) C S) = m.sh B μ * m.sh B μ' := by
  rw [sh_mul i i fun x a => (o.2.2 x a).2.2.2.1, ← nil_add]; rfl
theorem sh_unit (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ J) : IsUnit (m.sh B μ : Aff (LtJ g δ J) C S) :=
  ⟨⟨m.sh B μ, m.sh B (-μ), by rw [← sh_add o i, add_neg_cancel, sh_zero], by rw [← sh_add o i, neg_add_cancel, sh_zero]⟩, rfl⟩
theorem sh_comm (i : m.LettersInRange δ J) (i' : m'.LettersInRange δ J) (h : ∀ x ∈ m ++ m', ∀ x' ∈ m ++ m', x.2.2 ≠ x'.2.1) :
    Commute (m.sh B μ : Aff (LtJ g δ J) C S) (m'.sh B' μ') := by
  rw [Commute, SemiconjBy, sh_mul i i' fun x a y b => h x (by simp [a]) y (by simp [b]), sh_mul i' i fun x a y b => h x (by simp [a]) y (by simp [b]),
    add_comm (m.nil B μ)]
theorem SignedMove.IsAdmissibleMove.left (o : (m ++ m').IsAdmissibleMove δ) (n : m ≠ []) : m.IsAdmissibleMove δ := ⟨n, (List.map_append ▸ o.2.1).of_append_left, fun x a =>
  let ⟨p, q, r, s, t⟩ := o.2.2 x (by simp [a]); ⟨p, q, r, fun y b => s y (by simp [b]), t⟩⟩
theorem SignedMove.IsAdmissibleMove.right (o : (m ++ m').IsAdmissibleMove δ) (n : m' ≠ []) : m'.IsAdmissibleMove δ := ⟨n, (List.map_append ▸ o.2.1).of_append_right, fun x a =>
  let ⟨p, q, r, s, t⟩ := o.2.2 x (by simp [a]); ⟨p, q, r, fun y b => s y (by simp [b]), t⟩⟩
theorem fill_of_update {r r' : LetterRow g δ} {s a} (h : r'.1 s = none) (e : r.1 = Function.update r'.1 s (some a)) : fill μ r r' = μ a ∧ fill μ' r' r = 0 := by
  refine ⟨(Finset.sum_eq_single s (fun t _ n => Finset.sum_eq_zero fun b _ => if_neg fun k => ?_) (by simp)).trans
    ((Finset.sum_eq_single a (fun b _ n => if_neg fun k => n ?_) (by simp)).trans (if_pos ⟨h, e⟩)),
    Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun b _ => if_neg fun k => ?_⟩
  · have := congrFun (e.symm.trans k.2) t; simp [n, k.1] at this
  · simpa using congrFun (k.2.symm.trans e) s
  · have := congrFun k.2 s
    by_cases q : s = t
    · subst q; simp [h] at this
    · simp [h, q, e] at this
theorem nil_read (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ J) (u : IsUnit B) {x} (a : x ∈ m) (h : ∀ r' r : LtJ g δ J, x.2.2.Has r'.1 → x.2.1.Has r.1 →
    r'.2 = Fin.ofNat J x.2.2.c → r.2 = Fin.ofNat J x.2.1.c → m.nil B μ r' r = 0) : μ = 0 := by
  have k : ∀ r' r : LetterRow g δ, x.2.2.Has r' → x.2.1.Has r → fill μ r' r + fill (μ ᵥ* B.map (↑)) r r' = 0 := fun r' r p q => by
    obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem a
    have z : ∀ m₀ : SignedMove, (∀ y ∈ m₀, y ∈ m₁ ++ x :: m₂ ∧ y.2 ≠ x.2) → m₀.nil B μ ((r', Fin.ofNat J x.2.2.c) : LtJ g δ J) (r, Fin.ofNat J x.2.1.c) = 0 :=
      fun m₀ w => by_contra fun n => let ⟨y, b, c₁, c₂, c₃, c₄⟩ := nil_ne n; have v := i y (w y b).1; have v' := i x a
        (w y b).2 (Prod.ext (Lt.eq_of v.1 v'.1 v.2.2.1 v'.2.2.1 c₂ q c₄.symm) (Lt.eq_of v.2.1 v'.2.1 v.2.2.2 v'.2.2.2 c₁ p c₃.symm))
    have n := o.2.1
    rw [List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons, ← List.map_append] at n
    have := h (r', Fin.ofNat J x.2.2.c) (r, Fin.ofNat J x.2.1.c) p q rfl rfl
    rw [nil_append, nil_cons, Matrix.add_apply, Matrix.add_apply, z m₁ fun y b => ⟨by simp [b], fun e => n.1 (e ▸ List.mem_map_of_mem (by simp [b]))⟩,
      z m₂ fun y b => ⟨by simp [b], fun e => n.1 (e ▸ List.mem_map_of_mem (by simp [b]))⟩, zero_add, add_zero, Matrix.smul_apply, arr,
      if_pos ⟨p, q, rfl, rfl⟩] at this
    exact (o.2.2 x a).1.smul_eq_zero.1 this
  have w : ∀ (y y' : Lt) (b : Fin (g + g)), y.IsAdmissibleLetter₃ δ → y'.IsAdmissibleLetter₃ δ → y.i = y'.i + 1 → ∃ (r r' : LetterRow g δ) (s : _), y.Has r ∧ y'.Has r' ∧ r'.1 s = none ∧
      r.1 = Function.update r'.1 s (some b) := fun y y' b p q e =>
    ⟨(fun s => if (s : ℕ) < y.i then some b else none, ⟨y.a, Nat.lt_succ_of_le p.2⟩), (fun s => if (s : ℕ) < y'.i then some b else none, ⟨y'.a, Nat.lt_succ_of_le q.2⟩),
      ⟨y'.i, by have := p.1; omega⟩, ⟨rfl, fun s => by by_cases t : (s : ℕ) < y.i <;> simp [t]⟩, ⟨rfl, fun s => by by_cases t : (s : ℕ) < y'.i <;> simp [t]⟩,
      by simp, funext fun s => by
        simp only [Function.update_apply, Fin.ext_iff, e]; split_ifs <;> first | rfl | omega⟩
  obtain ⟨-, p, q, -, e | e⟩ := o.2.2 x a
  · ext b
    obtain ⟨r, r', s, c₁, c₂, c₃, c₄⟩ := w _ _ b q p e.1
    simpa [(fill_of_update (μ := μ) (μ' := μ) c₃ c₄).1, (fill_of_update (μ := μ) c₃ c₄).2] using k _ _ c₁ c₂
  · refine (vecMul_injective_of_isUnit (u.map (Int.castRingHom S).mapMatrix)) ((funext fun b => ?_).trans (zero_vecMul _).symm)
    obtain ⟨r, r', s, c₁, c₂, c₃, c₄⟩ := w _ _ b p q e.1.symm
    have := k _ _ c₂ c₁
    rwa [(fill_of_update (μ' := μ) c₃ c₄).1, (fill_of_update (μ := μ) c₃ c₄).2, zero_add] at this
theorem sh_inj (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ J) (u : IsUnit B) (h : (m.sh B μ : Aff (LtJ g δ J) C S) = 1) : μ = 0 :=
  let ⟨x, a⟩ := List.exists_mem_of_ne_nil _ o.1
  nil_read o i u a fun r' r _ _ _ _ => by rw [show m.nil B μ = 0 from add_eq_left.1 (congrArg Aff.a h)]; rfl
end
theorem coe_toUnit_of_isUnit {M : Type} [Monoid M] {a : M} (h : IsUnit a) : (PeriodBoundGradedLattices.unitOrOne₂ a : M) = a := by rw [PeriodBoundGradedLattices.unitOrOne₂, dif_pos h]; rfl
theorem toUnit_semiconj {M : Type} [Monoid M] {a a' h : M} (u : IsUnit h) (e : a * h = h * a') : PeriodBoundGradedLattices.unitOrOne₂ a * PeriodBoundGradedLattices.unitOrOne₂ h = PeriodBoundGradedLattices.unitOrOne₂ h * PeriodBoundGradedLattices.unitOrOne₂ a' := by
  have i : IsUnit a ↔ IsUnit a' := by
    obtain ⟨h, rfl⟩ := u
    rw [← Units.isUnit_mul_units a h, e, Units.isUnit_units_mul]
  by_cases k : IsUnit a
  · exact Units.ext (by simp only [Units.val_mul, coe_toUnit_of_isUnit k, coe_toUnit_of_isUnit u, coe_toUnit_of_isUnit (i.1 k), e])
  · rw [PeriodBoundGradedLattices.unitOrOne₂, dif_neg k, PeriodBoundGradedLattices.unitOrOne₂.eq_1 a', dif_neg (mt i.2 k), one_mul, mul_one]
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable {c : Cx A Φ K l k δ Ax} {R R' : Type} [CommRing R] [CommRing R'] {j : ℕ} {v : Win c.F}
theorem mv_in {m : SignedMove} (o : m.IsAdmissibleMove δ) : ∀ᶠ j in c.UU, m.LettersInRange δ (c.J j) :=
  (c.J_top.eventually_gt_atTop (m.map fun x => x.2.1.c + x.2.2.c).sum).mono fun _ h x a => by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x : ℤ × Lt × Lt => x.2.1.c + x.2.2.c) a)
    exact ⟨(o.2.2 x a).2.1, (o.2.2 x a).2.2.1, by omega, by omega⟩
theorem E_unit (c : Cx A Φ K l k δ Ax) : IsUnit Φ.E := let ⟨z, _⟩ := c.Z_finite_nonempty_le.2.1; let ⟨Θ, _, e, _⟩ := c.std.2.1.klein _ z.2; e ▸ Θ.unit
theorem permutationMatrix_mul_eq (h h' : c.AffineMapsAtLevel j) : c.pm R h' * c.pm R h = mx R fun x => (c.eF j).symm (c.eF j x * (PeriodBoundGradedLattices.unitOrOne₂ h * PeriodBoundGradedLattices.unitOrOne₂ h')) := by
  simp [pm, Vl.functionMatrix_mul₂, mul_assoc]
theorem permutationMatrix_mul_of_isUnit {h h' : c.AffineMapsAtLevel j} (u : IsUnit h) (u' : IsUnit h') : c.pm R (h * h') = c.pm R h' * c.pm R h := by
  rw [permutationMatrix_mul_eq, pm, show PeriodBoundGradedLattices.unitOrOne₂ (h * h') = PeriodBoundGradedLattices.unitOrOne₂ h * PeriodBoundGradedLattices.unitOrOne₂ h' from Units.ext (by simp only [Units.val_mul, coe_toUnit_of_isUnit u, coe_toUnit_of_isUnit u', coe_toUnit_of_isUnit (u.mul u')])]
theorem pm_one : c.pm R (1 : c.AffineMapsAtLevel j) = 1 := by
  rw [pm, show PeriodBoundGradedLattices.unitOrOne₂ (1 : c.AffineMapsAtLevel j) = 1 from Units.ext (coe_toUnit_of_isUnit isUnit_one)]; simpa using Vl.functionMatrix_id₃
theorem permutationMatrix_conj {a a' h : c.AffineMapsAtLevel j} (u : IsUnit h) (e : a * h = h * a') : c.pm R h * c.pm R a = c.pm R a' * c.pm R h := by rw [permutationMatrix_mul_eq, permutationMatrix_mul_eq, toUnit_semiconj u e]
theorem permutationMatrix_map (f : R →+* R') (h : c.AffineMapsAtLevel j) : (c.pm R h).map f = c.pm R' h := by ext; simp [pm, mx, apply_ite f]
theorem isUnit_permutationMatrix (h : c.AffineMapsAtLevel j) : IsUnit (c.pm R h) := .of_mul_eq_one (c.pm R (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹.1) (by
  rw [permutationMatrix_mul_eq, show PeriodBoundGradedLattices.unitOrOne₂ (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹.1 = (PeriodBoundGradedLattices.unitOrOne₂ h)⁻¹ from Units.ext (coe_toUnit_of_isUnit (Units.isUnit _))]; simpa using Vl.functionMatrix_id₃)
theorem affineActionMatrix_mul (h h' : c.LevelAffineMap j R) : tq v j (h * h') = tq v j h' * tq v j h := Rc.affM_mul v j (fun _ => h) fun _ => h'
theorem affineActionMatrix_one : tq v j (1 : c.LevelAffineMap j R) = 1 := Rc.affM_one v j
theorem affineActionMatrix_map (f : R →+* R') (h : c.LevelAffineMap j R) : (tq v j h).map f = tq v j (Aff.map f h) := Rc.affM_map v j f _
theorem isUnit_affineActionMatrix {h : c.LevelAffineMap j R} (u : IsUnit h) : IsUnit (tq v j h) := .of_mul_eq_one (tq v j u.unit⁻¹.1) (by rw [← affineActionMatrix_mul, u.val_inv_mul, affineActionMatrix_one])
end Cx

end TranscendenceDegreeOne.E
