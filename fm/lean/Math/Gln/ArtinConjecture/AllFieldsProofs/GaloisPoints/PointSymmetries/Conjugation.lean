import Gln.ArtinConjecture.AllFields.GaloisPoints.FreePoints

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSymm
open ArtinAllFields ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Finset Matrix
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (t : Fin n → R) {s : Bool}

theorem minor_isUnit (ht : ∀ j, t j ∈ Ring.jacobson R) {y : Mat n R} (hy : IsUnit (Ot.of t y)) (j : Fin n) :
    IsUnit (minor t j y) := by
  obtain ⟨v, hv⟩ := hy
  have e : triangularAlgebraMul t y ((Ot.of t).symm v.inv) = 1 := by
    have := congrArg (Ot.of t).symm v.val_inv
    rw [Ot.symm_mul, Ot.symm_one, hv] at this
    simpa using this
  have := minor_algebraMul_eq_mul_add_defect t j y ((Ot.of t).symm v.inv)
  rw [e, minor_one] at this
  refine isUnit_of_mul_isUnit_left (y := minor t j ((Ot.of t).symm v.inv)) ?_
  have e' : minor t j y * minor t j ((Ot.of t).symm v.inv) = t j * -defect t j y ((Ot.of t).symm v.inv) + 1 := by
    linear_combination -this
  rw [e']
  have hj : t j * -defect t j y ((Ot.of t).symm v.inv) ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rw [Ideal.jacobson_bot]; exact Ideal.mul_mem_right _ _ (ht j)
  simpa using Ideal.mem_jacobson_bot.1 hj 1

theorem exists_right_inv (g : El n R) {y' : Mat n R} (e : triangularAlgebraMul t g.y y' = 1) (ha : ∀ j, IsUnit (g.a t j)) :
    ∃ h : El n R, h.y = y' ∧ groupLaw₂ t g h = 1 := by
  choose c hc using fun j => (ha j).exists_left_inv
  refine ⟨⟨y', fun j => -(c j) * (defect t j g.y y' + g.e j * minor t j y')⟩, rfl, El.ext e (funext fun j => ?_)⟩
  have := hc j
  simp only [groupLaw₂, El.a, El.one_e, Pi.zero_apply] at this ⊢
  linear_combination -(defect t j g.y y' + g.e j * minor t j y') * this

theorem isUnit_of_isUnit_components (g : El n R) (hy : IsUnit (Ot.of t g.y)) (ha : ∀ j, IsUnit (g.a t j)) : IsUnit (TriangularMonoid.of t g) := by
  obtain ⟨v, hv⟩ := hy
  have e : triangularAlgebraMul t g.y ((Ot.of t).symm v.inv) = 1 := by
    have := congrArg (Ot.of t).symm v.val_inv
    rw [Ot.symm_mul, Ot.symm_one, hv] at this
    simpa using this
  have e' : triangularAlgebraMul t ((Ot.of t).symm v.inv) g.y = 1 := by
    have := congrArg (Ot.of t).symm v.inv_val
    rw [Ot.symm_mul, Ot.symm_one, hv] at this
    simpa using this
  obtain ⟨h, hh, gh⟩ := exists_right_inv t g e ha
  have ah : ∀ j, g.a t j * h.a t j = 1 := fun j => by rw [← a_groupMul, gh, a_one]
  obtain ⟨k, -, hk⟩ := exists_right_inv t h (hh ▸ e') fun j => IsUnit.of_mul_eq_one (g.a t j) (by rw [mul_comm]; exact ah j)
  have : k = g := by rw [← one_groupMul t k, ← gh, groupMul_assoc, hk, groupMul_one]
  exact ⟨⟨TriangularMonoid.of t g, TriangularMonoid.of t h, gh, this ▸ hk⟩, rfl⟩

theorem exists_inv {g : El n R} (h : IsUnit (TriangularMonoid.of t g)) : ∃ g', groupLaw₂ t g g' = 1 ∧ groupLaw₂ t g' g = 1 :=
  let ⟨v, hv⟩ := h; ⟨(TriangularMonoid.of t).symm v.inv, by have := v.val_inv; rw [hv] at this; exact this,
    by have := v.inv_val; rw [hv] at this; exact this⟩

theorem exists_inv_conj (ht : ∀ j, t j ∈ Ring.jacobson R) {u : Mat n R} (hu : IsUnit (Ot.of t u)) :
    ∃ g', groupLaw₂ t ⟨u, 0⟩ g' = 1 ∧ groupLaw₂ t g' ⟨u, 0⟩ = 1 :=
  exists_inv t (isUnit_of_isUnit_components t ⟨u, 0⟩ hu fun j => by simpa [El.a] using minor_isUnit t ht hu j)

theorem uni_isUnit {k : Mat n R} (hk : IsUni s k) : IsUnit (Ot.of t k) := by
  obtain ⟨-, a, c⟩ := hk.uinv t
  refine ⟨⟨Ot.of t k, Ot.of t (uinv t k), ?_, ?_⟩, rfl⟩
  · exact congrArg (fun g : El n R => Ot.of t g.y) c
  · exact congrArg (fun g : El n R => Ot.of t g.y) a

theorem isCont_twistedMul {A X : Type} [CommRing A] [Algebra A R] [TopologicalSpace X] {y z : X → Mat n R}
    (hy : ∀ i k, IsCont A fun x => y x i k) (hz : ∀ i k, IsCont A fun x => z x i k) (i k) :
    IsCont A fun x => triangularAlgebraMul t (y x) (z x) i k :=
  (IsCont.sum Finset.univ fun m _ => ((IsCont.const (cst t i m k)).mul (hy i m)).mul (hz m k)).congr fun _ => rfl

theorem isCont_groupMul {A X : Type} [CommRing A] [Algebra A R] [TopologicalSpace X] {g h : X → El n R}
    (gy : ∀ i k, IsCont A fun x => (g x).y i k) (ge : ∀ j, IsCont A fun x => (g x).e j)
    (hy : ∀ i k, IsCont A fun x => (h x).y i k) (he : ∀ j, IsCont A fun x => (h x).e j) :
    (∀ i k, IsCont A fun x => (groupLaw₂ t (g x) (h x)).y i k) ∧ ∀ j, IsCont A fun x => (groupLaw₂ t (g x) (h x)).e j := by
  refine ⟨isCont_twistedMul t gy hy, fun j => ?_⟩
  have hb {y : X → Mat n R} (c : ∀ i k, IsCont A fun x => y x i k) (i k) : IsCont A fun x => blk t j (y x) i k :=
    (IsCont.const _).mul (c i.1 k.1)
  have hm {y : X → Mat n R} (c : ∀ i k, IsCont A fun x => y x i k) : IsCont A fun x => minor t j (y x) :=
    IsCont.det (hb c)
  have hc (i k) : IsCont A fun x => cross t j (g x).y (h x).y i k :=
    (IsCont.sum Finset.univ fun (m : {m : Fin (n + 1) // ¬ j.1 < m.1}) _ =>
      ((IsCont.const (wt (Function.update t j 1) i.1 m.1)).mul (gy i.1 m.1)).mul (hy m.1 k.1)).congr fun _ => rfl
  have hbb (i k) : IsCont A fun x => (blk t j (g x).y * blk t j (h x).y) i k :=
    (IsCont.sum Finset.univ fun (m : {m : Fin (n + 1) // j.1 < m.1}) _ => (hb gy i m).mul (hb hy m k)).congr fun _ => rfl
  let ev : Polynomial R →ₗ[R] R :=
    { toFun := fun P => P.divX.eval (t j)
      map_add' := fun P Q => by simp [Polynomial.divX_add]
      map_smul' := fun r P => by
        show _ = r • _
        rw [Polynomial.smul_eq_C_mul, Polynomial.divX_C_mul, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul] }
  have hd : IsCont A fun x => defect t j (g x).y (h x).y := by
    refine (IsCont.map (IsCont.det (f := fun x => Matrix.of fun i k => Polynomial.C ((blk t j (g x).y * blk t j (h x).y) i k) +
      Polynomial.X * Polynomial.C (cross t j (g x).y (h x).y i k)) fun i k => ?_) (ev.restrictScalars A)).congr fun _ => rfl
    exact ((hbb i k).map ((Polynomial.CAlgHom (A := R) (R := R)).toLinearMap.restrictScalars A)).add
      ((IsCont.const Polynomial.X).mul ((hc i k).map ((Polynomial.CAlgHom (A := R) (R := R)).toLinearMap.restrictScalars A)))
  exact ((hd.add ((hm gy).mul (he j))).add ((ge j).mul (hm hy))).sub (((IsCont.const _).mul (ge j)).mul (he j))

theorem toMat_blockTri {y : Mat n R} (h : y ∈ tri n R s) :
    if s then (toMat t y).BlockTriangular id else (toMat t y).BlockTriangular OrderDual.toDual := by
  cases s
  · exact fun i k o => by rw [toMat_apply, h i k (by simpa [Out] using o), mul_zero]
  · exact fun i k o => by rw [toMat_apply, h i k (by simpa [Out] using o), mul_zero]

theorem tri_inv {β β' : Mat n R} (hb : β ∈ tri n R s) (e : triangularAlgebraMul t β β' = 1) (e' : triangularAlgebraMul t β' β = 1) :
    β' ∈ tri n R s := by
  have hd : IsUnit (toMat t β).det := by
    refine isUnit_of_mul_isUnit_left (y := (toMat t β').det) ?_
    rw [← Matrix.det_mul, ← toMat_orderMul, e, toMat_one, Matrix.det_one]
    exact isUnit_one
  have dd : (toMat t β).det = β.det := by
    cases s
    · rw [det_of_isLowerTriangular _ (toMat_blockTri t hb), det_of_isLowerTriangular β fun i k o => hb i k (by simpa [Out] using o)]
      simp [toMat_apply]
    · rw [det_of_isUpperTriangular (toMat_blockTri t hb), det_of_isUpperTriangular (M := β) fun i k o => hb i k (by simpa [Out] using o)]
      simp [toMat_apply]
  have := invertibleOfIsUnitDet β (dd ▸ hd)
  have hi : β⁻¹ ∈ tri n R s := by
    cases s
    · exact fun i k o => (blockTriangular_inv_of_blockTriangular (b := OrderDual.toDual) fun i k o => hb i k (by simpa [Out] using o)) (by simpa [Out] using o)
    · exact fun i k o => (blockTriangular_inv_of_blockTriangular (b := id) fun i k o => hb i k (by simpa [Out] using o)) (by simpa [Out] using o)
  have : β' = β⁻¹ := by
    rw [← orderMul_one t β', ← Matrix.mul_nonsing_inv β (dd ▸ hd), ← triangularAlgebraMul_eq_mul_of_triangular t hb hi, ← orderMul_assoc, e', one_orderMul]
  exact this ▸ hi

theorem conj_tri {B B' L : El n R} (hB : B.y ∈ tri n R s) (e : groupLaw₂ t B B' = 1) (e' : groupLaw₂ t B' B = 1)
    (hL : L.y ∈ tri n R s) : (groupLaw₂ t (groupLaw₂ t B L) B').y ∈ tri n R s ∧
      (∀ i, (groupLaw₂ t (groupLaw₂ t B L) B').y i i = L.y i i) ∧
      (L.e = 0 → (∀ i, L.y i i = 1) → (groupLaw₂ t (groupLaw₂ t B L) B').e = 0) := by
  have hB' : B'.y ∈ tri n R s := tri_inv t hB (congrArg El.y e) (congrArg El.y e')
  obtain ⟨hBL, dBL⟩ := triangularAlgebraMul_mem_triangular t hB hL
  obtain ⟨hBLB, obj59⟩ := triangularAlgebraMul_mem_triangular t hBL hB'
  have d1 (i) : B.y i i * B'.y i i = 1 := by
    rw [← (triangularAlgebraMul_mem_triangular t hB hB').2 i, show triangularAlgebraMul t B.y B'.y = 1 from congrArg El.y e]; simp
  refine ⟨hBLB, fun i => ?_, fun le ld => funext fun j => ?_⟩
  · simp only [groupMul_y_eq_algebraMul]; rw [obj59, dBL]; linear_combination L.y i i * d1 i
  · have := congrFun (congrArg El.e e) j
    have m : minor t j (triangularAlgebraMul t B.y L.y) = minor t j B.y := by
      rw [minor_tri t hBL, minor_tri t hB]; simp [dBL, ld]
    have m' : minor t j L.y = 1 := by rw [minor_tri t hL]; simp [ld]
    simp only [groupLaw₂, defect_tri t hB hB', defect_tri t hB hL, defect_tri t hBL hB', El.one_e, Pi.zero_apply, m, m', le] at this ⊢
    linear_combination this

theorem conj_mon {M : Type} [Monoid M] {K Ki U Ui O Oi : M} (ik : K * Ki = 1) (ki : Ki * K = 1) (hU : U * Ui = 1) (hU' : Ui * U = 1)
    (io : O * Oi = 1) (oi : Oi * O = 1) : (Ki * U * O) * (Oi * Ui * K) = 1 ∧ (Oi * Ui * K) * (Ki * U * O) = 1 ∧
      ∀ x, Ki * (U * x * Ui) * K = (Ki * U * O) * (Oi * x * O) * (Oi * Ui * K) := by
  let k : Mˣ := ⟨K, Ki, ik, ki⟩
  let w : Mˣ := ⟨U, Ui, hU, hU'⟩
  let o : Mˣ := ⟨O, Oi, io, oi⟩
  refine ⟨?_, ?_, fun x => ?_⟩
  · show (↑k⁻¹ : M) * ↑w * ↑o * (↑o⁻¹ * ↑w⁻¹ * ↑k) = 1
    simp [mul_assoc]
  · show (↑o⁻¹ : M) * ↑w⁻¹ * ↑k * (↑k⁻¹ * ↑w * ↑o) = 1
    simp [mul_assoc]
  · show (↑k⁻¹ : M) * (↑w * x * ↑w⁻¹) * ↑k = ↑k⁻¹ * ↑w * ↑o * (↑o⁻¹ * x * ↑o) * (↑o⁻¹ * ↑w⁻¹ * ↑k)
    simp [mul_assoc]

theorem gmul_conj_factorization {K Ki U Ui O Oi : El n R} (ik : groupLaw₂ t K Ki = 1) (ki : groupLaw₂ t Ki K = 1) (hU : groupLaw₂ t U Ui = 1)
    (hU' : groupLaw₂ t Ui U = 1) (io : groupLaw₂ t O Oi = 1) (oi : groupLaw₂ t Oi O = 1) :
    groupLaw₂ t (groupLaw₂ t (groupLaw₂ t Ki U) O) (groupLaw₂ t (groupLaw₂ t Oi Ui) K) = 1 ∧
    groupLaw₂ t (groupLaw₂ t (groupLaw₂ t Oi Ui) K) (groupLaw₂ t (groupLaw₂ t Ki U) O) = 1 ∧
      ∀ x, groupLaw₂ t (groupLaw₂ t Ki (groupLaw₂ t (groupLaw₂ t U x) Ui)) K =
        groupLaw₂ t (groupLaw₂ t (groupLaw₂ t (groupLaw₂ t Ki U) O) (groupLaw₂ t (groupLaw₂ t Oi x) O)) (groupLaw₂ t (groupLaw₂ t Oi Ui) K) :=
  conj_mon (M := TriangularMonoid t) ik ki hU hU' io oi

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Frame F} {S : F.Lev}
  {A : Type} [CommRing A] [Algebra A R] {P : GPt F n R}

open Classical in
set_option maxHeartbeats 1000000 in
theorem exists_conj (h : IsFlagged S A P) (ht : ∀ j, P.t j ∈ Ring.jacobson R) {u} (hu : IsUnit (Ot.of P.t u)) :
    ∃ P' : GPt F n R, P'.t = P.t ∧ (∀ g, groupLaw₂ P.t (P'.x g) ⟨u, 0⟩ = groupLaw₂ P.t ⟨u, 0⟩ (P.x g)) ∧
      (∀ v, Wild v → ∃ β ∈ tri n R (up v), triangularAlgebraMul P.t u (P.k v) = triangularAlgebraMul P.t (P'.k v) β) ∧ P'.η = P.η ∧
      (∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, P'.δ v i g = P.δ v i g) ∧
      IsFlagged S A P' ∧ ∀ b, IsPt b S A P → IsPt b S A P' := by
  obtain ⟨U', hU, hU'⟩ := exists_inv_conj P.t ht hu
  have hv (v : F.Prime) : ∃ k', IsUni (!up v) k' ∧ (¬ Wild v → k' = 1) ∧
      (Wild v → ∃ β ∈ tri n R (up v), triangularAlgebraMul P.t u (P.k v) = triangularAlgebraMul P.t k' β) := by
    by_cases w : Wild v
    · obtain ⟨k', hk, β, hβ, e⟩ := exists_luDecomposition P.t ht (up v) (y := triangularAlgebraMul P.t u (P.k v))
        (by rw [Ot.of_algebraMul]; exact hu.mul (uni_isUnit P.t (h.uni v)))
      exact ⟨k', hk, fun a => absurd w a, fun _ => ⟨β, hβ, e⟩⟩
    · exact ⟨1, ⟨fun i k o => Matrix.one_apply_ne (by rintro rfl; simp [Out] at o), fun i => Matrix.one_apply_eq i⟩, fun _ => rfl, fun a => absurd a w⟩
  choose k' hk hk1 hkβ using hv
  let P' : GPt F n R := ⟨P.t, fun g => groupLaw₂ P.t (groupLaw₂ P.t ⟨u, 0⟩ (P.x g)) U', k', P.η⟩
  have L (v) (w : Wild v) : ∃ B B' : El n R, B.y ∈ tri n R (up v) ∧ groupLaw₂ P.t B B' = 1 ∧ groupLaw₂ P.t B' B = 1 ∧
      ∀ g, P'.loc v g = groupLaw₂ P.t (groupLaw₂ P.t B (P.loc v g)) B' := by
    obtain ⟨β, hβ, e⟩ := hkβ v w
    obtain ⟨-, ki, ik⟩ := (hk v).uinv P.t
    obtain ⟨-, oi, io⟩ := (h.uni v).uinv P.t
    obtain ⟨e1, e2, e3⟩ := gmul_conj_factorization P.t ik ki hU hU' io oi
    refine ⟨_, _, ?_, e1, e2, fun g => e3 (P.x g)⟩
    simp only [groupMul_y_eq_algebraMul]
    rw [orderMul_assoc, e, ← orderMul_assoc, show triangularAlgebraMul P.t (uinv P.t (k' v)) (k' v) = 1 from congrArg El.y ki, one_orderMul]
    exact hβ
  have hδ (v) (w : Wild v) (g) (d : g ∈ Dec v) (i) : P'.δ v i g = P.δ v i g := by
    obtain ⟨B, B', hB, e, e', hl⟩ := L v w
    rw [GPt.δ, hl]; exact (conj_tri P.t hB e e' (h.tri v w g d)).2.1 i
  have hf : IsFlagged S A P' := by
    refine { one := ?_, mul := fun g g' => ?_, cont_y := ?_, cont_e := ?_, unr := fun g m => ?_, uni := hk, k_tame := hk1,
             tri := fun v w g d => ?_, tors := fun v w g d => ?_ }
    · simp [P', h.one, hU]
    · show groupLaw₂ P.t (groupLaw₂ P.t _ (P.x (g * g'))) U' = groupLaw₂ P.t (groupLaw₂ P.t (groupLaw₂ P.t _ (P.x g)) U') (groupLaw₂ P.t (groupLaw₂ P.t _ (P.x g')) U')
      rw [h.mul, groupMul_assoc P.t _ U', ← groupMul_assoc P.t U' (groupLaw₂ P.t _ _) U', ← groupMul_assoc P.t U' _ (P.x g'), hU', one_groupMul]
      simp only [groupMul_assoc]
    · have := isCont_groupMul P.t (A := A) (g := fun _ : F.G => (⟨u, 0⟩ : El n R)) (fun _ _ => .const _) (fun _ => .const _) h.cont_y h.cont_e
      exact (isCont_groupMul P.t (h := fun _ : F.G => U') this.1 this.2 (fun _ _ => .const _) fun _ => .const _).1
    · have := isCont_groupMul P.t (A := A) (g := fun _ : F.G => (⟨u, 0⟩ : El n R)) (fun _ _ => .const _) (fun _ => .const _) h.cont_y h.cont_e
      exact (isCont_groupMul P.t (h := fun _ : F.G => U') this.1 this.2 (fun _ _ => .const _) fun _ => .const _).2
    · simp [P', h.unr g m, hU]
    · obtain ⟨B, B', hB, e, e', hl⟩ := L v w
      rw [hl]; exact (conj_tri P.t hB e e' (h.tri v w g d)).1
    · obtain ⟨t1, t2⟩ := h.tors v w g d
      have dd : g ∈ Dec v := d.1
      obtain ⟨B, B', hB, e, e', hl⟩ := L v w
      refine ⟨fun i => (hδ v w g dd i).trans (t1 i), ?_⟩
      rw [hl]; exact (conj_tri P.t hB e e' (h.tri v w g dd)).2.2 t2 t1
  refine ⟨P', rfl, fun g => ?_, hkβ, rfl, hδ, hf, fun b hb => { toIsFlagged := hf, chart := fun v m => ?_, η_zero := hb.η_zero }⟩
  · show groupLaw₂ P.t (groupLaw₂ P.t (groupLaw₂ P.t ⟨u, 0⟩ (P.x g)) U') ⟨u, 0⟩ = _
    rw [groupMul_assoc P.t _ U', hU', groupMul_one]
  · have a : triangularAlgebraMul P.t u U'.y = 1 := congrArg El.y hU
    have a' : triangularAlgebraMul P.t U'.y u = 1 := congrArg El.y hU'
    let W : (Ot P.t)ˣ := ⟨Ot.of _ u, Ot.of _ U'.y, (Ot.of_algebraMul _ _ _).symm.trans (by rw [a]; rfl),
      (Ot.of_algebraMul _ _ _).symm.trans (by rw [a']; rfl)⟩
    apply (Ot.of P.t).injective
    simp only [P', groupMul_y_eq_algebraMul, Ot.of_algebraMul, hb.chart v m, map_add, orderPolyShift, map_sum, map_smul, Ot.of_opow, map_sub, Ot.of_one]
    show (W : Ot P.t) * _ * ↑W⁻¹ = 1 + ∑ i, P.η v i • ((W : Ot P.t) * _ * ↑W⁻¹ - 1) ^ (i : ℕ)
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_one, Units.mul_inv, mul_smul_comm, smul_mul_assoc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Units.conj_pow]
    simp [mul_sub, sub_mul]

theorem map_conj_eq {P' : GPt F n R} (f : R →+* R') {u : Mat n R} (hP : IsFlagged S A P) (hP' : IsFlagged S A P')
    (hu : u.map f = 1) (e1 : P'.t = P.t) (e2 : ∀ g, groupLaw₂ P.t (P'.x g) ⟨u, 0⟩ = groupLaw₂ P.t ⟨u, 0⟩ (P.x g))
    (e3 : ∀ v, Wild v → ∃ β ∈ tri n R (up v), triangularAlgebraMul P.t u (P.k v) = triangularAlgebraMul P.t (P'.k v) β) (e4 : P'.η = P.η) :
    P'.map f = P.map f := by
  have hU : El.map f ⟨u, 0⟩ = 1 := El.ext hu (funext fun _ => by simp)
  refine GPt.ext (congrArg (f ∘ ·) e1) (funext fun g => ?_) (funext fun v => ?_) (funext fun v => congrArg (f ∘ ·) (congrFun e4 v))
  · have := congrArg (El.map f) (e2 g)
    simpa [map_groupMul, hU] using this
  · by_cases w : Wild v
    · obtain ⟨β, hβ, e⟩ := e3 v w
      have uni {k : Mat n R} (hk : IsUni (!up v) k) : IsUni (!up v) (k.map f) :=
        ⟨fun i l o => by simp [hk.1 i l o], fun i => by simp [hk.2]⟩
      have hβ' : β.map f ∈ tri n R' (up v) := fun i l o => by simp [hβ i l o]
      have h1 : (1 : Mat n R') ∈ tri n R' (up v) := fun i l o => Matrix.one_apply_ne (by rintro rfl; simp [Out] at o)
      have := congrArg (fun y : Mat n R => y.map f) e
      simp only [map_orderMul, hu, one_orderMul] at this
      exact (luDecomposition_unique (f ∘ P.t) (uni (hP.uni v)) (uni (hP'.uni v)) h1 hβ' (by simp) (by rw [orderMul_one]; exact this)).symm
    · simp [hP.k_tame v w, hP'.k_tame v w]

open IsLocalRing in
theorem exists_loc_conj [IsCNL R] (h : IsLocPt b S P) {u : Mat n R} (hu : ∀ i l, (u - 1) i l ∈ maximalIdeal R) :
    ∃ P' : GPt F n R, P'.t = P.t ∧ (∀ g, groupLaw₂ P.t (P'.x g) ⟨u, 0⟩ = groupLaw₂ P.t ⟨u, 0⟩ (P.x g)) ∧
      (∀ v, Wild v → ∃ β ∈ tri n R (up v), triangularAlgebraMul P.t u (P.k v) = triangularAlgebraMul P.t (P'.k v) β) ∧ P'.η = P.η ∧
      (∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, P'.δ v i g = P.δ v i g) ∧ IsLocPt b S P' := by
  have jac : ∀ j, P.t j ∈ Ring.jacobson R := fun j => by
    rw [ringJacobson_eq_maximalIdeal]
    simpa [GPt.coord, Frame.o] using h.mem (.t j)
  have u1 : u.map (residue R) = 1 := by
    ext i l
    have := (residue_eq_zero_iff _).2 (hu i l)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    rcases eq_or_ne i l with rfl | h <;> simp [*]
  have hU : IsUnit (Ot.of P.t u) := by
    rw [Ot.isUnit_iff, ← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, u1, toMat_one, det_one]
    exact one_ne_zero
  obtain ⟨P', e1, e2, e3, e4, e5, hP', hPt⟩ := exists_conj h.toIsFlagged jac hU
  have eP : P'.map (residue R) = P.map (residue R) := map_conj_eq _ h.toIsFlagged hP' u1 e1 e2 e3 e4
  refine ⟨P', e1, e2, e3, e4, e5, hPt b h.toIsPt, h.p_mem, fun c => ?_⟩
  have e : residue R (P'.coord c) = residue R (P.coord c) := by simpa using congrArg (fun Q => GPt.coord Q c) eP
  have := h.mem c
  rw [← mem_maximalIdeal, ← residue_eq_zero_iff, map_sub] at this ⊢
  rwa [e]

end ArtinAllFieldsProofs.YSymm
