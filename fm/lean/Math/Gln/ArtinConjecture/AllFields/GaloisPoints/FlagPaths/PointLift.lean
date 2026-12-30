import Gln.ArtinConjecture.AllFields.GaloisPoints.Restriction
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.Gal.FlagPaths
open ArtinSoluble ArtinSoluble.CA IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {A R : Type} [CommRing A] [CommRing R] {q t : A} {x y z : Mat n A} {sd : Bool}

def MatrixCongruent₃ (q : A) (x y : Mat n A) : Prop := ∀ i l, q ∣ x i l - y i l
abbrev md (q : A) : A →+* A ⧸ Ideal.span {q} := Ideal.Quotient.mk _
theorem mod_eq_iff_dvd_sub {a b} : md q a = md q b ↔ q ∣ a - b := Ideal.Quotient.eq.trans Ideal.mem_span_singleton
theorem cg_iff : MatrixCongruent₃ q x y ↔ (md q).mapMatrix x = (md q).mapMatrix y := (forall₂_congr fun _ _ => mod_eq_iff_dvd_sub.symm).trans (Matrix.ext_iff (M := x.map _) (N := y.map _))
theorem MatrixCongruent₃.mono (h : MatrixCongruent₃ q x y) (d : t ∣ q) : MatrixCongruent₃ t x y := fun i l => d.trans (h i l)
theorem MatrixCongruent₃.trans (h : MatrixCongruent₃ q x y) (k : MatrixCongruent₃ q y z) : MatrixCongruent₃ q x z := cg_iff.2 ((cg_iff.1 h).trans (cg_iff.1 k))
theorem MatrixCongruent₃.map (h : MatrixCongruent₃ q x y) (f : A →+* R) : MatrixCongruent₃ (f q) (f.mapMatrix x) (f.mapMatrix y) := fun i l => by simpa using map_dvd f (h i l)
theorem MatrixCongruent₃.eq (h : MatrixCongruent₃ q x y) {f : A →+* R} (e : f q = 0) : x.map f = y.map f := Matrix.ext fun i l => by simpa [e, sub_eq_zero] using h.map f i l

theorem wt_dvd (t : A) (i l) : wt (fun _ : Fin n => t) i l ∣ t ^ n :=
  Fin.prod_const n t ▸ Finset.prod_dvd_prod_of_dvd _ _ fun _ _ => by split_ifs <;> simp
theorem MatrixCongruent₃.lift (h : MatrixCongruent₃ (t ^ (n + 1)) x (toMat (fun _ => t) y)) : ∃ z, MatrixCongruent₃ t z y ∧ toMat (fun _ => t) z = x := by
  choose c e using fun i l => (mul_dvd_mul_right (wt_dvd t i l) t).trans (pow_succ t n ▸ h i l)
  exact ⟨.of fun i l => y i l + t * c i l, fun _ _ => by simp, Matrix.ext fun i l => by
    rw [eq_add_of_sub_eq (e i l)]; simp only [toMat_apply, Matrix.of_apply]; ring⟩
theorem MatrixCongruent₃.minor {s : Fin n → A} (h : MatrixCongruent₃ q (toMat s x) (toMat s y)) (j) : q ∣ minor s j x - minor s j y := by
  simp only [← mod_eq_iff_dvd_sub, Gal.minor, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i l => mod_eq_iff_dvd_sub.2 (h i l))

theorem tri_map (h : x ∈ tri n A sd) (f : A →+* R) : x.map f ∈ tri n R sd := fun i l o => by simp [h i l o]
theorem uni_map (h : IsUni sd x) (f : A →+* R) : IsUni sd (x.map f) := ⟨tri_map h.1 f, by simp [h.2]⟩
theorem tri_diag (d) : Matrix.diagonal d ∈ tri n A sd := fun i l o => Matrix.diagonal_apply_ne _ (by rintro rfl; simp [Out] at o)
theorem uni_o (b : Frame F) (v) : IsUni (!up v) ((b.o n A).k v) :=
  ⟨fun i l o => by
    have : i ≠ l ∧ ¬ Out (up v) i l := by revert o; cases up v <;> simp [Out] <;> omega
    simp [Frame.o, this], by simp [Frame.o]⟩
theorem map_o (b : Frame F) (v) (f : A →+* R) : ((b.o n A).k v).map f = (b.o n R).k v := by ext; simp [Frame.o]
theorem uni_unit (h : IsUni sd x) (s) : IsUnit (Ot.of s x) :=
  ⟨⟨_, Ot.of s (uinv s x), congrArg El.y (h.uinv s).2.2, congrArg El.y (h.uinv s).2.1⟩, rfl⟩
theorem unit_map (f : A →+* R) (s) : IsUnit (Ot.of (f ∘ s) (x.map f)) ↔ IsUnit (f (toMat s x).det) := by
  rw [Ot.isUnit_iff, ← map_toMat, f.map_det]; rfl

theorem exists_flag [IsLocalRing A] (ht : t ∈ maximalIdeal A) {o : Mat n A} (ho : IsUni (!sd) o) {d} (hd : IsUnit d)
    (h : MatrixCongruent₃ (t ^ (n + 1)) x (toMat (fun _ => t) o * .diagonal d)) : ∃ k β, IsUni (!sd) k ∧ k.map (residue A) = o.map (residue A) ∧ β ∈ tri n A sd ∧
      IsUnit (toMat (fun _ => t) β).det ∧ toMat (fun _ => t) (triangularAlgebraMul (fun _ => t) k β) = x := by
  have e : toMat (fun _ => t) (.diagonal d) = .diagonal d := by ext i l; by_cases e : i = l <;> simp [toMat_apply, e]
  rw [← e, ← toMat_orderMul] at h
  obtain ⟨z, c, rfl⟩ := h.lift
  replace c := c.eq ((residue_eq_zero_iff _).2 ht)
  have u : IsUnit (Ot.of (fun _ => t) z) := by
    rw [Ot.isUnit_iff, ← isUnit_map_iff (residue A), ← unit_map, c, unit_map, isUnit_map_iff, ← Ot.isUnit_iff, Ot.of_algebraMul]
    exact (uni_unit ho _).mul (by rwa [Ot.isUnit_iff, e, ← Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_diagonal])
  obtain ⟨k, hk, β, hβ, rfl⟩ := exists_luDecomposition _ (fun _ => (ringJacobson_eq_maximalIdeal A).ge ht) sd u
  rw [Ot.isUnit_iff, toMat_orderMul, Matrix.det_mul, IsUnit.mul_iff] at u
  rw [map_orderMul, map_orderMul] at c
  exact ⟨k, β, hk, luDecomposition_unique _ (uni_map hk _) (uni_map ho _) (tri_map hβ _) (tri_map (tri_diag d) _) ((unit_map _ _).2 (u.2.map _)) c, hβ, u.2, rfl⟩

theorem conj_tri [Finite R] (f : A →+* R) {s} {k β c : Mat n A} {g : El n A} (hk : IsUni (!sd) k) (hβ : β ∈ tri n A sd) (hc : c ∈ tri n A sd)
    (u : IsUnit (toMat s β).det) (e : (triangularAlgebraMul s g.y (triangularAlgebraMul s k β)).map f = (triangularAlgebraMul s (triangularAlgebraMul s k β) c).map f) :
    (unipotentConj s k g).y.map f ∈ tri n R sd ∧ ∀ i, (unipotentConj s k g).y.map f i i = f (c i i) := by
  have : Finite (Ot (f ∘ s)) := .of_equiv _ (Ot.of _).toEquiv
  obtain ⟨_ | m, h, o⟩ := ((unit_map f s).2 (u.map f)).isOfFinOrder.exists_pow_eq_one
  · cases h
  have o : (triangularAlgebraMul s β (opow s β m)).map f = 1 := (Ot.of (f ∘ s)).injective (by rw [map_orderMul, map_opow, Ot.of_algebraMul, Ot.of_opow, ← pow_succ', o]; rfl)
  have t : opow s β m ∈ tri n A sd := m.rec (by rw [opow_zero]; exact tri_diag _) fun m ih => by rw [opow_succ]; exact (triangularAlgebraMul_mem_triangular s ih hβ).1
  have k1 : triangularAlgebraMul s (uinv s k) k = 1 := congrArg El.y (hk.uinv s).2.1
  have : (unipotentConj s k g).y.map f = (triangularAlgebraMul s (triangularAlgebraMul s β c) (opow s β m)).map f := by
    rw [← orderMul_one (f ∘ s) ((unipotentConj s k g).y.map f), ← o]
    simpa only [← map_orderMul, ← orderMul_assoc, k1, one_orderMul, unipotentConj, groupMul_y_eq_algebraMul] using congr(triangularAlgebraMul (f ∘ s) (triangularAlgebraMul (f ∘ s) ((uinv s k).map f) $e) ((opow s β m).map f))
  have a := triangularAlgebraMul_mem_triangular s hβ hc
  rw [this]
  refine ⟨tri_map (triangularAlgebraMul_mem_triangular s a.1 t).1 f, fun i => ?_⟩
  rw [Matrix.map_apply, (triangularAlgebraMul_mem_triangular s a.1 t).2, a.2, mul_right_comm, ← (triangularAlgebraMul_mem_triangular s hβ t).2, map_mul, ← Matrix.map_apply (f := f), o]; simp

theorem exists_pt [IsLocalRing A] [IsLocalRing R] [Finite R] [Finite (A ⧸ Ideal.span {t * q})] (π : A →+* R) [IsLocalHom π] (hq : π q = 0)
    (hp : (p : A) ∈ maximalIdeal A) (ht : t ∈ maximalIdeal A) (reg : t ∈ nonZeroDivisors A) (H) (T : F.Lev)
    {x : F.G → Mat n A} {η : F.Prime → Fin (n + 1) → A} (x1 : ∀ g, MatrixCongruent₃ (t ^ (n + 1)) (x g) 1) (one : MatrixCongruent₃ (t ^ n * (t * q)) (x 1) 1)
    (mul : ∀ g h, MatrixCongruent₃ (t ^ n * (t * q)) (x (g * h)) (x g * x h)) (cont : ∀ g, ∀ᶠ h in nhds g, MatrixCongruent₃ (t ^ n * (t * q)) (x h) (x g))
    (unr : ∀ g ∈ inertiaOff F.G T.set, MatrixCongruent₃ (t ^ n * (t * q)) (x g) 1)
    (chart : ∀ w, Deep w → MatrixCongruent₃ (t ^ n * (t * q)) (x (tau w)) (1 + ∑ a, η w a • (x (frob w) - 1) ^ a.1))
    (η0 : ∀ w, ¬ (Deep w ∧ w.place ∈ T) → η w = 0) (ηm : ∀ w a, η w a ∈ maximalIdeal A) (c : F.Prime → F.G → Mat n A)
    (tors : ∀ v, Wild v → ∀ g ∈ Tors v, ∀ i, c v g i i = 1)
    (flag : ∀ v, Wild v → ∃ J d, IsUnit d ∧ MatrixCongruent₃ (t ^ (n + 1)) J (toMat (fun _ => t) (((Frame.std F H).o n A).k v) * .diagonal d) ∧
      ∀ g ∈ Dec v, c v g ∈ tri n A (up v) ∧ MatrixCongruent₃ (t ^ (n + 1)) (c v g) 1 ∧ MatrixCongruent₃ (t ^ n * (t * q)) (x g * J) (J * c v g)) :
    ∃ P : GPt F n R, IsLocPt (.std F H) T P ∧ (∀ j, P.t j = π t ∧ ∀ g, (P.x g).a P.t j = 1) ∧ (∀ g, P.mat g = (x g).map π) ∧ (∀ w, P.η w = π ∘ η w) ∧
      ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, P.δ v i g = π (c v g i i) := by
  let s : Fin n → A := fun _ => t
  have wr i l : wt s i l ∈ nonZeroDivisors A := let ⟨_, e⟩ := wt_dvd t i l; (mul_mem_nonZeroDivisors.1 (e ▸ pow_mem reg n)).1
  have Py {y z} (h : MatrixCongruent₃ (t ^ n * (t * q)) (toMat s y) (toMat s z)) : MatrixCongruent₃ (t * q) y z := fun i l =>
    (dvd_cancel_left_mem_nonZeroDivisors (wr i l)).1 (by rw [mul_sub]; exact (mul_dvd_mul_right (wt_dvd t i l) _).trans (h i l))
  have Pe {a} (h : t * q ∣ t * a) : π a = 0 := zero_dvd_iff.1 (hq ▸ map_dvd π ((dvd_cancel_left_mem_nonZeroDivisors reg).1 h))
  have hq' : π (t * q) = 0 := by simp [hq]
  have Pr {g h : El n A} (a : ∀ j, g.a s j = h.a s j) (k : MatrixCongruent₃ (t ^ n * (t * q)) (toMat s g.y) (toMat s h.y)) : g.map π = h.map π :=
    El.ext ((Py k).eq hq') (funext fun j => (RingHom.sub_mem_ker_iff π).1 (Pe (by
      rw [mul_sub, ← sub_eq_sub_iff_sub_eq_sub.1 (a j)]; exact dvd_of_mul_left_dvd (k.minor j))))
  have L g : ∃ G : El n A, toMat s G.y = x g ∧ (∀ j, G.a s j = 1) ∧ MatrixCongruent₃ t G.y 1 ∧ ∀ j, t ∣ G.e j := by
    have h := x1 g
    rw [← toMat_one s] at h
    obtain ⟨z, a, e⟩ := h.lift
    rw [← e] at h
    choose c hc using fun j : Fin n => (pow_dvd_pow t (Nat.succ_le_succ j.pos : 2 ≤ _)).trans (h.minor j)
    exact ⟨⟨z, fun j => t * c j⟩, e, fun j => by rw [El.a, eq_add_of_sub_eq (hc j)]; simp [s]; ring, a, fun _ => dvd_mul_right _ _⟩
  choose G ex ha y1 e1 using L
  have K v : ∃ k, IsUni (!up v) k ∧ k.map (residue A) = (((Frame.std F H).o n A).k v).map (residue A) ∧ (¬ Wild v → k = 1) ∧
      (Wild v → ∀ g ∈ Dec v, ∀ {R : Type} [CommRing R] [Finite R] (f : A →+* R), f (t * q) = 0 →
        (unipotentConj s k (G g)).y.map f ∈ tri n R (up v) ∧ ∀ i, f ((unipotentConj s k (G g)).y i i) = f (c v g i i)) := by
    obtain w | w := em' (Wild v)
    · exact ⟨_, uni_o _ v, rfl, fun _ => by ext; simp [Frame.o, w, Matrix.one_apply], fun a => (w a).elim⟩
    obtain ⟨J, d, hd, h, C⟩ := flag v w
    obtain ⟨k, β, hk, e, hβ, u, rfl⟩ := exists_flag ht (uni_o _ v) hd h
    refine ⟨k, hk, e, fun a => (a w).elim, fun _ g d R _ _ f z => ?_⟩
    obtain ⟨tr, h, C⟩ := C g d
    rw [← toMat_one s] at h
    obtain ⟨y, -, e⟩ := h.lift
    rw [← e] at tr C ⊢
    rw [← ex, ← toMat_orderMul, ← toMat_orderMul] at C
    simpa [toMat_apply] using conj_tri f hk hβ (fun i l o => (wr i l).1 _ (tr i l o)) u ((Py C).eq z)
  choose k uk rk tk K using K
  let P : GPt F n A := ⟨s, G, k, η⟩
  have δ v w g d i : (P.map π).δ v i g = π (c v g i i) := (GPt.δ_map ..).trans ((K v w g d π hq').2 i)
  have ct (f : El n R → R) : IsCont R fun g => f ((G g).map π) := ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun _ g => (cont g).mono fun h e => by
    simp only [Pr (g := G h) (h := G g) (by simp [ha]) (by rwa [ex, ex]), sub_self, zero_mem]⟩
  have o g (h : MatrixCongruent₃ (t ^ n * (t * q)) (x g) 1) : (G g).map π = 1 := (Pr (by simp [ha]) (by simpa [ex] using h)).trans (El.map_one π)
  refine ⟨P.map π, ⟨⟨⟨o 1 one, fun g h => (Pr (g := G _) (by simp [ha]) (by simpa [toMat_orderMul, ex] using mul g h)).trans (map_groupMul s π (G g) (G h)),
    fun i l => ct (·.y i l), fun j => ct (·.e j), fun g i => o g (unr g i), fun v => uni_map (uk v) π, fun v w => by simp [P, tk v w],
    fun v w g d => by rw [GPt.loc_map]; exact (K v w g d π hq').1, fun v w g d => ⟨fun i => by rw [δ v w g d.1, tors v w g d, map_one], funext fun j => ?_⟩⟩,
    fun w d => ?_, fun w a => by ext; simp [P, η0 w a]⟩, map_natCast π p ▸ map_nonunit π _ hp, fun a => ?_⟩,
    fun j => ⟨rfl, fun g => by rw [← π.map_one, ← ha g j, El.a, El.a, map_sub, map_mul, map_minor]; rfl⟩, fun g => by rw [GPt.mat_map, ← ex]; rfl, fun _ => rfl, δ⟩
  · have a : minor s j _ - t * _ = 1 := (congrFun ((uk v).a_unipotentConj s (G g)) j).trans (ha g j)
    obtain ⟨tr, dg⟩ := K v w g d.1 (md (t * q)) (Ideal.Quotient.mk_singleton_self _)
    rw [GPt.loc_map]
    refine Pe (a := (unipotentConj s (k v) (G g)).e j) ?_
    rw [← sub_eq_iff_comm.1 a, ← mod_eq_iff_dvd_sub, map_minor, minor_tri _ tr]
    exact Finset.prod_eq_one fun i _ => by rw [Matrix.map_apply, dg, tors v w g d, map_one]
  · have : toMat s (1 + orderPolyShift s (η w) (G (frob w)).y) = 1 + ∑ a, η w a • (x (frob w) - 1) ^ a.1 := by
      rw [← Ot.mat_of]; simp only [orderPolyShift, map_add, map_sum, map_smul, Ot.of_opow, map_pow, map_sub, Ot.of_one, map_one, Ot.mat_of, ex]
    refine ((Py (y := (G (tau w)).y) (z := 1 + orderPolyShift s (η w) (G (frob w)).y) (by rw [this, ex]; exact chart w d)).eq hq').trans ?_
    simp [Matrix.map_add, map_orderPolyShift, P]; rfl
  · suffices P.coord a - ((Frame.std F H).o n A).coord a ∈ maximalIdeal A by
      have e : ((Frame.std F H).o n R).coord a = π (((Frame.std F H).o n A).coord a) := by cases a <;> simp [GPt.coord, Frame.o, Matrix.one_apply]
      rw [GPt.coord_map, e, ← map_sub]; exact map_nonunit π _ this
    cases a
    exacts [sub_mem ht (zero_mem _), Ideal.mem_of_dvd _ (y1 _ _ _) ht, sub_mem (Ideal.mem_of_dvd _ (e1 _ _) ht) (zero_mem _),
      Ideal.Quotient.eq.1 (congrFun₂ (rk _) _ _), sub_mem (ηm _ _) (zero_mem _)]

end ArtinAllFields.Gal.FlagPaths
