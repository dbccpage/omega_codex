import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.FrobeniusSplittings
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.Segre.Cohomology

namespace ArthurParameters.Spectator

open Function Round Plane Line Filter

namespace Curve

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {p q κ r b : ℕ} [NeZero q] [hq : IsPower k q] {C : Curve k p q κ r} {A : Fin 3 → C.K} (M : C.Maps b)

variable (C) in
def X : Fin 3 → C.K := ![C.emb C.U, C.emb C.Y, 1]

omit [IsAlgClosed k] hq in
theorem Maps.generic : Generic C.plane M.toFrobenii C.X := by
  have one : 1 ∈ C.plane.h₂.Γ := S_le_Γ (C.plane.one le_rfl zero_le_one)
  refine ⟨.of_points (fun i => ?_) fun (α, β) p => ?_, ?_, ?_, ?_⟩
  · fin_cases i
    exacts [S_le_Γ (C.snd_mem Herm.u_mem), S_le_Γ (C.snd_mem Herm.y_mem), one]
  · obtain rfl | n := eq_or_ne β .inf
    · exact ⟨1, fun h => p.one (by simpa [X, ← plane_y] using h _ (Line.cast (y_on (n := -1) (m := 1) (m' := 0) (by simp))))⟩
    · exact ⟨2, fun h => p.one (by simpa [X] using h _ (Line.cast (y_on (n := 0) (m := 1) (m' := 0) (by cases β <;> simp at n ⊢))))⟩
  · have := congr(C.emb $C.U_pow)
    simp [X, bar] at this ⊢
    linear_combination this
  all_goals ext i; fin_cases i <;> simp [X, M.snd₁, M.snd₂]

theorem isUnit_line {n : ℕ} (pos : n ≠ 0) (l : n ≤ q) (a) {b c : C.O} (h : IsCoprime b c) :
    IsUnit (C.emb (C.fst a * C.U ^ n + C.fst b * C.Y ^ n + C.fst c)) := C.isUnit_emb fun x e => C.eq_zero_of_parts fun s =>
  (part_domain (hq.out k).two_le (mul_eq_zero_of_right _ e)).resolve_left fun z => by
    have A := C.coeffs_monomial a (0, ⟨n, by omega⟩)
    have B := C.coeffs_monomial b (n, 0)
    have D := C.coeffs_monomial c (0, 0)
    simp only [Fin.val_zero, pow_zero, mul_one, one_mul] at A B D
    simp only [eq_zero_iff, coeffs_fst, map_add, A, B, D] at z
    have u := z (n, 0)
    have v := z (0, 0)
    simp [pos, pos.symm] at u v
    obtain ⟨x, y, h⟩ := h
    exact C.ne_zero s (by linear_combination x * u + y * v - C.ε s * h)

def IsPoint (A : Fin 3 → C.K) : Prop := bar q A ⬝ᵥ A = 0 ∧ ∃ a : Fin 3 → C.O, IsCoprime (a 2) (a 1) ∧ A = fun i => C.emb (C.fst (a i))

omit [IsAlgClosed k] [NeZero q] in
theorem IsPoint.pow (h : IsPoint A) : ∀ n, IsPoint (A ^ q ^ n)
  | 0 => by simpa
  | n + 1 => by
    obtain ⟨e, a, co, E⟩ := h.pow n
    rw [pow_succ, pow_mul]
    generalize A ^ q ^ n = B at *
    exact ⟨by simpa [bar, Matrix.vec3_dotProduct, ← frob_apply, -Matrix.cons_dotProduct] using congr(frob q $e), a ^ q, co.pow, by ext; simp [E]⟩

theorem IsPoint.unit (h : IsPoint A) : IsUnit (bar q A ⬝ᵥ C.X) ∧ IsUnit (bar q C.X ⬝ᵥ A) := by
  obtain ⟨-, a, co, rfl⟩ := h
  constructor
  · simpa [bar, X, add_assoc] using isUnit_line one_ne_zero NeZero.one_le (-a 0 ^ q) (co.pow (m := q) (n := q))
  · convert isUnit_line (NeZero.ne q) le_rfl (-a 0) co using 1
    rw [Matrix.vec3_dotProduct]; simp [bar, X]; ring

theorem IsPoint.graph (h : IsPoint A) {L : C.plane.Line} (g : Gens L A) : Nonempty (Graph M.toFrobenii C.X (A ^ q ^ 2)) := by
  obtain ⟨N, n⟩ := exists_graph g M.generic.gens h.1 M.generic.eq h.unit.1
  obtain ⟨e, a, -, E⟩ := h.pow 2
  choose d hd using fun i => C.exhaustive (a i)
  exact ⟨_, N, g.pow _, n, e, (h.pow 2).unit.1, (h.pow 2).unit.2, by ext; simp [E, M.fst₁], by rw [E]; ext; simp [M.fst₂],
    (Finite.exists_le d).imp fun j l i => C.mem_plane.2 ⟨_, C.mono (hd i) (l i), (congrFun E i).symm⟩⟩

variable (C)

def point (ε : C.O) (i : Fin r) : Fin 3 → C.K := cut (C.emb (C.fst ε)) (C.emb (C.fst (C.u i))) (C.emb (C.fst (C.y i)))

omit [IsAlgClosed k] [NeZero q] hq in
theorem equation' (i) : C.emb (C.fst (C.y i)) ^ q + C.emb (C.fst (C.y i)) = C.emb (C.fst (C.u i)) ^ (q + 1) := by simpa using congr(C.emb (C.fst $(C.equation i)))

omit [IsAlgClosed k] hq in
theorem large_y (i) : C.plane.Large (C.emb (C.fst (C.y i))) := fun _ h =>
  C.isIntegral_of (C.emb.comp C.fst) (C.integral i) (.of_pow (n := q + 1) (by omega) ((C.equation' i).subst ((h.pow q).add h)))

omit [IsAlgClosed k] in
theorem point_spec {ε} (h : IsIdempotentElem ε) (i) : IsPoint (C.point ε i) ∧ ∀ᶠ n : ℕ in atTop, ∃ L : C.plane.Line, Gens L (C.point ε i ^ n) := by
  have idem := (h.map C.fst).map C.emb
  refine ⟨⟨?_, cut ε (C.u i) (C.y i), ⟨1 - C.y i, 1, by simp [cut]; ring⟩, by ext j; fin_cases j <;> simp [point, cut]⟩, ?_⟩
  · have e := C.equation' i
    have : frob q (C.emb (C.fst ε)) = _ := idem.pow_eq (NeZero.ne q)
    simp [point, cut, bar, pow_succ, ← frob_apply, this] at e ⊢
    linear_combination C.emb (C.fst ε) ^ 2 * e - 2 * idem.eq
  have ev (f) : ∀ᶠ j in atTop, C.emb (C.fst f) ∈ C.plane.S j 0 := eventually_atTop.2 ((C.exhaustive f).imp fun _ h _ l => C.mem_plane.2 ⟨f, C.mono h l, rfl⟩)
  obtain ⟨j, a, b, c⟩ := ((ev (C.u i)).and ((ev (C.y i)).and (ev ε))).exists
  obtain ⟨g, n, z, e⟩ := C.exists_dvd (C.y_regular i)
  exact (C.large_y i).eventually_gens (C.equation' i) (NeZero.pos q) idem a b c (C.isUnit_fst (C.y_regular i))
    ⟨g, n, (ev z).exists.imp fun _ h => ⟨_, h, by simp only [plane_w, Polynomial.aeval_algHom_apply, e, map_mul]⟩⟩

omit [IsAlgClosed k] in
theorem isUnit_point {i j} (ne : i ≠ j) (n : ℕ) : IsUnit (bar q (C.point 1 j ^ q ^ n) ⬝ᵥ (C.point 1 i ^ q ^ n) ^ q ^ 2) := by
  let φ : C.O →+* C.K := (frob q ^ n).comp (C.emb.comp C.fst).toRingHom
  have hφ (x) : C.emb (C.fst x) ^ q ^ n = φ x := (congrFun (pow_iterate q n) _).symm
  have E := congr(frob q (frob q $(C.equation i)))
  have E' := congr(frob q $(C.equation j))
  let T := C.y i ^ q ^ 2 + C.y j ^ q - C.u j ^ q * C.u i ^ q ^ 2
  have e : T ^ q + T = (C.u i ^ q ^ 2 - C.u j) ^ q * (C.u i - C.u j) ^ q ^ 2 := by
    simp only [T, sq, pow_mul, pow_succ _ q, ← frob_apply, map_add, map_sub, map_mul] at E E' ⊢
    linear_combination E + E'
  have reg := e ▸ Submonoid.mul_mem _ (pow_mem (C.regular (C.frob_ne i j)) q) (pow_mem (C.regular fun s => by simpa [mul_sub, sub_eq_zero] using (C.distinct s).ne ne) _)
  convert isUnit_of_dvd_unit (map_dvd φ ((dvd_pow_self T (NeZero.ne q)).add dvd_rfl)) (hφ _ ▸ (C.isUnit_fst reg).pow _) using 1
  rw [Matrix.vec3_dotProduct]; simp [bar, point, cut, hφ, T]; ring

variable {C M}

theorem angle (l : 3 ≤ q) {n : ℕ} (g : ∀ i, ∃ L : C.plane.Line, Gens L (C.point 1 i ^ q ^ n)) (G : ∀ i, Graph M.toFrobenii C.X ((C.point 1 i ^ q ^ n) ^ q ^ 2))
    (s : C.plane.Part) : ∃ D > 0, (∀ i, 2 * D ≤ -s.dot (G i).v (G i).v) ∧ ∀ i j, i ≠ j → -s.dot (G i).v (G j).v ≤ D := by
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty (Fin r)
  · exact ⟨1, by simp⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : C.O →+* C.K, ∀ x, C.emb (C.fst x) ^ q ^ (n + 2) = φ x :=
    ⟨(frob q ^ (n + 2)).comp (C.emb.comp C.fst).toRingHom, fun _ => (congrFun (pow_iterate q _) _).symm⟩
  have gens (i) : Gens (G i).L ![φ (C.u i), φ (C.y i), 1] := by
    convert (G i).gens
    ext j; fin_cases j <;> simp [point, cut, ← hφ, pow_add, pow_mul]
  have large (i) : C.plane.Large (φ (C.y i)) := hφ _ ▸ (C.large_y i).pow (by positivity)
  have eq (i) : φ (C.y i) ^ q + φ (C.y i) = φ (C.u i) ^ (q + 1) := by simpa using congr(φ $(C.equation i))
  have le (i j) : s.dot C.plane.h₂ (G i).L ≤ s.dot C.plane.h₂ (G j).L := by
    obtain ⟨x, e⟩ := C.associated i j
    obtain ⟨d, h⟩ := C.exhaustive (x ^ q ^ (n + 2))
    exact (large i).dot_le s (gens i) (gens j) (by omega) (eq i) (eq j) (C.mem_plane.2 ⟨_, h, by simp [hφ]⟩) (x.isUnit.map φ) (by simpa using congr(φ $e))
  have pos := (large o).dot_pos s (gens o)
  refine ⟨_, mul_pos two_pos pos, fun i => ?_, fun i j ne => ?_⟩
  · have : (6 : ℝ) ≤ q * (q - 1) := by rify at l; nlinarith
    rw [(G i).dot_self M.generic, (le i o).antisymm (le o i)]
    nlinarith
  have h := (C.point_spec .one j).1.pow n
  linarith [(G i).dot_le (G j) M.generic s (g j).choose_spec h.1 (C.isUnit_point ne n) h.unit.1 rfl, le i o, le j o]

variable (M)

include M in
theorem Maps.model (l : 3 ≤ q) {ℜ : (base k 5).Alg} (R : Rees ℜ (segre q C.F) (segreCoord k q C.w 0)) {c} (le : 2 * b + 6 ≤ c) : Nonempty (Model ℜ q c r) := by
  have H (x : Option C.S × Fin r) := C.point_spec (ε := x.1.elim 1 C.ε) (by cases x.1; exacts [.one, C.complete.idem _]) x.2
  obtain ⟨n, g⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < q by omega)).eventually (eventually_all.2 (H · |>.2))).exists
  have G (o : Option C.S) (i) : Graph M.toFrobenii C.X ((C.point (o.elim 1 C.ε) i ^ q ^ n) ^ q ^ 2) := (((H (o, i)).1.pow n).graph M (g (o, i)).choose_spec).some
  have mono {F a b κ κ' μ μ'} (h : C.plane.Splits F a b κ κ') (l : κ ≤ μ) (l' : κ' ≤ μ') : C.plane.Splits F a b μ μ' :=
    ⟨h.1, h.2.imp fun _ h => ⟨h.1, h.2.1, fun j m x e => C.plane.mono (h.2.2 j m x e)⟩⟩
  refine ⟨C.K, C.plane, C.rees R, C.S, C.component M.two_le, by simpa using! congr(C.emb (C.fst $C.complete.complete)),
    ⟨M.F₁, M.F₂, M.two_le, mono M.split₁ (by omega) le_rfl, mono M.split₂ le_rfl (by omega)⟩, fun h => let ⟨f, _, e⟩ := C.mem_plane.1 h; e ▸ M.fst₂ f, fun e h => ?_,
    fun s i => (G s i).v, fun s i => (G s i).eigen M.generic, fun {s t} i ne => (G t i).dot_zero M.generic _ fun j => ?_, fun s => ?_⟩
  · obtain ⟨σ, sym, f, u⟩ := C.exists_symmetry
    have inv := map_unit_zpow M.split₂.y (-1)
    have y : σ (C.emb C.Y) = _ := sym.y
    rw [mul_neg_one, ← inv_zpow', ← inv_zpow', zpow_one, zpow_natCast, Units.val_pow_eq_pow_val] at inv
    have comm : Commute M.F₂ σ := C.hom_ext (C.ringHom_ext (φ := (M.F₂.comp σ).comp C.emb) (ψ := (σ.comp M.F₂).comp C.emb) (by simp [f, M.fst₂])
      (by simp [u, M.snd₂, inv, mul_pow]) (by simp [y, M.snd₂, inv]))
    have two : 2 ≤ q ^ 2 := by nlinarith
    have d (e) : C.plane.RaisesCoordinatesToPowers (M.F₂ ^ e) 1 ((q ^ 2) ^ e) := by simpa using (M.split₂.pow le_rfl (Nat.mul_le_mul_right _ two) e).1
    obtain ⟨U, a, b, card⟩ := (pow_right_comm q 2 e ▸ M.coords.pow d two e).frame h sym (RingHom.congr_fun (comm.pow_left e)) (C.rees R)
    exact ⟨U, by omega, by omega, card.trans_le (Nat.mul_le_mul_right _ (by omega))⟩
  all_goals
    have pow {x z : C.K} (n : ℕ) (e : C.emb (C.fst (C.ε s)) * x = C.emb (C.fst (C.ε s)) * z) : C.emb (C.fst (C.ε s)) * x ^ n = C.emb (C.fst (C.ε s)) * z ^ n := by
      obtain ⟨d, h⟩ := sub_dvd_pow_sub_pow x z n
      linear_combination C.emb (C.fst (C.ε s)) * h + d * e
  · have z : C.emb (C.fst (C.ε s)) * C.emb (C.fst (C.ε t)) = 0 := by simp [← map_mul, C.complete.ortho ne]
    have := pow (q ^ 2) (pow (x := C.point (C.ε t) i j) (z := ![0, 1, 0] j) (q ^ n) (by fin_cases j <;> simp [point, cut, mul_add, mul_sub, ← mul_assoc, z]))
    exact ((pow (q ^ 2) this).trans (by fin_cases j <;> simp [NeZero.ne q])).trans this.symm
  have E (i) : (C.component M.two_le s).dot (G s i).v = (C.component M.two_le s).dot (G none i).v := by
    have e (j) : (C.component M.two_le s).ε * ((C.point (C.ε s) i ^ q ^ n) ^ q ^ 2) j = (C.component M.two_le s).ε * ((C.point 1 i ^ q ^ n) ^ q ^ 2) j :=
      pow _ (pow _ (by fin_cases j <;> simp [point, cut, mul_add, mul_sub, ← mul_assoc, (((C.complete.idem s).map C.fst).map C.emb).eq]))
    have a := (G s i).gens.dot_congr _ (G none i).gens e
    have b := (G s i).cross.dot_congr (C.component M.two_le s) (G none i).cross fun j => by simp only [cross_eq, mul_sub, ← mul_assoc, Option.elim, e]
    simp only [Round.Graph.v, Round.Graph.graph, map_sub, map_add, map_zsmul, a, b]
  replace E (i j) : (C.component M.two_le s).dot (G s i).v (G s j).v = (C.component M.two_le s).dot (G none i).v (G none j).v := by
    rw [E, Part.dot_comm, E, Part.dot_comm]
  simp only [E]
  exact angle l (fun i => g (none, i)) (G none) (C.component M.two_le s)

end

end Curve

theorem Round.exists_model (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p] (e κ : ℕ) (h : 3 ≤ p ^ e) :
    ∃ b, ∀ m (C : Curve k p (p ^ e) κ m) ℜ, Rees ℜ (segre (p ^ e) C.F) (segreCoord k _ C.w 0) → Bounded ℜ b ∧ Nonempty (Model ℜ (p ^ e) b m) := by
  have : NeZero (p ^ e) := ⟨by omega⟩
  have : IsPower k (p ^ e) := ⟨fun R _ _ => ⟨fun x z => by nontriviality R; have := charP_of_injective_algebraMap' k (A := R) p; exact add_pow_char_pow .., by omega⟩⟩
  obtain ⟨B⟩ := Herm.nonempty_coords k (p ^ e)
  obtain ⟨b, hB⟩ := B.bounded
  refine ⟨2 * (b + e * 2 * κ) + 6 + p ^ e + 2 * κ, fun m C ℜ R => ⟨⟨fun j l => R.eq_bot (segre_neg l), fun j l => ?_⟩,
    (C.nonempty_maps B (hB (b + e * 2 * κ) (by omega)) (pow_mul ..) hp.1.ne_zero (by omega)).some.model h R (by omega)⟩⟩
  exact R.good_curve C.one_mem C.w_mem (by omega) (fun j f => (C.saturated j f).1) fun i _ => C.large_of_split hp.1.two_le (by omega)

end ArthurParameters.Spectator
