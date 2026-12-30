import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.Product
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.FrobeniusFrames
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.ProductModel.FrobeniusBasis

namespace ArthurParameters.Spectator.Curve

open Function Round Plane

noncomputable section

variable {k R : Type} [Field k] [CommRing R] {p q κ r b : ℕ} (C : Curve k p q κ r) {m : ℤ} {W : Submodule k C.O}

abbrev U : C.A := C.snd (Herm.u k q)
abbrev Y : C.A := C.snd (Herm.y k q)

theorem U_pow : C.Y ^ q + C.Y = C.U ^ (q + 1) := by simpa using congr(C.snd $(Herm.equation k q))

theorem exists_hom (f : C.O →+* R) {a b : R} (e : b ^ q + b = a ^ (q + 1)) : ∃ φ : C.A →+* R, (∀ x, φ (C.fst x) = f x) ∧ φ C.U = a ∧ φ C.Y = b := by
  let _ := (f.comp (algebraMap k _)).toAlgebra
  obtain ⟨g, u, y⟩ := Herm.exists_lift (k := k) e
  exact ⟨(Algebra.TensorProduct.productMap ⟨f, fun _ => rfl⟩ g).comp C.equiv.symm.toAlgHom, by simp [U, Y, fst, snd, u, y, -equiv_tmul]⟩

theorem ringHom_ext {φ ψ : C.A →+* R} (h : ∀ x, φ (C.fst x) = ψ (C.fst x)) (u : φ C.U = ψ C.U) (y : φ C.Y = ψ C.Y) (x) : φ x = ψ x := by
  have e (g) : φ (C.snd g) = ψ (C.snd g) := Herm.induction (fun c => by simpa using h (algebraMap k _ c)) u y (by simp +contextual) (by simp +contextual) g
  exact C.induction x (by simp [h, e]) (by simp +contextual)

theorem coeffs_monomial (f) (i : ℕ × Fin (q + 1)) : C.coeffs (C.fst f * (C.U ^ i.2.1 * C.Y ^ i.1)) = .single i f := by
  ext j
  rw [← map_pow, ← map_pow, ← map_mul, ← Herm.basis_apply, coeffs_mul]
  simp [Finsupp.single_apply]

theorem sum_coeffs (x) : ((C.coeffs x).sum fun i f => C.fst f * (C.U ^ i.2.1 * C.Y ^ i.1)) = x := C.coeffs.injective (by simp [map_finsuppSum, coeffs_monomial])

variable [NeZero q]

variable {C} in
@[elab_as_elim] theorem monomial_induction {P : C.A → Prop} {x} (h : x ∈ C.box W m) (mul : ∀ f ∈ W, ∀ a b : ℕ, a + b ≤ m → P (C.fst f * (C.U ^ a * C.Y ^ b)))
    (zero : P 0) (add : ∀ x z, P x → P z → P (x + z)) : P x := C.sum_coeffs x ▸ Finset.sum_induction _ P add zero fun i n =>
  mul _ (mem_box.1 h i).1 _ _ (not_lt.1 (mt (mem_box.1 h i).2 (by simpa using n)))

theorem monomial_mem {f} (h : f ∈ W) (a b : ℕ) (l : a + b ≤ m) : C.fst f * (C.U ^ a * C.Y ^ b) ∈ C.box W m := by simpa using mul_box h (Herm.monomial_mem l)

theorem exists_symmetry : ∃ σ, C.plane.Symmetry σ ∧ (∀ f, σ (C.emb (C.fst f)) = C.emb (C.fst f)) ∧ σ (C.emb C.U) = C.emb C.U * C.plane.y⁻¹.1 := by
  obtain ⟨z, hz, inv⟩ : ∃ z, C.plane.y⁻¹.1 = z ∧ C.emb C.Y * z = 1 := ⟨_, rfl, C.plane.y.mul_inv⟩
  have pow (n : ℕ) : C.emb C.Y ^ n * z ^ n = 1 := by rw [← mul_pow, inv, one_pow]
  obtain ⟨φ, f, u, y⟩ := C.exists_hom (C.emb.comp C.fst).toRingHom (a := C.emb C.U * z) (b := z) (by
    rw [mul_pow, ← map_pow, ← U_pow, map_add, map_pow]; linear_combination -z * pow q - z ^ q * inv)
  have H {W m x} (h : x ∈ C.box W m) : ∃ t ∈ C.box W m, (C.plane.y ^ m).1 * φ x = C.emb t ∧ (C.plane.y ^ m).1 * φ t = C.emb x := by
    refine monomial_induction h (fun g hg a b l => ?_) ⟨0, by simp⟩ fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, by simp [mul_add, b, d]⟩
    obtain ⟨c, rfl⟩ := Int.le.dest l
    refine ⟨_, C.monomial_mem hg a c (by omega), ?_⟩
    simp [zpow_add, plane_y, f, u, y]
    exact ⟨by linear_combination C.emb (C.fst g) * C.emb C.U ^ a * C.emb C.Y ^ c * pow (a + b), by linear_combination C.emb (C.fst g) * C.emb C.U ^ a * C.emb C.Y ^ b * pow (a + c)⟩
  have all (x) : ∃ m, x ∈ C.box ⊤ m := ((C.coeffs x).support.image fun i => (i.2.1 + i.1 : ℤ)).exists_le.imp fun m h =>
    mem_box.2 fun i => ⟨trivial, fun l => by_contra fun n => l.not_ge (h _ (Finset.mem_image_of_mem _ (by simpa)))⟩
  obtain ⟨σ, e⟩ := C.exists_extend φ fun s unit => by
    obtain ⟨t, -, a, b⟩ := H (all s).choose_spec
    refine isUnit_of_mul_isUnit_right (a ▸ C.isUnit_emb fun x z => ?_)
    have z : φ x = 0 := unit.mul_right_eq_zero.1 (by rw [← b, mul_assoc, ← map_mul, z]; simp)
    obtain ⟨t, -, a, b⟩ := H (all x).choose_spec
    obtain rfl : t = 0 := by simpa [z] using a.symm
    simpa using b.symm
  refine ⟨σ, ⟨RingHom.congr_fun (C.hom_ext (F := σ.comp σ) (G := .id _) fun x => ?_), by simp [plane_y, e, y, hz], ?_⟩, by simp [e, f], by simp [e, u, hz]⟩
  · have back : σ z = C.emb C.Y := (left_inv_eq_right_inv inv (by simpa [e, y] using congr(σ $inv))).symm
    exact C.ringHom_ext (φ := (σ.comp σ).comp C.emb) (ψ := C.emb) (by simp [e, f]) (by simp [e, u, back, mul_assoc, mul_comm z, inv]) (by simp [e, y, back]) x
  rintro j m _ ⟨x, h, rfl⟩
  exact (H h).imp fun t h => ⟨h.1, by simp [e, h.2.1]⟩

variable [IsAlgClosed k] [hq : IsPower k q]

instance : IsFrob C.O q := hq.out _
instance : IsFrob C.A q := hq.out _
instance : IsFrob C.K q := hq.out _

omit [NeZero q] [IsAlgClosed k] hq in
theorem eq_zero_of_parts {x : C.A} (h : ∀ s, C.fst (C.ε s) * x = 0) : x = 0 := by
  rw [← one_mul x, ← map_one C.fst, ← C.complete.complete]; simp [Finset.sum_mul, h]

omit [NeZero q] in
theorem exists_partial {f g : C.A →+* C.A} (fg : ∀ x, f (g x) = frob q (frob q x)) (gf : ∀ x, g (f x) = frob q (frob q x)) : ∃ F : C.K →+* C.K,
    (∀ x, F (C.emb x) = C.emb (f x)) ∧ ∀ τ : C.A →+ C.A, (∀ z x, τ (f z * x) = z * τ x) →
      ∃ T : C.K →+ C.K, (∀ x, T (C.emb x) = C.emb (τ x)) ∧ ∀ z x, T (F z * x) = z * T x := by
  have l := (hq.out k).two_le
  have : IsReduced C.A := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun x e => C.eq_zero_of_parts fun s => or_self_iff.1 (part_domain l (by simp [← sq, e]))
  obtain ⟨F, e⟩ : ∃ F : C.K →+* C.K, ∀ x, F (C.emb x) = C.emb (f x) := C.exists_extend (C.emb.toRingHom.comp f) fun s u => C.isUnit_emb (s := f s) fun x e => by
    have : g x = 0 := C.emb_eq_zero.1 (((u.pow q).pow q).mul_right_eq_zero.1 (by simpa [gf, frob_apply] using congr(C.emb (g $e))))
    exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero ((fg x).symm.trans (by simp [this])))
  have H (x : C.K) : ∃ s a, IsUnit (C.emb s) ∧ C.emb (f s) * x = C.emb a := by
    obtain ⟨a, s, u, h⟩ := C.exists_frac x
    obtain ⟨d, hd⟩ : s ∣ f (g s) := fg s ▸ dvd_pow (dvd_pow_self _ (by omega)) (by omega)
    refine ⟨g s, d * a, C.isUnit_emb fun x e => ?_, by simp only [hd, map_mul, ← h]; ring⟩
    have : f x = 0 := C.emb_eq_zero.1 (((u.pow q).pow q).mul_right_eq_zero.1 (by simpa [fg, frob_apply] using congr(C.emb (f $e))))
    exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero ((gf x).symm.trans (by simp [this])))
  choose s a u h using H
  refine ⟨F, e, fun τ mul => ?_⟩
  choose T hT using fun x => (u x).dvd (a := C.emb (τ (a x)))
  have key {x} (t c) (e : C.emb (f t) * x = C.emb c) : C.emb t * T x = C.emb (τ c) := (u x).mul_left_cancel <| by
    rw [mul_left_comm, ← hT, ← map_mul, ← map_mul, ← mul, ← mul, show f t * a x = f (s x) * c from C.emb_injective (by simp only [map_mul, ← h, ← e]; ring)]
  refine ⟨.mk' T fun x z => ((u x).mul (u z)).mul_left_cancel ?_, fun x => by simpa using key (x := C.emb x) 1 x, fun z x => ?_⟩
  · rw [← map_mul, key _ (f (s z) * a x + f (s x) * a z)] <;> simp only [map_add, map_mul, mul, hT, ← h] <;> ring
  obtain ⟨c, d, v, E⟩ := C.exists_frac z
  refine (v.mul (u x)).mul_left_cancel ?_
  rw [← map_mul, AddMonoidHom.mk'_apply, key _ (f c * a x)] <;> simp only [map_mul, mul, hT, ← h, ← e, ← E] <;> ring

omit [NeZero q] [IsAlgClosed k] hq in
theorem exists_split {Q : ℕ} {φ : C.A →+* C.A} (f : ∀ x, φ (C.fst x) = C.fst (x ^ Q)) (u : φ C.U = C.U) (y : φ C.Y = C.Y) (T : C.O →+ C.O)
    (mul : ∀ a f, T (a ^ Q * f) = a * T f) : ∃ τ : C.A →+ C.A, (∀ z x, τ (φ z * x) = z * τ x) ∧
      ∀ f (a b : ℕ), τ (C.fst f * (C.U ^ a * C.Y ^ b)) = C.fst (T f) * (C.U ^ a * C.Y ^ b) := by
  obtain ⟨τ, h⟩ : ∃ τ : C.A →+ C.A, ∀ x, C.coeffs (τ x) = (C.coeffs x).mapRange T T.map_zero :=
    ⟨C.coeffs.symm.toAddMonoidHom.comp ((Finsupp.mapRange.addMonoidHom T).comp C.coeffs.toAddMonoidHom), by simp⟩
  have H (f) (a b : ℕ) : τ (C.fst f * (C.U ^ a * C.Y ^ b)) = C.fst (T f) * (C.U ^ a * C.Y ^ b) := by
    induction a using Nat.strong_induction_on generalizing b with | _ a ih => ?_
    obtain l | l := lt_or_ge a (q + 1)
    · exact C.coeffs.injective (by rw [h, C.coeffs_monomial _ (b, ⟨a, l⟩), C.coeffs_monomial _ (b, ⟨a, l⟩), Finsupp.mapRange_single])
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' l
    rw [show C.U ^ (a + (q + 1)) * C.Y ^ b = C.U ^ a * C.Y ^ (b + q) + C.U ^ a * C.Y ^ (b + 1) by rw [pow_add, ← U_pow]; ring, mul_add, map_add,
      ih a (by omega), ih a (by omega), mul_add]
  refine ⟨τ, fun z x => ?_, H⟩
  rw [← C.sum_coeffs z, ← C.sum_coeffs x]
  simp only [Finsupp.sum, map_sum, Finset.sum_mul_sum, H]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => .trans (.trans (congrArg τ ?_) (H (C.coeffs z i ^ Q * C.coeffs x j) (i.2 + j.2) (i.1 + j.1))) ?_
  all_goals simp only [map_mul, map_pow, f, u, y, mul]; ring

structure Maps (b : ℕ) extends C.plane.Frobenii q b where
  fst₁ (f) : F₁ (C.emb (C.fst f)) = C.emb (C.fst f) ^ q ^ 2
  fst₂ (f) : F₂ (C.emb (C.fst f)) = C.emb (C.fst f)
  snd₁ : F₁ (C.emb C.U) = C.emb C.U ∧ F₁ (C.emb C.Y) = C.emb C.Y
  snd₂ : F₂ (C.emb C.U) = C.emb C.U ^ q ^ 2 ∧ F₂ (C.emb C.Y) = C.emb C.Y ^ q ^ 2
  coords : C.plane.Coords F₂ (q ^ 2) b ((q ^ 2 : ℕ) - 1) 1

omit [NeZero q] [IsAlgClosed k] hq in
theorem exists_iterate : ∀ e : ℕ, ∃ T : C.O →+ C.O, T 1 = 1 ∧ (∀ a f, T (a ^ p ^ e * f) = a * T f) ∧ ∀ j : ℤ, ∀ f ∈ C.F ((p ^ e : ℕ) * j), T f ∈ C.F (j + (e * κ : ℕ)) ∨ p = 0
  | 0 => ⟨.id _, by simp +contextual⟩
  | e + 1 => by
    obtain ⟨T, one, mul, mem⟩ := exists_iterate e
    refine ⟨C.τ.comp T, by simp [one, C.τ_one], by simp [pow_succ', pow_mul, mul, C.τ_mul], fun j f h => or_iff_not_imp_right.2 fun n => ?_⟩
    have : (e * κ : ℤ) ≤ p * (e * κ) := le_mul_of_one_le_left (by positivity) (by omega)
    exact C.mono (C.τ_mem (j + e * κ) _ (C.mono ((mem (p * j) f (by simpa [pow_succ, mul_assoc] using h)).resolve_right n) (by push_cast; linarith))) (by push_cast; linarith)

theorem nonempty_maps (B : Herm.Coords k q) (hB : B.Bounded b) {e : ℕ} (he : p ^ e = q ^ 2) (n : p ≠ 0) (le : e * κ ≤ b) : Nonempty (C.Maps b) := by
  have l := (hq.out k).two_le
  obtain ⟨f, f₀, fu, fy⟩ := C.exists_hom (C.fst.toRingHom.comp ((frob q).comp (frob q))) C.U_pow
  replace f₀ (x) : f (C.fst x) = C.fst (x ^ q ^ 2) := by rw [f₀, sq, pow_mul]; rfl
  obtain ⟨g, g₀, g₁⟩ : ∃ g : C.A →+* C.A, (∀ x, g (C.fst x) = C.fst x) ∧ ∀ x, g (C.snd x) = C.snd (B.φ x) :=
    ⟨(Algebra.TensorProduct.productMap C.fst (C.snd.comp B.φ)).comp C.equiv.symm.toAlgHom, by simp [fst, snd, -equiv_tmul, ← map_mul]⟩
  have fg (x) : f (g x) = frob q (frob q x) := by
    refine C.ringHom_ext (φ := f.comp g) (ψ := (frob q).comp (frob q)) ?_ ?_ ?_ x <;> simp [f₀, fu, fy, g₀, g₁, B.φ_u, B.φ_y, frob_apply, sq, pow_mul]
  have gf (x) : g (f x) = frob q (frob q x) := by
    refine C.ringHom_ext (φ := g.comp f) (ψ := (frob q).comp (frob q)) ?_ ?_ ?_ x <;> simp [f₀, fu, fy, g₀, g₁, B.φ_u, B.φ_y, frob_apply, sq, pow_mul]
  obtain ⟨F₁, e₁, H₁⟩ := C.exists_partial fg gf
  obtain ⟨F₂, e₂, H₂⟩ := C.exists_partial gf fg
  have split₁ : C.plane.Splits F₁ (q ^ 2) 1 b 0 := by
    obtain ⟨T, one, mul, mem⟩ := he ▸ C.exists_iterate e
    obtain ⟨τ, mul, mono⟩ := C.exists_split f₀ fu fy T mul
    obtain ⟨τ', E, mul⟩ := H₁ τ mul
    refine ⟨⟨⟨by positivity, one_pos⟩, by simp [plane_w, e₁, f₀], by simp [plane_y, e₁, fy], ?_⟩, τ', by simpa [one] using (E _).trans congr(C.emb $(mono 1 0 0)), mul, ?_⟩
    all_goals rintro j m _ ⟨x, h, rfl⟩
    · refine ⟨f x, monomial_induction h (fun x h a b l => ?_) (by simp) (by simp +contextual [add_mem]), (e₁ x).symm⟩
      simpa [f₀, fu, fy] using C.monomial_mem (C.mono (j := q ^ 2 * j) (SetLike.pow_mem_graded (q ^ 2) h) le_rfl) a b l
    · refine ⟨τ x, monomial_induction h (fun x h a b l => ?_) (by simp) (by simp +contextual [add_mem]), (E x).symm⟩
      rw [mono]
      exact C.monomial_mem (C.mono ((mem j x h).resolve_right n)) a b (by omega)
  have H (i) : ∃ T : C.K →+ C.K, (∀ z x, T (F₂ z * x) = z * T x) ∧ ∀ f g, T (C.emb (C.fst f * C.snd g)) = C.emb (C.fst f * C.snd (B.l i g)) := by
    obtain ⟨τ, h⟩ : ∃ τ : C.A →+ C.A, ∀ f g, τ (C.equiv (f ⊗ₜ g)) = C.equiv (f ⊗ₜ B.l i g) := ⟨(C.equiv.toLinearEquiv.conj ((B.l i).lTensor _)).toAddMonoidHom, fun _ _ => rfl⟩
    simp only [equiv_tmul] at h
    refine (H₂ τ fun z x => C.induction z (fun a b => C.induction x (fun c d => ?_) (by simp +contextual [mul_add])) (by simp +contextual [add_mul])).imp
      fun T H => ⟨H.2, fun _ _ => by rw [H.1, h]⟩
    rw [map_mul g, g₀, g₁, mul_mul_mul_comm, ← map_mul C.fst, ← map_mul C.snd, h, h, B.mul, map_mul, map_mul, mul_mul_mul_comm]
  choose T mul E using H
  have mem (i) (j m : ℤ) : ∀ z ∈ C.plane.S j ((q ^ 2 : ℕ) * m), T i z ∈ C.plane.S j (m + b) := by
    rintro _ ⟨x, h, rfl⟩
    exact box_induction h (fun f a g b => ⟨_, mul_box a (hB i m g b), (E ..).symm⟩) (by simp +contextual [add_mem])
  obtain ⟨i, one⟩ := B.one
  refine ⟨⟨F₁, F₂, l, split₁, ⟨⟨one_pos, by positivity⟩, by simp [plane_w, e₂, g₀], by simp [plane_y, e₂, g₁, B.φ_y], ?_⟩, T i, by simpa [one] using E i 1 1, mul i,
    by simpa using mem i⟩, by simp [e₁, f₀], by simp [e₂, g₀], by simp [e₁, fu, fy], by simp [e₂, g₁, B.φ_u, B.φ_y], T, (C.emb C.U ^ ·.1), mul, mem,
    fun i => C.plane.mono (C.plane.pow (C.snd_mem Herm.u_mem) _), fun z => ?_⟩
  · rintro j m _ ⟨x, h, rfl⟩
    refine ⟨g x, monomial_induction h (fun x h a b l => ?_) (by simp) (by simp +contextual [add_mem]), (e₂ x).symm⟩
    simpa [g₀, g₁, B.φ_u, B.φ_y, ← pow_mul] using C.monomial_mem (m := q ^ 2 * m) h (q ^ 2 * a) (q ^ 2 * b) (by push_cast; rw [← mul_add]; gcongr)
  have sum (x) : ∑ i, F₂ (T i (C.emb x)) * C.emb C.U ^ i.1 = C.emb x := C.induction x
    (fun f x => by simp only [E, e₂]; simpa [g₀, g₁, Finset.mul_sum, mul_assoc] using congr(C.emb (C.fst f * C.snd $(B.sum x))))
    (by simp +contextual [add_mul, Finset.sum_add_distrib])
  obtain ⟨a, s, u, h⟩ := C.exists_frac z
  obtain ⟨d, hd⟩ : s ∣ g (f s) := gf s ▸ dvd_pow (dvd_pow_self _ (by omega)) (by omega)
  have : C.emb (d * a) = F₂ (F₁ (C.emb s)) * z := by simp only [e₁, e₂, hd, map_mul, ← h]; ring
  exact ((u.map F₁).map F₂).mul_left_cancel (by simpa [this, mul, Finset.mul_sum, mul_assoc, -map_mul, F₂.map_mul] using sum (d * a))

end

end ArthurParameters.Spectator.Curve
