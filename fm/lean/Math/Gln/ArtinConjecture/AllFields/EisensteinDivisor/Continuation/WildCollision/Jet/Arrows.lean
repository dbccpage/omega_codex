import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrixDefs
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  {R R' m n : Type} [CommRing R] [Algebra A R] [CommRing R'] [Algebra A R'] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
section
variable (A S) (d : Bool) (L b ξ : F.G → R) (t : F.Prime → R)
structure Coc : Prop where
  mul : ∀ g h, b (g * h) = b g + L g * b h
  cont : IsCont A b
  unr : ∀ g ∈ inertiaOff F.G S.set, b g = 0
def Spl (w : F.Prime) (s : R) : Prop := ∀ g ∈ Dec w, b g = L g * s - s
structure Arr : Prop extends Coc S A L b where
  spl : ∀ w ∈ S.primes, up w = d → Spl L b w (t w)
def tw (g : F.G) : DualNumber R := inl (L g) + inr (ξ g * L g)
@[simp] theorem fst_tw (g) : (tw L ξ g).fst = L g := add_zero _
@[simp] theorem snd_tw (g) : (tw L ξ g).snd = ξ g * L g := zero_add _
def Lifts : Prop := ∃ b' t', Arr S A d (tw L ξ) b' t' ∧ (∀ g, (b' g).fst = b g) ∧ ∀ w ∈ S.primes, up w = d → (t' w).fst = t w
variable (B : Matrix m m R) (u : Matrix F.G m R) (s : Matrix F.Prime m R)
def Gives (x : m → R) : Prop := B *ᵥ x = 0 ∧ ∃ y, (∀ g, b g = (u *ᵥ x) g + (L g * y - y)) ∧ ∀ w ∈ S.primes, up w = d → t w = (s *ᵥ x) w + y
structure IsArrowPresentation : Prop where
  arr : ∀ {x b t}, Gives S d L b t B u s x → Arr S A d L b t
  surj : ∀ {b t}, Arr S A d L b t → ∃ x, Gives S d L b t B u s x
  inj : ∀ {x y b t}, Gives S d L b t B u s x → Gives S d L b t B u s y → x = y
end
variable {d : Bool} {L b ξ : F.G → R} {t : F.Prime → R} {B : Matrix m m R} {u : Matrix F.G m R} {s : Matrix F.Prime m R} {x : m → R}

theorem cont_snd {f : F.G → DualNumber R} (h : IsCont A f) : IsCont A fun g => (f g).snd := h.map ((sndHom R R).restrictScalars A)
theorem cont_inr (h : IsCont A b) : IsCont A fun g => (inr (b g) : DualNumber R) := h.map ((inrHom R R).restrictScalars A)
theorem cont_inl (h : IsCont A b) : IsCont A fun g => (inl (b g) : DualNumber R) := h.map (inlAlgHom A R R).toLinearMap
theorem cont_tw (h : IsCont A L) (h' : IsCont A ξ) : IsCont A (tw L ξ) := (cont_inl h).add (cont_inr (h'.mul h))

theorem Coc.deep (h : Coc S A L b) {w : Place p} (hw : w.IsDeep F.G) {x : F.G} (hx : ↑x ∈ w.D) (u : IsUnit (L x - 1)) :
    ∃ s, ∀ g : F.G, ↑g ∈ w.D → b g = L g * s - s := by
  obtain ⟨s, hs⟩ := u.dvd (a := b x)
  refine ⟨s, fun g hg => u.mul_left_cancel ?_⟩
  have := congrArg b (show g * x = x * g from Subtype.ext (hw.commute ⟨hg, g.2⟩ ⟨hx, x.2⟩))
  rw [h.mul, h.mul] at this
  linear_combination (L g - 1) * hs - this

theorem lifts_zero : Lifts S A d L 0 ξ t → ∃ (β : F.G → R) (s : F.Prime → R), Coc S A L β ∧
    ∀ w ∈ S.primes, up w = d → ∀ g ∈ Dec w, β g = L g * s w + ξ g * L g * t w - s w := by
  rintro ⟨b, s, h, e, e'⟩
  exact ⟨fun g => (b g).snd, fun w => (s w).snd, ⟨by simp [h.mul, e], cont_snd h.cont, fun g m => by simp [h.unr g m]⟩,
      fun w a c g m => by simp [h.spl w a c g m, e' w a c]⟩

theorem Gives.self (h : B *ᵥ x = 0) : Gives S d L (u *ᵥ x) (s *ᵥ x) B u s x := ⟨h, 0, by simp⟩

theorem IsArrowPresentation.lifts_iff {B : Matrix m m (DualNumber R)} {u s} (h : IsArrowPresentation S A d (tw L ξ) B u s) (h₀ : IsArrowPresentation S A d L (B.map fst) (u.map fst) (s.map fst))
    (hx : Gives S d L b t (B.map fst) (u.map fst) (s.map fst) x) : Lifts S A d L b ξ t ↔ ∃ y, B.map fst *ᵥ y + B.map snd *ᵥ x = 0 := by
  have f1 {l : Type} (M : Matrix l m (DualNumber R)) (x i) : ((M *ᵥ x) i).fst = (M.map fst *ᵥ fun j => (x j).fst) i := by
    simp [mulVec, dotProduct, fst_sum]
  have f2 (x i) : ((B *ᵥ x) i).snd = ((B.map fst *ᵥ fun j => (x j).snd) + B.map snd *ᵥ fun j => (x j).fst) i := by
    simp [mulVec, dotProduct, snd_sum, Finset.sum_add_distrib]
  constructor
  · rintro ⟨b', t', a, e, e'⟩
    obtain ⟨z, hz, y, h1, h2⟩ := h.surj a
    obtain rfl := h₀.inj hx (y := fun j => (z j).fst) ⟨by ext; simp [← f1, hz], y.fst, by simp [← e, h1, f1], fun w a c => by simp [← e' w a c, h2 w a c, f1]⟩
    exact ⟨fun j => (z j).snd, funext fun i => by rw [← f2, hz]; rfl⟩
  · obtain ⟨hx, y, h1, h2⟩ := hx
    rintro ⟨z, hz⟩
    exact ⟨_, _, h.arr (x := fun j => inl (x j) + inr (z j)) ⟨by ext <;> simp [f1, f2, hx, hz, -Pi.add_apply], inl y, fun _ => rfl, fun _ _ _ => rfl⟩,
      by simp [f1, h1], fun w a c => by simp [f1, h2 w a c]⟩

def Red (B : Matrix m m R) (C : Matrix n n R) (Q : Matrix m n R) : Prop := ∃ (V : Matrix m n R) (W N : Matrix n m R) (H : Matrix m m R),
  B * Q = V * C ∧ C * W = N * B ∧ W * Q + C = 1 ∧ Q * W + H * B = 1

theorem Red.map {C : Matrix n n R} {Q} (h : Red B C Q) (f : R →+* R') : Red (B.map f) (C.map f) (Q.map f) := by
  obtain ⟨V, W, N, H, a, b, c, d⟩ := h
  refine ⟨V.map f, W.map f, N.map f, H.map f, ?_⟩
  simp only [← Matrix.map_mul, ← Matrix.map_add f f.map_add, a, b, c, d]; simp

theorem Red.gives {C : Matrix n n R} {Q} (h : Red B C Q) : Gives S d L b t B u s x ↔ ∃ y, Q *ᵥ y = x ∧ Gives S d L b t C (u * Q) (s * Q) y := by
  obtain ⟨V, W, N, H, a, b, c, d⟩ := h
  simp only [ext_iff_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, Gives] at *
  refine ⟨fun ⟨z, h⟩ => ?_, fun ⟨y, e, z, h⟩ => e ▸ ⟨by rw [a, z, mulVec_zero], h⟩⟩
  have := d x
  rw [z, mulVec_zero, add_zero] at this
  exact ⟨_, this, by rw [b, z, mulVec_zero], by rwa [this]⟩

theorem IsArrowPresentation.red {C : Matrix n n R} {Q} (h : IsArrowPresentation S A d L B u s) (r : Red B C Q) : IsArrowPresentation S A d L C (u * Q) (s * Q) := by
  refine ⟨fun a => h.arr (r.gives.2 ⟨_, rfl, a⟩), fun a => (h.surj a).elim fun _ a => (r.gives.1 a).imp fun _ => And.right, fun {x y _ _} a b => ?_⟩
  have := h.inj (r.gives.2 ⟨_, rfl, a⟩) (r.gives.2 ⟨_, rfl, b⟩)
  obtain ⟨V, W, N, H, -, -, c, -⟩ := r
  rw [← one_mulVec x, ← one_mulVec y, ← c]
  simp only [add_mulVec, ← mulVec_mulVec, this, a.1, b.1]

theorem red_border {V : Matrix m n R} {W : Matrix n m R} {H : Matrix m m R} (h : H * (B + V * W) = 1) :
    Red B (1 - W * (H * V)) (H * V) := by
  have h' := mul_eq_one_comm.1 h
  simp only [mul_add, add_mul, ← eq_sub_iff_add_eq] at h h'
  refine ⟨V, W, W * H, H, ?_⟩
  rw [← Matrix.mul_assoc B, h']
  simp [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, h]

theorem exists_border {B : Matrix m m k} {X : Matrix m n k} (inj : ∀ y, X *ᵥ y = 0 → y = 0) (ex : ∀ x, B *ᵥ x = 0 ↔ ∃ y, X *ᵥ y = x) :
    ∃ (V : Matrix m n k) (W : Matrix n m k), W * X = 1 ∧ (B + V * W).det ≠ 0 := by
  have i := LinearMap.ker_eq_bot'.2 (show ∀ y, X.mulVecLin y = 0 → y = 0 from inj)
  obtain ⟨W, hW⟩ := X.mulVecLin.exists_leftInverse_of_injective i
  replace hW (y) : W (X *ᵥ y) = y := LinearMap.congr_fun hW y
  obtain ⟨N, hN⟩ := (LinearMap.range B.mulVecLin).exists_isCompl
  have a := B.mulVecLin.finrank_range_add_finrank_ker
  rw [show LinearMap.ker B.mulVecLin = LinearMap.range X.mulVecLin from Submodule.ext ex, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 i),
    ← Submodule.finrank_add_eq_of_isCompl hN] at a
  have e := LinearEquiv.ofFinrankEq _ _ (add_left_cancel a)
  refine ⟨LinearMap.toMatrix' (N.subtype ∘ₗ e.toLinearMap), LinearMap.toMatrix' W, ext_iff_mulVec.2 fun y => by simp [← mulVec_mulVec, hW], fun h => ?_⟩
  obtain ⟨x, ne, h⟩ := exists_mulVec_eq_zero_iff.2 h
  simp only [add_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec] at h
  obtain ⟨h1, h2⟩ := Submodule.disjoint_iff_add_eq_zero.1 hN.disjoint ⟨x, rfl⟩ (e (W x)).2 h
  obtain ⟨y, rfl⟩ := (ex x).1 h1
  simp [show y = 0 by simpa [hW] using h2] at ne

theorem exists_red (f : R →+* k) [IsLocalRing R] (su : Function.Surjective f) {X : Matrix m n k} (inj : ∀ y, X *ᵥ y = 0 → y = 0)
    (ex : ∀ x, B.map f *ᵥ x = 0 ↔ ∃ y, X *ᵥ y = x) :
    ∃ (C : Matrix n n R) (Q Q' : _), Red B C Q ∧ Red Bᵀ Cᵀ Q' ∧ Q.map f = X ∧ C.map f = 0 ∧ Associated C.det B.det := by
  obtain ⟨V, W, e, u⟩ := exists_border inj ex
  obtain ⟨V, rfl⟩ : ∃ V' : Matrix m n R, V'.map f = V := su.comp_left.comp_left V
  obtain ⟨W, rfl⟩ : ∃ W' : Matrix n m R, W'.map f = W := su.comp_left.comp_left W
  replace u : IsUnit (B + V * W).det := (IsLocalHom.of_surjective f su).1 _ (by simpa [f.map_det, Matrix.map_add] using u)
  obtain ⟨H, h⟩ := ((isUnit_iff_isUnit_det _).2 u).exists_left_inv
  have h' := mul_eq_one_comm.1 h
  have z : B.map f * X = 0 := ext_iff_mulVec.2 fun y => by simpa using (ex _).2 ⟨y, rfl⟩
  have q : H.map f * V.map f = X := by simpa [Matrix.map_add, Matrix.mul_assoc, Matrix.add_mul, z, e] using congr(($h).map f * X)
  refine ⟨_, _, Hᵀ * Wᵀ, red_border h, ?_, by simpa, by simp [Matrix.map_sub, q, e], u.unit, ?_⟩
  · simpa [Matrix.mul_assoc] using red_border (B := Bᵀ) (V := Wᵀ) (W := Vᵀ) (H := Hᵀ) (by simpa using congrArg transpose h')
  · rw [det_one_sub_mul_comm, mul_comm, u.unit_spec, ← det_mul, mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h']; simp

end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
