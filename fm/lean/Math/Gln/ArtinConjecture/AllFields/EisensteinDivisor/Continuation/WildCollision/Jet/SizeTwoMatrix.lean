import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.Reciprocity
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  [CharP k p] {P R m : Type} [CommRing P] [Algebra k P] [CommRing R] [Algebra k R] [Algebra A R] [IsScalarTower A k R] [Fintype m] [DecidableEq m]

variable (S A k) in
def Fam (d : Bool) (L : F.G → P) (B : Matrix m m P) (u : Matrix F.G m P) (s : Matrix F.Prime m P) : Prop :=
  ∀ ⦃R : Type⦄ [CommRing R] [Algebra k R] [Algebra A R] [IsScalarTower A k R] (J : P →ₐ[k] R) {L' : F.G → R}, (∀ g, J (L g) = L' g) → IsCont A L' →
    IsArrowPresentation S A d L' (B.map J) (u.map J) (s.map J)

theorem Fam.red {d L u s Q} {B : Matrix m m P} {C : Matrix (Fin 2) (Fin 2) P} (h : Fam S A k d L B u s) (r : Red B C Q) : Fam S A k d L C (u * Q) (s * Q) :=
  fun R _ _ _ _ J _ e c => by
    have := (h J e c).red (r.map J.toRingHom)
    simpa [Matrix.map_mul] using this

def jet (J : P →ₐ[k] R) (D : Derivation k P P) : P →ₐ[k] DualNumber R where
  toFun a := inl (J a) + inr (J (D a))
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul_comm]
  commutes' _ := by simp [algebraMap_eq_inl']
@[simp] theorem fst_jet (J : P →ₐ[k] R) (D a) : (jet J D a).fst = J a := add_zero _
@[simp] theorem snd_jet (J : P →ₐ[k] R) (D a) : (jet J D a).snd = J (D a) := zero_add _

variable (S A) in
structure Two (X : Dat F k) (o : P →ₐ[k] k) (D : (F.G → k) →ₗ[k] Derivation k P P) where
  L : F.G → P
  hL : ∀ g, o (L g) = X.ℓ g
  hD : ∀ ξ ∈ S.homs k, IsCont A ξ ∧ ∀ g, D ξ (L g) = ξ g • L g
  C : Matrix (Fin 2) (Fin 2) P
  u : Matrix F.G (Fin 2) P
  s : Matrix F.Prime (Fin 2) P
  fam : Fam S A k (up X.v) L C u s
  dual : ∃ u s, Fam S A k (!up X.v) (fun g => L g⁻¹) Cᵀ u s
  zero : ∀ i j, o (C i j) = 0
  ev : Gives S (up X.v) X.ℓ 0 (fun w => if w = X.v then 1 else 0) (C.map o) (u.map o) (s.map o) ![1, 0]
  b : ∀ x, ∃ t, Gives S (up X.v) X.ℓ (x 1 • X.b) t (C.map o) (u.map o) (s.map o) x

variable {X : Dat F k} {o : P →ₐ[k] k} {D : (F.G → k) →ₗ[k] Derivation k P P} (H : Coll S A X)
include H

theorem Coll.exists_two [IsLocalRing P] {L : F.G → P} (hL : ∀ g, o (L g) = X.ℓ g) (hD : ∀ ξ ∈ S.homs k, IsCont A ξ ∧ ∀ g, D ξ (L g) = ξ g • L g)
    {B : Matrix m m P} {u s u' s'} (f : Fam S A k (up X.v) L B u s) (f' : Fam S A k (!up X.v) (fun g => L g⁻¹) Bᵀ u' s') :
    ∃ W : Two S A X o D, Associated W.C.det B.det := by
  have h := f o hL H.cont
  obtain ⟨t, ht, -⟩ := H.arr H.hb (by simp [sub_eq_zero]) fun w a b => (H.sb w a b).1
  obtain ⟨x₁, z₁, m₁, a₁, b₁⟩ := h.surj ht
  obtain ⟨x₀, z₀, m₀, a₀, b₀⟩ := h.surj (b := fun _ => 0) (t := fun w => if w = X.v then 1 else 0)
    ⟨⟨by simp, .const 0, by simp⟩, fun w _ _ g m => by split_ifs with e; exacts [by simp [H.triv g (e ▸ m)], by simp]⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix m (Fin 2) k, ∀ y, Y *ᵥ y = y 0 • x₀ + y 1 • x₁ := ⟨of fun i => ![x₀ i, x₁ i], fun y => by ext; simp [mulVec, dotProduct, mul_comm]⟩
  have K (y : Fin 2 → k) (c) {β r} (a : ∀ g, β g = y 1 * X.b g + (X.ℓ g * c - c))
      (b : ∀ w ∈ S.primes, up w = up X.v → r w = y 0 * (if w = X.v then 1 else 0) + y 1 * t w + c) :
      Gives S (up X.v) X.ℓ β r (B.map o) (u.map o) (s.map o) (Y *ᵥ y) := by
    simp only [Gives, hY, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, z₀, z₁]
    exact ⟨by simp, y 0 * m₀ + y 1 * m₁ + c, fun g => by linear_combination a g + y 0 * a₀ g + y 1 * a₁ g,
      fun w i j => by linear_combination b w i j + y 0 * b₀ w i j + y 1 * b₁ w i j⟩
  have inj (y) (z : Y *ᵥ y = 0) : y = 0 := by
    obtain ⟨-, c, a, b⟩ := z ▸ K y 0 (fun _ => rfl) fun _ _ _ => rfl
    have n := H.nb (y 1) c fun g _ => by simpa using a g
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [n] using b _ (H.wild.mem S) rfl, n.1⟩)
  obtain ⟨C, Q, Q', r, r', rfl, z, e⟩ := exists_red (B := B) o.toRingHom (fun a => ⟨_, o.commutes a⟩) inj fun x => ⟨fun z => by
    obtain ⟨y, c, a, b⟩ := H.span ht (h.arr (.self z))
    exact ⟨_, h.inj (K ![(s.map o *ᵥ x) X.v - c - y * t X.v, y] c a fun w i j => by
      by_cases e : w = X.v; exacts [by simp [e], by simp [e, b w i j e]]) (.self z)⟩, fun ⟨y, e⟩ => e ▸ (K y 0 (fun _ => rfl) fun _ _ _ => rfl).1⟩
  have K' {y β r} (h : Gives S (up X.v) X.ℓ β r (B.map o) (u.map o) (s.map o) (Q.map o.toRingHom *ᵥ y)) :
      Gives S (up X.v) X.ℓ β r (C.map o) ((u * Q).map o) ((s * Q).map o) y := by
    obtain ⟨y', e, h'⟩ := (‹Red B C Q›.map o.toRingHom).gives.1 h
    obtain rfl := sub_eq_zero.1 (inj (y' - y) (by rw [mulVec_sub, e, sub_self]))
    simpa [Matrix.map_mul] using h'
  exact ⟨⟨L, hL, hD, C, _, _, f.red r, ⟨_, _, f'.red r'⟩, congrFun₂ z, K' (K _ 0 (by simp) (by simp)), fun x => ⟨_, K' (K x 0 (by simp) fun _ _ _ => rfl)⟩⟩, e⟩

omit H in
def wedge (x y : Fin 2 → k) : k := x 0 * y 1 - x 1 * y 0
omit H in
theorem exists_smul {x y : Fin 2 → k} (n : x ≠ 0) (h : wedge x y = 0) : ∃ t : k, y = t • x := by
  obtain ⟨i, (hi : x i ≠ 0)⟩ := Function.ne_iff.1 n
  refine ⟨y i / x i, funext fun j => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, wedge] at h ⊢
  field_simp
  fin_cases i <;> fin_cases j <;> simp <;> grind

namespace Two
variable (W : Two S A X o D) {ξ : F.G → k}
local notation "𝛔" => cst k (Fld.σ F)

def col (j : Fin 2) : (F.G → k) →ₗ[k] Fin 2 → k := ⟨⟨fun ξ i => o (D ξ (W.C i j)), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
omit H in
theorem col_eq (ξ i j) : o (D ξ (W.C i j)) = W.col j ξ i := rfl

theorem lifts_iff (hξ : ξ ∈ S.homs k) (J : P →ₐ[k] R) {L} (e : ∀ g, J (W.L g) = L g) (c : IsCont A L) {b t x}
    (h : Gives S (up X.v) L b t (W.C.map J) (W.u.map J) (W.s.map J) x) : Lifts S A (up X.v) L b (fun g => algebraMap k R (ξ g)) t ↔
      ∃ y : Fin 2 → R, ∀ i, ∑ j, J (W.C i j) * y j + ∑ j, J (D ξ (W.C i j)) * x j = 0 := by
  have := (W.fam (jet J (D ξ)) (L' := tw L fun g => algebraMap k R (ξ g)) (fun g => by ext <;> simp [e, (W.hD ξ hξ).2, Algebra.smul_def])
    (cont_tw c ((W.hD ξ hξ).1.map (IsScalarTower.toAlgHom A k R).toLinearMap))).lifts_iff (b := b) (t := t) (x := x)
  simp only [Matrix.map_map, Function.comp_def, fst_jet, snd_jet, funext_iff] at this
  exact this (W.fam J e c) h

omit H in
theorem hLσ (g) : jet o (D 𝛔) (W.L g) = tw X.ℓ 𝛔 g := by ext <;> simp [W.hL, (W.hD _ (cst_mem S.σ_mem)).2]
theorem cσ : IsCont A (tw X.ℓ 𝛔) := cont_tw H.cont (cst_hom A k S.σ_mem).cont

theorem y_iff (hξ : ξ ∈ S.homs k) : (Lifts S A (up X.v) X.ℓ 0 ξ fun w => if w = X.v then 1 else 0) ↔ W.col 0 ξ = 0 :=
  (W.lifts_iff H hξ o W.hL H.cont W.ev).trans (by simp [W.zero, col_eq, funext_iff])

theorem y_zero (hξ : ξ ∈ S.homs k) (z : ∀ g ∈ Dec X.v, ξ g = 0) : W.col 0 ξ = 0 :=
  (W.y_iff H hξ).1 <| ⟨0, fun w => inl (if w = X.v then 1 else 0), ⟨⟨by simp, .const 0, by simp⟩, fun w _ _ g m => by
    split_ifs with e; exacts [by simp [tw, z g (e ▸ m), H.triv g (e ▸ m)], by simp]⟩, fun _ => rfl, fun _ _ _ => rfl⟩

theorem y_ne (hξ : ξ ∈ S.homs k) {ξ'} (h : ξ' = 𝛔 ∨ ξ' = X.c) (e : ∀ g ∈ Dec X.v, ξ g = ξ' g) : W.col 0 ξ ≠ 0 := fun z => by
  obtain ⟨β, t, a, b⟩ := lifts_zero ((W.y_iff H hξ).2 z)
  exact one_ne_zero (H.gen ξ' h β t 1 a (fun w i j n g m => by simp [b w (i.mem S) j g m, n])
    fun g m => by simp [b _ (H.wild.mem S) rfl g m, H.triv g m, e g m]).1

theorem orth (hξ : ξ ∈ S.homs k) (a b : k) (h : W.col 0 ξ = a • W.col 0 𝛔 + b • W.col 1 𝛔) : Invt A X.v (fun g h => ξ g * X.c h) 0 := by
  obtain ⟨-, y, h1, h2⟩ := W.ev
  refine H.recip ⟨fun _ _ _ _ => hξ.1 _ _, (W.hD ξ hξ).1⟩ ((W.lifts_iff H hξ _ W.hLσ (cσ H) (x := ![inr 1, 0])
    ⟨?_, inr y, fun g => ?_, fun w i j => ?_⟩).2 ⟨![inl (-a), inl (-b)], fun i => ?_⟩)
  · ext <;> simp [mulVec, dotProduct, W.zero]
  · simpa [mulVec, dotProduct, TrivSqZeroExt.ext_iff, mul_comm] using h1 g
  · simpa [mulVec, dotProduct, TrivSqZeroExt.ext_iff, apply_ite fst, apply_ite snd] using h2 w i j
  · ext <;> simp [W.zero, col_eq, h]; ring

variable {a : k} (ω : W.col 1 (cst k F.σ) = a • W.col 0 (cst k F.σ))
include ω

theorem all_lift (hξ : ξ ∈ S.homs k) (z : ∀ j, W.col j ξ = 0) {c : k}
    (e : ∀ i, o (D 𝛔 (D ξ (W.C i 1))) - a * o (D 𝛔 (D ξ (W.C i 0))) = c * W.col 0 𝛔 i) {b t} (h : Arr S A (up X.v) (tw X.ℓ 𝛔) b t) :
    Lifts S A (up X.v) (tw X.ℓ 𝛔) b (fun g => inl (ξ g)) t := by
  obtain ⟨x, hx⟩ := (W.fam _ W.hLσ (cσ H)).surj h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (W.y_ne H (cst_mem S.σ_mem) (.inl rfl) fun _ _ => rfl)
  have : (∑ j, jet o (D 𝛔) (W.C i j) * x j).snd = 0 := congr(($(hx.1) i).snd)
  simp [W.zero, col_eq, ω] at this
  replace : (x 0).fst = -a * (x 1).fst := mul_left_cancel₀ hi (by linear_combination this)
  refine (W.lifts_iff H hξ _ W.hLσ (cσ H) hx).2 ⟨![inl (-c * (x 1).fst), 0], fun i => ?_⟩
  ext <;> simp [W.zero, col_eq, z, this]
  linear_combination (x 1).fst * e i

theorem exists_b : ∃ b t m, Arr S A (up X.v) (tw X.ℓ 𝛔) b t ∧ ∀ g, X.b g = (b g).fst + (X.ℓ g * m - m) := by
  obtain ⟨t, -, m, h, -⟩ := W.b ![-a, 1]
  refine ⟨_, _, m, (W.fam _ W.hLσ (cσ H)).arr (.self (x := ![inl (-a), 1]) ?_), by simpa [mulVec, dotProduct] using h⟩
  ext <;> simp [mulVec, dotProduct, W.zero, col_eq, ω, mul_comm]

theorem exists_c : ∃ c : (Fin 3 → k) →ₗ[k] F.G → DualNumber k, ∀ x, (∃ t, Arr S A (!up X.v) (fun g => tw X.ℓ 𝛔 g⁻¹) (c x) t) ∧
    ∀ m, (∀ g, c x g = tw X.ℓ 𝛔 g⁻¹ * m - m) → x = 0 := by
  obtain ⟨u, s, f⟩ := W.dual
  have h := f _ (fun g => W.hLσ g⁻¹) ((cσ H).comp continuous_inv)
  let y : (Fin 3 → k) →ₗ[k] Fin 2 → DualNumber k :=
    Fintype.linearCombination k ![![inr 1, 0], ![0, inr 1], ![inl (W.col 0 𝛔 1), inl (-W.col 0 𝛔 0)]]
  refine ⟨(u.map (jet o (D 𝛔))).mulVecLin.restrictScalars k ∘ₗ y, fun x => ?_⟩
  have z : W.Cᵀ.map (jet o (D 𝛔)) *ᵥ y x = 0 := by
    ext i <;> fin_cases i <;> simp [y, Fintype.linearCombination_apply, Fin.sum_univ_three, mulVec, dotProduct, W.zero, col_eq, ω] <;> ring
  have ar := h.arr (.self z)
  refine ⟨⟨_, ar⟩, fun m (e : ∀ g, (u.map (jet o (D 𝛔)) *ᵥ y x) g = _) => ?_⟩
  have := h.inj (.self z) (y := 0) ⟨mulVec_zero _, m, fun g => by rw [e, mulVec_zero]; simp, fun w i j => by
    obtain ⟨g, hg, ne⟩ := H.ne w i fun e => by simp [e] at j
    rw [mulVec_zero, Pi.zero_apply]
    exact ((isUnit_iff_isUnit_fst (x := tw X.ℓ 𝛔 g⁻¹ - 1)).2 (by simpa [sub_eq_zero])).mul_left_cancel (by linear_combination e g - ar.spl w i j g hg)⟩
  have n := W.y_ne H (cst_mem S.σ_mem) (.inl rfl) fun _ _ => rfl
  simp [y, Fintype.linearCombination_apply, Fin.sum_univ_three, funext_iff, Fin.forall_fin_succ, TrivSqZeroExt.ext_iff] at this n ⊢
  clear * - this n
  tauto

end Two
end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
