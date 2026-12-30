import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.ArtinianAlgebras
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open Function Gal TwoLegCoordinates
variable {κ A B : Type} [Field κ] [CommRing A] [CommRing B] {k N : ℕ} {S R U : ArtinLocalAlgebra κ}

def Fn.Glue (F : Fn κ) : Prop := ∀ (U A B C : ArtinLocalAlgebra κ) (p : U →ₐ[κ] A) (q : U →ₐ[κ] B) (a : A →ₐ[κ] C) (b : B →ₐ[κ] C),
  (∀ s, p s = 0 → q s = 0 → s = 0) → (∀ u v, a u = b v → ∃ s, p s = u ∧ q s = v) →
    ∀ x y, F.map a x = F.map b y → ∃ z, F.map p z = x ∧ F.map q z = y

namespace Form
theorem mem_ent {n} (M : Mat n A) (i j) : M i j ∈ ent M := Ideal.subset_span ⟨i, j, rfl⟩
theorem ent_le {n} {M : Mat n A} {I} : ent M ≤ I ↔ ∀ i j, M i j ∈ I :=
  ⟨fun h i j => h (mem_ent M i j), fun h => Ideal.span_le.2 fun _ ⟨i, j, e⟩ => e ▸ h i j⟩
@[simp] theorem ent_zero {n} : ent (0 : Mat n A) = ⊥ := le_bot_iff.1 (ent_le.2 (by simp))
theorem ent_map {n} (f : S →ₐ[κ] R) (M : Mat n S) : ent (M.map f) = (ent M).map f :=
  le_antisymm (ent_le.2 fun i j => Ideal.mem_map_of_mem _ (mem_ent M i j)) (Ideal.map_le_iff_le_comap.2 (ent_le.2 (mem_ent (M.map f))))
theorem ent_sq {n} {M : Mat n A} : ent M ^ 2 = ⊥ ↔ ∀ i j a b, M i j * M a b = 0 := by
  rw [sq]
  refine ⟨fun h i j a b => h.le (Ideal.mul_mem_mul (mem_ent _ _ _) (mem_ent _ _ _)), fun h => ?_⟩
  rw [ent, Ideal.span_mul_span', Ideal.span_eq_bot]
  rintro _ ⟨_, ⟨i, j, rfl⟩, _, ⟨a, b, rfl⟩, rfl⟩; exact h ..

theorem turn_eq (t ζ : A) (M) : turn t ζ M =
    !![M 0 0 - t * ζ * M 0 1, M 0 1; M 1 0 + ζ * (M 0 0 - M 1 1 - t * ζ * M 0 1), M 1 1 + t * ζ * M 0 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn, orderMul_apply, cst] <;> ring
theorem map_two (f : A → B) (a b c d) : !![a, b; c, d].map f = !![f a, f b; f c, f d] := Matrix.eta_fin_two _
theorem zero_two : !![0, 0; 0, 0] = (0 : Mat 1 A) := (Matrix.eta_fin_two 0).symm
@[simp] theorem turn_zero (t ζ : A) : turn t ζ 0 = 0 := by simp [turn_eq, zero_two]
theorem turn_neg (t ζ : A) (M) : turn t ζ (turn t (-ζ) M) = M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [turn_eq]; ring
@[simp] theorem act_neg (c : TwoLegCoordinates A) (ζ) : (c.act (-ζ)).act ζ = c := TwoLegCoordinates.ext rfl (turn_neg ..) (turn_neg ..)
@[simp] theorem neg_act (c : TwoLegCoordinates A) (ζ) : (c.act ζ).act (-ζ) = c := by simpa only [neg_neg] using act_neg c (-ζ)
@[simp] theorem act_zero (c : TwoLegCoordinates A) : c.act 0 = c := by simp [TwoLegCoordinates.act, turn_eq, ← Matrix.eta_fin_two]
theorem act_map (f : S →ₐ[κ] R) (c : TwoLegCoordinates S) (ζ) : (c.act ζ).map f = (c.map f).act (f ζ) := by simp [TwoLegCoordinates.act, TwoLegCoordinates.map, turn_eq, map_two]
theorem corner_map (f : S →ₐ[κ] R) (t y) : (corner t y).map f = corner (f t) (f y) := by simp [corner, TwoLegCoordinates.map, map_two]
theorem ent_turn (t ζ : A) (M) : ent (turn t ζ M) ≤ ent M := ent_le.2 fun _ _ => by
  simp only [turn, orderMul_apply]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (mem_ent _ _ _)))

structure Bd (k N : ℕ) (c : TwoLegCoordinates A) : Prop where
  t : c.t ^ (N + 1) = 0
  T : ent c.T ^ (k + 1) = ⊥
  m : (ent c.T ⊔ ent c.m) * ent c.m = ⊥

abbrev LegCoordinateIndex := Unit ⊕ (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)
def vec (c : TwoLegCoordinates A) : LegCoordinateIndex → A := Sum.elim (fun _ => c.t) (Sum.elim (fun p => c.T p.1 p.2) fun p => c.m p.1 p.2)
def coordinatesOfVector (v : LegCoordinateIndex → A) : TwoLegCoordinates A := ⟨v (.inl ()), .of fun i j => v (.inr (.inl (i, j))), .of fun i j => v (.inr (.inr (i, j)))⟩
theorem vec_unvec (v : LegCoordinateIndex → S) : vec (coordinatesOfVector v) = v := by ext (_ | _ | _) <;> rfl
theorem vec_map (f : S → R) (c : TwoLegCoordinates S) : vec (c.map f) = f ∘ vec c := by ext (_ | _ | _) <;> rfl

namespace Bd
variable {c d : TwoLegCoordinates S}
theorem of_dvd (pos : 0 < k) (ht : c.t ^ (N + 1) = 0) (y : S) (hy : y ^ (k + 1) = 0) (hT : ∀ i j, y ∣ c.T i j) (hm : ∀ i j, y ^ k ∣ c.m i j) :
    Bd k N c := by
  have a : ent c.T ≤ .span {y} := by simpa only [ent_le, Ideal.mem_span_singleton]
  have b : ent c.m ≤ .span {y} ^ k := by simpa only [ent_le, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have e : Ideal.span {y} ^ (k + 1) = ⊥ := by simp [Ideal.span_singleton_pow, hy]
  exact ⟨ht, eq_bot_mono (Ideal.pow_right_mono a _) e,
    eq_bot_mono (Ideal.mul_mono (sup_le a (b.trans (Ideal.pow_le_self pos.ne'))) b) (by rwa [← pow_succ'])⟩
theorem of_sq {t : S} {m : Mat 1 S} (ht : t ^ (N + 1) = 0) (hm : ∀ i j a b, m i j * m a b = 0) : Bd k N ⟨t, 0, m⟩ :=
  ⟨ht, by simp [pow_succ], by simpa [sq] using ent_sq.2 hm⟩
theorem zero : Bd k N (⟨0, 0, 0⟩ : TwoLegCoordinates S) := of_sq (by simp) (by simp)
theorem of_sep (h : ∀ a, (∀ (R : ArtinLocalAlgebra κ) (f : S →ₐ[κ] R), Bd k N (c.map f) → f a = 0) → a = 0) : Bd k N c := by
  refine ⟨h _ fun R f b => by simpa using b.t, eq_bot_iff.2 fun a ha => h _ fun R f b => b.T.le ?_,
    eq_bot_iff.2 fun a ha => h _ fun R f b => b.m.le ?_⟩ <;>
  simpa only [Ideal.map_pow, Ideal.map_mul, Ideal.map_sup, map_T, map_m, ent_map] using Ideal.mem_map_of_mem f ha
variable (h : Bd k N c)
include h
theorem ok : c.Ok k := ⟨⟨_, h.t⟩, h.T, h.m⟩
theorem mono (t : d.t = c.t) (T : ent d.T ≤ ent c.T) (m : ent d.m ≤ ent c.m) : Bd k N d :=
  ⟨t ▸ h.t, eq_bot_mono (Ideal.pow_right_mono T _) h.T, eq_bot_mono (Ideal.mul_mono (sup_le_sup T m) m) h.m⟩
theorem act (ζ) : Bd k N (c.act ζ) := h.mono rfl (ent_turn _ _ _) (ent_turn _ _ _)
theorem drop : Bd k N ⟨c.t, c.T, 0⟩ := h.mono rfl le_rfl (by simp)
theorem map (f : S →ₐ[κ] R) : Bd k N (c.map f) := by
  constructor <;> simp only [map_t, map_T, map_m, ent_map, ← map_pow, ← Ideal.map_pow, ← Ideal.map_sup, ← Ideal.map_mul, h.t, h.T, h.m,
    map_zero, Ideal.map_bot]
theorem TT (i j a b) : c.T i j ^ k * c.T a b = 0 := h.T.le (by rw [pow_succ]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (mem_ent _ _ _) _) (mem_ent _ _ _))
theorem mT (i j a b) : c.m i j * c.T a b = 0 := h.m.le (Ideal.mul_mem_mul_rev (Ideal.mem_sup_left (mem_ent _ _ _)) (mem_ent _ _ _))
theorem mm (i j a b) : c.m i j * c.m a b = 0 := h.m.le (Ideal.mul_mem_mul (Ideal.mem_sup_right (mem_ent _ _ _)) (mem_ent _ _ _))
theorem nil : ∀ i, vec c i ^ (N + k + 2) = 0
  | .inl _ => pow_eq_zero_of_le (by omega) h.t
  | .inr (.inl (i, j)) => pow_eq_zero_of_le (by omega) ((pow_succ _ _).trans (h.TT i j i j))
  | .inr (.inr (i, j)) => pow_eq_zero_of_le (by omega) ((sq _).trans (h.mm i j i j))
end Bd

structure Univ (k N : ℕ) (C : ∀ S : ArtinLocalAlgebra κ, TwoLegCoordinates S → Prop) (U : ArtinLocalAlgebra κ) (u : TwoLegCoordinates U) : Prop where
  bd : Bd k N u
  gen : Gen (vec u)
  hom : ∀ S c, Bd k N c → C S c → ∃ f : U →ₐ[κ] S, u.map f = c
  sep : ∀ a, (∀ (S : ArtinLocalAlgebra κ) (f : U →ₐ[κ] S), C S (u.map f) → f a = 0) → a = 0

theorem exists_univ (k N) (C : ∀ S : ArtinLocalAlgebra κ, TwoLegCoordinates S → Prop) (S) {c} (b : Bd k N c) (h : C S c) : ∃ U u, Univ k N C U u := by
  obtain ⟨U, u, g⟩ := exists_generic (fun S v => Bd k N (coordinatesOfVector v) ∧ C S (coordinatesOfVector v)) (N + k + 2)
    (fun S v h => by simpa only [vec_unvec] using h.1.nil) S (vec c) ⟨b, h⟩
  exact ⟨U, coordinatesOfVector u, .of_sep fun a H => g.sep a fun S f h => H S f h.1, by rw [vec_unvec]; exact g.gen,
    fun S c b h => (g.hom S (vec c) ⟨b, h⟩).imp fun f e => by exact congrArg coordinatesOfVector e, fun a H => g.sep a fun S f h => H S f h.2⟩

theorem Gen.onto' {u : TwoLegCoordinates U} {c : TwoLegCoordinates S} (h : Gen (vec c)) {f : U →ₐ[κ] S} (e : u.map f = c) : Surjective f :=
  Gen.onto (u := vec u) (by rwa [← vec_map, e])
theorem Gen.ext' {u : TwoLegCoordinates U} (h : Gen (vec u)) {f g : U →ₐ[κ] S} (e : u.map f = u.map g) : f = g := h.ext (by rw [← vec_map, e, vec_map])
theorem map_comp (f : U →ₐ[κ] S) (g : S →ₐ[κ] R) (c : TwoLegCoordinates U) : c.map (g.comp f) = (c.map f).map g := rfl

structure Sec (P : Pair κ k) (N : ℕ) where
  pt : ∀ {S : ArtinLocalAlgebra κ}, TwoLegCoordinates S → P.X S
  co : ∀ {S : ArtinLocalAlgebra κ} {c : TwoLegCoordinates S}, Bd k N c → P.co (pt c) = c
  nat : ∀ {S R : ArtinLocalAlgebra κ} (f : S →ₐ[κ] R) {c : TwoLegCoordinates S}, Bd k N c → P.map f (pt c) = pt (c.map f)
variable {P : Pair κ k}
def Sec.Par (σ : Sec P N) : Prop := ∀ (S : ArtinLocalAlgebra κ) (c : TwoLegCoordinates S), Bd k N c → c.m = 0 → P.Par S (σ.pt c)

def Sec.fr (σ : Sec P N) (ζ : S) (c : TwoLegCoordinates S) : P.X S := P.act ζ (σ.pt (c.act (-ζ)))
theorem Sec.fr_zero (σ : Sec P N) (c : TwoLegCoordinates S) : σ.fr 0 c = σ.pt c := by simp [fr, P.act_zero]
theorem Sec.co_fr (σ : Sec P N) {ζ : S} {c} (h : IsNilpotent ζ) (b : Bd k N c) : P.co (σ.fr ζ c) = c := by
  rw [fr, P.co_act _ _ h, σ.co (b.act _), act_neg]
theorem Sec.map_fr (σ : Sec P N) (f : S →ₐ[κ] R) {ζ : S} {c} (h : IsNilpotent ζ) (b : Bd k N c) :
    P.map f (σ.fr ζ c) = σ.fr (f ζ) (c.map f) := by rw [fr, P.map_act _ _ _ h, σ.nat f (b.act _), act_map, map_neg, fr]

theorem exists_sec (x : P.X R) (b : Bd k N (P.co x)) (gen : Gen (vec (P.co x))) : ∃ σ : Sec P N, σ.pt (P.co x) = x := by
  obtain ⟨U, u, g⟩ := exists_univ k N (fun _ _ => True) R b trivial
  obtain ⟨π, e⟩ := g.hom _ _ b trivial
  obtain ⟨y, hy, hx⟩ := P.lift π (gen.onto' e) u x g.bd.ok e
  obtain ⟨σ, hσ⟩ := g.gen.sec y
  simp only [← vec_map] at hσ
  refine ⟨⟨fun c => σ _ (vec c), fun b => ?_, fun f c b => ?_⟩, by simp only [← e, hσ, hx]⟩ <;> obtain ⟨φ, rfl⟩ := g.hom _ _ b trivial
  · rw [hσ, P.co_map, hy]
  · rw [← map_comp, hσ, hσ, P.map_map]

theorem exists_par (x : P.X R) (b : Bd k N (P.co x)) (gen : Gen (vec (P.co x))) (par : P.Par R x) :
    ∃ (U : ArtinLocalAlgebra κ) (y : P.X U) (π : U →ₐ[κ] R), Bd k N (P.co y) ∧ Gen (vec (P.co y)) ∧ (P.co y).m = 0 ∧ P.map π y = x ∧
      ∀ σ : Sec P N, σ.pt (P.co y) = y → σ.Par := by
  obtain ⟨U, u, g⟩ := exists_univ k N (fun _ c => c.m = 0) R b (P.par_m _ _ par)
  obtain ⟨π, e⟩ := g.hom _ _ b (P.par_m _ _ par)
  have m : u.m = 0 := Matrix.ext fun i j => g.sep _ fun S f h => congrFun₂ h i j
  obtain ⟨y, hy, rfl, hx⟩ := P.par_lift π (gen.onto' e) u x g.bd.ok m e par
  refine ⟨U, y, π, g.bd, g.gen, m, hx, fun σ hσ S c b m => ?_⟩
  obtain ⟨φ, rfl⟩ := g.hom _ _ b m
  rw [← σ.nat _ g.bd, hσ]; exact P.par_map _ _ hy

theorem Sec.fix (σ : Sec P N) {x : P.X S} (b : Bd k N (P.co x)) (h : σ.pt (P.co x) = x) (f : S →ₐ[κ] R) :
    σ.pt (P.co (P.map f x)) = P.map f x := by rw [P.co_map, ← σ.nat _ b, h]

theorem exists_sec_par (x : P.X R) (b : Bd k N (P.co x)) (gen : Gen (vec (P.co x))) (par : P.Par R x) :
    ∃ σ : Sec P N, σ.Par ∧ σ.pt (P.co x) = x := by
  obtain ⟨U, y, π, b', g, -, rfl, H⟩ := exists_par x b gen par
  obtain ⟨σ, e⟩ := exists_sec y b' g
  exact ⟨σ, H σ e, σ.fix b' e π⟩

theorem exists_sec_glue (glue : P.Glue) (x : P.X R) (b : Bd k N (P.co x)) (gen : Gen (vec (P.co x))) {f : R →ₐ[κ] S} (onto : Surjective f)
    (ker : ∀ a, f a = 0 → a ∈ ent (P.co x).m) (par : P.Par S (P.map f x)) : ∃ σ : Sec P N, σ.Par ∧ σ.pt (P.co x) = x := by
  obtain ⟨A, y, π, b', gy, m, e, H⟩ := exists_par (N := N) (P.map f x) (by rw [P.co_map]; exact b.map f)
    (by rw [P.co_map, vec_map]; exact gen.map onto) par
  obtain ⟨U, u, g⟩ := exists_univ k N (fun (S : ArtinLocalAlgebra κ) c => (∃ φ : A →ₐ[κ] S, (P.co y).map φ = c) ∨ ∃ φ : R →ₐ[κ] S, (P.co x).map φ = c)
    R b (.inr ⟨.id κ R, rfl⟩)
  obtain ⟨p, hp⟩ := g.hom _ _ b' (.inl ⟨.id κ A, rfl⟩)
  obtain ⟨q, hq⟩ := g.hom _ _ b (.inr ⟨.id κ R, rfl⟩)
  have inj (s) (h1 : p s = 0) (h2 : q s = 0) : s = 0 := g.sep _ <| by
    rintro S ψ (⟨φ, e⟩ | ⟨φ, e⟩) <;> simp only [← hp, ← hq, ← map_comp] at e <;> simp [← g.gen.ext' e, h1, h2]
  have sq : π.comp p = f.comp q := g.gen.ext' (by simp only [map_comp, hp, hq, ← P.co_map, e])
  obtain ⟨z, rfl, rfl⟩ := glue U A R S p q π f inj (fun a v h => by
    obtain ⟨s, rfl⟩ := gy.onto' hp a
    have := ker (v - q s) (by rw [map_sub, ← h, sub_eq_zero]; exact congr($sq s))
    rw [← hq, map_m, ent_map, Ideal.mem_map_iff_of_surjective _ (gen.onto' hq)] at this
    obtain ⟨d, hd, e⟩ := this
    have := Ideal.mem_map_of_mem p hd
    rw [← ent_map, ← map_m, hp, m, ent_zero] at this
    exact ⟨s + d, by simpa using this, by simp [e]⟩) y x e
  obtain rfl : u = P.co z := congrArg coordinatesOfVector (a₁ := vec u) (a₂ := vec (P.co z)) <| funext fun i => sub_eq_zero.1 <| inj _
    (by simpa [P.co_map, vec_map, sub_eq_zero] using congr(vec $hp i)) (by simpa [P.co_map, vec_map, sub_eq_zero] using congr(vec $hq i))
  obtain ⟨σ, e⟩ := exists_sec z g.bd g.gen
  exact ⟨σ, H σ (σ.fix g.bd e p), σ.fix g.bd e q⟩

end Form
end ArtinAllFields.EF.LocalAtP
