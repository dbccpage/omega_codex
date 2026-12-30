import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def ps_Add {G : Type} [Group G] (l : G → ZMod p) : Prop := ∀ a b : G, l (a * b) = l a + l b

section
variable {G : Type} [Group G] {l : G → ZMod p}

theorem ps_add_one (hl : ps_Add l) : l 1 = 0 := by
  simpa using hl 1 1

theorem ps_add_inv (hl : ps_Add l) (a : G) : l a⁻¹ = -l a := by
  have := hl a a⁻¹
  rw [mul_inv_cancel, ps_add_one hl] at this
  linear_combination -this

theorem ps_add_conj (hl : ps_Add l) (s a : G) : l (s * a * s⁻¹) = l a := by
  rw [hl, hl, ps_add_inv hl]; ring

theorem ps_add_comm (hl : ps_Add l) (a b : G) : l (a * b * a⁻¹ * b⁻¹) = 0 := by
  rw [hl, hl, hl, ps_add_inv hl, ps_add_inv hl]; ring

theorem ps_add_prod (hl : ps_Add l) (L : List G) : l L.prod = (L.map l).sum := by
  induction L with
  | nil => simp [ps_add_one hl]
  | cons a L ih => rw [List.prod_cons, hl, ih, List.map_cons, List.sum_cons]

theorem ps_add_rel (hl : ps_Add l) {g n : ℕ} (α β : Fin g → G) (x : Fin n → G) :
    l (rel α β x) = ∑ c, l (x c) := by
  unfold rel
  rw [hl, ps_add_prod hl, ps_add_prod hl, List.map_ofFn, List.map_ofFn, List.sum_ofFn, List.sum_ofFn]
  simp [ps_add_comm hl]

theorem ps_add_pow (hl : ps_Add l) (a : G) (m : ℕ) : l (a ^ m) = m * l a := by
  induction m with
  | zero => simp [ps_add_one hl]
  | succ m ih => rw [pow_succ, hl, ih]; push_cast; ring

def ps_hom (hl : ps_Add l) : G →* Multiplicative (ZMod p) where
  toFun d := Multiplicative.ofAdd (l d)
  map_one' := by rw [ps_add_one hl]; rfl
  map_mul' a b := by rw [hl]; rfl
end

theorem ps_toAdd_add : ps_Add (fun a : Multiplicative (ZMod p) => Multiplicative.toAdd a) :=
  fun _ _ => rfl

theorem additive_ofAdd_eq_toZMod_mul {h : Multiplicative ℤ_[p] → ZMod p} (hh : ps_Add h) (u : ℤ_[p]) :
    h (Multiplicative.ofAdd u) = PadicInt.toZMod u * h (Multiplicative.ofAdd 1) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hs := PadicInt.toZMod_spec u
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at hs
  obtain ⟨a, ha⟩ := hs
  rw [ZMod.cast_eq_val] at ha
  have hu : u = (((PadicInt.toZMod u).val : ℕ) : ℤ_[p]) + a * p := by rw [ha]; ring
  have e1 : ∀ m : ℕ, Multiplicative.ofAdd ((m : ℕ) : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ m :=
    fun m => by rw [← ofAdd_nsmul, nsmul_one]
  have e2 : Multiplicative.ofAdd (a * p) = (Multiplicative.ofAdd a) ^ p := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  conv_lhs => rw [hu, ofAdd_add, hh, e1, e2, ps_add_pow hh, ps_add_pow hh]
  rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem toZMod_unit_ne_zero (u : ℤ_[p]ˣ) : PadicInt.toZMod (u : ℤ_[p]) ≠ 0 :=
  (u.isUnit.map PadicInt.toZMod).ne_zero

theorem isPGroup_multiplicative_zmod₈ : IsPGroup p (Multiplicative (ZMod p)) := fun a => ⟨1, by
  rw [pow_one, ← ofAdd_toAdd a, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]⟩

theorem ps_map_rel {G H : Type} [Group G] [Group H] (f : G →* H) {g n : ℕ} (α β : Fin g → G)
    (x : Fin n → G) : f (rel α β x) = rel (f ∘ α) (f ∘ β) (f ∘ x) := by
  unfold rel
  simp [map_mul, map_list_prod, List.map_ofFn, Function.comp_def]

section
variable {G : Type} [Group G] [TopologicalSpace G] {g n : ℕ} {α β : Fin g → G} {x : Fin n → G}

theorem ps_mark_uniq (hM : MarkSys p α β x) {l l' : G → ZMod p} (hl : ps_Add l) (hl' : ps_Add l')
    (hc : IsLocallyConstant l) (hc' : IsLocallyConstant l') (ha : ∀ i, l (α i) = l' (α i))
    (hb : ∀ i, l (β i) = l' (β i)) (hx : ∀ c, l (x c) = l' (x c)) : l = l' := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨t, -, hu⟩ := hM.2.2.2 (Multiplicative (ZMod p)) isPGroup_multiplicative_zmod₈ (ps_hom hl ∘ α) (ps_hom hl ∘ β)
    (ps_hom hl ∘ x) (by rw [← ps_map_rel, hM.2.2.1, map_one])
  have h1 := hu (ps_hom hl) ⟨(show IsLocallyConstant (Multiplicative.ofAdd ∘ l) from hc.comp _),
    fun i => rfl, fun i => rfl, fun c => rfl⟩
  have h2 := hu (ps_hom hl') ⟨(show IsLocallyConstant (Multiplicative.ofAdd ∘ l') from hc'.comp _),
    fun i => by show Multiplicative.ofAdd (l' (α i)) = Multiplicative.ofAdd (l (α i)); rw [ha],
    fun i => by show Multiplicative.ofAdd (l' (β i)) = Multiplicative.ofAdd (l (β i)); rw [hb],
    fun c => by show Multiplicative.ofAdd (l' (x c)) = Multiplicative.ofAdd (l (x c)); rw [hx]⟩
  funext d
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun (h1.trans h2.symm) d)

theorem ps_mark_ex (hM : MarkSys p α β x) (a b : Fin g → ZMod p) (ξ : Fin n → ZMod p)
    (hξ : ∑ c, ξ c = 0) : ∃ l : G → ZMod p, ps_Add l ∧ IsLocallyConstant l ∧ (∀ i, l (α i) = a i) ∧
      (∀ i, l (β i) = b i) ∧ ∀ c, l (x c) = ξ c := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hr : rel (Multiplicative.ofAdd ∘ a) (Multiplicative.ofAdd ∘ b) (Multiplicative.ofAdd ∘ ξ) = 1 := by
    have := ps_add_rel (ps_toAdd_add (p := p)) (Multiplicative.ofAdd ∘ a) (Multiplicative.ofAdd ∘ b)
      (Multiplicative.ofAdd ∘ ξ)
    simp only [Function.comp_apply, toAdd_ofAdd, hξ] at this
    exact this
  obtain ⟨t, ⟨ht, h1, h2, h3⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod p)) isPGroup_multiplicative_zmod₈ _ _ _ hr
  refine ⟨fun d => Multiplicative.toAdd (t d), fun a b => by simp, ht.comp _, fun i => ?_,
    fun i => ?_, fun c => ?_⟩
  · simp [h1]
  · simp [h2]
  · simp [h3]
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
