import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Defs
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Function

variable {ι κ β P R R' K : Type} [Fintype β] [CommRing R] [CommRing R'] [Field K]

theorem both_map (f : R →+* R') (w : Pair ι R) : both (fun t => f ∘ w t) = f ∘ both w := by ext; simp [both]
theorem both_smul (e : Bool → R) (w : Pair ι R) : both (fun t => e t • w t) = (e true * e false) • both w := by
  ext; simp [both]; ring

theorem monomialTensorAction_smul (π : κ → κ) (ε : κ → R) (e : R) (v : (β → κ) → R) : monomialTensorAction π ε (e • v) = e • monomialTensorAction π ε v := by
  ext; simp [monomialTensorAction]; ring
theorem monomialTensorAction_comp (π π' : κ → κ) (ε ε' : κ → R) (v : (β → κ) → R) :
    monomialTensorAction π ε (monomialTensorAction π' ε' v) = monomialTensorAction (π' ∘ π) (fun k => ε k * ε' (π k)) v := by
  ext; simp [monomialTensorAction, Finset.prod_mul_distrib, mul_assoc, comp_assoc]

section
variable [Fintype ι] [DecidableEq ι]

theorem tensor_map (f : R →+* R') (w : Pair ι R) (X) : tensor (fun t => f ∘ w t) X = f ∘ tensor w X := by
  ext; simp only [tensor, both_map, comp_apply, map_sum, map_zsmul]
theorem tensor_smul (e : Bool → R) (w : Pair ι R) (X) : tensor (fun t => e t • w t) X = (e true * e false) • tensor w X := by
  ext; simp only [tensor, both_smul, Pi.smul_apply, Finset.smul_sum, smul_comm (e true * e false)]
omit [DecidableEq ι] in
theorem both_monomialTensorAction (π) (ε : ι ⊕ ι → R) (w : Pair ι R) : both (fun t => monomialTensorAction π ε (w t)) = monomialTensorAction π ε (both w) := by
  ext; simp [both, monomialTensorAction, comp_assoc]; ring
theorem tensor_monomialTensorAction (π) (ε : ι ⊕ ι → R) (w : Pair ι R) (X) : tensor (fun t => monomialTensorAction π ε (w t)) X = monomialTensorAction π ε (tensor w X) := by
  ext a
  rw [tensor, both_monomialTensorAction]
  simp only [monomialTensorAction, tensor, Finset.mul_sum, comp_apply, Equiv.prod_comp _ fun i => ε (a i), mul_smul_comm, comp_assoc]
theorem tensor_mem {S : Type} [SetLike S R] [SubringClass S R] {A : S} {w : Pair ι R} (h : ∀ t a, w t a ∈ A) (X a) : tensor w X a ∈ A :=
  sum_mem fun _ _ => zsmul_mem (mul_mem (h _ _) (h _ _)) _
theorem ne_zero_of_tensor {w : Pair ι R} {X a} (h : tensor w X a ≠ 0) (t) : w t ≠ 0 := by
  intro e; cases t <;> simp [tensor, both, e] at h
end

variable {c : ι → ι} {lab : ι → P}

theorem flipPerm_flipPerm (hc : Involutive c) (e e' : ℤˣ) (k) : flipPerm c e' (flipPerm c e k) = flipPerm c (e * e') k := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;> cases k <;> simp [flipPerm, hc _]
@[simp] theorem flipPerm_one : flipPerm c 1 = id := rfl
theorem flipPerm_invol (hc : Involutive c) (e : ℤˣ) : Involutive (flipPerm c e) := fun k => by
  simp [flipPerm_flipPerm hc]

abbrev Sym.gauge (R : Type) [CommRing R] (lab : ι → P) (s : Sym P) (z : ι) : R := (s.2.2 (lab z) : ℤ)

theorem isUnit_sign (e : ℤˣ) : IsUnit ((e : ℤ) : R) := e.isUnit.map (Int.castRingHom R)
theorem sign_mul_self (e : ℤˣ) : ((e : ℤ) : R) * (e : ℤ) = 1 := by rcases Int.units_eq_one_or e with rfl | rfl <;> simp
theorem isUnit_flipCoef {d : ι → R} (h : ∀ z, IsUnit (d z)) (e) : ∀ k, IsUnit (flipCoef d e k)
  | .inl _ => h _
  | .inr _ => (isUnit_sign e).mul (h _)

namespace Sym

theorem act_eq (s : Sym P) (v : (β → ι ⊕ ι) → R) :
    act c lab s v = ((s.1 : ℤ) : R) • monomialTensorAction (flipPerm c s.2.1) (flipCoef (gauge R lab s) s.2.1) v := rfl

theorem act_map (f : R →+* R') (s : Sym P) (v : (β → ι ⊕ ι) → R) : act c lab s (f ∘ v) = f ∘ act c lab s v := by
  have this (k) : f (flipCoef (gauge R lab s) s.2.1 k) = flipCoef (gauge R' lab s) s.2.1 k := by cases k <;> simp [flipCoef]
  ext; simp [act_eq, monomialTensorAction, this]

theorem act_smul (e : R) (s : Sym P) (v : (β → ι ⊕ ι) → R) : act c lab s (e • v) = e • act c lab s v := by
  simp only [act_eq, monomialTensorAction_smul, smul_comm e]

theorem act_const {s : Sym P} (h : s.2.1 = 1) {e : ℤˣ} (k : ∀ z, s.2.2 (lab z) = e) (v : (β → ι ⊕ ι) → R) :
    act c lab s v = (((s.1 * e ^ Fintype.card β : ℤˣ) : ℤ) : R) • v := by
  have this (x) : flipCoef (gauge R lab s) 1 x = (e : ℤ) := by cases x <;> simp [flipCoef, gauge, k]
  ext; simp [act_eq, monomialTensorAction, this, h, mul_assoc]

theorem act_one (v : (β → ι ⊕ ι) → R) : act c lab 1 v = v := by rw [act_const (e := 1) rfl fun _ => rfl]; simp

theorem act_act (hc : Involutive c) (hl : ∀ z, lab (c z) = lab z) (s s' : Sym P) (v : (β → ι ⊕ ι) → R) :
    act c lab s (act c lab s' v) = act c lab (s * s') v := by
  simp only [act_eq, monomialTensorAction_smul, monomialTensorAction_comp, smul_smul]
  congr 1
  · simp
  congr 1
  · ext1 k; exact flipPerm_flipPerm hc _ _ k
  · ext k; unfold flipPerm; split_ifs <;> cases k <;> simp [flipCoef, gauge, hl] <;> ring

end Sym

variable [Fintype P]

theorem orbitSum_map (f : R →+* R') (m) (v : (β → ι ⊕ ι) → R) : orbitSum₂ c lab m (f ∘ v) = f (orbitSum₂ c lab m v) := by
  simp [orbitSum₂, Sym.act_map, map_list_prod]
theorem orbitSum_smul_eq_pow_length_mul (e : R) (m) (v : (β → ι ⊕ ι) → R) : orbitSum₂ c lab m (e • v) = e ^ m.length * orbitSum₂ c lab m v := by
  simp only [orbitSum₂, Sym.act_smul, Finset.mul_sum]
  simp [Pi.smul_def, List.prod_map_mul]
theorem orbitSum_act (hc : Involutive c) (hl : ∀ z, lab (c z) = lab z) (s m) (v : (β → ι ⊕ ι) → R) :
    orbitSum₂ c lab m (Sym.act c lab s v) = orbitSum₂ c lab m v := by
  classical
  simp only [orbitSum₂, Sym.act_act hc hl]
  exact Equiv.sum_comp (Equiv.mulRight s) fun s => (m.map (Sym.act c lab s v)).prod
theorem orbitSum_mem_subring {S : Type} [SetLike S R] [SubringClass S R] {A : S} {v : (β → ι ⊕ ι) → R} (h : ∀ a, v a ∈ A) (m) : orbitSum₂ c lab m v ∈ A := by
  rw [show v = SubringClass.subtype A ∘ fun a => ⟨v a, h a⟩ from rfl, orbitSum_map]; exact Subtype.prop _

open Classical in
theorem sum_mem_bot_of_orbitSum [Algebra R R'] {v : (β → ι ⊕ ι) → R'} (h : ∀ m, orbitSum₂ c lab m v ∈ Set.range (algebraMap R R'))
    {f : Sym P → R'} (hf : f ∈ Algebra.adjoin R (Set.range fun a s => Sym.act c lab s v a)) : ∑ s, f s ∈ (⊥ : Subalgebra R R') := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨m, rfl⟩ : ∃ m : List _, f = fun s => (m.map (Sym.act c lab s v)).prod := by
      induction hf using Submonoid.closure_induction with
      | mem _ h => obtain ⟨a, rfl⟩ := h; exact ⟨[a], by simp⟩
      | one => exact ⟨[], rfl⟩
      | mul _ _ _ _ a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a ++ b, by ext; simp⟩
    exact h m
  | zero => simp
  | add _ _ _ _ a b => simpa [Finset.sum_add_distrib] using add_mem a b
  | smul r _ _ a => simpa [Finset.smul_sum] using Subalgebra.smul_mem _ a r

theorem exists_act [CharZero K] {v v' : (β → ι ⊕ ι) → K} (h : ∀ m, orbitSum₂ c lab m v' = orbitSum₂ c lab m v) : ∃ s, v' = Sym.act c lab s v := by
  classical
  have li := (linearIndependent_monoidHom (FreeMonoid (β → ι ⊕ ι)) K).comp _ FreeMonoid.lift.injective
  have := @li (∑ s : Sym P, .single (Sym.act c lab s v') 1) (∑ s : Sym P, .single (Sym.act c lab s v) 1) (by
    ext m; simpa [orbitSum₂, FreeMonoid.lift_apply] using h m.toList)
  by_contra! n
  have := congr($this v')
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, (n _).symm, if_false, Finset.sum_const_zero, Finset.sum_boole,
    Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  exact this (Finset.mem_univ 1) (Sym.act_one _)

end ArtinSoluble.L.LagrangianBundles
