import Mathlib
noncomputable section
open Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum

class Mean (p : ℕ) (A : Type) [AddCommGroup A] where
  mean : (Fin p → A) → A
  emb : ∃ (R : Type) (_ : CommRing R) (ι : A →+ R), IsReduced R ∧ (p : R) = 0 ∧ Injective ι ∧ ∀ v, ι (mean v) ^ p = ∏ k, ι (v k)

export Mean (mean)

variable (p : ℕ) {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Mean p A] [Mean p B] [Mean p C]

def IsMean (f : A → B) : Prop := ∀ v : Fin p → A, f (mean v) = mean fun k => f (v k)

def IsMean₂ (f : A → B → C) : Prop := ∀ (v : Fin p → A) (w : Fin p → B), f (mean v) (mean w) = mean fun k => f (v k) (w k)

class MeanClosed (S : Set A) : Prop where
  mem : ∀ v : Fin p → A, (∀ k, v k ∈ S) → mean v ∈ S

structure MeanPair (S Z : Set A) : Prop where
  closed : MeanClosed p S
  emb : ∃ (B : Type) (_ : AddCommGroup B) (_ : Mean p B) (f : A →+ B), IsMean p f ∧ ∀ a ∈ S, f a = 0 ↔ a ∈ Z

variable {p}

protected theorem IsMean.id : IsMean p fun a : A => a := fun _ => rfl

theorem IsMean.comp {f : A → B} {g : B → C} (hg : IsMean p g) (hf : IsMean p f) : IsMean p fun a => g (f a) := fun v =>
  (congrArg g (hf v)).trans (hg _)

instance : MeanClosed p (Set.univ : Set A) := ⟨fun _ _ => trivial⟩

instance {R : Type} [Ring R] [Module R A] : MeanClosed p ((⊤ : Submodule R A) : Set A) := ⟨fun _ _ => trivial⟩

theorem MeanClosed.inter {S T : Set A} (h : MeanClosed p S) (k : MeanClosed p T) : MeanClosed p (S ∩ T) :=
  ⟨fun v m => ⟨h.1 v fun i => (m i).1, k.1 v fun i => (m i).2⟩⟩

abbrev Mean.ofInj {D : Type} [AddCommGroup D] (μ : (Fin p → D) → D) (f : D →+ A) (inj : Injective f)
    (h : ∀ v, f (μ v) = mean fun k => f (v k)) : Mean p D := ⟨μ, by
  obtain ⟨R, _, ι, r, c, i, e⟩ := Mean.emb (p := p) (A := A)
  exact ⟨R, _, ι.comp f, r, c, i.comp inj, fun v => by simp [h, e]⟩⟩

instance Mean.pi {X : Type} {D : X → Type} [∀ x, AddCommGroup (D x)] [∀ x, Mean p (D x)] : Mean p (∀ x, D x) :=
  ⟨fun v x => mean fun k => v k x, by
    choose R _ ι r c i e using fun x => Mean.emb (p := p) (A := D x)
    exact ⟨∀ x, R x, inferInstance, .mk' (fun a x => ι x (a x)) fun _ _ => funext fun _ => map_add _ _ _, inferInstance, funext c,
      fun a b h => funext fun x => i x (congrFun h x), fun v => funext fun x => by simp [e]⟩⟩

@[simp] theorem mean_apply {X : Type} {D : X → Type} [∀ x, AddCommGroup (D x)] [∀ x, Mean p (D x)] (v : Fin p → ∀ x, D x) (x) :
    mean v x = mean fun k => v k x := rfl

instance Mean.submodule {R : Type} [Ring R] [Module R A] (S : Submodule R A) [h : MeanClosed p (S : Set A)] : Mean p S :=
  .ofInj (fun v => ⟨mean fun k => (v k).1, h.1 _ fun k => (v k).2⟩) S.subtype.toAddMonoidHom Subtype.val_injective fun _ => rfl

@[simp] theorem coe_mean {R : Type} [Ring R] [Module R A] (S : Submodule R A) [MeanClosed p (S : Set A)] (v : Fin p → S) :
    (mean v).1 = mean fun k => (v k).1 := rfl

instance Mean.addSubgroup (S : AddSubgroup A) [h : MeanClosed p (S : Set A)] : Mean p S :=
  .ofInj (fun v => ⟨mean fun k => (v k).1, h.1 _ fun k => (v k).2⟩) S.subtype Subtype.val_injective fun _ => rfl

theorem MeanPair.bot {S Z : Set A} (h : MeanClosed p S) (k : ∀ a ∈ S, a = 0 ↔ a ∈ Z) : MeanPair p S Z := ⟨h, A, _, _, .id A, .id, k⟩

theorem MeanPair.vanish {X : Type} {S Z : Set (X → A)} (h : MeanClosed p S) (T : Set X) (k : ∀ a ∈ S, (∀ x ∈ T, a x = 0) ↔ a ∈ Z) :
    MeanPair p S Z :=
  ⟨h, T → A, _, inferInstance, .mk' (fun a x => a x) fun _ _ => rfl, fun _ => rfl, fun a m => by simp [← k a m, funext_iff]⟩

theorem MeanPair.mono {S S' Z : Set A} (h : MeanPair p S Z) (k : MeanClosed p S') (le : S' ⊆ S) : MeanPair p S' Z := by
  obtain ⟨B, _, _, f, a, b⟩ := h.2
  exact ⟨k, B, _, _, f, a, fun x m => b x (le m)⟩

variable [hp : Fact p.Prime]

def Mean.frob {R : Type} [CommRing R] (c : (p : R) = 0) : R →+ R := .mk' (· ^ p) fun a b => by simp [add_pow_prime_eq hp.1, c]

theorem Mean.frob_inj {R : Type} [CommRing R] [IsReduced R] (c : (p : R) = 0) : Injective (frob c) :=
  (injective_iff_map_eq_zero _).2 fun _ h => IsNilpotent.eq_zero ⟨p, h⟩

variable (p A) in
theorem Mean.exists_iff : ∃ (R : Type) (_ : CommRing R) (ι : A →+ R), (p : R) = 0 ∧ ∀ (v : Fin p → A) a, mean v = a ↔ ι a ^ p = ∏ k, ι (v k) := by
  obtain ⟨R, _, ι, r, c, i, e⟩ := Mean.emb (p := p) (A := A)
  exact ⟨R, _, ι, c, fun v a => ⟨fun h => h ▸ e v, fun h => i (frob_inj c ((e v).trans h.symm))⟩⟩

@[simp] theorem mean_const (a : A) : (mean fun _ : Fin p => a) = a := by
  obtain ⟨R, _, ι, -, e⟩ := Mean.exists_iff p A
  simp [e]

theorem mean_eq_zero {v : Fin p → A} (k) (h : v k = 0) : mean v = 0 := by
  obtain ⟨R, _, ι, -, e⟩ := Mean.exists_iff p A
  rw [e, Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h]), map_zero, zero_pow hp.1.ne_zero]

theorem mean_sum {κ : Fin p → Type} [∀ k, Fintype (κ k)] (v : ∀ k, κ k → A) :
    (mean fun k => ∑ i, v k i) = ∑ f : ∀ k, κ k, mean fun k => v k (f k) := by
  obtain ⟨R, _, ι, c, e⟩ := Mean.exists_iff p A
  simp only [e, map_sum, Fintype.prod_sum]
  exact (map_sum (Mean.frob c) _ _).trans (Finset.sum_congr rfl fun f _ => (e _ _).1 rfl)

theorem IsMean.const (b : B) : IsMean p fun _ : A => b := fun _ => (mean_const _).symm

theorem IsMean₂.right {f : A → B → C} (h : IsMean₂ p f) (a) : IsMean p (f a) := fun v => by simpa using h (fun _ => a) v

theorem IsMean₂.flip {f : A → B → C} (h : IsMean₂ p f) : IsMean₂ p fun b a => f a b := fun v w => h w v

theorem IsMean₂.left {f : A → B → C} (h : IsMean₂ p f) (b) : IsMean p (f · b) := h.flip.right b

theorem IsMean.indicator {X : Type} (T : Set X) : IsMean p (T.indicator : (X → A) → X → A) := fun v => funext fun x => by
  by_cases h : x ∈ T <;> simp [h]

instance {R : Type} [Ring R] [Module R A] : MeanClosed p ((⊥ : Submodule R A) : Set A) := ⟨fun _ h => mean_eq_zero 0 (h 0)⟩

theorem MeanPair.top {S Z : Set A} (h : MeanClosed p S) (k : S ⊆ Z) : MeanPair p S Z :=
  ⟨h, A, _, ‹_›, 0, .const 0, fun _ m => iff_of_true rfl (k m)⟩

section
variable {R S : Type} [CommRing R] [CharP R p] [PerfectRing R p] [CommRing S] [CharP S p] [PerfectRing S p]

instance (priority := 100) Mean.ring : Mean p R := ⟨fun v => (frobeniusEquiv R p).symm (∏ k, v k), R, _, .id R,
  (isReduced_iff_pow_one_lt p hp.1.one_lt).2 fun _ h => (frobeniusEquiv R p).map_eq_zero_iff.1 h, by simp, injective_id,
  fun _ => frobeniusEquiv_symm_pow_p R p _⟩

theorem mean_pow (v : Fin p → R) : mean v ^ p = ∏ k, v k := frobeniusEquiv_symm_pow_p R p _

theorem eq_mean {v : Fin p → R} {a : R} (h : a ^ p = ∏ k, v k) : a = mean v := (frobeniusEquiv R p).injective (h.trans (mean_pow v).symm)

theorem IsMean₂.mul : IsMean₂ p fun a b : R => a * b := fun _ _ => eq_mean (by simp [mul_pow, mean_pow, Finset.prod_mul_distrib])

theorem IsMean.hom {F : Type} [FunLike F R S] [MonoidHomClass F R S] (f : F) : IsMean p f := fun _ =>
  eq_mean (by rw [← map_pow, mean_pow, map_prod])

theorem mean_zmod (v : Fin p → ZMod p) : mean v = ∏ k, v k := by rw [← mean_pow, ZMod.pow_card]
end

abbrev Mean.algebra {R : Type} [CommRing R] (c : (p : R) = 0) : Algebra (ZMod p) R :=
  ZMod.algebra' R (ringChar R) (ringChar.dvd c)

variable [Module (ZMod p) A]

theorem IsMean₂.smul : IsMean₂ p fun (r : ZMod p) (a : A) => r • a := fun r v => by
  obtain ⟨R, _, ι, c, e⟩ := Mean.exists_iff p A
  let := Mean.algebra c
  refine ((e _ _).2 ?_).symm
  simp only [ZMod.map_smul, smul_pow, (e v _).1 rfl, mean_pow, Finset.prod_smul]

variable [Module (ZMod p) B]

theorem Mean.exists_tensor : ∃ m : Mean p (A ⊗[ZMod p] B), IsMean₂ p fun (a : A) (b : B) => a ⊗ₜ[ZMod p] b := by
  obtain ⟨R, _, ι, r, c, i, e⟩ := Mean.emb (p := p) (A := A)
  obtain ⟨S, _, κ, r', c', i', e'⟩ := Mean.emb (p := p) (A := B)
  let := Mean.algebra c
  let := Mean.algebra c'
  have ch : (p : R ⊗[ZMod p] S) = 0 := by rw [← map_natCast (algebraMap (ZMod p) (R ⊗[ZMod p] S)), ZMod.natCast_self, map_zero]
  have fr : (frob ch).toZModLinearMap p = TensorProduct.map ((frob c).toZModLinearMap p) ((frob c').toZModLinearMap p) :=
    TensorProduct.ext' fun a b => Algebra.TensorProduct.tmul_pow a b p
  have fi : Injective ((frob ch).toZModLinearMap p) := fr ▸ TensorProduct.map_injective_of_flat_flat _ _ (frob_inj c) (frob_inj c')
  let f := TensorProduct.map (ι.toZModLinearMap p) (κ.toZModLinearMap p)
  have inj : Injective f := TensorProduct.map_injective_of_flat_flat _ _ i i'
  have pure (v : Fin p → A) (w : Fin p → B) : f (mean v ⊗ₜ mean w) ^ p = ∏ k, f (v k ⊗ₜ w k) := by
    simp only [f, TensorProduct.map_tmul, Algebra.TensorProduct.tmul_pow, AddMonoidHom.coe_toZModLinearMap, e, e']
    induction (Finset.univ : Finset (Fin p)) using Finset.induction with
    | empty => rfl
    | insert a s h ih => simp only [Finset.prod_insert h, ← ih, Algebra.TensorProduct.tmul_mul_tmul]
  have ex (v : Fin p → A ⊗[ZMod p] B) : ∃ z, f z ^ p = ∏ k, f (v k) := by
    choose n a b h using fun k => TensorProduct.exists_sum_tmul_eq (v k)
    refine ⟨∑ g : ∀ k, Fin (n k), (mean fun k => a k (g k)) ⊗ₜ mean fun k => b k (g k), ?_⟩
    simp only [h, map_sum, Fintype.prod_sum]
    exact (map_sum (frob ch) _ _).trans (Finset.sum_congr rfl fun g _ => pure _ _)
  choose μ h using ex
  exact ⟨⟨μ, R ⊗[ZMod p] S, inferInstance, f.toAddMonoidHom,
    (isReduced_iff_pow_one_lt p hp.1.one_lt).2 ((injective_iff_map_eq_zero _).1 fi), ch, inj, h⟩,
    fun v w => inj (fi ((pure v w).trans (h _).symm))⟩

instance Mean.tensor : Mean p (A ⊗[ZMod p] B) := exists_tensor.choose

theorem IsMean₂.tmul : IsMean₂ p fun (a : A) (b : B) => a ⊗ₜ[ZMod p] b := Mean.exists_tensor.choose_spec

theorem IsMean.of_tmul {F : Type} [FunLike F (A ⊗[ZMod p] B) C] [AddMonoidHomClass F (A ⊗[ZMod p] B) C] (f : F)
    (h : IsMean₂ p fun a b => f (a ⊗ₜ b)) : IsMean p f := fun v => by
  choose n a b e using fun k => TensorProduct.exists_sum_tmul_eq (v k)
  obtain rfl := funext e
  simp only [map_sum, mean_sum]
  exact Finset.sum_congr rfl fun g _ => (congrArg f (IsMean₂.tmul _ _).symm).trans (h _ _)

theorem IsMean.tensor {D : Type} [AddCommGroup D] [Mean p D] [Module (ZMod p) C] [Module (ZMod p) D] {f : A →ₗ[ZMod p] C} {g : B →ₗ[ZMod p] D}
    (hf : IsMean p f) (hg : IsMean p g) : IsMean p (TensorProduct.map f g) := .of_tmul _ fun v w => by
  simp only [TensorProduct.map_tmul, hf v, hg w]
  exact IsMean₂.tmul _ _

end ArtinAllFields.SphereSpectrum
