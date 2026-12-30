import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.PolynomialKernels
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModuleAnnihilators.PrimeIdeals
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.ModuleLinkage
open RankInduction₂.Purity₃ RankInduction₂.Purity₃.ModuleAnnihilators RankInduction₂.Purity₃.TowerConstituents IsLocalRing Function
variable {R R' k A B L L' : Type} [CommRing R] [CommRing R'] [CommRing k] [Ring A] [Algebra R A] [Ring B] [Algebra k B]

def ann (v : A →ₗ[R] R) : Ideal A where
  carrier := {a | ∀ x y, v (x * a * y) = 0}
  zero_mem' := by simp
  add_mem' a b x y := by rw [mul_add, add_mul, map_add, a, b, add_zero]
  smul_mem' c a h x y := by rw [smul_eq_mul, ← mul_assoc, h]

variable {v : A →ₗ[R] R}
instance : (ann v).IsTwoSided := ⟨fun b h x y => by simpa only [mul_assoc] using h x (b * y)⟩

theorem mk_eq {a b : A} : Ideal.Quotient.mkₐ R (ann v) a = Ideal.Quotient.mkₐ R (ann v) b ↔ ∀ x y, v (x * a * y) = v (x * b * y) :=
  Ideal.Quotient.eq.trans (forall₂_congr fun x y => by rw [mul_sub, sub_mul, map_sub, sub_eq_zero])

variable (v) in
theorem exists_quot : ∃ (B : Type) (_ : Ring B) (_ : Algebra R B) (π : A →ₐ[R] B), (∀ a, π a = 0 ↔ a ∈ ann v) ∧
    ∀ a b, π a = π b ↔ ∀ x y, v (x * a * y) = v (x * b * y) :=
  ⟨_, _, _, Ideal.Quotient.mkₐ R (ann v), fun _ => Ideal.Quotient.eq_zero_iff_mem, fun _ _ => mk_eq⟩

open Polynomial in
theorem rank_one [IsLocalRing R] (θ : A →+* ResidueField R) (hθ : ∀ a, residue R (v a) = θ a) {e F : A} (pr : ∀ x y, v (x * e * y) = v x * v y)
    {c : R} (un : IsUnit c) (ne : θ F ≠ 0) {m : ℕ} (po : ((F - algebraMap R A c) * F) ^ (m + 1) ∈ ann v) (nil : ∀ a, θ a = 0 → ∃ k : ℕ, (a * F) ^ k ∈ ann v) :
    ∃ a b, ∀ x y, v (x * F ^ (m + 1) * y) = v (x * a) * v (b * y) := by
  obtain ⟨B, _, _, π, ke, eq⟩ := exists_quot v
  obtain ⟨ε, G, hG, id, fix⟩ : ∃ ε G, G * F = ε ∧ π ε * π ε = π ε ∧ π (ε * F ^ (m + 1)) = π (F ^ (m + 1)) := by
    obtain ⟨α, β, h⟩ := (isCoprime_X_sub_C_of_isUnit_sub (a := 0) (b := c) (by simpa using un)).pow (m := m + 1) (n := m + 1)
    rw [C_0, sub_zero] at h
    have z : π (aeval F (((.X - C c) * .X) ^ (m + 1))) = 0 := (ke _).2 (by simpa using po)
    have (Q : R[X]) : π (aeval F (α * .X ^ (m + 1)) * aeval F (Q * .X ^ (m + 1))) = π (aeval F (Q * .X ^ (m + 1))) := by
      rw [← map_mul, show α * .X ^ (m + 1) * (Q * .X ^ (m + 1)) = Q * .X ^ (m + 1) - β * Q * ((.X - C c) * .X) ^ (m + 1) by
        rw [mul_pow]; linear_combination Q * .X ^ (m + 1) * h, map_sub, map_sub, map_mul _ (β * Q), map_mul π, z, mul_zero, sub_zero]
    exact ⟨aeval F (α * .X ^ (m + 1)), aeval F α * F ^ m, by simp [pow_succ, mul_assoc], by rw [← map_mul, this], by simpa using this 1⟩
  have one : θ ε = 1 := by simpa [hθ, ne] using congrArg (residue R) ((eq _ _).1 fix 1 1)
  have one' : θ e = 1 := by simpa [hθ] using congrArg (residue R) (pr 1 1)
  obtain ⟨u, hu⟩ := (IsUnit.of_map (residue R) (v ε) (by simp [hθ, one])).exists_left_inv
  have ee : π (e * ε * e) = π (v ε • e) := (eq _ _).2 fun x y => by
    simp only [← mul_assoc, pr, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]; ring
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε - u • (ε * e * ε) := ⟨_, rfl⟩
  have δε : π δ * π ε = π δ := by simp [hδ, sub_mul, mul_assoc, id]
  have δe : π δ * π e = 0 := by
    simp only [map_mul, map_smul, mul_assoc] at ee
    simp [hδ, sub_mul, mul_assoc, ee, smul_smul, hu]
  have δδ : π δ * π δ = π δ := by nth_rw 2 [hδ]; simp [mul_sub, ← mul_assoc, δε, δe]
  have θδ : θ δ = 0 := by
    have : residue R u = 1 := by simpa [hθ, one] using congrArg (residue R) hu
    rw [← hθ, hδ, map_sub, map_smul, smul_eq_mul, map_sub, map_mul, hθ, hθ]; simp [this, one, one']
  obtain ⟨k, z⟩ := nil (δ * G) (by simp [θδ])
  rw [← ke, mul_assoc, hG, map_pow, map_mul, δε] at z
  replace z := IsIdempotentElem.eq_zero_of_isNilpotent δδ ⟨k, z⟩
  rw [hδ, map_sub, sub_eq_zero] at z
  rw [map_mul, z, ← map_mul, eq] at fix
  exact ⟨u • ε, ε * F ^ (m + 1), fun x y => by rw [← fix, ← pr]; simp [mul_assoc]⟩

theorem ev_ev (g : R →+* R') (g' : R' →+* k) (ρ : L → Pol R' L') (ρ' : L' → B) (f) : ev g' ρ' (ev g ρ f) = ev (g'.comp g) (fun l => ev g' ρ' (ρ l)) f :=
  RingHom.congr_fun (TowerConstituents.ext (f := (ev g' ρ').comp (ev g ρ)) (fun _ => by simp only [RingHom.comp_apply, ev_C]) fun _ => by simp only [RingHom.comp_apply, ev_X]) f

def mp (g : R →+* R') : Pol R L →+* Pol R' L := ev g (X R')

theorem ev_mp (g : R →+* R') (g' : R' →+* k) (ρ : L → B) (f) : ev g' ρ (mp g f) = ev (g'.comp g) ρ f := by simp only [mp, ev_ev, ev_X]
theorem mp_mp (g : R →+* R') (g' : R' →+* k) (f : Pol R L) : mp g' (mp g f) = mp (g'.comp g) f := ev_mp ..

theorem mp_single (g : R →+* R') (w : FreeMonoid L) (r) : mp g (.single w r) = .single w (g r) := by
  rw [mp, ev_single, show FreeMonoid.lift (X R') = MonoidAlgebra.of R' (FreeMonoid L) from FreeMonoid.lift_restrict _]; simp

theorem mp_surj {g : R →+* R'} (su : Surjective g) : Surjective (mp (L := L) g) := fun x => by
  change x ∈ (mp g).range
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b
  | single w r => obtain ⟨r, rfl⟩ := su r; exact ⟨_, mp_single g w r⟩

theorem mp_dense (g : R' →+* R) (Λ : Pol R L →ₗ[R] R) (h : ∀ f, Λ (mp g f) = 0) (x) : Λ x = 0 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact map_zero _
  | add _ _ a b => rw [map_add, a, b, add_zero]
  | single w r => rw [show MonoidAlgebra.single w r = r • mp g (.single w 1) by simp [mp_single], map_smul, h, smul_zero]

theorem mem_ann {v : Pol R (L ⊕ L') →ₗ[R] R} (g : R' →+* R) (t : L' → R') (sc : ∀ h, X R (.inr h) - algebraMap _ _ (g (t h)) ∈ ann v) {f : Pol R' L}
    (h : ∀ x y, v (ev g (fun l => X R (.inl l)) (x * f * y)) = 0) : ev g (fun l => X R (.inl l)) f ∈ ann v := by
  obtain ⟨B, _, _, π, ke, eq⟩ := exists_quot v
  have ra (x) : π (mp g x) ∈ (π.toRingHom.comp (ev g fun l : L => X R (.inl l))).range := by
    induction x using ind with
    | C r => exact ⟨algebraMap _ _ r, congrArg π ((ev_C _).trans (ev_C _).symm)⟩
    | X l =>
      rw [mp, ev_X]
      obtain l | l := l
      · exact ⟨X _ l, congrArg π (ev_X _)⟩
      · exact ⟨algebraMap _ _ (t l), (congrArg π (ev_C _)).trans (by rw [eq_comm, ← sub_eq_zero, ← map_sub, ke]; exact sc l)⟩
    | add _ _ a b => rw [map_add, map_add]; exact add_mem a b
    | mul _ _ a b => rw [map_mul, map_mul]; exact mul_mem a b
  generalize (ev g fun l : L => X R (L := L ⊕ L') (.inl l)) = ι at *
  refine fun x y => mp_dense g (v ∘ₗ .mulRight R y ∘ₗ .mulRight R (ι f)) (fun x => mp_dense g (v ∘ₗ .mulLeft R (mp g x * ι f)) (fun y => ?_) y) x
  obtain ⟨⟨x', a : π (ι _) = _⟩, y', b : π (ι _) = _⟩ := And.intro (ra x) (ra y)
  have := (eq (mp g x * ι f * mp g y) (ι (x' * f * y'))).1 (by simp only [map_mul, a, b]) 1 1
  rwa [one_mul, mul_one, one_mul, mul_one, h] at this

section
variable {O : Type*} [Ring O] (ρ : O →+* A) (o : L → O)

theorem ev_word (g : R' →+* R) (w r) : ev g (fun l => ρ (o l)) (.single w r) = g r • ρ (FreeMonoid.lift o w) :=
  (ev_single ..).trans (congrArg _ (FreeMonoid.hom_map_lift ρ.toMonoidHom o w).symm)

variable {val : O → R} (h : ∀ T, v (ρ T) = val T)
include h

theorem sum_eq (g : R' →+* R) (f : Pol R' L) (x y) :
    (f.coeff.sum fun w a => g a * val (x * FreeMonoid.lift o w * y)) = v (ρ x * ev g (fun l => ρ (o l)) f * ρ y) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by simp [add_mul]), a, b]; simp [mul_add, add_mul]
  | single w r => simp [ev_word, ← h]

theorem char_eq (r : R →+* k) (one : r (val 1) = 1) (mul : ∀ l T, r (val (T * o l)) = r (val T) * r (val (o l))) (q) :
    r (v (evA R (fun l => ρ (o l)) q)) = ev r (fun l => r (val (o l))) q := by
  have this (w : FreeMonoid L) : ∀ T, r (val (T * FreeMonoid.lift o w)) = r (val T) * FreeMonoid.lift (fun l => r (val (o l))) w :=
    FreeMonoid.recOn w (by simp) fun l w ih T => by simp [← mul_assoc, ih, mul]
  induction q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add, a, b]
  | single w c => rw [evalAlgHom_apply₃, ev_word, ev_single, map_smul, h, smul_eq_mul, map_mul, ← one_mul (FreeMonoid.lift o w), this, one, one_mul]; rfl

theorem scalar_mem {l : L} {t : R} (cm : ∀ l', ρ (o l' * o l) - ρ (o l * o l') ∈ ann v) (ei : ∀ T, val (T * o l) = t * val T) :
    X R l - algebraMap _ _ t ∈ ann (v ∘ₗ (evA R fun l => ρ (o l)).toLinearMap) := fun x y => by
  obtain ⟨B, _, _, π, ke, eq⟩ := exists_quot v
  have c : Commute (π (evA R (fun l => ρ (o l)) y)) (π (ρ (o l))) := by
    induction y using ind with
    | C r => rw [AlgHom.commutes, π.commutes]; exact Algebra.commutes _ _
    | X l' => have := (ke _).2 (cm l'); simp only [map_sub, map_mul, sub_eq_zero] at this; rwa [evalAlgHom_apply₃, ev_X]
    | add _ _ a b => rw [map_add, map_add]; exact a.add_left b
    | mul _ _ a b => rw [map_mul, map_mul]; exact a.mul_left b
  have r (q) : v (evA R (fun l => ρ (o l)) q * ρ (o l)) = t * v (evA R (fun l => ρ (o l)) q) := by
    induction q using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simp only [map_add, add_mul, mul_add, a, b]
    | single w c => rw [evalAlgHom_apply₃, ev_word, smul_mul_assoc, ← map_mul, map_smul, map_smul, h, h, ei, mul_smul_comm]
  have l' : evA R (fun l => ρ (o l)) (X R l) = ρ (o l) := ev_X (g := .id R) _
  generalize (evA R fun l => ρ (o l)) = E at *
  rw [commute_iff_eq, ← map_mul, ← map_mul, eq] at c
  have := c (E x) 1
  rw [mul_one, mul_one, ← mul_assoc, ← map_mul, r, ← mul_assoc] at this
  change v (E _) = 0
  rw [map_mul E, map_mul E, map_sub, l', E.commutes, mul_sub, sub_mul, map_sub, ← this]; simp [Algebra.algebraMap_eq_smul_one]
end

end ArtinAllFields.EF.Rat.LinkedModules.ModuleLinkage
