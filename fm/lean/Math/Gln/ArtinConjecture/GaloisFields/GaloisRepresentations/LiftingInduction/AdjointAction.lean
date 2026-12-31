import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.IntermediateStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
noncomputable section
namespace ArtinGaloisProofs.AdjointCocycleLevel

section alg
variable {n : ℕ} {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M]

def co (X : GL (Fin n) A) (x : Matrix (Fin n) (Fin n) M) : Matrix (Fin n) (Fin n) M := fun i j =>
  ∑ k, ∑ l, (X.val i k * X⁻¹.val l j) • x k l

lemma co_one (x : Matrix (Fin n) (Fin n) M) : co (1 : GL (Fin n) A) x = x := by
  ext i j
  simp [co, Matrix.one_apply]

lemma co_mul (X Y : GL (Fin n) A) (x : Matrix (Fin n) (Fin n) M) : co (X * Y) x = co X (co Y x) := by
  ext i j
  simp only [co, Units.val_mul, _root_.mul_inv_rev, Matrix.mul_apply, Finset.smul_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm_cycle]
  refine (Finset.sum_congr rfl fun l _ => Finset.sum_comm_cycle).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ring

lemma co_tr (Y : GL (Fin n) A) (x : Matrix (Fin n) (Fin n) M) : co (inverseTranspose₆ Y) x = (co Y xᵀ)ᵀ := by
  ext i j
  simp only [co, inverseTranspose₆, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp [mul_comm]

lemma co_neg (Y : GL (Fin n) A) (x : Matrix (Fin n) (Fin n) M) : co Y (-x) = -co Y x := by
  ext i j
  simp [co, Finset.sum_neg_distrib]

def tw (δ : Qb) (g : G) (x : Matrix (Fin n) (Fin n) M) : Matrix (Fin n) (Fin n) M :=
  if g δ = δ then x else -xᵀ

lemma adjointAction_eq_conj_twist (δ : Qb) (ρ : Rep n A) (g : G) (x : Matrix (Fin n) (Fin n) M) :
    adM δ ρ g x = co (ρ g) (tw δ g x) := by
  ext i j
  by_cases h : g δ = δ <;> simp [adM, co, tw, h]

lemma tw_co (δ : Qb) (g : G) (Y : GL (Fin n) A) (x : Matrix (Fin n) (Fin n) M) :
    tw δ g (co Y x) = co (th (chi δ g) Y) (tw δ g x) := by
  by_cases h : g δ = δ
  · simp [tw, th, chi, h]
  · have h1 : ((-1 : ℤˣ) = 1) = False := by simp
    simp [tw, th, chi, h, h1, co_tr, co_neg]

lemma tw_mul (δ : Qb) (hδ : ∀ g : G, g δ = δ ∨ g δ = -δ) (g h : G) (x : Matrix (Fin n) (Fin n) M) :
    tw δ (g * h) x = tw δ g (tw δ h x) := by
  by_cases d0 : δ = 0
  · subst d0; simp [tw]
  have ne : -δ ≠ δ := neg_ne_self.2 d0
  have e : (g * h) δ = g (h δ) := rfl
  rcases hδ g with a | a <;> rcases hδ h with b | b <;> simp [tw, e, a, b, ne, map_neg]

lemma th_one_val (u : ℤˣ) : th u (1 : GL (Fin n) A) = 1 := by
  unfold th
  split_ifs
  · rfl
  · ext i j; simp [inverseTranspose₆]

lemma chi_one (δ : Qb) : chi δ 1 = 1 := by simp [chi]

lemma twistedHom_apply_one {δ : Qb} {H : Subgroup G} {ρ : Rep n A} (h : IsTwistedGroupHom (chi δ) H ρ) : ρ 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [chi_one, mul_one] at this
  simpa [th] using this

lemma ghom_mul_right_of_eq_one {δ : Qb} {H : Subgroup G} {ρ : Rep n A} (h : IsTwistedGroupHom (chi δ) H ρ) {g u : G} (hg : g ∈ H)
    (hu : u ∈ H) (hu1 : ρ u = 1) : ρ (g * u) = ρ g := by
  rw [h g hg u hu, hu1, th_one_val, mul_one]

lemma adjointAction_eq_self_of_trivial {δ : Qb} {ρ : Rep n A} {g : G} (h1 : ρ g = 1) (hd : g δ = δ) (x : Matrix (Fin n) (Fin n) M) :
    adM δ ρ g x = x := by
  simp [adjointAction_eq_conj_twist, tw, hd, h1, co_one]

lemma adjointAction_mul₂ {δ : Qb} {H : Subgroup G} {ρ : Rep n A} (hr : IsTwistedGroupHom (chi δ) H ρ)
    (hδ : ∀ g : G, g δ = δ ∨ g δ = -δ) {g h : G} (hg : g ∈ H) (hh : h ∈ H) (x : Matrix (Fin n) (Fin n) M) :
    adM δ ρ (g * h) x = adM δ ρ g (adM δ ρ h x) := by
  rw [adjointAction_eq_conj_twist, adjointAction_eq_conj_twist, adjointAction_eq_conj_twist, hr g hg h hh, co_mul, tw_mul δ hδ, tw_co]

lemma adjointAction_add (δ : Qb) (ρ : Rep n A) (g : G) (x y : Matrix (Fin n) (Fin n) M) :
    adM δ ρ g (x + y) = adM δ ρ g x + adM δ ρ g y := by
  ext i j
  by_cases h : g δ = δ <;> simp [adM, h, smul_add, Finset.sum_add_distrib, add_comm]

def act (δ : Qb) (ρ : Rep n A) (g : G) : Matrix (Fin n) (Fin n) M →+ Matrix (Fin n) (Fin n) M :=
  AddMonoidHom.mk' (adM δ ρ g) (adjointAction_add δ ρ g)

lemma act_apply (δ : Qb) (ρ : Rep n A) (g : G) (x : Matrix (Fin n) (Fin n) M) : act δ ρ g x = adM δ ρ g x := rfl

def tensorAddMonoidHom (e : Matrix (Fin n) (Fin n) A) : M →+ Matrix (Fin n) (Fin n) M :=
  AddMonoidHom.mk' (tn e) fun a b => by ext i j; simp [tn, smul_add]

lemma conj_tensor (X : GL (Fin n) A) (e : Matrix (Fin n) (Fin n) A) (x : M) :
    co X (tn e x) = tn (X.val * e * X⁻¹.val) x := by
  ext i j
  simp only [co, tn, Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  ring

lemma adjointAction_tensor_of_commute {δ : Qb} {ρ : Rep n A} {g : G} (hd : g δ = δ) {e : Matrix (Fin n) (Fin n) A}
    (he : Commute e (ρ g).val) (x : M) : adM δ ρ g (tn e x) = tn e x := by
  rw [adjointAction_eq_conj_twist, tw, if_pos hd, conj_tensor, ← he.eq, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

end alg
end ArtinGaloisProofs.AdjointCocycleLevel
