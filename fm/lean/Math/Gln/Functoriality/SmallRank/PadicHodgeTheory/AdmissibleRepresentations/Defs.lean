import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.CrystallineDeRhamRings

open scoped TensorProduct Matrix

namespace PadicHodge
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

abbrev LRep (p : ℕ) [Fact p.Prime] (n : ℕ) : Type := Γ p → GL (Fin n) (Qp p)
def IsRepL (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  IsOpen (H : Set (Γ p)) ∧ (∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) ∧
    ContinuousOn (fun g => (ρ g).val) H

section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]
def algClosureTensorMap (f : B →ₐ[R] B) : Qp p ⊗[R] B →ₐ[Qp p] Qp p ⊗[R] B :=
  Algebra.TensorProduct.map (AlgHom.id _ _) f
def act (σ : Γ p → B →ₐ[R] B) (ρ : LRep p n) (g : Γ p)
    (W : Matrix (Fin n) (Fin n) (Qp p ⊗[R] B)) : Matrix (Fin n) (Fin n) (Qp p ⊗[R] B) :=
  (ρ g).val.map (algebraMap _ _) * W.map (algClosureTensorMap (σ g))
def Adm (σ : Γ p → B →ₐ[R] B) (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  ∃ W : GL (Fin n) (Qp p ⊗[R] B), ∀ g ∈ H, act σ ρ g W.val = W.val
end

def Crys (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop := IsRepL H ρ ∧ Adm σB H ρ
def SSt (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop := IsRepL H ρ ∧ Adm σS H ρ
def DeR (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop := IsRepL H ρ ∧ Adm σD H ρ

def epsL (g : Γ p) : (Qp p)ˣ :=
  Units.map (algebraMap ℤ_[p] (Qp p)).toMonoidHom (cyclotomicCharacter (Qp p) p g.toRingEquiv)
def σCa (g : Γ p) : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] where
  toRingHom := σC g
  commutes' a := by
    change σC g (algebraMap _ _ a) = _
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qp p) ℂ_[p], ← PadicComplex.coe_eq, σC_coe,
      AlgEquiv.commutes]

def HodgeTateSpace (H : Subgroup (Γ p)) (ρ : LRep p n) (γ : Γ p) (i : ℤ) :
    Submodule (Qp p) (Fin n → Qp p ⊗[ℚ_[p]] ℂ_[p]) where
  carrier := {x | (∀ g ∈ H, ((epsL g ^ i : (Qp p)ˣ) : Qp p) •
      ((ρ g).val.map (algebraMap _ _) *ᵥ fun l => algClosureTensorMap (σCa g) (x l)) = x) ∧
    ∀ a : Qp p, (∀ g ∈ H, g a = a) → ∀ l, γ a • x l = ((1 : Qp p) ⊗ₜ (a : ℂ_[p])) * x l}
  zero_mem' := ⟨fun g _ => by
    rw [show (fun l => algClosureTensorMap (σCa g) ((0 : Fin n → _) l)) = 0 from funext fun _ => map_zero _]
    simp, by simp⟩
  add_mem' := fun {x y} hx hy => ⟨fun g hg => by
    rw [show (fun l => algClosureTensorMap (σCa g) ((x + y) l)) =
      (fun l => algClosureTensorMap (σCa g) (x l)) + fun l => algClosureTensorMap (σCa g) (y l) from funext fun _ => map_add _ _ _,
      Matrix.mulVec_add, smul_add, hx.1 g hg, hy.1 g hg],
    fun a ha l => by rw [Pi.add_apply, smul_add, mul_add, hx.2 a ha, hy.2 a ha]⟩
  smul_mem' := fun c x hx => ⟨fun g hg => by
    rw [show (fun l => algClosureTensorMap (σCa g) ((c • x) l)) =
      c • (fun l => algClosureTensorMap (σCa g) (x l)) from funext fun l => map_smul _ c (x l),
      Matrix.mulVec_smul, smul_comm, hx.1 g hg],
    fun a ha l => by rw [Pi.smul_apply, smul_comm, hx.2 a ha, mul_smul_comm]⟩

def HasHT (H : Subgroup (Γ p)) (ρ : LRep p n) (γ : Γ p) (M : Multiset ℤ) : Prop :=
  ∀ i, M.count i = Module.finrank (Qp p) (HodgeTateSpace H ρ γ i)
def IsHodgeTateLocal (H : Subgroup (Γ p)) (ρ : LRep p n) : Prop :=
  IsRepL H ρ ∧ ∀ γ, ∃ M, M.card = n ∧ HasHT H ρ γ M

def Deg (g : Γ p) (a b : ℕ) : Prop := ∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x ^ p ^ b - x ^ p ^ a‖ < 1

def IsWeilDeligneRepOf (H : Subgroup (Γ p)) (ρ : LRep p n) (r : Γ p → Matrix (Fin n) (Fin n) (Qp p))
    (N : Matrix (Fin n) (Fin n) (Qp p)) : Prop :=
  IsRepL H ρ ∧ ∃ (H' : Subgroup (Γ p)) (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] Bst p)),
    IsOpen (H' : Set (Γ p)) ∧ H' ≤ H ∧ (∀ g ∈ H', act σS ρ g W.val = W.val) ∧
    W.val.map (BstMonodromy.baseChange (Qp p)) = W.val * N.map (algebraMap _ _) ∧
    ∀ g ∈ H, ∀ a b, Deg g a b → (act σS ρ g W.val).map (algClosureTensorMap φS)^[b] =
      W.val.map (algClosureTensorMap φS)^[a] * (r g).map (algebraMap _ _)

end
end PadicHodge
