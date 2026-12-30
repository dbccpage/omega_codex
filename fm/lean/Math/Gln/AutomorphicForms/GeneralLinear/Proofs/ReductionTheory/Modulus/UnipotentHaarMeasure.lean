import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Modulus.RepresentativesMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicUnipotentModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis

theorem existsUnique_subtype_of_iff {α : Type} {p q : α → Prop} (h : ∀ a, p a ↔ q a) {R : α → Prop}
    (hx : ∃! x : {a // p a}, R x.1) : ∃! x : {a // q a}, R x.1 := by
  obtain ⟨x, hx1, hx2⟩ := hx
  refine ⟨⟨x.1, (h _).1 x.2⟩, hx1, fun y hy => Subtype.ext ?_⟩
  have e := hx2 ⟨y.1, (h _).2 y.2⟩ hy
  rw [← e]

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def Gam (hmk : MatApi k n) : Subgroup (GL (Fin n) k) where
  carrier := {γ | IsUnipotentTrivialColumns₂ 0 γ}
  mul_mem' ha hb := (hmk.zs 0).2.1 _ _ ha hb
  one_mem' := (hmk.zs 0).1
  inv_mem' ha := (hmk.zs 0).2.2 _ ha

theorem columnUnipotent_zero_rational (hmk : MatApi k n) (γ : GL (Fin n) k) (h : IsUnipotentTrivialColumns₂ 0 γ) : IsUnipotentTrivialColumns₂ 0 (rat γ : G k n) :=
  ((hmk.map (Ad k) (algebraMap k (Ad k))).2.2.2 γ).2.2.2 0 h

theorem count_gam (hmk : MatApi k n) (hc : Countable {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}) : Countable (Gam hmk) := by
  let f : Gam hmk → {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ} := fun x => ⟨x.1, (hmk.z0 x.1).1.1 ((hmk.z0 x.1).2.1.2 x.2)⟩
  have hf : Function.Injective f := fun x y h => by
    have e : x.1 = y.1 := congrArg (fun w : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ} => w.1) h
    exact Subtype.ext e
  exact hf.countable

variable [AdeleTopologyProperties k]

theorem uni_closed : IsClosed {y : G k n | Uni y} := by
  have e : {y : G k n | Uni y} = ⋂ a : Fin n, ⋂ b : Fin n, ⋂ (_ : b ≤ a),
      {y : G k n | y.val a b = if a = b then 1 else 0} := by
    ext y; simp [Uni]
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact isClosed_eq (Units.continuous_val.matrix_elem a b) continuous_const

theorem wD (hm : St_mat) (ν : Measure (G k n)) (B D : Set (G k n))
    (hae : ∀ᵐ y ∂ν, IsUnipotentTrivialColumns₂ 0 y) (hinvar : ∀ z, IsUnipotentTrivialColumns₂ 0 z → ν.map (z * ·) = ν ∧ ν.map (· * z) = ν)
    (hBm : MeasurableSet B) (hB1 : ν B = 1) (hBu : ∀ y : G k n, IsUnipotentTrivialColumns₂ 0 y → ∃! γ : {γ : GL (Fin n) k // IsUnipotentTrivialColumns₂ 0 γ}, rat γ.1 * y ∈ B)
    (hc : Countable {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}) (hDm : MeasurableSet D)
    (hDu : ∀ g, ∃! γ : {γ : GL (Fin n) k // IsUnipotentFromRow 0 γ}, rat γ.1 * g ∈ D) (g : G k n) :
    ν {z | z * g ∈ D} = 1 := by
  have hmk := hm k n
  have := count_gam hmk hc
  let ρ : Gam hmk →* G k n := rat.comp (Gam hmk).subtype
  have hρ : ∀ γ : Gam hmk, ρ γ = rat γ.1 := fun _ => rfl
  rw [← hB1]
  refine fd_eq ν ρ (fun γ => (hinvar _ (columnUnipotent_zero_rational hmk γ.1 γ.2)).1) (IsUnipotentTrivialColumns₂ 0) hae _ B
    ((measurable_mul_const g) hDm) hBm ?_ ?_
  · intro z _
    have := existsUnique_subtype_of_iff (p := fun γ => IsUnipotentFromRow 0 γ) (q := fun γ => γ ∈ Gam hmk)
      (fun a => (hmk.z0 a).1.symm.trans (hmk.z0 a).2.1) (R := fun γ => rat γ * (z * g) ∈ D) (hDu (z * g))
    simpa only [hρ, Set.mem_ofPred_eq, mul_assoc] using this
  · intro z hz
    have := existsUnique_subtype_of_iff (p := fun γ => IsUnipotentTrivialColumns₂ 0 γ) (q := fun γ => γ ∈ Gam hmk) (fun a => Iff.rfl)
      (R := fun γ => rat γ * z ∈ B) (hBu z hz)
    simpa only [hρ] using this

end GeneralLinearForms.Proofs₂.AdelicUnipotentModulus
