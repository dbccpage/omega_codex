import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.Basic

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace IrreducibleSubquotients
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ}
theorem quotient (π : Adm v n) (x : π.V) (pos : 0 < n) (hx : x ≠ 0) :
    ∃ (σ : Irr v n) (S : Subrepresentation π.ρ) (hx : x ∈ S.toSubmodule) (f : S.toRepresentation.IntertwiningMap σ.ρ), f ⟨x, hx⟩ ≠ 0 := by
  have a := mem_generated (ρ := π.ρ) (Set.mem_singleton x)
  have := π.nontrivial_sub _ (sub_ne_bot.2 ⟨x, a, hx⟩)
  obtain ⟨T, hT⟩ := exists_coatom ((Set.finite_singleton x).preimage Subtype.val_injective.injOn) (generated_self (ρ := π.ρ) {x})
  refine ⟨((π.sub _).quot T).toIrr pos (irreducible_quot hT), _, a, (π.sub _).proj T, fun c => hT.1 (top_unique ?_)⟩
  rw [← generated_self, generated_le]
  exact fun y hy => (show ⟨x, a⟩ = y from Subtype.ext (Eq.symm hy)) ▸ ((π.sub _).proj_eq_zero T).1 c
theorem sub (π : Adm v n) (e : Level v) (pos : 0 < n) (_ : Nontrivial π.V) (h : ∀ S : Subrepresentation π.ρ, S ≠ ⊥ → ∃ x ∈ S.toSubmodule, x ≠ 0 ∧ Fixed π.ρ (e.grp n) x) :
    ∃ (σ : Irr v n) (f : σ.ρ.IntertwiningMap π.ρ), Function.Injective f := by
  obtain ⟨y, hy⟩ := exists_ne (0 : π.V)
  obtain ⟨S, hS, min⟩ := (InvImage.wf (fun S : Subrepresentation π.ρ => Module.finrank ℂ ↥(S.toSubmodule ⊓ π.fixed e)) wellFounded_lt).has_min {S | S ≠ ⊥} ⟨⊤, sub_ne_bot.2 ⟨y, trivial, hy⟩⟩
  obtain ⟨x, a, b, c⟩ := h S hS
  have atom : IsAtom (generated π.ρ ↑(S.toSubmodule ⊓ π.fixed e)) := ⟨sub_ne_bot.2 ⟨x, mem_generated ⟨a, c⟩, b⟩, fun T hT => by_contra fun d => hT.not_ge (generated_le.2 fun z hz => by
    have le : T ≤ S := hT.le.trans (generated_le.2 fun _ i => i.1)
    rw [← Submodule.eq_of_le_of_finrank_le (inf_le_inf_right (π.fixed e) (show T.toSubmodule ≤ S.toSubmodule from le)) (not_lt.1 (min T d))] at hz
    exact hz.1)⟩
  exact ⟨(π.sub _).toIrr pos (irreducible_sub atom), π.incl _, π.incl_injective _⟩
theorem factors (τ σ : Irr v m) (τ' σ' : Irr v m') (f : τ.V ⊗[ℂ] τ'.V →ₗ[ℂ] σ.V ⊗[ℂ] σ'.V) (h : f ≠ 0) (hf : ∀ a b, f ∘ₗ levi τ τ' a b = levi σ σ' a b ∘ₗ f) : τ.Iso σ ∧ τ'.Iso σ' := by
  obtain ⟨x, x', hx⟩ := exists_tmul_ne h
  have k (a b y y') : f (τ.ρ a y ⊗ₜ τ'.ρ b y') = TensorProduct.map (σ.ρ a) (σ'.ρ b) (f (y ⊗ₜ y')) :=
    smul_right_injective _ (sqrtDelta_ne_zero a b) ((f.map_smul _ _).symm.trans (LinearMap.congr_fun (hf a b) (y ⊗ₜ y')))
  obtain ⟨l, hl⟩ := exists_contractLeft hx
  obtain ⟨l', hl'⟩ := exists_contractRight hx
  refine ⟨Irr.iso_of_ne_zero (f := contractRight l' ∘ₗ f ∘ₗ (TensorProduct.mk ℂ _ _).flip x') (fun a y => ?_) (DFunLike.ne_iff.2 ⟨x, hl'⟩),
    Irr.iso_of_ne_zero (f := contractLeft l ∘ₗ f ∘ₗ TensorProduct.mk ℂ _ _ x) (fun b y => ?_) (DFunLike.ne_iff.2 ⟨x', hl⟩)⟩
  · have := congrArg (contractRight l') (k a 1 y x')
    rw [contractRight_map, map_one, map_one] at this
    exact this
  · have := congrArg (contractLeft l) (k 1 b x y)
    rw [contractLeft_map, map_one, map_one] at this
    exact this
end IrreducibleSubquotients

theorem s_simple {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] (v : Pl K) : St_simple v :=
  ⟨fun _ π f => π.schur (f := f.toLinearMap) (f.isIntertwining _ _), fun _ => Irr.density, fun _ => IrreducibleSubquotients.quotient, fun _ => IrreducibleSubquotients.sub,
    fun _ _ _ _ _ _ _ _ => Adm.IsJacquet.surjective, fun _ _ => IrreducibleSubquotients.factors⟩

end GeneralLinearForms.LocalBijection
