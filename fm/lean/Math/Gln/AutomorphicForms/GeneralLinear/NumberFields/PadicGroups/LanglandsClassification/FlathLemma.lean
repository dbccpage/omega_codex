import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.IrreducibleSubquotients

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace JacquetInducedEmbedding
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ} {J W : Type} [AddCommGroup J] [Module ℂ J] [AddCommGroup W] [Module ℂ W]
structure Pair (α : Representation ℂ (GLv v m) J) (β : Representation ℂ (GLv v m') J) : Prop where
  comm a b x : α a (β b x) = β b (α a x)
  left : Smooth α
  right : Smooth β
  irr (S : Submodule ℂ J) x : x ≠ 0 → (∀ a b, α a (β b x) ∈ S) → S = ⊤
  fin (e : Level v) : FiniteDimensional ℂ ↥(fixedBy α (e.grp m) ⊓ fixedBy β (e.grp m'))
namespace Pair
variable {α : Representation ℂ (GLv v m) J} {β : Representation ℂ (GLv v m') J} (P : Pair α β)
include P
theorem symm : Pair β α := ⟨fun b a x => (P.comm a b x).symm, P.right, P.left, fun S x h k => P.irr S x h fun a b => P.comm a b x ▸ k b a, fun e => inf_comm (fixedBy α _) _ ▸ P.fin e⟩
theorem exists_sub [Nontrivial W] (pos : 0 < m) (σ : Representation ℂ (GLv v m) W) (f : W →ₗ[ℂ] J) (hf : ∀ a x, f (σ a x) = α a (f x)) (hi : Function.Injective f)
    {e : Level v} (he : ∀ x, Fixed β (e.grp m') (f x)) : ∃ (τ : Irr v m) (g : τ.ρ.IntertwiningMap σ), Function.Injective g := by
  have s := P.left.of_injective f hf hi
  have A : IsAdmissible σ := isAdmissible_iff.2 ⟨s, fun e' => by
    obtain ⟨d, a, b⟩ := e.exists_le e'
    have := P.fin d
    exact .of_injective (f.restrict (q := fixedBy α (d.grp m) ⊓ fixedBy β (d.grp m')) fun x hx => ⟨(Fixed.map hx f hf).mono (Level.mono b), (he x).mono (Level.mono a)⟩)
      fun _ _ h => Subtype.ext (hi congr($h))⟩
  obtain ⟨z, hz⟩ := exists_ne (0 : W)
  obtain ⟨d, hd⟩ := smooth_iff_level.1 s z
  refine IrreducibleSubquotients.sub ⟨W, σ, A⟩ d pos ‹_› fun S hS => by_contra fun k => hz (hi ?_)
  obtain ⟨x, a, b⟩ := sub_ne_bot.1 hS
  have c := d.compact m
  rw [← mean_of_fixed P.left c (hd.map f hf), map_zero, ← LinearMap.mem_ker, P.irr (LinearMap.ker _) (f x) (by simpa using hi.ne b) fun a' b' => ?_]
  · trivial
  · rw [LinearMap.mem_ker, P.comm, ← map_mean P.left c P.left (β b') fun _ _ _ => (P.comm ..).symm, ← hf, ← map_mean s c P.left f fun _ _ => hf _,
      not_not.1 fun i => k ⟨_, mean_mem_sub s c (S.apply_mem_toSubmodule a' a), i, mean_fixed s c _⟩, map_zero, map_zero]
theorem flath [Nontrivial J] (pos : 0 < m) (pos' : 0 < m') : ∃ (τ : Irr v m) (τ' : Irr v m') (F : J ≃ₗ[ℂ] τ.V ⊗[ℂ] τ'.V), ∀ a b x, F (α a (β b x)) = TensorProduct.map (τ.ρ a) (τ'.ρ b) (F x) := by
  obtain ⟨z, hz⟩ := exists_ne (0 : J)
  obtain ⟨e, he⟩ := smooth_iff_level.1 P.right z
  let S : Subrepresentation α := ⟨fixedBy β (e.grp m'), fun a x h b hb => by rw [← P.comm, h b hb]⟩
  have : Nontrivial S.toSubmodule := ⟨⟨z, he⟩, 0, fun h => hz congr($h)⟩
  obtain ⟨τ, g, hg⟩ := P.exists_sub pos S.toRepresentation S.toSubmodule.subtype (fun _ _ => rfl) Subtype.val_injective Subtype.property
  obtain ⟨d, x, hx, hd⟩ := τ.exists_fixed
  let T : Subrepresentation (Representation.linHom (.trivial ℂ _ τ.V) β) :=
    ⟨⟨⟨⟨{f | ∀ a y, f (τ.ρ a y) = α a (f y)}, fun i j a y => by simp [i a, j a]⟩, by simp⟩, fun c _ i a y => by simp [i a]⟩, fun b f i a y => (congrArg (β b) (i a y)).trans (P.comm ..).symm⟩
  have : Nontrivial T.toSubmodule := ⟨⟨S.toSubmodule.subtype ∘ₗ g.toLinearMap, fun a y => congrArg Subtype.val (g.isIntertwining _ _ a y)⟩, 0,
    fun h => hx (hg (Subtype.ext (congr(($h).1 x).trans (by simp))))⟩
  have inj : Function.Injective (LinearMap.applyₗ x ∘ₗ T.toSubmodule.subtype) := (injective_iff_map_eq_zero _).2 fun f h => Subtype.ext (not_not.1 fun i =>
    (τ.exists_apply_ne i hx).elim fun a j => j ((f.2 a x).trans ((congrArg _ h).trans (map_zero _))))
  obtain ⟨τ', g', hg'⟩ := P.symm.exists_sub pos' T.toRepresentation _ (fun _ _ => rfl) inj fun f => hd.map f.1 f.2
  let F := TensorProduct.lift (T.toSubmodule.subtype ∘ₗ g'.toLinearMap).flip
  have k a b y : F (TensorProduct.map (τ.ρ a) (τ'.ρ b) y) = α a (β b (F y)) := by
    induction y with
    | add _ _ i j => simp only [map_add, i, j]
    | tmul y y' => exact ((g' _).2 a y).trans (congrArg _ congr(($(g'.isIntertwining _ _ b y')).1 y))
  obtain ⟨x', hx'⟩ := exists_ne (0 : τ'.V)
  have ne : F (x ⊗ₜ x') ≠ 0 := fun h => hx' (hg' (inj (h.trans (by simp))))
  let E := LinearEquiv.ofBijective F ⟨(injective_iff_map_eq_zero _).2 fun y h => not_not.1 fun i => ne (by
      rw [← LinearMap.mem_ker, tensor_eq_top τ τ' (S := LinearMap.ker F) i fun a b => by simp [levi_eq, k, h]]; trivial),
    LinearMap.range_eq_top.1 (P.irr _ _ ne fun a b => ⟨_, k a b _⟩)⟩
  exact ⟨τ, τ', E.symm, fun a b y => E.symm_apply_eq.2 ((k a b _).trans (congrArg (α a <| β b ·) (E.apply_symm_apply y))).symm⟩
end Pair
end JacquetInducedEmbedding

end GeneralLinearForms.LocalBijection
