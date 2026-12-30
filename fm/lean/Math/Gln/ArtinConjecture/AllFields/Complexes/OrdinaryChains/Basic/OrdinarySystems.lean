import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions
import Gln.ArtinConjecture.AllFields.Chains.Orbits
noncomputable section
open scoped Classical Pointwise
open Matrix Function
namespace ArtinAllFields.Cx.BorelIwasawa
open Ch

section
variable {p N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] (X : Side p K)
  {S : Set (Pl K)} {A A₀ : Set (Pos K)} {U : Subgroup (GA K N)} {π : Submodule R (GA K N → W)}

theorem coef_left {f} (h : f ∈ coef S U π) (g : GA K N) : (fun a => f (g * a)) ∈ coef S U π := by
  obtain ⟨a, b, c, C, k, e⟩ := h
  refine ⟨fun x => by simpa only [mul_assoc] using a (g * x), fun u m x => by simpa only [mul_assoc] using b u m (g * x), ?_,
    _, (Homeomorph.mulLeft (part Sᶜ g)).isCompact_preimage.2 k, fun x n => e _ (by rw [map_mul]; exact n)⟩
  exact (((IsTopologicalGroup.continuous_conj g).tendsto' 1 1 (by simp)).eventually c).mono fun x h a => by simpa [mul_assoc] using h (g * a)

theorem inv_mul_mem_support_of_smul {γ : GeneralLinearOver K N} {s : List (SubspaceFlagVertex K N)} {a} (h : a ∈ X.alive A (s.map (γ • ·))) : (X.emb γ)⁻¹ * a ∈ X.alive A s := fun F sh => by
  refine (h (CoordSubspace.move γ F) (List.forall_mem_map.2 fun v m => ⟨F, sh v m, rfl⟩)).imp ?_ (.imp ?_ fun h => ?_)
  · exact (Submodule.map_eq_bot_iff (e := (GeneralLinearGroup.toLin γ).toLinearEquiv)).1
  · exact (Submodule.map_eq_top_iff (e := (GeneralLinearGroup.toLin γ).toLinearEquiv)).1
  · rwa [← X.pos_move γ, mul_inv_cancel_left]

theorem valid_sys : (X.sys (coef S U π) A).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ h := mul_eq_right.1 (congrArg Vx.g h)
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by ext; simp
  ρ_mul _ _ _ := by ext; simp [mul_assoc]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ le _ h a m := h a fun F sh => m F fun v k => sh v (le k)
  sub_act _ _ _ h := coef_left h _
  null_act _ _ _ h _ m := h _ (inv_mul_mem_support_of_smul X m)

theorem valid_rel : (X.rel (coef S U π) A₀ A).Valid :=
  have v (A) : (X.sys (coef S U π) A).Valid := valid_sys X
  { v A with
    sub_anti := fun _ _ n le _ h => ⟨h.1, (v A₀).null_anti n le h.2⟩
    sub_act := fun γ s f h => ⟨coef_left h.1 _, (v A₀).null_act γ s f h.2⟩ }

end

variable {Γ I Y R R' W W' : Type} [CommRing R] [CommRing R'] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] {φ : R →+* R'}
  (w : W →ₛₗ[φ] W') {Ψ : Sys R Γ I (Y → W)} {Ψ' : Sys R' Γ I (Y → W')}

theorem exists_change (act : Ψ.act = Ψ'.act) (eqv : ∀ γ f, w ∘ Ψ.ρ γ f = Ψ'.ρ γ (w ∘ f)) (sub : ∀ s, ∀ f ∈ Ψ.sub s, w ∘ f ∈ Ψ'.sub s)
    (null : ∀ s, ∀ f ∈ Ψ.null s, w ∘ f ∈ Ψ'.null s) : ∃ F : Ψ.Ch →ₛₗ[φ] Ψ'.Ch, ∀ s, ∀ f ∈ Ψ.sub s, F (Ψ.of s f) = Ψ'.of s (w ∘ f) := by
  let := Module.compHom Ψ'.Ch φ
  have co : Ψ.IsCo fun s f => Ψ'.of s (w ∘ f) := by
    refine ⟨by simp, fun s => ⟨fun f a g b => ?_, fun r f a => ?_⟩, fun s f _ n => Sys.of_null (null s f n), fun γ s f a b => ?_⟩
    · exact .trans (congrArg _ (by ext; simp)) ((Ψ'.isCo_of.lin s).add _ (sub s f a) _ (sub s g b))
    · exact .trans (congrArg _ (by ext; simp)) ((Ψ'.isCo_of.lin s).smul (φ r) _ (sub s f a))
    · have := sub _ _ b
      rw [act, eqv] at this ⊢
      exact Ψ'.isCo_of.inv γ s _ (sub s f a) this
  let F := Ψ.desc fun s f => Ψ'.of s (w ∘ f)
  exact ⟨⟨F.1, F.2⟩, fun _ _ => co.desc_of⟩

end ArtinAllFields.Cx.BorelIwasawa
