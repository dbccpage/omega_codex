import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.HigmanLemmas
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.TwoTermComplexes

namespace ArtinSoluble.R
open TensorProduct
set_option linter.unusedSectionVars false
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex
variable {A H M K Q : Type} [CommRing A] [Group H] [AddCommGroup M] [Module A M] [AddCommGroup K] [Module A K]
  [AddCommGroup Q] [Module A Q] {p : ℕ} [Fact p.Prime] {N : Subgroup H} [N.Normal] [N.FiniteIndex]
  {ρ : Representation A H M} {ρK : Representation A H K} {ρQ : Representation A H Q}

theorem Induced.mod (h : Induced N ρ) : InducedMod p N ρ := Higman.mod h

theorem InducedMod.retract (h : InducedMod p N ρ) (i : K →+ M) (r : M →+ K) (hi : ∀ g x, i (ρK g x) = ρ g (i x))
    (hr : ∀ g x, r (ρ g x) = ρK g (r x)) (hri : ∀ x, r (i x) = x) : InducedMod p N ρK := by
  refine ⟨fun g hg x => by rw [← hri x, ← hr, h.fix g hg], fun V _ _ hV fV f hf => ?_⟩
  obtain ⟨θ, hθ⟩ := h.out V hV fV (f.comp r) (by simp [hr, hf])
  exact ⟨θ.comp i, by simp [hi, hθ, hri]⟩

theorem InducedMod.prod (hK : InducedMod p N ρK) (hQ : InducedMod p N ρQ) : InducedMod p N (ρK.prod ρQ) := by
  refine ⟨fun g hg x => Prod.ext (hK.fix g hg _) (hQ.fix g hg _), fun V _ _ hV fV f hf => ?_⟩
  obtain ⟨θ, hθ⟩ := hK.out V hV fV (f.comp (.inl K Q)) (by simp [← hf])
  obtain ⟨θ', hθ'⟩ := hQ.out V hV fV (f.comp (.inr K Q)) (by simp [← hf])
  simp only [finsum_eq_sum_of_fintype] at hθ hθ' ⊢
  exact ⟨θ.coprod θ', fun x => by simp [Finset.sum_add_distrib, hθ, hθ', ← map_add f]⟩

theorem InducedMod.iff_of_exact (hK : InducedMod p N ρK) (i : K →ₗ[A] M) (π : M →ₗ[A] Q)
    (hi : ∀ g x, i (ρK g x) = ρ g (i x)) (hπ : ∀ g x, π (ρ g x) = ρQ g (π x)) (inj : Function.Injective i)
    (ex : Function.Exact i π) (surj : Function.Surjective π) (tf : ∀ x : Q, p • x = 0 → x = 0)
    (fix : ∀ g ∈ N, ∀ x, ρ g x = x) : InducedMod p N ρ ↔ InducedMod p N ρQ := by
  have pure := Higman.pure_of_torsionFree inj ex tf
  refine ⟨fun h => Higman.quotient hK h i π hi hπ pure ex surj, fun h => ⟨fix, fun V _ _ hV fV f hf => ?_⟩⟩
  obtain ⟨θ₀, h₀⟩ := hK.out V hV fV (f.comp i.toAddMonoidHom) (by simp [hi, hf])
  obtain ⟨θ₁, h₁⟩ := Higman.extend hV i.toAddMonoidHom pure θ₀
  obtain ⟨T, hT, eT⟩ := Higman.exists_trace fix fV θ₁
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, finsum_eq_sum_of_fintype] at h₀ h₁
  obtain ⟨f', hf'⟩ := Higman.factor ex surj (f - T) (by simp [hT, ← hi, h₁, h₀])
  obtain ⟨θ₂, h₂⟩ := h.out V hV fV f' fun g => surj.forall.2 (by simp [← hπ, hf', hf, eT, smul_sub])
  simp only [finsum_eq_sum_of_fintype] at h₂ ⊢
  exact ⟨θ₁ + θ₂.comp π.toAddMonoidHom, by simp [Finset.sum_add_distrib, hπ, h₂, hf', hT]⟩

theorem InducedMod.tensor (h : InducedMod p N ρ) (ρ' : Representation A H (A ⊗[ℤ] M))
    (hρ : ∀ g a x, ρ' g (a ⊗ₜ x) = a ⊗ₜ ρ g x) : InducedMod p N ρ' := 
  Higman.tensor h (TensorProduct.comm ℤ M A).toAddEquiv fun g x a => hρ g a x

theorem InducedMod.of_res {T : T2 A} (P : T.Res) {ρ0 : Representation A H P.P0} {ρ1 : Representation A H P.P1}
    {ρ2 : Representation A H P.P2} {ρC : Representation A H T.C} {ρZ : Representation A H T.Z}
    (h0 : InducedMod p N ρ0) (h1 : InducedMod p N ρ1) (h2 : InducedMod p N ρ2) (hC : InducedMod p N ρC)
    (d0 : ∀ g x, P.d0 (ρ0 g x) = ρ1 g (P.d0 x)) (d1 : ∀ g x, P.d1 (ρ1 g x) = ρ2 g (P.d1 x))
    (a1 : ∀ g x, P.a1 (ρ1 g x) = ρC g (P.a1 x)) (a2 : ∀ g x, P.a2 (ρ2 g x) = ρZ g (P.a2 x))
    (d : ∀ g x, T.d (ρC g x) = ρZ g (T.d x)) (t2 : ∀ x : P.P2, p • x = 0 → x = 0)
    (tC : ∀ x : T.C, p • x = 0 → x = 0) (tZ : ∀ x : T.Z, p • x = 0 → x = 0) : InducedMod p N ρZ := by
  let f := P.d1.prod P.a1
  have hf : ∀ g x, f (ρ1 g x) = ρ2.prod ρC g (f x) := fun g x => Prod.ext (d1 g x) (a1 g x)
  let σ := (ρ2.prod ρC).subrepresentation (LinearMap.range f) (by rintro g _ ⟨x, rfl⟩; exact ⟨_, hf g x⟩)
  have e₁ : Function.Exact P.d0 f := fun x =>
    ⟨fun e => P.ex1 x (congrArg Prod.fst e) (congrArg Prod.snd e), by rintro ⟨y, rfl⟩; exact Prod.ext (P.dd y) (P.a1_d0 y)⟩
  have hσ : InducedMod p N σ := Higman.quotient h0 h1 P.d0 f.rangeRestrict d0 (fun g x => Subtype.ext (hf g x))
    (Higman.pure_of_torsionFree P.inj e₁ fun x e => Prod.ext (t2 _ (congrArg Prod.fst e)) (tC _ (congrArg Prod.snd e)))
    (fun x => Subtype.ext_iff.trans (e₁ x)) f.surjective_rangeRestrict
  have e₂ : Function.Exact (LinearMap.range f).subtype (P.a2.coprod (-T.d)) := fun x => by
    constructor
    · intro e
      obtain ⟨y, h, h'⟩ := P.ex2 x.1 x.2 (by simpa [add_neg_eq_zero] using e)
      exact ⟨⟨x, y, Prod.ext h h'⟩, rfl⟩
    · rintro ⟨⟨_, y, rfl⟩, rfl⟩
      exact add_neg_eq_zero.2 (P.comm y)
  refine Higman.quotient hσ (h2.prod hC) _ _ (fun _ _ => rfl) (by simp [a2, d])
    (Higman.pure_of_torsionFree (Submodule.injective_subtype _) e₂ tZ) e₂ fun z => ?_
  obtain ⟨x, c, e⟩ := P.surj z
  exact ⟨(x, c), by simp [e]⟩

theorem InducedMod.descends [IsAddTorsionFree A] [Module.Flat A M] [Module.Flat A K] (hp : IsPGroup p (H ⧸ N))
    (h : InducedMod p N ρ) (r : K →ₗ[A] M) (inj : Function.Injective r) (hr : ∀ g y, ρ g (r y) = r y)
    (hν : ∀ x, ∃ y, r y = ∑ᶠ q : H ⧸ N, ρ q.out x) (E : Type) [AddCommGroup E] [Module A E] (hE : ∀ e : E, p • e = 0) :
    Function.Injective (r.rTensor E) ∧ (∀ x, (∀ g, (ρ g).rTensor E x = x) → ∃ y, r.rTensor E y = x) ∧
      ∀ c : H → M ⊗[A] E, (∀ g ∈ N, c g = 0) → (∀ g h, c (g * h) = c g + (ρ g).rTensor E (c h)) →
        ∃ x, ∀ g, c g = (ρ g).rTensor E x - x := by
  simp only [finsum_eq_sum_of_fintype, ← Higman.norm_apply] at hν
  obtain ⟨ν, rν⟩ : ∃ ν : M →ₗ[A] K, ∀ x, r (ν x) = Higman.norm N ρ x := by
    choose ν e using hν
    exact ⟨⟨⟨ν, fun _ _ => inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩, e⟩
  have tf : ∀ x : M, p • x = 0 → x = 0 := fun x e => by
    have reg : (p : A) ∈ nonZeroDivisors A := mem_nonZeroDivisors_iff_left.2 fun a ha =>
      nsmul_right_injective (Fact.out : p.Prime).ne_zero (by simpa using ha)
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := M) reg (by simpa [Nat.cast_smul_eq_nsmul] using e)
  have sν : Function.Surjective ν := fun y =>
    (Higman.exists_norm hp h tf (r y) fun g => hr g y).imp fun x e => inj ((rν x).trans e)
  have iν : ∀ g, ν ∘ₗ ρ g = ν := fun g => LinearMap.ext fun x => inj (by simp [rν, Higman.norm_rho h.fix])
  have kν : ∀ x, ν x = 0 → Higman.norm N ρ x = 0 := fun x e => by rw [← rν, e, map_zero]
  have iM := Higman.induced_rep hp h ν sν iν kν hE
  have iW := Higman.induced_of_killed iM (Higman.killed hE)
  have nW : ∀ x, r.rTensor E (ν.rTensor E x) = Higman.norm N (Higman.rep ρ E) x := by
    have : r.rTensor E ∘ₗ ν.rTensor E = Higman.norm N (Higman.rep ρ E) := by
      ext; simp [rν, Higman.norm_apply, sum_tmul]
    exact LinearMap.congr_fun this
  refine ⟨(injective_iff_map_eq_zero _).2 ((LinearMap.rTensor_surjective E sν).forall.2 fun x e =>
    (Higman.null_iff h ν sν iν kν hE x).1 (Higman.null_of_norm iM (nW x ▸ e))), fun x hx => ?_, Higman.coboundary iW⟩
  obtain ⟨θ, hθ⟩ := iW.out
  exact ⟨ν.rTensor E (θ x), by
    rw [nW, Higman.norm_apply]; simpa only [finsum_eq_sum_of_fintype, Higman.rep_apply, hx] using hθ x⟩

end ArtinSoluble.R
