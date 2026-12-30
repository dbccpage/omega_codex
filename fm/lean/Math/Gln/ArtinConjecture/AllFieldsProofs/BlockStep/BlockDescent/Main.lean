import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.LocalNilpotence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory CategoryTheory.Limits ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh

variable {A : Type} [CommRing A] {r : ℕ} {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞]

section Rev
variable {C T C' T' : Type*} [AddCommGroup C] [AddCommGroup T] [AddCommGroup C'] [AddCommGroup T']
  {z : AddMonoid.End C} {z' : AddMonoid.End C'} {ε : AddMonoid.End T} {ε' : AddMonoid.End T'} {Θ : C →+ T} {Θ' : C' →+ T'}
  {ψ : C →+ C'} {χ : T →+ T'}

theorem IsKilledByPower.comap {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] {f : G →+ G'} {w : AddMonoid.End G} {w' : AddMonoid.End G'}
    (hf : Inter f w w') (hi : Function.Injective f) {x : G} (hx : IsKilledByPower w' (f x)) : IsKilledByPower w x := by
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, hi (by rw [Inter.pow hf, hk, map_zero])⟩

theorem good_rev (hψ : Function.Bijective ψ) (hχ : Function.Bijective χ) (hz : Inter ψ z z') (hε : Inter χ ε ε')
    (hΘ : ∀ x, χ (Θ x) = Θ' (ψ x)) (h₁ : Nil z') (h₂ : Nil ε') (h₃ : Surj z' ε' Θ') (h₄ : Inj z' ε' Θ') :
    Nil z ∧ Nil ε ∧ Surj z ε Θ ∧ Inj z ε Θ := by
  refine ⟨fun x => IsKilledByPower.comap hz.mul_sub_one hψ.1 (h₁ (ψ x)), fun v => IsKilledByPower.comap hε.mul_sub_one hχ.1 (h₂ (χ v)), fun v => ?_,
    fun x h1 h0 => hψ.1 (by rw [map_zero]; exact h₄ _ (h1.map hz.sub_one) (by rw [← hΘ]; exact h0.map hε))⟩
  obtain ⟨x', h1, h0⟩ := h₃ (χ v)
  obtain ⟨x, rfl⟩ := hψ.2 x'
  exact ⟨x, IsKilledByPower.comap hz.sub_one hψ.1 h1, IsKilledByPower.comap hε hχ.1 (by rw [map_sub, hΘ]; exact h0)⟩
end Rev

namespace FunctorialDescentData
theorem G_red_rev (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) {V V' : 𝒞} {f : V ⟶ V'} (hf : Y.Red f) (n : ℤ) (hG : Y.G h 1 V' n) : Y.G h 1 V n := by
  have bC := H_bij (AdditiveChainMapModIdeal.ofHom (Y.ConeFunctor.map f) (Ideal.span {Y.ϖ} ^ 1)) (fun n => (hf.cone n).surj) (fun n x hx => (hf.cone n).refl x hx) n
  have bT := H_bij (AdditiveChainMapModIdeal.ofHom (Y.KoszulTensorFunctor.map f) (Ideal.span {Y.ϖ} ^ 1)) (fun n => (hf.kos n).surj) (fun n x hx => (hf.kos n).refl x hx) n
  exact good_rev bC bT (fun c => AdditiveChainMapModIdeal.H_comm _ _ _ _ (fun n x => (congr(((($((Y.zConeNatTrans h).naturality f)).f n).hom x))).symm) n c)
    (fun c => AdditiveChainMapModIdeal.H_comm _ _ _ _ (fun n x => Y.εA_nat h 1 V V' f n x) n c)
    (fun c => AdditiveChainMapModIdeal.H_comm _ _ _ _ (fun n x => (congr(((($((Y.ΘN h).naturality f)).f n).hom x))).symm) n c)
    hG.1 hG.2.1 hG.2.2.1 hG.2.2.2
end FunctorialDescentData

theorem main (Y : FunctorialDescentData A 𝒞 r) (h : Y.Ok) {𝒬 : Set 𝒞}
    (res : ∀ V ∈ 𝒬, ∃ V'' ∈ 𝒬, ∃ V' ∈ 𝒬, ∃ (a : V'' ⟶ V') (b : V' ⟶ V), (∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], IsSplit (Φ.map a) (Φ.map b)) ∧
      ∃ V₀, Y.ReducesVia V₀ V' ∧ (Y.bd V₀).Cut)
    {π : CochainComplex 𝒞 ℤ} {b : ℕ} (within : Within b π) (mem : ∀ k, ∃ V ∈ 𝒬, Y.ReducesVia (π.X k) V)
    (flat : ∀ Φ ∈ [Y.E, Y.B, Y.W, Y.X], ∀ k i, IsSMulRegular ((Φ.obj (π.X k)).X i) Y.ϖ) :
    ArtinAllFields.EF.BlockStep₂.NilOn (Ideal.span {Y.ϖ}) ((totMap Y.proj).app π) ((totMap Y.zX).app π) ∧
      (Y.ε = 0 → ArtinAllFields.EF.BlockStep₂.NilOn (Ideal.span {Y.ϖ}) (𝟙 _) ((totMap Y.zX).app π)) := by
  have Q := Y.Q_good h 𝒬 res
  have sp : ∀ a, IsSplit (Y.incl.app (π.X a)) (Y.proj.app (π.X a)) := fun a => by
    obtain ⟨V, -, s, -⟩ := mem a; exact s
  have Gc : ∀ j, 1 ≤ j → ∀ a n, Y.G h j (π.X a) n := fun j hj a => by
    obtain ⟨V, hV, -, f, hf⟩ := mem a
    exact Y.G_all h (π.X a) (fun Φ hΦ i => flat Φ hΦ a i) (fun n => Y.G_red_rev h hf n (Q V hV n)) j hj
  have zc : ∀ i, i < -(b : ℤ) ∨ -(b : ℤ) + ((2 * b + 1 : ℕ) : ℤ) ≤ i → IsZero (π.X i) := fun i hi =>
    within i (by rcases hi with hi | hi <;> push_cast at hi <;> omega)
  refine ⟨Y.nilOn_proj h within (fun a => (sp a).1) fun j hj n => Y.GT_trunc h j b (2 * b + 1) (-(b : ℤ)) π within zc (Gc j hj) n,
    fun hε => Y.nilOn_all fun j hj n => Y.XT_of_bounded j (2 * b + 1) (-(b : ℤ)) π zc
      (fun a n => Y.isLocallyNilpotentOnCohomology_of_isSplit h j hε (π.X a) (sp a) n (Gc j hj a n)) n⟩

end ArtinAllFieldsProofs.KoszulConeDescent
