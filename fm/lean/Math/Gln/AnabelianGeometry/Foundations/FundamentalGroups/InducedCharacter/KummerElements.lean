import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.LagrangeDescent
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.KummerCharacter

noncomputable section

namespace PadicSections
namespace G
namespace KummerConjugateOpen

variable {F A : Type} [Field F] [Field A] [Algebra F A] [IsAlgClosed A] [Algebra.IsAlgebraic F A]

theorem fix_of_adjoin (t : Set A) (x : A ≃ₐ[F] A) (h : ∀ a ∈ t, x a = a) :
    x ∈ (IntermediateField.adjoin F t).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun a _ => Algebra.IsAlgebraic.isAlgebraic a)] at hz
  have hle : Algebra.adjoin F t ≤ AlgHom.equalizer (x : A →ₐ[F] A) (AlgHom.id F A) :=
    Algebra.adjoin_le fun a ha => (AlgHom.mem_equalizer _ _ _).2 (h a ha)
  exact (AlgHom.mem_equalizer _ _ _).1 (hle hz)

theorem sep_map (σ : A ≃ₐ[F] A) (a : A) (h : IsSeparable F a) : IsSeparable F (σ a) := by
  unfold IsSeparable at *
  rw [minpoly.algEquiv_eq]; exact h

theorem map_inv_eq_neg_of_additive_on_subgroup {G : Type} [Group G] {r : ℕ} (N : Subgroup G) (be : G → ZMod r)
    (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) (x : G) (hx : x ∈ N) : be x⁻¹ = - be x := by
  have h1 : be 1 = 0 := by
    have := hbe 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    have h2 : be 1 + be 1 - be 1 = be 1 - be 1 := by rw [← this]
    simpa using h2
  have := hbe x hx x⁻¹ (inv_mem hx)
  rw [mul_inv_cancel, h1] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem map_inv_mul_mul_eq_of_additive_on_subgroup {G : Type} [Group G] {r : ℕ} (N : Subgroup G) (be : G → ZMod r)
    (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y) (m z : G) (hm : m ∈ N) (hz : z ∈ N) :
    be (m⁻¹ * z * m) = be z := by
  rw [hbe _ (N.mul_mem (inv_mem hm) hz) _ hm, hbe _ (inv_mem hm) _ hz, map_inv_eq_neg_of_additive_on_subgroup N be hbe m hm]
  ring

theorem conj_open (V : Set (A ≃ₐ[F] A)) (hV : IsOpen V) (g : A ≃ₐ[F] A) :
    IsOpen {x : A ≃ₐ[F] A | g⁻¹ * x * g ∈ V} := by
  have hc : Continuous (fun x : A ≃ₐ[F] A => g⁻¹ * x * g) :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact hV.preimage hc

theorem core (N : Subgroup (A ≃ₐ[F] A)) [hN : N.Normal] (β : A)
    (hβ : ∀ σ : A ≃ₐ[F] A, σ β = β ↔ σ ∈ N) (hβs : IsSeparable F β)
    (S : Finset A) (hS1 : ∀ α ∈ S, ∃ σ : A ≃ₐ[F] A, σ β = α) (hS2 : ∀ σ : A ≃ₐ[F] A, σ β ∈ S)
    (E : IntermediateField F A) (hE : E ≤ separableClosure F A)
    (r q : ℕ) (hr : 1 ≤ r) (hrq : r ∣ q) (ζ : A) (hζE : ζ ∈ E) (hζ : IsPrimitiveRoot ζ r)
    (be : (A ≃ₐ[F] A) → ZMod r) (hbe : ∀ x ∈ N, ∀ y ∈ N, be (x * y) = be x + be y)
    (hbo : IsOpen {x | x ∈ N ∧ be x = 0}) :
    ∃ y : A → A, (∀ α ∈ S, y α ≠ 0) ∧
      (∃ B : Polynomial A, (∀ n, B.coeff n ∈ E) ∧ ∀ α ∈ S, B.eval α = y α ^ q) ∧
      ∀ x ∈ N, x ∈ E.fixingSubgroup → ∀ α ∈ S, ∀ σ : A ≃ₐ[F] A, σ β = α →
        x (y α) = ζ ^ (be (σ⁻¹ * x * σ)).val * y α := by
  classical
  set H := E.fixingSubgroup with hH
  have hSst : ∀ τ : A ≃ₐ[F] A, ∀ α ∈ S, τ α ∈ S := by
    intro τ α hα
    obtain ⟨σ, rfl⟩ := hS1 α hα
    rw [← AlgEquiv.mul_apply]; exact hS2 _
  let O : A → Set A := fun α => {a | ∃ h ∈ H, h α = a}
  let ρ : A → A := fun α => Classical.epsilon (fun a => a ∈ O α)
  have hρO : ∀ α, ρ α ∈ O α := fun α => Classical.epsilon_spec ⟨α, 1, one_mem _, rfl⟩
  have hOeq : ∀ α, ∀ h ∈ H, O (h α) = O α := by
    intro α h hh
    ext a
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k * h, mul_mem hk hh, by rw [AlgEquiv.mul_apply]⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k * h⁻¹, mul_mem hk (inv_mem hh), ?_⟩
      rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply h⁻¹, inv_mul_cancel, AlgEquiv.one_apply]
  have hρeq : ∀ α, ∀ h ∈ H, ρ (h α) = ρ α := by
    intro α h hh
    show Classical.epsilon (fun a => a ∈ O (h α)) = Classical.epsilon (fun a => a ∈ O α)
    rw [hOeq α h hh]
  have hhh : ∀ α, ∃ h ∈ H, h (ρ α) = α := by
    intro α
    obtain ⟨k, hk, hka⟩ := hρO α
    refine ⟨k⁻¹, inv_mem hk, ?_⟩
    rw [← hka, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  choose hh hhH hhρ using hhh
  have hρS : ∀ α ∈ S, ρ α ∈ S := by
    intro α hα
    obtain ⟨k, _, hk⟩ := hρO α
    rw [← hk]; exact hSst k α hα
  let L : A → IntermediateField F A := fun a => IntermediateField.adjoin F ((E : Set A) ∪ {a})
  have hLfix : ∀ a, ∀ x ∈ H, x a = a → x ∈ (L a).fixingSubgroup := by
    intro a x hx hxa
    apply fix_of_adjoin
    rintro z (hz | hz)
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx z hz
    · rw [Set.mem_singleton_iff.1 hz]; exact hxa
  have hLa : ∀ a, a ∈ L a := fun a => IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hζL : ∀ a, ζ ∈ L a := fun a => IntermediateField.subset_adjoin _ _ (Or.inl hζE)
  have hK : ∀ a ∈ S, ∃ σ : A ≃ₐ[F] A, σ β = a ∧ ∃ w : A, w ≠ 0 ∧ w ^ r ∈ L a ∧
      ∀ x ∈ (L a).fixingSubgroup, x w = ζ ^ (be (σ⁻¹ * x * σ)).val * w := by
    intro a ha
    obtain ⟨σ, hσ⟩ := hS1 a ha
    refine ⟨σ, hσ, ?_⟩
    have hinN : ∀ x ∈ (L a).fixingSubgroup, σ⁻¹ * x * σ ∈ N := by
      intro x hx
      apply (hβ _).1
      have hxa : x a = a := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hx a (hLa a)
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ, hxa, ← hσ, ← AlgEquiv.mul_apply,
        inv_mul_cancel, AlgEquiv.one_apply]
    let U : Subgroup (A ≃ₐ[F] A) :=
      { carrier := {x | σ⁻¹ * x * σ ∈ N ∧ be (σ⁻¹ * x * σ) = 0}
        mul_mem' := by
          rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
          have he : σ⁻¹ * (x * y) * σ = (σ⁻¹ * x * σ) * (σ⁻¹ * y * σ) := by group
          refine ⟨?_, ?_⟩
          · rw [he]; exact N.mul_mem hx1 hy1
          · show be (σ⁻¹ * (x * y) * σ) = 0
            rw [he, hbe _ hx1 _ hy1, hx2, hy2, add_zero]
        one_mem' := by
          have he : σ⁻¹ * (1 : A ≃ₐ[F] A) * σ = 1 := by group
          refine ⟨?_, ?_⟩
          · show σ⁻¹ * 1 * σ ∈ N
            rw [he]; exact one_mem _
          · show be (σ⁻¹ * 1 * σ) = 0
            rw [he]
            have := hbe 1 (one_mem _) 1 (one_mem _)
            rw [one_mul] at this
            have h2 : be 1 + be 1 - be 1 = be 1 - be 1 := by rw [← this]
            simpa using h2
        inv_mem' := by
          rintro x ⟨hx1, hx2⟩
          have he : σ⁻¹ * x⁻¹ * σ = (σ⁻¹ * x * σ)⁻¹ := by group
          refine ⟨?_, ?_⟩
          · show σ⁻¹ * x⁻¹ * σ ∈ N
            rw [he]; exact inv_mem hx1
          · show be (σ⁻¹ * x⁻¹ * σ) = 0
            rw [he, map_inv_eq_neg_of_additive_on_subgroup N be hbe _ hx1, hx2, neg_zero] }
    have hUo : IsOpen (U : Set (A ≃ₐ[F] A)) := conj_open _ hbo σ
    exact KummerCharacterAtLevel.kummerAt (L a) r hr ζ (hζL a) hζ (fun x => be (σ⁻¹ * x * σ))
      (fun x hx y hy => by
        show be (σ⁻¹ * (x * y) * σ) = be (σ⁻¹ * x * σ) + be (σ⁻¹ * y * σ)
        have he : σ⁻¹ * (x * y) * σ = (σ⁻¹ * x * σ) * (σ⁻¹ * y * σ) := by group
        rw [he, hbe _ (hinN x hx) _ (hinN y hy)])
      U hUo (fun x hx _ => hx.2)
  choose! σf hσf wf hw0 hwr hwx using hK
  let y : A → A := fun α => hh α (wf (ρ α))
  have hhζ : ∀ α, hh α ζ = ζ := fun α =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hhH α) ζ hζE
  have hζq : ζ ^ q = 1 := (hζ.pow_eq_one_iff_dvd q).2 hrq
  have hact : ∀ α ∈ S, ∀ τ ∈ H, ∀ α', τ α = α' → ρ α' = ρ α →
      ∃ k : ℕ, τ (y α) = ζ ^ k * hh α' (wf (ρ α)) ∧
        (τ ∈ N → α' = α → k = (be ((hh α * σf (ρ α))⁻¹ * τ * (hh α * σf (ρ α)))).val) := by
    intro α hα τ hτ α' hα' hρ'
    have hinv : ∀ (g : A ≃ₐ[F] A) (u v : A), g u = v → g⁻¹ v = u := by
      intro g u v h; rw [← h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have hmH : (hh α')⁻¹ * τ * hh α ∈ H := mul_mem (mul_mem (inv_mem (hhH α')) hτ) (hhH α)
    have hma : ((hh α')⁻¹ * τ * hh α) (ρ α) = ρ α := by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hhρ α, hα', hinv _ _ _ (hhρ α'), hρ']
    have hmL := hLfix (ρ α) _ hmH hma
    have hw := hwx (ρ α) (hρS α hα) _ hmL
    have hsplit : τ = hh α' * ((hh α')⁻¹ * τ * hh α) * (hh α)⁻¹ := by group
    refine ⟨(be ((σf (ρ α))⁻¹ * ((hh α')⁻¹ * τ * hh α) * σf (ρ α))).val, ?_, ?_⟩
    · have hg : τ * hh α = hh α' * ((hh α')⁻¹ * τ * hh α) := by group
      calc τ (hh α (wf (ρ α))) = (τ * hh α) (wf (ρ α)) := rfl
        _ = (hh α' * ((hh α')⁻¹ * τ * hh α)) (wf (ρ α)) := by rw [hg]
        _ = hh α' (((hh α')⁻¹ * τ * hh α) (wf (ρ α))) := rfl
        _ = _ := by rw [hw, map_mul, map_pow, hhζ]
    · intro _ hαα
      rw [hαα]
      rw [show (σf (ρ α))⁻¹ * ((hh α)⁻¹ * τ * hh α) * σf (ρ α) =
        (hh α * σf (ρ α))⁻¹ * τ * (hh α * σf (ρ α)) by group]
  have hinv : ∀ (g : A ≃ₐ[F] A) (u v : A), g u = v → g⁻¹ v = u := by
    intro g u v h; rw [← h, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hsepS : ∀ α ∈ S, IsSeparable F α := by
    intro α hα
    obtain ⟨σ, rfl⟩ := hS1 α hα
    exact sep_map σ β hβs
  refine ⟨y, fun α hα => ?_, ?_, ?_⟩
  · show hh α (wf (ρ α)) ≠ 0
    exact (map_ne_zero (hh α)).2 (hw0 _ (hρS α hα))
  · refine lagrange_descent E S (fun α => y α ^ q) (fun τ _ α hα => hSst τ α hα)
      (fun τ hτ α hα => ?_) (fun α hα => ⟨hsepS α hα, ?_⟩)
    · obtain ⟨k, hk, -⟩ := hact α hα τ hτ (τ α) rfl (hρeq α τ hτ)
      show (hh (τ α) (wf (ρ (τ α)))) ^ q = τ (y α ^ q)
      rw [map_pow, hk, mul_pow, ← pow_mul, mul_comm k q, pow_mul, hζq, one_pow, one_mul,
        hρeq α τ hτ]
    · show IsSeparable F ((hh α (wf (ρ α))) ^ q)
      rw [← map_pow]
      apply sep_map
      obtain ⟨c, hc⟩ := hrq
      have hmem : wf (ρ α) ^ q ∈ L (ρ α) := by
        rw [hc, pow_mul]; exact pow_mem (hwr _ (hρS α hα)) c
      have hle : L (ρ α) ≤ separableClosure F A := by
        rw [IntermediateField.adjoin_le_iff]
        rintro z (hz | hz)
        · exact hE hz
        · rw [Set.mem_singleton_iff.1 hz]
          exact mem_separableClosure_iff.2 (hsepS _ (hρS α hα))
      exact mem_separableClosure_iff.1 (hle hmem)
  · intro x hx hxH α hα σ hσ
    have hc : σ⁻¹ * x * σ ∈ N := by
      have := hN.conj_mem x hx σ⁻¹
      rwa [inv_inv] at this
    have hxα : x α = α := by
      have h1 := (hβ _).2 hc
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hσ] at h1
      have h2 := congrArg σ h1
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hσ] at h2
      exact h2
    obtain ⟨k, hk, hk2⟩ := hact α hα x hxH α hxα rfl
    rw [hk2 hx rfl] at hk
    show x (hh α (wf (ρ α))) = _
    rw [hk]
    congr 3
    set τ' := hh α * σf (ρ α) with hτ'
    have hτβ : τ' β = α := by
      rw [hτ', AlgEquiv.mul_apply, hσf _ (hρS α hα), hhρ α]
    have hm : σ⁻¹ * τ' ∈ N := by
      apply (hβ _).1
      rw [AlgEquiv.mul_apply, hτβ, hinv _ _ _ hσ]
    have he : τ'⁻¹ * x * τ' = (σ⁻¹ * τ')⁻¹ * (σ⁻¹ * x * σ) * (σ⁻¹ * τ') := by group
    rw [he, map_inv_mul_mul_eq_of_additive_on_subgroup N be hbe _ _ hm hc]

end KummerConjugateOpen
end G
end PadicSections

end
