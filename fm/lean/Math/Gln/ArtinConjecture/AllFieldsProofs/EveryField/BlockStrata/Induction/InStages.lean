import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Radical.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation.LeviFactorOperator
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.EF.Sh
open scoped Topology ArtinAllFields.Cx.Lc
open Filter

variable {M : ℕ} {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] {T : Set (Pl K)}
  {J J' : Subgroup (GA K M)} {W₀ : Type} [AddCommGroup W₀] [Module R W₀]

theorem part_comm (T : Set (Pl K)) (a c : GA K M) : part T a * part Tᶜ c = part Tᶜ c * part T a :=
  ga_ext fun v => by by_cases hv : v ∈ T <;> simp [hv]

theorem stage (ρ : Representation R J ((J ⧸ J'.subgroupOf J) → W₀)) (le : J' ≤ J) (hJ : IsCompactOpenSubgroupAt T J) (hJ' : IsCompactOpenSubgroupAt T J')
    (hρ : ∀ j φ x, ρ j φ x = φ (j⁻¹ • x)) :
    Nonempty ((compactInductionFunctor R T J).obj (Rep.of ρ) ≅ (compactInductionFunctor R T J').obj (Rep.trivial R J' W₀)) := by
  let 𝔅 : Set (GA K M × J × R) := {b | part T b.1 = b.2.1 ∧ b.2.2 = 1}
  let 𝔅' : Set (GA K M × J' × R) := {b | part T b.1 = b.2.1 ∧ b.2.2 = 1}
  let V : Rep.{0} R J := Rep.of ρ
  let V' : Rep.{0} R J' := Rep.trivial R J' W₀
  let x₁ : J ⧸ J'.subgroupOf J := ((1 : J) : J ⧸ J'.subgroupOf J)
  have dec (b : GA K M) : b = part Tᶜ b * part T b := by rw [← part_comm, part_mul_compl]
  have pc (b : GA K M) : part T (part Tᶜ b) = 1 := by simp [part_part]
  have fwd (F : indSub 𝔅 V) : (fun g => F.1 g x₁) ∈ indSub 𝔅' V' := by
    obtain ⟨F, a, c, C, k, e⟩ := F
    refine ⟨fun b hb g => ?_, c.mono fun x h g => congrFun (h g) x₁, C * (J : Set (GA K M)), k.mul hJ.compact,
      fun g hg => ?_⟩
    · obtain ⟨b, h, r⟩ := b
      obtain ⟨h1, h2 : r = 1⟩ := hb
      have := congrFun (a (b, ⟨h, le h.2⟩, 1) ⟨h1, rfl⟩ g) x₁
      simp only [one_smul, V, Rep.of_ρ, hρ] at this
      subst h2
      show (1 : R) • F (g * b) x₁ = F g x₁
      rw [one_smul, ← this]
      exact congrArg (F (g * b)) (QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using J'.inv_mem h.2))
    · refine congrFun (e g fun b hb hC => hg (part Tᶜ b.1, 1, 1) ⟨pc _, rfl⟩ ?_) x₁
      refine ⟨g * b.1, hC, (part T b.1)⁻¹, J.inv_mem (hb.1 ▸ b.2.1.2), ?_⟩
      conv_lhs => arg 1; rw [dec b.1, ← mul_assoc]
      exact mul_inv_cancel_right _ _
  have inv1 (f : indSub 𝔅' V') (g : GA K M) {c : GA K M} (h : J') (hc : part T c = h) : f.1 (g * c) = f.1 g := by
    simpa using f.2.1 (c, h, 1) ⟨hc, rfl⟩ g
  let bwd : indSub 𝔅' V' → GA K M → (J ⧸ J'.subgroupOf J) → W₀ := fun f g =>
    Quotient.lift (fun j : J => f.1 (g * j)) fun i j hij => by
      have m : ((i⁻¹ * j : J) : GA K M) ∈ J' := Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 hij)
      rw [← inv1 f (g * i) ⟨_, m⟩ (hJ'.at_ _ m)]
      simp [mul_assoc]
  have bwd_mk (f : indSub 𝔅' V') (g : GA K M) (j : J) : bwd f g (j : J ⧸ J'.subgroupOf J) = f.1 (g * j) := rfl
  have bwd_mem (f : indSub 𝔅' V') : bwd f ∈ indSub 𝔅 V := by
    refine ⟨fun b hb g => funext fun x => ?_, f.2.2.1.mono fun x h g => funext fun y => ?_, ?_⟩
    · obtain ⟨b, j₀, r⟩ := b
      obtain ⟨h1, h2 : r = 1⟩ := hb
      subst h2
      obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective x
      simp only [one_smul, V, Rep.of_ρ, hρ]
      rw [MulAction.Quotient.smul_coe, bwd_mk, bwd_mk]
      have e : g * b * ((j₀⁻¹ * j : J) : GA K M) = g * (j : GA K M) * part Tᶜ b := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, ← h1]
        conv_lhs => arg 1; rw [dec b]
        rw [mul_assoc g (j : GA K M), ← hJ.at_ _ j.2, part_comm]
        group
      rw [smul_eq_mul, e, inv1 f _ 1 (pc b)]
    · obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective y
      rw [bwd_mk, bwd_mk, mul_assoc]
      exact h _
    · obtain ⟨C, k, e⟩ := f.2.2.2
      refine ⟨C, k, fun g hg => funext fun y => ?_⟩
      obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective y
      rw [bwd_mk]
      refine e _ fun b hb hC => hg (j * b.1, j * ⟨b.2.1, le b.2.1.2⟩, 1) ⟨?_, rfl⟩ (mul_assoc g _ b.1 ▸ hC)
      rw [map_mul, hJ.at_ _ j.2, hb.1]
      rfl
  let E : (compactInductionFunctor R T J).obj (Rep.of ρ) →ₗ[R] (compactInductionFunctor R T J').obj (Rep.trivial R J' W₀) :=
    ⟨⟨fun F => ⟨fun g => F.1 g x₁, fwd F⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have bij : Function.Bijective E := by
    constructor
    · intro F G h
      refine Subtype.ext (funext fun g => funext fun x => ?_)
      obtain ⟨j, rfl⟩ := QuotientGroup.mk_surjective x
      have key (F : indSub 𝔅 V) : F.1 g (j : J ⧸ J'.subgroupOf J) = F.1 (g * j) x₁ := by
        have := congrFun (F.2.1 ((j : GA K M), j, 1) ⟨hJ.at_ _ j.2, rfl⟩ g) (j : J ⧸ J'.subgroupOf J)
        simp only [one_smul, V, Rep.of_ρ, hρ] at this
        rw [← this, MulAction.Quotient.smul_coe]
        simp [x₁]
      rw [key, key]
      exact congrFun (congrArg Subtype.val h) (g * j)
    · exact fun f => ⟨⟨bwd f, bwd_mem f⟩, Subtype.ext (funext fun g => (bwd_mk f g 1).trans (by simp))⟩
  exact ⟨Rep.mkIso (.mk (LinearEquiv.ofBijective E bij) fun _ => rfl)⟩

end ArtinAllFieldsProofs.StrataBlockAnnihilation.LeviFactorOperator
