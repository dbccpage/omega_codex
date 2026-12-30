import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.DualSelmerVanishing02
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.SahLemma
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.Congruences
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyFullOrder

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} {Z : Set (Place p)} {R : Type}
  [CommRing R] [CA.IsCNL R] {𝒜 : Subalgebra R (Mat n R)} {𝔟 : Ideal R} {𝔠 : Place p → Ideal R} {c x : 𝔾 p → Mat n R}
  {σ : Type} {v : σ → Place p} {e : σ → Mat n R}

theorem Hyp.Γ_le (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) : D.Γ ≤ D.k.toSubgroup := fun g hg =>
  ⟨D.galois.le hg.1, D.L₀_le_E hg.1⟩

theorem Hyp.claim [Finite σ] [Finite (IsLocalRing.ResidueField R)] (H : Hyp D n M₁ M₂ Z 𝒜 𝔟 𝔠 c x v e) {ι₀ : Type}
    [Fintype ι₀] {w₀ : ι₀ → Place p} {τ φ : ι₀ → D.k.toSubgroup} (hR : DeepRepresentatives D Z v w₀ τ φ) {a : ℕ}
    {ρ' : Representation ℤ D.k.toSubgroup (Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a))}
    (hB : IsDual H.rep ρ' AddMonoidHom.eval) :
    ∀ y ∈ Z1S ρ' Z, (∀ i, ∀ h ∈ H.L w₀ τ φ i, pair (W v w₀ i) AddMonoidHom.eval h y = 0) → y ∈ B1 ρ' ⊤ := by
  intro y hy o
  refine H.sah_lemma_mem_coboundaries₂ hB hy.1 fun γ hγ ⟨f, hf, hxf⟩ => ?_
  have hργ : H.rep γ = LinearMap.id := by
    change cj 𝒜 𝔟 _ (x γ) = LinearMap.id
    rw [hxf]; exact conjAction_one_add_eq_id le_rfl hf
  have hε : eps p (γ : 𝔾 p) = 1 := mem_epsKer.1 hγ.2
  have hρ' : ∀ f' : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R) →+ ZMod (p ^ a), ρ' γ f' = f' := by
    intro f'
    ext m
    have := hB.equiv γ m f'
    rw [hργ, LinearMap.id_apply, hε, Units.val_one, pmul_one hB.tors] at this
    simpa using this
  have gen : ∀ g : D.k.toSubgroup, ∀ hg : (g : 𝔾 p) ∈ D.Γ, ∀ b, ∀ hb : b ∈ 𝔟,
      y γ (Submodule.Quotient.mk ⟨b • x g, Submodule.smul_mem_smul hb (H.hx.memΓ g hg)⟩) = 0 := by
    intro g hg b hb
    have hγg : ((γ * g : D.k.toSubgroup) : 𝔾 p) ∈ D.Γ := mul_mem hγ hg
    have k1 := H.kills hR hB hy o (γ * g) hγg b hb
    have k2 := H.kills hR hB hy o g hg b hb
    have hcoc : y (γ * g) = y γ + ρ' γ (y g) := hy.1.2 γ g trivial trivial
    rw [hcoc, hρ'] at k1
    have heq : (Submodule.Quotient.mk ⟨b • x ↑(γ * g), Submodule.smul_mem_smul hb (H.hx.memΓ _ hγg)⟩ :
        Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) =
        Submodule.Quotient.mk ⟨b • x g, Submodule.smul_mem_smul hb (H.hx.memΓ g hg)⟩ := by
      refine (Submodule.Quotient.eq _).2 ?_
      simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
      obtain ⟨e', he', hm⟩ := H.hx.mul γ γ.2 g g.2
      have h1 : x ↑(γ * g) - x g = ((e' + f + e' * f) * x g) := by
        rw [show ((γ * g : D.k.toSubgroup) : 𝔾 p) = γ * g from rfl, hm, hxf]; noncomm_ring
      have he'm : e' ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule := Submodule.smul_mono_left H.b_le he'
      have h2 : (e' + f + e' * f) * x g ∈ IsLocalRing.maximalIdeal R • 𝒜.toSubmodule :=
        mul_mem_smul_left (add_mem (add_mem he'm hf)
          (Submodule.smul_mono_left Ideal.mul_le_left (mul_mem_smul_smul he'm hf))) (H.hx.memΓ g hg)
      rw [← smul_sub, h1, mul_comm (IsLocalRing.maximalIdeal R) 𝔟, ← smul_smul_le]
      exact Submodule.smul_mem_smul hb h2
    rw [heq, AddMonoidHom.add_apply, k2, add_zero] at k1
    exact k1
  let Φ : IdealSmulOrder 𝒜 𝔟 →+ ZMod (p ^ a) := (y γ).comp (BA₀ 𝒜 𝔟 (IsLocalRing.maximalIdeal R)).mkQ.toAddMonoidHom
  let G : Submodule R (IdealSmulOrder 𝒜 𝔟) :=
    { carrier := {m | ∀ r : R, Φ (r • m) = 0}
      add_mem' := fun {a b} ha hb r => by simp only [Set.mem_setOf_eq] at ha hb ⊢; rw [smul_add, map_add, ha, hb, add_zero]
      zero_mem' := fun r => by simp
      smul_mem' := fun c m hm r => by simp only [Set.mem_setOf_eq] at hm ⊢; rw [smul_smul]; exact hm _ }
  have hle : IdealSmulOrder 𝒜 𝔟 ≤ G.map (IdealSmulOrder 𝒜 𝔟).subtype := by
    change 𝔟 • 𝒜.toSubmodule ≤ _
    conv_lhs => rw [← H.hx.span, Submodule.smul_sup]
    refine sup_le ((Submodule.smul_le).2 fun b hb m hm => ?_) fun m hm => ?_
    · induction hm using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨g₀, hg₀, rfl⟩ := ha
        refine ⟨⟨b • x g₀, Submodule.smul_mem_smul hb (H.hx.memΓ g₀ hg₀)⟩, fun r => ?_, rfl⟩
        have := gen ⟨g₀, H.Γ_le hg₀⟩ hg₀ (r * b) (𝔟.mul_mem_left r hb)
        simpa [Φ, smul_smul] using this
      | zero => simp
      | add a a' _ _ ha ha' => rw [smul_add]; exact add_mem ha ha'
      | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha
    · have hm' : m ∈ IdealSmulOrder 𝒜 𝔟 := Submodule.smul_mono le_rfl Submodule.smul_le_right hm
      refine ⟨⟨m, hm'⟩, fun r => ?_, rfl⟩
      have : (Submodule.Quotient.mk (r • ⟨m, hm'⟩ : IdealSmulOrder 𝒜 𝔟) : Kern 𝒜 𝔟 (IsLocalRing.maximalIdeal R)) = 0 := by
        refine (Submodule.Quotient.mk_eq_zero _).2 ?_
        simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_smul]
        rw [smul_smul_le, mul_comm] at hm
        exact Submodule.smul_mem _ r hm
      show y γ (Submodule.Quotient.mk (r • ⟨m, hm'⟩)) = 0
      rw [this, map_zero]
  refine AddMonoidHom.ext fun m => ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨m', hm', he⟩ := hle m.2
  obtain rfl : m' = m := Subtype.ext he
  simpa [Φ] using hm' 1

end ArtinAllFieldsProofs.OrderLiftingStep
