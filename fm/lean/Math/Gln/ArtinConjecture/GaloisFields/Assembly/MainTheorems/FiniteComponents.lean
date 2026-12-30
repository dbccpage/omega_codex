import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.LocalComponents
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.SatakeParametersOfVectors
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.FinitePlaceComponents

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem sat_smul {u : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.Sat u φ a) (c : ℂ) :
    RamanujanSelberg.Sat u (c • φ) a := by
  refine ⟨h.1, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [Pi.smul_apply, h.2.1 k hk g]
  · have e : RamanujanSelberg.hecke u (RamanujanSelberg.blockScalarDiagonal i ϖ) (c • φ) g = c * RamanujanSelberg.hecke u (RamanujanSelberg.blockScalarDiagonal i ϖ) φ g := by
      simp only [RamanujanSelberg.hecke, Pi.smul_apply, smul_eq_mul]
      rw [mul_finsum]
      refine finsum_congr fun q => ?_
      classical
      rw [finsum_eq_if, finsum_eq_if]
      split_ifs <;> simp
    rw [e, h.2.2 ϖ hϖ i hi g, Pi.smul_apply, smul_eq_mul]
    ring

theorem loc_zero {φ : RamanujanSelberg.G F 0 → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (v : RamanujanSelberg.Pl F) :
    ∃ σ, ArtinGalois.Aut.Loc v φ σ := by
  have h1 : ∀ (x : RamanujanSelberg.G F 0) y, x = y := fun x y => Units.ext (Subsingleton.elim _ _)
  let ρ : Representation ℂ ((LocalCorrespondence.lf v).G 0) ℂ := 1
  have hirr : ρ.IsIrreducible := by
    have : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun e => by
      have := congrArg Subrepresentation.toSubmodule e
      exact bot_ne_top (α := Submodule ℂ ℂ) this⟩
    refine ⟨fun S => ?_⟩
    rcases Ideal.eq_bot_or_top (I := S.toSubmodule) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)
  refine ⟨⟨ℂ, ρ, fun a => by simp [ρ], hirr⟩, hs, LinearMap.toSpanSingleton ℂ _ φ,
    fun e => hc.ne (by simpa using LinearMap.congr_fun e (1 : ℂ)), fun g y x => ?_, fun y hy => ?_⟩
  · rw [h1 (x * RamanujanSelberg.finitePlaceEmbedding v g) x]
    simp [ρ]
  · replace hy : y • φ ≠ 0 := by simpa using hy
    show RamanujanSelberg.IsCuspForm (y • φ) ∧ _
    refine ⟨⟨hc.cont.const_smul y, fun γ g => by simp [hc.inv γ g], fun z => ⟨1, fun g => by rw [h1 (_ * g) g, one_mul]⟩,
      ?_, fun i hi hn => absurd hn (Nat.not_lt_zero i), hy⟩, Eventually.of_forall fun u a ha => sat_smul ha y⟩
    obtain ⟨C, hC⟩ := hc.bdd
    exact ⟨‖y‖ * C, fun g => by
      rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC g) (norm_nonneg y)⟩

theorem locEx (hX : ArtinGalois.TopN2.X2) (hV : ArtinGaloisProofs.FormLocalComponentsFinite.VecSat) : ArtinGalois.TopN.LocExists := by
  intro F _ _ n φ v hc hs
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact loc_zero hc hs v
  obtain ⟨hL, hck, -, hwd⟩ := hX
  let f : RamanujanSelberg.Form F := ⟨n, hn, φ, hc⟩
  obtain ⟨π, hπc, hπu, hsat⟩ := (hck.2.1 F).2 f
  have hπ : ArtinGalois.Par.RepOf f π := ⟨hπc, hπu, hs.mono fun u ⟨a, ha⟩ => ⟨a, ha, hsat u a ha⟩⟩
  obtain ⟨a, ε, r, hr⟩ := hL.2.2.1
  obtain ⟨ψ, hψ⟩ := (hwd a ε r hr F n π hπc).2.1
  obtain ⟨σ, hσ, -⟩ := hψ.1 v
  exact ⟨σ, ArtinGaloisProofs.FormLocalComponentsFinite.loc_of_rep hck.2.1 hV f hs π hπ v σ hσ⟩

end ArtinGaloisProofs.FinitePlaceComponents
