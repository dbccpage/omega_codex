import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MattuckTheorem.NumberFields.GaloisOrbits

namespace AbsoluteGrothendieck.CurvePlaceCharts
open Polynomial Filter Topology AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
variable {q : ℕ} [Fact q.Prime]

theorem exists_finiteIndex_subgroup_fixing_embedding {V : Type} [Field V] [NumberField V] (φ : V →+* Qb q) :
    ∃ H : Subgroup (Qb q ≃ₐ[ℚ_[q]] Qb q), H.FiniteIndex ∧ ∀ h ∈ H, ∀ v : V, h (φ v) = φ v := by
  let b := Module.finBasis ℚ V
  refine ⟨⨅ i : Fin (Module.finrank ℚ V), MulAction.stabilizer (Qb q ≃ₐ[ℚ_[q]] Qb q) (φ (b i)),
    Subgroup.finiteIndex_iInf fun i => finiteIndex_of_isOpen_galois_subgroup _ (stabilizer_isOpen_of_isIntegral _), fun g hg v => ?_⟩
  have : (g.toRingEquiv.toRingHom.comp φ).toRatAlgHom.toLinearMap = φ.toRatAlgHom.toLinearMap :=
    b.ext fun i => Subgroup.mem_iInf.1 hg i
  exact LinearMap.congr_fun this v

theorem exists_finiteIndex_restricting_to_open_subgroup {k : Type} [Field k] [NumberField k] (j : Kb k →+* Qb q) (Γ : Subgroup (AbsGaloisGroup₂ k))
    (hΓ : IsOpen (Γ : Set (AbsGaloisGroup₂ k))) : ∃ H : Subgroup (Qb q ≃ₐ[ℚ_[q]] Qb q), H.FiniteIndex ∧
      ∀ h ∈ H, ∃ γ ∈ Γ, ∀ c : Kb k, h (j c) = j (γ c) := by
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff k (Kb k) Γ).1 (hΓ.mem_nhds Γ.one_mem)
  have : NumberField E := NumberField.of_module_finite k E
  obtain ⟨H, h1, h2⟩ := exists_finiteIndex_subgroup_fixing_embedding (j.comp E.val.toRingHom)
  refine ⟨H, h1, fun h hh => ?_⟩
  have ha : Algebra.IsAlgebraic ℚ (Kb k) := Algebra.IsAlgebraic.trans ℚ k (Kb k)
  obtain ⟨g, -, hg⟩ := AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion.ext_aut (algebraMap (Qb q) ℂ_[q]) (AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion.dense _) h.toRingEquiv
    fun c => by rw [norm_algebraMap_padicAlgCl_padicComplex, norm_algebraMap_padicAlgCl_padicComplex]; exact norm_padicAlgCl_algEquiv h c
  obtain ⟨τ, hτ⟩ := AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion.res_aut ((algebraMap (Qb q) ℂ_[q]).comp j) ha g
  have h3 : ∀ c : Kb k, h (j c) = j (τ c) := fun c =>
    (algebraMap (Qb q) ℂ_[q]).injective ((hg (j c)).symm.trans (hτ c))
  have h4 : ∀ c ∈ E, τ c = c := fun c hc => j.injective ((h3 c).symm.trans (h2 h hh ⟨c, hc⟩))
  exact ⟨AlgEquiv.ofRingEquiv (f := τ) fun a => h4 _ (E.algebraMap_mem a),
    hs ((IntermediateField.mem_fixingSubgroup_iff _ _).2 h4), h3⟩

def decompositionSubgroupIn {k : Type} [Field k] (j : Kb k →+* Qb q) (Γ : Subgroup (AbsGaloisGroup₂ k)) : Subgroup Γ where
  carrier := {γ | Dec j (γ : AbsGaloisGroup₂ k)}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb c => (ha ((b : AbsGaloisGroup₂ k) c)).trans (hb c)
  inv_mem' := fun {a} ha c => by
    have := ha ((a : AbsGaloisGroup₂ k)⁻¹ c)
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
    exact this.symm

theorem mattuck_numberField_of_descentTheorem (hD : DescentTheorem) : AbsoluteGrothendieck.CurvePicardCorrespondences.Mat := by
  classical
  intro k _ _ q _ j l hl hlq Γ X ρ hM
  let i : Kb k →+* ℂ_[q] := (algebraMap (Qb q) ℂ_[q]).comp j
  have hi : ∀ c : Kb k, i c = algebraMap (Qb q) ℂ_[q] (j c) := fun _ => rfl
  letI : Algebra (Kb k) ℂ_[q] := i.toAlgebra
  obtain ⟨H, hH, hr⟩ := exists_finiteIndex_restricting_to_open_subgroup j Γ hM.1
  obtain ⟨U, u1, u2, S, u3⟩ := hD (Kb k) ℂ_[q] X (decompositionSubgroupIn j Γ) (fun δ : decompositionSubgroupIn j Γ => ((δ : Γ) : AbsGaloisGroup₂ k).toRingEquiv)
    (ρ.comp (decompositionSubgroupIn j Γ).subtype) l hl (norm_prime_padicComplex_eq_one_of_ne hl hlq) (fun δ => hM.2.1 δ)
    (fun δ => AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion.ext_aut i (AbsoluteGrothendieck.KummerClassesFrobenius.KummerCompletion.dense i) _ fun c => by
      rw [hi, hi, norm_algebraMap_padicAlgCl_padicComplex, norm_algebraMap_padicAlgCl_padicComplex]; exact δ.2 c)
    (fun f => (finite_orbit_of_model Γ X ρ hM f).subset (by rintro _ ⟨δ, rfl⟩; exact ⟨δ, rfl⟩))
    fun N 𝓤 c h1 hT => exists_tendsto_padicComplex_of_natDegree_minpoly_le (H.index * N) 𝓤 (fun n => j (c n)) h1 fun n => by
      obtain ⟨T, hN, h⟩ := hT n
      refine (natDegree_minpoly_le_index_mul_card H (j (c n)) (T.image j) fun g hg => ?_).trans
        (Nat.mul_le_mul_left _ (Finset.card_image_le.trans hN))
      obtain ⟨γ, hγ, e⟩ := hr g hg
      rw [e]
      exact Finset.mem_image_of_mem j (h ⟨⟨γ, hγ⟩, fun a => (congrArg norm (e a)).symm.trans (norm_padicAlgCl_algEquiv g _)⟩)
  exact ⟨U, fun x hx γ hγ => u1 x hx ⟨γ, hγ⟩, u2, S, fun x hx => u3 x fun δ => hx δ δ.2⟩

end AbsoluteGrothendieck.CurvePlaceCharts
