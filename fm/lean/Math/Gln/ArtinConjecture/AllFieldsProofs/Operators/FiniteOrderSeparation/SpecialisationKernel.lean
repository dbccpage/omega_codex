import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical TensorProduct
open Filter Topology Function IsLocalRing

namespace ArtinAllFieldsProofs.FlatBoundarySeparation
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.Iwasawa

variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G)
  {Λ Λ' : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]
  [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ']

theorem spec_inv (f : Λ →+* Λ') [IsLocalHom f] :
    E.spec f (Bdry.inv (E.I Λ) (E.T Λ)) = Bdry.inv (E.I Λ') (E.T Λ') := by
  have hT : E.spec f (algebraMap _ (E.𝔸 Λ) (E.T Λ)) = algebraMap _ (E.𝔸 Λ') (E.T Λ') := by
    rw [Edge.map_algebraMap, push_id]; simp [Edge.T]
  have h1 := congrArg (E.spec f) (Bdry.T_mul_inv (E.I Λ) (E.T Λ))
  rw [map_mul, map_one, hT] at h1
  calc E.spec f (Bdry.inv (E.I Λ) (E.T Λ))
      = E.spec f (Bdry.inv (E.I Λ) (E.T Λ)) * (algebraMap _ (E.𝔸 Λ') (E.T Λ') * Bdry.inv (E.I Λ') (E.T Λ')) := by
        rw [Bdry.T_mul_inv, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm (E.spec f _), h1, one_mul]

theorem mem_of_spec_eq_zero (P : Ideal Λ) [IsLocalRing (Λ ⧸ P)] [IsNoetherianRing (Λ ⧸ P)] [PComplete p (Λ ⧸ P)]
    [IsLocalHom (Ideal.Quotient.mk P)] {b : E.𝔸 Λ} (hb : E.spec (Ideal.Quotient.mk P) b = 0) :
    b ∈ P.map (algebraMap Λ (E.𝔸 Λ)) := by
  set π := Ideal.Quotient.mk P
  set Q := P.map (algebraMap Λ (E.𝔸 Λ))
  have hI : E.I (Λ ⧸ P) ≤ (E.I Λ).map (mapCoeff G π) := by
    refine E.I_le (Λ := Λ ⧸ P) (fun a ha => ?_) (fun d hd e => ?_)
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      have : a ∈ maximalIdeal Λ := fun hu => ha (hu.map π)
      rw [← mapCoeff_algebraMap]
      exact Ideal.mem_map_of_mem _ (E.algebraMap_mem_I this)
    · rw [show of (Λ ⧸ P) d - 1 = mapCoeff G π (of Λ d - 1) by simp]
      exact Ideal.mem_map_of_mem _ (E.of_sub_one_mem_I Λ hd e)
  have key : ∀ n : ℕ, b ∈ Q ⊔ E.𝕀 Λ ^ n := by
    intro n
    obtain ⟨a, m, ha⟩ := Bdry.approx b n
    have h1 := Bdry.map_mem_pow (F := E.spec π) (J := E.𝕀 (Λ ⧸ P)) (fun x hx => by
      rw [Edge.map_algebraMap]
      exact Ideal.mem_map_of_mem _ (E.isHom_id.I_le π hx)) ha
    rw [map_sub, map_mul, map_pow, hb, spec_inv, Edge.map_algebraMap, push_id, zero_sub, neg_mem_iff] at h1
    have h2 : mapCoeff G π a ∈ ((E.I Λ) ^ n).map (mapCoeff G π) := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono hI n (Bdry.term_mem_iff.1 h1)
    obtain ⟨c, hc, hca⟩ := (Ideal.mem_map_iff_of_surjective _ (mapCoeff_surjective Ideal.Quotient.mk_surjective)).1 h2
    have h3 : a - c ∈ P.map (algebraMap Λ (ArtinSoluble.Iwasawa Λ G)) := by
      have := ker_mapCoeff (G := G) π (Ideal.fg_of_isNoetherianRing _)
      rw [Ideal.mk_ker] at this
      rw [← this, RingHom.mem_ker, map_sub, hca, sub_self]
    have e : b = (b - algebraMap _ (E.𝔸 Λ) a * Bdry.inv (E.I Λ) (E.T Λ) ^ m) +
        algebraMap _ (E.𝔸 Λ) c * Bdry.inv (E.I Λ) (E.T Λ) ^ m +
        algebraMap _ (E.𝔸 Λ) (a - c) * Bdry.inv (E.I Λ) (E.T Λ) ^ m := by rw [map_sub]; ring
    rw [e]
    refine add_mem (add_mem (Ideal.mem_sup_right ha) (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Bdry.algebraMap_mem hc))))
      (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ?_))
    have := Ideal.mem_map_of_mem (algebraMap (ArtinSoluble.Iwasawa Λ G) (E.𝔸 Λ)) h3
    rwa [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at this
  have hJ : E.𝕀 Λ ≤ (⊥ : Ideal (E.𝔸 Λ)).jacobson := IsAdicComplete.le_jacobson_bot _
  have hK := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := E.𝔸 Λ ⧸ Q) (E.𝕀 Λ) hJ
  have hmem : (Ideal.Quotient.mk Q b : E.𝔸 Λ ⧸ Q) ∈ ⨅ i, (E.𝕀 Λ) ^ i • (⊤ : Submodule (E.𝔸 Λ) (E.𝔸 Λ ⧸ Q)) := by
    refine (Submodule.mem_iInf _).2 fun n => ?_
    obtain ⟨q, hq, i, hi, hqi⟩ := Submodule.mem_sup.1 (key n)
    rw [← hqi, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_add]
    have : Ideal.Quotient.mk Q i = i • (1 : E.𝔸 Λ ⧸ Q) := by simp [Algebra.smul_def]
    rw [this]; exact Submodule.smul_mem_smul hi trivial
  rw [hK] at hmem
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((Submodule.mem_bot _).1 hmem)

end ArtinAllFieldsProofs.FlatBoundarySeparation
