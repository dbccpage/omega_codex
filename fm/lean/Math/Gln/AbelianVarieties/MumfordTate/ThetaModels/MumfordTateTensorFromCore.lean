import Gln.AbelianVarieties.MumfordTate.ThetaModels.PointTateTensors
import Gln.AbelianVarieties.MumfordTate.ThetaModels.SpecialPointGaloisLaw
import Gln.AbelianVarieties.MumfordTate.ThetaModels.SpecialPointInertia
import Gln.AbelianVarieties.MumfordTate.ThetaModels.MumfordTateStatement
import Gln.AbelianVarieties.MumfordTate.TateForms.Motives.TateHodgeTensors.TateIffHodge
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.ComplexMultiplication.TateIffHodge
import Gln.AbelianVarieties.MumfordTate.ThetaModels.SpecialPointHodgeTensors
import Gln.AbelianVarieties.MumfordTate.ThetaModels.PeriodLatticeSpan
import Gln.AbelianVarieties.MumfordTate.ThetaModels.TorsionConjugationLaw

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

theorem special_pt {J : Type} [Fintype J] [DecidableEq J] (hg : 0 < g) {k : Mat ℝ (g + g)}
    (hk : IsSymplecticMatrix k) (h : Special k) : ∃ (P : Pt g) (p : ℕ), P.k = k ∧ p.Prime ∧
      ∀ (j : ℕ) (w : Ten ℤ J (g + g)), TateAt P.X p j w ↔ IsHodgeTensor (FrameComplexStructure₅ k) j w :=
  special_pt' hg hk h

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
  AlgebraicGeometry Bridge in
theorem mumfordTateTensor (core : CoreStatement) : MumfordTateTensor := by
  intro K _ e A g hg U s u hu b
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · refine ⟨fun z => existsUnique_hodgeMatrix (Subsingleton.elim _ _) z, fun k l _ => ?_⟩
    have fx : ∀ {S : Type} [CommRing S] (R : Mat S 0) (c : S) (w : Ten S (Fin (2 * k)) 0),
        FormFixed R c w := fun R c w j => by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Fintype.sum_subsingleton _ j, pow_zero, one_mul,
          Finset.prod_eq_one fun s _ => s.elim0, mul_one]
      · exact (j ⟨0, by omega⟩).elim0
    have h1 : HodgeForms (fun i => (b i : Fin 0 → ℂ)) k = Set.univ :=
      Set.eq_univ_of_forall fun w z h _ => fx _ _ _
    have h2 : padicSpan (⊤ : Submodule ℚ ((Fin (2 * k) → Fin (0 + 0)) → ℚ)) l = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_padicSpan, finrank_top, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card]
    rw [h1, Submodule.span_univ, h2]
    exact Set.Subset.antisymm (fun w _ => ⟨⊥, inferInstance, fun _ _ _ _ _ => fx _ _ _⟩)
      fun _ _ => trivial
  subst hg
  obtain ⟨Ω, j, t⟩ := exists_isUniformization A e rfl
  obtain ⟨κ, hκ, rfl⟩ := Sieg.exists_frame t.sg
  obtain ⟨U₀, t₀, u₀, N, hu₀, N0, hj⟩ := t.exp
  obtain ⟨k₁, d, d0, k₂⟩ := t.ker
  have H := holomorphic_of_isExp hu₀
  have mem := hu.mem
  rw [map_zero, ← map_zero u₀] at mem
  obtain ⟨M, hM⟩ : DifferentiableAt ℂ (fun z i => sectionValue (u₀ z).toSchemeHom U (s i)) 0 :=
    differentiableAt_pi.2 fun i => (H.hol U (s i) mem).2
  have fac := (isExp_lattice_conjugate_factor hu).2.2 _ u₀ M H hM
  obtain ⟨P, hP⟩ := t.sg.exists_continuousLinearEquiv_periodMap
  let L₀ := (M.toLinearMap.restrictScalars ℝ) ∘ₗ (N.mulVecLin.restrictScalars ℝ) ∘ₗ
    P.toLinearEquiv.toLinearMap ∘ₗ (spL _).toLinearMap
  have hL : ∀ x, u (L₀ x) = j (sp x) := fun x => by
    rw [hj, fac, ← hP]; rfl
  have h₁ : ∀ x, u (L₀ x) = 0 → ∀ a, ∃ m : ℤ, x a = m := fun x hx =>
    split_mem_realLattice_iff.1 (k₁ ((hL x).symm.trans hx))
  have inj : Function.Injective L₀ := (injective_iff_map_eq_zero _).2 fun x hx => by
    ext a
    by_contra n
    obtain ⟨m, hm⟩ := h₁ ((1 / (2 * x a)) • x) (by rw [map_smul, hx, smul_zero, map_zero]) a
    have n' : x a ≠ 0 := n
    have : (2 * m : ℤ) = 1 := by
      rw [Pi.smul_apply, smul_eq_mul] at hm
      field_simp at hm
      exact_mod_cast hm.symm
    omega
  let L := L₀.linearEquivOfInjective inj (by
    rw [← P.toLinearEquiv.finrank_eq, (spL _).finrank_eq])
  have Lx : ∀ x, L x = M (N *ᵥ (NormalizedPeriodMatrix (per (cx κ)) *ᵥ rc x)) := fun x => by
    rw [periodMatrix_eq_blockPeriodMatrix, periodMatrix_mulVec_ofReal_eq_periodPoint, ← hP]; rfl
  have hξ : ∀ x, L (FrameComplexStructure₅ κ *ᵥ x) = I • L x := fun x => by
    have : rc (FrameComplexStructure₅ κ *ᵥ x) = cx (FrameComplexStructure₅ κ) *ᵥ rc x := by
      ext i; simp [rc, cx, mulVec, dotProduct]
    rw [Lx, Lx, this, mulVec_mulVec _ (NormalizedPeriodMatrix _), periodMatrix_mul_complexStructure hκ, smul_mulVec, mulVec_smul, map_smul]
  refine ⟨fun z => existsUnique_hodgeMatrix (span_kernel_basis_eq_top u b L h₁) z, fun k l hl => ?_⟩
  obtain ⟨F, nf, ⟨Θ⟩⟩ := exists_klein t
  simp only [← hL] at Θ
  obtain ⟨W, hW⟩ := tateForms_rational core u hu.surj b L h₁ _ Θ k
  obtain ⟨Q, rfl, hQ⟩ := exists_pt g0 hκ (conjugation_torsionPoint_eq_mulVec t)
  have := Q.fin
  have hH : HodgeForms (fun i => (b i : Fin (varietyDimension A) → ℂ)) k = W := Set.ext fun w => by
    rw [SetLike.mem_coe, ← mem_of_mem_padicSpan l, ← SetLike.mem_coe, hW]
    refine mem_hodgeForms_iff_of_tate_iff_hodge u hu.surj b L h₁ _ Q.X (fun γ n n0 => ?_) hξ
      (tate_iff_isHodgeTensor (facts _) g0 (fun R => R.isTate core g0 k) (fun a ha hs => ?_) Q hl.out) w
    · obtain ⟨V, ⟨h, hV⟩, hV'⟩ := hQ γ n n0
      refine ⟨V, ⟨h, fun m => ?_⟩, hV'⟩
      have e4 : ∀ m : Fin (varietyDimension A + varietyDimension A) → ℤ,
          (fun a => ((((4 : ℤ) • m) a : ℤ) : ℝ) / (4 * n : ℕ)) = fun a => (m a : ℝ) / n :=
        fun m => funext fun a => by
          simp only [Pi.smul_apply, smul_eq_mul]
          push_cast
          exact mul_div_mul_left _ _ (by norm_num)
      have := hV ((4 : ℤ) • m)
      rw [mulVec_smul, e4, e4, ← hL, ← hL] at this
      exact this
    · obtain ⟨R, p, r1, r2, r3⟩ := special_pt (J := Fin (2 * k)) g0 ha hs
      exact ⟨R, p, r1, r2, r3 k⟩
  rw [hH, Submodule.span_eq, hW]

end MumfordTateTateForms
