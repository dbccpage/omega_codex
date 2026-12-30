import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.InducedMapConjugacy
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.OpenSubgroupCusps.Induction
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def doubleUniversalProperty {F D : Type} [Group F] [Group D] [TopologicalSpace F] [TopologicalSpace D] {n : ℕ} (x : Fin n → F) (i i' : F →* D) (t : Fin n → D)
    (c0 : Fin n) : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P], AbsoluteGrothendieck.SecondMomentDistributions.ProP p P → ∀ (u u' : F →* P) (τ : Fin n → P),
    Continuous u → Continuous u' → τ c0 = 1 → (∀ c, u (x c) = τ c * u' (x c) * (τ c)⁻¹) →
    ∃! h : D →* P, Continuous h ∧ (∀ z, h (i z) = u z) ∧ (∀ z, h (i' z) = u' z) ∧ ∀ c, h (t c) = τ c

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]

theorem exists_glued_hom_of_double {n : ℕ} {x : Fin n → F} {i i' : F →* D} {t : Fin n → D} {c0 : Fin n}
    (hUP : doubleUniversalProperty p x i i' t c0) (hi : Continuous i) (hi' : Continuous i') (ht0 : t c0 = 1)
    (hit : ∀ c, i (x c) = t c * i' (x c) * (t c)⁻¹) (hPD : AbsoluteGrothendieck.SecondMomentDistributions.ProP p D)
    {W : Subgroup D} (hWo : IsOpen (W : Set D)) {U : Subgroup F}
    {r : D →* F} (hr : Continuous r) (hri : ∀ f, r (i f) = f) (hWr : ∀ w ∈ W, r w ∈ U)
    {k : ℕ} {Θ : U →* heisenbergZModPow₂ p k} (hΘ : IsLocallyConstant Θ)
    (hΘc : ∀ c (f : F) (m : ℤ) (h : f⁻¹ * x c ^ m * f ∈ U), Θ ⟨_, h⟩ = 1)
    {l : D → ℤ_[p]} (hl : IsHom p W l) (hΘb : ∀ u : U, (Θ u).b = PadicInt.toZModPow k (l (i u)))
    (hlc : ∀ c (f : F) (m : ℤ), f⁻¹ * x c ^ m * f ∈ U →
      PadicInt.toZModPow k (l (i (f⁻¹ * x c ^ m * f))) = 0) :
    ∃ h0 : D →* monomialPermSubgroup D (D ⧸ W) (heisenbergZModPow₂ p k), Continuous h0 ∧
      (∀ f, h0 (i f) = splicedMonomialHom i W (retractionPullbackHom r hWr Θ) (heisenbergMiddleHom p hl k) f) ∧
      (monomialPermMap (heisenbergZModPowSnd p k)).comp h0 =
        inducedMonomialHom W (imageCosetSection i W) (imageCosetSection_coe i W) ((heisenbergZModPowSnd p k).comp (heisenbergMiddleHom p hl k)) := by
  classical
  have : Finite (D ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  set σ := imageCosetSection i W
  have hσs : ∀ q, ((σ q : D) : D ⧸ W) = q := imageCosetSection_coe i W
  set ψ := retractionPullbackHom r hWr Θ
  set η := heisenbergMiddleHom p hl k
  have hψ : IsLocallyConstant ψ := isLocallyConstant_retractionPullbackHom hr hWr hΘ
  have hη : IsLocallyConstant η := isLocallyConstant_heisenbergMiddleHom p hl k
  have hir : ∀ w : D, w ∈ Set.range i → i (r w) = w := by rintro _ ⟨f, rfl⟩; rw [hri]
  have hψηb : ∀ w : W, (w : D) ∈ Set.range i → heisenbergZModPowSnd p k (ψ w) = heisenbergZModPowSnd p k (η w) := by
    intro w hw
    show Multiplicative.ofAdd (Θ ⟨r w, _⟩).b = Multiplicative.ofAdd (PadicInt.toZModPow k (l w))
    rw [hΘb]; congr 3; exact hir _ hw
  have hk : ∀ c, ∀ q0 ∈ imageCosets i W, ∀ (m : ℤ) (h : (σ q0)⁻¹ * (i (x c)) ^ m * σ q0 ∈ W),
      ψ ⟨_, h⟩ = 1 ∧ η ⟨_, h⟩ = 1 := by
    intro c q0 hq0 m h
    obtain ⟨f0, hf0⟩ := sig_O i W hq0
    replace hf0 : σ q0 = i f0 := hf0
    have e1 : (σ q0)⁻¹ * (i (x c)) ^ m * σ q0 = i (f0⁻¹ * x c ^ m * f0) := by
      rw [hf0, map_mul, map_mul, map_inv, map_zpow]
    have hU : f0⁻¹ * x c ^ m * f0 ∈ U := by
      have := hWr _ h; rwa [e1, hri] at this
    refine ⟨?_, ?_⟩
    · show Θ ⟨r _, _⟩ = 1
      rw [← hΘc c f0 m hU]; congr 1; apply Subtype.ext
      show r ((σ q0)⁻¹ * i (x c) ^ m * σ q0) = f0⁻¹ * x c ^ m * f0
      rw [e1, hri]
    · show (⟨0, PadicInt.toZModPow k (l _), 0⟩ : heisenbergZModPow₂ p k) = 1
      have := hlc c f0 m hU
      rw [← e1] at this
      rw [this]; rfl
  choose β hβ1 hβ2 hβ using fun c => splicedMonomialHom_eq_conj_inducedMonomialHom i W ψ η (x c) (hk c)
  set E := inducedMonomialHom W σ hσs η
  obtain ⟨B, hB⟩ : ∃ B : Fin n → monomialPermSubgroup D (D ⧸ W) (heisenbergZModPow₂ p k), ∀ c, B c = monomialPermMk 1 (β c) :=
    ⟨_, fun _ => rfl⟩
  have hBb : ∀ c, monomialPermMap (heisenbergZModPowSnd p k) (B c) = 1 := by
    intro c
    rw [hB, monomialPermMap_mk, ← monomialPermMk_one]
    apply monomialPermMk_ext (fun q => rfl) (fun q => ?_)
    by_cases hq : q ∈ imageCosets i W
    · obtain ⟨w, hw, hwr⟩ := hβ2 c q hq
      rw [hw, map_mul, map_inv, hψηb w hwr, mul_inv_cancel]
    · rw [hβ1 c q hq, map_one]
  have hTP : AbsoluteGrothendieck.SecondMomentDistributions.ProP p (monomialPermSubgroup D (D ⧸ W) (heisenbergZModPow₂ p k)) :=
    finite_isPGroup_proP p (monomialPermSubgroup_pgroup p (Hs_pgroup p k) (exists_pow_prime_pow_smul_quotient_eq p hPD W hWo))
  have hMP : AbsoluteGrothendieck.SecondMomentDistributions.ProP p (monomialPermSubgroup D (D ⧸ W) (Multiplicative (ZMod (p ^ k)))) :=
    finite_isPGroup_proP p (monomialPermSubgroup_pgroup p (isPGroup_multiplicative_zmod_pow₃ p k) (exists_pow_prime_pow_smul_quotient_eq p hPD W hWo))
  have hEc : Continuous E := inducedMonomialHom_cont W σ hσs hWo η hη
  obtain ⟨h0, ⟨hc0, h0i, h0i', h0t⟩, -⟩ := hUP (monomialPermSubgroup D (D ⧸ W) (heisenbergZModPow₂ p k)) hTP (splicedMonomialHom i W ψ η)
    ((MulAut.conj (B c0)).toMonoidHom.comp (E.comp i')) (fun c => B c * E (t c) * (B c0)⁻¹)
    (continuous_splicedMonomialHom i W hi hWo ψ η hψ hη)
    (by rw [MonoidHom.coe_comp]; exact continuous_of_discreteTopology.comp (hEc.comp hi'))
    (by show B c0 * E (t c0) * (B c0)⁻¹ = 1; rw [ht0, map_one, mul_one, mul_inv_cancel]) (fun c => by
      rw [hβ c, ← hB c]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hit c,
        map_mul, map_inv]
      group)
  set Eb := inducedMonomialHom W σ hσs ((heisenbergZModPowSnd p k).comp η)
  have hEb : ∀ d, monomialPermMap (heisenbergZModPowSnd p k) (E d) = Eb d := fun d => by
    rw [inducedMonomialHom_eq_monomialPermMk, inducedMonomialHom_eq_monomialPermMk, monomialPermMap_mk]; rfl
  have hEbc : Continuous Eb := inducedMonomialHom_cont W σ hσs hWo _ (by rw [MonoidHom.coe_comp]; exact hη.comp _)
  obtain ⟨h1, -, huq⟩ := hUP (monomialPermSubgroup D (D ⧸ W) (Multiplicative (ZMod (p ^ k)))) hMP (Eb.comp i) (Eb.comp i') (fun c => Eb (t c)) (hEbc.comp hi)
    (hEbc.comp hi') (by show Eb (t c0) = 1; rw [ht0, map_one]) (fun c => by simp [hit c])
  refine ⟨h0, hc0, h0i, ?_⟩
  have hpi : Continuous ((monomialPermMap (heisenbergZModPowSnd p k)).comp h0) := by
    rw [MonoidHom.coe_comp]; exact continuous_of_discreteTopology.comp hc0
  rw [huq _ ⟨hpi, fun f => ?_, fun f => ?_, fun c => ?_⟩, huq Eb ⟨hEbc, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩]
  · simp only [MonoidHom.comp_apply]
    rw [h0i, splicedMonomialHom_apply, monomialPermMap_mk, inducedMonomialHom_eq_monomialPermMk]
    apply monomialPermMk_ext (fun q => rfl) (fun q => ?_)
    unfold splicedCocycle
    split_ifs with hq
    · obtain ⟨f', hf'⟩ := sig_O i W ((smul_mem_imageCosets_iff i W f q).mpr hq)
      obtain ⟨fq, hfq⟩ := sig_O i W hq
      replace hf' : σ (i f • q) = i f' := hf'
      replace hfq : σ q = i fq := hfq
      show heisenbergZModPowSnd p k (ψ ⟨(σ (i f • q))⁻¹ * i f * σ q, inducedActionCocycle_mem W σ hσs (i f) q⟩) =
        heisenbergZModPowSnd p k (η ⟨(σ (i f • q))⁻¹ * i f * σ q, inducedActionCocycle_mem W σ hσs (i f) q⟩)
      refine hψηb _ ⟨f'⁻¹ * f * fq, ?_⟩
      show i (f'⁻¹ * f * fq) = (σ (i f • q))⁻¹ * i f * σ q
      rw [hf', hfq, map_mul, map_mul, map_inv]
    · rfl
  · simp only [MonoidHom.comp_apply, h0i', MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      map_inv, hBb, hEb, one_mul, inv_one, mul_one]
  · simp only [MonoidHom.comp_apply, h0t, map_mul, map_inv, hBb, hEb, one_mul, inv_one, mul_one]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
