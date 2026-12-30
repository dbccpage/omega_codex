import Gln.ArtinConjecture.GaloisFields.PadicGroups.SupercuspidalTestFunctions.PairingKirillovForms
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFixedPlace
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QS G}
  {x : LocalCorrespondence.LF} {m n : ℕ}

theorem cs_conj {f : x.G m → ℂ} (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) f) : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun g => conj (f g) :=
  ⟨Complex.continuous_conj.comp h.1, h.2.subset fun _ ⟨k, a, b⟩ => ⟨k, a, fun e => b (by simp [e])⟩⟩

theorem cs_add {f g : x.G m → ℂ} (h : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) f) (h' : LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) g) :
    LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun a => f a + g a :=
  ⟨h.1.add h'.1, (h.2.union h'.2).subset fun μ ⟨k, a, b⟩ => by
    by_contra e
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_and, not_not] at e
    exact b (by beta_reduce; rw [e.1 k a, e.2 k a, add_zero])⟩

theorem unipotentQuotientIntegral_linear_combination {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → x.G m → ℂ)
    (h : ∀ i, LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) (f i)) :
    LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) (fun g => ∑ i ∈ s, c i * f i g) ∧
      AutomorphicRepresentationsGL.intN (v := x.v) (fun g => ∑ i ∈ s, c i * f i g) = ∑ i ∈ s, c i * AutomorphicRepresentationsGL.intN (v := x.v) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨by simpa using continuous_const, by simp⟩, by simp [AutomorphicRepresentationsGL.intN]⟩
  | insert a s ha ih =>
    have hm : ∀ r : ℂ, LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) fun g => r * f a g := fun r =>
      ⟨continuous_const.mul (h a).1, (h a).2.subset fun _ ⟨k, p, q⟩ => ⟨k, p, right_ne_zero_of_mul q⟩⟩
    simp only [Finset.sum_insert ha]
    refine ⟨cs_add (hm _) ih.1, ?_⟩
    rw [← ih.2, ← intN_mul]
    have e := LocalHarmonicAnalysis.Ja.integralModUnipotent_sub ih.1 (hm (-c a))
    have e' : (fun g => (∑ i ∈ s, c i * f i g) - -c a * f a g) = fun g => c a * f a g + ∑ i ∈ s, c i * f i g :=
      funext fun g => by ring
    rw [e'] at e
    rw [e, intN_mul, intN_mul]
    ring

theorem swap' {H : x.G n → ℂ} (hl : IsLocallyConstant H) (hH : HasCompactSupport H) {A : x.G m → ℂ}
    (hA : Continuous A) (φ : x.G n → x.G m → ℂ) (hφ : IsLocallyConstant φ)
    (hc : ∀ g, LocalHarmonicAnalysis.Ja.HasCompactSupportModN (v := x.v) (φ g)) :
    ∫ g, H g * AutomorphicRepresentationsGL.intN (v := x.v) (fun h => A h * φ g h) ∂hG x n =
      AutomorphicRepresentationsGL.intN (v := x.v) fun h => A h * ∫ g, H g * φ g h ∂hG x n := by
  obtain ⟨s, r, c, e⟩ := fsum hH φ hl hφ
  rw [e fun η => AutomorphicRepresentationsGL.intN (v := x.v) fun h => A h * η h,
    ← (unipotentQuotientIntegral_linear_combination s c (fun i h => A h * φ (r i) h) fun i =>
      ⟨hA.mul (hc (r i)).1, (hc (r i)).2.subset fun _ ⟨k, p, q⟩ => ⟨k, p, right_ne_zero_of_mul q⟩⟩).2]
  refine congrArg AutomorphicRepresentationsGL.intN (funext fun h => ?_)
  rw [e fun η => η h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem isLocallyConstant_conj_whittaker_dG_mul {σ : LocalCorrespondence.Irr x (m + 1)} {ψ : AddChar x.K Circle} {W : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) :
    IsLocallyConstant fun g : x.G (m + 1) => fun h : x.G m => conj (W (dG h * g)) := by
  obtain ⟨V, hV, e⟩ := whittaker_right_invariant_nhds_one hW
  refine lc_right hV fun g a ha => funext fun h => ?_
  rw [← mul_assoc, e _ a ha]

variable {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)} {W₁ W₂ u₁ u₂ : Q.x.G (m + 1) → ℂ}

theorem split₁ (hS : SupercuspidalWhittakerMirabolicSupport) (hsc : σ₁.SC) {κ : ℂ}
    (hκ : ∀ W W' : Q.x.G (m + 1) → ℂ, Q.per W W' = κ * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W (dG h) * W' (dG h))
    {H : Q.x.G (m + 1) → ℂ} (hl : IsLocallyConstant H) (hH : HasCompactSupport H)
    (h1 : u₁ ∈ σ₁.Wh Q.D.ψ) (h2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹) {a : ℂ}
    (ha : ∀ h : Q.x.G m, ∫ g, H g * conj (u₂ (dG h * g)) ∂hG Q.x (m + 1) = a * W₁ (dG h)) :
    ∫ g, H g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val) ∂hG Q.x (m + 1) =
      conj κ * a * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W₁ (dG h) * conj (u₁ (dG h)) := by
  have eI : ∀ g, conj (Q.per u₁ (fun a => u₂ (a * g))) = conj κ *
      AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => conj (u₁ (dG h)) * conj (u₂ (dG h * g)) := fun g => by
    rw [hκ, map_mul, conj_unipotentQuotientIntegral]; simp only [map_mul]
  simp only [phi_val, eI, mul_left_comm _ (conj κ), integral_const_mul]
  rw [mul_assoc (conj κ)]
  refine congrArg (conj κ * ·) ((swap hl hH (cs_conj (sc_cs hS Q.D.cont Q.D.ne hsc h1))
    (fun g h => conj (u₂ (dG h * g))) (isLocallyConstant_conj_whittaker_dG_mul h2)
    fun g => Complex.continuous_conj.comp ((isLocallyConstant_of_mem_whittakerModel h2).continuous.comp (continuous_blockEmbedding₃.mul continuous_const))).trans ?_)
  rw [← intN_mul a]
  refine congrArg AutomorphicRepresentationsGL.intN (funext fun h => ?_)
  beta_reduce
  rw [ha]; ring

theorem split₂ (hS : SupercuspidalWhittakerMirabolicSupport) (hsc : σ₁.SC) (hD : Q.Dist σ₁ σ₂) {κ : ℂ}
    (hκ : ∀ W W' : Q.x.G (m + 1) → ℂ, Q.per W W' = κ * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W (dG h) * W' (dG h))
    {c : ℂ} (hc : ∀ F : Q.x.G (m + 1) → ℂ, ∫ g, F g⁻¹ ∂hG Q.x (m + 1) = c * ∫ g, F g ∂hG Q.x (m + 1))
    {H : Q.x.G (m + 1) → ℂ} (hl : IsLocallyConstant H) (hH : HasCompactSupport H)
    (h1 : u₁ ∈ σ₁.Wh Q.D.ψ) (h2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹) {a : ℂ}
    (ha : ∀ h : Q.x.G m, ∫ g, H g⁻¹ * conj (u₁ (dG h * g)) ∂hG Q.x (m + 1) = a * W₂ (dG h)) :
    ∫ g, H g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val) ∂hG Q.x (m + 1) =
      c * conj κ * a * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W₂ (dG h) * conj (u₂ (dG h)) := by
  have e := hc fun g => H g⁻¹ * conj (Q.per (fun a => u₁ (a * g)) u₂)
  simp only [inv_inv] at e
  simp only [phi_val, per_move hD h1 h2]
  rw [e, mul_assoc c, mul_assoc c]
  refine congrArg (c * ·) ?_
  have eI : ∀ g, conj (Q.per (fun a => u₁ (a * g)) u₂) = conj κ *
      AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => conj (u₂ (dG h)) * conj (u₁ (dG h * g)) := fun g => by
    rw [hκ, map_mul, conj_unipotentQuotientIntegral]; simp only [map_mul, mul_comm]
  simp only [eI, mul_left_comm _ (conj κ), integral_const_mul]
  rw [mul_assoc (conj κ)]
  refine congrArg (conj κ * ·) ((swap' (H := fun g => H g⁻¹) (hl.comp_continuous continuous_inv)
    (hH.comp_homeomorph (Homeomorph.inv (Q.x.G (m + 1)))) (A := fun h : Q.x.G m => conj (u₂ (dG h)))
    (Complex.continuous_conj.comp ((isLocallyConstant_of_mem_whittakerModel h2).continuous.comp continuous_blockEmbedding₃))
    (fun g h => conj (u₁ (dG h * g))) (isLocallyConstant_conj_whittaker_dG_mul h1)
    fun g => cs_conj (sc_cs hS Q.D.cont Q.D.ne hsc (rightTranslate_mem_whittakerModel₃ h1 g))).trans ?_)
  rw [← intN_mul a]
  refine congrArg AutomorphicRepresentationsGL.intN (funext fun h => ?_)
  beta_reduce
  rw [ha]; ring

theorem dl_conj {ψ : AddChar x.K Circle} {J : Subgroup (x.G (m + 1))} {σ σ' : LocalCorrespondence.Irr x (m + 1)}
    {W W' : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) (hW' : W' ∈ σ'.Wh ψ⁻¹) (d : Dl ψ J W) (d' : Dl ψ⁻¹ J W')
    (h : x.G m) : W' (dG h) = conj (W (dG h)) := by
  have key : ∀ u, UniT u → u⁻¹ * dG h ∈ J → W' (dG h) = conj (W (dG h)) := fun u hu hj => by
    have ue : ∀ u : x.G (m + 1), UniT u → eA (m + 1) _ ᵥ* u.val = eA (m + 1) _ := fun u hu => by
      funext j
      induction j using Fin.lastCases with
      | last => simp [eA, vecMul, dotProduct, Fin.sum_univ_castSucc, (Fin.is_lt _).ne, hu _ _ le_rfl]
      | cast i => simp [eA, vecMul, dotProduct, Fin.sum_univ_castSucc, (Fin.is_lt _).ne,
          hu (Fin.last m) i.castSucc (Fin.le_last _), (Fin.castSucc_lt_last i).ne']
    have he : eA (m + 1) _ ᵥ* (u⁻¹ * dG h).val = eA (m + 1) _ := by
      rw [Units.val_mul, ← vecMul_vecMul, ue _ hu.inv, eA_vecMul_dG_eq_self]
    rw [← mul_inv_cancel_left u (dG h), whittaker_unitriangular_mul₂ hW hu, whittaker_unitriangular_mul₂ hW' hu, (d _ he).1 hj, (d' _ he).1 hj, mul_one, mul_one,
      AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  by_cases a : W (dG h) = 0
  · by_cases b : W' (dG h) = 0
    · rw [a, b, map_zero]
    · obtain ⟨u, hu, hj⟩ := (d' _ (eA_vecMul_dG_eq_self h)).2 b
      exact key u hu hj
  · obtain ⟨u, hu, hj⟩ := (d _ (eA_vecMul_dG_eq_self h)).2 a
    exact key u hu hj

end ArtinGaloisProofs.SupercuspidalFixedPlace
