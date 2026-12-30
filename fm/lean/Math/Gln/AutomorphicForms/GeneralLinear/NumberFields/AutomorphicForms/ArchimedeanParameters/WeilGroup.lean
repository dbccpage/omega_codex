import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.DeterminantTwist

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Twisted.Weil
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂ IsUnramifiedCharacterData)

theorem val_e (ζ : ℂ) : (eW ζ).1.1 = (exp ζ : ℂ) := rfl

theorem outer_iff (w : RealWeilGroup) : Outer w ↔ w.1.1.re = 0 ∧ w.1.1.imI = 0 := by
  have : ((‖w.1.1‖ : ℝ) : ℂ) ≠ 0 := by simp
  simp [Outer, QuaternionForms.WeilReal.phase, Complex.ext_iff]

theorem inner (w : RealWeilGroup) : ¬ Outer w ↔ ∃ ζ, w = eW ζ := by
  rw [outer_iff]
  constructor
  · intro h
    have h2 := w.2.resolve_right h
    have : (⟨w.1.1.re, w.1.1.imI⟩ : ℂ) ≠ 0 := by simpa [Complex.ext_iff] using h
    refine ⟨log ⟨w.1.1.re, w.1.1.imI⟩, Subtype.ext (Units.ext ?_)⟩
    rw [val_e, exp_log this]
    ext <;> simp [h2.1, h2.2]
  · rintro ⟨ζ, rfl⟩ h
    exact exp_ne_zero ζ (Complex.ext h.1 h.2)

theorem outer (w : RealWeilGroup) (ζ : ℂ) (h : Outer w) :
    Outer (w * eW ζ) ∧ w⁻¹ * eW ζ * w = eW (conj ζ) ∧ (w * eW ζ) ^ 2 = eW (QuaternionForms.WeilReal.pos w + 2 * ζ.re + Real.pi * I) := by
  rw [outer_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, Subtype.ext (Units.ext ?_)⟩
  · change (w.1.1 * (exp ζ : ℂ)).re = 0 ∧ (w.1.1 * (exp ζ : ℂ)).imI = 0
    simp [h1, h2]
  · rw [mul_assoc, inv_mul_eq_iff_eq_mul]
    refine Subtype.ext (Units.ext ?_)
    change ((exp ζ : ℂ) : Quaternion ℝ) * w.1.1 = w.1.1 * (exp (conj ζ) : ℂ)
    rw [exp_conj]
    generalize exp ζ = z
    ext <;> simp [h1, h2] <;> ring
  · have e : exp (QuaternionForms.WeilReal.pos w + 2 * ζ.re + Real.pi * I) = (-((w.1.1.imJ ^ 2 + w.1.1.imK ^ 2) * ((exp ζ).re ^ 2 + (exp ζ).im ^ 2)) : ℝ) := by
      have a : Real.exp (QuaternionForms.WeilReal.pos w) = w.1.1.imJ ^ 2 + w.1.1.imK ^ 2 := by
        rw [QuaternionForms.WeilReal.pos, Real.exp_log (by simp), sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h1, h2]
        ring
      have b : Real.exp (2 * ζ.re) = (exp ζ).re ^ 2 + (exp ζ).im ^ 2 := by
        rw [two_mul, Real.exp_add, ← norm_exp, ← sq, Complex.sq_norm, normSq_apply]
        ring
      rw [exp_add, exp_add, exp_pi_mul_I, ← a, ← b]
      push_cast
      ring
    rw [val_e, e, sq]
    change w.1.1 * (exp ζ : ℂ) * (w.1.1 * (exp ζ : ℂ)) = _
    generalize exp ζ = z
    rw [Quaternion.coeComplex_coe]
    ext <;> simp [h1, h2, -Quaternion.coe_neg, -Quaternion.coe_mul] <;> ring

open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.Proofs₂.HeckeCharacterPowers₂
  GeneralLinearForms.Proofs₂.CayleyCharacterShift GeneralLinearForms.Proofs₂.ExactTransfers_hkA in
theorem sep (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] : ∃ (s : (k →+* ℂ) → ℂ) (κ : Pl k → ℂ), Function.Injective s ∧
    (∀ τ, s (ComplexEmbedding.conjugate τ) = -conj (s τ)) ∧ IsUnramifiedCharacterData κ s ∧ ∀ g : k →+* K, IsUnramifiedCharacterData (letI := g.toAlgebra; characterBaseChange K κ) fun τ => s (τ.comp g) := by
  have hW := s_ProductsFromTransfers_St_hkW
  have chf := ideleClassCharacterIsCuspForm_holds
  have chd := s_ArchimedeanModels_detCharacterShiftsDiagonalOperators
  have ue := archimedean_place_coordinates
  obtain ⟨m, t, hm, ht, hu⟩ := s_GodementJacquet_existsGenericCharacterTrivialOnUnits k
  have hu' : ∀ u : (𝓞 k)ˣ, archimedeanTypeCharacter (nM (MM m)) t (mixedEmbedding k ((u : 𝓞 k) : k)) = 1 := fun u => by rw [agM m t _ (by simp), hu]
  obtain ⟨χ, κ, c1, c2, c3, c4⟩ := hW k _ t hu'
  have key : ∀ g : k →+* K, ∃ h : ℕ, 0 < h ∧ ∀ j : ℕ, IsUnramifiedCharacterData (letI := g.toAlgebra; characterBaseChange K fun v => κ v ^ (h * j)) fun τ => (h * j : ℕ) * sM (MM m) t (τ.comp g) := fun g => by
    let _ := g.toAlgebra
    have hy : ∀ y : K, y ≠ 0 → archimedeanTypeCharacter (nM fun σ => MM m (σ.comp g)) (fun w => t (w.comap g)) (mixedEmbedding K y) = archimedeanTypeCharacter (nM (MM m)) t (mixedEmbedding k (Algebra.norm k y)) := fun y hy => by
      rw [← acW _ _ _ hy, ← acW _ _ _ (Algebra.norm_ne_zero_iff.mpr hy)]
      exact s_WeakTransferTowers_St_agN k K (MM m) (fun τ => t (InfinitePlace.mk τ)) y hy
    obtain ⟨χ', κ', d1, d2, d3, d4⟩ := hW K _ _ fun u => by
      rw [hy _ (by simp)]
      exact hu' (Units.map (RingOfIntegers.norm k : 𝓞 K →* 𝓞 k) u)
    obtain ⟨h, hh, hk⟩ := s_ProductsFromTransfers_St_hkR k K _ _ _ _ κ κ' hy c4 d4
    refine ⟨h, hh, fun j => ?_⟩
    have e : (characterBaseChange K fun v => κ v ^ (h * j)) = fun w => κ' w ^ (h * j) := funext fun w => by
      rw [pow_mul (κ' w), hk w]
      unfold characterBaseChange
      simp only [← pow_mul]; congr 1; ring
    rw [e]
    exact pw chf chd ue d1 d2 d3 _
  choose h hh hk using key
  have p0 : ((∏ g, h g : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_pos fun g _ => hh g).ne'
  refine ⟨fun τ => (∏ g, h g : ℕ) * sM (MM m) t τ, fun v => κ v ^ ∏ g, h g, fun a b e => inj m t hm ht (mul_left_cancel₀ p0 e), fun τ => ?_,
    pw chf chd ue c1 c2 c3 _, fun g => ?_⟩
  · simp only [sM, conjugate_conjugate_embedding₂, InfinitePlace.mk_conjugate_eq, map_mul, map_add, map_natCast, map_intCast, conj_I, conj_ofReal]
    push_cast
    ring
  · obtain ⟨j, hj⟩ : h g ∣ ∏ g, h g := Finset.dvd_prod_of_mem _ (Finset.mem_univ g)
    have := hk g j
    rwa [← hj] at this

theorem character_and_parameter_of_data {K : Type} [Field K] [NumberField K] {κ : Pl K → ℂ} {s : (K →+* ℂ) → ℂ} (h : IsUnramifiedCharacterData κ s) : Chr κ ∧ HasIsobaricInfinitesimalCharacter₂ (ch κ) fun τ => {s τ} := by
  obtain ⟨θ, -, h1, h2⟩ := h
  refine ⟨⟨θ, fun v _ => h1 v⟩, ?_⟩
  obtain ⟨L, a, e⟩ := (exact_transfers_aux_one K).2.2.2.1 θ (ch κ) (.of_forall h1)
  rwa [funext fun τ => e τ _ (h2 τ)]

end GeneralLinearForms.Twisted.Weil

theorem GeneralLinearForms.Twisted.s_weil : GeneralLinearForms.Twisted.St_weil := ⟨Weil.inner, Weil.outer, fun K E _ _ _ _ =>
  have ⟨s, κ, a, b, c, d⟩ := Weil.sep K E
  ⟨s, κ, a, b, (Weil.character_and_parameter_of_data c).1, (Weil.character_and_parameter_of_data c).2, fun g => (Weil.character_and_parameter_of_data (d g)).2⟩⟩
