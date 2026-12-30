import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.QuotientLattice
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.LeafConnection.FormCompletion.QuotientSections

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_lat_atEveryPrime (M : DatAtEveryPrime p) (H : Subgroup (padicInertiaSubgroup p)) (hH : H ≤ M.act.G)
    (K L : Submodule ℤ_[p] (Fin M.h → ℤ_[p]))
    (sat : ∀ t : ℤ_[p], t ≠ 0 → ∀ a, t • a ∈ K → a ∈ K)
    (hK : ∀ σ ∈ H, ∀ a ∈ K, acZ p M.act σ a ∈ K) (hL : ∀ σ ∈ H, ∀ a ∈ L, acZ p M.act σ a ∈ L)
    (t : ℤ_[p]) (ht : t ≠ 0) (htL : ∀ a, t • a ∈ L) :
    ∃ (n : ℕ) (ρ : H →* ((Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p])))
      (Ψ : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] (Fin M.h → ℤ_[p])),
      (∀ x, Continuous fun σ : H => ρ σ x) ∧ (∀ (σ : H) x, Ψ (ρ σ x) - acZ p M.act σ (Ψ x) ∈ K) ∧
      (∀ x, Ψ x ∈ L) ∧ (∀ a ∈ L, ∃ x, a - Ψ x ∈ K) ∧ (∀ x, Ψ x ∈ K → x = 0) ∧
      ∀ d : Fin n → ℂ_[p], ∃ c ∈ ex_ann K, ∀ l, form c (Ψ (Pi.single l 1)) = d l := by
  obtain ⟨n, π, Ψ, h1, h2⟩ := ex_sec K L sat
  have h3 : ∀ y : L, (Ψ (π y) : Fin M.h → ℤ_[p]) - y ∈ K := fun y => by
    have := (h2 (Ψ (π y) - y)).1 (by rw [map_sub, h1, sub_self])
    simpa using this
  let α : H → L →ₗ[ℤ_[p]] L := fun σ => (ex_ac M.act σ).restrict (hL σ σ.2)
  have hα : ∀ σ y, (α σ y : Fin M.h → ℤ_[p]) = acZ p M.act σ y := fun _ _ => rfl
  have h4 : ∀ (σ : H) (y : L), π (α σ (Ψ (π y))) = π (α σ y) := fun σ y => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, h2, hα]
    exact hK σ σ.2 _ (h3 y)
  let ρ0 : H →* Module.End ℤ_[p] (Fin n → ℤ_[p]) :=
    { toFun := fun σ => π ∘ₗ α σ ∘ₗ Ψ
      map_one' := by
        refine LinearMap.ext fun x => ?_
        have : α 1 (Ψ x) = Ψ x := Subtype.ext (ex_ac_one_atEveryPrime M _)
        simp only [LinearMap.comp_apply, this, h1, Module.End.one_apply]
      map_mul' := fun σ τ => by
        refine LinearMap.ext fun x => ?_
        have : α (σ * τ) (Ψ x) = α σ (α τ (Ψ x)) := Subtype.ext (ex_ac_mul_atEveryPrime M (hH σ.2) (hH τ.2) _)
        simp only [LinearMap.comp_apply, this, h4, Module.End.mul_apply] }
  let ρ : H →* ((Fin n → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin n → ℤ_[p])) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ_[p] (Fin n → ℤ_[p])).toMonoidHom.comp ρ0.toHomUnits
  have hρ : ∀ σ x, ρ σ x = π (α σ (Ψ x)) := fun _ _ => rfl
  let π' : (Fin M.h → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]) :=
    π ∘ₗ LinearMap.codRestrict L (t • LinearMap.id) htL
  have hπ' : ∀ y : L, π' y = t • π y := fun y => by
    rw [← map_smul]; rfl
  have hπK : ∀ a ∈ K, π' a = 0 := fun a ha => (h2 _).2 (K.smul_mem t ha)
  refine ⟨n, ρ, L.subtype ∘ₗ Ψ, fun x => ?_, fun σ x => ?_, fun x => (Ψ x).2, fun a ha => ⟨π ⟨a, ha⟩, ?_⟩,
    fun x hx => ?_, fun d => ?_⟩
  · refine continuous_pi fun l => continuous_induced_rng.2 ?_
    have h5 : Continuous fun σ : H => ((t : ℚ_[p]))⁻¹ * (π' (acZ p M.act σ (Ψ x)) l : ℚ_[p]) :=
      continuous_const.mul (continuous_subtype_val.comp ((continuous_apply l).comp
        (π'.continuous_on_pi.comp (ex_ac_cont_atEveryPrime M hH _))))
    refine h5.congr fun σ => ?_
    have ht' : (t : ℚ_[p]) ≠ 0 := fun h0 => ht (Subtype.ext h0)
    rw [← hα, hπ', ← hρ, Pi.smul_apply, smul_eq_mul, PadicInt.coe_mul, inv_mul_cancel_left₀ ht']
    rfl
  · exact h3 (α σ (Ψ x))
  · simpa using K.neg_mem (h3 ⟨a, ha⟩)
  · rw [← h1 x]; exact (h2 _).2 hx
  · have h6 : ∀ a, form ((GaussFieldAbelConverse.zc p t)⁻¹ • fun l => form d (π' (Pi.single l 1))) a =
        (GaussFieldAbelConverse.zc p t)⁻¹ * form d (π' a) := fun a => by
      rw [← formLinearMap_apply, map_smul, Pi.smul_apply, formLinearMap_apply, ex_form_map, smul_eq_mul]
    refine ⟨(GaussFieldAbelConverse.zc p t)⁻¹ • fun l => form d (π' (Pi.single l 1)), fun a ha => ?_, fun l => ?_⟩
    · rw [h6, hπK a ha, ex_form_zero, mul_zero]
    · rw [h6]
      erw [hπ']
      rw [h1, ex_form_smul, form_pi_single_one₂, inv_mul_cancel_left₀ (padicInt_coe_padicComplex_ne_zero ht)]

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.FormCompletion
