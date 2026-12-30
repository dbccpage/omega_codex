import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerSpan.SchwartzConjugation
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z Topology
noncomputable section
namespace ArtinGaloisProofs.ZetaIntegralSpan₂
variable {x : LF} {n : ℕ}

section haar
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (μ : Measure (x.G n)) [μ.IsHaarMeasure]

theorem integral_conj (c : x.G n) (f : x.G n → E) : ∫ g, f (c * g * c⁻¹) ∂μ = ∫ g, f g ∂μ := by
  have := SymplecticTransfer.haar_right_GL (F := x.F) (v := x.v) μ
  rw [show (fun g => f (c * g * c⁻¹)) = fun g => (fun y => f (c * y)) (g * c⁻¹) from
    funext fun g => by simp [mul_assoc]]
  rw [integral_mul_right_eq_self (fun y => f (c * y)) c⁻¹, integral_mul_left_eq_self f c]

theorem integrable_conj {f : x.G n → E} (hf : Integrable f μ) (c : x.G n) :
    Integrable (fun g => f (c * g * c⁻¹)) μ := by
  have := SymplecticTransfer.haar_right_GL (F := x.F) (v := x.v) μ
  simpa [mul_assoc] using (hf.comp_mul_left c).comp_mul_right c⁻¹
end haar

def stab {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (x.G n) V) (a : V) : Subgroup (x.G n) where
  carrier := {g | π g a = a}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, Module.End.mul_apply, hh, hg]
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

def fixφ (φ : Fn x n) : Subgroup (x.G n) where
  carrier := {k | ∀ M, φ (cj k M) = φ M}
  one_mem' M := by rw [conjugation_one]
  mul_mem' {k l} hk hl M := by
    show φ (cj (k * l) M) = φ M
    rw [conjugation_mul, hk, hl]
  inv_mem' {k} hk M := by
    show φ (cj k⁻¹ M) = φ M
    rw [← hk (cj k⁻¹ M), cj_cj_inv_cancel]

theorem continuous_conjugation_uncurry : Continuous fun p : x.G n × Matrix (Fin n) (Fin n) x.K => cj p.1 p.2 :=
  ((Units.continuous_val.comp continuous_fst).matrix_mul continuous_snd).matrix_mul
    (Units.continuous_val.comp (continuous_inv.comp continuous_fst))

theorem fixφ_open {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) : IsOpen (fixφ φ : Set (x.G n)) := by
  have hK : IsCompact (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := SymplecticTransfer.integralGLSubgroup_compact (F := x.F) (v := x.v)
  have hKo : IsOpen (SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) := SymplecticTransfer.integralGLSubgroup_open (F := x.F) (v := x.v)
  have hT : IsCompact (tsupport φ) := hφ.1.2
  obtain ⟨S, hSd⟩ : ∃ S : Set (Matrix (Fin n) (Fin n) x.K), S = {M | ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), cj k M ∈ tsupport φ} :=
    ⟨_, rfl⟩
  have hSm : ∀ M, M ∈ S ↔ ∃ k ∈ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n), cj k M ∈ tsupport φ := fun M => by rw [hSd]; rfl
  have hS : IsCompact S := by
    have : S = (fun p : x.G n × Matrix (Fin n) (Fin n) x.K => cj p.1⁻¹ p.2) '' ((SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) : Set (x.G n)) ×ˢ tsupport φ) := by
      ext M
      rw [hSm]
      refine ⟨fun ⟨k, hk, hM⟩ => ⟨(k, cj k M), ⟨hk, hM⟩, cj_inv_cj_cancel k M⟩, ?_⟩
      rintro ⟨⟨k, N⟩, ⟨hk, hN⟩, rfl⟩
      exact ⟨k, hk, by simpa [cj_cj_inv_cancel] using hN⟩
    rw [this]
    refine (hK.prod hT).image ?_
    exact ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_mul continuous_snd).matrix_mul
      (Units.continuous_val.comp (continuous_inv.comp (continuous_inv.comp continuous_fst)))
  have hlc : IsLocallyConstant fun p : x.G n × Matrix (Fin n) (Fin n) x.K => φ (cj p.1 p.2) - φ p.2 :=
    (hφ.1.1.comp_continuous continuous_conjugation_uncurry).sub (hφ.1.1.comp_continuous continuous_snd)
  obtain ⟨u, v, hu, -, h1, hSv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (1 : x.G n))) hS
    (hlc.isOpen_fiber 0) (fun p hp => by
      obtain ⟨h1, -⟩ := hp
      simp only [Set.mem_singleton_iff] at h1
      simp [h1, conjugation_one])
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
    (Filter.inter_mem (hu.mem_nhds (h1 rfl)) (hKo.mem_nhds (one_mem _))) fun k hk M => ?_)
  obtain ⟨hku, hkK⟩ := hk
  by_cases hM : M ∈ S
  · have h2 := huv (Set.mk_mem_prod hku (hSv hM))
    have h3 : φ (cj k M) - φ M = 0 := h2
    exact sub_eq_zero.1 h3
  · have e1 : φ M = 0 := image_eq_zero_of_notMem_tsupport fun h => hM ((hSm M).2 ⟨1, one_mem _, by rwa [conjugation_one]⟩)
    have e2 : φ (cj k M) = 0 := image_eq_zero_of_notMem_tsupport fun h => hM ((hSm M).2 ⟨k, hkK, h⟩)
    rw [e1, e2]

theorem exists_J (σ τ : Irr x n) (a : σ.V) (b : τ.V) {φ : Fn x n} (hφ : IsSchwartzVanishingIf false φ) :
    ∃ J : Subgroup (x.G n), IsOpen (J : Set (x.G n)) ∧ IsCompact (J : Set (x.G n)) ∧ (∀ j ∈ J, σ.π j a = a) ∧
      (∀ j ∈ J, τ.π j b = b) ∧ ∀ j ∈ J, ∀ M, φ (cj j M) = φ M := by
  refine ⟨fixφ φ ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) ⊓ stab σ.π a ⊓ stab τ.π b, ?_, ?_, fun j hj => hj.1.2, fun j hj => hj.2,
    fun j hj => hj.1.1.1⟩
  · exact (((fixφ_open hφ).inter (SymplecticTransfer.integralGLSubgroup_open (F := x.F) (v := x.v))).inter (σ.smooth a)).inter (τ.smooth b)
  · have ho : IsOpen ((fixφ φ ⊓ SymplecticTransfer.IntegralGLSubgroup x.v (Fin n) ⊓ stab σ.π a ⊓ stab τ.π b : Subgroup (x.G n)) : Set (x.G n)) :=
      (((fixφ_open hφ).inter (SymplecticTransfer.integralGLSubgroup_open (F := x.F) (v := x.v))).inter (σ.smooth a)).inter (τ.smooth b)
    exact (SymplecticTransfer.integralGLSubgroup_compact (F := x.F) (v := x.v) (ι := Fin n)).of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ ho) fun j hj => hj.1.1.2

end ArtinGaloisProofs.ZetaIntegralSpan₂
