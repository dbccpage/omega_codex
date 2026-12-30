import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
open Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GaussianFoundations.SlidingFunctions.Systems
namespace CyclotomicMultiplicity
variable {G k : Type} [Group G] [Field k] {H : Subgroup G} {d : ℕ}

theorem isolate {f u : G → ℂ} (hf : IsChar H f) (hu : IsIrr H u) : ∃ (T : Finset H) (c : H → ℂ),
    ∀ σ : G, ∑ h ∈ T, c h * u (h * σ) = u σ ∧ ∑ h ∈ T, c h * f (h * σ) = mult H f u * u σ := by
  classical
  obtain ⟨e, ρ, hρ, rfl⟩ := hu
  obtain ⟨c, hc, fix, kill⟩ := Characters.separate 1 (parts H f) hρ
  have conv (x : G → ℂ) (σ) : ∑ h ∈ c.support.subtype (· ∈ H), c h * x (h * σ) = convolve c x σ :=
    Finset.sum_subtype_of_mem (fun h => c h * x (h * σ)) fun h hh => hc hh
  simp only [Matrix.mul_one] at fix
  refine ⟨c.support.subtype (· ∈ H), fun h => c h, fun σ => ⟨(conv _ σ).trans (congrFun fix σ), ?_⟩⟩
  have : ∑ h ∈ c.support.subtype (· ∈ H), c h * f (h * σ) = ∑ v ∈ parts H f, mult H f v * convolve c v σ := by
    simp only [← conv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← congrFun hf.sum_parts (h * σ), Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [Pi.smul_apply, nsmul_eq_mul, mul_left_comm]
  rw [this, Finset.sum_eq_single (char ρ)]
  · exact congrArg _ (congrFun fix σ)
  · intro v hv ne
    rw [kill v hv (isIrr_of_mem (mem_parts.1 hv)) ne, Pi.zero_apply, mul_zero]
  · intro hv
    rw [Nat.eq_zero_of_not_pos fun h => hv (mem_parts.2 (mult_pos.1 h)), Nat.cast_zero, zero_mul]

def characterEigenspace (r : H →* GL (Fin d) k) (l : H → k) : Submodule k (Fin d → k) where
  carrier := {x | ∀ σ, (r σ).val *ᵥ x = l σ • x}
  add_mem' hx hy σ := by rw [mulVec_add, hx, hy, smul_add]
  zero_mem' σ := by simp
  smul_mem' a x hx σ := by rw [mulVec_smul, hx, smul_comm]

theorem lower (L : St_lin) (r : H →* GL (Fin d) k) (l : H →* k) :
    ∃ (d' : ℕ) (r' : H →* GL (Fin d') k), ∀ σ, (r σ).val.trace = Module.finrank k (characterEigenspace r l) * l σ + (r' σ).val.trace := by
  let b := (Module.finBasis k (characterEigenspace r l)).equivFun
  let t : H →* GL (Fin (Module.finrank k (characterEigenspace r l))) k := MonoidHom.toHomUnits ((scalar _).toMonoidHom.comp l)
  have ht (σ) : (t σ).val = l σ • 1 := by rw [smul_one_eq_diagonal]; rfl
  let B := LinearMap.toMatrix' ((characterEigenspace r l).subtype ∘ₗ b.symm.toLinearMap)
  have hB (y) : B *ᵥ y = (b.symm y).1 := LinearMap.toMatrix'_mulVec _ y
  obtain ⟨-, d', r', h⟩ := L.sub H k _ d t r ⟨_, t, B, 1, fun x y e => b.symm.injective (Subtype.ext (by rwa [hB, hB] at e)), fun x => ⟨x, one_mulVec x⟩,
    fun σ => ⟨ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, ht, Matrix.mul_smul, Matrix.mul_one, smul_mulVec, hB]; exact (b.symm _).2 σ, by simp⟩⟩
  exact ⟨d', r', fun σ => by rw [h, ht]; simp [mul_comm]⟩

theorem upper [CharZero k] (r : H →* GL (Fin d) k) (hr : Semisimple r) (l : H →* k) (n : ℕ) (T : Finset H) (c : H → k) (h1 : ∑ h ∈ T, c h * l h = 1)
    (h2 : ∀ σ, ∑ h ∈ T, c h * (r (h * σ)).val.trace = n * l σ) : n = Module.finrank k (characterEigenspace r l) := by
  let ρ : H →* Matrix (Fin d) (Fin d) k := (Units.coeHom _).comp r
  have tight : Tight ρ := isSemisimple_iff.1 hr
  let a : MonoidAlgebra k H := ∑ h ∈ T, .single h (c h)
  have ha : alg ρ a = ∑ h ∈ T, c h • ρ h := by simp only [a, map_sum, alg_single]
  have tr (σ) : (ρ σ * alg ρ a).trace = n * l σ := by
    rw [← h2, ha, trace_mul_comm, Finset.sum_mul, trace_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [Matrix.smul_mul, trace_smul, ← map_mul]; rfl
  have X (τ) : ρ τ * alg ρ a = l τ • alg ρ a := by
    have e : alg ρ (.single τ 1 * a - l τ • a) = ρ τ * alg ρ a - l τ • alg ρ a := by rw [map_sub, map_mul, alg_single, one_smul, map_smul]
    refine sub_eq_zero.1 (e ▸ tight _ (funext fun σ => ?_))
    change char (fun σ => ρ σ * _) σ = 0
    by_cases m : σ ∈ H
    · rw [char_coe _ ⟨σ, m⟩, e, mul_sub, ← mul_assoc, ← map_mul, Matrix.mul_smul, trace_sub, trace_smul, tr, tr, map_mul, smul_eq_mul]
      ring
    · exact dite_eq_right m
  have proj : LinearMap.IsProj (characterEigenspace r l) (Matrix.toLin' (alg ρ a)) := by
    refine ⟨fun x σ => ?_, fun x hx => ?_⟩
    · rw [toLin'_apply, mulVec_mulVec, ← smul_mulVec]
      exact congrArg (· *ᵥ x) (X σ)
    · rw [toLin'_apply, ha, sum_mulVec]
      nth_rewrite 2 [← one_smul k x]
      rw [← h1, Finset.sum_smul]
      exact Finset.sum_congr rfl fun h _ => by rw [smul_mulVec, mul_smul, ← hx h]; rfl
  have := proj.trace
  rw [trace_toLin'_eq, ← one_mul (alg ρ a), ← map_one ρ, tr, map_one, mul_one] at this
  exact Nat.cast_injective this

def up (j : k ≃+* ℂ) (r : H →* GL (Fin d) k) : H →* Matrix (Fin d) (Fin d) ℂ := ((j : k →+* ℂ).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp r

theorem char_up (j : k ≃+* ℂ) (r : H →* GL (Fin d) k) (σ : H) : char (up j r) σ = j (r σ).val.trace := by
  rw [char_coe]; simp [up, trace]

theorem main [CharZero k] (L : St_lin) (j : k ≃+* ℂ) (r : H →* GL (Fin d) k) (χ : G →* ℂ) (l : H →* k) (hl : ∀ σ, j (l σ) = χ σ) :
    Module.finrank k (characterEigenspace r l) ≤ mult H (char (up j r)) (unit H * ⇑χ) ∧ (Semisimple r → mult H (char (up j r)) (unit H * ⇑χ) = Module.finrank k (characterEigenspace r l)) := by
  have hu : IsIrr H (unit H * ⇑χ) := isIrr_hom χ
  have val (σ : H) : (unit H * ⇑χ : G → ℂ) σ = j (l σ) := by rw [Pi.mul_apply, unit_of_mem σ.2, one_mul, hl]
  refine ⟨?_, fun hr => ?_⟩
  · obtain ⟨d', r', h⟩ := lower L r l
    have c := hu.isChar.nsmul (Module.finrank k (characterEigenspace r l))
    have c' := isChar_char (up j r')
    have : char (up j r) = Module.finrank k (characterEigenspace r l) • (unit H * ⇑χ) + char (up j r') := by
      funext σ
      by_cases m : σ ∈ H
      · rw [char_up j r ⟨σ, m⟩, Pi.add_apply, Pi.smul_apply, char_up j r' ⟨σ, m⟩, val ⟨σ, m⟩, h]
        simp
      · rw [(isChar_char _).eq_zero m, (c.add c').eq_zero m]
    rw [this, c.mult_add c']
    refine le_add_right (le_of_eq ?_)
    rw [mult, hu.isChar.pieces_nsmul, hu.pieces_eq]
    simp
  · obtain ⟨T, c, h⟩ := isolate (isChar_char (up j r)) hu
    refine upper r hr l _ T (fun h => j.symm (c h)) (j.injective ?_) fun σ => j.injective ?_
    · have := (h (1 : H)).1
      simp only [← Subgroup.coe_mul, val] at this
      simpa using this
    · have := (h σ).2
      simp only [← Subgroup.coe_mul, val, char_up] at this
      simpa only [map_sum, map_mul j, map_natCast, RingEquiv.apply_symm_apply] using this
end CyclotomicMultiplicity

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
theorem s_inv (B : Base K ℓ) (C : Chart K) (j : PadicAlgCl ℓ ≃+* ℂ) : St_inv C j := by
  rintro d r m _ rfl
  let r' : C.H →* GL (Fin d) (PadicAlgCl ℓ) := r.toMonoidHom.comp C.g.toMulEquiv.symm.toMonoidHom
  have hr (σ) : r' (C.g σ) = r σ := congrArg r (C.g.symm_apply_apply σ)
  let l : C.H →* PadicAlgCl ℓ := (j.symm.toMonoidHom.comp (cycloPow (emb j) m)).comp C.H.subtype
  have hl (σ) : l (C.g σ) = cycloChar ℓ σ ^ m := by
    refine j.symm_apply_eq.2 ?_
    rw [map_zpow₀, ← (B.chart C j).cyc]
    rfl
  have rank : tateRank r (2 * m) = Module.finrank (PadicAlgCl ℓ) (CyclotomicMultiplicity.characterEigenspace r' l) := by
    have : {x : Fin d → PadicAlgCl ℓ | ∀ σ, (r σ).val *ᵥ x = cycloChar ℓ σ ^ m • x} = CyclotomicMultiplicity.characterEigenspace r' l := by
      ext x
      refine Iff.trans ?_ (C.g.surjective.forall (p := fun σ => (r' σ).val *ᵥ x = l σ • x)).symm
      simp only [hr, hl]
      rfl
    rw [tateRank, if_pos (even_two_mul m), Int.mul_ediv_cancel_left m two_ne_zero, this, Set.finrank, Submodule.span_eq]
  obtain ⟨h₁, h₂⟩ := CyclotomicMultiplicity.main B.lin j r' (cycloPow (emb j) m) l fun σ => j.apply_symm_apply _
  rw [rank]
  refine ⟨h₁, fun h => h₂ fun V hV => ?_⟩
  obtain ⟨W, hW, c⟩ := h V fun σ => hr σ ▸ hV (C.g σ)
  exact ⟨W, fun σ => hW _, c⟩
end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
