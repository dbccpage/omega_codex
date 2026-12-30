import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.LineCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.NormaliserCocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineClasses.MarkedLineLevels

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Lc
open AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

section Ga
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] {O : ValuationSubring Ω}

omit [Algebra K Ω] [IsScalarTower K (RatFunc K) Ω] in
theorem lc_pres_inv {δ : Ω ≃ₐ[RatFunc K] Ω} (hδ : ∀ z : Ω, z ∈ O ↔ δ z ∈ O) (z : Ω) : z ∈ O ↔ δ⁻¹ z ∈ O := by
  rw [hδ (δ⁻¹ z), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem inertia_conj_of_stabilises {γ δ : Ω ≃ₐ[RatFunc K] Ω} (hγ : Ine K O γ) (hδ : ∀ z : Ω, z ∈ O ↔ δ z ∈ O) :
    Ine K O (δ * γ * δ⁻¹) := by
  refine ⟨fun z hz => ?_, fun z => ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hγ.1 _ (lc_alg_map δ⁻¹ hz), ← AlgEquiv.mul_apply,
      mul_inv_cancel, AlgEquiv.one_apply]
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hδ, ← hγ.2, ← lc_pres_inv hδ]

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {N : Subgroup E} [N.Normal]
  {π : (Ω ≃ₐ[RatFunc K] Ω) →* E ⧸ N}

theorem lc_norm {H : Subgroup E} {f g : E} {δ : Ω ≃ₐ[RatFunc K] Ω}
    (hiff : ∀ e : E, (∃ γ : Ω ≃ₐ[RatFunc K] Ω, Ine K O γ ∧ π γ = ((f * e * f⁻¹ : E) : E ⧸ N)) ↔ e ∈ H)
    (hδ : ∀ z : Ω, z ∈ O ↔ δ z ∈ O) (hg : π δ = g) : f⁻¹ * g * f ∈ Subgroup.normalizer (H : Set E) := by
  rw [nz_iff]
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨γ, hγ, hπ⟩ := (hiff u).2 hu
    refine (hiff _).1 ⟨δ * γ * δ⁻¹, inertia_conj_of_stabilises hγ hδ, ?_⟩
    rw [map_mul, map_mul, map_inv, hπ, hg, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul]
    congr 1
    group
  · obtain ⟨γ, hγ, hπ⟩ := (hiff u).2 hu
    have h1 := inertia_conj_of_stabilises hγ (lc_pres_inv hδ)
    rw [inv_inv] at h1
    refine (hiff _).1 ⟨δ⁻¹ * γ * δ, h1, ?_⟩
    rw [map_mul, map_mul, map_inv, hπ, hg, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_mul]
    congr 1
    group

omit [TopologicalSpace E] [IsTopologicalGroup E] in
theorem lc_sup_nz {C : Subgroup E} {e : E} (he : e ∈ Subgroup.normalizer (C : Set E)) :
    e ∈ Subgroup.normalizer ((C ⊔ N : Subgroup E) : Set E) := by
  rw [nz_iff] at he ⊢
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · have : C ⊔ N ≤ (C ⊔ N).comap (conjugationByHom e) := sup_le (fun v hv => Subgroup.mem_sup_left (he.1 v hv))
      (fun v hv => Subgroup.mem_sup_right (‹N.Normal›.conj_mem v hv e))
    exact this hu
  · have : C ⊔ N ≤ (C ⊔ N).comap (conjugationByHom e⁻¹) := sup_le
      (fun v hv => by rw [Subgroup.mem_comap, conjugationByHom_apply, inv_inv]; exact Subgroup.mem_sup_left (he.2 v hv))
      (fun v hv => Subgroup.mem_sup_right (‹N.Normal›.conj_mem v hv e⁻¹))
    have h := this hu
    rw [Subgroup.mem_comap, conjugationByHom_apply, inv_inv] at h
    exact h
end Ga

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {n : ℕ} {x : Fin n → E} {M : ℕ+} {l : E → ZMod M}

theorem lc_grp (hm : Mark pr x) (hl : IsCharacterModOn pr.ker M l) {fi fl gi gl ei el : E} {a : ℕ} (hfi : fi ∈ pr.ker)
    (hfl : fl ∈ pr.ker) (hg : pr gi = pr gl) (hei : pr ei = pr gi) (hel : pr el = pr gl)
    (ha : Chi (pr gi) M a) (hui : l (fi⁻¹ * gi * fi * ei⁻¹) = 0) (hul : l (fl⁻¹ * gl * fl * el⁻¹) = 0) :
    l (ei * el⁻¹) = ((a : ZMod M) - 1) * (l fi - l fl) + l (gi * gl⁻¹) := by
  have kui : fi⁻¹ * gi * fi * ei⁻¹ ∈ pr.ker := by
    rw [MonoidHom.mem_ker] at hfi ⊢; simp [hfi, hei]
  have kul : fl⁻¹ * gl * fl * el⁻¹ ∈ pr.ker := by
    rw [MonoidHom.mem_ker] at hfl ⊢; simp [hfl, hel]
  have kw : fi * fl⁻¹ ∈ pr.ker := mul_mem hfi (inv_mem hfl)
  have kC : gi * (fi * fl⁻¹) * gi⁻¹ ∈ pr.ker := pr.normal_ker.conj_mem _ kw gi
  have kD : gi * gl⁻¹ ∈ pr.ker := ker_of_eq hg
  rw [show ei * el⁻¹ = (fi⁻¹ * gi * fi * ei⁻¹)⁻¹ * fi⁻¹ * (gi * (fi * fl⁻¹) * gi⁻¹) * (gi * gl⁻¹) * fl *
      (fl⁻¹ * gl * fl * el⁻¹) by group,
    hl.2 _ (mul_mem (mul_mem (mul_mem (mul_mem (inv_mem kui) (inv_mem hfi)) kC) kD) hfl) _ kul,
    hl.2 _ (mul_mem (mul_mem (mul_mem (inv_mem kui) (inv_mem hfi)) kC) kD) _ hfl,
    hl.2 _ (mul_mem (mul_mem (inv_mem kui) (inv_mem hfi)) kC) _ kD,
    hl.2 _ (mul_mem (inv_mem kui) (inv_mem hfi)) _ kC, hl.2 _ (inv_mem kui) _ (inv_mem hfi),
    characterModOn_inv hl kui, characterModOn_inv hl hfi, hui, hul, gr_conj hm hl ha kw, hl.2 _ hfi _ (inv_mem hfl), characterModOn_inv hl hfl]
  ring

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Lc
