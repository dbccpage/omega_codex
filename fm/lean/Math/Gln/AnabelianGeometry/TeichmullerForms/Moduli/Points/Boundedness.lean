import Gln.AnabelianGeometry.TeichmullerForms.Moduli.CoverBasic
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.SeriesBasic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Points
open Series

variable {k G : Type} [Field k] [Group G] [Fintype G] {g n : ℕ}

theorem codisjoint_degreeLE [Subsingleton G] {W : Cover G n k} (hW : W.IsSmooth g) :
    Codisjoint (degreeLE G n k 1) W.ring.toSubmodule := by
  obtain ⟨Δ, hW, -⟩ := hW
  by_contra h
  obtain ⟨F, h₀, hF⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 (codisjoint_iff.not.1 h))
  obtain ⟨h₁, h₂⟩ := sup_le_iff.1 hF
  obtain ⟨s, hs⟩ := exists_residue_mul_eq F h₁
  have := hW.nonspecial k (.id k)
  rw [Cover.map_id] at this
  obtain rfl : s = 0 := this.le ⟨⟨fun w hw => (hs w).trans (h₂ hw), fun γ => by rw [Subsingleton.elim γ 1, one_smul]⟩,
    fun i j hj => by
      simpa [residue_mul_monomialAt] using (hs _).trans (h₁ (monomialAt_mem_degreeLE i (j := 1 - j) (by omega)))⟩
  exact h₀ (LinearMap.ext fun f => by simp [← hs])

omit [Fintype G] in
theorem exists_projection_of_codisjoint {W : Cover G n k} (h : Codisjoint (degreeLE G n k 1) W.ring.toSubmodule) :
    ∃ ρ : Series G n k →ₗ[k] Series G n k, LinearMap.IsProj W.ring.toSubmodule ρ ∧
      (∀ f ∈ degreeLE G n k (-1), ρ f = 0) ∧ ∀ f, f - ρ f ∈ degreeLE G n k 1 := by
  obtain ⟨ρ, -, hρ, h₀, -⟩ := W.exists_projection
  obtain ⟨Q, hQ, hc⟩ := (h.mono_right (le_sup_right (a := degreeLE G n k (-1)))).exists_isCompl
  have hc := ((Submodule.disjoint_def.2 fun f hf hW =>
    (hρ.map_id f hW).symm.trans (h₀ f hf)).isCompl_sup_left_of_isCompl_sup_right hc).symm
  exact ⟨Submodule.projection _ _ hc,
    ⟨Submodule.projection_apply_mem hc, fun _ => Submodule.projection_apply_of_mem_left hc⟩,
    fun _ hf => (Submodule.projection_apply_eq_zero_iff hc).2 (Submodule.mem_sup_right hf),
    fun f => sup_le hQ (degreeLE_mono (by simp)) (Submodule.sub_projection_mem hc f)⟩

theorem exists_product {ι : Type} (W : ι → Cover G n k)
    (h : ∀ l, Codisjoint (degreeLE G n k 1) (W l).ring.toSubmodule) :
    ∃ V : Cover G n (ι → k), ∀ l, V.map (Pi.evalRingHom _ l) = W l := by
  choose ρ hρ h₀ h₁ using fun l => exists_projection_of_codisjoint (h l)
  let t (l : ι) : (ι → k) →+* k := Pi.evalRingHom _ l
  have he {f f' : Series G n (ι → k)} (h : ∀ l, map (t l) f = map (t l) f') : f = f' :=
    Series.ext fun i j => funext fun l => congrArg (coeff i j) (h l)
  have H (f) : ∃ f', ∀ l, map (t l) f' = ρ l (map (t l) f) := by
    obtain ⟨s, hs⟩ := exists_coeff_eq (fun i j l => coeff i j (map (t l) f - ρ l (map (t l) f))) (-1)
      fun i j hj => funext fun l => h₁ l _ i j hj
    refine ⟨f - s, fun l => ?_⟩
    rw [map_sub, show map (t l) s = _ from Series.ext fun i j => congrFun (hs i j) l, sub_sub_cancel]
  choose r hr using H
  obtain ⟨R, hR⟩ : ∃ R : Subalgebra (ι → k) (Series G n (ι → k)), ∀ f, f ∈ R ↔ ∀ l, map (t l) f ∈ (W l).ring :=
    ⟨⟨⨅ l, (W l).ring.toSubsemiring.comap (map (t l)), fun a => Subsemiring.mem_iInf.2 fun l => by simp⟩,
      fun _ => Subsemiring.mem_iInf⟩
  have hm (f) : r f ∈ R := (hR _).2 fun l => (hr f l).symm ▸ (hρ l).map_mem _
  refine ⟨⟨R, (hR _).2 fun l => by simpa using (W l).coord_mem,
    fun γ f hf => (hR _).2 fun l => (W l).smul_mem γ _ ((hR f).1 hf l),
    ⟨⟨r, fun _ _ => he (by simp [hr])⟩, fun _ _ => he (by simp [hr])⟩, 1,
    ⟨hm, fun f hf => he fun l => (hr f l).trans ((hρ l).map_id _ ((hR f).1 hf l))⟩,
    fun f hf => he fun l => (hr f l).trans ((h₀ l _ (map_mem_degreeLE _ hf)).trans (map_zero _).symm),
    fun f i j hj => funext fun l => ?_⟩, fun l => Cover.ext (le_antisymm ?_ fun f hf => ?_)⟩
  · have := h₁ l (map (t l) f) i j hj
    rwa [← hr, ← map_sub] at this
  · exact Algebra.adjoin_le (Set.image_subset_iff.2 fun f hf => (hR f).1 hf l)
  · exact Algebra.subset_adjoin ⟨_, hm (map (Pi.constRingHom ι k) f), (hr _ l).trans ((hρ l).map_id f hf)⟩

variable (k G g n) in
theorem exists_bounded_family [CharZero k] [Subsingleton G] : ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (_ : IsNoetherianRing R) (V : Cover G n R), ∀ W : Cover G n k, W.IsSmooth g →
      ∃ t : R →ₐ[k] k, V.map (t : R →+* k) = W := by
  obtain ⟨V, hV⟩ := exists_product (fun W : {W : Cover G n k // W.IsSmooth g} => W.1) fun W => codisjoint_degreeLE W.2
  obtain ⟨R, V, hR, rfl⟩ := V.exists_fg k
  refine ⟨R, inferInstance, inferInstance, isNoetherianRing_of_fg hR, V, Subtype.forall'.2 fun W => ?_⟩
  refine ⟨(Pi.evalAlgHom k (fun _ => k) W).comp R.val, ?_⟩
  rw [← hV W, Cover.map_map]
  exact congrArg V.map (RingHom.ext fun _ => rfl)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Points
