import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private def holForms (S : Surf) : Submodule ℂ (S.C → ℂ) where
  carrier := {a | ∀ P, S.HolAt 1 a P}
  zero_mem' := fun _ => Surf.HolAt.zero
  add_mem' := fun ha hb P => (ha P).add (hb P)
  smul_mem' := fun r _ ha P => (ha P).const_mul r

private lemma loc_pt (S : Surf) (Q : S.C) : S.loc Q (S.pt Q) = Q :=
  (chartAt ℂ Q).left_inv (mem_chart_source ℂ Q)

private lemma jac_loc_pt (S : Surf) (Q : S.C) : S.jac (S.loc Q) (S.pt Q) = 1 := by
  unfold Surf.jac
  rw [loc_pt]
  have h : (chartAt ℂ Q ∘ S.loc Q) =ᶠ[𝓝 (S.pt Q)] id := by
    filter_upwards [(chartAt ℂ Q).open_target.mem_nhds (mem_chart_target ℂ Q)] with z hz
    exact (chartAt ℂ Q).right_inv hz
  rw [h.deriv_eq, deriv_id]

private lemma tendsto_loc (S : Surf) (Q : S.C) : Tendsto (S.loc Q) (𝓝[≠] S.pt Q) (𝓝[≠] Q) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h := ((chartAt ℂ Q).continuousAt_symm (mem_chart_target ℂ Q)).tendsto
    have e : (chartAt ℂ Q).symm (chartAt ℂ Q Q) = Q := loc_pt S Q
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ Q).open_target.mem_nhds (mem_chart_target ℂ Q)),
      self_mem_nhdsWithin] with z hz hne
    intro h
    apply hne
    have r := (chartAt ℂ Q).right_inv hz
    change chartAt ℂ Q (S.loc Q z) = z at r
    rw [show S.loc Q z = Q from h] at r
    exact r.symm

private lemma eq_zero_of_cofinite {S : Surf} {b : S.C → ℂ} (hb : ∀ P, S.HolAt 1 b P)
    (h0 : b =ᶠ[cofinite] 0) : b = 0 := by
  funext Q
  have h1 : {R | b R ≠ 0}.Finite := by
    simpa [Filter.EventuallyEq, Filter.eventually_cofinite] using h0
  have hF : ({R | b R ≠ 0} \ {Q}).Finite := h1.subset sdiff_subset
  have hN : ∀ᶠ R in 𝓝[≠] Q, b R = 0 := by
    have hc : ({R | b R ≠ 0} \ {Q})ᶜ ∈ 𝓝 Q :=
      hF.isClosed.compl_mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with R hR hne
    by_contra hbR
    exact hR ⟨hbR, hne⟩
  have hE : S.rd 1 0 b Q =ᶠ[𝓝[≠] S.pt Q] fun _ => 0 := by
    filter_upwards [tendsto_loc S Q hN] with z hz
    simp only [Surf.rd, Surf.pull]
    rw [show b (S.loc Q z) = 0 from hz, zero_mul, zero_mul]
  have hT : Tendsto (S.rd 1 0 b Q) (𝓝[≠] S.pt Q) (𝓝 (S.rd 1 0 b Q (S.pt Q))) :=
    (hb Q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hv : S.rd 1 0 b Q (S.pt Q) = 0 :=
    tendsto_nhds_unique hT (tendsto_const_nhds.congr' hE.symm)
  simpa [Surf.rd, Surf.pull, loc_pt, jac_loc_pt] using hv

private lemma finiteDimensional_holForms [UptoEnergy] {S : Surf} {a : S.C → ℂ} {K : S.C →₀ ℤ}
    (ha : S.IsDiv 1 a K) (Φ : S.MeromorphicFunctionField₃) : FiniteDimensional ℂ (holForms S) := by
  have := Φ.V.finite_L (K + 0)
  let germ : (S.C → ℂ) →ₗ[ℂ] Germ (cofinite : Filter S.C) ℂ :=
    { toFun := fun f => (f : Germ cofinite ℂ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let ψ : Φ.V.L (K + 0) →ₗ[ℂ] Germ (cofinite : Filter S.C) ℂ :=
    { toFun := fun f => ((fun P => Φ.r f P * a P : S.C → ℂ) : Germ cofinite ℂ)
      map_add' := fun f g => by
        rw [← Germ.coe_add]
        exact Germ.coe_eq.mpr ((Φ.add f g).mono fun P hP => by simp [hP, add_mul])
      map_smul' := fun t f => by
        rw [RingHom.id_apply, ← Germ.coe_smul]
        exact Germ.coe_eq.mpr ((Φ.r_smul t f).mono fun P hP => by simp [hP, mul_assoc]) }
  let ι := germ.comp (holForms S).subtype
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro b hb
    apply Subtype.ext
    exact eq_zero_of_cofinite b.2 (Germ.coe_eq.mp hb)
  have hle : LinearMap.range ι ≤ LinearMap.range ψ := by
    rintro _ ⟨b, rfl⟩
    have hm : S.IsMeromorphicTensor 1 b := fun P => (b.2 P).meromorphicAt
    obtain ⟨f, hf⟩ := Φ.exists_ratio ha hm
    have hL : f ∈ Φ.V.L (K + 0) := by
      rw [Φ.mem_L_iff ha hf]
      intro P
      simpa [Surf.ord] using (b.2 P).meromorphicOrderAt_nonneg
    exact ⟨⟨f, hL⟩, (Germ.coe_eq.mpr hf).symm⟩
  have := Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional (LinearEquiv.ofInjective ι hinj).symm

private lemma genus_pos [UptoEnergy] {S : Surf} {a : S.C → ℂ} {K : S.C →₀ ℤ} (hhol : ∀ P, S.HolAt 1 a P)
    (ha : S.IsDiv 1 a K) : 0 < S.genus := by
  obtain ⟨Φ⟩ := Surf.exists_functionField₂ S
  have := finiteDimensional_holForms ha Φ
  have hspan : Submodule.span ℂ {a : S.C → ℂ | ∀ P, S.HolAt 1 a P} = holForms S :=
    Submodule.span_eq (holForms S)
  unfold Surf.genus
  rw [hspan, Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro hbot
  have hmem : a ∈ holForms S := hhol
  rw [hbot, Submodule.mem_bot] at hmem
  obtain ⟨P⟩ := (inferInstance : Nonempty S.C)
  have h := ha.2 P
  rw [hmem] at h
  have : S.rd 1 0 (0 : S.C → ℂ) P = fun _ => 0 := by funext z; simp [Surf.rd, Surf.pull]
  rw [Surf.ord, this, meromorphicOrderAt_eq_top_iff.mpr (by simp)] at h
  exact WithTop.top_ne_coe h

theorem Abel.occurs_proof [UptoEnergy] : OneCurve → JacobianExists → OddCurve → GenusOccurs := by
  intro hone hjac hodd g hg
  obtain ⟨S, P, a, hhol, hdiv⟩ := hodd g (by omega)
  refine ⟨S, ?_⟩
  have hpos : 0 < S.genus := genus_pos hhol hdiv
  have hex : ∃ (P : S.C) (a : S.C → ℂ), S.IsDiv 1 a (Finsupp.single P (2 * g - 2)) := ⟨P, a, hdiv⟩
  obtain ⟨Λ, c, hprin, hc, hmin⟩ := hjac S
  have : Nontrivial (EuclideanSpace ℂ (Fin S.genus)) := by
    rw [← Module.finrank_pos_iff (R := ℂ), finrank_euclideanSpace_fin]; exact hpos
  have hsplit : Splits Λ ⊤ := fun l hl => by simpa [Submodule.starProjection_top] using hl
  have hminIn : c.MinimalIn ⊤ := fun v w => by simpa [Submodule.starProjection_top] using hmin v w
  have hth := hone _ Λ c ⊤ hprin hsplit top_ne_bot hminIn
  rw [← hc] at hex
  obtain ⟨Q, b, hb⟩ := hex
  obtain ⟨Φ⟩ := Surf.exists_functionField₂ c.toSurf
  have h := (hth.rr Φ b _ hb).1
  rw [finrank_top, finrank_euclideanSpace_fin, Finsupp.degree_single] at h
  omega

end AbcNumberFields.Torelli
