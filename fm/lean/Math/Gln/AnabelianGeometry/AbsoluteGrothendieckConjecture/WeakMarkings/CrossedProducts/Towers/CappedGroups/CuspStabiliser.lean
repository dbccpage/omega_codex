import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.WeakMarkings.U.L0 Topology Filter Pointwise

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_open_subgroup_family_preserves {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    {G1 : Subgroup (padicAbsGaloisGroup p)} (hG1 : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (ρ1 : G1 → MulAut F) (h1 : ρ1 1 = 1)
    (hc : Continuous fun q : G1 × F => ρ1 q.1 q.2) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V, ρ1 σ v ∈ V := by
  apply exists_openSubgroup_forall_of_eventually_nhds_one p G1 hG1
  have hK : IsCompact (V : Set F) := (V.isClosed_of_isOpen hV).isCompact
  refine hK.eventually_forall_of_forall_eventually (P := fun σ v => ρ1 σ v ∈ V) fun y hy => ?_
  have h1 : (fun q : G1 × F => ρ1 q.1 q.2) (1, y) ∈ V := by
    show ρ1 1 y ∈ V
    rw [h1, MulAut.one_apply]
    exact hy
  exact hc.continuousAt.preimage_mem_nhds (hV.mem_nhds h1)

theorem eventually_cusp_conjugator_mem {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ : Γ → MulAut F) (hρ1 : ρ 1 = 1)
    (hc : Continuous fun q : Γ × F => ρ q.1 q.2) (χ : Γ → ℤ_[p]) (hχ : Continuous χ) (hχ1 : χ 1 = 1)
    (E : Multiplicative ℤ_[p] →* F) (hE : Continuous E) (g : F) (hg : E (Multiplicative.ofAdd 1) = g)
    (hmk : ∀ σ : Γ, ∃ T : F, ρ σ g = T * E (Multiplicative.ofAdd (χ σ)) * T⁻¹)
    (hcent : ∀ s : F, s * g * s⁻¹ = g → s ∈ Cyc g) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    ∀ᶠ σ in 𝓝 (1 : Γ), ∃ w ∈ V, ρ σ g = w * E (Multiplicative.ofAdd (χ σ)) * w⁻¹ := by
  have hK : IsOpen ((V : Set F) * (Cyc g : Set F)) := hV.mul_right
  let Z : Set (Γ × F) := {q | ρ q.1 g = q.2 * E (Multiplicative.ofAdd (χ q.1)) * q.2⁻¹} ∩
      {q | q.2 ∉ (V : Set F) * (Cyc g : Set F)}
  have hZc : IsClosed Z := by
    refine IsClosed.inter (isClosed_eq ?_ ?_) ?_
    · exact hc.comp (continuous_fst.prodMk continuous_const)
    · exact (continuous_snd.mul (hE.comp (continuous_ofAdd.comp (hχ.comp continuous_fst)))).mul
        continuous_snd.inv
    · exact hK.isClosed_compl.preimage continuous_snd
  refine eventually_nhds_iff.2 ⟨(Prod.fst '' Z)ᶜ, ?_, (isClosedMap_fst_of_compactSpace Z hZc).isOpen_compl, ?_⟩
  · intro σ hσ
    obtain ⟨t, ht⟩ := hmk σ
    have htK : t ∈ (V : Set F) * (Cyc g : Set F) := by
      by_contra hn
      exact hσ ⟨(σ, t), ⟨ht, hn⟩, rfl⟩
    obtain ⟨m, hm, y, hy, rfl⟩ := htK
    refine ⟨m, hm, ?_⟩
    have hmem := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p E hE (Multiplicative.ofAdd (χ σ))
    rw [hg] at hmem
    have hcomm := mul_comm_of_mem_cyc₃ g hy hmem
    rw [ht, mul_inv_rev, mul_assoc m y, hcomm]
    group
  · rintro ⟨⟨σ, s⟩, ⟨hq1, hq2⟩, h1⟩
    have h1' : σ = 1 := h1
    subst h1'
    apply hq2
    have hq : ρ 1 g = s * E (Multiplicative.ofAdd (χ 1)) * s⁻¹ := hq1
    rw [hρ1, MulAut.one_apply, hχ1, hg] at hq
    exact ⟨1, V.one_mem, s, hcent s hq.symm, one_mul s⟩

theorem galois_eventually_hom_act_cusp_pow_eq_mul (X : Ctx p) (A : Arith X) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (c : Fin X.n) (t : X.F)
    (m : ℕ) (hm : (t * X.x c * t⁻¹) ^ m ∈ V) :
    ∀ᶠ σ in 𝓝 (1 : A.G1), ∀ ψ : X.F → ℂ_[p], ContinuousOn ψ V →
      (∀ u ∈ V, ∀ u' ∈ V, ψ (u * u') = ψ u + ψ u') →
      ψ (A.ρ1 σ ((t * X.x c * t⁻¹) ^ m)) = AbsoluteGrothendieck.GaussFieldAbelConverse.zc p ((A.u σ : ℤ_[p]ˣ) : ℤ_[p]) * ψ ((t * X.x c * t⁻¹) ^ m) := by
  obtain ⟨e, he, he1, hmk⟩ := A.marked c
  let E : Multiplicative ℤ_[p] →* X.F := (MulAut.conj t).toMonoidHom.comp e
  have hEa : ∀ u, E u = t * e u * t⁻¹ := fun u => rfl
  have hE : Continuous E := (continuous_const.mul he).mul continuous_const
  have hg : E (Multiplicative.ofAdd 1) = t * X.x c * t⁻¹ := by rw [hEa, he1]
  have hx1 : t * X.x c * t⁻¹ ≠ 1 := fun h =>
    (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c).1 (by simpa using h)
  have hself : t * X.x c * t⁻¹ ∈ Cyc (t * X.x c * t⁻¹) := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.mem_cyc_self₃ _
  have h := eventually_cusp_conjugator_mem p A.ρ1 A.ρ_one A.cont (fun σ => ((A.u σ : ℤ_[p]ˣ) : ℤ_[p])) A.u_cont (by simp) E hE _ hg
    (fun σ => by
      obtain ⟨s, hs⟩ := hmk σ
      refine ⟨A.ρ1 σ t * s * t⁻¹, ?_⟩
      rw [map_mul, map_mul, map_inv, hs, hEa]; group)
    (fun s hs => by
      have h2 := (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c c t (s * t) _ hx1 hself (by
        have : s * t * X.x c * (s * t)⁻¹ = t * X.x c * t⁻¹ := by rw [← hs]; simp only [hs]; rw [← hs]; group
        rw [this]; exact hself)).2
      rw [mem_cyc_conj_iff_conj_mem_cyc]; simpa [mul_assoc] using h2) V hV
  refine h.mono fun σ ⟨w, hw, hσ⟩ ψ hψc hψa => ?_
  have hpow : ∀ a : ℤ_[p], E (Multiplicative.ofAdd a) ^ m = E (Multiplicative.ofAdd (a * m)) := fun a => by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  have hy : (t * X.x c * t⁻¹) ^ m = E (Multiplicative.ofAdd (m : ℤ_[p])) := by
    have := hpow 1
    rw [one_mul, hg] at this
    exact this
  have hyV : E (Multiplicative.ofAdd (m : ℤ_[p])) ∈ V := hy ▸ hm
  obtain ⟨hm1, hm2⟩ := continuous_hom_padicInt_linear_on_line p V hV E hE m hyV ψ hψc hψa ((A.u σ : ℤ_[p]ˣ) : ℤ_[p])
  have hρ : A.ρ1 σ ((t * X.x c * t⁻¹) ^ m) =
      w * E (Multiplicative.ofAdd (((A.u σ : ℤ_[p]ˣ) : ℤ_[p]) * m)) * w⁻¹ := by
    rw [map_pow, hσ, conj_pow, hpow]
  have h1 : ψ 1 = 0 := by
    have := hψa 1 V.one_mem 1 V.one_mem
    rw [mul_one] at this
    linear_combination -this
  have h2 := hψa w hw w⁻¹ (V.inv_mem hw)
  rw [mul_inv_cancel, h1] at h2
  rw [hρ, hψa _ (V.mul_mem hw hm1) _ (V.inv_mem hw), hψa _ hw _ hm1, hm2, hy]
  linear_combination -h2

theorem galois_exists_open_subgroup_hom_act_cusp_eq_mul (X : Ctx p) (A : Arith X) (V : Subgroup X.F) [Finite (X.F ⧸ V)] (hV : IsOpen (V : Set X.F)) :
    ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ U → (∀ v ∈ V, A.ρ1 σ v ∈ V) ∧
      ∀ (i : subgroupCusps V X.x) (ψ : X.F → ℂ_[p]), ContinuousOn ψ V →
        (∀ u ∈ V, ∀ u' ∈ V, ψ (u * u') = ψ u + ψ u') →
        ψ (A.ρ1 σ (subgroupCuspGenerator V X.x i)) = AbsoluteGrothendieck.GaussFieldAbelConverse.zc p ((A.u σ : ℤ_[p]ˣ) : ℤ_[p]) * ψ (subgroupCuspGenerator V X.x i) := by
  obtain ⟨U1, hU1⟩ := exists_open_subgroup_family_preserves p A.G1_open A.ρ1 A.ρ_one A.cont V hV
  obtain ⟨U2, hU2⟩ := exists_openSubgroup_forall_of_eventually_nhds_one p A.G1 A.G1_open _ (eventually_all.2 fun i : subgroupCusps V X.x =>
    galois_eventually_hom_act_cusp_pow_eq_mul p X A V hV i.1 (subgroupCuspConjugator V X.x i) _ (subgroupCuspGenerator_mem X.x V hV i))
  exact ⟨U1 ⊓ U2, fun σ hσ => ⟨hU1 σ hσ.1, hU2 σ hσ.2⟩⟩

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p} {X Y : Ctx p} {A : Arith X} {A' : Arith Y} {U : Subgroup X.F} {y0 : X.F} {π : X.F → Y.F}

def cappingProjectionHom (h : Cap A A' U y0 π) : U →* Y.F :=
  MonoidHom.mk' (fun u => π u) fun u u' => h.2.2.2.1 u u.2 u' u'.2

theorem mem_and_proj_eq_one_of_mem_cyc_conj (h : Cap A A' U y0 π) {f z : X.F} (hf : f ∈ U) (hz : z ∈ Cyc (f * y0 * f⁻¹)) :
    z ∈ U ∧ π z = 1 := by
  have hm : f * y0 * f⁻¹ ∈ U := U.mul_mem (U.mul_mem hf h.2.1) (U.inv_mem hf)
  have hzU := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.cyc_le_of_isClosed₂ (U.isClosed_of_isOpen h.1) hm hz
  refine ⟨hzU, (h.2.2.2.2.2.1 z hzU).2 (Subgroup.topologicalClosure_mono ?_ hz)⟩
  rw [Subgroup.zpowers_le]
  exact Subgroup.subset_closure ⟨f, hf, rfl⟩

theorem exists_hom_prescribed_on_cusp_conjugates {c : Fin X.n} {t : X.F} (hy : Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U) (h : Cap A A' U y0 π)
    {V' : Subgroup Y.F} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) (hVV : ∀ v, v ∈ V ↔ v ∈ U ∧ π v ∈ V')
    {m : ℕ} (f : Fin m → X.F) (hf : ∀ k, f k ∈ U) (hu : ∀ k k', f k * (f k')⁻¹ ∈ V → k = k')
    (r : Fin m → ℤ_[p]) : ∃ l, IsHom p V l ∧ ∀ k, l (f k * y0 * (f k)⁻¹) = r k := by
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : Finite (X.F ⧸ U) := Subgroup.quotient_finite_of_isOpen U h.1
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hp := X.hyp.1.1
  have hP := X.hyp.1.2.2.1
  have hFr := X.hyp.1.2.2.2.1
  have hM := X.hyp.2.1
  have hVU : V ≤ U := fun v hv => ((hVV v).1 hv).1
  have hc : ∀ k, Cyc (f k * y0 * (f k)⁻¹) = Cyc (f k * t * X.x c * (f k * t)⁻¹) ⊓ V := fun k => by
    have e : f k * t * X.x c * (f k * t)⁻¹ = f k * (t * X.x c * t⁻¹) * (f k)⁻¹ := by group
    ext z
    rw [e, Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem_cyc (f k) (t * X.x c * t⁻¹)]
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := mem_and_proj_eq_one_of_mem_cyc_conj h (hf k) hz
      rw [mem_cyc_conj_iff_conj_mem_cyc, hy] at hz
      exact ⟨hz.1, (hVV z).2 ⟨h1, h2 ▸ V'.one_mem⟩⟩
    · rintro ⟨h1, h2⟩
      rw [mem_cyc_conj_iff_conj_mem_cyc, hy]
      exact ⟨h1, U.mul_mem (U.mul_mem (U.inv_mem (hf k)) (hVU h2)) (hf k)⟩
  choose j v hv hz using fun k => exists_cyc_eq_cyc_conj_subgroupCuspGenerator V hV _ c (f k * t) (hc k)
  have hyj : ∀ k (w : X.F), w ∈ Cyc (subgroupCuspGenerator V X.x (j k)) → v k * w * (v k)⁻¹ ∈ Cyc (f k * y0 * (f k)⁻¹) :=
    fun k w hw => by rw [hz]; exact AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ _ hw
  obtain ⟨u, huU, ⟨c', s, hus⟩, hπu⟩ := (h.2.2.2.2.2.2.1 (Y.x ⟨0, Y.hyp.2.1.1⟩)).1
    ⟨⟨0, Y.hyp.2.1.1⟩, 1, by simpa using AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.mem_cyc_self₃ _⟩
  obtain ⟨i0, v0, hv0, hi0⟩ := exists_cyc_eq_cyc_conj_subgroupCuspGenerator (x := X.x) V hV _ c' s (cyc_pow_relIndex_eq_cyc_inf V hV _)
  refine exists_isHom_apply_eq_of_distinct_cusps p V hp hP hFr hM hV _ v j hv hz (fun k k' e => ?_) i0 (fun k e => ?_) r
  · have hd := subgroupCuspGenerator_ne_one p X.x V hp hP hFr hM (j k)
    have hs := AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.mem_cyc_self₃ (subgroupCuspGenerator V X.x (j k))
    have h1 := hyj k _ hs
    have h2 := hyj k' (subgroupCuspGenerator V X.x (j k)) (by rw [← e]; exact hs)
    rw [hc] at h1 h2
    have h3 := (cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM c c ((v k)⁻¹ * (f k * t)) ((v k')⁻¹ * (f k' * t)) _ hd
      (by rw [mem_cyc_conj_iff_conj_mem_cyc]; convert (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 h1.1 using 1; group)
      (by rw [mem_cyc_conj_iff_conj_mem_cyc]; convert (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 h2.1 using 1; group)).2
    have hw : v k * (v k')⁻¹ ∈ V := V.mul_mem (hv k) (V.inv_mem (hv k'))
    have h4 : (f k)⁻¹ * (v k * (v k')⁻¹) * f k' ∈ Cyc y0 := by
      rw [hy, Subgroup.mem_inf, mem_cyc_conj_iff_conj_mem_cyc]
      exact ⟨by convert h3 using 1; group, U.mul_mem (U.mul_mem (U.inv_mem (hf k)) (hVU hw)) (hf k')⟩
    obtain ⟨h5, h6⟩ := mem_and_proj_eq_one_of_mem_cyc_conj h (hf k) (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.conj_mem_cyc_conj₄ (f k) h4)
    have h7 := V.mul_mem (V.inv_mem hw) ((hVV _).2 ⟨h5, h6 ▸ V'.one_mem⟩)
    exact (hu k' k (by convert h7 using 1; group)).symm
  · obtain ⟨M, hM0, -, hMV⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H := V)) u
    have h1 : u ^ M ∈ Cyc (s * X.x c' * s⁻¹) ⊓ V := ⟨Subgroup.pow_mem _ hus M, hMV⟩
    rw [← cyc_pow_relIndex_eq_cyc_inf V hV, hi0, mem_cyc_conj_iff_conj_mem_cyc, ← e] at h1
    have hw : v0 * (v k)⁻¹ ∈ V := V.mul_mem hv0 (V.inv_mem (hv k))
    have h2 := (mem_and_proj_eq_one_of_mem_cyc_conj h (U.mul_mem (hVU hw) (hf k)) (z := u ^ M) (by
      rw [mem_cyc_conj_iff_conj_mem_cyc]; convert (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 (hyj k _ h1) using 1; group)).2
    have h3 : cappingProjectionHom h (⟨u, huU⟩ ^ M) = 1 := h2
    rw [map_pow] at h3
    have h4 : π u = 1 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.WeightOfLifts.sc_tors p Y.hyp.1.2.2.1 Y.hyp.1.2.2.2.1 _ M hM0 h3
    exact (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_cusp_max p hp Y.hyp.1.2.2.1 Y.hyp.2.1 _).1 (hπu.symm.trans h4)

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}
variable (p)

theorem eq_zero_of_inertia_weight_ne_zero_tate (hp : p ≠ 2) (U : Subgroup (padicAbsGaloisGroup p)) (hU : IsOpen (U : Set (padicAbsGaloisGroup p))) (m : ℤ)
    (hm : m ≠ 0) (c : ℂ_[p]) (hc : ∀ σ ∈ U, σ ∈ padicInertiaSubgroup p → σ • c = chi p σ ^ m * c) : c = 0 := by
  have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  refine tate_eq_zero_of_smul_eq_cyclotomicCharPow_mul (AbsoluteGrothendieck.SenDataFromTilt.D0.diff_quotient_limit_zero_of_tate_sen hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_three_le p hp3) (AbsoluteGrothendieck.SenDataFromTilt.TateSenCyclotomicTower.cyclotomicTateSenProjection_of_three_le hp3))
    (U.comap (padicInertiaSubgroup p).subtype) (hU.preimage continuous_subtype_val) m hm c fun σ hσ => ?_
  rw [chiPow_eq]
  exact hc σ hσ σ.2

theorem exists_eq_period_mul_fixed (X : Ctx p) (A : Arith X) (a : ℂ_[p]) (ha : a ∈ A.Kep) : ∃ r ∈ openStabilizerSubfieldPadicComplex p, a = A.per * r := by
  by_cases h0 : a = 0
  · exact ⟨0, (openStabilizerSubfieldPadicComplex p).zero_mem, by rw [h0, mul_zero]⟩
  obtain ⟨U, hU, h⟩ := ha
  obtain ⟨U', hU', h'⟩ := A.per_mem ⟨U, hU, h⟩ h0
  have hn := A.per_ne
  refine ⟨A.per⁻¹ * a, ⟨⟨U ⊓ U' ⊓ A.G1, (hU.inter hU').inter A.G1_open⟩, ?_⟩, by field_simp⟩
  rintro σ ⟨⟨h1, h2⟩, h3⟩
  have e1 : chi p σ * σ • a = _ := h ⟨σ, h3⟩ h1
  have e2 : chi p σ * σ • A.per = _ := h' ⟨σ, h3⟩ h2
  have hc := chi_apply_ne_zero p σ
  have hs : σ • A.per ≠ 0 := (map_ne_zero (galoisExtendCompletion σ)).2 hn
  rw [padicComplex_galois_smul_mul, absGalois_smul_inv]
  field_simp
  apply mul_left_cancel₀ hc
  linear_combination A.per * e1 - a * e2

theorem exists_weightOneHom_cusp_eq_period_mul (X : Ctx p) (A : Arith X) (V : Subgroup X.F) [Finite (X.F ⧸ V)] (hV : IsOpen (V : Set X.F))
    (l : X.F → ℤ_[p]) (hl : IsHom p V l) :
    ∃ w ∈ WeightOneHoms₃ A V, ∀ i, w (subgroupCuspGenerator V X.x i) = A.per * AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (l (subgroupCuspGenerator V X.x i)) := by
  classical
  obtain ⟨U, hU⟩ := galois_exists_open_subgroup_hom_act_cusp_eq_mul p X A V hV
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (openStabilizerSubfieldPadicComplex p) ℂ_[p])
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hπ1 : ∀ (a : ℂ_[p]) (ha : a ∈ openStabilizerSubfieldPadicComplex p) (c : ℂ_[p]), (π (c * a) : ℂ_[p]) = π c * a := fun a ha c => by
    have : c * a = (⟨a, ha⟩ : openStabilizerSubfieldPadicComplex p) • c := mul_comm c a
    rw [this, map_smul, smul_eq_mul, mul_comm]; rfl
  have hπ0 : (π 1 : ℂ_[p]) = 1 := by
    have := congrArg (fun f => ((f (1 : openStabilizerSubfieldPadicComplex p) : openStabilizerSubfieldPadicComplex p) : ℂ_[p])) hπ
    simpa using this
  let y : subgroupCusps V X.x → V := fun i => ⟨subgroupCuspGenerator V X.x i, subgroupCuspGenerator_mem X.x V hV i⟩
  have h0 : (fun _ => 0) ∈ WeightOneHoms₃ A V := ⟨continuousOn_const, fun _ _ _ _ => by simp, U, U.isOpen,
    fun u hu v hv => ⟨(hU u hu).1 v hv, by simp [padicComplex_galois_smul_zero]⟩⟩
  have hiso : Isometry (AbsoluteGrothendieck.GaussFieldAbelConverse.zc p) :=
    AddMonoidHomClass.isometry_of_norm _ (fun a => AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData.b_iota_norm a)
  have hφ : isContinuousHomToCp p V (fun v : V => AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (l v)) :=
    ⟨hiso.continuous.comp (hl.1.comp_continuous continuous_subtype_val fun v => v.2),
      fun u v => by simp only [Subgroup.coe_mul, hl.2 _ u.2 _ v.2, map_add]⟩
  have hsp := A.ht V hV _ hφ
  generalize hφ0 : (fun v : V => AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (l v)) = φ0 at hsp
  have main : ∀ c : ℂ_[p], ∃ w ∈ WeightOneHoms₃ A V, ∀ i,
      w (y i) = A.per * ((π (c * φ0 (y i)) : openStabilizerSubfieldPadicComplex p) : ℂ_[p]) := by
    refine Submodule.span_induction
      (p := fun (φ : V → ℂ_[p]) _ => ∀ c : ℂ_[p], ∃ w ∈ WeightOneHoms₃ A V, ∀ i,
        w (y i) = A.per * ((π (c * φ (y i)) : openStabilizerSubfieldPadicComplex p) : ℂ_[p]))
      ?_ ?_ ?_ ?_ hsp
    · rintro ψ ⟨hψ, k, H, hH, hk⟩ c
      let Ψ : X.F → ℂ_[p] := fun z => if h : z ∈ V then ψ ⟨z, h⟩ else 0
      have hΨ : ∀ z (h : z ∈ V), Ψ z = ψ ⟨z, h⟩ := fun z h => dif_pos h
      have hΨc : ContinuousOn Ψ V := by
        rw [continuousOn_iff_continuous_restrict]
        exact hψ.1.congr fun z => (hΨ z z.2).symm
      have hΨa : ∀ u ∈ V, ∀ u' ∈ V, Ψ (u * u') = Ψ u + Ψ u' := fun u hu u' hu' => by
        rw [hΨ _ (V.mul_mem hu hu'), hΨ _ hu, hΨ _ hu']; exact hψ.2 ⟨u, hu⟩ ⟨u', hu'⟩
      have hfix : ∀ i, ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ (U : Subgroup (padicAbsGaloisGroup p)) ⊓ H →
          chi p σ ^ k * (σ : padicAbsGaloisGroup p) • ψ (y i) = AbsoluteGrothendieck.GaussFieldAbelConverse.zc p ((A.u σ : ℤ_[p]ˣ) : ℤ_[p]) * ψ (y i) := by
        rintro i σ ⟨h1, h2⟩
        obtain ⟨hu, e1⟩ := hk σ h2 (y i)
        have e2 := (hU σ h1).2 i Ψ hΨc hΨa
        rw [hΨ _ hu, hΨ _ (y i).2] at e2
        exact e1.symm.trans e2
      have hop : IsOpen (((U : Subgroup (padicAbsGaloisGroup p)) ⊓ H ⊓ A.G1 : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
        (U.isOpen.inter hH).inter A.G1_open
      by_cases hk1 : k = 1
      · subst hk1
        obtain ⟨U', hU'⟩ := (π (c * A.per)).2
        refine ⟨fun z => π (c * A.per) * Ψ z, ⟨continuousOn_const.mul hΨc, fun u hu u' hu' => by
          simp only [hΨa u hu u' hu', mul_add], H ⊓ U', hH.inter U'.isOpen, fun u hu v hv => ?_⟩, fun i => ?_⟩
        · obtain ⟨h1, e1⟩ := hk u hu.1 ⟨v, hv⟩
          refine ⟨h1, ?_⟩
          simp only []
          rw [hΨ _ h1, hΨ _ hv, e1, padicComplex_galois_smul_mul, hU' u hu.2, zpow_one]; ring
        · obtain ⟨r, hr, e⟩ := exists_eq_period_mul_fixed p X A (ψ (y i))
            ⟨_, U.isOpen.inter hH, fun σ hσ => by simpa only [zpow_one] using hfix i σ hσ⟩
          simp only []
          rw [hΨ _ (y i).2]
          show _ * ψ (y i) = _
          rw [e, ← mul_assoc c, hπ1 _ hr]
          ring
      · refine ⟨_, h0, fun i => ?_⟩
        rw [eq_zero_of_inertia_weight_ne_zero_tate p X.hyp.1.1 _ hop (1 - k) (by omega) (ψ (y i)) fun σ hσ hI => by
          have e3 : chi p σ ^ k * σ • ψ (y i) = _ := hfix i ⟨σ, hσ.2⟩ hσ.1
          rw [A.u_in _ hI] at e3
          have e4 : chi p σ ^ k * σ • ψ (y i) = chi p σ * ψ (y i) := e3
          have hn := chi_apply_ne_zero p σ
          rw [zpow_sub₀ hn, zpow_one]
          field_simp
          linear_combination e4]
        simp
    · intro c
      exact ⟨_, h0, fun i => by simp⟩
    · intro φ φ' _ _ h h' c
      obtain ⟨w, ⟨a1, a2, W, a3, a4⟩, hw⟩ := h c
      obtain ⟨w', ⟨b1, b2, W', b3, b4⟩, hw'⟩ := h' c
      refine ⟨fun z => w z + w' z, ⟨a1.add b1, fun u hu u' hu' => by
        simp only [a2 u hu u' hu', b2 u hu u' hu']; ring, W ⊓ W', a3.inter b3, fun u hu v hv =>
          ⟨(a4 u hu.1 v hv).1, ?_⟩⟩, fun i => ?_⟩
      · simp only [(a4 u hu.1 v hv).2, (b4 u hu.2 v hv).2, padicComplex_galois_smul_add]; ring
      · simp only [hw, hw', Pi.add_apply, mul_add, map_add, Subfield.coe_add]
    · intro a φ _ h c
      obtain ⟨w, hw, hw'⟩ := h (c * a)
      exact ⟨w, hw, fun i => by rw [hw' i, Pi.smul_apply, smul_eq_mul, mul_assoc]⟩
  obtain ⟨w, hw, hw'⟩ := main 1
  subst hφ0
  refine ⟨w, hw, fun i => (hw' i).trans ?_⟩
  have hK : AbsoluteGrothendieck.GaussFieldAbelConverse.zc p (l (subgroupCuspGenerator V X.x i)) ∈ openStabilizerSubfieldPadicComplex p := ⟨⊤, fun σ _ => padicAbsGalois_smul_algebraMap σ _⟩
  exact congrArg (A.per * ·) ((hπ1 _ hK 1).trans (by rw [hπ0, one_mul]))

end
end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology

theorem bas_main (p : ℕ) [Fact p.Prime] : BasicStatement p := by
  intro X Y A A' U c t y0 π hy h V' V R b' hV' hVV hb'
  have hV : IsOpen (V : Set X.F) := by
    have : (V : Set X.F) = (U : Set X.F) ∩ π ⁻¹' (V' : Set Y.F) := Set.ext hVV
    rw [this]; exact h.2.2.1.isOpen_inter_preimage h.1 hV'
  have hVc := V.isClosed_of_isOpen hV
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : CompactSpace V := isCompact_iff_compactSpace.mp hVc.isCompact
  have hVU : V ≤ U := fun v hv => ((hVV v).1 hv).1
  obtain ⟨q, f, hf0, hf, hfu⟩ := exists_coset_representatives_with_one U V
  let πV : V →* V' := MonoidHom.mk' (fun v => ⟨π v, ((hVV v).1 v.2).2⟩) fun v v' =>
    Subtype.ext (h.2.2.2.1 v (hVU v.2) v' (hVU v'.2))
  have hπc : Continuous πV :=
    (h.2.2.1.comp_continuous continuous_subtype_val fun v : V => hVU v.2).subtype_mk _
  have hπs : Function.Surjective πV := fun γ => by
    obtain ⟨u, hu, e⟩ := h.2.2.2.2.1 γ
    exact ⟨⟨u, (hVV u).2 ⟨hu, e ▸ γ.2⟩⟩, Subtype.ext e⟩
  have hz : ∀ k, f k * y0 * (f k)⁻¹ ∈ U ∧ π (f k * y0 * (f k)⁻¹) = 1 := fun k =>
    mem_and_proj_eq_one_of_mem_cyc_conj h (hf k) (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.mem_cyc_self₃ _)
  let z : Fin (q + 1) → V := fun k => ⟨f k * y0 * (f k)⁻¹, (hVV _).2 ⟨(hz k).1, (hz k).2 ▸ V'.one_mem⟩⟩
  have hπz : ∀ k, πV (z k) = 1 := fun k => Subtype.ext (hz k).2
  choose a ha using fun i => hπs (b' i)
  obtain ⟨h0, a0, ha0⟩ := X.hyp.1.2.2.2.1
  obtain ⟨h1, a1, ha1, -⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p X.hyp.1.2.2.1 a0 ha0 V hV
  refine ⟨q, f, Fin.append a z, hV, isFreeProPBasis_of_exists_character_apply_eq p V a1 ha1 _ ?_ ?_, fun i => ?_, fun k => ?_, hf0, hf, hfu⟩
  · intro P _ _ hP T hT hb
    have hTa : ∀ i, T (a i) = 1 := fun i => by simpa using hb (Fin.castAdd (q + 1) i)
    have hTz : ∀ k, T (z k) = 1 := fun k => by simpa using hb (Fin.natAdd R k)
    have hS : IsClosed ((T.ker.map V.subtype : Subgroup X.F) : Set X.F) :=
      hVc.isClosedMap_subtype_val _ (hT.isClosed_fiber 1)
    have hker : πV.ker ≤ T.ker := fun v hv => by
      have h2 := (h.2.2.2.2.2.1 v (hVU v.2)).1 (congrArg Subtype.val hv)
      have h3 := Subgroup.topologicalClosure_minimal _ (t := T.ker.map V.subtype) (by
        rw [Subgroup.closure_le]
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨k, hk, -⟩ := hfu u hu
        refine ⟨⟨_, hk⟩ * z k * ⟨_, hk⟩⁻¹, ?_, ?_⟩
        · show T _ = 1
          rw [map_mul, map_mul, hTz, map_inv, mul_one, mul_inv_cancel]
        · show u * (f k)⁻¹ * (f k * y0 * (f k)⁻¹) * (u * (f k)⁻¹)⁻¹ = _
          group) hS h2
      obtain ⟨w, hw, e⟩ := h3
      rwa [← (Subtype.ext e : w = v)]
    let T' : V' →* P := πV.liftOfRightInverse _ (Function.rightInverse_surjInv hπs) ⟨T, hker⟩
    have hT' : ∀ v, T' (πV v) = T v := fun v => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ v
    have hq : IsQuotientMap πV := hπc.isClosedMap.isQuotientMap hπc hπs
    have hlc : IsLocallyConstant T' := fun s => by
      rw [← hq.isOpen_preimage]
      have : πV ⁻¹' (T' ⁻¹' s) = T ⁻¹' s := by ext v; simp [hT']
      rw [this]; exact hT s
    have h4 : T' = 1 := (hb' P hP fun _ => 1).unique ⟨hlc, fun i => by rw [← ha, hT', hTa]⟩
      ⟨IsLocallyConstant.const 1, fun _ => rfl⟩
    ext v
    rw [← hT', h4]; rfl
  · intro α
    let φ : ℤ_[p] →+* ZMod p := (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p)).comp (PadicInt.toZModPow 1)
    obtain ⟨l, hl, hlz⟩ := exists_hom_prescribed_on_cusp_conjugates hy h hV hVV f hf
      (fun k k' hk => (hfu (f k) (hf k)).unique (by simp) hk)
      fun k => (((α (Fin.natAdd R k)).toAdd.val : ℕ) : ℤ_[p])
    let T1 : V →* Multiplicative (ZMod p) := (AddMonoidHom.toMultiplicative φ.toAddMonoidHom).comp (isHomToMultiplicative p hl)
    have hT1 : IsLocallyConstant T1 :=
      ((AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ p 1).comp_continuous
        (hl.1.comp_continuous continuous_subtype_val fun v : V => v.2)).comp
        fun s => Multiplicative.ofAdd (ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) s)
    have hT1z : ∀ k, T1 (z k) = α (Fin.natAdd R k) := fun k => by
      show Multiplicative.ofAdd (φ (l (f k * y0 * (f k)⁻¹))) = _
      rw [hlz, map_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
    obtain ⟨T2, ⟨h2, h3⟩, -⟩ := hb' _ (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.isPGroup_multiplicative_zmod_prime₂ p) fun i => α (Fin.castAdd (q + 1) i) / T1 (a i)
    refine ⟨T1 * T2.comp πV, hT1.mul (h2.comp_continuous hπc), fun i => ?_⟩
    refine Fin.addCases (fun i => ?_) (fun k => ?_) i
    · simp [ha, h3]
    · simp [hπz, hT1z]
  · rw [Fin.append_left]; exact congrArg Subtype.val (ha i)
  · rw [Fin.append_right]

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

theorem open_subgroup_fixes_cusps (p : ℕ) [Fact p.Prime] : Cus_Cut p := by
  intro X A V hV
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hp := X.hyp.1.1
  have hP := X.hyp.1.2.2.1
  have hM := X.hyp.2.1
  refine ⟨fun c c' t t' d => cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p hp hP hM c c' t t' d, ?_⟩
  let e := (Fintype.equivFin (subgroupCusps V X.x)).symm
  refine ⟨_, fun k => (e k).1, fun k => subgroupCuspConjugator V X.x (e k), fun c0 t0 => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi, hu⟩ := existsUnique_subgroupCusp_doubleCoset V X.x hV c0 t0
    refine ⟨e.symm i, by simpa using hi, fun k hk => ?_⟩
    rw [← hu (e k) hk, Equiv.symm_apply_apply]
  · have hy' : ∀ k, y k = subgroupCuspGenerator V X.x (e k) := hy
    refine ⟨fun k => by rw [hy']; exact cyc_y X.x V hV (e k), fun l hl => ?_, fun r hr => ?_⟩
    · simp only [hy']
      rw [e.sum_comp fun i => l (subgroupCuspGenerator V X.x i)]
      exact sum_isHom_subgroupCuspGenerator_eq_zero p V X.x hV hM hl
    · obtain ⟨l, hl, hlr⟩ := exists_isHom_subgroupCuspGenerator_eq_of_sum_zero p V hp hP X.hyp.1.2.2.2.1 hM hV (fun i => r (e.symm i))
        (by rw [e.symm.sum_comp r]; exact hr)
      have h1 : ∀ k, l (y k) = r k := fun k => by rw [hy', hlr, Equiv.symm_apply_apply]
      obtain ⟨w, hw, hw'⟩ := exists_weightOneHom_cusp_eq_period_mul p X A V hV l hl
      exact ⟨⟨l, hl, h1⟩, w, hw, fun k => by rw [← h1, hy', hw']⟩

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.CP
end
