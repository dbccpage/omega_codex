import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.CuspClassInvariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.CappedGroups.Data

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Topology Filter

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X)

theorem act_conj_cuspPadicPower_eq_conj_near_one_atEveryPrime (hCus : Cus_Cut_atEveryPrime p) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) (c : Fin X.n) (s : X.F)
    (μ : ℤ_[p]) (hz : s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ ∈ W)
    (hz1 : s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ ≠ 1) :
    ∃ O : Set (padicAbsGaloisGroup p), IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O →
      ∃ w ∈ W, A.ρ1 σ (s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) =
        w * (s * gmEAtEveryPrime A c (Multiplicative.ofAdd (μ * ((A.u σ : ℤ_[p]ˣ) : ℤ_[p]))) * s⁻¹) *
          w⁻¹ := by
  obtain ⟨hmal, N, cc, tt, hcov, hy⟩ := hCus X A W hW
  have hEc := continuous_cuspPadicPower_atEveryPrime A c
  have hE1 := cuspPadicPower_one_atEveryPrime A c
  have hEm : ∀ ν, gmEAtEveryPrime A c (Multiplicative.ofAdd ν) ∈ Cyc (X.x c) := padicHom_apply_mem_procyclic _ hEc _ hE1
  have hcomm : ∀ a b, a ∈ Cyc (X.x c) → b ∈ Cyc (X.x c) → b * a = a * b :=
    fun a b ha hb => mul_comm_of_mem_procyclic₄ _ hEc _ hE1 hb ha
  let yy : Fin N → X.F := fun i =>
    (tt i * X.x (cc i) * (tt i)⁻¹) ^ W.relIndex (Cyc (tt i * X.x (cc i) * (tt i)⁻¹))
  have hcyc := (hy yy fun i => rfl).1
  let Dset : Fin N → Set X.F := fun i =>
    (fun q : X.F × X.F => q.1 * q.2 * q.1⁻¹) '' ((W : Set X.F) ×ˢ (Cyc (yy i) : Set X.F))
  have hDc : ∀ i, IsClosed (Dset i) := fun i =>
    (((Subgroup.isClosed_of_isOpen _ hW).isCompact.prod (cyc_closed _).isCompact).image
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)).isClosed
  obtain ⟨i0, ⟨hi0c, v0, hv0, a0, ha0, hs0⟩, hi0u⟩ := hcov c s
  let Bad : Set X.F := ⋃ i, ⋃ (_ : i ≠ i0), Dset i
  have hBad : IsClosed Bad := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hDc i
  have hclass : ∀ i (r a : X.F), a ∈ Cyc (X.x c) → r * a * r⁻¹ ∈ Dset i → r * a * r⁻¹ ≠ 1 →
      cc i = c ∧ ∃ w ∈ W, ∃ b ∈ Cyc (X.x c), r = w * tt i * b := by
    rintro i r a ha ⟨⟨w, a'⟩, ⟨hw, ha'⟩, hd⟩ hd1
    simp only at hd
    have ha'' : a' ∈ Cyc (tt i * X.x (cc i) * (tt i)⁻¹) := by
      have := ha'
      rw [SetLike.mem_coe, hcyc i] at this
      exact this.1
    have h1 : r * a * r⁻¹ ∈ Cyc ((w * tt i) * X.x (cc i) * (w * tt i)⁻¹) := by
      rw [← hd]
      have := cyc_conj_mem w ha''
      rwa [show w * (tt i * X.x (cc i) * (tt i)⁻¹) * w⁻¹ = (w * tt i) * X.x (cc i) * (w * tt i)⁻¹ by group]
        at this
    have h2 : r * a * r⁻¹ ∈ Cyc (r * X.x c * r⁻¹) := cyc_conj_mem r ha
    obtain ⟨hcc, hb⟩ := hmal (cc i) c (w * tt i) r _ hd1 h1 h2
    refine ⟨hcc, w, hw, (w * tt i)⁻¹ * r, hcc ▸ hb, by group⟩
  have hzBad : s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ ∉ Bad := by
    intro hb
    simp only [Bad, Set.mem_iUnion] at hb
    obtain ⟨i, hi, hiD⟩ := hb
    obtain ⟨hcc, w, hw, b, hb, hsb⟩ := hclass i s _ (hEm μ) hiD hz1
    exact hi (hi0u i ⟨hcc, w, hw, b, hb, hsb⟩)
  have hcz : Continuous fun σ : A.G1 => A.ρ1 σ (s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) :=
    A.cont.comp (continuous_id.prodMk continuous_const)
  have hnh : (W : Set X.F) ∩ Badᶜ ∈ 𝓝 (A.ρ1 1 (s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹)) := by
    rw [A.ρ_one, MulAut.one_apply]
    exact (hW.inter hBad.isOpen_compl).mem_nhds ⟨hz, hzBad⟩
  have hev := hcz.continuousAt.preimage_mem_nhds hnh
  apply exists_open_nhds_one_of_eventually_atEveryPrime A
  filter_upwards [hev] with σ hσ
  have hσW : A.ρ1 σ (s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) ∈ W := hσ.1
  have hσB : A.ρ1 σ (s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) ∉ Bad := hσ.2
  obtain ⟨t, ht⟩ := exists_act_cuspPadicPower_eq_conj_atEveryPrime A σ c
  have hρz : A.ρ1 σ (s * gmEAtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) =
      (A.ρ1 σ s * t) * gmEAtEveryPrime A c (Multiplicative.ofAdd (μ * ((A.u σ : ℤ_[p]ˣ) : ℤ_[p]))) *
        (A.ρ1 σ s * t)⁻¹ := by
    rw [map_mul, map_mul, map_inv, ht μ]
    group
  have hEa := hEm (μ * ((A.u σ : ℤ_[p]ˣ) : ℤ_[p]))
  generalize A.ρ1 σ s * t = r at hρz
  generalize gmEAtEveryPrime A c (Multiplicative.ofAdd (μ * ((A.u σ : ℤ_[p]ˣ) : ℤ_[p]))) = a at hρz hEa ⊢
  rw [hρz] at hσW hσB ⊢
  obtain ⟨i1, ⟨hi1c, v1, hv1, a1, ha1, hr1⟩, -⟩ := hcov c r
  have hra := conj_eq_conj_conj_of_commute hr1 (hcomm a a1 hEa ha1)
  have hin : r * a * r⁻¹ ∈ Dset i1 := by
    refine ⟨(v1, tt i1 * a * (tt i1)⁻¹), ⟨hv1, ?_⟩, hra.symm⟩
    rw [SetLike.mem_coe, hcyc i1]
    refine ⟨?_, ?_⟩
    · have := cyc_conj_mem (tt i1) hEa
      rwa [← hi1c] at this
    · have : tt i1 * a * (tt i1)⁻¹ = v1⁻¹ * (r * a * r⁻¹) * v1 := by rw [hra]; group
      rw [this]
      exact W.mul_mem (W.mul_mem (W.inv_mem hv1) hσW) hv1
  have hi1 : i1 = i0 := by
    by_contra hne
    exact hσB (Set.mem_iUnion.2 ⟨i1, Set.mem_iUnion.2 ⟨hne, hin⟩⟩)
  subst hi1
  have hsa := conj_eq_conj_conj_of_commute hs0 (hcomm a a0 hEa ha0)
  refine ⟨v1 * v0⁻¹, W.mul_mem hv1 (W.inv_mem hv0), ?_⟩
  rw [hra, hsa]
  group

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 Pointwise

noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GmDatAtEveryPrime
open AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM.GmDat
variable (D : GmDatAtEveryPrime p)

theorem gm_mem_S (b : Fin (D.m + 1)) : b ∈ D.gm_S ↔ b = Fin.last D.m := by
  constructor
  · intro hb
    by_contra hne
    exact hb ⟨b.castPred hne, Fin.castSucc_castPred b hne⟩
  · rintro rfl ⟨i, hi⟩
    exact Fin.castSucc_ne_last i hi

def closedCuspConjugatesSubgroup : Subgroup D.X.F := (Subgroup.closure {z | ∃ f ∈ D.U, z = f * D.y0 * f⁻¹}).topologicalClosure

theorem isClosed_closedCuspConjugatesSubgroup : IsClosed (D.closedCuspConjugatesSubgroup : Set D.X.F) := Subgroup.isClosed_topologicalClosure _

theorem closedCuspConjugatesSubgroup_le {W : Subgroup D.X.F} (hW : IsClosed (W : Set D.X.F)) (h : ∀ f ∈ D.U, f * D.y0 * f⁻¹ ∈ W) :
    D.closedCuspConjugatesSubgroup ≤ W :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun _ ⟨f, hf, e⟩ => e ▸ h f hf) hW

theorem conj_mem_closedCuspConjugatesSubgroup (f : D.X.F) (hf : f ∈ D.U) (k : D.X.F) (hk : k ∈ D.closedCuspConjugatesSubgroup) : f * k * f⁻¹ ∈ D.closedCuspConjugatesSubgroup := by
  let φ : D.X.F →* D.X.F := (MulAut.conj f).toMonoidHom
  have hφ : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  let C := Subgroup.closure {z | ∃ f ∈ D.U, z = f * D.y0 * f⁻¹}
  have hC : C.map φ ≤ C := by
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨z, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨f * g, D.U.mul_mem hf hg, by simp [φ, MulAut.conj_apply, mul_assoc]⟩
  have hk' : k ∈ closure (C : Set D.X.F) := by
    have : k ∈ (C.topologicalClosure : Set D.X.F) := hk
    rwa [Subgroup.topologicalClosure_coe] at this
  have := map_mem_closure hφ hk' (fun z hz => hC ⟨z, hz, rfl⟩)
  show φ k ∈ (C.topologicalClosure : Set D.X.F)
  rw [Subgroup.topologicalClosure_coe]
  exact this

theorem last_cusp_mem_closedCuspConjugatesSubgroup : (D.y (Fin.last D.m) : D.X.F) ∈ D.closedCuspConjugatesSubgroup := by
  have h1 : (D.y (Fin.last D.m) : D.X.F) ∈ Cyc (D.v * D.y0 * D.v⁻¹) := D.hlast ▸ mem_procyclic_self₃ _
  refine procyclic_le_of_isClosed₂ D.isClosed_closedCuspConjugatesSubgroup ?_ h1
  exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨D.v, D.hv, rfl⟩)

theorem gm_ker (u : D.X.F) (hu : u ∈ D.U) : D.cappedQuotientProjection u = 1 ↔
    u ∈ (Subgroup.closure {z | ∃ f ∈ D.U, z = f * D.y0 * f⁻¹}).topologicalClosure := by
  have hUc : IsClosed (D.U : Set D.X.F) := Subgroup.isClosed_of_isOpen _ D.hU
  rw [show D.cappedQuotientProjection u = ((⟨u, hu⟩ : D.U) : D.gm_Q) from D.cappedQuotientProjection_coe ⟨u, hu⟩, QuotientGroup.eq_one_iff]
  show (⟨u, hu⟩ : D.U) ∈ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N D.y D.gm_S ↔ u ∈ D.closedCuspConjugatesSubgroup
  rw [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_N_mem]
  constructor
  · intro h
    by_contra hnu
    let KU : Subgroup D.U := D.closedCuspConjugatesSubgroup.comap D.U.subtype
    have hKUc : IsClosed (KU : Set D.U) := D.isClosed_closedCuspConjugatesSubgroup.preimage continuous_subtype_val
    have hKUn : KU.Normal := ⟨fun k hk g => D.conj_mem_closedCuspConjugatesSubgroup g g.2 k hk⟩
    have hO : IsOpen {g : D.U | (⟨u, hu⟩ : D.U) * g ∉ (KU : Set D.U)} :=
      hKUc.isOpen_compl.preimage (continuous_const.mul continuous_id)
    have h1 : (1 : D.U) ∈ {g : D.U | (⟨u, hu⟩ : D.U) * g ∉ (KU : Set D.U)} := by
      show (⟨u, hu⟩ : D.U) * 1 ∉ KU
      rw [mul_one]
      exact hnu
    obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1
    let W : Subgroup D.U := KU ⊔ M.toSubgroup
    have hMn : M.toSubgroup.Normal := M.isNormal'
    have hWo : IsOpen (W : Set D.U) := Subgroup.isOpen_mono le_sup_right M.isOpen'
    have hWn : W.Normal := Subgroup.sup_normal _ _
    have hWy : ∀ b ∈ D.gm_S, D.y b ∈ W := by
      intro b hb
      rw [D.gm_mem_S] at hb
      subst hb
      exact le_sup_left (a := KU) D.last_cusp_mem_closedCuspConjugatesSubgroup
    have hmem := h W hWo hWn hWy
    have : (⟨u, hu⟩ : D.U) ∈ ((KU : Set D.U) * (M.toSubgroup : Set D.U)) := by
      rw [← Subgroup.mul_normal]
      exact hmem
    obtain ⟨k, hk, n, hn, hkn⟩ := this
    have hn' : n⁻¹ ∈ M.toSubgroup := M.toSubgroup.inv_mem hn
    have := hM hn'
    apply this
    show (⟨u, hu⟩ : D.U) * n⁻¹ ∈ KU
    rw [← hkn, mul_inv_cancel_right]
    exact hk
  · intro h W hWo hWn hWy
    have hWc : IsClosed ((W.map D.U.subtype : Subgroup D.X.F) : Set D.X.F) := by
      rw [Subgroup.coe_map]
      have hWc0 : IsClosed (W : Set D.U) := Subgroup.isClosed_of_isOpen _ hWo
      exact hUc.isClosedEmbedding_subtypeVal.isClosedMap _ hWc0
    have hyl : (D.y (Fin.last D.m) : D.X.F) ∈ W.map D.U.subtype :=
      ⟨_, hWy _ ((D.gm_mem_S _).2 rfl), rfl⟩
    have hconj : ∀ f ∈ D.U, ∀ z ∈ W.map D.U.subtype, f * z * f⁻¹ ∈ W.map D.U.subtype := by
      rintro f hf _ ⟨w, hw, rfl⟩
      exact ⟨⟨f, hf⟩ * w * ⟨f, hf⟩⁻¹, hWn.conj_mem w hw _, rfl⟩
    have hvy : D.v * D.y0 * D.v⁻¹ ∈ W.map D.U.subtype := by
      have : D.v * D.y0 * D.v⁻¹ ∈ Cyc (D.y (Fin.last D.m) : D.X.F) := D.hlast ▸ mem_procyclic_self₃ _
      exact procyclic_le_of_isClosed₂ hWc hyl this
    have hy0 : D.y0 ∈ W.map D.U.subtype := by
      have := hconj D.v⁻¹ (D.U.inv_mem D.hv) _ hvy
      simpa [mul_assoc] using this
    have hle := D.closedCuspConjugatesSubgroup_le hWc fun f hf => hconj f hf _ hy0
    obtain ⟨w, hw, hwu⟩ := hle h
    have : w = ⟨u, hu⟩ := Subtype.ext hwu
    exact this ▸ hw

end GmDatAtEveryPrime

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_subgroup_separating_cusp_double_cosets_atEveryPrime (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F)
    (hne : Cyc (t * X.x c * t⁻¹) ≠ Cyc (X.x c0)) :
    ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ (c = c0 → ∀ n ∈ N, n * t ∉ Cyc (X.x c0)) ∧
      ∃ (c1 : Fin X.n) (s : Fin 4 → X.F), ∀ j k : Fin 4, ∀ u ∈ N, ∀ a ∈ Cyc (X.x c1), s k = u * s j * a → j = k := by
  have h1 : ∃ N : Subgroup X.F, IsOpen (N : Set X.F) ∧ (c = c0 → ∀ n ∈ N, n * t ∉ Cyc (X.x c0)) := by
    by_cases hc : c = c0
    · subst hc
      have ht : t ∉ Cyc (X.x c) := by
        intro ht
        apply hne
        rw [mul_comm_of_mem_procyclic₄ _ (continuous_cuspPadicPower_atEveryPrime A c) _ (cuspPadicPower_one_atEveryPrime A c) ht (mem_procyclic_self₃ _), mul_inv_cancel_right]
      have hO : IsOpen {n : X.F | n * t ∉ (Cyc (X.x c) : Set X.F)} :=
        (cyc_closed _).isOpen_compl.preimage (continuous_id.mul continuous_const)
      obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO (by simpa using ht)
      exact ⟨M.toSubgroup, M.isOpen', fun _ n hn => hM hn⟩
    · exact ⟨⊤, isOpen_univ, fun h => absurd h hc⟩
  obtain ⟨N1, hN1, hN1t⟩ := h1
  obtain ⟨τ, c1, a, hτ, hτx, hτa⟩ := exists_hom_zmod_sq_trivial_at_cusp X.α X.β X.x X.hyp.2.1
  have hk : IsOpen (τ.ker : Set X.F) := hτ {1}
  refine ⟨N1 ⊓ τ.ker, hN1.inter hk, fun h n hn => hN1t h n hn.1, c1, fun j => a ^ (j : ℕ), ?_⟩
  intro j k u hu b hb h
  have hb' : τ b = 1 := procyclic_le_of_isClosed₂ (W := τ.ker) (Subgroup.isClosed_of_isOpen _ hk) hτx hb
  have hu' : τ u = 1 := hu.2
  have h2 := congrArg τ h
  simp only [map_mul, map_pow, hb', hu', hτa, one_mul, mul_one, ← ofAdd_nsmul, nsmul_one] at h2
  have h3 : ((k : ℕ) : ZMod (p ^ 2)) = ((j : ℕ) : ZMod (p ^ 2)) := Multiplicative.ofAdd.injective h2
  have h4 : 4 ≤ p ^ 2 := by
    have := (Fact.out : p.Prime).two_le
    nlinarith
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  exact Fin.ext h3.symm

theorem exists_ne_one_mem_cusp_group_inf_atEveryPrime (hCus : Cus_Cut_atEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (U : Subgroup X.F) (hU : IsOpen (U : Set X.F))
    (c1 : Fin X.n) (s : Fin 4 → X.F)
    (hs : ∀ j k : Fin 4, ∀ u ∈ U, ∀ a ∈ Cyc (X.x c1), s k = u * s j * a → j = k) (c : Fin X.n) (r : X.F) :
    ∃ d : X.F, d ≠ 1 ∧ d ∈ Cyc (r * X.x c * r⁻¹) ⊓ U := by
  classical
  obtain ⟨-, N, cc, tt, hcov, hy⟩ := hCus X A U hU
  obtain ⟨hcyc, -, hl⟩ := hy _ fun i => rfl
  obtain ⟨i, ⟨hi, v, hv, a, ha, hr⟩, -⟩ := hcov c r
  have hj : ∃ j, j ≠ i := by
    by_contra h
    push Not at h
    obtain ⟨i0, ⟨-, v0, hv0, a0, ha0, h0⟩, -⟩ := hcov c1 (s 0)
    obtain ⟨i1, ⟨-, v1, hv1, a1, ha1, h1⟩, -⟩ := hcov c1 (s 1)
    rw [h i0] at h0
    rw [h i1] at h1
    have := hs 0 1 (v1 * v0⁻¹) (U.mul_mem hv1 (U.inv_mem hv0)) (a0⁻¹ * a1)
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha0) ha1) (by rw [h0, h1]; group)
    exact absurd this (by decide)
  obtain ⟨j, hj⟩ := hj
  obtain ⟨⟨l, hlh, hlv⟩, -⟩ := hl (Pi.single i 1 - Pi.single j 1) (by simp [Finset.sum_sub_distrib])
  have hli := hlv i
  have hm := mem_procyclic_self₃ ((tt i * X.x (cc i) * (tt i)⁻¹) ^ U.relIndex (Cyc (tt i * X.x (cc i) * (tt i)⁻¹)))
  rw [hcyc i] at hm
  generalize (tt i * X.x (cc i) * (tt i)⁻¹) ^ U.relIndex (Cyc (tt i * X.x (cc i) * (tt i)⁻¹)) = y at hli hm
  subst hi
  refine ⟨v * y * v⁻¹, fun h => ?_, ?_, U.mul_mem (U.mul_mem hv hm.2) (U.inv_mem hv)⟩
  · have hy1 : y = 1 := by simpa using h
    have h0 := hlh.2 1 U.one_mem 1 U.one_mem
    rw [mul_one] at h0
    rw [hy1, left_eq_add.1 h0] at hli
    simp [Pi.single_eq_of_ne hj.symm] at hli
  · rw [conj_eq_conj_conj_of_commute hr (mul_comm_of_mem_procyclic₄ _ (continuous_cuspPadicPower_atEveryPrime A _) _ (cuspPadicPower_one_atEveryPrime A _) ha (mem_procyclic_self₃ _))]
    exact cyc_conj_mem v hm.1

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GmDatAtEveryPrime
open AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM.GmDat
variable (D : GmDatAtEveryPrime p)

theorem gm_cusp (γ : D.gm_Q) : γ ∈ Cusp (fun a : Fin D.m => D.cappedQuotientHom (D.y a.castSucc)) ↔
    ∃ u ∈ D.U, u ∈ Cusp D.X.x ∧ D.cappedQuotientProjection u = γ := by
  constructor
  · rintro ⟨a, t, h⟩
    obtain ⟨s, rfl⟩ := D.cappedQuotientHom_surjective t
    rw [← map_inv, ← map_mul, ← map_mul] at h
    obtain ⟨z, hz, rfl⟩ := exists_mem_procyclic_map_eq D.cappedQuotientHom D.continuous_cappedQuotientHom h
    refine ⟨z, z.2, ?_, D.cappedQuotientProjection_coe z⟩
    obtain ⟨c, r, hr⟩ := D.hCO.1 a.castSucc
    have h1 : (z : D.X.F) ∈ Cyc ((s : D.X.F) * D.y a.castSucc * (s : D.X.F)⁻¹) := by
      have h0 := map_mem_procyclic_map₃ D.U.subtype continuous_subtype_val hz
      rw [map_mul, map_mul, map_inv] at h0
      exact h0
    have h2 : (D.y a.castSucc : D.X.F) ∈ Cyc (r * D.X.x c * r⁻¹) := by
      have := mem_procyclic_self₃ (D.y a.castSucc : D.X.F)
      rw [hr] at this
      exact this.1
    have h3 := cyc_conj_mem (s : D.X.F) h2
    refine ⟨c, s * r, ?_⟩
    rw [show (s : D.X.F) * r * D.X.x c * ((s : D.X.F) * r)⁻¹ = s * (r * D.X.x c * r⁻¹) * (s : D.X.F)⁻¹ by group]
    exact procyclic_le_of_isClosed₂ (cyc_closed _) h3 h1
  · rintro ⟨u, hu, ⟨c, t, h⟩, rfl⟩
    obtain ⟨e, v, hv, hev⟩ := D.hCO.2 c t
    have h1 : u ∈ Cyc (D.U.subtype (⟨v, hv⟩ * D.y e * ⟨v, hv⟩⁻¹)) := by
      show u ∈ Cyc (v * D.y e * v⁻¹)
      rw [← hev]
      exact ⟨h, hu⟩
    obtain ⟨z, hz, rfl⟩ := exists_mem_procyclic_map_eq D.U.subtype continuous_subtype_val h1
    have h2 := map_mem_procyclic_map₃ D.cappedQuotientHom D.continuous_cappedQuotientHom hz
    rw [map_mul, map_mul, map_inv] at h2
    have h3 : D.cappedQuotientProjection (D.U.subtype z) = D.cappedQuotientHom z := D.cappedQuotientProjection_coe z
    rw [h3]
    by_cases he : e ∈ Set.range (Fin.castSucc : Fin D.m → Fin (D.m + 1))
    · obtain ⟨a, rfl⟩ := he
      exact ⟨a, _, h2⟩
    · rw [D.gm_hkill e he, mul_one, mul_inv_cancel] at h2
      exact ⟨D.e1, 1, procyclic_le_of_isClosed₂ (cyc_closed _) (Subgroup.one_mem _) h2⟩

end GmDatAtEveryPrime

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_marking_with_last_cusp_conj_atEveryPrime (hCus : Cus_Cut_atEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (c0 c : Fin X.n) (t : X.F) (U : Subgroup X.F)
    (hU : IsOpen (U : Set X.F)) (hN : c = c0 → ∀ n ∈ U, n * t ∉ Cyc (X.x c0)) (c1 : Fin X.n) (s : Fin 4 → X.F)
    (hs : ∀ j k : Fin 4, ∀ u ∈ U, ∀ a ∈ Cyc (X.x c1), s k = u * s j * a → j = k) (y0 : X.F)
    (hy0 : Cyc y0 = Cyc (t * X.x c * t⁻¹) ⊓ U) :
    ∃ (g' m : ℕ) (α' β' : Fin g' → U) (y : Fin (m + 1) → U), MarkSys p α' β' y ∧ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x U y ∧
      (∃ v ∈ U, Cyc (y (Fin.last m) : X.F) = Cyc (v * y0 * v⁻¹)) ∧ 3 ≤ m ∧ (∀ e, (y e : X.F) ≠ 1) ∧
      ∃ e1 : Fin m, (y e1.castSucc : X.F) ∈ Cyc (X.x c0) := by
  obtain ⟨g', m, α', β', y, h1, ⟨h2, h3⟩, h4⟩ := exists_markSys_last_cusp_eq_inf_atEveryPrime X c t U hU
  have hmal := (hCus X A U hU).1
  have hne : ∀ e, (y e : X.F) ≠ 1 := by
    intro e he
    obtain ⟨c', r, hr⟩ := h2 e
    obtain ⟨d, hd1, hd⟩ := exists_ne_one_mem_cusp_group_inf_atEveryPrime hCus X A U hU c1 s hs c' r
    rw [← hr, he] at hd
    exact hd1 (procyclic_le_of_isClosed₂ (W := ⊥) (by simp) (Subgroup.one_mem _) hd)
  have hin : ∀ (e : Fin (m + 1)) (c' : Fin X.n) (r v : X.F),
      Cyc (r * X.x c' * r⁻¹) ⊓ U = Cyc (v * y e * v⁻¹) → (y e : X.F) ∈ Cyc (v⁻¹ * r * X.x c' * (v⁻¹ * r)⁻¹) := by
    intro e c' r v h
    have := mem_procyclic_self₃ (v * y e * v⁻¹)
    rw [← h] at this
    simpa [mul_assoc] using cyc_conj_mem v⁻¹ this.1
  have hm : 3 ≤ m := by
    choose e v hv h using fun j => h3 c1 (s j)
    have hinj : Function.Injective e := by
      intro j k hjk
      have b1 := hin _ _ _ _ (h j)
      have b2 := hin _ _ _ _ (h k)
      rw [← hjk] at b2
      exact hs j k (v k * (v j)⁻¹) (U.mul_mem (hv k) (U.inv_mem (hv j))) _
        (hmal _ _ _ _ _ (hne _) b1 b2).2 (by group)
    have := Fintype.card_le_of_injective e hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨e, v, hv, h⟩ := h3 c0 1
  have hel : e ≠ Fin.last m := by
    rintro rfl
    have b1 := hin _ _ _ _ h
    have b2 := mem_procyclic_self₃ (y (Fin.last m) : X.F)
    rw [h4] at b2
    obtain ⟨hc, hb⟩ := hmal _ _ _ _ _ (hne _) b1 b2.1
    exact hN hc.symm v hv (by simpa using hb)
  refine ⟨g', m, _, _, _, markSys_conj α' β' y h1 ⟨v, hv⟩, ⟨fun e' => ?_, fun c' r => ?_⟩, ⟨v, hv, ?_⟩, hm,
    fun e' he => hne e' ?_, e.castPred hel, ?_⟩
  · obtain ⟨c', r, hr⟩ := h2 e'
    refine ⟨c', v * r, ?_⟩
    show Cyc (v * y e' * v⁻¹) = _
    rw [procyclic_conj_eq_inf hv hr]
    congr 2
    group
  · obtain ⟨e', w, hw, h'⟩ := h3 c' r
    refine ⟨e', w * v⁻¹, U.mul_mem hw (U.inv_mem hv), ?_⟩
    show _ = Cyc (w * v⁻¹ * (v * y e' * v⁻¹) * (w * v⁻¹)⁻¹)
    rw [h']
    congr 1
    group
  · show Cyc (v * y (Fin.last m) * v⁻¹) = _
    rw [procyclic_conj_eq_inf hv h4, procyclic_conj_eq_map y0 v, hy0, ← h4, ← procyclic_conj_eq_map, procyclic_conj_eq_inf hv h4]
  · have : v * y e' * v⁻¹ = 1 := he
    simpa using this
  · rw [Fin.castSucc_castPred]
    have := mem_procyclic_self₃ (v * y e * v⁻¹)
    rw [← h] at this
    have h5 := this.1
    rw [one_mul, inv_one, mul_one] at h5
    exact h5

end

end AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GM

end
