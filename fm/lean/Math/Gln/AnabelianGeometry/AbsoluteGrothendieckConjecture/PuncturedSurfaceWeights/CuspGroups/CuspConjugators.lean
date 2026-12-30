import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]


section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]

theorem grp_loc_ext (f : F ≃* F) (hf : Continuous f) (e : Multiplicative ℤ_[p] →* F)
    (he : Continuous e) (k : ℤ_[p]) (s : F)
    (h : f (e (Multiplicative.ofAdd 1)) = s * e (Multiplicative.ofAdd k) * s⁻¹) :
    ∀ a : ℤ_[p], f (e (Multiplicative.ofAdd a)) = s * e (Multiplicative.ofAdd (k * a)) * s⁻¹ := by
  let f2 : Multiplicative ℤ_[p] →* F :=
    { toFun := fun u => s * e (padicMulHom p k u) * s⁻¹
      map_one' := by simp
      map_mul' := fun u v => by simp only [map_mul]; group }
  have hf2 : Continuous f2 :=
    (continuous_const.mul (he.comp (padicMulHom_cont p k))).mul continuous_const
  have key := padicInt_hom_ext_one p (f.toMonoidHom.comp e) f2 (hf.comp he) hf2 (by
    show f (e (Multiplicative.ofAdd 1)) = s * e (padicMulHom p k (Multiplicative.ofAdd 1)) * s⁻¹
    rw [padicMulHom_apply₂, toAdd_ofAdd, mul_one]
    exact h)
  intro a
  have h2 := key (Multiplicative.ofAdd a)
  exact h2
end

theorem grp_loc_chi_one {H0 : Subgroup (padicInertiaSubgroup p)} : inertiaCyclotomicCharVal p ((1 : H0) : padicInertiaSubgroup p) = 1 := by
  simp [inertiaCyclotomicCharVal]

theorem grp_loc_chi_mul {H0 : Subgroup (padicInertiaSubgroup p)} (σ τ : H0) :
    inertiaCyclotomicCharVal p ((σ * τ : H0) : padicInertiaSubgroup p) = inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) := by
  simp [inertiaCyclotomicCharVal]

theorem grp_loc_chi_inv {H0 : Subgroup (padicInertiaSubgroup p)} (σ : H0) :
    inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * inertiaCyclotomicCharVal p ((σ⁻¹ : H0) : padicInertiaSubgroup p) = 1 := by
  simp [inertiaCyclotomicCharVal]

def grp_loc_P {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] (ρ : H0 →* MulAut F) {n : ℕ}
    (e : Fin n → Multiplicative ℤ_[p] →* F) (N : Subgroup F) (σ : H0) : Prop :=
  (∀ z, z⁻¹ * ρ σ z ∈ N) ∧ ∀ c, ∃ s ∈ N, ∀ a : ℤ_[p], ρ σ (e c (Multiplicative.ofAdd a)) =
      s * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a)) * s⁻¹

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] (ρ : H0 →* MulAut F) {n : ℕ}
  (e : Fin n → Multiplicative ℤ_[p] →* F) (N : Subgroup F)

theorem grp_loc_P_one : grp_loc_P p ρ e N 1 := by
  refine ⟨fun z => by simp, fun c => ⟨1, N.one_mem, fun a => ?_⟩⟩
  rw [grp_loc_chi_one, one_mul, map_one, MulAut.one_apply]
  group

theorem grp_loc_P_mul {σ τ : H0} (hσ : grp_loc_P p ρ e N σ) (hτ : grp_loc_P p ρ e N τ) :
    grp_loc_P p ρ e N (σ * τ) := by
  obtain ⟨h1σ, h2σ⟩ := hσ
  obtain ⟨h1τ, h2τ⟩ := hτ
  have hN' : ∀ y ∈ N, ρ σ y ∈ N := fun y hy => by
    have h := N.mul_mem hy (h1σ y)
    rwa [mul_inv_cancel_left] at h
  constructor
  · intro z
    have hz : z⁻¹ * (ρ (σ * τ)) z = (z⁻¹ * ρ τ z) * ((ρ τ z)⁻¹ * ρ σ (ρ τ z)) := by
      rw [map_mul, MulAut.mul_apply]
      group
    rw [hz]
    exact N.mul_mem (h1τ z) (h1σ (ρ τ z))
  · intro c
    obtain ⟨sσ, hsσ, hσc⟩ := h2σ c
    obtain ⟨sτ, hsτ, hτc⟩ := h2τ c
    refine ⟨ρ σ sτ * sσ, N.mul_mem (hN' sτ hsτ) hsσ, fun a => ?_⟩
    have h2 := hσc (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) * a)
    calc (ρ (σ * τ)) (e c (Multiplicative.ofAdd a)) = ρ σ (ρ τ (e c (Multiplicative.ofAdd a))) := by
          rw [map_mul, MulAut.mul_apply]
      _ = ρ σ sτ * ρ σ (e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (τ : padicInertiaSubgroup p) * a))) * (ρ σ sτ)⁻¹ := by
          rw [hτc a, map_mul (ρ σ), map_mul (ρ σ), map_inv (ρ σ)]
      _ = _ := by
          rw [h2, grp_loc_chi_mul, mul_assoc (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))]
          group

theorem grp_loc_P_inv {σ : H0} (hσ : grp_loc_P p ρ e N σ) : grp_loc_P p ρ e N σ⁻¹ := by
  obtain ⟨h1, h2⟩ := hσ
  have hw : ∀ y, ρ σ (ρ σ⁻¹ y) = y := fun y => by
    rw [map_inv]; exact MulAut.apply_inv_self F (ρ σ) y
  have hw' : ∀ y, ρ σ⁻¹ (ρ σ y) = y := fun y => by
    rw [map_inv]; exact MulAut.inv_apply_self F (ρ σ) y
  have h1' : ∀ z, z⁻¹ * ρ σ⁻¹ z ∈ N := by
    intro z
    have h := N.inv_mem (h1 (ρ σ⁻¹ z))
    rwa [hw, mul_inv_rev, inv_inv] at h
  have hN' : ∀ y ∈ N, ρ σ⁻¹ y ∈ N := fun y hy => by
    have h := N.mul_mem hy (h1' y)
    rwa [mul_inv_cancel_left] at h
  refine ⟨h1', fun c => ?_⟩
  obtain ⟨s, hs, hc⟩ := h2 c
  refine ⟨(ρ σ⁻¹ s)⁻¹, N.inv_mem (hN' s hs), fun a => ?_⟩
  have h := hc (inertiaCyclotomicCharVal p ((σ⁻¹ : H0) : padicInertiaSubgroup p) * a)
  rw [← mul_assoc (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)), grp_loc_chi_inv, one_mul] at h
  have h' : e c (Multiplicative.ofAdd a) =
      s⁻¹ * ρ σ (e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p ((σ⁻¹ : H0) : padicInertiaSubgroup p) * a))) * s := by
    rw [h]; group
  rw [h', map_mul (ρ σ⁻¹), map_mul (ρ σ⁻¹), map_inv (ρ σ⁻¹), hw']
  group
end

def cuspConjugatorsInNormalSubgroup {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] (ρ : H0 →* MulAut F) {n : ℕ}
    (e : Fin n → Multiplicative ℤ_[p] →* F) (N : Subgroup F) : Prop :=
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H →
    (∀ z, z⁻¹ * ρ σ z ∈ N) ∧ ∀ c, ∃ s ∈ N, ∀ a : ℤ_[p], ρ σ (e c (Multiplicative.ofAdd a)) =
      s * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a)) * s⁻¹

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)

theorem grp_loc_triv (hA : isJointlyContinuousAction p H0 F ρ) (N : Subgroup F) (hNo : IsOpen (N : Set F)) :
    ∃ U : Set H0, IsOpen U ∧ (1 : H0) ∈ U ∧ ∀ σ ∈ U, ∀ z, z⁻¹ * ρ σ z ∈ N := by
  have hf : Continuous fun q : H0 × F => q.2⁻¹ * ρ q.1 q.2 := continuous_snd.inv.mul hA
  let Z : Set (H0 × F) := (fun q : H0 × F => q.2⁻¹ * ρ q.1 q.2) ⁻¹' (N : Set F)ᶜ
  have hZc : IsClosed Z := hNo.isClosed_compl.preimage hf
  refine ⟨(Prod.fst '' Z)ᶜ, (isClosedMap_fst_of_compactSpace Z hZc).isOpen_compl, ?_, ?_⟩
  · rintro ⟨q, hq, h1⟩
    apply hq
    show q.2⁻¹ * ρ q.1 q.2 ∈ N
    rw [h1, map_one, MulAut.one_apply, inv_mul_cancel]
    exact N.one_mem
  · intro σ hσ z
    by_contra hz
    exact hσ ⟨(σ, z), hz, rfl⟩

theorem grp_loc_conj {n : ℕ} (x : Fin n → F) (hA : isJointlyContinuousAction p H0 F ρ) (hMk : Marked p ρ x)
    (hcent : ∀ c (s : F), s * x c * s⁻¹ = x c → s ∈ Cyc (x c))
    (e : Fin n → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c) (N : Subgroup F) (hN : N.Normal)
    (hNo : IsOpen (N : Set F)) (c : Fin n) :
    ∃ U : Set H0, IsOpen U ∧ (1 : H0) ∈ U ∧ ∀ σ ∈ U, ∃ s ∈ N, ∀ a : ℤ_[p],
      ρ σ (e c (Multiplicative.ofAdd a)) =
        s * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) * a)) * s⁻¹ := by
  obtain ⟨e0, he0, overlapIso_one_tmul, hmk⟩ := hMk c
  have hee : ∀ u, e c u = e0 u := padicInt_hom_ext_one p (e c) e0 (he c) he0 (by rw [he1, overlapIso_one_tmul])
  have hchi : Continuous fun σ : H0 => inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p) :=
    (inertiaCyclotomicChar_cont (p := p)).comp continuous_subtype_val
  have hK : IsOpen ((N ⊔ Cyc (x c) : Subgroup F) : Set F) := Subgroup.isOpen_mono le_sup_left hNo
  let Z : Set (H0 × F) :=
    {q | ρ q.1 (x c) = q.2 * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (q.1 : padicInertiaSubgroup p))) * q.2⁻¹} ∩
      {q | q.2 ∉ (N ⊔ Cyc (x c))}
  have hZc : IsClosed Z := by
    refine IsClosed.inter (isClosed_eq ?_ ?_) ?_
    · exact hA.comp (continuous_fst.prodMk continuous_const)
    · exact (continuous_snd.mul ((he c).comp (continuous_ofAdd.comp (hchi.comp continuous_fst)))).mul
        continuous_snd.inv
    · exact hK.isClosed_compl.preimage continuous_snd
  refine ⟨(Prod.fst '' Z)ᶜ, (isClosedMap_fst_of_compactSpace Z hZc).isOpen_compl, ?_, ?_⟩
  · rintro ⟨⟨σ, s⟩, ⟨hq1, hq2⟩, h1⟩
    have h1' : σ = 1 := h1
    subst h1'
    apply hq2
    have hq : ρ 1 (x c) = s * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p ((1 : H0) : padicInertiaSubgroup p))) * s⁻¹ := hq1
    rw [map_one, MulAut.one_apply, grp_loc_chi_one, he1] at hq
    exact Subgroup.mem_sup_right (hcent c s hq.symm)
  · intro σ hσ
    obtain ⟨t, ht⟩ := hmk σ
    rw [← hee] at ht
    have htK : t ∈ N ⊔ Cyc (x c) := by
      by_contra hn
      exact hσ ⟨(σ, t), ⟨ht, hn⟩, rfl⟩
    have := hN
    have htK' : t ∈ ((N ⊔ Cyc (x c) : Subgroup F) : Set F) := htK
    rw [Subgroup.normal_mul] at htK'
    obtain ⟨m, hm, y, hy, rfl⟩ := htK'
    refine ⟨m, hm, grp_loc_ext p (ρ σ) (hA.comp (continuous_const.prodMk continuous_id)) (e c) (he c)
      _ m ?_⟩
    rw [he1, ht]
    have hcomm : y * e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) =
        e c (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * y := by
      have hmem := padicInt_hom_mem_cyc p (e c) (he c) (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)))
      rw [he1] at hmem
      exact grp_cyc_comm (x := x c) hy hmem
    rw [mul_inv_rev, mul_assoc m y, hcomm]
    group

theorem grp_loc_core {n : ℕ} (x : Fin n → F) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hA : isJointlyContinuousAction p H0 F ρ) (hMk : Marked p ρ x)
    (hcent : ∀ c (s : F), s * x c * s⁻¹ = x c → s ∈ Cyc (x c))
    (e : Fin n → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c) (N : Subgroup F) (hN : N.Normal)
    (hNo : IsOpen (N : Set F)) : cuspConjugatorsInNormalSubgroup p ρ e N := by
  obtain ⟨U0, hU0o, hU01, hU0⟩ := grp_loc_triv p ρ hA N hNo
  choose U hUo hU1 hU using fun c => grp_loc_conj p ρ x hA hMk hcent e he he1 N hN hNo c
  let S : Subgroup H0 :=
    { carrier := {σ | grp_loc_P p ρ e N σ}
      one_mem' := grp_loc_P_one p ρ e N
      mul_mem' := fun ha hb => grp_loc_P_mul p ρ e N ha hb
      inv_mem' := fun ha => grp_loc_P_inv p ρ e N ha }
  have hV : IsOpen (U0 ∩ ⋂ c, U c) := hU0o.inter (isOpen_iInter_of_finite hUo)
  have hVS : U0 ∩ ⋂ c, U c ⊆ (S : Set H0) := fun σ hσ =>
    ⟨hU0 σ hσ.1, fun c => hU c σ (Set.mem_iInter.mp hσ.2 c)⟩
  have hSo : IsOpen (S : Set H0) := Subgroup.isOpen_of_mem_nhds S
    (Filter.mem_of_superset (hV.mem_nhds ⟨hU01, Set.mem_iInter.mpr hU1⟩) hVS)
  refine ⟨S.map H0.subtype, ?_, Subgroup.map_subtype_le S, fun σ hσ =>
    (Subgroup.mem_map_iff_mem H0.subtype_injective (x := σ)).mp hσ⟩
  rw [Subgroup.coe_map]
  show IsOpen (Subtype.val '' (S : Set H0))
  exact hH0.isOpenEmbedding_subtypeVal.isOpenMap _ hSo

theorem cuspConjugatorsInNormalSubgroup_of_markSys (hDBL : ExistsSurfaceDouble p) (hp : p ≠ 2) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)))
    (hP : ProP p F) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (hM : MarkSys p α β x)
    (hA : isJointlyContinuousAction p H0 F ρ) (hMk : Marked p ρ x)
    (e : Fin n → Multiplicative ℤ_[p] →* F) (he : ∀ c, Continuous (e c))
    (he1 : ∀ c, e c (Multiplicative.ofAdd 1) = x c) (N : Subgroup F) (hN : N.Normal)
    (hNo : IsOpen (N : Set F)) : cuspConjugatorsInNormalSubgroup p ρ e N := by
  refine grp_loc_core p ρ x hH0 hA hMk ?_ e he he1 N hN hNo
  intro c s hs
  have h1 : x c ≠ 1 := (grp_cusp_max p hp hP hM c).1
  have h2 := cusp_malnormal₂ p hDBL hp hP hM c c s (x c) h1 (grp_self _) (by rw [hs]; exact grp_self _)
  exact h2.2
end

theorem loc_main_of (hDBL : ExistsSurfaceDouble p) : LocalProperty p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hMH e he he1 N hN hNo
  obtain ⟨hG, hM, hMk⟩ := hMH
  exact cuspConjugatorsInNormalSubgroup_of_markSys p ρ hDBL hG.1 hG.2.1 hG.2.2.1 hM hG.2.2.2.2.1 hMk e he he1 N hN hNo

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
