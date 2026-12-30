import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.TwoCuspsToOne.StableCuspClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.TwoCuspsToOne.StableOpenSubgroup

namespace AbsoluteGrothendieck.CrossedProductExtension.TwoCuspsToOne
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductTowers.GM Topology Filter
open AbsoluteGrothendieck.L0 (CtxAtEveryPrime chi)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} (A : L0.ArithAtEveryPrime X)

theorem exists_open_action_conj_cuspMarkingHom_atEveryPrime (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) (c : Fin X.n) (s : X.F)
    (μ : ℤ_[p]) (hz : s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ ∈ W)
    (hz1 : s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ ≠ 1) :
    ∃ O : Set (padicAbsGaloisGroup p), IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O →
      ∃ w ∈ W, A.ρ1 σ (s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) =
        w * (s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd (μ * ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))) * s⁻¹) *
          w⁻¹ := by
  have hmal := cusp_groups_malnormal_atEveryPrime X
  obtain ⟨N, cc, tt, hcov, hy⟩ := cyc_pow_relIndex_eq_cyc_inf₂_atEveryPrime X W hW
  have hEc := continuous_cuspMarkingHom₂_atEveryPrime A c
  have hE1 := cuspMarkingHom_ofAdd_one_atEveryPrime A c
  have hEm : ∀ ν, cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd ν) ∈ Cyc (X.x c) := padicHom_apply_mem_procyclic _ hEc _ hE1
  have hcomm : ∀ a b, a ∈ Cyc (X.x c) → b ∈ Cyc (X.x c) → b * a = a * b :=
    fun a b ha hb => mul_comm_of_mem_procyclic₄ _ hEc _ hE1 hb ha
  let yy : Fin N → X.F := fun i =>
    (tt i * X.x (cc i) * (tt i)⁻¹) ^ W.relIndex (Cyc (tt i * X.x (cc i) * (tt i)⁻¹))
  have hcyc := hy yy fun i => rfl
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
  have hzBad : s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ ∉ Bad := by
    intro hb
    simp only [Bad, Set.mem_iUnion] at hb
    obtain ⟨i, hi, hiD⟩ := hb
    obtain ⟨hcc, w, hw, b, hb, hsb⟩ := hclass i s _ (hEm μ) hiD hz1
    exact hi (hi0u i ⟨hcc, w, hw, b, hb, hsb⟩)
  have hcz : Continuous fun σ : A.G1 => A.ρ1 σ (s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) :=
    A.cont.comp (continuous_id.prodMk continuous_const)
  have hnh : (W : Set X.F) ∩ Badᶜ ∈ 𝓝 (A.ρ1 1 (s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹)) := by
    rw [A.ρ_one, MulAut.one_apply]
    exact (hW.inter hBad.isOpen_compl).mem_nhds ⟨hz, hzBad⟩
  have hev := hcz.continuousAt.preimage_mem_nhds hnh
  apply exists_open_of_eventually_nhds_one_atEveryPrime A
  filter_upwards [hev] with σ hσ
  have hσW : A.ρ1 σ (s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) ∈ W := hσ.1
  have hσB : A.ρ1 σ (s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) ∉ Bad := hσ.2
  obtain ⟨t, ht⟩ := action_cuspMarkingHom_atEveryPrime A σ c
  have hρz : A.ρ1 σ (s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹) =
      (A.ρ1 σ s * t) * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd (μ * ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))) *
        (A.ρ1 σ s * t)⁻¹ := by
    rw [map_mul, map_mul, map_inv, ht μ]
    group
  have hEa := hEm (μ * ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))
  generalize A.ρ1 σ s * t = r at hρz
  generalize cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd (μ * ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))) = a at hρz hEa ⊢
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

theorem exists_open_action_cusp_eq_conj_cyclotomic₂_atEveryPrime (U : Subgroup X.F) (hU : IsOpen (U : Set X.F))
    (y : U) (hy : (y : X.F) ≠ 1) (c : Fin X.n) (hl : IsLift U (X.x c) y) :
    ∃ (e : Multiplicative ℤ_[p] →* U) (O : Set (padicAbsGaloisGroup p)), Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
      IsOpen O ∧ (1 : padicAbsGaloisGroup p) ∈ O ∧ ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ O → ∃ w ∈ U, A.ρ1 σ y =
        w * (e (Multiplicative.ofAdd ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) : X.F) * w⁻¹ := by
  obtain ⟨s, hs⟩ := hl
  have h1 := mem_procyclic_self₃ (y : X.F)
  rw [hs] at h1
  have h2 : s⁻¹ * y * s ∈ Cyc (X.x c) := by simpa [mul_assoc] using cyc_conj_mem s⁻¹ h1.1
  obtain ⟨μ, hμ⟩ := exists_padicHom_eq_of_mem_procyclic _ (continuous_cuspMarkingHom₂_atEveryPrime A c) _ (cuspMarkingHom_ofAdd_one_atEveryPrime A c) h2
  have hyμ : s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd μ) * s⁻¹ = y := by rw [hμ]; group
  obtain ⟨O, hO, hO1, hOk⟩ := exists_open_action_conj_cuspMarkingHom_atEveryPrime A U hU c s μ (hyμ ▸ y.2) (hyμ ▸ hy)
  let e0 : Multiplicative ℤ_[p] →* X.F := (MulAut.conj s).toMonoidHom.comp ((cuspMarkingHom₂AtEveryPrime A c).comp (GmDat.padicMulLeftHom μ))
  have he0 : Continuous e0 :=
    (continuous_const.mul ((continuous_cuspMarkingHom₂_atEveryPrime A c).comp (GmDat.continuous_padicMulLeftHom μ))).mul continuous_const
  have he1 : e0 (Multiplicative.ofAdd 1) = y := by
    show s * cuspMarkingHom₂AtEveryPrime A c (Multiplicative.ofAdd (μ * 1)) * s⁻¹ = y
    rw [mul_one, hyμ]
  have hmem : ∀ b, e0 b ∈ U := fun b =>
    procyclic_le_of_isClosed₂ (Subgroup.isClosed_of_isOpen _ hU) y.2 (padicHom_apply_mem_procyclic e0 he0 _ he1 (Multiplicative.toAdd b))
  refine ⟨e0.codRestrict U hmem, O, he0.subtype_mk _, Subtype.ext he1, hO, hO1, fun σ hσ => ?_⟩
  obtain ⟨w, hw, h⟩ := hOk σ hσ
  rw [hyμ] at h
  exact ⟨w, hw, h⟩

theorem two_le_card_cusps₃_atEveryPrime {V : Subgroup X.F} {N : Subgroup X.F} (hN : V ≤ N)
    (hT : AbsoluteGrothendieck.W83.T3AtEveryPrime X N) {n : ℕ} {y : Fin n → V} (hC : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspsOf X.x V y) (hne : ∀ e, (y e : X.F) ≠ 1) :
    2 ≤ n := by
  obtain ⟨c, s, hs⟩ := hT
  have hmal := cusp_groups_malnormal_atEveryPrime X
  have hin : ∀ (e : Fin n) (b : Fin X.n) (r v : X.F),
      Cyc (r * X.x b * r⁻¹) ⊓ V = Cyc (v * y e * v⁻¹) → (y e : X.F) ∈ Cyc (v⁻¹ * r * X.x b * (v⁻¹ * r)⁻¹) := by
    intro e b r v h
    have := mem_procyclic_self₃ (v * y e * v⁻¹)
    rw [← h] at this
    simpa [mul_assoc] using cyc_conj_mem v⁻¹ this.1
  choose e v hv h using fun j => hC.2 (c j) (s j)
  have hinj : Function.Injective e := by
    intro j k hjk
    have b1 := hin _ _ _ _ (h j)
    have b2 := hin _ _ _ _ (h k)
    rw [← hjk] at b2
    obtain ⟨b3, b4⟩ := hmal _ _ _ _ _ (hne _) b1 b2
    exact hs j k b3 ⟨v k * (v j)⁻¹, hN (V.mul_mem (hv k) (V.inv_mem (hv j))), _, b4, by group⟩
  have := Fintype.card_le_of_injective e hinj
  simp only [Fintype.card_fin] at this
  omega

end

end AbsoluteGrothendieck.CrossedProductExtension.TwoCuspsToOne
