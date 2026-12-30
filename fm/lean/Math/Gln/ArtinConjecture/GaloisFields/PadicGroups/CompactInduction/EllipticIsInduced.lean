import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.MinimalStableSubspace
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1c
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

theorem sum_classes {G M : Type} [Group G] [AddCommGroup M] [Module ℂ M] {ι : Type} [Fintype ι]
    (H : Subgroup G) (g : ι → G) (r : ι → M)
    (h : ∀ j, ∑ i, (if (g j)⁻¹ * g i ∈ H then r i else 0) = 0) : ∑ i, r i = 0 := by
  let N : ι → ℕ := fun j => (Finset.univ.filter fun i => (g j)⁻¹ * g i ∈ H).card
  have hsymm : ∀ i j, (g j)⁻¹ * g i ∈ H ↔ (g i)⁻¹ * g j ∈ H := fun i j => by
    rw [← H.inv_mem_iff, _root_.mul_inv_rev, inv_inv]
  have htrans : ∀ i j, (g j)⁻¹ * g i ∈ H → N j = N i := fun i j hij => by
    simp only [N]
    congr 1
    apply Finset.filter_congr
    intro k _
    constructor
    · intro hk
      have := H.mul_mem ((hsymm i j).1 hij) hk
      rwa [show (g i)⁻¹ * g j * ((g j)⁻¹ * g k) = (g i)⁻¹ * g k by group] at this
    · intro hk
      have := H.mul_mem hij hk
      rwa [show (g j)⁻¹ * g i * ((g i)⁻¹ * g k) = (g j)⁻¹ * g k by group] at this
  have hNi : ∀ i, (Finset.univ.filter fun j => (g j)⁻¹ * g i ∈ H).card = N i := fun i => by
    simp only [N]
    congr 1
    apply Finset.filter_congr
    intro j _
    exact hsymm i j
  have hpos : ∀ i, (N i : ℂ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨i, by simp⟩)
  have key : ∑ j, ((N j : ℂ)⁻¹) • ∑ i, (if (g j)⁻¹ * g i ∈ H then r i else 0) = 0 := by simp [h]
  rw [← key]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : ∀ j, ((N j : ℂ)⁻¹) • (if (g j)⁻¹ * g i ∈ H then r i else 0) =
      (if (g j)⁻¹ * g i ∈ H then (N i : ℂ)⁻¹ else 0) • r i := fun j => by
    split_ifs with hj
    · rw [htrans i j hj]
    · simp
  rw [Finset.sum_congr rfl fun j _ => hj j, ← Finset.sum_smul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, hNi, nsmul_eq_mul, mul_inv_cancel₀ (hpos i), one_smul]

variable {x : LocalCorrespondence.LF} {n : ℕ} {σ : LocalCorrespondence.Irr x n}

def stableSubmoduleAction₃ (W : Submodule ℂ σ.V) (g : x.G n) : W →ₗ[ℂ] W :=
  if h : ∀ v ∈ W, σ.π g v ∈ W then (σ.π g).restrict h else LinearMap.id

theorem stableSubmoduleAction_val {W : Submodule ℂ σ.V} {g : x.G n} (h : ∀ v ∈ W, σ.π g v ∈ W) (v : W) :
    (stableSubmoduleAction₃ W g v).1 = σ.π g v.1 := by
  rw [stableSubmoduleAction₃, dif_pos h]; rfl

theorem stableSubmoduleAction_one (W : Submodule ℂ σ.V) : stableSubmoduleAction₃ W (1 : x.G n) = LinearMap.id :=
  LinearMap.ext fun v => Subtype.ext (by rw [stableSubmoduleAction_val (fun v hv => by simpa using hv)]; simp)

theorem stableSubmoduleAction_mul {W : Submodule ℂ σ.V} (hst : ∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ W, σ.π g v ∈ W) :
    ∀ g ∈ CenterMulIntegralPoints x n, ∀ h ∈ CenterMulIntegralPoints x n, stableSubmoduleAction₃ W (g * h) = stableSubmoduleAction₃ W g ∘ₗ stableSubmoduleAction₃ W h := fun g hg h hh =>
  LinearMap.ext fun v => Subtype.ext (by
    rw [LinearMap.comp_apply, stableSubmoduleAction_val (hst _ (mem_centreCompactSubgroup_iff_mem.1 ((ZKs x n).mul_mem (mem_centreCompactSubgroup_iff_mem.2 hg) (mem_centreCompactSubgroup_iff_mem.2 hh)))),
      stableSubmoduleAction_val (hst g hg), stableSubmoduleAction_val (hst h hh), map_mul, Module.End.mul_apply])

theorem stableSubmoduleAction_eq_id_of_congruence {W : Submodule ℂ σ.V} {e : ℕ} (hWF : W ≤ Fix σ e) (hst : ∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ W, σ.π g v ∈ W)
    {g : x.G n} (hg : g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) e) : stableSubmoduleAction₃ W g = LinearMap.id :=
  LinearMap.ext fun v => Subtype.ext (by
    rw [stableSubmoduleAction_val (hst g (integralGL_le_ZKs (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ e hg)))]
    exact (hWF v.2) g hg)

theorem main : MackeyCompactInductionSupercuspidal → EllipticIsCompactInduction := by
  intro hb x n e ϖ ψ₀ β σ a hn he hϖ hψ hβ ha0 ha
  obtain ⟨W, hWF, hst, ⟨w, hwW, hw0, hwT⟩, hirr⟩ := exists_irr he hϖ ha0 ha
  haveI := fix_fd σ e
  have hfd : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWF
  have hsm : ∀ (X : IntegralLocalMatrix x n) (g : x.G n), InCongruenceSubgroup₂ ϖ e X g → stableSubmoduleAction₃ W g = LinearMap.id := fun X g hg =>
    stableSubmoduleAction_eq_id_of_congruence hWF hst (mem_principalCongruenceSubgroup_of_inKm₃ hϖ (by omega) hg)
  let L : Lam x n :=
    { V := W
      fd := hfd
      ρ := stableSubmoduleAction₃ W
      one := stableSubmoduleAction_one W
      mul := stableSubmoduleAction_mul hst
      smooth := ⟨ϖ, e, hϖ, hsm⟩
      nontriv := ⟨⟨⟨w, hwW⟩, 0, fun h => hw0 (congrArg Subtype.val h)⟩⟩
      irr := fun S hS => by
        have hU : ∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ S.map W.subtype, σ.π g v ∈ S.map W.subtype := by
          rintro g hg _ ⟨y, hy, rfl⟩
          exact ⟨stableSubmoduleAction₃ W g y, hS g hg y hy, stableSubmoduleAction_val (hst g hg) y⟩
        rcases hirr (S.map W.subtype) (by rintro _ ⟨y, _, rfl⟩; exact y.2) hU with h | h
        · left
          rw [Submodule.eq_bot_iff]
          intro y hy
          have : (y : σ.V) ∈ S.map W.subtype := ⟨y, hy, rfl⟩
          rw [h, Submodule.mem_bot] at this
          exact Subtype.ext this
        · right
          rw [Submodule.eq_top_iff']
          intro y
          have : (y : σ.V) ∈ S.map W.subtype := by rw [h]; exact y.2
          obtain ⟨y', hy', he'⟩ := this
          rwa [show y = y' from Subtype.ext he'.symm] }
  have hHas : L.Has e ϖ ψ₀ β := by
    refine ⟨⟨w, hwW⟩, fun h => hw0 (congrArg Subtype.val h), fun X g hg => ?_⟩
    have hk : g ∈ CenterMulIntegralPoints x n := integralGL_le_ZKs (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ (mem_principalCongruenceSubgroup_of_inKm₃ hϖ (by omega) hg))
    exact Subtype.ext ((stableSubmoduleAction_val (hst g hk) ⟨w, hwW⟩).trans (hwT X g hg))
  obtain ⟨σ', -, T', hinj, hrange, hT'⟩ := hb x n e ϖ ψ₀ β L hn he hϖ hψ hβ hHas
  let f₀ : x.G n → W := fun g => if g ∈ CenterMulIntegralPoints x n then stableSubmoduleAction₃ W g ⟨w, hwW⟩ else 0
  have hf₀ : f₀ ∈ cIndSet L := by
    refine ⟨fun k hk g => ?_, ⟨{1}, fun g hg => ?_⟩, ϖ, e, hϖ, fun X h g hh => ?_⟩
    · show f₀ (k * g) = stableSubmoduleAction₃ W k (f₀ g)
      by_cases hg : g ∈ CenterMulIntegralPoints x n
      · have hkg : k * g ∈ CenterMulIntegralPoints x n := mem_centreCompactSubgroup_iff_mem.1 ((ZKs x n).mul_mem (mem_centreCompactSubgroup_iff_mem.2 hk) (mem_centreCompactSubgroup_iff_mem.2 hg))
        simp only [f₀, if_pos hg, if_pos hkg]
        rw [stableSubmoduleAction_mul hst k hk g hg, LinearMap.comp_apply]
      · have hkg : k * g ∉ CenterMulIntegralPoints x n := fun h' => hg (by
          have := (ZKs x n).mul_mem ((ZKs x n).inv_mem (mem_centreCompactSubgroup_iff_mem.2 hk)) (mem_centreCompactSubgroup_iff_mem.2 h')
          rwa [inv_mul_cancel_left] at this)
        simp only [f₀, if_neg hg, if_neg hkg, map_zero]
    · refine ⟨1, Finset.mem_singleton_self _, g, ?_, (mul_one g).symm⟩
      by_contra hg'
      exact hg (by simp only [f₀, if_neg hg'])
    · show f₀ (g * h) = f₀ g
      have hhK : h ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL x.v (Fin n) e := mem_principalCongruenceSubgroup_of_inKm₃ hϖ (by omega) hh
      have hhZ : h ∈ CenterMulIntegralPoints x n := integralGL_le_ZKs (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ e hhK)
      by_cases hg : g ∈ CenterMulIntegralPoints x n
      · have hgh : g * h ∈ CenterMulIntegralPoints x n := mem_centreCompactSubgroup_iff_mem.1 ((ZKs x n).mul_mem (mem_centreCompactSubgroup_iff_mem.2 hg) (mem_centreCompactSubgroup_iff_mem.2 hhZ))
        simp only [f₀, if_pos hg, if_pos hgh]
        rw [stableSubmoduleAction_mul hst g hg h hhZ, LinearMap.comp_apply, stableSubmoduleAction_eq_id_of_congruence hWF hst hhK, LinearMap.id_apply]
      · have hgh : g * h ∉ CenterMulIntegralPoints x n := fun h' => hg (by
          have := (ZKs x n).mul_mem (mem_centreCompactSubgroup_iff_mem.2 h') ((ZKs x n).inv_mem (mem_centreCompactSubgroup_iff_mem.2 hhZ))
          rwa [mul_inv_cancel_right] at this)
        simp only [f₀, if_neg hg, if_neg hgh]
  rw [← hrange] at hf₀
  obtain ⟨v₀, hv₀⟩ := hf₀
  have hrel : ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → x.G n),
      ∑ i, c i • σ'.π (g i) v₀ = 0 → ∑ i, c i • σ.π (g i) w = 0 := by
    intro ι _ c g hsum
    have e1 : ∀ h, ∑ i, c i • f₀ (h * g i) = 0 := fun h => by
      have := congrArg (fun F => T' F h) hsum
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, hT', hv₀] at this
      exact this
    refine sum_classes (ZKs x n) g _ fun j => ?_
    have e3 : ∀ i, σ.π (g j) (f₀ ((g j)⁻¹ * g i)).1 =
        if (g j)⁻¹ * g i ∈ ZKs x n then σ.π (g i) w else 0 := fun i => by
      by_cases hi : (g j)⁻¹ * g i ∈ CenterMulIntegralPoints x n
      · simp only [f₀, if_pos hi, if_pos (mem_centreCompactSubgroup_iff_mem.2 hi)]
        rw [stableSubmoduleAction_val (hst _ hi), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
      · simp only [f₀, if_neg hi, if_neg (fun h' => hi (mem_centreCompactSubgroup_iff_mem.1 h')), Submodule.coe_zero, map_zero]
    calc ∑ i, (if (g j)⁻¹ * g i ∈ ZKs x n then c i • σ.π (g i) w else 0)
        = σ.π (g j) (∑ i, c i • (f₀ ((g j)⁻¹ * g i)).1) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, e3]
          split_ifs <;> simp
      _ = σ.π (g j) ((∑ i, c i • f₀ ((g j)⁻¹ * g i) : W) : σ.V) := by
          rw [Submodule.coe_sum]
          simp only [Submodule.coe_smul]
      _ = 0 := by rw [e1, Submodule.coe_zero, map_zero]
  obtain ⟨E, hE⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ'.π σ.π (RegularReciprocity.WeilDeligneComparison₂.irred_of σ') (RegularReciprocity.WeilDeligneComparison₂.irred_of σ) v₀ w hw0 hrel
  refine ⟨L, hHas, T'.comp E.symm.toLinearMap, hinj.comp E.symm.injective, ?_, fun g b h => ?_⟩
  · rw [LinearMap.coe_comp, LinearEquiv.coe_coe, E.symm.surjective.range_comp, hrange]
  · have : E.symm (σ.π g b) = σ'.π g (E.symm b) := by
      rw [LinearEquiv.symm_apply_eq, hE, LinearEquiv.apply_symm_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, this, hT']

end ArtinGaloisProofs.a5_e1c

theorem ArtinGalois.EllipticWhittakerLocal.elliptic_isCompactlyInduced_holds : ArtinGalois.EllipticWhittakerLocal.E1c := by
  unfold ArtinGalois.EllipticWhittakerLocal.E1c
  exact ArtinGaloisProofs.a5_e1c.main
