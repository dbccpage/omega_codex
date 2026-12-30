import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CharactersSeparateAbelianization

open scoped Pointwise

variable {l : ℕ} [Fact l.Prime]

theorem sep {Q : Type} [CommGroup Q] [Finite Q] (hQ : IsPGroup l Q) (q : Q) (hq : q ≠ 1) :
    ∃ c : ℕ, ∃ f : Q →* Multiplicative (ZMod (l ^ (c + 1))), f q ≠ 1 := by
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive Q)
  have hv : φ (Additive.ofMul q) ≠ 0 := by
    intro h
    apply hq
    have h1 : Additive.ofMul q = 0 := φ.injective (h.trans (map_zero φ).symm)
    exact h1
  obtain ⟨i, hi⟩ : ∃ i, φ (Additive.ofMul q) i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hv (DFinsupp.ext h)
  obtain ⟨k, hk⟩ := hQ q
  have hpi : p i = l := by
    by_contra hne
    have hcop : Nat.Coprime (l ^ k) (p i ^ e i) :=
      Nat.Coprime.pow _ _ ((Nat.coprime_primes (Fact.out) (hp i)).2 (Ne.symm hne))
    have h0 : (l ^ k) • φ (Additive.ofMul q) = 0 := by
      rw [← map_nsmul]
      have : (l ^ k) • Additive.ofMul q = (0 : Additive Q) := by
        show Additive.ofMul (q ^ (l ^ k)) = Additive.ofMul 1
        rw [hk]
      rw [this, map_zero]
    have h1 : (Nat.cast (l ^ k) : ZMod (p i ^ e i)) * φ (Additive.ofMul q) i = 0 := by
      rw [← nsmul_eq_mul]
      have := congrArg (DFinsupp.evalAddMonoidHom i) h0
      rw [map_nsmul, map_zero] at this
      exact this
    exact hi (((ZMod.isUnit_iff_coprime _ _).2 hcop).mul_right_eq_zero.1 h1)
  have he : e i ≠ 0 := by
    intro h0
    apply hi
    have : Subsingleton (ZMod (p i ^ e i)) := by rw [h0, pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  have heq : p i ^ e i = l ^ (e i - 1 + 1) := by
    rw [hpi, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 he)]
  let g : Additive Q →+ ZMod (l ^ (e i - 1 + 1)) :=
    (ZMod.ringEquivCongr heq).toAddMonoidHom.comp
      ((DFinsupp.evalAddMonoidHom i).comp φ.toAddMonoidHom)
  refine ⟨e i - 1, AddMonoidHom.toMultiplicativeRight g, ?_⟩
  intro h
  have h2 : g (Additive.ofMul q) = 0 := h
  apply hi
  have h3 : ZMod.ringEquivCongr heq (φ (Additive.ofMul q) i) = 0 := h2
  exact (ZMod.ringEquivCongr heq).injective (h3.trans (map_zero _).symm)

theorem cont_of_open {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group X]
    [TopologicalSpace X] [DiscreteTopology X] (f : G →* X) (M : Subgroup G)
    (hM : IsOpen (M : Set G)) (hle : M ≤ f.ker) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun σ0 => ?_
  rw [ContinuousAt, nhds_discrete X, Filter.tendsto_pure]
  have ho : IsOpen ((fun σ => σ0⁻¹ * σ) ⁻¹' (M : Set G)) :=
    hM.preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp [M.one_mem])] with σ hσ
  have h := hle hσ
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm

theorem ker_sep {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (hpro : ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ a : ℕ, N.index = l ^ a)
    (y : G) (hy : y ∉ NrLE.ClosedLowerCentralTerm G 2) :
    ∃ c : ℕ, ∃ f : G →* Multiplicative (ZMod (l ^ (c + 1))), Continuous f ∧ f y ≠ 1 := by
  set H := NrLE.ClosedLowerCentralTerm G 2 with hH
  have hHc : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  haveI : H.Normal := by
    rw [hH]
    show ((⊤ : Subgroup G).lowerCentralSeries 1).topologicalClosure.Normal
    rw [Subgroup.top_lowerCentralSeries_one]
    infer_instance
  have hcomm : ∀ a b : G, a * b * a⁻¹ * b⁻¹ ∈ H := by
    intro a b
    apply Subgroup.le_topologicalClosure
    show _ ∈ (⊤ : Subgroup G).lowerCentralSeries 1
    rw [Subgroup.top_lowerCentralSeries_one, ← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  let U : Set G := (y • (H : Set G))ᶜ
  have UOpen : IsOpen U := ((Homeomorph.mulLeft y).isClosedMap _ hHc).isOpen_compl
  have einU : (1 : G) ∈ U := by
    refine Set.mem_compl (fun ⟨z, hz, hyz⟩ => ?_)
    apply hy
    have : y = z⁻¹ := eq_inv_of_mul_eq_one_left hyz
    rw [this]
    exact H.inv_mem hz
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one UOpen einU
  haveI : N.toSubgroup.Normal := N.isNormal'
  let M : Subgroup G := N.toSubgroup ⊔ H
  have hyM : y ∉ M := by
    intro hg'
    rcases Subgroup.mem_sup_of_normal_left.mp hg' with ⟨a, ha, b, hb, hab⟩
    rw [← eq_mul_inv_iff_mul_eq] at hab
    exact hN (hab ▸ ha) (mem_leftCoset y (inv_mem_iff.mpr hb))
  have hMo : IsOpen (M : Set G) := Subgroup.isOpen_mono le_sup_left N.isOpen
  haveI hMn : M.Normal := inferInstance
  obtain ⟨b, hb⟩ := hpro M hMn hMo
  haveI : M.FiniteIndex := ⟨by rw [hb]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  letI : CommGroup (G ⧸ M) :=
    { (inferInstance : Group (G ⧸ M)) with
      mul_comm := fun x z => by
        induction x using QuotientGroup.induction_on with | H a => ?_
        induction z using QuotientGroup.induction_on with | H c => ?_
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        have := le_sup_right (a := N.toSubgroup) (hcomm c⁻¹ a⁻¹)
        simpa [mul_assoc] using this }
  haveI : Finite (G ⧸ M) := Subgroup.finite_quotient_of_finiteIndex
  have hP : IsPGroup l (G ⧸ M) := IsPGroup.of_card (n := b) hb
  have hq : ((y : G ⧸ M)) ≠ 1 := by
    rw [Ne, QuotientGroup.eq_one_iff]
    exact hyM
  obtain ⟨c, f0, hf0⟩ := sep hP _ hq
  refine ⟨c, f0.comp (QuotientGroup.mk' M), ?_, hf0⟩
  refine cont_of_open _ M hMo ?_
  intro σ hσ
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    (QuotientGroup.eq_one_iff σ).2 hσ, map_one]

end CharactersSeparateAbelianization
end G
end PadicSections
