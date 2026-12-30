import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.TwistingRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.IsometryExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.KummerTower.DualGenerators

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.KummerTowerAverages

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

universe u

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC]

theorem dense_K (S : gaussFieldSetting p CC) (K : Subfield CC) (hK : S.FF0 ≤ K) :
    Dense {s : CC | IsAlgebraic K s} := by
  classical
  have hlift : S.F ∈ Polynomial.lifts (algebraMap K CC) :=
    (Polynomial.lifts_iff_coeff_lifts S.F).2 (fun n => ⟨⟨S.F.coeff n, hK (S.F_coeff n).1⟩, rfl⟩)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift S.F_monic
  have hxint : IsIntegral K S.x :=
    ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact S.F_root⟩
  set E := IntermediateField.adjoin K {S.x} with hE
  have : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional hxint
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  have hFFE : ∀ c ∈ S.FF, c ∈ E := by
    intro c hc
    rw [S.FF_eq] at hc
    have hle : Subfield.closure ((S.FF0 : Set CC) ∪ {S.x}) ≤ E.toSubfield := by
      rw [Subfield.closure_le]
      rintro y (hy | hy)
      · exact E.algebraMap_mem ⟨y, hK hy⟩
      · rw [Set.mem_singleton_iff.1 hy]
        exact IntermediateField.mem_adjoin_simple_self K S.x
    exact hle hc
  have hsub : {s : CC | isAlgebraicOverSubfield S.FF s} ⊆ {s | IsAlgebraic K s} := by
    rintro s ⟨q0, hq0, hqc, hqs⟩
    have hl : q0 ∈ Polynomial.lifts (algebraMap E CC) :=
      (Polynomial.lifts_iff_coeff_lifts q0).2 (fun n => ⟨⟨q0.coeff n, hFFE _ (hqc n)⟩, rfl⟩)
    obtain ⟨q', hq'0⟩ := hl
    have hq' : q'.map (algebraMap E CC) = q0 := hq'0
    have hEs : IsAlgebraic E s := by
      refine ⟨q', ?_, ?_⟩
      · rintro rfl
        apply hq0
        rw [← hq', Polynomial.map_zero]
      · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq']
        exact hqs
    exact hEs.restrictScalars K
  rw [dense_iff_closure_eq]
  exact Set.eq_univ_of_univ_subset (S.dense ▸ closure_mono hsub)

theorem kummerImageIndexBoundAt_thm [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC) : kummerImageIndexBoundAt S := by
  classical
  have hp := (Fact.out : p.Prime)
  intro ε r κ h
  have hr : isGaussVariableRootSystem S r := fun i => (h.2 i).1
  have hε := h.1
  have hσ : ∀ a : Fin S.g → ℤ_[p], ∃ σ : CC ≃+* CC, (∀ c, ‖σ c‖ = ‖c‖) ∧
      (∀ c ∈ S.FF0, σ c = c) ∧
      ∀ i n, σ (r i n) = ε n ^ (PadicInt.toZModPow n (a i)).val * r i n := by
    intro a
    obtain ⟨K, hKc, hFF0K, hrK, τ, hτn, hτfix, hτr⟩ := T_at_thm S ε r hε hr a
    have hnt : ∃ k : K, 1 < ‖(k : CC)‖ := by
      refine ⟨⟨(p : CC)⁻¹, inv_mem (natCast_mem K p)⟩, ?_⟩
      show 1 < ‖(p : CC)⁻¹‖
      rw [norm_inv, S.norm_p, inv_inv]
      exact_mod_cast hp.one_lt
    obtain ⟨σ, hσn, hσK⟩ := exists_isometric_ringEquiv_extension K hKc hnt (dense_K S K hFF0K) τ hτn
    refine ⟨σ, hσn, fun c hc => ?_, fun i n => ?_⟩
    · exact (hσK ⟨c, hFF0K hc⟩).trans (hτfix ⟨c, hFF0K hc⟩ hc)
    · exact (hσK ⟨r i n, hrK i n⟩).trans (hτr i n (hrK i n))
  choose σ hσn hσfix hσr using hσ
  have hroot : ∀ a, (σ a) S.x ∈ S.F.roots := by
    intro a
    rw [Polynomial.mem_roots S.F_monic.ne_zero, Polynomial.IsRoot.def]
    have e : S.F.eval ((σ a) S.x) = (σ a) (S.F.eval S.x) := by
      rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [map_mul, map_pow, hσfix a _ (S.F_coeff n).1]
    rw [e, S.F_root, map_zero]
  have hsymm : ∀ b, ∀ c ∈ S.FF0, (σ b).symm c = c := by
    intro b c hc
    rw [RingEquiv.symm_apply_eq, hσfix b c hc]
  have key : ∀ a b, (σ a) S.x = (σ b) S.x → a - b ∈ kummerImageSubgroup κ := by
    intro a b hab
    let ρ : CC ≃+* CC := (σ a).trans (σ b).symm
    have hρ : ∀ c, ρ c = (σ b).symm ((σ a) c) := fun c => rfl
    have hρn : ∀ c, ‖ρ c‖ = ‖c‖ := by
      intro c
      rw [hρ, ← hσn b ((σ b).symm ((σ a) c)), RingEquiv.apply_symm_apply, hσn a]
    have hρx : ρ S.x = S.x := by
      rw [hρ, hab, RingEquiv.symm_apply_apply]
    have hρFF : ∀ c ∈ S.FF, ρ c = c := by
      have hle : Subfield.closure ((S.FF0 : Set CC) ∪ {S.x}) ≤
          RingHom.eqLocusField (ρ : CC →+* CC) (RingHom.id CC) := by
        rw [Subfield.closure_le]
        rintro y (hy | hy)
        · show ρ y = y
          rw [hρ, hσfix a y hy, hsymm b y hy]
        · rw [Set.mem_singleton_iff.1 hy]
          exact hρx
      intro c hc
      rw [S.FF_eq] at hc
      exact hle hc
    let ρG : isometricAutFixing S.FF := ⟨ρ, hρn, hρFF⟩
    have hκ : ∀ i, κ i ρG = a i - b i := by
      intro i
      rw [← PadicInt.ext_of_toZModPow]
      intro n
      have hpn : 0 < p ^ n := pow_pos hp.pos n
      have : NeZero (p ^ n) := ⟨hpn.ne'⟩
      have hεC : ε n ^ (PadicInt.toZModPow n (a i)).val ∈ S.FF0 := by
        have := eps_mem_C' S hε n
        rw [← SetLike.mem_coe, S.FF0_eq]
        exact subset_closure (Subfield.subset_closure (Or.inl (pow_mem this _)))
      have hεCb : ε n ^ (PadicInt.toZModPow n (b i)).val ∈ S.FF0 := by
        have := eps_mem_C' S hε n
        rw [← SetLike.mem_coe, S.FF0_eq]
        exact subset_closure (Subfield.subset_closure (Or.inl (pow_mem this _)))
      set w := (σ b).symm (r i n) with hw
      have hk := (h.2 i).2 ρG n
      have h1 : ρ (r i n) = ε n ^ (PadicInt.toZModPow n (a i)).val * w := by
        rw [hρ, hσr a i n, map_mul, hsymm b _ hεC]
      have h2 : r i n = ε n ^ (PadicInt.toZModPow n (b i)).val * w := by
        have := congrArg (σ b).symm (hσr b i n)
        rw [RingEquiv.symm_apply_apply, map_mul, hsymm b _ hεCb] at this
        exact this
      have hw0 : w ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h2
        have := norm_gaussVariableRoot_eq_one S hr i n
        rw [h2, norm_zero] at this
        exact zero_ne_one this
      have hk' : ρ (r i n) = ε n ^ (PadicInt.toZModPow n (κ i ρG)).val * r i n := hk
      rw [h1, h2, ← mul_assoc, ← pow_add] at hk'
      have h3 := mul_right_cancel₀ hw0 hk'
      have hfo : IsOfFinOrder (ε n) :=
        isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ n, hpn, isCompatibleRootsOfUnity_pow_eq_one hε n⟩
      have h4 := hfo.pow_eq_pow_iff_modEq.1 h3
      rw [← (isCompatibleRootsOfUnity_isPrimitiveRoot hε n).eq_orderOf] at h4
      have h5 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h4
      simp only [Nat.cast_add, ZMod.natCast_zmod_val] at h5
      rw [map_sub, h5]
      ring
    have hmem : (fun i => κ i ρG) ∈ kummerImageSubgroup κ := AddSubgroup.subset_closure ⟨ρG, rfl⟩
    have e : (fun i => κ i ρG) = a - b := funext fun i => by rw [hκ i]; rfl
    rw [e] at hmem
    exact hmem
  set H := kummerImageSubgroup κ with hH
  let ψ : (Fin S.g → ℤ_[p]) ⧸ H → {z // z ∈ S.F.roots.toFinset} :=
    fun q => ⟨(σ q.out) S.x, Multiset.mem_toFinset.2 (hroot _)⟩
  have hinj : Function.Injective ψ := by
    intro q1 q2 h12
    have e : (σ q1.out) S.x = (σ q2.out) S.x := congrArg Subtype.val h12
    have hm := key _ _ e
    rw [← QuotientAddGroup.out_eq' q1, ← QuotientAddGroup.out_eq' q2, QuotientAddGroup.eq]
    have := H.neg_mem hm
    rwa [neg_sub, sub_eq_neg_add] at this
  have : Finite ((Fin S.g → ℤ_[p]) ⧸ H) := Finite.of_injective ψ hinj
  have hcard : Nat.card ((Fin S.g → ℤ_[p]) ⧸ H) ≤ S.F.natDegree := by
    refine (Nat.card_le_card_of_injective ψ hinj).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  refine ⟨?_, ?_⟩
  · rw [AddSubgroup.index]
    exact Nat.card_pos.ne'
  · rw [AddSubgroup.index]
    exact hcard

theorem kummerImageIndexBound_thm : kummerImageIndexBound.{u} := by
  intro p _ CC _ _ _ _ _ S
  exact kummerImageIndexBoundAt_thm S

end AbsoluteGrothendieck.GaussFields.KummerTowerAverages

end
