import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.LevelOfFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem exists_pow_dvd_card_map_quotient {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [Pf F] [Infinite F]
    (hp : ∀ U : OpenSubgroup F, ∃ e, U.toSubgroup.index = p ^ e) (U : OpenNormalSubgroup F) (k : ℕ) :
    ∃ V : OpenNormalSubgroup F, p ^ k ∣ Nat.card (U.toSubgroup.map (QuotientGroup.mk' V.toSubgroup)) := by
  obtain ⟨b, hb⟩ := hp U.toOpenSubgroup
  let s : Fin (p ^ (k + b)) → F := fun i => Infinite.natEmbedding F i
  have hs : Function.Injective s := (Infinite.natEmbedding F).injective.comp Fin.val_injective
  have hfin : (Set.range (fun z : Fin (p ^ (k + b)) × Fin (p ^ (k + b)) => (s z.1)⁻¹ * s z.2) \ {1}).Finite := (Set.finite_range _).sdiff
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hfin.isClosed.isOpen_compl.inter U.isOpen)
    ⟨by simp, U.toSubgroup.one_mem⟩
  have : Finite (F ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
  obtain ⟨a, ha⟩ := hp V.toOpenSubgroup
  have h1 : p ^ (k + b) ≤ p ^ a := by
    rw [← ha, Subgroup.index]
    simpa using Nat.card_le_card_of_injective (fun i => (s i : F ⧸ V.toSubgroup)) fun i i' h => hs (by
      by_contra hne
      exact (hV (QuotientGroup.eq.1 h)).1 ⟨⟨(i, i'), rfl⟩, fun h => hne (inv_mul_eq_one.1 h)⟩)
  have h2 := (U.toSubgroup.map (QuotientGroup.mk' V.toSubgroup)).card_mul_index
  rw [Subgroup.index_map_eq _ (QuotientGroup.mk'_surjective _) (by rw [QuotientGroup.ker_mk']; exact fun x hx => (hV hx).2), hb] at h2
  refine ⟨V, Nat.dvd_of_mul_dvd_mul_right (pow_pos (Fact.out : p.Prime).pos b) ?_⟩
  rw [h2, ← pow_add]
  exact (pow_dvd_pow p ((pow_le_pow_iff_right₀ (Fact.out : p.Prime).one_lt).1 h1)).trans (dvd_of_eq ha.symm)

theorem measures_SJ_holds : InfiniteProfiniteGroupLemma := by
  classical
  intro p _ F I _ _ _ _ _ x j k φ hp hd
  let T (y : F) (ξ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
    ⟨fun t => ξ (y • t), ξ.isLocallyConstant.comp_continuous (by fun_prop)⟩
  let M : AddSubgroup ((Fin (j + 1) → F) → ZMod (p ^ k)) :=
    { carrier := {f | ∃ ψ : I → LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)), ∀ t, f t = ∑ i, (ψ i (x i • t) - ψ i t)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro a b ⟨u, hu⟩ ⟨v, hv⟩
        refine ⟨u + v, fun t => ?_⟩
        rw [Pi.add_apply, hu, hv, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp; ring
      neg_mem' := by
        rintro a ⟨u, hu⟩
        refine ⟨-u, fun t => ?_⟩
        rw [Pi.neg_apply, hu, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          change _ = - u i _ - - u i _
          ring }
  have h1 : ∀ y ∈ Subgroup.closure (Set.range x), ∀ ξ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)), (fun t => ξ (y • t) - ξ t) ∈ M := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine fun ξ => ⟨Pi.single i ξ, fun t => ?_⟩
      rw [Finset.sum_eq_single i (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
      simp
    | one => intro ξ; convert M.zero_mem using 1; funext t; simp
    | mul y z _ _ hy hz => intro ξ; convert M.add_mem (hz (T y ξ)) (hy ξ) using 1; funext t; simp [T, mul_smul]
    | inv y _ hy => intro ξ; convert M.neg_mem (hy (T y⁻¹ ξ)) using 1; funext t; simp [T]
  have lv : ∀ ξ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)), ∃ U : OpenNormalSubgroup F, ∀ u ∈ U, ∀ t, ξ (u • t) = ξ t := fun ξ => by
    obtain ⟨U, hU⟩ := exists_level_of_locallyConstant_pi ξ ξ.isLocallyConstant
    refine ⟨U, fun u hu t => hU _ _ fun i => ?_⟩
    have := U.isNormal'.conj_mem _ hu (t i)⁻¹
    rw [inv_inv, mul_assoc] at this
    exact this
  have h2 : ∀ (y : F) (ξ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))), (fun t => ξ (y • t) - ξ t) ∈ M := fun y ξ => by
    obtain ⟨U, hU⟩ := lv ξ
    obtain ⟨z, hz, hz'⟩ := hd.inter_open_nonempty _ (U.isOpen.preimage (continuous_mul_const y⁻¹)) ⟨y, by simp⟩
    convert h1 z hz' ξ using 2 with t
    rw [← hU _ hz, ← mul_smul]; simp
  obtain ⟨U, hU⟩ := lv φ
  obtain ⟨V, hV⟩ := exists_pow_dvd_card_map_quotient hp U k
  have : Finite (F ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
  let q := QuotientGroup.mk' V.toSubgroup
  have hq : IsLocallyConstant q := by
    have : DiscreteTopology (F ⧸ V.toSubgroup) := QuotientGroup.discreteTopology V.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  let H := U.toSubgroup.map q
  have := Fintype.ofFinite H
  choose u hu hu' using fun h : H => h.2
  let s : F ⧸ V.toSubgroup → F ⧸ V.toSubgroup := fun y => (Quotient.mk (QuotientGroup.rightRel H) y).out
  have s1 : ∀ y, y * (s y)⁻¹ ∈ H := fun y => QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel H) y)
  have s2 : ∀ (h : H) y, s (h * y) = s y := fun h y => congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp)))
  let θ : F ⧸ V.toSubgroup → ZMod (p ^ k) := fun y => if y = s y then 1 else 0
  have s3 : ∀ y, ∑ h : H, θ (h * y) = 1 := fun y => by
    rw [Finset.sum_eq_single ⟨_, inv_mem (s1 y)⟩ (fun b _ hb => if_neg fun h => hb (Subtype.ext (by
      rw [s2] at h; simp [← h]))) (by simp)]
    exact if_pos (by rw [s2]; simp)
  let ξ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
    ⟨fun t => φ t * θ (q (t 0)), φ.isLocallyConstant.mul ((hq.comp θ).comp_continuous (continuous_apply 0))⟩
  change ⇑φ ∈ M
  convert M.sum_mem (t := Finset.univ) fun h _ => h2 (u h) ξ using 1
  funext t
  have e : ∀ h, ξ (u h • t) = φ t * θ (h * q (t 0)) := fun h => by
    change φ _ * θ (q (u h * t 0)) = _
    rw [hU _ (hu h), map_mul, hu']
  rw [Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul,
    (ZMod.natCast_eq_zero_iff _ _).2 hV, zero_mul, sub_zero]
  simp only [e, ← Finset.mul_sum, s3, mul_one]
end ProPGrothendieck.CuspidalExtension
