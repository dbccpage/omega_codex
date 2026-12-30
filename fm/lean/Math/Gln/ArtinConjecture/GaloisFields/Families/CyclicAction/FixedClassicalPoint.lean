import Gln.ArtinConjecture.GaloisFields.Families.CyclicAction.ActionOnLevels
import Gln.ArtinConjecture.GaloisFields.Families.FamilyBaseChange.Uniqueness
import Gln.ArtinConjecture.GaloisFields.Families.Oldforms.HeckePolynomialBlocks
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.InvariantForms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F12_zero
open ArtinGalois.Fam ArtinGalois.Fam.F12_zero
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

theorem uni {β : ℕ → Type} [∀ n, Nonempty (β n)] {Q : ∀ n, β n → Prop} (h : ∀ t : ∀ n, β n, ∀ᶠ n in NatHyperfilter₂, Q n (t n)) :
    ∀ᶠ n in NatHyperfilter₂, ∀ a, Q n a := by
  let t : ∀ n, β n := fun n => Classical.epsilon fun a => ¬ Q n a
  refine (h t).mono fun n hn a => ?_
  by_contra ha
  exact Classical.epsilon_spec (p := fun a => ¬ Q n a) ⟨a, ha⟩ hn

theorem isUnit_ringZPow {R : Type} [CommRing R] {x : R} (h : IsUnit x) (e : ℤ) : IsUnit (ringZPow x e) := by
  unfold ringZPow
  split_ifs
  · exact h.pow _
  · exact h.ringInverse.pow _

section
variable {B : Base} {D D' : Datum B} {c : Coef B} {A : F0 D} {A' : F0 D'} {f : ℕ} {Y : Cyc A A' f}

theorem mv_norm (w : RamanujanSelberg.Pl D'.K) : Ideal.absNorm (mv Y w).asIdeal = Ideal.absNorm w.asIdeal := by
  obtain ⟨P, hP, h'⟩ := mv_spec Y w
  rw [← hP.2, ← h'.2]
  exact ArtinGaloisProofs.F8T_form.norm_smul D'.K Y.γ (generator_apply_mem_K Y) (generator_inv_apply_mem_K Y) P

variable (G : Gd Y)

include G in
theorem Gd.off_mv {w : ℕ → RamanujanSelberg.Pl D'.K} (h : Off D' w) : Off D' fun n => mv Y (w n) := by
  filter_upwards [h, G.ok] with n hn ho
  exact fun h' => hn ((G.in_mv ho _).1 h')

theorem coeff_heckePolynomial (n : ℕ) (w : PlaceOutsideLevel D' n) (k : ℕ) (hk : k ≤ D'.N) : (LevelHeckePolynomial D' c n w).coeff k =
    ((-1) ^ k * ringZPow ((Ideal.absNorm w.1.asIdeal : ℕ) : AbstractLevelHeckeAlgebra D' c n) (((k * (k - 1) / 2 : ℕ) : ℤ) - ((k * B.b : ℕ) : ℤ))) *
      T D' c n w k := by
  simp only [LevelHeckePolynomial, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff.2 hk, if_true]

variable [CanP] {𝔊' : Loci D' c} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ} (𝓕' : FamilyThroughAnchor 𝔊' φ0')

theorem Gd.inv_point (hS : WeightRingProperties) {χ : Arith D'} {x : 𝓕'.TT →+* Ql B.p} {Fs : ℕ → RamanujanSelberg.G D'.K D'.N → ℂ}
    (hA : 𝓕'.Appr χ x Fs) (hn1 : ∀ a, ‖x a‖ ≤ 1)
    (hs : ∀ s, x (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ (Y.sS c s)) = x (algebraMap (WeightDiamondIwasawaAlgebra D' c) _ s))
    (hw : ∀ w, Off D' w → (𝓕'.FamilyHeckePolynomial fun n => mv Y (w n)).map x = (𝓕'.FamilyHeckePolynomial w).map x) (t : bT D' c) :
    x (𝓕'.πT (G.bt c t)) = x (𝓕'.πT t) := by
  obtain ⟨g, -, hg⟩ := hA.2.1
  have hb : ∀ᶠ n in NatHyperfilter₂, ∀ a, ‖g n a‖ ≤ 1 := by
    have h2 : ∀ᶠ n in NatHyperfilter₂, ∀ a, ‖g n a‖ < 2 := uni fun u =>
      ((hg u).norm).eventually (gt_mem_nhds (lt_of_le_of_lt (hn1 _) one_lt_two))
    refine h2.mono fun n hn a => le_of_not_gt fun ha => ?_
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 : ℝ) ha
    have := hn (a ^ k)
    rw [map_pow, norm_pow] at this
    exact lt_irrefl _ (hk.trans this)
  suffices key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in NatHyperfilter₂, ∀ ho : G.Ok n, ∀ a, ‖g n (G.tN c ho a) - g n a‖ ≤ ε by
    have hd : Tendsto (fun n => g n ((G.bt c t).at n) - g n (t.at n)) NatHyperfilter₂
        (𝓝 (x (𝓕'.πT (G.bt c t)) - x (𝓕'.πT t))) := (hg _).sub (hg t)
    refine sub_eq_zero.1 (tendsto_nhds_unique hd (NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_))
    filter_upwards [key (ε / 2) (half_pos hε), G.ok] with n hn ho
    rw [G.bt_at_eq_tN c ho t]
    exact lt_of_le_of_lt (hn ho _) (half_lt_self hε)
  intro ε hε
  have hclose : ∀ u v : bT D' c, x (𝓕'.πT u) = x (𝓕'.πT v) → ∀ᶠ n in NatHyperfilter₂, ‖g n (u.at n) - g n (v.at n)‖ ≤ ε := by
    intro u v e
    have h0 := ((hg u).sub (hg v)).norm
    rw [show (x.comp 𝓕'.πT) u - (x.comp 𝓕'.πT) v = 0 from sub_eq_zero.2 e, norm_zero] at h0
    exact (h0.eventually (gt_mem_nhds hε)).mono fun n h => le_of_lt h
  have hsc : ∀ᶠ n in NatHyperfilter₂, ∀ s : LevelWeightDiamondAlgebra D' c n,
      ‖g n (algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n) (G.sN c n s)) - g n (algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n) s)‖ ≤ ε :=
    uni fun s => by
      obtain ⟨l, -, hl⟩ := (hS B D' c).2.1
      have h1 : IsLimS D' c s (l s) := (hl s _).2 rfl
      refine hclose (levelwiseAlgebraMap D' c fun n => G.sN c n (s n)) (levelwiseAlgebraMap D' c s) ?_
      show x (algebraMap 𝓕'.A 𝓕'.TT (𝓕'.π _)) = x (algebraMap 𝓕'.A 𝓕'.TT (𝓕'.π _))
      rw [𝓕'.compat _ _ (G.lim c s _ h1), 𝓕'.compat _ _ h1]
      exact hs (l s)
  have hT : ∀ i, i ≤ D'.N → ∀ᶠ n in NatHyperfilter₂, ∀ ho : G.Ok n, ∀ w : PlaceOutsideLevel D' n,
      ‖g n (T D' c n (G.mvG ho w) i) - g n (T D' c n w i)‖ ≤ ε := by
    intro i hi
    by_cases hP : Nonempty (RamanujanSelberg.Pl D'.K)
    swap
    · exact Eventually.of_forall fun n _ w => (hP ⟨w.1⟩).elim
    suffices h : ∀ᶠ n in NatHyperfilter₂, ∀ w : RamanujanSelberg.Pl D'.K, ∀ ho : G.Ok n, ∀ h : ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) w,
        ‖g n (T D' c n (G.mvG ho ⟨w, h⟩) i) - g n (T D' c n ⟨w, h⟩ i)‖ ≤ ε from
      h.mono fun n hn ho w => hn w.1 ho w.2
    refine uni (β := fun _ => RamanujanSelberg.Pl D'.K) fun w => ?_
    rcases Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => em (D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.AuxiliaryPlaceSet₂ n) (w n)))
      with h | h
    · exact h.mono fun n hn _ h' => (h' hn).elim
    have e : x (𝓕'.πT ((LimitHeckePolynomial₂ D' c fun n => mv Y (w n)).coeff i)) = x (𝓕'.πT ((LimitHeckePolynomial₂ D' c w).coeff i)) := by
      simpa [FamilyThroughAnchor.FamilyHeckePolynomial, coeff_map] using congrArg (fun P : (Ql B.p)[X] => P.coeff i) (hw w h)
    filter_upwards [hclose _ _ e, h, hb, G.ok] with n hn h0 hb1 _ ho h0'
    have e1 : ((LimitHeckePolynomial₂ D' c fun n => mv Y (w n)).coeff i).at n = (LevelHeckePolynomial D' c n (G.mvG ho ⟨w n, h0⟩)).coeff i := by
      have := congrArg (fun P => P.coeff i)
        (ArtinGaloisProofs.F9o_uniq.map_heckePolynomial_levelProj (c := c) (fun n => mv Y (w n)) n (G.mvG ho ⟨w n, h0⟩).2)
      rw [Polynomial.coeff_map] at this
      exact this
    have e2 : ((LimitHeckePolynomial₂ D' c w).coeff i).at n = (LevelHeckePolynomial D' c n ⟨w n, h0⟩).coeff i := by
      have := congrArg (fun P => P.coeff i) (ArtinGaloisProofs.F9o_uniq.map_heckePolynomial_levelProj (c := c) w n h0)
      rw [Polynomial.coeff_map] at this
      exact this
    rw [e1, e2, coeff_heckePolynomial n _ i hi, coeff_heckePolynomial n _ i hi, show Ideal.absNorm (G.mvG ho ⟨w n, h0⟩).1.asIdeal =
      Ideal.absNorm (w n).asIdeal from mv_norm _, ← map_sub, ← mul_sub, map_mul, map_sub, norm_mul] at hn
    have hu : IsUnit ((-1 : AbstractLevelHeckeAlgebra D' c n) ^ i * ringZPow ((Ideal.absNorm (w n).asIdeal : ℕ) : AbstractLevelHeckeAlgebra D' c n)
        (((i * (i - 1) / 2 : ℕ) : ℤ) - ((i * B.b : ℕ) : ℤ))) := by
      refine (isUnit_one.neg.pow _).mul (isUnit_ringZPow ?_ _)
      simpa using ((ArtinGaloisProofs.OldFormDetection.isUnit_q (c := c) ⟨w n, h0⟩).map (algebraMap c.O (WeightIwasawaAlgebra D' c))).map
        ((algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n)).comp (algebraMap (WeightIwasawaAlgebra D' c) (LevelWeightDiamondAlgebra D' c n)))
    obtain ⟨u, hu⟩ := hu
    rw [← hu] at hn
    have h1 : (1 : ℝ) = ‖g n u‖ * ‖g n ↑u⁻¹‖ := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    have h2 : 1 ≤ ‖g n u‖ := h1.le.trans (mul_le_of_le_one_right (norm_nonneg _) (hb1 _))
    exact (le_mul_of_one_le_left (norm_nonneg _) h2).trans hn
  have hT' := (Finset.range (D'.N + 1)).eventually_all.2 fun i hi => hT i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  filter_upwards [hb, hsc, hT'] with n hb hsc hT ho a
  have hadd : ∀ a b, ‖g n (G.tN c ho a) - g n a‖ ≤ ε → ‖g n (G.tN c ho b) - g n b‖ ≤ ε →
      ‖g n (G.tN c ho (a + b)) - g n (a + b)‖ ≤ ε := fun a b ha hb' => by
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb')
  have hmul : ∀ a b, ‖g n (G.tN c ho a) - g n a‖ ≤ ε → ‖g n (G.tN c ho b) - g n b‖ ≤ ε →
      ‖g n (G.tN c ho (a * b)) - g n (a * b)‖ ≤ ε := fun a b ha hb' => by
    rw [map_mul, map_mul, map_mul, show ∀ p q r s : Ql B.p, p * q - r * s = p * (q - s) + (p - r) * s from
      fun p q r s => by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (hb _)).trans hb'
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hb _)).trans ha
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  show ‖g n (G.tN c ho (AbstractLevelHeckeAlgebra.mk D' c P)) - g n (AbstractLevelHeckeAlgebra.mk D' c P)‖ ≤ ε
  induction P using MvPolynomial.induction_on with
  | C s =>
    show ‖g n (G.tN c ho (algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n) s)) - g n (algebraMap (LevelWeightDiamondAlgebra D' c n) (AbstractLevelHeckeAlgebra D' c n) s)‖ ≤ ε
    rw [G.tN_algebraMap_eq_algebraMap_sN]
    exact hsc s
  | add p q hp hq =>
    rw [show AbstractLevelHeckeAlgebra.mk D' c (p + q) = AbstractLevelHeckeAlgebra.mk D' c p + AbstractLevelHeckeAlgebra.mk D' c q from map_add _ _ _]
    exact hadd _ _ hp hq
  | mul_X p z hp =>
    rw [show AbstractLevelHeckeAlgebra.mk D' c (p * MvPolynomial.X z) = AbstractLevelHeckeAlgebra.mk D' c p * AbstractLevelHeckeAlgebra.mk D' c (MvPolynomial.X z) from map_mul _ _ _]
    refine hmul _ _ hp ?_
    rcases z with ⟨w, i⟩ | w
    · have e : T D' c n w (i.val + 1) = AbstractLevelHeckeAlgebra.mk D' c (MvPolynomial.X (Sum.inl (w, i))) := by
        rw [T, dif_pos ⟨Nat.succ_pos _, i.isLt⟩]
        rfl
      show ‖g n (G.tN c ho (AbstractLevelHeckeAlgebra.mk D' c (MvPolynomial.X (Sum.inl (w, i))))) - g n _‖ ≤ ε
      rw [← e, G.tN_hecke_eq_hecke_mvG]
      exact hT _ (Finset.mem_range.2 (Nat.succ_lt_succ i.isLt)) ho w
    · set L := AbstractLevelHeckeAlgebra.mk D' c (MvPolynomial.X (Sum.inl (w, lastIndex₂ D'))) with hL
      set R := AbstractLevelHeckeAlgebra.mk D' c (MvPolynomial.X (Sum.inr w)) with hR
      show ‖g n (G.tN c ho R) - g n R‖ ≤ ε
      have hLR : L * R = 1 := by
        have : L * R - 1 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨w, rfl⟩)
        exact sub_eq_zero.1 this
      have a1 : g n L * g n R = 1 := by rw [← map_mul, hLR, map_one]
      have a2 : g n (G.tN c ho L) * g n (G.tN c ho R) = 1 := by rw [← map_mul, ← map_mul, hLR, map_one, map_one]
      have e : g n (G.tN c ho R) - g n R = g n (G.tN c ho R) * g n R * (g n L - g n (G.tN c ho L)) := by
        linear_combination (-(g n (G.tN c ho R))) * a1 + g n R * a2
      rw [e, norm_mul, norm_mul, norm_sub_rev]
      refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hb _) (norm_nonneg _) (hb _))).trans ?_
      have hN : T D' c n w D'.N = L := by
        rw [hL, T, dif_pos ⟨ArtinGaloisProofs.F8T_form.n_pos B, le_rfl⟩]
        rfl
      rw [← hN, G.tN_hecke_eq_hecke_mvG]
      exact hT _ (Finset.mem_range.2 (Nat.lt_succ_self _)) ho w

end
end ArtinGaloisProofs.F12_zero
