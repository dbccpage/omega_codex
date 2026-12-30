import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootLifting.AbelianStep
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootLifting.CharacterClasses

noncomputable section
namespace ProPGrothendieck.SO.A
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SO.U (proP_surfaceGroup₂ IsSaturatedLatticePreimage Kb)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {k : MulAut Y.Q} {U U' B B' : Subgroup Y.Q}

theorem continuous_pow_and_mem_of_Kb (kb : Kb U k B) (m : ℕ) : Continuous ⇑(k ^ m) ∧ ∀ y ∈ U, (k ^ m) y ∈ U ∧ (k ^ m) y * y⁻¹ ∈ B := by
  induction m with
  | zero => exact ⟨continuous_id, fun y h => ⟨h, by simp⟩⟩
  | succ m i =>
    refine ⟨by rw [pow_succ']; exact kb.1.comp i.1, fun y h => ?_⟩
    obtain ⟨a, b⟩ := i.2 y h
    rw [pow_succ', MulAut.mul_apply]
    refine ⟨(kb.2 _).1.2 a, ?_⟩
    have := B.mul_mem ((kb.2 _).2 a) b
    rwa [mul_assoc, inv_mul_cancel_left] at this

theorem exists_root_above_congr_root_below (le : U' ≤ U) (bb : B' ≤ B) (o' : IsOpen (U' : Set Y.Q)) (st : IsSaturatedLatticePreimage U B) {r r' : ℕ} {c : Fin r → U} {c' : Fin r' → U'} (kb : Kb U k B) (kb' : Kb U' k B') (rt : SO.U.HasRootsOnCharacters U k B c) (rt' : SO.U.HasRootsOnCharacters U' k B' c') (ne : B ≠ U)
    (j : Fin r') : ∃ i, (c i : Y.Q)⁻¹ * c' j ∈ B := by
  have hp := (Fact.out : p.Prime)
  have o := Subgroup.isOpen_mono le o'
  obtain ⟨N, l, n⟩ := exists_cr_le_of_sf proP_surfaceGroup₂ Y.sf o'
  have nn : N.Normal := ⟨fun y m q => n.2 (MulAut.conj q) (show Continuous fun y => q * y * q⁻¹ by fun_prop) y m⟩
  have := N.quotient_finite_of_isOpen n.1
  obtain ⟨y, my, yb⟩ := SetLike.not_le_iff_exists.1 fun h : N ≤ B => ne (le_antisymm (fun y m => ((st y).1 m).1) fun y m => mem_of_pow_mem_of_St st m N.index_ne_zero_of_finite (h (N.pow_index_mem y)))
  obtain ⟨m, m0, hm⟩ := exists_pow_trivial_mod_characteristic n kb.1
  obtain ⟨cκ, hB⟩ := continuous_pow_and_mem_of_Kb kb m
  have R : ∀ (_ : N ≤ U') (wu : U' ≤ U), ∃ η τ : ℝ, η < 1 ∧ τ < 1 ∧ ∀ (ψ : U →* ℂ_[p]) (κW : U' → U'), (∀ z, (κW z : Y.Q) = (k ^ m) z) → Continuous ψ → (∃ n, ∀ u, ψ u ^ p ^ n = 1) → B.subgroupOf U ≤ ψ.ker →
      η ≤ ‖ψ ⟨y, le (l my)⟩ - 1‖ → ∀ t, isCohomologyEigenvalue (ψ.comp (Subgroup.inclusion wu)) κW t → ∃ i, ‖t - ψ (c i) ^ m‖ ≤ τ := by
    refine open_subgroup_induction_abelian_steps proP_surfaceGroup₂ o' le (fun W => ∀ (_ : N ≤ W) (wu : W ≤ U), ∃ η τ : ℝ, η < 1 ∧ τ < 1 ∧ ∀ (ψ : U →* ℂ_[p]) (κW : W → W), (∀ z, (κW z : Y.Q) = (k ^ m) z) → Continuous ψ → (∃ n, ∀ u, ψ u ^ p ^ n = 1) → B.subgroupOf U ≤ ψ.ker →
      η ≤ ‖ψ ⟨y, le (l my)⟩ - 1‖ → ∀ t, isCohomologyEigenvalue (ψ.comp (Subgroup.inclusion wu)) κW t → ∃ i, ‖t - ψ (c i) ^ m‖ ≤ τ) ?_ ?_
    · intro _ wu
      refine ⟨1 / 2, 0, by norm_num, one_pos, fun ψ κW hW cψ _ kψ hy t ev => ?_⟩
      obtain ⟨_, a1, a2⟩ := cocycles_finite_and_stable_of_character o kb cψ kψ
      obtain ⟨A, on⟩ := exists_induced_cohomology_operator a2 a1
      have e : κW = (fun z : U => (⟨_, (kb.2 z).1.2 z.2⟩ : U))^[m] := funext fun z => Subtype.ext ((hW z).trans (coe_iterate_eq_pow_apply (fun _ => rfl) m z).symm)
      rw [show ψ.comp (Subgroup.inclusion wu) = ψ from MonoidHom.ext fun _ => rfl, e] at ev
      obtain ⟨a, ha, rfl⟩ := exists_eigenvalue_pow_eq_of_iterate on m0 ev
      obtain ⟨i, rfl⟩ := (hasEigenvalue_iff_of_det_eq_prod (fun t => rt _ ψ A t (fun _ => rfl) cψ (fun e => by
        rw [e] at hy
        norm_num at hy) kψ on) a).1 ha
      exact ⟨i, by simp⟩
    · intro V vu O ab RV no ou
      obtain ⟨η, τ, η1, τ1, HV⟩ := RV (no.trans ab.2.1) vu
      obtain ⟨δ, D, δ0, δ1, HS⟩ := exists_near_eigenvalues_of_abelian_step (p := p) ab no n cκ hm
      obtain ⟨η', hη'⟩ : ∃ η', η' = max η ((1 + δ) / 2) := ⟨_, rfl⟩
      have e1 : η' < 1 := hη' ▸ max_lt η1 (by linarith)
      have e2 : δ < η' := hη' ▸ lt_max_of_lt_right (by linarith)
      have e3 : η ≤ η' := hη' ▸ le_max_left _ _
      have e0 : 0 < η' := δ0.trans_lt e2
      obtain ⟨t₁, t0, t1, ht⟩ := exists_lt_one_lt_pow (div_nonneg δ0 e0.le) ((div_lt_one e0).2 e2) D
      refine ⟨η', max t₁ τ, e1, max_lt t1 τ1, fun ψ κO hO cψ pn kψ hy t ev => ?_⟩
      have sV : ∀ z : V, (k ^ m) z ∈ V := fun z => by
        have := V.mul_mem (ab.2.1 (no (hm z))) z.2
        rwa [inv_mul_cancel_right] at this
      have HV' := HV ψ (fun z => ⟨(k ^ m) z, sV z⟩) (fun _ => rfl) cψ pn kψ (e3.trans hy)
      obtain ⟨n', pn'⟩ := pn
      have a1 : ∀ i, ‖ψ (c i) ^ m‖ = 1 := fun i => by rw [norm_pow, norm_eq_one_of_pow_eq_one_padicComplex (pow_ne_zero n' hp.ne_zero) (pn' _), one_pow]
      have kV : ∀ u : V, (ψ.comp (Subgroup.inclusion vu)) (⟨(k ^ m) u, sV u⟩ : V) = (ψ.comp (Subgroup.inclusion vu)) u := fun u => by
        change ψ (Subgroup.inclusion vu ⟨(k ^ m) u, sV u⟩) = ψ (Subgroup.inclusion vu u)
        rw [← inv_mul_cancel_right (Subgroup.inclusion vu ⟨(k ^ m) u, sV u⟩) (Subgroup.inclusion vu u), map_mul,
          show ψ (Subgroup.inclusion vu ⟨(k ^ m) u, sV u⟩ * (Subgroup.inclusion vu u)⁻¹) = 1 from kψ (hB u.1 (vu u.2)).2, one_mul]
      have ee : (ψ.comp (Subgroup.inclusion vu)).comp (Subgroup.inclusion ab.2.1) = ψ.comp (Subgroup.inclusion ou) := MonoidHom.ext fun _ => rfl
      obtain ⟨s, sc, se, sp⟩ := HS (ψ.comp (Subgroup.inclusion vu)) (fun z => ⟨(k ^ m) z, sV z⟩) κO (fun _ => rfl) hO (cψ.comp (continuous_inclusion vu)) ⟨n', fun u => pn' _⟩ kV (fun μ e => by
        obtain ⟨i, hi⟩ := HV' μ e
        rw [show μ = (μ - ψ (c i) ^ m) + ψ (c i) ^ m by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hi.trans τ1.le) (a1 i).le)) ⟨y, ab.2.1 (no my)⟩ (e2.trans_le hy) t (by rw [ee]; exact ev)
      obtain ⟨μ, mμ, lt⟩ := exists_lt_of_multiset_prod_le _ t0 t1 ht s sc (sp.trans (div_le_div_of_nonneg_left δ0 e0 hy))
      obtain ⟨i, hi⟩ := HV' μ (se μ mμ)
      refine ⟨i, ?_⟩
      rw [show t - ψ (c i) ^ m = (t - μ) + (μ - ψ (c i) ^ m) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max lt.le hi)
  obtain ⟨η, τ, η1, τ1, H⟩ := R l le
  by_contra! h
  obtain ⟨ψ, cψ, pn, k1, k2⟩ := exists_finite_order_character_far_from_one st o (insert ⟨y, le (l my)⟩ (Finset.univ.image fun i => ((c i)⁻¹ * Subgroup.inclusion le (c' j)) ^ m)) (by
    simp only [Finset.forall_mem_insert, Finset.forall_mem_image]
    exact ⟨yb, fun i _ q => h i (mem_of_pow_mem_of_St st (U.mul_mem (U.inv_mem (c i).2) (le (c' j).2)) m0.ne' q)⟩) (max_lt (max_lt η1 τ1) one_pos)
  simp only [Finset.forall_mem_insert, Finset.forall_mem_image] at k2
  have c2 := cψ.comp (continuous_inclusion le)
  have k3 : B'.subgroupOf U' ≤ (ψ.comp (Subgroup.inclusion le)).ker := fun z m => k1 (bb m)
  obtain ⟨_, b1, b2⟩ := cocycles_finite_and_stable_of_character o' kb' c2 k3
  obtain ⟨A', a'⟩ := exists_induced_cohomology_operator b2 b1
  have y1 : ψ ⟨y, le (l my)⟩ ≠ 1 := fun e => by
    have := (le_max_right _ _).trans_lt k2.1
    rw [e, sub_self, norm_zero] at this
    exact lt_irrefl _ this
  have ev := isCohomologyEigenvalue_iterate_pow a' m ((hasEigenvalue_iff_of_det_eq_prod (fun t => rt' _ _ A' t (fun _ => rfl) c2 (fun e => y1 (DFunLike.congr_fun e ⟨y, l my⟩)) k3 a') _).2 ⟨j, rfl⟩)
  obtain ⟨i, hi⟩ := H ψ _ (fun z => coe_iterate_eq_pow_apply (fun _ => rfl) m z) cψ pn k1 (((le_max_left _ _).trans (le_max_left _ _)).trans k2.1.le) _ ev
  have q : ψ (c i) * ψ (c i)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  obtain ⟨n', pn'⟩ := pn
  rw [show (ψ.comp (Subgroup.inclusion le)) (c' j) ^ m - ψ (c i) ^ m = ψ (c i) ^ m * (ψ (((c i)⁻¹ * Subgroup.inclusion le (c' j)) ^ m) - 1) by
    rw [mul_sub, mul_one, map_pow, map_mul, ← mul_pow, ← mul_assoc, q, one_mul]; rfl, norm_mul, norm_pow, norm_eq_one_of_pow_eq_one_padicComplex (pow_ne_zero n' hp.ne_zero) (pn' _), one_pow, one_mul] at hi
  exact absurd hi (not_le.2 (((le_max_right _ _).trans (le_max_left _ _)).trans_lt (k2.2 (Finset.mem_univ i))))

theorem roots_map_onto_roots : RootsMapOntoRoots := fun _ _ _ _ _ _ _ _ le bb o' st _ _ _ _ _ _ _ _ kb kb' rt rt' ne => ⟨exists_root_below_congr_root_above le bb o' st kb kb' rt rt' ne, exists_root_above_congr_root_below le bb o' st kb kb' rt rt' ne⟩
end ProPGrothendieck.SO.A
