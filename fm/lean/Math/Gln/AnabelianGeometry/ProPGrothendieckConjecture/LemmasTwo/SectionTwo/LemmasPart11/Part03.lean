import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart11.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions MulAut ProPGrothendieck.IR
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
theorem e1_z {p h : ℕ} [Fact p.Prime] (s : Multiplicative ℤ_[p] →* PadicCoordinateGroup p h) (c : Continuous s) (x : ℤ_[p]) : (s (ofAdd x)).toAdd = x • (s (ofAdd 1)).toAdd :=
  have : T2Space (PadicCoordinateGroup p h) := inferInstanceAs (T2Space (Fin h → ℤ_[p]))
  congrArg toAdd (DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one s (AddMonoidHom.toMultiplicative (.mk' (· • (s (ofAdd 1)).toAdd) fun _ _ => add_smul ..)) c (show Continuous fun y : ℤ_[p] => y • (s (ofAdd 1)).toAdd by fun_prop)
    (congrArg ofAdd (one_smul ℤ_[p] (s (ofAdd 1)).toAdd).symm)) (ofAdd x))
set_option maxHeartbeats 800000 in
theorem e1_of (el : LocalActionShape) (ku : TwoKummerClasses) (ka : SeveralTripodsClaim) : E1 := by
  rintro p hp g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 g2 ι Y ⟨a, H⟩ lx
  replace H : TripodConjugateCondition Y a := H
  have q3 : 2 < p ^ 1 := by have := hp.1.two_le; simp; omega
  obtain ⟨α, ⟨lc, v⟩, -⟩ := free_basis_of_isFreeProPOn_top H.1 (Multiplicative (ZMod (p ^ 1))) (.of_card (n := 1) (by simp)) ![ofAdd 1, 1]
  have αa : α a = ofAdd 1 := v 0
  let i : Y.D →* α.ker := Y.i.toMonoidHom.codRestrict _ (e1_D H lc.continuous (v 1))
  obtain ⟨A, hA⟩ : ∃ A : α.ker, A.1 = a ^ p ^ 1 := ⟨⟨_, by rw [MonoidHom.mem_ker, map_pow, αa, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self]; rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℤ → α.ker, ∀ k, (B k).1 = a ^ k * Y.i (Y.c 1) * (a ^ k)⁻¹ := ⟨fun k => conjNormal (a ^ k) (i (Y.c 1)), fun _ => rfl⟩
  have fv := fun r => (ker_compact_proP_free_basis H lc αa hA hB r).2.2
  obtain ⟨_, pp, -⟩ := ker_compact_proP_free_basis H lc αa hA hB 0
  have i1 : ∀ k : ℤ, conjNormal (a ^ k) (i (Y.c 1)) = B k := fun k => Subtype.ext (hB k).symm
  have i0 : ∀ k : ℤ, conjNormal (a ^ k) (i (Y.c 0)) = (B (k + 1))⁻¹ := fun k => Subtype.ext (show a ^ k * Y.i (Y.c 0) * (a ^ k)⁻¹ = (B _).1⁻¹ by rw [H.2.1, hB]; group)
  have td : ∀ h, TotallyDisconnectedSpace (PadicCoordinateGroup p h) := fun h => inferInstanceAs (TotallyDisconnectedSpace (Fin h → ℤ_[p]))
  have t2 : ∀ h, T2Space (PadicCoordinateGroup p h) := fun h => inferInstanceAs (T2Space (Fin h → ℤ_[p]))
  let ρ : ZMod (p ^ 1) ↪ Fin (p ^ 1 + 1) := ⟨fun k => Fin.succ ⟨k.val, k.val_lt⟩, fun k m o => ZMod.val_injective _ (congrArg Fin.val (Fin.succ_injective _ o))⟩
  have ρ0 : ∀ k, ρ k ≠ 0 := fun k => Fin.succ_ne_zero ⟨k.val, k.val_lt⟩
  have ρs : ∀ j : Fin (p ^ 1), ρ ((j.1 : ℤ) : ZMod _) = j.succ := fun j => Fin.ext (show ZMod.val ((j.1 : ℤ) : ZMod (p ^ 1)) + 1 = j.1 + 1 by rw [Int.cast_natCast, ZMod.val_natCast_of_lt j.2])
  obtain ⟨l, cl, hl⟩ := exists_continuous_lift_of_free_basis pp (fv 0) (proP_vv (h := p ^ 1 + 1)) fun j => ofAdd (Pi.single (j.elim 0 Fin.succ) 1)
  have lA : l A = ofAdd (Pi.single 0 1) := hl none
  have lB : ∀ k : ℤ, l (B k) = ofAdd (Pi.single (ρ k) 1) := fun k => by
    obtain ⟨c, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((k : ZMod (p ^ 1)).val) k (p ^ 1)).1 (by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
    rw [show B k = A ^ c * B (0 + (k : ZMod (p ^ 1)).val) * (A ^ c)⁻¹ from Subtype.ext (by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow, hA, hB]; generalize ((k : ZMod (p ^ 1)).val : ℤ) = r at e; generalize p ^ 1 = N at e; rw [eq_add_of_sub_eq e]; group), map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    exact hl (some ⟨_, ZMod.val_lt _⟩)
  have ne : ∀ {k m : ℤ}, k < m → m < k + (p ^ 1 : ℕ) → ρ k ≠ ρ m := fun u v o => (Int.le_of_dvd (sub_pos.2 u) ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (ρ.injective o))).not_gt (by omega)
  let β : Fin (p ^ 1 + 1) → α.ker := Fin.cases A fun j => B j.1
  have lβ : ∀ t, l (β t) = ofAdd (Pi.single t 1) := Fin.cases lA fun j => (lB j.1).trans (by rw [ρs])
  have dn : ∀ G : Subgroup α.ker, IsClosed (G : Set α.ker) → (∀ t, β t ∈ G) → ∀ y, y ∈ G := fun G c m => mem_closed_subgroup_of_basis_mem₂ pp (fv 0) G c (Option.forall.2 ⟨m 0, fun j => show B (0 + j.1) ∈ G from (zero_add (j.1 : ℤ)).symm ▸ m j.succ⟩)
  have fr := fun r : ℤ => e1_fr (tripodConjugateCondition_conj_zpow H r) lc αa hA (B := fun k => B (k + r)) (fun k => (hB _).trans (show _ = a ^ k * (a ^ r * Y.i (Y.c 1) * (a ^ r)⁻¹) * (a ^ k)⁻¹ by group)) cl (ρ := (Equiv.addRight (r : ZMod _)).toEmbedding.trans ρ)
    (fun k => (lB _).trans (by rw [Int.cast_add]; rfl)) ku p2 (el p g n K Ω P E X p2 g2 ι _ a (tripodConjugateCondition_conj_zpow H r))
  obtain ⟨𝓖, zd, kp⟩ := ka p g n K Ω P E X p2 g2 lx ι _ _ l (Fin (p ^ 1 + 1)) _ _ _ (fun r => (fr (r.1 - 1)).1) ((eventually_gt_atTop 0).mono fun v v0 => ⟨fun t => 1 + t.1 * p ^ v, fun r => by
    have pv : (p : ℤ) ∣ p ^ v := dvd_pow_self _ v0.ne'
    have p1 : ¬ (p : ℤ) ∣ 1 := (Nat.prime_iff_prime_int.1 hp.1).not_dvd_one
    refine ⟨Fin.forall_fin_two.2 ⟨by simpa [Pi.single_apply, dvd_add_right, dvd_add_left, pv.mul_left] using p1, by simpa [Pi.single_apply, dvd_add_left, pv.mul_left] using p1⟩, ?_⟩
    generalize ((r.1 - 1 : ℤ) : ZMod (p ^ 1)) = x
    rw [show ∑ k, _ = (p : ℤ) ^ v * (((0 + x).val : ℤ) - (1 + x).val) by simp [Pi.single_apply, ρ, -ZMod.natCast_val]; ring]
    refine emultiplicity_eq_coe.2 ⟨dvd_mul_right _ _, fun o => ?_⟩
    rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)), ← pow_one (p : ℤ), ← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub] at o
    exact (ne (k := 0) (m := 1) one_pos (by omega)).symm (congrArg ρ (by simpa using o))⟩).frequently
  clear ka ku el lx hl
  have zc : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  let c : ∀ e, (∀ y, α (KernelConj X e y) = α y) → α.ker →* α.ker := fun e o => ((KernelConj X e).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun x => (o x).trans x.2
  have cc : ∀ e o, Continuous (c e o) := fun e o => (continuous_kernelConj_apply X continuous_const continuous_subtype_val).subtype_mk _
  let M := fun e o => Fintype.linearCombination ℤ_[p] fun t => (l (c e o (β t))).toAdd
  have cM : ∀ e o, Continuous (M e o) := fun e o => show Continuous fun y : _ → ℤ_[p] => ∑ k, y k • _ by fun_prop
  have lM : ∀ e o y, l (c e o y) = ofAdd (M e o (l y).toAdd) := fun e o => dn ((l.comp (c e o)).eqLocus ((AddMonoidHom.toMultiplicative (M e o).toAddMonoidHom).comp l)) (isClosed_eq (cl.comp (cc e o)) ((cM e o).comp cl))
    fun t => show l _ = ofAdd (M e o (l _).toAdd) by simp [lβ, M]
  clear_value M ρ
  refine ⟨⟨α.ker, lc.isOpen_fiber 1⟩, _, l, fun j => (conjNormal (a ^ (j.1 : ℤ))).toMonoidHom.comp i, fun j => ⟨![ρ (j.1 + 1 : ℤ), ρ (j.1 : ℤ)], have := ne (k := j.1) (m := j.1 + 1) (by omega) (by omega); Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun o => (this o.symm).elim⟩, Fin.forall_fin_two.2 ⟨fun o => (this o).elim, fun _ => rfl⟩⟩⟩, β, 𝓖, cl, zd,
    fun j => ⟨⟨_, fun _ => rfl⟩, (congrArg l ((congrArg _ (i0 _)).trans (inv_inv _))).trans (lB _), (congrArg l (i1 _)).trans (lB _), fun k o => ?_⟩, fun f m => ?_, ?_, ?_, fun χ u t => ?_⟩
  · have := j.2
    have := k.2
    have o' : k.1 ≠ j.1 := Fin.val_ne_of_ne o
    have n' : ∀ {k m : ℤ}, k ≠ m → |k - m| ≤ 2 → ρ k ≠ ρ m := fun o w => (lt_or_gt_of_ne o).elim (fun s => ne s (by have := abs_le.1 w; omega)) fun s => (ne s (by have := abs_le.1 w; omega)).symm
    by_cases w : k.1 = j.1 + 1 ∨ k.1 + 2 = j.1
    · exact ⟨0, not_exists.2 (Fin.forall_fin_two.2 ⟨n' (by omega) (abs_le.2 (by omega)), n' (by omega) (abs_le.2 (by omega))⟩)⟩
    exact ⟨1, not_exists.2 (Fin.forall_fin_two.2 ⟨n' (by omega) (abs_le.2 (by omega)), n' (by omega) (abs_le.2 (by omega))⟩)⟩
  · exact dn (MonoidHom.eqLocus (M := Multiplicative ℂ_[p]) (.mk' f m.2.1) (.mk' (fun y => ofAdd (∑ t, zC p ((l y).toAdd t) * f (β t))) fun x y => toAdd.injective <| by simp [add_mul, Finset.sum_add_distrib]))
      (isClosed_eq (X := ℂ_[p]) m.1 (show Continuous fun y => ∑ t, zC p ((l y).toAdd t) * f (β t) from continuous_finsetSum _ fun t _ => (zc.comp ((continuous_apply t).comp cl)).mul continuous_const)) fun t => show f _ = ∑ s, zC p ((l (β t)).toAdd s) * f (β s) by simp [lβ, Pi.single_apply, apply_ite (zC p)]
  · obtain ⟨τ, cτ, hτ⟩ := exists_continuous_lift_of_free_basis (fun N o _ => X.S.pro ⟨N, o⟩) (free_basis_of_isFreeProPOn_top H.1) (proP_vv (h := 1)) ![1, ofAdd 1]
    refine ⟨fun y => zC p ((τ y).toAdd 0), ⟨zc.comp ((continuous_apply 0).comp (cτ.comp continuous_subtype_val)), fun x y => by simp, fun y m => ?_⟩, show zC p ((τ (_ * Y.i _ * _)).toAdd 0) ≠ 0 by simp [show τ (Y.i (Y.c 1)) = _ from hτ 1]⟩
    obtain ⟨t, m⟩ := (H.2.2 _).1 m
    have := DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one ((τ.comp Y.i.toMonoidHom).comp (Y.T.c 2).toMonoidHom) 1 (cτ.comp (Y.i.continuous.comp (Y.T.c 2).continuous)) continuous_const ((congrArg (τ ∘ Y.i) (third_mark_eq_inv_mul Y.T)).trans (by simp [show Y.i (kc Y.T 0) = _ from H.2.1]; exact inv_mul_cancel _))) t
    simp [← isConj_iff_eq.1 (τ.map_isConj m), show τ (Y.i (Y.T.c 2 t)) = 1 from this]
  · have nr : ∀ y {W}, W ∈ 𝓝 y → ∀ᶠ e in 𝓝 1, KernelConj X e y ∈ W := fun y W w => (continuous_kernelConj_apply X continuous_id continuous_const).tendsto' 1 y (by simp) w
    filter_upwards [nr a (lc.eventually_eq _), nr (Y.i (Y.c 1)) (lc.eventually_eq _), eventually_all.2 fun j : Fin 3 => eventually_cusp_conj_cyclotomic_pow X ((Y.cj (a ^ (j.1 : ℤ))).i.comp (Y.T.c 2)) (((tripodConjugateCondition_conj_zpow H _).2.2 _).2 ⟨_, .refl _⟩) ⟨α.ker, lc.isOpen_fiber 1⟩,
      eventually_all.2 fun j : Fin 2 => nr _ ((lc.isOpen_fiber 1).isOpenMap_subtype_val.image_mem_nhds (cl.continuousAt (Metric.ball_mem_nhds (l (B j.1)).toAdd one_pos)))] with e e1 e2 e3 e4
    have o : ∀ y, α (KernelConj X e y) = α y := e1_ex H (s := α.comp (KernelConj X e).toMonoidHom) (lc.continuous.comp (continuous_kernelConj_apply X continuous_const continuous_id)) lc.continuous e1 e2
    have o' : ∀ y, α (KernelConj X e⁻¹ y) = α y := fun y => (o _).symm.trans (by simp)
    generalize (cy p K Ω (X.π e)).1 = x at e3
    have st : ∀ j : Fin 3, M e o (Pi.single (ρ (j.1 + 1 : ℤ)) 1) - M e o (Pi.single (ρ (j.1 : ℤ)) 1) = Pi.single (ρ (j.1 + 1 : ℤ)) x - Pi.single (ρ (j.1 : ℤ)) x := fun j => by
      obtain ⟨r, m, w⟩ := e3 j
      have c2 : l (conjNormal (a ^ (j.1 : ℤ)) (i (Y.T.c 2 (ofAdd 1)))) = ofAdd (Pi.single (ρ (j.1 + 1 : ℤ)) 1 - Pi.single (ρ (j.1 : ℤ)) 1) := by
        rw [show Y.T.c 2 _ = (Y.c 0 * Y.c 1)⁻¹ from third_mark_eq_inv_mul Y.T, map_inv, map_inv, map_mul, map_mul, i0, i1, mul_inv_rev, inv_inv, map_mul, map_inv, lB, lB, mul_comm, ofAdd_sub, div_eq_mul_inv]
      have := lM e o (conjNormal (a ^ (j.1 : ℤ)) (i (Y.T.c 2 (ofAdd 1))))
      rw [c2, show c e o (conjNormal (a ^ (j.1 : ℤ)) (i (Y.T.c 2 (ofAdd 1)))) = ⟨r, m⟩ * conjNormal (a ^ (j.1 : ℤ)) (i (Y.T.c 2 (ofAdd x))) * ⟨r, m⟩⁻¹ from Subtype.ext w, map_mul, map_mul, map_inv, mul_inv_cancel_comm, toAdd_ofAdd, map_sub] at this
      refine ((congrArg toAdd this).symm.trans (e1_z (l.comp (((conjNormal (H := α.ker) (a ^ (j.1 : ℤ)) : α.ker ≃* α.ker).toMonoidHom.comp i).comp (Y.T.c 2).toMonoidHom))
        (cl.comp (Continuous.subtype_mk (show Continuous fun t => a ^ (j.1 : ℤ) * Y.i (Y.T.c 2 t) * (a ^ (j.1 : ℤ))⁻¹ by fun_prop) _)) x)).trans ((congrArg (x • toAdd ·) c2).trans ?_)
      simp [smul_sub, ← Pi.single_smul]
    have al : ∀ j : ℕ, j ≤ 3 → M e o (Pi.single (ρ (j : ℤ)) 1) = Pi.single (ρ (j : ℤ)) x + (M e o (Pi.single (ρ (0 : ℕ)) 1) - Pi.single (ρ (0 : ℕ)) x) := fun j => j.rec (by simp) fun j q w => by
      exact (eq_add_of_sub_eq (st ⟨j, w⟩)).trans ((congrArg _ (q (by omega))).trans ((add_assoc _ _ _).symm.trans (congrArg (· + _) (sub_add_cancel _ _))))
    generalize M e o (Pi.single (ρ (0 : ℕ)) 1) - _ = w at al
    refine ⟨c e o, AddMonoidHom.toMultiplicative (M e o).toAddMonoidHom, w, cc e o, fun y => j_kernelConj X e y, cM e o, LeftInverse.injective (g := M e⁻¹ o') (LinearMap.congr_fun ((Pi.basisFun ℤ_[p] _).ext (f₁ := M e⁻¹ o' ∘ₗ M e o) (f₂ := .id) fun t => ?_)),
      MonoidHom.ext (lM e o), (pi_norm_lt_iff one_pos).2 fun t => ?_, fun j => Fin.forall_fin_two.2 ⟨al (j.1 + 1) j.2, al j.1 j.2.le⟩⟩
    · have := lM e⁻¹ o' (c e o (β t))
      rw [lM e o, show c e⁻¹ o' (c e o (β t)) = β t from Subtype.ext (by simp [c]), lβ] at this
      exact Pi.basisFun_apply ℤ_[p] _ t ▸ this.symm
    obtain ⟨j, n⟩ : ∃ j : Fin 2, t ≠ ρ (j.1 : ℤ) := by_contra fun n => ne (k := 0) (m := 1) one_pos (by omega) ((not_not.1 (not_exists.1 n 0)).symm.trans (not_not.1 (not_exists.1 n 1)))
    obtain ⟨y, u, z⟩ := e4 j
    have := (dist_le_pi_dist _ _ t).trans_lt (show dist (l y).toAdd (l (B j.1)).toAdd < 1 from u)
    rw [show y = c e o (B j.1) from Subtype.ext z, lM e o, lB, toAdd_ofAdd, toAdd_ofAdd, al j (by omega)] at this
    rwa [Pi.add_apply, Pi.single_eq_of_ne n, Pi.single_eq_of_ne n, zero_add, dist_zero_right] at this
  have cψ : Continuous (χ.comp l) := u.1.comp cl
  choose F mF eF using fun (r : ℤ) w => exists_crossedHom_mvPowerSeries_with_values pp (fv r) cψ w
  have uq : ∀ (r : ℤ) (f : α.ker → MvPowerSeries _ ℤ_[p]), f ∈ ContinuousTwistedCocycles (χ.comp l) → f A = 0 → (∀ j : Fin (p ^ 1), f (B (r + j.1)) = 0) → f = 0 := fun r f m s t =>
    funext (mem_closed_subgroup_of_basis_mem₂ pp (fv r) (crossedHomZeroSubgroup (continuous_and_cocycle_of_mem_Zc₂ m).2) (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ m).1 continuous_const) (Option.forall.2 ⟨s, t⟩))
  have co : ∀ (r : ℤ) w t, MvPowerSeries.constantCoeff (w none) = (l A).toAdd t → (∀ j : Fin (p ^ 1), MvPowerSeries.constantCoeff (w (some j)) = (l (B (r + j.1))).toAdd t) → ∀ y, MvPowerSeries.constantCoeff (F r w y) = (l y).toAdd t := fun r w t s s' =>
    mem_closed_subgroup_of_basis_mem₂ pp (fv r) (MonoidHom.eqLocus (M := Multiplicative ℤ_[p]) (.mk' (fun y => ofAdd (MvPowerSeries.constantCoeff (F r w y))) fun x y => by simp [(continuous_and_cocycle_of_mem_Zc₂ (mF r w)).2, (markedExtension_co u t _).1]) (.mk' (fun y => ofAdd ((l y).toAdd t)) fun x y => by simp))
      (isClosed_eq (X := ℤ_[p]) ((MvPowerSeries.WithPiTopology.continuous_constantCoeff _).comp (continuous_and_cocycle_of_mem_Zc₂ (mF r w)).1) ((continuous_apply t).comp cl)) (Option.forall.2 ⟨(congrArg _ (congrFun (eF r w) none)).trans s, fun j => (congrArg _ (congrFun (eF r w) (some j))).trans (s' j)⟩)
  let f := fun r => F r fun j => j.elim 1 fun _ => 0
  have fA : ∀ r, f r A = 1 := fun r => congrFun (eF r _) none
  have fB : ∀ (r : ℤ) (j : Fin (p ^ 1)) (k : ℤ), k = r + j.1 → f r (B k) = 0 := fun r j k e => e ▸ congrFun (eF r _) (some j)
  have kf : ∀ r : Fin (p ^ 1 + 1), ∀ᶠ ω in 𝓖, ∀ v : _ →+* ℂ_[p], Continuous v → v.toMonoidHom.comp χ = ω → ∀ᶠ e in 𝓝 1, ∃ μ, IsEigenclass₂ X (ω.comp l) (v ∘ f r.1) e μ := fun r => by
    obtain ⟨S, s1, s2⟩ := (fr (r.1 - 1)).2
    exact ((kp.and zd.2.1).and ((eventually_all_finset S).2 fun y m => zd.2.2 y (s1 y m))).mono fun ω o v c e => o.1.1 r _ (s2 ω o.1.2 (by simp) o.2 _ (e ▸ VirtuallySolubleAction.le_map (mF _ _) c) fun j => (congrArg v (fB _ j _ (by omega))).trans v.map_zero)
  refine t.cases ⟨f 0, mF _ _, co _ _ _ (by simp [lA]) fun j => by simp [lB, (ρ0 _).symm], ![f 0, 0], ⟨1, one_ne_zero, by simp⟩, Fin.forall_fin_two.2 ⟨⟨mF _ _, kf 0⟩, zero_mem _, .of_forall fun _ _ _ _ => .of_forall fun _ => ⟨0, fun _ _ _ _ => by simp⟩⟩⟩ fun j =>
    ⟨F j.1 fun k => k.elim 0 fun k => if k.1 = 0 then 1 else 0, mF _ _, co _ _ _ (by simp [lA]) fun k => ?_, ![f (j.1 + 1), f j.1], ⟨f (j.1 + 1) (B j.1), fun o => ?_, sub_eq_zero.1 (uq j.1 _ (sub_mem (sub_mem (mF _ _) (mF _ _)) (Submodule.smul_mem _ _ (mF _ _)))
      (by simp [fA, show F _ _ A = _ from congrFun (eF _ _) none]) fun k => ?_)⟩, Fin.forall_fin_two.2 ⟨⟨mF _ _, kf j.succ⟩, mF _ _, kf j.castSucc⟩⟩
  · rw [lB, ← ρs]
    by_cases o : k.1 = 0
    · simp [o, -Fin.val_eq_zero_iff]
    rw [toAdd_ofAdd, Pi.single_eq_of_ne (ne (by omega) (by omega))]; simp [o, -Fin.val_eq_zero_iff]
  · have := (continuous_and_cocycle_of_mem_Zc₂ (mF (j.1 + 1) fun j => j.elim 1 fun _ => 0)).2
    have e := this (A * B j.1 * A⁻¹) A
    rw [inv_mul_cancel_right, this, show F _ _ (B j.1) = 0 from o, show F _ _ A = 1 from fA _, mul_one, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, show A * B j.1 * A⁻¹ = B (j.1 + (p ^ 1 : ℕ)) from
      Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, hA, hB]; group), show F _ _ _ = 0 from fB _ ⟨p ^ 1 - 1, by omega⟩ _ (by simp only; omega), MonoidHom.comp_apply χ l (B _), lB, u.2] at e
    simpa [MvPowerSeries.coeff_one] using congrArg (MvPowerSeries.coeff (Finsupp.single (ρ (j.1 : ℤ)) 1)) e
  have := congrFun (eF j.1 fun k => k.elim 0 fun k => if k.1 = 0 then 1 else 0) (some k)
  change f _ _ - f _ _ - f _ _ * F _ _ _ = 0
  rw [show F _ _ (B _) = _ from this, fB _ k _ rfl]
  by_cases o : k.1 = 0
  · simp [o, -Fin.val_eq_zero_iff]
  rw [fB _ ⟨k.1 - 1, by omega⟩ _ (by simp only; omega)]; simp [o, -Fin.val_eq_zero_iff]
end ProPGrothendieck.MotivicMarkedExtensions.G
