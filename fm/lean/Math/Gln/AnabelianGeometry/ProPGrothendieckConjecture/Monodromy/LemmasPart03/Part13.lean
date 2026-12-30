import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.Part03

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open Filter Topology Function Module ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
def TM : Prop := ∀ (l q : ℕ) (K κ : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] (A : ValuationSubring κ) (φ s w : κ ≃ₐ[K] κ), l ≠ 1 → A.valuation l = 1 → (∀ y ∈ A, A.valuation (φ y - y ^ q) < 1) → IsInertiaMap A s →
  w * s ^ q * φ = φ * s → IsInertiaMap A w ∧ ∀ V ∈ 𝓝 1, ∃ m, ¬ l ∣ m ∧ w ^ m ∈ V
theorem tameStatement_holds : TM := by
  classical
  intro l q K κ _ _ _ _ _ A φ s w l1 vl hφ hs e
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  have pw (H : Subgroup (κ ≃ₐ[K] κ)) (o : IsOpen (H : Set (κ ≃ₐ[K] κ))) g : ∃ n, g ^ (n + 1) ∈ H := have := H.quotient_finite_of_isOpen o
    (H.exists_pow_mem_of_index_ne_zero H.index_ne_zero_of_finite g).elim fun n h => ⟨n - 1, by rw [Nat.sub_add_cancel h.1]; exact h.2.2⟩
  have kv (σ : κ ≃ₐ[K] κ) n (h : ∀ y ∈ A, A.valuation (σ y - y ^ n) < 1) y : A.valuation (σ y) = A.valuation y := by
    have mo a b (o : A.valuation a ≤ A.valuation b) : A.valuation (σ a) ≤ A.valuation (σ b) := ((A.valuation_le_iff ..).1 o).elim fun u o => (A.valuation_le_iff ..).2
      ⟨⟨σ u, by simpa using add_mem ((A.valuation_le_one_iff _).1 (h _ u.2).le) (pow_mem u.2 n)⟩, by rw [← o, map_mul]⟩
    obtain ⟨m, o⟩ := pw _ (stabilizer_isOpen_of_isIntegral (K := K) y) σ
    replace o := congrArg A.valuation (show (σ ^ (m + 1)) y = y from o)
    rcases le_total (A.valuation (σ y)) (A.valuation y) with u | u
    · exact u.antisymm (o.ge.trans (m.rec (by simp) fun m t => by rw [pow_succ']; exact mo _ _ (t.trans u)))
    · exact (le_of_le_of_eq (b := A.valuation ((σ ^ (m + 1)) y)) (m.rec (by simp) fun m t => by rw [pow_succ']; exact mo _ _ (u.trans t)) o).antisymm u
  have vs := kv s 1 (by simpa [IsInertiaMap] using hs)
  have vφ := kv φ q hφ
  have ev {a c y n} (vc : A.valuation c = 1) (o : A.valuation (a - c ^ n * y) < A.valuation y) : A.valuation a = A.valuation y := have t : A.valuation (c ^ n * y) = A.valuation y := by simp [vc]
    (A.valuation.map_eq_of_sub_lt (o.trans_eq t.symm)).trans t
  have it (g : κ ≃ₐ[K] κ) c y (y0 : y ≠ 0) (vc : A.valuation c = 1) (h : ∀ z, A.valuation z = A.valuation y → A.valuation (g z - c * z) < A.valuation y) n : A.valuation ((g ^ n) y - c ^ n * y) < A.valuation y :=
    n.rec (by simpa [zero_lt_iff]) fun n o => by
      have := A.valuation.map_add_lt (h _ (ev vc o)) (show A.valuation (c * ((g ^ n) y - c ^ n * y)) < _ by rwa [map_mul, vc, one_mul])
      rwa [mul_sub, sub_add_sub_cancel, ← mul_assoc, ← pow_succ', ← AlgEquiv.mul_apply, ← pow_succ'] at this
  have wd : ∀ y ≠ 0, A.valuation (w y - y) < A.valuation y := (s ^ q * φ).surjective.forall.2 fun y y0 => by
    rw [map_ne_zero] at y0
    have v0 := A.valuation.ne_zero_iff.2 y0
    have vc : A.valuation (s y / y) = 1 := by rw [map_div₀, vs, div_self v0]
    have h1 := it s _ (φ y) ((map_ne_zero φ).2 y0) vc (fun z o => by
      rw [show s z - s y / y * z = (s (z / y) - z / y) * s y by rw [map_div₀, sub_mul, div_mul_cancel₀ _ ((map_ne_zero s).2 y0)]; ring, map_mul, vs, vφ]
      exact mul_lt_of_lt_one_left (zero_lt_iff.2 v0) (hs _ ((A.valuation_le_one_iff _).1 (by rw [map_div₀, o, vφ, div_self v0])))) q
    have h2 := mul_lt_of_lt_one_left (zero_lt_iff.2 ((vφ y).trans_ne v0)) (hφ _ ((A.valuation_le_one_iff _).1 vc.le))
    rw [← map_mul, sub_mul, ← map_mul, div_mul_cancel₀ _ y0] at h2
    have := A.valuation.map_sub_lt h2 h1
    rwa [← AlgEquiv.mul_apply, ← mul_assoc, e, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ev vc h1, ← sub_sub_sub_cancel_right]
  refine ⟨fun y m => (eq_or_ne y 0).elim (by simp [·]) fun o => (wd y o).trans_le ((A.valuation_le_one_iff _).2 m), fun V v => ?_⟩
  obtain ⟨L, _, u⟩ := (krullTopology_mem_nhds_one_iff ..).1 v
  have ex := pw _ L.fixingSubgroup_isOpen w
  refine ⟨_, fun ⟨m, d⟩ => ?_, u (Nat.find_spec ex)⟩
  obtain _ | m := m
  · simp at d
  have l0 : l ≠ 0 := by rintro rfl; simp at d
  refine Nat.find_min ex (m := m) (by have : 2 ≤ l := by omega
                                      nlinarith) fun y => sub_eq_zero.1 (by_contra fun z0 : (w ^ (m + 1)) y - y ≠ 0 => ?_)
  have := A.valuation.map_sum_lt (s := Finset.range l) (A.valuation.ne_zero_iff.2 z0) fun n _ => it w 1 _ z0 (map_one _) (fun z o => by rw [one_mul, ← o]; exact wd z (by rintro rfl; exact z0 (by simpa using o.symm))) (n * (m + 1))
  simp only [map_sub, ← AlgEquiv.mul_apply, ← pow_add, ← add_one_mul, one_pow, one_mul] at this
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub fun n => (w ^ (n * (m + 1))) y, ← d, show (w ^ (Nat.find ex + 1)) y.1 = y.1 from Nat.find_spec ex y, zero_mul, pow_zero, AlgEquiv.one_apply, sub_self, zero_sub, Valuation.map_neg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, map_mul, vl, one_mul] at this
  exact this.false
open Polynomial in
theorem one_add_pow_sub_one_pow_mul_nilpotent {R : Type} [Ring R] {N : R} (q j i : ℕ) (h : N ^ (j + i + 1) = 0) : ((1 + N) ^ q - 1) ^ j * N ^ i = q ^ j * N ^ (j + i) := by
  obtain ⟨X, x⟩ : ∃ x : ℤ[X], aeval N x = N := ⟨_, aeval_X N⟩
  obtain ⟨Y, e⟩ := sq_dvd_add_pow_sub_sub X 1 q
  obtain ⟨Z, f⟩ := sub_dvd_pow_sub_pow (↑q + X * Y) ↑q j
  simpa [h, x] using congrArg (aeval N) (show ((1 + X) ^ q - 1) ^ j * X ^ i = q ^ j * X ^ (j + i) + X ^ (j + i + 1) * (Y * Z) by rw [show (1 + X) ^ q - 1 = X * (q + X * Y) by linear_combination e, mul_pow, eq_add_of_sub_eq f]; ring)
section
variable {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (B : End k V)
omit [IsAlgClosed k] [FiniteDimensional k V] in
theorem hasEigenvalue_of_sub_pow_apply_eq_zero {β v} (n : ℕ) (h : ((B - β • 1) ^ n) v = 0) (o : v ≠ 0) : B.HasEigenvalue β := fun e => o (End.iterate_injective (LinearMap.ker_eq_bot.1 (End.eigenspace_def.symm.trans e)) n (h.trans (map_zero _).symm))
theorem eq_one_of_unipotent_of_pow_descent (h : ∀ α, B.HasEigenvalue α → α = 1) (d : ∀ N n, B = 1 + N → N ^ (n + 2) = 0 → N ^ (n + 1) = 0) : B = 1 := by
  obtain ⟨n, e⟩ : IsNilpotent (B - (1 : k) • 1) := End.isNilpotent_iff_of_finite.2 fun v => (End.mem_maxGenEigenspace ..).1 ((B.iSup_maxGenEigenspace_eq_top.ge.trans (iSup_le fun α v m => (eq_or_ne v 0).elim (· ▸ zero_mem _) fun o =>
    ((End.mem_maxGenEigenspace ..).1 m).elim fun n e => h α (hasEigenvalue_of_sub_pow_apply_eq_zero B n e o) ▸ m)) trivial)
  rw [one_smul] at e
  exact sub_eq_zero.1 (n.rec (by simp) (fun n o u => o (d _ n (by simp) u)) (show (B - 1) ^ (n + 1) = 0 by rw [pow_succ, e, zero_mul]))
theorem eq_zero_of_twisted_commute₂ {M : End k V} (c : k) (h : B * M = c • (M * B)) (d : ∀ β, B.HasEigenvalue β → ¬ B.HasEigenvalue (c * β)) : M = 0 := LinearMap.ker_eq_top.1 (top_unique (B.iSup_maxGenEigenspace_eq_top.ge.trans (iSup_le fun β v m => by_contra fun o => by
  obtain ⟨n, e⟩ := (End.mem_maxGenEigenspace ..).1 m
  have : (B - (c * β) • 1) ^ n * M = M * (c • (B - β • 1)) ^ n := (SemiconjBy.pow_right (by simp [SemiconjBy, sub_mul, mul_sub, h, smul_sub, mul_smul]) n).symm
  exact d β (hasEigenvalue_of_sub_pow_apply_eq_zero B n e (by rintro rfl; exact o (zero_mem _))) (hasEigenvalue_of_sub_pow_apply_eq_zero B n ((LinearMap.congr_fun this v).trans (by simp [smul_pow, e])) o))))
end
theorem formalLine_statement_holds : NoMonodromyStatement := by
  classical
  intro p hp K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x fg pz un O
  have := MeasureValuedCocycles.isProfiniteGroup_galoisGroup K κ
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  obtain ⟨c, un⟩ := un O
  obtain ⟨U, η, u, h0, h1, h2⟩ := fd_ac (p := p) x O un
  have := fd_fin fg O
  obtain ⟨c', pz⟩ := pz O {1} U U.mem_nhds_one
  refine ⟨insert (p : κ)⁻¹ (c ∪ c'), U, fun s m A hc i l hl y z o => (congrArg (fun B : End _ _ => (B ⟨l, hl⟩).1 z) (?_ : η ⟨s, m⟩ = 1)).symm.trans ((h1 ⟨s, m⟩).2 ⟨l, hl⟩ y z o)⟩
  simp only [Finset.coe_insert, Finset.coe_union, Set.insert_subset_iff, Set.union_subset_iff] at hc
  obtain rfl | n := eq_or_ne A ⊤
  · exact h0 _ (AlgEquiv.ext fun a => sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (i a trivial)).resolve_right fun n => n trivial))
  obtain ⟨g, q, q1, fr, -, pz⟩ := pz A n hc.2.2
  obtain ⟨φ, mφ, t, pz⟩ := pz 1 (by simp)
  obtain ⟨s, rfl⟩ : ∃ e : U.toSubgroup, e.1 = s := ⟨⟨s, m⟩, rfl⟩
  obtain ⟨φ, rfl⟩ : ∃ e : U.toSubgroup, e.1 = φ := ⟨⟨φ, mφ⟩, rfl⟩
  obtain ⟨w, e⟩ : ∃ w, w * s ^ q * φ = φ * s := ⟨φ * s * φ⁻¹ * (s ^ q)⁻¹, by group⟩
  obtain ⟨iw, tw⟩ := tameStatement_holds p q K κ A (π φ) (π s) (π w) hp.out.ne_one ((NodalCurveReduction.valuation_eq_one_iff_mem_and_inv_mem₉ _ _).2 ⟨Nat.cast_ne_zero.2 hp.out.ne_zero, natCast_mem A p, hc.1⟩) (fun a o => (show π φ a = g a from DFunLike.congr_fun t a) ▸ fr a o) i (by simpa using congrArg (π ·.1) e)
  have w1 : η w = 1 := eq_one_of_unipotent_of_pow_descent _ (fun α o => u w.2 A hc.2.1 iw α (aux_of_isLayerAction (h1 w) o)) fun N n b d => LinearMap.ext fun l => Subtype.ext (funext fun y => norm_le_zero_iff.1 (le_of_forall_gt fun ε ε0 => by
    obtain ⟨m, pm, v, ve, πv⟩ := tw _ ((congrArg 𝓝 (map_one π)).ge (((isOpenMap_of_isOpen_range₄ x.2.2.1 (by simp [x.2.2.2.1.range_eq])).comp U.isOpen.isOpenMap_subtype_val).image_mem_nhds (x := 1) (Metric.tendsto_nhds.1 ((h2 ((N ^ n) l) y).tendsto 1) ε ε0)))
    have a := one_add_pow_sub_one_pow_mul_nilpotent m 1 n (by rwa [add_comm 1])
    rw [← b, ← map_pow, ← inv_mul_cancel_right (w ^ m) v, map_mul, h0 _ (by simp [← πv]), one_mul, pow_one, pow_one, add_comm] at a
    have a := congrArg (fun B : End _ _ => ‖(B l).1 y‖) a
    have n1 : ‖(m : ℂ_[p])‖ = 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff, hp.out.coprime_iff_not_dvd]; exact pm
    simp [n1] at a
    simpa [← a, dist_eq_norm] using show dist _ _ < ε from ve))
  refine eq_one_of_unipotent_of_pow_descent _ (fun α o => u s.2 A hc.2.1 i α (aux_of_isLayerAction (h1 s) o)) fun N n b d => eq_zero_of_twisted_commute₂ (η φ) (q ^ (n + 1)) ?_ fun β o o' => ?_
  · replace e := congrArg η e
    rw [map_mul, map_mul, map_mul, map_pow, w1, one_mul, b] at e
    have a := one_add_pow_sub_one_pow_mul_nilpotent q (n + 1) 0 d
    rw [(SemiconjBy.pow_right (show SemiconjBy (η φ) N ((1 + N) ^ q - 1) by rw [SemiconjBy, sub_mul, e]; noncomm_ring) (n + 1)).eq, (mul_one _).symm.trans a, Algebra.smul_def, mul_assoc, map_pow, map_natCast]
  obtain ⟨ι⟩ := MarkedExtensions₂.M.nonempty_Qb_ringEquiv_complex p
  obtain ⟨β, rfl, a⟩ := pz _ (aux_of_isLayerAction (h1 φ) o)
  obtain ⟨γ, b, a'⟩ := pz _ (aux_of_isLayerAction (h1 φ) o')
  obtain rfl : q ^ (n + 1) * β = γ := (algebraMap _ ℂ_[p]).injective (by rw [map_mul, map_pow, map_natCast]; exact b)
  have := a' ι
  rw [map_mul, norm_mul, mul_pow, mul_assoc, a ι, mul_one, map_pow, map_natCast, norm_pow, Complex.norm_natCast, ← pow_mul] at this
  exact (one_lt_pow₀ (Nat.one_lt_cast.2 q1) (by omega)).ne' this
end ProPGrothendieck.MonodromyTensorLemmas.E
