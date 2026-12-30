import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.FiniteIdeleCharacters
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.LocalIdeleConjugation
open AutomorphicRepresentationsGL (ev)
open AdelicSymplecticBasics (Fv toV)
open ArtinGalois.AutZ
variable {K : Type} [Field K] [NumberField K] {c : K ≃+* K}

def mkA (u : InfiniteAdeles₂ K) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K) : RamanujanSelberg.Ad K := (u, y)
theorem adeleMk_mul₂ (u u' : InfiniteAdeles₂ K) (y y' : AutomorphicRepresentationsGL.FiniteAdeles₄ K) : mkA u y * mkA u' y' = mkA (u * u') (y * y') := rfl
theorem adeleMk_add₂ (u u' : InfiniteAdeles₂ K) (y y' : AutomorphicRepresentationsGL.FiniteAdeles₄ K) : mkA u y + mkA u' y' = mkA (u + u') (y + y') := rfl
theorem adeleMk_one : mkA (1 : InfiniteAdeles₂ K) 1 = 1 := rfl
theorem adeleMk_zero : mkA (0 : InfiniteAdeles₂ K) 0 = 0 := rfl
theorem adeleMk_eta₂ (z : RamanujanSelberg.Ad K) : mkA z.1 z.2 = z := rfl
theorem adeleMk_algebraMap (x : K) : mkA (algebraMap K (InfiniteAdeles₂ K) x) (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) x) = algebraMap K (RamanujanSelberg.Ad K) x := rfl
theorem continuous_adeleMk : Continuous fun z : InfiniteAdeles₂ K × AutomorphicRepresentationsGL.FiniteAdeles₄ K => mkA z.1 z.2 := continuous_id

theorem inf_to_fin {i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K} (h : AdExt c i) (u : InfiniteAdeles₂ K) : (i (mkA u 0)).2 = 0 := by
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  rw [map_zero]
  let ψ : InfiniteAdeles₂ K → Fv K v := fun u => ev v (i (mkA u 0)).2
  have hm : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => by
    show ev v (i (mkA (a * b) 0)).2 = _
    rw [← mul_zero (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ K), ← adeleMk_mul₂, map_mul]
    exact map_mul (ev v) _ _
  have h1 : ψ 1 = 0 := by
    by_contra h0
    have e : ψ 1 = 1 := mul_left_cancel₀ h0 (by rw [← hm, mul_one, mul_one])
    have hx : ∀ x : K, ψ (algebraMap K (InfiniteAdeles₂ K) x) = toV v (c x) := fun x => by
      have h3 : mkA (algebraMap K (InfiniteAdeles₂ K) x) (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ K) = algebraMap K (RamanujanSelberg.Ad K) x * mkA 1 0 := by
        rw [← adeleMk_algebraMap, adeleMk_mul₂, mul_one, mul_zero]
      show ev v (i _).2 = _
      rw [h3, map_mul, h.2]
      show ev v ((algebraMap K (RamanujanSelberg.Ad K) (c x)).2 * (i (mkA 1 0)).2) = _
      rw [map_mul]
      exact (congrArg (toV v (c x) * ·) e).trans (mul_one _)
    obtain ⟨l, hl, hlv⟩ := exists_prime_mem v
    have t : Tendsto (fun n : ℕ => algebraMap K (InfiniteAdeles₂ K) (((l : K)⁻¹) ^ n)) atTop (𝓝 0) := by
      refine tendsto_pi_nhds.2 fun w => ?_
      show Tendsto (fun n : ℕ => ((((l : K)⁻¹) ^ n : K) : w.Completion)) atTop (𝓝 0)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ (l : ℝ)⁻¹ by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.one_lt))).congr fun n => ?_
      rw [InfinitePlace.Completion.norm_coe]
      show _ = w (((l : K)⁻¹) ^ n)
      simp
    have hc : Continuous ψ :=
      (AutomorphicRepresentationsGL.ev_cont v).comp (continuous_snd.comp (h.1.comp (continuous_adeleMk.comp (continuous_id.prodMk continuous_const))))
    have t2 := (hc.tendsto 0).comp t
    have h0' : ψ 0 = 0 := by
      show ev v (i (mkA 0 0)).2 = 0
      rw [adeleMk_zero, map_zero]; exact map_zero (ev v)
    rw [h0'] at t2
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.1 t2) 1 one_pos
    have h4 := hn n le_rfl
    rw [Function.comp, hx, map_pow, map_pow, map_inv₀, map_natCast, map_inv₀, map_natCast, dist_zero_right,
      norm_pow, norm_inv] at h4
    have h5 : ‖(l : Fv K v)‖ < 1 := by simpa using norm_lt_one hlv
    have h6 : (0 : ℝ) < ‖(l : Fv K v)‖ := by
      rw [← map_natCast (toV v) l]
      exact norm_pos_iff.2 ((map_ne_zero (toV v)).2 (Nat.cast_ne_zero.2 hl.ne_zero))
    exact absurd h4 (not_lt.2 (one_le_pow₀ (one_le_inv₀ h6 |>.2 h5.le)))
  have := hm u 1
  rw [h1, mul_zero, mul_one] at this
  exact this

theorem fin_to_inf {i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K} (h : AdExt c i) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K) : (i (mkA 0 y)).1 = 0 := by
  funext w
  let ψ : AutomorphicRepresentationsGL.FiniteAdeles₄ K → w.Completion := fun y => (i (mkA 0 y)).1 w
  have hm : ∀ a b, ψ (a * b) = ψ a * ψ b := fun a b => by
    show (i (mkA 0 (a * b))).1 w = _
    rw [← mul_zero (0 : InfiniteAdeles₂ K), ← adeleMk_mul₂, map_mul]; rfl
  have h1 : ψ 1 = 0 := by
    by_contra h0
    have e : ψ 1 = 1 := mul_left_cancel₀ h0 (by rw [← hm, mul_one, mul_one])
    have hx : ∀ x : K, ψ (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) x) = ((c x : K) : w.Completion) := fun x => by
      have h3 : mkA (0 : InfiniteAdeles₂ K) (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) x) = algebraMap K (RamanujanSelberg.Ad K) x * mkA 0 1 := by
        rw [← adeleMk_algebraMap, adeleMk_mul₂, mul_one, mul_zero]
      show (i _).1 w = _
      rw [h3, map_mul, h.2]
      exact (congrArg (((c x : K) : w.Completion) * ·) e).trans (mul_one _)
    have hc : Continuous ψ :=
      (continuous_apply w).comp (continuous_fst.comp (h.1.comp (continuous_adeleMk.comp (continuous_const.prodMk continuous_id))))
    obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.exists_bound_of_continuousOn hc.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have h4 := hB (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (n : K)) (by rw [map_natCast]; exact natCast_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K) n)
    rw [hx, map_natCast, InfinitePlace.Completion.norm_coe] at h4
    change w ((n : K)) ≤ B at h4
    rw [InfinitePlace.map_natCast] at h4
    linarith
  have := hm y 1
  rw [h1, mul_zero, mul_one] at this
  exact this

theorem exists_fin {i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K} (h : AdExt c i) :
    ∃ f : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* AutomorphicRepresentationsGL.FiniteAdeles₄ K, IsFiniteAdeleExtension c.toRingHom f ∧ (∀ z : RamanujanSelberg.Ad K, (i z).2 = f z.2) ∧
      ∀ y, i (mkA 1 y) = mkA 1 (f y) := by
  let f : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* AutomorphicRepresentationsGL.FiniteAdeles₄ K :=
    { toFun := fun y => (i (mkA 0 y)).2
      map_one' := by
        have e : i (mkA 1 0) + i (mkA 0 1) = 1 := by
          rw [← map_add, adeleMk_add₂, add_zero, zero_add, adeleMk_one, map_one]
        have e2 : (i (mkA 1 0)).2 + (i (mkA 0 1)).2 = 1 := congrArg Prod.snd e
        rwa [inf_to_fin h, zero_add] at e2
      map_mul' := fun a b => by
        rw [← mul_zero (0 : InfiniteAdeles₂ K), ← adeleMk_mul₂, map_mul]
        simp only [mul_zero]
        rfl
      map_zero' := by rw [adeleMk_zero, map_zero]; rfl
      map_add' := fun a b => by
        rw [← add_zero (0 : InfiniteAdeles₂ K), ← adeleMk_add₂, map_add]
        simp only [add_zero]
        rfl }
  have hf : ∀ z : RamanujanSelberg.Ad K, (i z).2 = f z.2 := fun z => by
    have e : i (mkA z.1 0) + i (mkA 0 z.2) = i z := by rw [← map_add, adeleMk_add₂, add_zero, zero_add, adeleMk_eta₂]
    have e2 : (i (mkA z.1 0)).2 + (i (mkA 0 z.2)).2 = (i z).2 := congrArg Prod.snd e
    rw [inf_to_fin h, zero_add] at e2
    exact e2.symm
  refine ⟨f, ⟨continuous_snd.comp (h.1.comp (continuous_adeleMk.comp (continuous_const.prodMk continuous_id))),
    fun x => ?_⟩, hf, fun y => Prod.ext ?_ (hf _)⟩
  · have := hf (algebraMap K (RamanujanSelberg.Ad K) x)
    rw [h.2] at this
    exact this.symm
  · have e : i (mkA 1 y) = i (mkA 1 1) + i (mkA 0 (y - 1)) := by
      rw [← map_add, adeleMk_add₂, add_zero, add_sub_cancel]
    have e2 : (i (mkA 1 y)).1 = (i (mkA 1 1)).1 + (i (mkA 0 (y - 1))).1 := congrArg Prod.fst e
    rw [fin_to_inf h, add_zero, adeleMk_one, map_one] at e2
    exact e2

theorem isFiniteAdeleExtension_invol {f : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* AutomorphicRepresentationsGL.FiniteAdeles₄ K} (h : IsFiniteAdeleExtension c.toRingHom f) (hc : ∀ x, c (c x) = x) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K) :
    f (f y) = y :=
  congrFun (ring_ext (h.1.comp h.1) continuous_id fun a => by
    show f (f (algebraMap K _ a)) = _
    rw [h.2, h.2]
    exact congrArg _ (hc a)) y

theorem map_sg_one_of_stable_prime {f : AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* AutomorphicRepresentationsGL.FiniteAdeles₄ K} (h : IsFiniteAdeleExtension c.toRingHom f) (hc : ∀ x, c (c x) = x) {w : RamanujanSelberg.Pl K}
    (hw : ∀ x : 𝓞 K, x ∈ w.asIdeal → RingOfIntegers.mapRingHom c.toRingHom x ∈ w.asIdeal) :
    f (sg w 1) = sg w 1 := by
  have hne : ∀ v, v ≠ w → ev v (f (sg w 1)) = 0 := fun v hv => by
    by_contra h0
    refine hv (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isMaximal.ne_top fun x hx => ?_).symm)
    by_contra hxv
    have h2 : (RingOfIntegers.mapRingHom c.toRingHom (RingOfIntegers.mapRingHom c.toRingHom x)) = x :=
      RingOfIntegers.ext (hc x)
    refine h0 (map_finiteAdeleSingle_one_eq_zero (x := RingOfIntegers.mapRingHom c.toRingHom x) ((ev v).comp f) ((AutomorphicRepresentationsGL.ev_cont v).comp h.1) (hw x hx) ?_)
    rw [RingHom.comp_apply, h.2, AutomorphicRepresentationsGL.ev_alg]
    have e : c.toRingHom ((RingOfIntegers.mapRingHom c.toRingHom x : 𝓞 K) : K) = (x : K) := hc x
    rw [e]
    exact (FinitePlace.norm_eq_one_iff_notMem K v x).2 hxv |>.ge
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  by_cases hv : v = w
  · subst hv
    rw [eval_finiteAdeleSingle_self]
    have hid : ev v (f (sg v 1)) * ev v (f (sg v 1)) = ev v (f (sg v 1)) := by
      rw [← map_mul, ← map_mul, sg_one_mul_self]
    by_contra h1
    have h0 : ev v (f (sg v 1)) = 0 := by
      by_contra h0
      exact h1 (mul_left_cancel₀ h0 (by rw [hid, mul_one]))
    have e : f (sg v 1) = 0 := AutomorphicRepresentationsGL.ext_ev fun u => by
      by_cases hu : u = v
      · subst hu; rw [h0, map_zero]
      · rw [hne u hu, map_zero]
    have e2 := congrArg (ev v) (isFiniteAdeleExtension_invol h hc (sg v 1))
    rw [e, map_zero, map_zero, eval_finiteAdeleSingle_self] at e2
    exact zero_ne_one e2
  · rw [hne v hv, eval_finiteAdeleSingle_of_ne hv]

end ArtinGaloisProofs.LocalIdeleConjugation
