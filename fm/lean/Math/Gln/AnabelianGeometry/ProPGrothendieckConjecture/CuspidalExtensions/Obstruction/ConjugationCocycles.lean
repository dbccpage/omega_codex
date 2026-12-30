import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.LeadingTerms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical
variable {p : ℕ} [Fact p.Prime] {g n j : ℕ} {F : Type} [Group F] [TopologicalSpace F]
def isConjCocycle {R : Type} [AddCommGroup R] (z : F × (Fin j → F) → R) : Prop :=
  ∀ x y t, z (x * y, t) = z (x, MulAut.conj y ∘ t) + z (y, t)
omit [TopologicalSpace F] in
theorem isConjCocycle_apply_one {R : Type} [AddCommGroup R] {z : F × (Fin j → F) → R} (h : isConjCocycle z) (t) : z (1, t) = 0 := by
  have := h 1 1 t
  have e : (MulAut.conj (1 : F) ∘ t) = t := by ext; simp
  rw [e, mul_one] at this
  simpa using this
omit [TopologicalSpace F] in
theorem conj_comp_conj_comp_tuple (x y : F) (t : Fin j → F) : MulAut.conj x ∘ MulAut.conj y ∘ t = MulAut.conj (x * y) ∘ t := by
  ext; simp [mul_assoc]
omit [TopologicalSpace F] in
theorem isConjCocycle_conj_of_fixed {R : Type} [AddCommGroup R] {z : F × (Fin j → F) → R} (h : isConjCocycle z) (d y : F) (t) (e : MulAut.conj d ∘ t = t) :
    z (y * d * y⁻¹, MulAut.conj y ∘ t) = z (d, t) := by
  have h1 := h y d t
  have h2 := h (y * d * y⁻¹) y t
  rw [inv_mul_cancel_right, h1, e] at h2
  rw [add_comm] at h2
  exact (add_right_cancel h2).symm
theorem continuous_conj_comp_tuple [Pf F] : Continuous fun z : F × (Fin j → F) => MulAut.conj z.1 ∘ z.2 :=
  continuous_pi fun a => by simp only [Function.comp, MulAut.conj_apply]; fun_prop
theorem exists_coboundary_of_zero_on_stabilisers [Pf F] (hG : CocycleZeroOnStabilisersBounds) {G R : Type} [Group G] [TopologicalSpace G] [Pf G] [AddCommGroup R] (r : G →ₜ* F) {z : F × (Fin j → F) → R}
    (hz : IsLocallyConstant z) (h : isConjCocycle z) (h0 : ∀ x t, MulAut.conj (r x) ∘ t = t → z (r x, t) = 0) :
    ∃ ξ : (Fin j → F) → R, IsLocallyConstant ξ ∧ ∀ x t, z (r x, t) = ξ (MulAut.conj (r x) ∘ t) - ξ t := by
  let A : MulAction G (Fin j → F) :=
    { smul := fun x t => MulAut.conj (r x) ∘ t
      one_smul := fun t => by change MulAut.conj (r 1) ∘ t = t; ext; simp
      mul_smul := fun x y t => by
        change MulAut.conj (r (x * y)) ∘ t = MulAut.conj (r x) ∘ MulAut.conj (r y) ∘ t
        rw [conj_comp_conj_comp_tuple, map_mul r] }
  have B : @ContinuousSMul G (Fin j → F) A.toSMul _ _ := @ContinuousSMul.mk _ _ A.toSMul _ _
    (continuous_conj_comp_tuple.comp ((r.continuous.comp continuous_fst).prodMk continuous_snd))
  exact @hG G (Fin j → F) R _ _ _ _ _ _ _ A B _ (fun y => z (r y.1, y.2))
    (hz.comp_continuous ((r.continuous.comp continuous_fst).prodMk continuous_snd)) (fun x y t => by
      simp only [map_mul]; exact h _ _ _) h0
theorem isConjCocycle_oneParameter_linear {R : Type} [CommRing R] [TopologicalSpace R] [T2Space R] [ContinuousMul R] (ρ : ℤ_[p] →+* R) (hρ : Continuous ρ) {z : F × (Fin j → F) → R}
    (hz : Continuous z) (h : isConjCocycle z) (w : Multiplicative ℤ_[p] →ₜ* F) (t) (e : ∀ s, MulAut.conj (w s) ∘ t = t) (s : ℤ_[p]) :
    z (w (ofAdd s), t) = ρ s * z (w (ofAdd 1), t) := by
  have : (fun s : ℤ_[p] => z (w (ofAdd s), t)) = fun s => ρ s * z (w (ofAdd 1), t) := by
    refine (PadicInt.denseRange_natCast (p := p)).equalizer (hz.comp ((w.continuous.comp continuous_ofAdd).prodMk continuous_const))
      (hρ.mul continuous_const) ?_
    funext m
    simp only [Function.comp]
    induction m with
    | zero => simp [isConjCocycle_apply_one h]
    | succ m ih => rw [Nat.cast_succ, ofAdd_add, map_mul, h, e, ih, map_add, map_one ρ]; ring
  exact congrFun this s
theorem conj_comp_eq_self_of_mem_oneParameter (w : Multiplicative ℤ_[p] →ₜ* F) (t : Fin j → F) (h : ∀ a, ∃ s, t a = w s) (s) : MulAut.conj (w s) ∘ t = t := by
  ext a
  obtain ⟨s', e⟩ := h a
  simp only [Function.comp, MulAut.conj_apply, e, ← map_inv, ← map_mul]
  congr 1
  simp
theorem exists_oneParameter_of_conj_comp_eq_self [Pf F] (hZ : CentralisersProcyclicMalnormal) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) {x : F} {t : Fin j → F} (hx : x ≠ 1) (e : MulAut.conj x ∘ t = t) :
    ∃ w : Multiplicative ℤ_[p] →ₜ* F, (∃ s, x = w (ofAdd s)) ∧ ∀ a, ∃ s, t a = w s := by
  obtain ⟨w, -, h1, -⟩ := hZ p g n F S x h hx
  refine ⟨w, (h1 x).1 rfl, fun a => (h1 _).1 ?_⟩
  have := congrFun e a
  simp only [Function.comp, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at this
  exact this.symm
theorem Zp_of_isConjCocycle_vanishing_on_Zu [Pf F] (hG : CocycleZeroOnStabilisersBounds) (hZ : CentralisersProcyclicMalnormal) (hU : HyperbolicSurfaceCuspLemma) (hK : SurfaceGroupBasicProperties) (S : ProPSurfaceGroup p g n F) (h : 2 < 2 * g + n) {R : Type} [AddCommGroup R] (U : Subgroup F)
    {z : F × (Fin j → F) → R} (hz : IsLocallyConstant z) (hc : isConjCocycle z) (h0 : ∀ x, ∀ t ∈ SubgroupOrCuspTuples S U j, z (x, t) = 0) : IsParabolicFunctionCocycle S z := by
  refine ⟨hz, hc, fun i => ?_⟩
  have := (hK.2.2.1 p).1
  obtain ⟨c1, c2, -⟩ := (hU p g n F S h).2.2 i
  obtain ⟨ξ, h1, h2⟩ := exists_coboundary_of_zero_on_stabilisers hG (S.c i) hz hc fun s t e => by
    by_cases hs : s = 1
    · rw [hs, map_one, isConjCocycle_apply_one hc]
    refine h0 _ _ (Or.inr ⟨i, 1, fun a => ?_⟩)
    obtain ⟨w, -, w1, w2⟩ := hZ p g n F S (S.c i (ofAdd 1)) h (fun e => by
      have := c1 (e.trans (map_one _).symm); simp at this)
    obtain ⟨s', e'⟩ := (w1 (S.c i s)).1 ((Commute.all _ _).map (S.c i))
    have := congrFun e a
    simp only [Function.comp, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at this
    obtain ⟨s'', e''⟩ := c2 (t a) ((w1 _).2 (w2 (t a) s' s' (fun f => hs (c1 (by rw [e', f, map_one, map_one])))
      (by rw [← e', ← this, mul_inv_cancel_right])))
    exact ⟨s'', by simpa using e''⟩
  exact ⟨ξ, h1, h2 _⟩
theorem addMonoidHom_zmod_mul_toZModPow {k k' : ℕ} (θ : ZMod (p ^ k) →+ ZMod (p ^ k')) (x : ZMod (p ^ k)) (c : ℤ_[p]) :
    θ (x * PadicInt.toZModPow k c) = θ x * PadicInt.toZModPow k' c := by
  have : (fun c : ℤ_[p] => θ (x * PadicInt.toZModPow k c)) = fun c => θ x * PadicInt.toZModPow k' c := by
    refine (PadicInt.denseRange_natCast (p := p)).equalizer ((isLocallyConstant_toZModPow₉ k).comp fun y => θ (x * y)).continuous
      ((isLocallyConstant_toZModPow₉ k').comp fun y => θ x * y).continuous ?_
    funext m
    simp only [Function.comp, map_natCast]
    rw [← nsmul_eq_mul', map_nsmul, nsmul_eq_mul']
  exact congrFun this c
theorem exists_injective_zmod_addMonoidHom_mul (m r N : ℕ) (hr : r ≠ 0) (h : N = m * r) : ∃ κ : ZMod m →+ ZMod N, Function.Injective κ ∧ ∀ z : ℤ, κ z = r * z := by
  refine ⟨ZMod.lift m ⟨(AddMonoidHom.mulLeft (r : ZMod N)).comp (Int.castAddHom _), ?_⟩, ?_, fun z => by simp⟩
  · simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, Int.cast_natCast, AddMonoidHom.coe_mulLeft]
    rw [← Nat.cast_mul, mul_comm, ← h, ZMod.natCast_self]
  · rw [ZMod.lift_injective]
    intro z hz
    simp only [AddMonoidHom.comp_apply, Int.coe_castAddHom, AddMonoidHom.coe_mulLeft] at hz
    have : ((r * z : ℤ) : ZMod N) = 0 := by push_cast; exact hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, h, Nat.cast_mul, mul_comm] at this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hr) this
theorem exists_openSubgroup_apply_eq_apply_one [Pf F] {R : Type} {z : F × (Fin j → F) → R} (hz : IsLocallyConstant z) :
    ∃ V : OpenSubgroup F, ∀ x (t : Fin j → F), (∀ a, t a ∈ V) → z (x, t) = z (x, 1) := by
  have h := (IsLocallyConstant.iff_eventually_eq _).1 (gr_lc z hz) 1
  rw [nhds_pi, Filter.Eventually, Filter.mem_pi] at h
  obtain ⟨I, -, O, h1, h2⟩ := h
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F) (U := interior (⋂ a, O a)) isOpen_interior
    (mem_interior_iff_mem_nhds.2 (Filter.iInter_mem.2 h1))
  exact ⟨V.toOpenSubgroup, fun x t ht => congrFun (h2 fun a _ => Set.mem_iInter.1 (interior_subset (hV (ht a))) a) x⟩
end ProPGrothendieck.CuspidalExtension
