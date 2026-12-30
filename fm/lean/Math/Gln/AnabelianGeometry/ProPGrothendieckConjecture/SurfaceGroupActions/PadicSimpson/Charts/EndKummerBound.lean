import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.GaussFieldStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.Kummer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.LinearFactorSpecialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.ValueHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Existence.ExtensionDerivations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.KummerKrasner.UniformConstants

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence AbsoluteGrothendieck.GaussFields.HyodoTheorem
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {r : ℕ → X.Ω} {s : X.Au}
theorem km_iff_rootOfUnityPadicPow {a : ℤ_[p]} : X.Km r s a ↔ ∀ m, s (r m) = X.c (rootOfUnityPadicPow X m a) * r m := by simp only [ClosedCurveField.Km, rootOfUnityPadicPow, map_pow]
theorem root_tower_pow_eq (h : ∀ m, r (m + 1) ^ p = r m) (m : ℕ) : r m ^ p ^ m = r 0 := by
  induction m with
  | zero => simp
  | succ m i => rw [pow_succ', pow_mul, h, i]
theorem root_tower_ne_zero (h : ∀ m, r (m + 1) ^ p = r m) (n : r 0 ≠ 0) (m : ℕ) : r m ≠ 0 := fun e => n (by rw [← root_tower_pow_eq h m, e, zero_pow (prime_pow_ne_zero₂ m)])
theorem kummer_exponent_unique₃ (n : ∀ m, r m ≠ 0) {a b : ℤ_[p]} (h : X.Km r s a) (k : X.Km r s b) : a = b := rootOfUnityPadicPow_inj (X := X) fun m =>
  X.c.injective (mul_right_cancel₀ (n m) ((km_iff_rootOfUnityPadicPow.1 h m).symm.trans (km_iff_rootOfUnityPadicPow.1 k m)))
theorem exists_kummer_exponent (h : ∀ m, r (m + 1) ^ p = r m) (n : r 0 ≠ 0) (hs : s (r 0) = r 0) : ∃ a, X.Km r s a := by
  have pr := fun m => (X.ep m).1.map_of_injective X.c.injective
  have mv : ∀ m, ∃ i : ℕ, s (r m) = X.c (X.ζ m) ^ i * r m := fun m => by
    have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
    have e : (s (r m) / r m) ^ p ^ m = 1 := by rw [div_pow, ← map_pow, root_tower_pow_eq h, hs, div_self n]
    obtain ⟨i, -, e⟩ := (pr m).eq_pow_of_pow_eq_one e
    exact ⟨i, by rw [e, div_mul_cancel₀ _ (root_tower_ne_zero h n m)]⟩
  choose f hf using mv
  have d : ∀ i, (p : ℤ) ^ i ∣ (f (i + 1) : ℤ) - f i := fun i => by
    have := congrArg (· ^ p) (hf (i + 1))
    simp only [← map_pow, mul_pow, h, hf i] at this
    rw [pow_right_comm, (X.ep i).2, mul_left_inj' (root_tower_ne_zero h n i), map_pow, map_pow, primitiveRoot_pow_eq_pow_iff_zmod₃ (pr i) (prime_pow_ne_zero₂ i), ZMod.natCast_eq_natCast_iff] at this
    exact_mod_cast this.dvd
  obtain ⟨a, ha⟩ : ∃ a : ℤ_[p], ∀ m, PadicInt.toZModPow m a = (f m : ℤ) := ⟨_, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub (fun i => f i) p d⟩
  refine ⟨a, fun m => ?_⟩
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
  rw [ha, hf, mul_left_inj' (root_tower_ne_zero h n m), primitiveRoot_pow_eq_pow_iff_zmod₃ (pr m) (prime_pow_ne_zero₂ m)]
  simp
theorem kummer_exponent_mul₂ {t : X.Au} {a b : ℤ_[p]} (hs : s ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (h : X.Km r s a) (k : X.Km r t b) : X.Km r (s * t) (a + b) := km_iff_rootOfUnityPadicPow.2 fun m => by
  have := rootOfUnityPadicPow_add_cyclotomicChar_mul (X := X) m a b 1
  rw [map_one, Units.val_one, one_mul, AlgEquiv.one_apply] at this
  rw [AlgEquiv.mul_apply, km_iff_rootOfUnityPadicPow.1 k, map_mul, km_iff_rootOfUnityPadicPow.1 h, mem_Fx_Cs_iff.1 hs, this, map_mul, mul_assoc]
theorem norm_kummer_exponent_le {a : ℤ_[p]} {m : ℕ} (n : r m ≠ 0) (h : X.Km r s a) (e : s (r m) = r m) : ‖a‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  have := NeZero.mk (prime_pow_ne_zero₂ (p := p) m)
  have k := h m
  rw [e, eq_comm, mul_eq_right₀ n, ← pow_zero (X.c (X.ζ m)), primitiveRoot_pow_eq_pow_iff_zmod₃ ((X.ep m).1.map_of_injective X.c.injective) (prime_pow_ne_zero₂ m)] at k
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  simpa using k
theorem root_tower_mem_of_inv_mem {c : AnnulusChart X} (ev : PlaceValuesAndConjugacy) (hp : p ≠ 2) {a b : Qb p} (h : ∀ m, r (m + 1) ^ p = r m) (e : r 0 = X.c a + X.c b * c.τ 0) (n : r 0 ≠ 0) (i : (r 0)⁻¹ ∈ c.Rb) (m : ℕ) :
    r m ∈ c.UnramifiedElements := fun V hV s hs k => by
  have v := hV.1
  have m0 : r 0 ∈ V := e ▸ add_mem (c_mem_valuationSubring v a) (mul_mem (c_mem_valuationSubring v b) hV.2.1)
  obtain ⟨-, M, i⟩ := i
  have hm : r m ∈ V := bas_mem_of_pow (prime_pow_ne_zero₂ (p := p) m) (root_tower_pow_eq h m ▸ m0)
  obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 hs
  have h1 := ev_smul_apply_of_fixes_c v s2 hm
  have h2 := (bas_smul_mem (s := s)).2 hm
  rw [k] at h1 h2
  refine bas_eq_of_pow ev hp v h2 hm (prime_pow_ne_zero₂ (p := p) m) ?_ h1 fun z => ?_
  · rw [← map_pow, root_tower_pow_eq h, e, map_add, map_mul, s1, s2, s2]
  · have := place_ev_mul v m0 (i V (Y0_subset_Y hV)).1
    rw [mul_inv_cancel₀ n, placeValue_one v, ← root_tower_pow_eq h m, place_ev_pow v hm, z, zero_pow (prime_pow_ne_zero₂ m), zero_mul] at this
    exact one_ne_zero this
theorem exists_algEquiv_restrict_of_fixes_base {F E C : Type} [Field F] [Field E] [Field C] [Algebra F E] [Normal F E] (ι : E →+* C) (σ : C ≃+* C) (h : ∀ f, σ (ι (algebraMap F E f)) = ι (algebraMap F E f)) :
    ∃ g : E ≃ₐ[F] E, ∀ f, ι (g f) = σ (ι f) := by
  let : Algebra E C := ι.toAlgebra
  let : Algebra F C := (ι.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E C := .of_algebraMap_eq fun _ => rfl
  let g : C ≃ₐ[F] C := { σ with commutes' := h }
  exact ⟨g.restrictNormal E, g.restrictNormal_commutes E⟩
theorem exists_fixing_restriction_of_ringEquiv {C : Type} [Field C] (ι : X.Ω →+* C) {t : X.Ω} (ht : Transcendental (Qb p) t) (σ : C ≃+* C) (h : ∀ f ∈ (Qb p)⟮t⟯, σ (ι f) = ι f) :
    ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), ∀ f, ι (s f) = σ (ι f) := by
  have := isGalois_adjoin_transcendental ht
  obtain ⟨g, k⟩ := exists_algEquiv_restrict_of_fixes_base (F := (Qb p)⟮t⟯) ι σ fun x => h x x.2
  obtain ⟨s, hs, e⟩ := exists_mem_pointwiseFixer_eq_algEquiv g
  exact ⟨s, hs, fun f => e f ▸ k f⟩
theorem end_kummer_valuation_bound (ds : DLs) (hp : p ≠ 2) {c : AnnulusChart X} {a b : Qb p} (h : ∀ m, r (m + 1) ^ p = r m) (e : r 0 = X.c a + X.c b * c.τ 0) (n : r 0 ≠ 0) {w} (hw : c.LiesOverEnd w) :
    ∃ K : ℝ, ∀ (u β : X.Ω) (k : ℕ), β ∈ (Qb p)⟮c.τ 0⟯ → (∀ s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) X.ConstantField₃), ∀ x, X.Km r s x →
      (w (algebraMap ℚ_[p] X.Ω x - (s u - u + algebraMap ℚ_[p] X.Ω (c.κ s) * β)) : ℝ) ≤ (p : ℝ) ^ (-(k : ℝ))) → (w (β - X.c b * c.τ 0 / r 0) : ℝ) ≤ (p : ℝ) ^ (K - k) := by
  obtain ⟨C, _, _, _, _, _, S, ι, d, g1, -, d0, nm, hC, hy, hz⟩ := ds p X hp c w hw
  have : Unique (Fin S.g) := by rw [g1]; infer_instance
  have d1 : ι (X.c d) ≠ 0 := by simpa using d0
  have eT : ι (c.τ 0) = ι (X.c d⁻¹) * S.y default := by rw [hy, map_mul, map_inv₀, map_inv₀, inv_mul_cancel_left₀ d1]
  have cF := fun a => constants_mem_FF S _ (hC a)
  have yF := gaussVariable_mem_FF S default
  have hF : ∀ f ∈ (Qb p)⟮c.τ 0⟯, ι f ∈ S.FF := fun f hf => by
    induction hf using adjoin_induction with
    | mem x hx => rw [hx, eT]; exact mul_mem (cF _) yF
    | algebraMap x => exact cF x
    | add x y _ _ i j => rw [map_add]; exact add_mem i j
    | inv x _ i => rw [map_inv₀]; exact inv_mem i
    | mul x y _ _ i j => rw [map_mul]; exact mul_mem i j
  choose s hs es using fun σ : isometricAutFixing S.FF => exists_fixing_restriction_of_ringEquiv ι c.tr σ.1 fun f hf => σ.2.2 _ (hF f hf)
  have cm : ∀ a, X.c a ∈ (Qb p)⟮c.τ 0⟯ := fun a => IntermediateField.algebraMap_mem _ a
  have bT := mul_mem (cm b) (mem_adjoin_simple_self (Qb p) (c.τ 0))
  have r0 : r 0 ∈ (Qb p)⟮c.τ 0⟯ := e ▸ add_mem (cm a) bT
  choose x hx using fun σ => exists_kummer_exponent h n (apply_eq_self_of_mem_adjoin (hs σ) r0)
  choose q hq using fun z : Qb p => IsAlgClosed.exists_pow_nat_eq z (Fact.out : p.Prime).pos
  have kd : isKummerData S (fun m => ι (X.c (X.ζ m))) (fun _ m => ι (X.c (q^[m] d) * c.τ m)) fun _ σ => c.κ (s σ) := by
    refine ⟨⟨?_, ?_, fun m => ?_⟩, fun i => ⟨⟨(hy i).symm, fun m => ?_⟩, fun σ m => ?_⟩⟩
    · have := (X.ep 0).1.pow_eq_one
      simp only [pow_zero, pow_one] at this
      simp [this]
    · have := (X.ep 1).1.ne_one (by simpa using (Fact.out : p.Prime).one_lt)
      exact fun z => this ((ι.comp X.c).injective (z.trans (map_one _).symm))
    · simp only [← map_pow, (X.ep m).2]
    · simp only [← map_pow, mul_pow, c.rt, Function.iterate_succ_apply', hq]
    · obtain ⟨s1, s2⟩ := mem_Fx_insert_Cs_iff.1 (hs σ)
      simp only [← map_pow ι, ← map_mul ι]
      rw [← es, map_mul, s2, kummerCocycle_spec c (mem_chartGroup_iff_fixes_coord.2 s1) m, mul_left_comm]
  obtain ⟨D, hD⟩ := AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.logDerivationsExist_thm p C S
  obtain ⟨v, hv⟩ := kummerLogDerivCoboundary_thm p C S _ _ _ D (ι (r 0)) (fun m => ι (r m)) x kd hD (hF _ r0) (by simpa using n) ⟨rfl, fun m => by simp only [← map_pow, h]⟩
    fun σ m => by simp only [← map_pow ι, ← map_mul ι]; rw [← es, hx σ m]
  obtain ⟨-, Da, Dm, Dc, Dy, -⟩ := hD default
  have De : D default (ι (r 0)) = ι (X.c b * c.τ 0) := by
    rw [e, map_add, Da _ (cF a) _ (hF _ bT), Dc _ (hC a), zero_add, map_mul, eT, ← mul_assoc, ← map_mul, ← map_mul, Dm _ (cF _) _ yF, Dc _ (hC _), Dy, if_pos rfl, mul_zero, add_zero]
  refine ⟨(S.F.natDegree : ℝ) + 2 - Real.logb p ‖S.de‖, fun u β k hβ H => ?_⟩
  rw [← nm]
  refine AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner.HyB_S S _ _ _ kd (fun _ => ι (β - X.c b * c.τ 0 / r 0)) (v - ι u) k (fun _ => hF _ (sub_mem hβ (div_mem bT r0))) (fun σ => ?_) default
  have := H _ (hs σ) _ (hx σ)
  rw [← nm, ← norm_neg] at this
  refine le_of_eq_of_le (congrArg norm ?_) this
  have k := hv σ
  rw [Fintype.sum_unique, De] at k
  simp only [Fintype.sum_unique, map_sub, map_add, map_mul ι (algebraMap _ _ _), ← hz, es, map_div₀]
  linear_combination k
end ProPGrothendieck.PadicSimpsonCocycles
