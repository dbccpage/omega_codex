import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Fraction.LocalPolarPart
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.WiebeDescent
noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Katz
open Fr
variable {J O : Type} [Fintype J] [DecidableEq J] [CommRing O] [Algebra ℂ O] {d : ℕ} {o : Fin d ≃ J} {x : J → ℂ}

def dual (D : Derivation ℂ O O) : O →+* DualNumber O where
  toFun f := .inl f + .inr (D f)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul_comm]

theorem res_der (R : Coord J O) (D : Derivation ℂ O O) (j : J) (hD : ∀ i, D (R.w i) = if i = j then 1 else 0) {a : J → O} (h : R.Par a) (H : O) :
    R.res (a ^ 2) (D H * ∏ i, a i - H * D (∏ i, a i)) = 0 := by
  let ι := TrivSqZeroExt.inlHom O O
  have val {a : J → O} (h : R.Par a) : ∀ᶠ r in atTop, ∃ M : Matrix J J (DualNumber O), M *ᵥ dual D ∘ a = ι ∘ (R.w ^ (r + 1)) ∧
      ∀ H, R.res (a ^ 2) (D H * ∏ i, a i - H * D (∏ i, a i)) = R.top r (dual D H * M.det).snd := by
    obtain ⟨s, C, e⟩ := h.pow 2
    filter_upwards [eventually_ge_atTop s] with r le
    obtain ⟨C, e⟩ := exists_mat (a := a ^ 2) (b := R.w ^ (r + 1)) fun i =>
      Ideal.pow_mem_of_pow_mem _ (mem_spanRange_iff.2 ⟨C i, congrFun e i⟩) (Nat.succ_le_succ le)
    refine ⟨ι.mapMatrix C * diagonal fun i => dual (-D) (a i), funext fun i => ?_, fun H => ?_⟩
    · rw [← mulVec_mulVec, ← e, Function.comp_apply, RingHom.map_mulVec]
      congr 1; ext <;> simp [mulVec_diagonal, dual, ι, sq, mul_comm]
    · rw [R.res_eq e, det_mul, ← RingHom.map_det, det_diagonal, ← map_prod]
      generalize ∏ i, a i = P
      congr 1; simp [dual, ι]; ring
  obtain ⟨r, C, e⟩ := id h
  obtain ⟨s, ⟨M, m1, m2⟩, N, n1, n2⟩ := ((val h).and (val (a := R.w ^ (r + 1)) ⟨r, 1, one_mulVec _⟩)).exists
  replace n1 : (N * (dual D).mapMatrix C) *ᵥ dual D ∘ a = ι ∘ (R.w ^ (s + 1)) := by
    rw [← n1, ← mulVec_mulVec, ← e]; exact congrArg _ (funext fun i => (RingHom.map_mulVec ..).symm)
  obtain ⟨c, hc⟩ : ∃ c : J → DualNumber O, ∑ i, c i * ι (R.w i ^ (s + 1)) ^ 2 = (M.det - (N * (dual D).mapMatrix C).det) * ∏ i, ι (R.w i ^ (s + 1)) :=
    mem_spanRange_iff.1 (ArtinSoluble.C.Rec.Symb.wiebe_mem _ (x := dual D ∘ a) (by rw [m1]; simp) (by rw [n1]; simp) fun i => Ideal.subset_span ⟨i, sq _⟩)
  have key : R.top s (dual D H * (M.det - (N * (dual D).mapMatrix C).det)).snd = 0 := by
    have sn (u f) : (u * ι f).snd = u.snd * f := by simp [ι]
    rw [← R.top_add s (s + 1), ← sn, mon, map_prod, mul_assoc, ← hc, Finset.mul_sum, TrivSqZeroExt.snd_sum]
    refine R.top_mem (mem_spanRange_iff.2 ⟨fun i => (dual D H * c i).snd, Finset.sum_congr rfl fun i _ => ?_⟩)
    rw [← map_pow, ← mul_assoc, sn, Pi.pow_apply]; ring
  rw [mul_sub, TrivSqZeroExt.snd_sub, map_sub, sub_eq_zero, det_mul, ← RingHom.map_det, mul_comm N.det, ← mul_assoc, ← map_mul] at key
  rw [m2, key, ← n2, R.res_eq (C := 1) (r := r + r + 1) (by rw [one_mulVec]; ring), det_one, mul_one]
  have dm (k : J → ℕ) : ∃ k' : J → ℕ, k' j = k j - 1 ∧ D (mon R.w k) = k j • mon R.w k' := by
    refine ⟨Function.update k j (k j - 1), by simp, ?_⟩
    have z : D (∏ i ∈ {j}ᶜ, R.w i ^ k i) = 0 := Finset.prod_induction _ (D · = 0) (by simp +contextual) (by simp) (by simp +contextual [hD])
    have e : ∏ i ∈ {j}ᶜ, R.w i ^ Function.update k j (k j - 1) i = ∏ i ∈ {j}ᶜ, R.w i ^ k i := Finset.prod_congr rfl (by simp +contextual)
    simp [mon, Fintype.prod_eq_mul_prod_compl j, z, e, hD]; ring
  refine R.ind r (LinearMap.ker (R.top (r + r + 1) ∘ₗ (LinearMap.mulRight ℂ (mon R.w fun _ => r + 1) ∘ₗ D.toLinearMap -
    LinearMap.mulRight ℂ (D (mon R.w fun _ => r + 1))))) (fun F hF => ?_) (fun k hk => ?_) (H * C.det)
  · obtain ⟨c, rfl⟩ := mem_spanRange_iff.1 hF
    refine sum_mem fun i _ => R.top_mem (Ideal.mem_of_dvd _ ?_ (mem_spanRange_self _ i))
    obtain ⟨q, e⟩ : R.w i ^ (r + 1) ∣ mon R.w fun _ => r + 1 := Finset.dvd_prod_of_mem (R.w · ^ (r + 1)) (Finset.mem_univ i)
    exact ⟨D (c i) * q - c i * D q, by simp [e]; ring⟩
  · obtain ⟨k1, a1, b1⟩ := dm k
    obtain ⟨k2, a2, b2⟩ := dm fun _ => r + 1
    have := hk j
    change R.top _ (D (mon R.w k) * _ - mon R.w k * _) = 0
    rw [b1, b2, smul_mul_assoc, mul_smul_comm, ← mon_add, ← mon_add, map_sub, map_nsmul, map_nsmul, R.top_mon _ (k + k2),
      if_neg fun h => by have := h j; simp at this; omega, R.top_mon]
    split_ifs with h
    · have := h j; simp at this ⊢; omega
    · simp

set_option maxHeartbeats 600000 in
theorem polar_der {F Q} {a : J → (J → ℂ) → ℂ} (hF : AnalyticAt ℂ F x) (ha : ∀ i, AnalyticAt ℂ (a i) x) (h : Polar o F (fun i => a (o i)) x Q) (j : J) :
    Polar o ((fderiv ℂ F · (Pi.single j 1)) * ∏ i, a i - F * (fderiv ℂ (∏ i, a i) · (Pi.single j 1))) (fun i => a (o i) ^ 2) x fun u => u j * Q u := by
  obtain ⟨δ, hδ⟩ : ∃ δ : AnalyticAtSubalgebra x → AnalyticAtSubalgebra x, ∀ F, (δ F).1 = (fderiv ℂ F.1 · (Pi.single j 1)) :=
    ⟨fun F => ⟨(fderiv ℂ F.1 · (Pi.single j 1)), ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : J → ℂ)).analyticAt _).comp (an F).fderiv⟩, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Derivation ℂ (Og x) (Og x), ∀ F, D (gm F) = gm (δ F) := by
    obtain ⟨D, hD⟩ : ∃ D : Og x → Og x, ∀ F, D (gm F) = gm (δ F) := ⟨fun f => gm (δ (gm_surj f).choose), fun F =>
      gm_eq.2 ((EventuallyEq.fderiv (𝕜 := ℂ) (gm_eq.1 (gm_surj (gm F)).choose_spec)).mono fun z e => by simp only [hδ, e])⟩
    have df (F : AnalyticAtSubalgebra x) := (an F).eventually_analyticAt.mono fun _ h => h.differentiableAt
    refine ⟨.mk' ⟨⟨D, gm_surj.forall₂.2 fun F G => ?_⟩, fun c => gm_surj.forall.2 fun F => ?_⟩ (gm_surj.forall₂.2 fun F G => ?_), hD⟩
    · simp only [← map_add, hD, gm_eq]; filter_upwards [df F, df G] with z a b; simp [hδ, fderiv_add a b]
    · simp only [← _root_.map_smul, hD, gm_eq]; filter_upwards [df F] with z a; simp [hδ, fderiv_const_smul a]
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, ← map_add, ← map_mul, hD, gm_eq]
      filter_upwards [df F, df G] with z a b; simp [hδ, fderiv_mul a b]
  have dv (F G : AnalyticAtSubalgebra x) (h : ∀ z, HasLineDerivAt ℂ F.1 (G.1 z) z (Pi.single j 1)) : D (gm F) = gm G := (hD F).trans <| gm_eq.2 <|
    (an F).eventually_analyticAt.mono fun z a => (congrFun (hδ F) z).trans <| (a.differentiableAt.hasFDerivAt.hasLineDerivAt _).unique (h z)
  have dw (i) : D ((co x).w i) = if i = j then 1 else 0 := (dv (W x i) (algebraMap ℂ _ ((Pi.single j 1 : J → ℂ) i)) fun z =>
    ((hasDerivAt_mul_const _).const_add _).sub_const _).trans (by rw [Pi.single_apply]; split <;> simp)
  have de (u) := dv (ExponentialGerm x u) (-u j • ExponentialGerm x u) fun z => by
    simpa [HasLineDerivAt, Ex_apply, add_sub_right_comm, mul_comm] using (((hasDerivAt_mul_const (x := 0) (u j)).const_add (u ⬝ᵥ (z - x))).neg).cexp
  let f : AnalyticAtSubalgebra x := ⟨F, hF⟩
  let b (i) : AnalyticAtSubalgebra x := ⟨a i, ha i⟩
  obtain ⟨P, hQ⟩ := (polar_iff f b).1 h
  rw [show ∏ i, a i = (∏ i, b i).1 by simp [b], ← hδ, ← hδ f]
  refine (polar_iff (δ f * ∏ i, b i - f * δ (∏ i, b i)) (b ^ 2)).2 ?_
  rw [show gm ∘ (b ^ 2) = (gm ∘ b) ^ 2 by ext; simp]
  refine ⟨P.pow 2, fun u => Eq.symm ?_⟩
  beta_reduce
  rw [hQ, ← P.res_pow 1, ← sub_eq_zero, ← smul_eq_mul (u j), ← _root_.map_smul, ← map_sub, ← res_der _ D j dw P (gm f * gm (ExponentialGerm x u))]
  refine congrArg ((co x).res ((gm ∘ b) ^ 2)) ?_
  simp [← hD, de, mon, Algebra.smul_def]; ring

theorem polar_simple {F} {a : J → (J → ℂ) → ℂ} (hF : AnalyticAt ℂ F x) (ha : ∀ i, AnalyticAt ℂ (a i) x) (z : ∀ i, a i x = 0) {Δ : ℂ} (h0 : Δ ≠ 0)
    (hΔ : (of fun i j => fderiv ℂ (a i) x (Pi.single j 1)).det = Δ) : Polar o F (fun i => a (o i)) x fun _ => F x / Δ := by
  let b (i) : AnalyticAtSubalgebra x := ⟨a i, ha i⟩
  choose G g1 g2 using fun i => hadamard (b i)
  have e : gm.mapMatrix (of G) *ᵥ (co x).w = gm ∘ b := funext fun i => (g2 i).trans (by simp [b, z])
  have v : (of G).det.1 x = Δ := ((Pi.evalRingHom _ x).comp (AnalyticAtSubalgebra x).val.toRingHom |>.map_det (of G)).trans ((congrArg det (Matrix.ext g1)).trans hΔ)
  have u := isUnit_gm (v ▸ h0)
  rw [AlgHom.map_det] at u
  have P : (co x).Par (gm ∘ b) := ⟨0, (gm.mapMatrix (of G))⁻¹, by rw [← e, mulVec_mulVec, nonsing_inv_mul _ u]; simp⟩
  have : Pol (gm (of G).det) (gm ∘ b) fun _ => 1 := ⟨P, fun u => by
    rw [mul_comm, AlgHom.map_det, P.transform e, Coord.res_eq _ (C := 1) (r := 0) (by simp)]
    simpa [mon] using (top_exp (x := x) (r := 0) (m := 0) (by simp) u).symm⟩
  obtain ⟨c, -, hc⟩ := hadamard ((⟨F, hF⟩ : AnalyticAtSubalgebra x) - (F x / Δ) • (of G).det)
  refine (polar_iff ⟨F, hF⟩ b).2 (mul_one (F x / Δ) ▸ this.congr (F x / Δ) (spanRange_le (a := (co x).w) (fun j => ?_) (mem_spanRange_iff.2 ⟨_, hc.trans (by simp [v, h0])⟩)))
  exact mem_spanRange_iff.2 ⟨_, congrFun (show (gm.mapMatrix (of G))⁻¹ *ᵥ gm ∘ b = _ by rw [← e, mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec]) j⟩

end ArtinSoluble.Z.K.Katz
