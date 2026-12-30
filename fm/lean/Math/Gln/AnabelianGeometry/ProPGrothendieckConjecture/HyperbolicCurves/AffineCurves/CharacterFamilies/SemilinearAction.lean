import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
structure k1_D (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (O : Subgroup Q) where
  ρ : ℂ_[p] ≃+* ℂ_[p]
  κ : MulAut Q
  iso : ∀ a, ‖ρ a‖ = ‖a‖
  c1 : Continuous κ
  c2 : Continuous κ.symm
  mem : ∀ u, κ u ∈ O ↔ u ∈ O
namespace k1_D
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} (D : k1_D p O)
def inv : k1_D p O := ⟨D.ρ.symm, D.κ.symm, fun a => by rw [← D.iso, RingEquiv.apply_symm_apply], D.c2, D.c1, fun u => by rw [← D.mem]; simp⟩
theorem con : Continuous D.ρ := (AddMonoidHomClass.isometry_of_norm D.ρ D.iso).continuous
theorem tsum (f : ℕ → ℂ_[p]) : D.ρ (∑' k, f k) = ∑' k, D.ρ (f k) :=
  Function.LeftInverse.map_tsum f D.con D.inv.con D.ρ.symm_apply_apply
theorem hexp (a : ℂ_[p]) : D.ρ (exp a) = exp (D.ρ a) := by
  simp only [exp_eq_tsum_div, D.tsum, map_div₀, map_pow, map_natCast]
theorem hsv (f : ℂ_[p]⟦X⟧) (z : ℂ_[p]) : D.ρ (sv f z) = sv (.mk fun k => D.ρ (coeff k f)) (D.ρ z) := by
  simp only [sv, D.tsum, map_mul, map_pow, coeff_mk]
theorem zc {ψ c : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) : NodalCurveWithGroup.IsCharacterCocyclePair O (D.ρ.symm ∘ ψ ∘ D.κ) (D.ρ.symm ∘ c ∘ D.κ) := by
  have m : Set.MapsTo D.κ O O := fun u hu => (D.mem u).2 hu
  refine ⟨D.inv.con.comp_continuousOn (h.1.comp D.c1.continuousOn m), D.inv.con.comp_continuousOn (h.2.1.comp D.c1.continuousOn m), by simp [h.2.2.1], fun a ha b hb => ?_⟩
  have := h.2.2.2 _ (m ha) _ (m hb)
  simp [this.1, this.2]
def T (ψ : CharacterSpace₂ p O) : CharacterSpace₂ p O := ⟨D.ρ.symm ∘ ψ.1 ∘ D.κ, by
  have := D.zc ψ.2.1
  rwa [show D.ρ.symm ∘ (0 : Q → ℂ_[p]) ∘ D.κ = 0 from funext fun _ => by simp] at this, fun u hu => by
    simp [ψ.2.2 _ (mt (D.mem u).1 hu)]⟩
theorem T_inv (ψ : CharacterSpace₂ p O) : D.T (D.inv.T ψ) = ψ := Subtype.ext (funext fun u => by simp [T, inv])
theorem inv_T (ψ : CharacterSpace₂ p O) : D.inv.T (D.T ψ) = ψ := D.inv.T_inv ψ
def Φ : (CharacterSpace₂ p O → ℂ_[p]) →+* (CharacterSpace₂ p O → ℂ_[p]) := RingHom.pi fun ψ => D.ρ.toRingHom.comp (Pi.evalRingHom _ (D.T ψ))
theorem Φ_app (φ ψ) : D.Φ φ ψ = D.ρ (φ (D.T ψ)) := rfl
theorem hb {l : Q → ℂ_[p]} (h : IsBoundedHom O l) : IsBoundedHom O (D.ρ.symm ∘ l ∘ D.κ) := by
  have := D.zc h.1
  rw [show D.ρ.symm ∘ (1 : Q → ℂ_[p]) ∘ D.κ = 1 from funext fun _ => by simp] at this
  exact ⟨this, fun u hu => (D.inv.iso _).trans_le (h.2 _ ((D.mem u).2 hu))⟩
theorem isExponentialOnLine_semilinear {l : Q → ℂ_[p]} {n z} {ψ : CharacterSpace₂ p O} (h : IsExponentialOnLine l n z ψ) : IsExponentialOnLine (D.ρ.symm ∘ l ∘ D.κ) n (D.ρ.symm z) (D.T ψ) := by
  refine ⟨(D.inv.iso _).trans_le h.1, fun u hu => ?_⟩
  have := congrArg D.inv.ρ (h.2 _ ((D.mem u).2 hu))
  rw [D.inv.hexp] at this
  simpa [T, inv] using this
theorem wt {l : Q → ℂ_[p]} {θ} {φ : CharacterSpace₂ p O → ℂ_[p]} (h : IsAnalyticAlongLineWithGrowth (D.ρ.symm ∘ l ∘ D.κ) θ φ) : IsAnalyticAlongLineWithGrowth l θ (D.Φ φ) := by
  obtain ⟨c, h⟩ := h
  refine ⟨c, fun n => ?_⟩
  obtain ⟨s, a, f, R, M, h1, h2, h3⟩ := h n
  refine ⟨s, fun k => ⟨D.κ (a k), (D.mem _).2 (a k).2⟩, fun k => .mk fun i => D.ρ (coeff i (f k)), R, M, h1, fun k i => by rw [coeff_mk, D.iso]; exact h2 k i, fun z ψ ho => ?_⟩
  obtain ⟨e1, e2⟩ := h3 _ _ (D.isExponentialOnLine_semilinear ho)
  refine ⟨?_, by rwa [Φ_app, D.iso]⟩
  rw [Φ_app, e1, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, D.hsv]; simp [T]
theorem la {φ} (h : φ ∈ AnalyticFunctionAlgebra₂ p O) : D.Φ φ ∈ AnalyticFunctionAlgebra₂ p O := by
  induction h using Algebra.adjoin_induction with
  | mem φ h => exact Algebra.subset_adjoin fun l hl => D.wt (h _ (D.hb hl))
  | algebraMap c => exact (AnalyticFunctionAlgebra₂ p O).algebraMap_mem (D.ρ c)
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b
def S : AnalyticFunctionAlgebra₂ p O ≃+* AnalyticFunctionAlgebra₂ p O where
  toFun φ := ⟨D.Φ φ, D.la φ.2⟩
  invFun φ := ⟨D.inv.Φ φ, D.inv.la φ.2⟩
  left_inv φ := Subtype.ext (funext fun ψ => by simp only [Φ_app, D.T_inv]; simp [inv])
  right_inv φ := Subtype.ext (funext fun ψ => by simp only [Φ_app, D.inv_T]; simp [inv])
  map_mul' a b := Subtype.ext (map_mul D.Φ a.1 b.1)
  map_add' a b := Subtype.ext (map_add D.Φ a.1 b.1)
def one : k1_D p O := { D with ρ := .refl _, iso := fun _ => rfl }
end k1_D
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q}
theorem k1_sum {ψ : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) {c : Fin r → Q → ℂ_[p]} (hc : ∀ k, NodalCurveWithGroup.IsCharacterCocyclePair O ψ (c k)) (w : Fin r → ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ fun u => ∑ k, c k u * w k := by
  refine ⟨h.1, continuousOn_finsetSum _ fun k _ => (hc k).2.1.mul continuousOn_const, h.2.2.1, fun a ha b hb => ⟨(h.2.2.2 a ha b hb).1, ?_⟩⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [((hc k).2.2.2 a ha b hb).2]; ring
theorem coboundary_isCocycle {ψ : Q → ℂ_[p]} (h : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) (b : ℂ_[p]) : NodalCurveWithGroup.IsCharacterCocyclePair O ψ fun u => b * (ψ u - 1) :=
  ⟨h.1, continuousOn_const.mul (h.1.sub continuousOn_const), h.2.2.1, fun u hu v hv => ⟨(h.2.2.2 u hu v hv).1, by simp only [(h.2.2.2 u hu v hv).1]; ring⟩⟩
theorem k1_det (D : k1_D p O) (hx : ∀ i, x i ∈ O)
    (e : ∀ (ψ : Q → ℂ_[p]) w, NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ψ (ec O x ψ w) ∧ ec O x ψ w ∘ x = w ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → c ∘ x = w → Set.EqOn c (ec O x ψ w) O)
    (ψ : CharacterSpace₂ p O) (h0 : ψ.1 (x 0) - 1 ≠ 0) (h1 : ψ.1 (D.κ (x 0)) - 1 ≠ 0) : (mx O x D.κ ψ.1).det ≠ 0 := by
  intro hd
  obtain ⟨w, w0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have z1 : NodalCurveWithGroup.IsCharacterCocyclePair O (ψ.1 ∘ D.κ) 0 := (D.one.T ψ).2.1
  let c : Q → ℂ_[p] := fun u => ∑ k, ec O x (ψ.1 ∘ D.κ) (Pi.single k.succ 1) (D.κ.symm u) * w k
  have z2 : NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c := by
    have := D.one.inv.zc (k1_sum z1 (fun k => (e _ (Pi.single (Fin.succ k) 1) z1).1) w)
    convert this using 1
    · funext u; simp [k1_D.one, k1_D.inv]
    · rfl
  have hv : ∀ k i, ec O x (ψ.1 ∘ D.κ) (Pi.single k 1) (x i) = (Pi.single k 1 : Fin (r + 1) → ℂ_[p]) i := fun k i => congrFun (e _ _ z1).2.1 i
  have z3 : (fun u => c (x 0) / (ψ.1 (x 0) - 1) * (ψ.1 u - 1)) ∘ x = c ∘ x := by
    funext j
    refine Fin.cases (div_mul_cancel₀ _ h0) (fun j => ?_) j
    have := congrFun hw j
    simp only [Matrix.mulVec, dotProduct, mx, Matrix.of_apply, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, Function.comp, Pi.zero_apply, one_mul] at this
    simp only [Function.comp]
    rw [div_mul_eq_mul_div, div_eq_iff h0]
    simp only [c]
    linear_combination -this
  have z4 : ∀ u ∈ O, c u = c (x 0) / (ψ.1 (x 0) - 1) * (ψ.1 u - 1) := fun u hu =>
    ((e _ _ ψ.2.1).2.2 _ z2 rfl hu).trans ((e _ _ ψ.2.1).2.2 _ (coboundary_isCocycle ψ.2.1 _) z3 hu).symm
  have z5 : ∀ i, c (D.κ (x i)) = ∑ k, (Pi.single k.succ 1 : Fin (r + 1) → ℂ_[p]) i * w k := fun i => by
    simp only [c, MulEquiv.symm_apply_apply, hv]
  have z6 : c (x 0) / (ψ.1 (x 0) - 1) = 0 := by
    have := z4 _ ((D.mem _).2 (hx 0))
    rw [z5] at this
    exact (mul_eq_zero.1 (this.symm.trans (by simp [(Fin.succ_ne_zero _).symm]))).resolve_right h1
  refine w0 (funext fun j => ?_)
  have := z4 _ ((D.mem _).2 (hx j.succ))
  rw [z5, z6, zero_mul] at this
  simpa [Pi.single_apply] using this
end
theorem k1_of (hP : CharactersCocyclesFromValues ∧ RingLawsAndGerms ∧ FX ∧ SmallGrowthVanishing ∧ FreeLineConnected ∧ TT ∧ SL ∧ RestrictionCompositionFormRules ∧ InfiniteZerosVanishing ∧ OrderOfZeroOfForms ∧ F1 ∧ F3 ∧ FZ ∧ ExistsUnramifiedContinuousMap ∧ GaloisActionAndLayers) (ri : RowsStatement) : K1 := by
  intro p _ X hp Q _ _ _ _ _ _ A O r x hr fr ch _
  have ec' := hP.1 p Q O r x hp hr fr
  have wa := (hP.2.1 p Q O r x hp hr fr).1
  have r1 := (ri p X hp Q A O r x hr fr).1
  have hx : ∀ i, x i ∈ O := fun i => by obtain ⟨z, hz, -⟩ := fr.2.2; rw [hz]; exact (z i).2
  let D : A.E → k1_D p O := fun e => ⟨MulSemiringAction.toRingEquiv (padicAbsGaloisGroup p) ℂ_[p] (X.res e.1.1), e.1.2, norm_padicAbsGalois_smul _, e.2.1,
    e.2.1.continuous_symm_of_equiv_compact_to_t2 (f := e.1.2.toEquiv), ch _ e.2.1⟩
  let t : Q → AnalyticFunctionAlgebra₂ p O := fun u => ⟨_, wa u⟩ - 1
  let y : A.E → Fin (r + 1) → Fin (r + 1) → AnalyticFunctionAlgebra₂ p O := fun e k j => (D e).one.S ⟨_, r1 k _ (((D e).inv.mem _).2 (hx j))⟩
  let a : A.E → Matrix (Fin r) (Fin r) (AnalyticFunctionAlgebra₂ p O) := fun e => .of fun j k => t (x 0) * y e k.succ j.succ - t (x j.succ) * y e k.succ 0
  have ha : ∀ e ψ i j, (a e i j).1 ψ = mx O x e.1.2 ψ.1 i j := fun e ψ i j => rfl
  have t0 : t (x 0) ≠ 0 := fun h => by
    obtain ⟨ψ, hψ⟩ := (ec'.1 fun _ => 1 + p).1 fun _ => by
      rw [add_sub_cancel_left, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
    have h2 : ψ.1 (x 0) - 1 = 0 := congrFun (congrArg Subtype.val h) ψ
    rw [show ψ.1 (x 0) = 1 + p from congrFun hψ 0, add_sub_cancel_left] at h2
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast h2)
  have hd : ∀ e, ((a e).map (algebraMap _ (Cu.F (p := p) O))).det ≠ 0 := fun e h => by
    have h1 : (a e).det = 0 := IsFractionRing.injective (AnalyticFunctionAlgebra₂ p O) (Cu.F (p := p) O) (by rw [RingHom.map_det, map_zero]; exact h)
    refine mul_ne_zero t0 ((D e).one.S.map_ne_zero_iff.2 t0) (Subtype.ext (funext fun ψ => ?_))
    by_contra hn
    obtain ⟨n1, n2⟩ := mul_ne_zero_iff.1 (show (ψ.1 (x 0) - 1) * (ψ.1 (e.1.2 (x 0)) - 1) ≠ 0 from hn)
    refine k1_det (D e) hx (fun ψ w h => ⟨(ec'.2.2.2.1 ψ w h).1, (ec'.2.2.2.1 ψ w h).2.1, fun c hc hw => ((ec'.2.2.2.1 ψ w h).2.2.2 ψ c hc rfl hw).2⟩) ψ n1 n2 ?_
    have := congrArg ((Pi.evalAlgHom ℂ_[p] _ ψ).comp (AnalyticFunctionAlgebra₂ p O).val) h1
    rw [AlgHom.map_det, map_zero] at this
    exact this
  refine ⟨fun e => IsFractionRing.ringEquivOfRingEquiv (D e).S, fun e => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd e), fun e => ⟨fun φ => ⟨(D e).S φ, IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _, fun ψ ψ' h => ?_⟩, a e, rfl, ha e⟩⟩
  have : (D e).T ψ' = ψ := Subtype.ext (funext fun u => (RingEquiv.symm_apply_eq _).2 (h u))
  rw [← this]; rfl
end ProPGrothendieck.HyperbolicCurves
