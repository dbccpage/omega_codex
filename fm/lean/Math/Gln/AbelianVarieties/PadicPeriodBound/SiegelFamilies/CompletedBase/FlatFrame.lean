import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.ModelBaseRing

open Polynomial Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K

def HoldsEventually (P : ℕ → Prop) : Prop := ∃ M ≠ 0, ∀ b ≠ 0, M ∣ b → P b
theorem HoldsEventually.and {P Q : ℕ → Prop} : HoldsEventually P → HoldsEventually Q → HoldsEventually fun b => P b ∧ Q b := fun ⟨M, a, h⟩ ⟨N, a', h'⟩ =>
  ⟨M * N, mul_ne_zero a a', fun b c d => ⟨h b c ((dvd_mul_right _ _).trans d), h' b c ((dvd_mul_left _ _).trans d)⟩⟩
theorem HoldsEventually.mono {P Q : ℕ → Prop} (k : ∀ b, P b → Q b) : HoldsEventually P → HoldsEventually Q := fun ⟨M, a, h⟩ => ⟨M, a, fun b c d => k b (h b c d)⟩
theorem HoldsEventually.of {P : ℕ → Prop} (k : ∀ b, P b) : HoldsEventually P := ⟨1, one_ne_zero, fun b _ _ => k b⟩
theorem HoldsEventually.all {n : ℕ} {P : Fin n → ℕ → Prop} (h : ∀ i, HoldsEventually (P i)) : HoldsEventually fun b => ∀ i, P i b := by
  choose M a h using h
  exact ⟨∏ i, M i, Finset.prod_ne_zero_iff.2 fun i _ => a i, fun b c d i =>
    h i b c ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans d)⟩
def evS {S : Type} [CommRing S] (U : ℕ → Subring S) : Subring S where
  carrier := {x | HoldsEventually fun b => x ∈ U b}
  mul_mem' := fun a b => (HoldsEventually.and a b).mono fun _ h => mul_mem h.1 h.2
  add_mem' := fun a b => (HoldsEventually.and a b).mono fun _ h => add_mem h.1 h.2
  neg_mem' := fun a => HoldsEventually.mono (fun _ h => neg_mem h) a
  one_mem' := .of fun _ => one_mem _
  zero_mem' := .of fun _ => zero_mem _

variable {K₀ K : IntermediateField ℚ ℂ} {n g l b : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ}

theorem ev_poly (h : ∀ x ∈ K₀, HoldsEventually fun b => x ∈ IntegersAwayFrom₂ K b) (A : (MP (Fin n) K₀)[X]) : HoldsEventually fun b => ∃ A' : (MP (Fin n) (IntegersAwayFrom₂ K b))[X],
    A'.map (MvPolynomial.map (algebraMap _ ℂ)) = A.map (MvPolynomial.map (algebraMap _ ℂ)) :=
  (poly_mem (mapRingHom (MvPolynomial.map (algebraMap K₀ ℂ)))
    (evS fun b => (mapRingHom (MvPolynomial.map (algebraMap (IntegersAwayFrom₂ K b) ℂ))).range)
    (fun c => (h c c.2).mono fun b k => ⟨C (MvPolynomial.C ⟨c, k⟩), by simp; rfl⟩)
    fun i => .of fun b => ⟨C (MvPolynomial.X i), by simp⟩).2 (.of fun b => ⟨X, by simp⟩) A

theorem ev_map {R : Type} [CommRing R] [Algebra R ℂ] (x : Fin n → ℂ) (t) (B : (MP (Fin n) R)[X]) :
    (B.map (MvPolynomial.map (algebraMap R ℂ))).eval₂ (MvPolynomial.eval x) t = ev x t B := by
  rw [eval₂_map]
  congr 1
  exact RingHom.ext fun P => MvPolynomial.eval_map _ _ P

theorem dsc_at (h1 : HatRow) (h2 : LiftRow) (h3 : ExRow) (h4 : HorRow) (h5 : MulRow) (s : Std Φ Z c) (h : Φ.Fam l) (z : Φ.T)
    {A : Subring (Tot Φ Φ.T → ℂ)} {X : Dat A n g Φ.ι} (m : Model Φ Φ.T (IntegersAwayFrom₂ K b) id A X) (o : IntegersAwayFrom₂ K₀ Φ.b ≤ IntegersAwayFrom₂ K b)
    {q : ℕ} [Fact q.Prime] (j : ℂ →+* ℂ_[q]) (q2 : q ≠ 2) (ru : X.Rules) (sm : X.Smo) (tf : X.Tf q)
    (eo : Et (Int.castRingHom (IntegersAwayFrom₂ K b))) {σ hσ} (fo : ∀ x ∈ IntegersAwayFrom₂ K b, j x ∈ frS σ hσ) (hy : ∀ i, Φ.y z i ∈ IntegersAwayFrom₂ K b) (ha : Φ.a z ∈ IntegersAwayFrom₂ K b)
    (hd : (MvPolynomial.aeval (Φ.y z) Φ.d)⁻¹ ∈ IntegersAwayFrom₂ K b) {M : (MP (Fin n) (IntegersAwayFrom₂ K b))[X]} (mo : M.Monic)
    (hM : ∀ B, (∀ τ ∈ Φ.T, ev (Φ.y τ) (Φ.a τ) B = 0) ↔ M ∣ B) :
    Dsc (of fun s t => MvPowerSeries.map j (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) s t)) := by
  obtain ⟨ψ, hψ, un, gen⟩ := model_psi m h o
  choose x hx using tot_onto s h
  let w : Φ.T → Tot Φ Φ.T := fun τ => ⟨(τ, x τ), τ.2, hx τ⟩
  let κ₀ : X.L →+* BaseFunction Φ := Pi.ringHom fun τ => ((Pi.evalRingHom _ (w τ)).comp A.subtype).comp X.L.subtype
  have k0 : ∀ B τ, κ₀ (ψ B) τ = ev (Φ.y τ) (Φ.a τ) B := fun B τ => hψ B (w τ)
  have kc : ∀ c, κ₀ (ψ (C (MvPolynomial.C c))) = cst Φ c := fun c => _root_.funext fun τ => by
    rw [k0, ev_C, MvPolynomial.aeval_C]; rfl
  have ky : ∀ i, κ₀ (ψ (C (MvPolynomial.X i))) = yy Φ i := fun i => _root_.funext fun τ => by
    rw [k0, ev_C, MvPolynomial.aeval_X]; rfl
  have ka : κ₀ (ψ Polynomial.X) = fun τ : Φ.T => Φ.a τ := _root_.funext fun τ => (k0 _ τ).trans (eval₂_X _ _)
  have ind : ∀ U : Subring (BaseFunction Φ), (∀ c : IntegersAwayFrom₂ K b, cst Φ c ∈ U) → (∀ i, yy Φ i ∈ U) → (fun τ : Φ.T => Φ.a τ) ∈ U →
      (fun τ : Φ.T => MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹ ∈ U → ∀ x, κ₀ x ∈ U := fun U a1 a2 a3 a4 x => by
    obtain ⟨k, B, e⟩ := gen x
    have := mul_mem (pow_mem a4 k) ((poly_mem (κ₀.comp ψ) U (fun c => (kc c).symm ▸ a1 c) fun i => (ky i).symm ▸ a2 i).2 (ka.symm ▸ a3) B)
    convert this using 1
    funext τ
    rw [RingHom.comp_apply, ← e, map_mul, map_pow, Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, k0, ev_C, aeval_incl,
      Pi.inv_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (h.dom.2.2 τ τ.2))]
  let κ : X.L →+* AnalyticFunctionRing h := κ₀.codRestrict _ (ind _ (fun c => const_mem_analyticSubring h c) (coordinate_mem_analyticFunctionRing h) (isAnalytic_restrict h h.an.1)
    (inv_mem_analyticFunctionRing h (isAnalytic_restrict h (analyticOnNhd_mvPolynomial_aeval h.chart.1 Φ.d)) fun τ => h.dom.2.2 τ τ.2))
  let η : AnalyticFunctionRing h →+* PS n q := (MvPowerSeries.map j).comp (serHom h z)
  have η0 : ∀ f, MvPowerSeries.constantCoeff (η f) = j (f.1 z) := fun f => congrArg j (ser_const h z f.1)
  have ηc : ∀ c, η ⟨_, const_mem_analyticSubring h c⟩ = MvPowerSeries.C (j c) := fun c =>
    (congrArg (MvPowerSeries.map j) (ser_cst h c z)).trans (MvPowerSeries.map_C _ _)
  have tc : ∀ c, η (κ (ψ (C (MvPolynomial.C c)))) = MvPowerSeries.C (j c) := fun c =>
    (congrArg η (Subtype.ext (kc c))).trans (ηc c)
  have ty : ∀ i, η (κ (ψ (C (MvPolynomial.X i)))) = MvPowerSeries.C (j (Φ.y z i)) + MvPowerSeries.X i := fun i => by
    refine (congrArg η (Subtype.ext (ky i) : _ = ⟨_, coordinate_mem_analyticFunctionRing h i⟩)).trans ((congrArg (MvPowerSeries.map j) (chartSeries_coordinate h i z)).trans ?_)
    rw [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
  have t0 : ∀ x, MvPowerSeries.constantCoeff ((η.comp κ) x) ∈ frS σ hσ := fun x => (η0 (κ x)).symm ▸
    fo _ (ind ((IntegersAwayFrom₂ K b).comap (Pi.evalRingHom _ z)) (fun c => c.2) hy ha hd x)
  have ker : ∀ B, ψ B = 0 ↔ M ∣ B := fun B => by
    rw [← hM]
    exact ⟨fun e τ hτ => by rw [← k0 B ⟨τ, hτ⟩, e]; rfl, fun e => Subtype.ext (Subtype.ext (_root_.funext fun v =>
      (hψ B v).trans (e _ v.2.1)))⟩
  obtain ⟨u, v, bz⟩ : ∃ u v, u * M + v * derivative M = C (MvPolynomial.map (Subring.inclusion o) Φ.d) := by
    obtain ⟨E, u, v, -, e1, e2⟩ := h.etale
    obtain ⟨N, hN⟩ := (hM (E.map (MvPolynomial.map (Subring.inclusion o)))).1 fun τ hτ => by
      refine (eval₂_map _ _ _).trans (Eq.trans ?_ (e2 τ hτ))
      congr 1
      exact RingHom.ext (aeval_incl o _)
    have := congrArg (Polynomial.map (MvPolynomial.map (Subring.inclusion o))) e1
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hN, derivative_mul, map_C] at this
    exact ⟨u.map (MvPolynomial.map (Subring.inclusion o)) * N + v.map (MvPolynomial.map (Subring.inclusion o)) * derivative N,
      v.map (MvPolynomial.map (Subring.inclusion o)) * N, by rw [← this]; ring⟩
  have et := (eo.mv fun i => ⟨_, hy i⟩).comp (et_of (i := ψ.comp C) (a := ψ Polynomial.X) mo (fun B => by rw [ev_psi, ker]) bz un
    fun x => by simp only [ev_psi]; exact gen x)
  let c : Fin n → Mx g X.L := fun ν => of fun a b => ⟨_, (ru.base.2 ν).2.1 a b⟩
  let P : Mx g (AnalyticFunctionRing h) := of fun a b => ⟨_, isAnalytic_restrict h (h.an.2.1 a b)⟩
  have eJ : (of fun s t => MvPowerSeries.map j (Φ.ser z fun y => (Φ.per y * (Φ.per z)⁻¹) s t))
      = P.map η * (Φ.per z)⁻¹.map fun x => MvPowerSeries.C (j x) := Matrix.ext fun a b => by
    simp only [mul_apply (M := P.map η), map_apply, ← ηc, ← map_mul, ← map_sum]
    rw [of_apply, ← ser_res h _ z.2]
    refine congrArg (fun f => MvPowerSeries.map j (Φ.ser z (ext Φ f))) (_root_.funext fun τ => ?_)
    rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]; rfl
  refine core h1 h2 h3 h4 h5 X q2 m.gen ru sm tf et (fun ν μ => ?_) (η.comp κ)
    (int_of ψ ((ker M).2 dvd_rfl) bz un gen _ (fun x => (t0 x).1) (fun c => (tc c).symm ▸ C_mem_integralSeries (fo _ c.2).1)
      fun i => (ty i).symm ▸ add_mem (C_mem_integralSeries (fo _ (hy i)).1) (X_mem_integralSeries₂ i)) (fun ν => ?_) t0 c (fun _ _ _ => rfl) _ (fun ν => ?_) ?_
  · let ι := X.L.subtype.comp ((ψ.comp C).comp MvPolynomial.C)
    have e1 := eo.der ι ((X.D ν).toLinearMap.toAddMonoidHom.comp ι.toAddMonoidHom) (fun a b => by simp) (fun r => by simp) ⟨_, hy μ⟩
    have e2 : (ψ (C (MvPolynomial.X μ))).1 = X.y μ := Subtype.ext (_root_.funext fun v => by
      rw [hψ, ev_C, MvPolynomial.aeval_X, (m.val v).2.2.1]; rfl)
    rw [RingHom.comp_apply, centering_X, map_sub, AddSubgroupClass.coe_sub, map_sub, RingHom.comp_apply, e2, (ru.base.2 ν).2.2.2]
    exact sub_eq_self.2 e1
  · simp only [RingHom.comp_apply, centering_X, map_sub, tc, ty, add_sub_cancel_left]
  · have e1 : (P.map η).map (MvPowerSeries.pderiv (R := ℂ_[q]) ν) = (c ν).map (η.comp κ) * P.map η := Matrix.ext fun a b => by
      simp only [mul_apply, map_apply, RingHom.comp_apply, ← map_mul, ← map_sum]
      refine (taylorSeries_derivative_eq_pderiv h z j ν _).trans (congrArg η (Subtype.ext (_root_.funext fun τ => ?_)))
      rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      exact (coordDeriv_single_restrict h ν (fun y => Φ.per y a b) τ).trans (((m.val (w τ)).2.2.2.2 ν).2 a b)
    have e2 : ((Φ.per z)⁻¹.map fun x => (MvPowerSeries.C (j x) : PS n q)).map (MvPowerSeries.pderiv (R := ℂ_[q]) ν) = 0 :=
      Matrix.ext fun a b => MvPowerSeries.pderiv_C (r := j ((Φ.per z)⁻¹ a b))
    rw [eJ, der_mul, e1, e2, Matrix.mul_zero, add_zero, Matrix.mul_assoc]
  · rw [← Matrix.map_one j (map_zero j) (map_one j), ← mul_nonsing_inv _ (per_det h z.2).isUnit]
    refine Matrix.ext fun a b => ?_
    rw [map_apply, of_apply, ← ser_res h _ z.2]
    exact congrArg j (ser_const h z _)

end MumfordTateTateForms.LG.LevelRing.K

namespace MumfordTateTateForms.LG.LevelRing
open K

theorem dscRow_of (hF : FieldRow) (hP : PreRow) (hH : MinimalPolynomialRootsAreSheets) (h3 : ExRow) (h4 : HorRow) (h5 : MulRow) (h1 : HatRow) (h2 : LiftRow)
    (hD : DerRow) (hZ : SiegelFamiliesDef5) (hT : TfRow) : DscRow := by
  intro K₀ n g Φ Z c l _ s h z ⟨hz, fin⟩
  have le : K₀ ≤ Φ.fld z := le_sup_left
  have hg : ∀ x ∈ insert (Φ.a z) (Set.range (Φ.y z)), x ∈ Φ.fld z := fun x hx =>
    (le_sup_right : _ ≤ Φ.fld z) (IntermediateField.subset_adjoin _ _ hx)
  have e : ∀ x ∈ Φ.fld z, HoldsEventually fun b => x ∈ IntegersAwayFrom₂ (Φ.fld z) b := hF.2.2.2 _ fin
  have hd : MvPolynomial.aeval (Φ.y z) Φ.d ∈ Φ.fld z := ev_C (Φ.y z) 0 Φ.d ▸ (poly_mem (K.ev (Φ.y z) 0) (Φ.fld z).toSubring
    (fun c => by rw [ev_C, MvPolynomial.aeval_C]; exact le (localisedIntegers_le_toSubring c.2))
    fun i => by rw [ev_C, MvPolynomial.aeval_X]; exact hg _ (.inr ⟨i, rfl⟩)).1 Φ.d
  obtain ⟨A₀, mo, hA, -⟩ := hH K₀ n g Φ Z c s (hP K₀ n g Φ Z c l s h).1
  obtain ⟨b, b0, k⟩ := (HoldsEventually.and (hZ K₀ n g Φ Z c l s h _ le fin).1 (hT K₀ n g Φ Z c l s h _ le fin).1).and
    ((HoldsEventually.and (integersAway_etale_and_frobeniusLift (Φ.fld z)) (P := fun _ => _) (Q := fun b => Φ.b ∣ b) ⟨_, h.b_dvd.2.1, fun _ _ h => h⟩).and
    (((HoldsEventually.all fun i => e _ (hg _ (.inr ⟨i, rfl⟩))).and (e _ (hg _ (.inl rfl)))).and
      ((e _ (inv_mem hd)).and (ev_poly (fun x hx => e x (le hx)) A₀))))
  obtain ⟨⟨sm, tf⟩, ⟨⟨eo, fo⟩, dv⟩, ⟨hy, ha⟩, hd, M, hM⟩ := k b b0 dvd_rfl
  obtain ⟨⟨A, X, m⟩, ru, -⟩ := hD K₀ n g Φ Z c l s h (IntegersAwayFrom₂ (Φ.fld z) b)
  refine ⟨b + 3, fun q _ j hq => ?_⟩
  have nd : ¬q ∣ b := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero b0) (by omega)
  obtain ⟨σ, hσ, fo⟩ := fo q j nd
  have inj := MvPolynomial.map_injective (σ := Fin n) (algebraMap (IntegersAwayFrom₂ (Φ.fld z) b) ℂ) Subtype.val_injective
  have mo' : M.Monic := monic_of_injective inj (hM ▸ mo.map _)
  refine dsc_at h1 h2 h3 h4 h5 s h ⟨z, hz⟩ m (localisedIntegers_mono le b0 dv) j (by omega) (ru A X m) (sm A X m) (tf A X m q Fact.out nd)
    eo fo hy ha hd mo' fun B => ?_
  rw [← map_dvd_map _ inj mo', hM, ← hA]
  simp only [K.ev_map]

end MumfordTateTateForms.LG.LevelRing
