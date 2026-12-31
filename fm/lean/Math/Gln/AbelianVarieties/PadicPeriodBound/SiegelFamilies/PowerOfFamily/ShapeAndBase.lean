import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.A
open K
variable {K₀ K₁ : IntermediateField ℚ ℂ} {r n g : ℕ} {Φ : Raw K₀ n g} {d : MP (Fin (r * n)) (IntegersAwayFrom₂ K₁ Φ.b)} {c : Fin r → IntegersAwayFrom₂ K₁ Φ.b}

theorem powerParametrization_apply (Z : Lin n g) (τ) : LinearFamilyPower r Z τ = bk fp fp fun a => Z (sl fp a τ) := rfl
theorem blockSlice_coord_familyPower (τ : Fin (r * n) → ℂ) (a) : sl fp a ((pw Φ d c).y τ) = Φ.y (sl fp a τ) := sl_gl fp (fun a => Φ.y (sl fp a τ)) a
theorem sl_sec (τ ξ a) : sl fp a ((pw Φ d c).sec τ ξ) = Φ.sec (sl fp a τ) (sl fp a ξ) := sl_gl fp (fun a => Φ.sec (sl fp a τ) (sl fp a ξ)) a

theorem injective_and_range_powerParametrization {Z : Lin n g} (s : Std Φ Z 0) : Function.Injective (LinearFamilyPower r Z) ∧ ∀ M, M ∈ Set.range (LinearFamilyPower r Z) ↔
    M.IsSymm ∧ ∀ i j, ((fp.symm i).1 : ℕ) ≠ (fp.symm j).1 → M i j = 0 := by
  refine ⟨fun x y q => sl_ext fp fun a => s.rng.1 ?_, fun M => ⟨?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · exact (reindexedBlockDiagonal_submatrix (Ω := fun a => Z (sl fp a x)) a).symm.trans
      ((congrArg (submatrix · _ _) q).trans (reindexedBlockDiagonal_submatrix (Ω := fun a => Z (sl fp a y)) a))
  · rintro ⟨x, rfl⟩
    exact ⟨(reindexedBlockDiagonal_transpose fp fp fun a => Z (sl fp a x)).trans (congrArg (bk fp fp) (funext fun a => ((s.rng.2 _).1 ⟨_, rfl⟩).1)), fun i j q => if_neg fun z => q (congrArg _ z)⟩
  · choose x q using fun a => (s.rng.2 _).2 ⟨h1.submatrix fun i => fp (a, i), fun _ _ z => (z rfl).elim⟩
    refine ⟨gl fp x, matrix_ext_blocks fp fp fun a i b j => ?_⟩
    rw [powerParametrization_apply, blockDiagonalMatrix_apply_equiv]
    split_ifs with z
    · obtain rfl : a = b := z
      simp [q]
    · exact (h2 _ _ (by simpa [Fin.val_inj] using z)).symm

theorem Adm.std (h : Adm Φ d c) (hS : Stk) (hB : BrgRow) {Z : Lin n g} (s : Std Φ Z 0) :
    Std (pw Φ d c) (LinearFamilyPower r Z) fun i => (fp.symm i).1 := by
  set Φ' := pw Φ d c with hΦ
  have hb := h.b0
  have bn : ∀ τ, bd Φ' τ ≠ 0 := fun τ => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hb)) τ.2.2
  have sg : ∀ τ ∈ Φ'.T, ∀ a, Sieg (Z (sl fp a τ)) := fun τ hτ a => (s.sieg _ (hτ.1 a)).1
  have nz : ∀ Ω : Mat ℂ g, Sieg Ω → ∃ β, nul Ω β ≠ 0 := fun Ω q => by simpa only [zero_add, nul] using (hS.facts g).nz Ω q 0
  have ind : ∀ S : Subring (BaseFunction Φ'), (∀ x ∈ IntegersAwayFrom₂ K₁ Φ.b, (fun _ => x) ∈ S) →
      (∀ a (f : RegK Φ K₀), (fun τ : Φ'.T => f.1 ⟨_, τ.2.1 a⟩) ∈ S) → (bd Φ' ∈ S → (bd Φ')⁻¹ ∈ S) → RegK Φ' K₁ ≤ S :=
    fun S h1 h2 h3 => regK_le (Φ := Φ') hb S h1 (fun i => h2 _ ⟨_, y_mem (fp.symm i).2⟩) (by
      convert sum_mem fun a (_ : a ∈ Finset.univ) => mul_mem (h1 _ (c a).2) (h2 a ⟨_, a_mem⟩) using 1
      exact funext fun τ => by rw [Finset.sum_apply]; rfl) h3
  refine ⟨h.fin, rfl, injective_and_range_powerParametrization s, fun τ hτ => ⟨(siegel_blockDiagonal_iff (Ω := fun a => Z (sl fp a τ))).2 (sg τ hτ), ?_⟩, ?_, fun φ hφ => ?_, fun τ hτ τ' t h1 h2 => ?_, fun f τ₀ => ?_⟩
  · choose A q using fun a => (s.sieg _ (hτ.1 a)).2
    refine ⟨bk fp fp A, ?_⟩
    rw [powerParametrization_apply, periodMatrix_blockDiagonal, reindexedBlockDiagonal_mul₃]; exact congrArg (bk fp (ix r g)) (funext q)
  · obtain ⟨β, q⟩ := s.th
    refine ⟨⟨fun i => gl (ix r g) fun a => β (i a), fun x a => β.symm (sl (ix r g) a x), fun i => funext fun a => by simp only [sl_gl, Equiv.symm_apply_apply], fun x => by simp⟩, fun τ hτ => ?_⟩
    choose ν a1 a2 using fun a => q _ (hτ.1 a)
    obtain ⟨κ, k, z⟩ := thetaChar_blockDiagonal_eq_prod hS (sg τ hτ)
    refine ⟨(∏ a, ν a) * κ, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => a1 a) k, fun i x => ?_⟩
    rw [psi_familyPower, mul_assoc, powerParametrization_apply, ← z, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => (a2 a (i a) (sl (ix r g) a x))
      |>.trans (congrArg (ν a * X0 _ · _) (sl_gl (ix r g) (fun a => β (i a)) a).symm)
  · let res : Fin r → RegK Φ K₀ →+* RegK Φ' K₁ := fun a => RingHom.codRestrict (Pi.ringHom fun τ : Φ'.T =>
      (Pi.evalRingHom _ (⟨_, τ.2.1 a⟩ : Φ.T)).comp (RegK Φ K₀).subtype) _ fun f => by
        obtain ⟨u, b, a'⟩ := (hB K₀ n g Φ hb f.1).1 f.2
        obtain ⟨r', b, b'⟩ := h.lift a u b
        exact (hB K₁ _ _ Φ' hb _).2 ⟨r', b, fun τ => (a' _).trans (b' τ τ.2).symm⟩
    choose σ hσ using fun a => s.full (φ.comp (res a)) fun f x ha e => hφ _ x (h.le ha) (funext fun τ => congrFun e _)
    obtain ⟨τ, m, hτ⟩ : ∃ (τ : Fin (r * n) → ℂ) (m : ∀ a, sl fp a τ ∈ Φ.T), ∀ a f, φ (res a f) = f.1 ⟨_, m a⟩ :=
      ⟨gl fp fun a => σ a, fun a => by simp, fun a f => (hσ a f).trans (congrArg _ (Subtype.ext (by simp)))⟩
    let pm : MP (Fin (r * n)) (IntegersAwayFrom₂ K₁ Φ'.b) →+* RegK Φ' K₁ := RingHom.codRestrict (Pi.ringHom fun τ : Φ'.T =>
      (MvPolynomial.aeval (Φ'.y τ)).toRingHom) _ fun P => (hB K₁ _ _ Φ' hb _).2 ⟨_, pol_reg (Φ := Φ') P, fun _ => rfl⟩
    have e1 : φ.comp pm = (MvPolynomial.aeval (Φ'.y τ)).toRingHom := MvPolynomial.ringHom_ext
      (fun a => (hφ _ a (localisedIntegers_le_toSubring a.2) (funext fun _ => MvPolynomial.aeval_C _ _)).trans (MvPolynomial.aeval_C (Φ'.y τ) a).symm)
      fun i => ((congrArg φ (Subtype.ext (funext fun _ => MvPolynomial.aeval_X _ _))).trans (hτ (fp.symm i).1 ⟨_, y_mem (fp.symm i).2⟩)).trans
        (MvPolynomial.aeval_X (R := IntegersAwayFrom₂ K₁ Φ'.b) (Φ'.y τ) i).symm
    have e2 : ((Φ'.b : RegK Φ' K₁) ^ cc Φ' * pm Φ'.d) * ⟨_, inv_mem_regularFunctions⟩ = 1 := Subtype.ext (funext fun z => mul_inv_cancel₀ (bn z))
    have e3 := congrArg φ e2
    rw [map_mul, map_mul, map_pow, map_natCast, map_one, show φ (pm Φ'.d) = MvPolynomial.aeval (Φ'.y τ) Φ'.d from
      RingHom.congr_fun e1 Φ'.d] at e3
    let τ' : Φ'.T := ⟨τ, m, right_ne_zero_of_mul (left_ne_zero_of_mul_eq_one e3)⟩
    refine ⟨τ', fun f => ?_⟩
    obtain ⟨f', a, a'⟩ := ind ((φ.eqLocus ((Pi.evalRingHom _ τ').comp (RegK Φ' K₁).subtype)).map (RegK Φ' K₁).subtype)
      (fun c hc => ⟨pm (MvPolynomial.C ⟨c, hc⟩), RingHom.congr_fun e1 _, funext fun _ => MvPolynomial.aeval_C _ _⟩)
      (fun a f => ⟨res a f, hτ a f, rfl⟩) (fun _ => ⟨⟨_, inv_mem_regularFunctions⟩, eq_inv_of_mul_eq_one_right e3, rfl⟩) f.2
    obtain rfl : f' = f := Subtype.ext a'
    exact a
  · have h3 := (siegel_blockDiagonal_iff (Ω := fun a => Z (sl fp a τ'))).1 h1
    choose β₀ q using fun a => nz _ (h3 a)
    have k : ∀ a, ∃ u : ℂ, nul (Z (sl fp a τ')) = u • nul (Z (sl fp a τ)) := fun a => by
      obtain ⟨u, u1, u2⟩ := thetaNull_blockDiagonal_update hS h3 β₀ a
      obtain ⟨v, -, v2⟩ := thetaNull_blockDiagonal_update hS (sg τ hτ) β₀ a
      refine ⟨u⁻¹ * (t * v), ?_⟩
      rw [mul_smul, mul_smul, ← v2, eq_inv_smul_iff₀ (u1 q), ← u2]
      exact congrArg (· ∘ _) h2
    choose u k using k
    have m := fun a => s.sat _ (hτ.1 a) _ _ (h3 a) (k a)
    have : yp Φ τ' = yp Φ τ := funext fun i => sat_y s (τ := ⟨_, hτ.1 _⟩) (τ' := ⟨_, m _⟩) (k _) ⟨_, y_mem (fp.symm i).2⟩
    exact ⟨m, this ▸ hτ.2⟩
  · choose β₀ q using fun a => nz _ (sg _ τ₀.2 a)
    refine ind (Quo K₁ (fun τ : Φ'.T => nul (LinearFamilyPower r Z τ)) τ₀) (fun c hc => ?_) (fun a u => ?_) ?_ f.2
    · refine ⟨0, MvPolynomial.C ⟨c, localisedIntegers_le_toSubring hc⟩, 1, MvPolynomial.isHomogeneous_C _ _, MvPolynomial.isHomogeneous_one _ _,
        by simp, fun τ => ?_⟩
      rw [map_one, mul_one, MvPolynomial.aeval_C]; rfl
    · obtain ⟨k, F, H, a1, a2, a3, a4⟩ := s.gen u ⟨_, τ₀.2.1 a⟩
      choose v v1 v2 using fun τ : Φ'.T => thetaNull_blockDiagonal_update hS (sg τ τ.2) β₀ a
      have z : ∀ (τ : Φ'.T) (P : MP _ K₀), P.IsHomogeneous k → MvPolynomial.aeval (nul (LinearFamilyPower r Z τ)) (MvPolynomial.rename
          (fun β => gl (ix r g) (Function.update β₀ a β)) (MvPolynomial.map (IntermediateField.inclusion h.le).toRingHom P)) =
          v τ ^ k * MvPolynomial.aeval (nul (Z (sl fp a τ.1))) P := fun τ P hP => by
        rw [MvPolynomial.aeval_rename, ← aeval_smul hP, ← v2, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
      exact ⟨k, _, _, (a1.map _).rename_isHomogeneous, (a2.map _).rename_isHomogeneous,
        (z _ H a2).symm ▸ mul_ne_zero (pow_ne_zero _ (v1 _ q)) a3, fun τ => by
          rw [z _ _ a1, z _ _ a2, ← a4 ⟨_, τ.2.1 a⟩]; ring⟩
    · rintro ⟨k, F, H, a1, a2, a3, a4⟩
      exact ⟨k, H, F, a2, a1, a4 τ₀ ▸ mul_ne_zero (bn τ₀) a3, fun τ => by
        rw [← a4, Pi.inv_apply, inv_mul_cancel_left₀ (bn τ)]⟩

theorem Adm.pre (h : Adm Φ d c) (H : Pre Φ) : Pre (pw Φ d c) := by
  have o : IsOpen {τ : Fin (r * n) → ℂ | ∀ a, sl fp a τ ∈ Φ.T} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun a => H.dom.1.preimage (slL fp a).continuous
  have k : IsPreconnected {τ : Fin (r * n) → ℂ | ∀ a, sl fp a τ ∈ Φ.T} := by
    convert (isPreconnected_univ_pi fun _ : Fin r => H.dom.2.1.isPreconnected).image (gl fp)
      (Continuous.continuousOn (by unfold gl; fun_prop)) using 1
    exact Set.ext fun τ => ⟨fun q => ⟨_, fun a _ => q a, gl_sl fp τ⟩, fun ⟨x, q, z⟩ a => by simpa [← z] using q a trivial⟩
  have y : AnalyticOnNhd ℂ (yp Φ) {τ : Fin (r * n) → ℂ | ∀ a, sl fp a τ ∈ Φ.T} := fun τ q => analyticAt_pi_iff.2 fun i =>
    analyticAt_pi_iff.1 ((H.chart.1 _ (q (fp.symm i).1)).comp (analyticAt_blockSlice fp _ τ)) (fp.symm i).2
  refine ⟨h.b0, ⟨open_ne' o (analyticOnNhd_mvPolynomial_aeval y d), ⟨h.ne, conn o k (analyticOnNhd_mvPolynomial_aeval y d)⟩, fun τ q => ⟨q.2, ?_⟩⟩,
    ⟨y.mono fun _ q => q.1, fun τ q => ⟨analyticAt_pi_iff.2 fun i => ?_, sl_ext fp fun a => (sl_sec τ 0 a).trans (H.chart.2 _ (q.1 a)).2.1, ?_⟩⟩,
    ⟨fun τ q => ?_, fun i j τ q => ?_, fun i x q => ?_⟩, h.et⟩
  · rw [period_familyPower, AH.Leg, symplecticMatrix_eq_blockDiagonal, reindexedBlockDiagonal_smul, reindexedBlockDiagonal_transpose, reindexedBlockDiagonal_mul₃, reindexedBlockDiagonal_mul₃, reindexedBlockDiagonal_smul]
    exact congrArg _ (funext fun a => (H.dom.2.2 _ (q.1 a)).2)
  · exact analyticAt_pi_iff.1 ((H.chart.2 _ (q.1 (fp.symm i).1)).1.comp_of_eq (analyticAt_blockSlice fp _ 0) rfl) (fp.symm i).2
  · refine (Filter.eventually_all.2 fun a => (analyticAt_blockSlice fp a 0).continuousAt.eventually (H.chart.2 _ (q.1 a)).2.2).mono
      fun ξ z => sl_ext fp fun a => ?_
    rw [blockSlice_coord_familyPower, sl_sec, z a, ← blockSlice_coord_familyPower (d := d) (c := c)]; rfl
  · change AnalyticAt ℂ (fun τ => ∑ a, c a * Φ.a (sl fp a τ)) τ
    exact Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul ((H.an.1 _ (q.1 a)).comp (analyticAt_blockSlice fp a τ))
  · simp only [period_familyPower, bk, of_apply]
    split_ifs
    exacts [(H.an.2.1 _ _ _ (q.1 _)).comp (analyticAt_blockSlice fp _ τ), analyticAt_const]
  · change AnalyticAt ℂ (fun x : (Fin _ → ℂ) × (Fin _ → ℂ) => ∏ a, Φ.θ (i a) (sl fp a x.1) (sl fp a x.2)) x
    exact Finset.analyticAt_fun_prod _ fun a _ => (H.an.2.2 (i a) (sl fp a x.1, sl fp a x.2) ⟨q.1.1 a, trivial⟩).comp_of_eq
      (((analyticAt_blockSlice fp a _).comp analyticAt_fst).prod ((analyticAt_blockSlice fp a _).comp analyticAt_snd)) rfl

end MumfordTateTateForms.LG.LevelRing.A
