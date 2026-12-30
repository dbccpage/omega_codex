import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SquareIntegrableGeneric
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.GenericSupport
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals Polynomial LocalHarmonicAnalysis.GelfandKazhdan
section
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
theorem eig {B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ} (h0 : B ≠ 0) (T' : Module.End ℂ V') (T : Module.End ℂ V)
    (sT : Function.Surjective T) {θ : ℂ} (t0 : θ ≠ 0) (hT : ∀ y y', B (T' y) (T y') = θ * B y y') (k : ℕ) :
    ∀ p : ℂ[X], p.Monic → p.natDegree = k → (∀ w, B (aeval T' p w) = 0) → ∃ x x', x * x' = θ ∧
      (∃ w, B w ≠ 0 ∧ ∀ y, B w (T y) = x * B w y) ∧
      ∃ l : V' →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ w, B w = 0 → l w = 0) ∧ ∀ w, l (T' w) = x' * l w := by
  induction k with
  | zero =>
    intro p m d h
    rw [m.natDegree_eq_zero.1 d] at h
    exact (h0 (LinearMap.ext fun w => by simpa using h w)).elim
  | succ k ih =>
    intro p m d h
    obtain ⟨x, hx⟩ := Complex.exists_root (f := p) (natDegree_pos_iff_degree_pos.1 (by omega))
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 hx
    have mq : q.Monic := (monic_X_sub_C x).of_mul_monic_left m
    by_cases c : ∀ w, B (aeval T' q w) = 0
    · exact ih q mq (by rw [(monic_X_sub_C x).natDegree_mul mq, natDegree_X_sub_C] at d; omega) c
    push Not at c
    obtain ⟨w, c⟩ := c
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 c
    have e : ∀ w y, B (T' (aeval T' q w)) y = x * B (aeval T' q w) y := fun w y => by
      simpa [sub_eq_zero] using LinearMap.congr_fun (h w) y
    have x0 : x ≠ 0 := fun z => hy (by simpa [e, z, t0] using hT (aeval T' q w) y)
    refine ⟨θ / x, x, div_mul_cancel₀ _ x0, ⟨_, c, fun y => ?_⟩, B.flip y ∘ₗ aeval T' q, fun z => hy (LinearMap.congr_fun z w),
      fun w hw => ?_, fun w => ?_⟩
    · have := hT (aeval T' q w) y
      rw [e] at this; field_simp; linear_combination this
    · have : ∀ j : ℕ, B ((T' ^ j) w) = 0 := fun j => by
        induction j with
        | zero => simpa using hw
        | succ j ih => exact LinearMap.ext fun y => by obtain ⟨y, rfl⟩ := sT y; simp [pow_succ', hT, ih]
      simp [aeval_eq_sum_range, this]
    · have : aeval T' q * T' = T' * aeval T' q := by
        have := congrArg (aeval T') (mul_comm q X); simpa using this
      exact (congrArg (B · y) (LinearMap.congr_fun this w)).trans (e w y)
end
variable {F : Type} [Field F] [NumberField F] {m : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {π : Representation ℂ (GL (Fin m) (Fv F v)) V} {π' : Representation ℂ (GL (Fin m) (Fv F v)) V'}
  {B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ}
theorem poly (hs : Smooth π) (hi : Irred π) (μ : Fin m → ℤ) : ∃ p : ℂ[X], p.Monic ∧ ∀ y,
    aeval (π ((Jac.glD v _).t μ)) p y ∈ LB.cv π ((Jac.glD v _).U μ) := by
  classical
  set D := Jac.glD v (Fin m)
  obtain ⟨k, k0, hk⟩ := (D.levi μ trivial).fg_level (D.jac_smooth hs) (D.jac_fg (μ := μ) trivial hs (Jac.irr_fg hi))
  have := ((D.levi μ trivial).adm_iff.1 (D.jac_adm (μ := μ) (D.irr_adm hs hi) trivial)).2 k k0
  let t : D.L μ := ⟨D.t μ, D.t_L trivial μ⟩
  have c : ∀ g : D.L μ, D.jac π μ t * D.jac π μ g = D.jac π μ g * D.jac π μ t := fun g => by
    rw [← map_mul, ← map_mul]; congr 1; exact Subtype.ext (D.t_comm trivial g.2)
  have st : ∀ y ∈ LB.fx (D.jac π μ) ((D.levi μ trivial).J k), D.jac π μ t y ∈ LB.fx (D.jac π μ) ((D.levi μ trivial).J k) :=
    fun y hy j hj => by rw [← Module.End.mul_apply, ← c, Module.End.mul_apply, hy j hj]
  let p := ((D.jac π μ t).restrict st).charpoly
  have z : ∀ y, aeval (D.jac π μ t) p y = 0 := fun y => by
    refine Jac.gen_le' (A := LinearMap.ker (aeval (D.jac π μ t) p)) (fun g y hy => ?_) (hk.ge (Submodule.mem_top (x := y)))
    have c2 : Commute (aeval (D.jac π μ t) p) (D.jac π μ g) := by
      rw [aeval_eq_sum_range]; exact Commute.sum_left _ _ _ fun j _ => (Commute.pow_left (c g) j).smul_left _
    have := congrArg Subtype.val (LinearMap.congr_fun ((D.jac π μ t).restrict st).aeval_self_charpoly ⟨y, hy⟩)
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, c2.eq, Module.End.mul_apply,
      show aeval (D.jac π μ t) p y = 0 from by simpa [aeval_eq_sum_range, Module.End.pow_restrict _ st] using this, map_zero]
  refine ⟨p, LinearMap.charpoly_monic _, fun y => (Submodule.Quotient.mk_eq_zero _).1 (Eq.trans ?_ (z (Submodule.Quotient.mk y)))⟩
  have : ∀ j : ℕ, ((D.jac π μ t) ^ j) (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((π (D.t μ) ^ j) y) := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; rfl
  simp only [aeval_eq_sum_range, LinearMap.sum_apply, LinearMap.smul_apply, this]
  exact (map_sum (Submodule.mkQ _) _ _)
def Ex (π : Representation ℂ (GL (Fin m) (Fv F v)) V) (c : Fin m) (x : ℂ) : Prop := ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧
  (∀ u ∈ unipotentRadicalGL (om m c) (Fv F v), ∀ y, l (π u y) = l y) ∧ ∀ y, l (π (tμ m v (om m c)) y) = x * l y
structure DualPairStructure (ψ : AddChar (Fv F v) Circle) (π' : Representation ℂ (GL (Fin m) (Fv F v)) V')
    (π : Representation ℂ (GL (Fin m) (Fv F v)) V) (r : ℕ) (B : V' →ₗ[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  ne : B ≠ 0
  inv : ∀ g, IsIdentityOutsideCorner r g → ∀ y y', B (π' g y) (π g y') = (‖g.val.det‖ ^ (m - r) : ℝ) * B y y'
  eq : ∀ h, IsUnipotentTrivialOnFirstColumns r h → ∀ w y, B w (π h y) = ψ (supA h.val) * B w y
  eq' : ∀ h, IsUnipotentTrivialOnFirstColumns r h → ∀ w y, B (π' h w) y = (ψ (supA h.val) : ℂ)⁻¹ * B w y
def HasLinkedExponents (π' : Representation ℂ (GL (Fin m) (Fv F v)) V') (π : Representation ℂ (GL (Fin m) (Fv F v)) V) : Prop :=
  ∃ (c : Fin m) (x x' : ℂ), 1 ≤ (c : ℕ) ∧ x * x' = (((qv v)⁻¹ ^ (c : ℕ)) ^ (m - (c + 1)) : ℝ) ∧ Ex π c x ∧ Ex π' c x'
theorem DualPairStructure.step (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs' : Smooth π') (hi' : Irred π') (hs : Smooth π) {c : Fin m}
    (c1 : 1 ≤ (c : ℕ)) (H : DualPairStructure ψ π' π (c + 1) B) : HasLinkedExponents π' π ∨ ∃ B', DualPairStructure ψ π' π c B' := by
  have mq : ∀ g : GL (Fin m) (Fv F v), MM c g → IsIdentityOutsideCorner (c + 1) g := fun g h a b k => h a b (by omega)
  have S : InvariantBilinearPairData ψ π' π B (xc c) := ⟨hc, h1, hs', hs, continuous_columnUnipotent₃ c, fun u w => Units.ext (one_add_vecMulVec_extendByZero_mul c u w).symm, fun u y y' => by
    rw [H.inv _ (fun a b k => ?_), (uniT_xc c u).det]; · simp
    rw [columnUnipotent_val]; split_ifs with e
    · rw [xt_eq_zero_of_le (show (c : ℕ) ≤ a by subst e; omega), add_zero]
    · simp⟩
  let i : Fin c := ⟨c - 1, by omega⟩
  have hi : (i : ℕ) + 1 = c := by simp only [i]; omega
  have T : IsLocallyTransitiveAt π' π B (xc c) (Pi.single i 1) := fun s hs => by
    obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL hs
    filter_upwards [normClosedBall_mem_nhds (pow_pos (inv_residueCard_pos₂ v) (M + 1))] with l hl
    obtain ⟨k, hk, e⟩ := Cong.exists_gl (v := v) (Nat.succ_pos M)
      (g := 1 + vecMulVec (Pi.single (Fin.castLE c.2.le i) 1) (xt c l)) fun a b => by
        rw [add_sub_cancel_left, vecMulVec_apply, norm_mul, xt, Pi.single_apply]
        have := (pow_pos (inv_residueCard_pos₂ v) (M + 1)).le
        split_ifs <;> simp only [norm_one, norm_zero, one_mul, zero_mul, mul_zero, this]
        exact (norm_le_pi_norm l _).trans hl
    have mk : MM c k := fun a b z => by
      rw [e, Matrix.add_apply, vecMulVec_apply]
      rcases z with z | z
      · rw [Pi.single_eq_of_ne (by rintro rfl; simp at z; omega)]; simp
      · rw [xt_eq_zero_of_le z]; simp
    obtain ⟨a, a1, a2, a3⟩ := mk.res
    have n1 := norm_det_K (principalCongruenceSubgroupGL_le₄ _ hk)
    have ea : a.val = 1 + vecMulVec l (Pi.single i 1) := Matrix.ext fun x y => by
      simp [a1, e, vecMulVec_apply, xt, one_apply, Pi.single_apply, eq_comm, mul_comm]
    exact ⟨k, hM k (principalCongruenceSubgroupGL_anti M.le_succ hk), a, ⟨a3, fun y y' => by simp [H.inv k (mq k mk), n1]⟩, a2 ▸ n1,
      by rw [ea, add_mulVec, vecMulVec_mulVec, one_mulVec]; simp, fun u => by simp [ea, vecMul_add, vecMul_vecMulVec]⟩
  obtain ⟨B', D⟩ := S.der T
  by_cases h0 : B' = 0
  · left
    have tr := S.der_zero D T h0 fun η hη => by
      obtain ⟨a, ha⟩ := exists_row i hη
      obtain ⟨g, mg, e⟩ := MM.ext c a
      obtain ⟨a', a1, -, a3⟩ := mg.res
      obtain rfl : a' = a := Units.ext (Matrix.ext fun x y => (a1 x y).trans (e x y).symm)
      exact ⟨g, a', _, pow_ne_zero _ (norm_ne_zero_iff.2 g.det_ne_zero), ⟨a3, H.inv g (mq g mg)⟩, ha⟩
    obtain ⟨p, p1, p3⟩ := poly hs' hi' (om m c)
    rw [show (Jac.glD v _).t (om m c) = tμ m v (om m c) from ((Jac.glD v _).φ_t (μ := om m c) trivial).trans (Units.ext rfl)] at p3
    have mt : MM c (tμ m v (om m c)) := fun a b z => by
      by_cases e : a = b
      · subst e; simp [tμ, diagonalGL_val, show om m c a = 0 from if_neg (by omega)]
      · simp [tμ, diagonalGL_val, e]
    have ku : ∀ u ∈ unipotentRadicalGL (om m c) (Fv F v), ∀ w y, B w (π u y) = B w y ∧ B (π' u w) y = B w y := fun u hu w y => by
      rw [mem_unipotentRadicalGL] at hu
      obtain ⟨z, h', a1, a2, a3⟩ := IsUnipotentTrivialOnFirstColumns.dec (c := c) (h := u) ⟨fun a b l => hu a b (by
        have : (b : ℕ) ≤ a := l
        simp only [om]; split_ifs <;> omega), fun a b l => hu a b (by simp only [om]; split_ifs <;> omega)⟩
      have : supA h'.val = 0 := by
        rw [superdiagonalSum_fin]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ite_eq_right_iff.2 fun e => ?_
        have ne : a ≠ b := by rintro rfl; omega
        rcases lt_or_ge (a : ℕ) c with l | l
        · rw [a1.2 a b (by omega), one_apply_ne ne]
        · rw [a3 a b l, hu a b (by simp only [om]; split_ifs <;> omega), one_apply_ne ne]
      simp [a2, tr, H.eq h' a1, H.eq' h' a1, this, S.adj]
    have s : ∑ a, om m c a = c := by
      simp only [om, Finset.sum_boole]
      rw [show Finset.univ.filter (fun a : Fin m => (a : ℕ) < c) = Finset.Iio c from by ext; simp, Fin.card_Iio]
    obtain ⟨x, x', e, ⟨w, w0, hw⟩, l, l0, l1, l2⟩ := eig H.ne _ _ (fun y => ⟨_, Jac.pi_inv' _ y⟩)
      (by exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 (tμ m v (om m c)).det_ne_zero)) (H.inv _ (mq _ mt)) _ p p1 rfl
      fun w => LB.coinvariantsKer_le₂ (S := LinearMap.ker B) (fun u hu w => LinearMap.ext fun y => by
        simp [(ku u hu w y).2]) (p3 w)
    rw [norm_det_tμ, s, _root_.zpow_neg, zpow_natCast, ← inv_pow] at e
    exact ⟨c, x, x', c1, e, ⟨_, w0, fun u hu y => (ku u hu w y).1, hw⟩, l, l0, fun u hu w => by
      rw [← sub_eq_zero, ← map_sub]; exact l1 _ (LinearMap.ext fun y => by simp [(ku u hu w y).2]), l2⟩
  refine .inr ⟨B', h0, fun g hg y y' => ?_, fun h hh w y => ?_, fun h hh w y => ?_⟩
  · have mg : MM c g := fun a b k => hg a b (by omega)
    obtain ⟨a, a1, a2, a3⟩ := mg.res
    rw [S.der_conj D ⟨a3, H.inv g (mq g mg)⟩ (funext fun j => by
      simp [a1, hg _ _ (.inl (show (c : ℕ) ≤ (Fin.castLE c.2.le i : Fin m) + 1 from hi.ge)), one_apply, Pi.single_apply,
        eq_comm]), a2, ← pow_succ, show m - (c + 1) + 1 = m - c by have := c.2; omega]
  · obtain ⟨u, h', a1, rfl, -⟩ := IsUnipotentTrivialOnFirstColumns.dec hh
    rw [map_mul, Module.End.mul_apply, S.der_tr D, S.der_eq D (H.eq h' a1), superdiagonalSum_mul (uniT_xc c u) a1.1, supA_xc_eq_dotProduct i hi,
      AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
  · obtain ⟨u, h', a1, rfl, -⟩ := IsUnipotentTrivialOnFirstColumns.dec hh
    have := S.der_conj D (g := xc c u) (a := 1) (θ := 1) ⟨fun w => by simp [← S.xa, add_comm], by simp [S.inv]⟩ (one_mulVec _)
      (π' h' w) y
    rw [S.der_tr D, S.der_eq' D (H.eq' h' a1)] at this
    rw [map_mul, Module.End.mul_apply, superdiagonalSum_mul (uniT_xc c u) a1.1, supA_xc_eq_dotProduct i hi,
      AddChar.map_add_eq_mul, Circle.coe_mul, mul_inv, mul_assoc, eq_inv_mul_iff_mul_eq₀ (Circle.coe_ne_zero _), this]
    simp
theorem generic (hc : Continuous ψ) (h1 : ψ ≠ 1) (hs' : Smooth π') (hi' : Irred π') (hs : Smooth π) (h0 : B ≠ 0)
    (inv : ∀ g y y', B (π' g y) (π g y') = B y y') :
    HasLinkedExponents π' π ∨ ∃ l ≠ 0, IsEquivariantFunctional π (UpperUnipotentGroup m v) (fun g => ψ (supA g.val)) l := by
  refine or_iff_not_imp_left.2 fun ng => ?_
  have : ∀ k, k ≤ m - 1 → ∃ B, DualPairStructure ψ π' π (m - k) B := fun k => by
    induction k with
    | zero => exact fun _ => ⟨B, h0, fun g _ y y' => by simp [inv], fun h hh w y => by
        rw [show h = 1 from Units.ext (Matrix.ext fun a b => hh.2 a b b.2)]; simp, fun h hh w y => by
        rw [show h = 1 from Units.ext (Matrix.ext fun a b => hh.2 a b b.2)]; simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨B, H⟩ := ih (by omega)
      exact (DualPairStructure.step hc h1 hs' hi' hs (c := ⟨m - (k + 1), by omega⟩) (by simp; omega)
        (by rwa [show m - k = m - (k + 1) + 1 by omega] at H)).resolve_left ng
  obtain ⟨B, H⟩ := this _ le_rfl
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 H.ne
  exact ⟨B w, hw, fun u hu y => H.eq u ⟨hu, fun a b l => hu a b (by show (b : ℕ) ≤ a; omega)⟩ w y⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
