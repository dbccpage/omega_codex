import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.WeakContinuity

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem mvPowerSeries_ringHom_ext_one_add_X {σ R T : Type} [CommRing R] [TopologicalSpace R] [CommRing T] [TopologicalSpace T] [T2Space T] {a b : MvPowerSeries σ R →+* T}
    (ha : Continuous a) (hb : Continuous b) (c : ∀ x, a (C x) = b (C x)) (h : ∀ i, a (1 + X i) = b (1 + X i)) : a = b := by
  refine DFunLike.coe_injective ((WithPiTopology.denseRange_toMvPowerSeries (σ := σ) (R := R)).equalizer ha hb ?_)
  have : a.comp MvPolynomial.coeToMvPowerSeries.ringHom = b.comp MvPolynomial.coeToMvPowerSeries.ringHom :=
    MvPolynomial.ringHom_ext (fun r => by simpa using c r) fun i => by simpa using h i
  exact funext fun x => RingHom.congr_fun this x
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {o : Subring (PadicAlgCl p)}
theorem hom_ext_of_ker_of_forall_single {T : Type} [Monoid T] [TopologicalSpace T] [T2Space T] {f g : L.O →* T} (hf : Continuous f) (hg : Continuous g)
    (k : ∀ x, L.l x = 1 → f x = g x) (h : ∀ x i, L.l x = ofAdd (Pi.single i 1) → f x = g x) : f = g := by
  let H := (f.eqLocus g).map L.l.toMonoidHom
  have cl : IsClosed (H : Set (Multiplicative (Fin L.d → ℤ_[p]))) := ((isClosed_eq hf hg).isCompact.image L.l.continuous).isClosed
  have s : ∀ i t, ofAdd (Pi.single i t) ∈ H := fun i t => by
    refine PadicInt.denseRange_intCast.induction_on t (cl.preimage (continuous_ofAdd.comp (continuous_single i))) fun n => ?_
    obtain ⟨x, e⟩ := L.onto (ofAdd (Pi.single i 1))
    have := H.zpow_mem ⟨x, h x i e, e⟩ n
    rwa [← ofAdd_zsmul, ← Pi.single_smul, zsmul_one] at this
  ext x
  obtain ⟨y, m, e⟩ : L.l x ∈ H := by
    rw [← ofAdd_toAdd (L.l x), ← Finset.univ_sum_single (toAdd (L.l x)), ofAdd_sum]
    exact prod_mem fun i _ => s i _
  have := mul_mem m (show y⁻¹ * x ∈ f.eqLocus g from k _ (by rw [map_mul, map_inv, ← e]; exact inv_mul_cancel _))
  rwa [mul_inv_cancel_left] at this
variable (Φ : UniversalCharacter₂ L o)
theorem continuous_gamma (x : E) : Continuous (Φ.γ x) := Φ.ct.2.comp (.prodMk_right x)
theorem gamma_C (x : E) (c : o) : Φ.γ x (C c) = C c := (Φ.γ x).commutes c
theorem exists_eq_single_theta_eq_one_add_X (i : Fin L.d) : ∃ y, L.l y = ofAdd (Pi.single i 1) ∧ Φ.θ y = 1 + X i := (L.onto _).imp fun y e => ⟨e, (Φ.val y).2 i e⟩
theorem constantCoeff_theta (y : L.O) : constantCoeff (Φ.θ y) = 1 :=
  DFunLike.congr_fun (hom_ext_of_ker_of_forall_single (f := constantCoeff.toMonoidHom.comp Φ.θ) (g := 1) ((WithPiTopology.continuous_constantCoeff _).comp Φ.ct.1) continuous_const
    (fun x e => by simp [(Φ.val x).1 e]) fun x i e => by simp [(Φ.val x).2 i e]) y
def powerSeriesPointStabilizer (a : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p) : Subgroup E where
  carrier := {x | a ∘ Φ.γ x = a}
  one_mem' := funext fun f => by simp
  mul_mem' := fun {x y} u v => funext fun f => by
    have := (congrFun u (Φ.γ y f)).trans (congrFun v f)
    simpa using this
  inv_mem' := fun {x} u => funext fun f => by simpa using (congrFun u (Φ.γ x⁻¹ f)).symm
theorem powerSeriesPointStabilizer_mem_nhds_one {a : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p} (h : IsTorsionPointEvaluation a) : (powerSeriesPointStabilizer Φ a : Set E) ∈ nhds 1 := by
  obtain ⟨c, -, n, e⟩ := h
  have pw : ∀ y, a (Φ.θ y) ^ p ^ n = 1 := DFunLike.congr_fun (hom_ext_of_ker_of_forall_single (f := (powMonoidHom (p ^ n)).comp (a.toMonoidHom.comp Φ.θ)) (g := 1)
    ((c.comp Φ.ct.1).pow _) continuous_const (fun x h => by simp [(Φ.val x).1 h]) fun x i h => by simpa [(Φ.val x).2 i h] using e i)
  have : ∀ᶠ x in nhds 1, ∀ i, a (Φ.γ x (1 + X i)) = a (1 + X i) := eventually_all.2 fun i => by
    have fi : ({t : PadicAlgCl p | t ^ p ^ n = 1} \ {a (1 + X i)}).Finite := ((Polynomial.nthRoots (p ^ n) (1 : PadicAlgCl p)).finite_toSet.subset fun t m =>
      (Polynomial.mem_nthRoots (pow_pos (Fact.out : p.Prime).pos n)).2 m).sdiff
    have ct : Continuous fun x => a (Φ.γ x (1 + X i)) := c.comp (Φ.ct.2.comp (.prodMk_left _))
    filter_upwards [ct.continuousAt.eventually (fi.isClosed.isOpen_compl.mem_nhds (x := a (Φ.γ 1 (1 + X i))) (by simp))] with x m
    obtain ⟨y, -, u⟩ := exists_eq_single_theta_eq_one_add_X Φ i
    by_contra z
    exact m ⟨by rw [← u, Φ.eqv]; exact pw _, z⟩
  filter_upwards [this] with x m
  exact congrArg DFunLike.coe (mvPowerSeries_ringHom_ext_one_add_X (a := a.comp (Φ.γ x : _ →+* _)) (c.comp (continuous_gamma Φ x)) c (fun t => congrArg a (gamma_C Φ x t)) m)
theorem gamma_inner_eq_self (y : L.O) (f) : Φ.γ (L.j y) f = f := by
  refine RingHom.congr_fun (mvPowerSeries_ringHom_ext_one_add_X (a := (Φ.γ (L.j y) : _ →+* _)) (b := .id _) (continuous_gamma Φ _) continuous_id (gamma_C Φ _) fun i => ?_) f
  obtain ⟨z, -, u⟩ := exists_eq_single_theta_eq_one_add_X Φ i
  have : L.κ (L.j y) z = y * z * y⁻¹ := L.inj (by simp [L.act])
  change Φ.γ _ _ = 1 + X i
  rw [← u, Φ.eqv, this, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
theorem norm_sq_eq_of_isRoot_charpoly_linear_part (P : L.P1 1) {x q α} (m : (x, q) ∈ W.Ph) (h : (Matrix.of fun i k => (coeff (.single k 1) (Φ.γ x (X i))).1).charpoly.IsRoot α)
    (ck : Continuous (L.κ x)) : ‖W.ι α‖ ^ 2 = q := by
  classical
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at h
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  let z : L.O → PadicAlgCl p := fun y => ∑ k, (coeff (.single k 1) (Φ.θ y)).1 * v k
  have cz : Continuous z := continuous_finsetSum _ fun k _ => (continuous_subtype_val.comp ((WithPiTopology.continuous_coeff _ _).comp Φ.ct.1)).mul continuous_const
  have mz : ∀ s t, z (s * t) = z s + z t := fun s t => by
    simp only [z, map_mul, ← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [coeff_mul, Finsupp.antidiagonal_single, Finset.Nat.antidiagonal_succ, constantCoeff_theta, add_comm]
  have z1 : ∀ y, Φ.θ y = 1 → z y = 0 := fun y e => by simp [z, e, coeff_one]
  have zx : ∀ y i, Φ.θ y = 1 + X i → z y = v i := fun y i e => by simp [z, e, coeff_one, coeff_X, Finsupp.single_left_inj, apply_ite]
  have := hom_ext_of_ker_of_forall_single (f := MonoidHom.mk' (fun y => ofAdd (z (L.κ x y))) fun s t => by simp [mz]) (g := MonoidHom.mk' (fun y => ofAdd (α * z y)) fun s t => by simp [mz, mul_add])
    (continuous_ofAdd.comp (cz.comp ck)) (continuous_ofAdd.comp (cz.const_mul _))
    (fun y e => by simp [z1 y ((Φ.val y).1 e), z1 (L.κ x y) (by rw [← Φ.eqv, (Φ.val y).1 e, map_one])]) fun y i e => by
      have := congrFun hv i
      rw [Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
      simp only [MonoidHom.mk'_apply, zx y i ((Φ.val y).2 i e)]
      simpa [-ofAdd_sum, z, ← Φ.eqv, (Φ.val y).2 i e, coeff_one, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct, Matrix.diagonal_apply] using this.symm
  refine P x q z α m rfl ⟨cz, by simpa using mz⟩ (fun b => v0 (funext fun i => ?_)) ?_
  · obtain ⟨y, -, u⟩ := exists_eq_single_theta_eq_one_add_X Φ i
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 b
    simpa [zx y i u] using (congrFun e y).symm
  · rw [show z ∘ L.κ x - α • z = 0 from funext fun y => sub_eq_zero.2 (ofAdd.injective (DFunLike.congr_fun this y))]
    exact zero_mem _
theorem apply_ne_zero_of_multiplier_isOfFinOrder (r0 : R0) (ev : SubstitutionsAndPoints) (sy : LeadingForms) (fe : (Continuous fun z : _ × L.O => L.κ z.1 z.2) ∧ ∀ o, IsIntegersOfFiniteExtension o → Nonempty (UniversalCharacter₂ L o)) (P : L.P1 1) {x q} (m : (x, q) ∈ W.Ph) (q1 : 1 < q)
    {a a₀ : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p} (h : IsTorsionPointEvaluation a) (h₀ : IsTorsionPointEvaluation a₀) {f u} (f0 : a₀ f ≠ 0) (fx : a ∘ Φ.γ x = a) (e : Φ.γ x f = u * f) (fo : IsOfFinOrder (a u)) :
    a f ≠ 0 := fun af => by
  classical
  have pp := (Fact.out : p.Prime).ne_zero
  obtain ⟨ca, aC, n, an⟩ := h
  obtain ⟨ca₀, aC₀, n₀, an₀⟩ := h₀
  have lt : ∀ i, ‖a (X i)‖ < 1 := fun i => tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (by
    simpa [Function.comp_def] using (ca.tendsto 0).comp (WithPiTopology.isTopologicallyNilpotent_of_constantCoeff_zero (constantCoeff_X i)))
  obtain ⟨o', le, oi, k, hk⟩ := (r0.2 p o 0 Φ.oi).2.2.2.2 (Finset.univ.image fun i => a (X i))
  let ζ : Fin L.d → o' := fun i => ⟨a (X i), (hk _ (by simp)).2 (lt i).le⟩
  obtain ⟨Ψ⟩ := fe.2 o' oi
  obtain ⟨b, ⟨cb, bC, bX⟩, -⟩ := (ev p o L.d Φ.oi).1 o' le _ (fun i => C (1 + ζ i) * (1 + X i) - 1) oi fun i => by simpa [ζ] using lt i
  have b1 : ∀ i, b (1 + X i) = C (1 + ζ i) * (1 + X i) := fun i => by rw [map_add, map_one, bX]; ring
  have c0 := WithPiTopology.continuous_constantCoeff (σ := Fin L.d) o'
  have ab : ∀ g, (constantCoeff (b g)).1 = a g := RingHom.congr_fun (mvPowerSeries_ringHom_ext_one_add_X (a := o'.subtype.comp (constantCoeff.comp b)) (continuous_subtype_val.comp (c0.comp cb)) ca
    (fun t => by simp [bC, aC]) fun i => by simp [-map_add, b1, ζ]; simp)
  have nz : ∀ i, a (1 + X i) ≠ 0 := fun i z => by simpa [z, pp] using an i
  obtain ⟨c, ⟨⟨cc, cC, -⟩, cX⟩, -⟩ := (ev p o' L.d oi).2.1 (fun i => a₀ (1 + X i) / a (1 + X i)) (n + n₀) fun i => by
    rw [div_pow, pow_add, pow_mul (a _), an, pow_mul' (a₀ _), an₀]; simp
  have bf : b f ≠ 0 := fun z => f0 (by
    rw [← mvPowerSeries_ringHom_ext_one_add_X (a := c.comp b) (cc.comp cb) ca₀ (fun t => by simp [bC, cC, aC₀]) fun i => by
      rw [RingHom.comp_apply, b1, map_mul, cC, cX]; exact (congrArg (· * _) (by simp [ζ])).trans (mul_div_cancel₀ _ (nz i)), RingHom.comp_apply, z, map_zero])
  have bt : ∀ y, b (Φ.θ y) = C (constantCoeff (b (Φ.θ y))) * Ψ.θ y := DFunLike.congr_fun (hom_ext_of_ker_of_forall_single (f := b.toMonoidHom.comp Φ.θ)
    (g := (C.comp (constantCoeff.comp b)).toMonoidHom.comp Φ.θ * Ψ.θ) (cb.comp Φ.ct.1) ((WithPiTopology.continuous_C.comp (c0.comp (cb.comp Φ.ct.1))).mul Ψ.ct.1)
    (fun y e => by simp [(Φ.val y).1 e, (Ψ.val y).1 e]) fun y i e => by simp [-map_add, (Φ.val y).2 i e, (Ψ.val y).2 i e, b1]; simp)
  have cm : ∀ g, Ψ.γ x (b g) = b (Φ.γ x g) := RingHom.congr_fun (mvPowerSeries_ringHom_ext_one_add_X (a := (Ψ.γ x : _ →+* _).comp b) (b := b.comp (Φ.γ x).toRingEquiv.toRingHom) ((continuous_gamma Ψ x).comp cb) (cb.comp (continuous_gamma Φ x))
    (fun t => by simp [gamma_C, bC]) fun i => by
      obtain ⟨y, -, u⟩ := exists_eq_single_theta_eq_one_add_X Φ i
      change Ψ.γ x (b _) = b (Φ.γ x _)
      rw [← u, Φ.eqv, bt, bt (L.κ x y), map_mul, gamma_C, Ψ.eqv]
      congr 2
      exact Subtype.ext (by rw [ab, ab, ← Φ.eqv]; exact (congrFun fx _).symm))
  obtain ⟨s, s0, sp, sr⟩ := sy p o' L.d oi (Ψ.γ x : _ →ₐ[o'] _) (b f) (b u) (continuous_gamma Ψ x) (fun i => by
    obtain ⟨y, -, u⟩ := exists_eq_single_theta_eq_one_add_X Ψ i
    have := constantCoeff_theta Ψ (L.κ x y)
    rw [← Ψ.eqv, u] at this
    simpa using this) bf (Subtype.ext ((ab f).trans af)) (by rw [← map_mul, ← e]; exact cm f)
  have : ‖W.ι s.prod‖ ^ 2 = q ^ s.length := by
    clear sp s0
    induction s with
    | nil => simp
    | cons α s ih => rw [List.prod_cons, map_mul, norm_mul, mul_pow, ih fun β m => sr β (List.mem_cons_of_mem _ m),
        norm_sq_eq_of_isRoot_charpoly_linear_part Ψ P m (sr α List.mem_cons_self) (fe.1.comp (.prodMk_right x)), List.length_cons, pow_succ']
  rw [sp, ab, (W.ι.toMonoidHom.isOfFinOrder fo).norm_eq_one (a := W.ι (a u)), one_pow] at this
  exact (one_lt_pow₀ q1 (mt List.length_eq_zero_iff.1 s0)).ne this
end
theorem stableDivisorMissesTorsionPoints_of_leadingForms (r0 : R0) (ev : SubstitutionsAndPoints) (dn : TorsionPointsDense) (fe : UniversalCharacterExists) (sy : LeadingForms) (ll : LL) : StableDivisorMissesTorsionPoints := by
  intro p _ E _ _ _ W hp ax L o Φ f P f0 as a ha
  have := (r0.2 p o 0 Φ.oi).2.1
  have : CompactSpace (MvPowerSeries (Fin L.d) o) := Pi.compactSpace
  let U₀ : Subgroup E :=
    { carrier := {x | Associated f (Φ.γ x f)}
      one_mem' := by simp
      mul_mem' := fun {x y} u v => by simpa using u.trans (v.map (Φ.γ x))
      inv_mem' := fun {x} u => by simpa using (u.map (Φ.γ x⁻¹)).symm }
  let U : OpenSubgroup E := ⟨U₀, U₀.isOpen_of_mem_nhds as⟩
  choose j hj using fun x : U => x.2
  have co : ∀ x y, (j (x * y)).1 = j x * Φ.γ x (j y) := fun x y => mul_left_cancel₀ f0 (by rw [← mul_assoc, hj, hj, ← map_mul, hj]; simp)
  have j1 : ∀ x : U, Φ.γ x f = f → (j x).1 = 1 := fun x e => mul_left_cancel₀ f0 (by rw [hj, e, mul_one])
  have cj : Continuous fun x => (j x).1 := ((continuous_const_mul f).isClosedEmbedding (mul_right_injective₀ f0)).isInducing.continuous_iff.2 (by
    simpa only [Function.comp_def, hj] using Φ.ct.2.comp (continuous_subtype_val.prodMk continuous_const))
  have key := ll p E W hp ax L o Φ U j co (by
    have := (((continuous_subtype_val.comp ((WithPiTopology.continuous_constantCoeff _).comp cj)).sub continuous_one).norm.tendsto 1).eventually_lt_const
      (u := 1) (by simp [j1 1 (by simp)])
    exact this) fun a ha x fx g => by
    let S := U₀ ⊓ powerSeriesPointStabilizer Φ a
    let i : S → U := fun y => ⟨y, y.2.1⟩
    let r : S →* PadicAlgCl p := ⟨⟨fun y => a (j (i y)), by simp [j1 (i 1) (by simp [i])]⟩, fun y z => by
      change a (j (i y * i z)) = a _ * a _
      rw [co, map_mul]; exact congrArg _ (congrFun y.2.2 _)⟩
    have cr : Continuous r := ha.1.comp (cj.comp (continuous_subtype_val.subtype_mk _))
    let t := (algebraMap (PadicAlgCl p) (Module.End (PadicAlgCl p) (PadicAlgCl p))).toMonoidHom
    have := (ax.2.2.2.2.2.2.2.2.2 S _ (t.comp r) ⟨S.isOpen_of_mem_nhds (inter_mem as (powerSeriesPointStabilizer_mem_nhds_one Φ ha)), inferInstance, fun v => ⟨fun l => by
      simp only [t, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Module.algebraMap_end_apply, map_sub, map_smul]
      exact (cr.smul continuous_const).sub continuous_const, by
      filter_upwards [(continuous_subtype_val.tendsto (1 : S)).eventually L.fib.2] with y e m
      obtain ⟨z, e⟩ := e m
      simp [t, r, j1 (i y) (by simp only [i, ← e, gamma_inner_eq_self])]⟩⟩).1 (Module.finrank_self _) ⟨x, x.2, fx⟩ g
    exact (Function.Injective.isOfFinOrder_iff (f := t) (RingHom.injective _)).1 this
  obtain ⟨-, -, ⟨a₀, h₀, z₀⟩, -⟩ := dn p o L.d Φ.oi f f0
  obtain ⟨⟨x, q⟩, m⟩ := ax.2.2.2.2.2.2.2.1
  obtain ⟨k, -, ⟨u, v, v₀⟩, m⟩ := exists_pow_mem_open_and_frobenius ax ((U₀ ⊓ (powerSeriesPointStabilizer Φ a ⊓ powerSeriesPointStabilizer Φ a₀)).isOpen_of_mem_nhds (inter_mem as (inter_mem (powerSeriesPointStabilizer_mem_nhds_one Φ ha) (powerSeriesPointStabilizer_mem_nhds_one Φ h₀)))) m
  have e := hj ⟨_, u⟩
  have o₀ := key a₀ h₀ ⟨_, u⟩ v₀
  rw [mul_left_cancel₀ z₀ (show a₀ f * a₀ (j ⟨_, u⟩) = a₀ f * 1 by rw [← map_mul, e, mul_one]; exact congrFun v₀ f)] at o₀
  refine apply_ne_zero_of_multiplier_isOfFinOrder Φ r0 ev sy (fe p E W hp ax L) P m (ax.2.2.2.2.2.2.2.2.1 _ _ m).1 ha h₀ z₀ v (e.symm.trans (mul_comm _ _)) ?_
  obtain ⟨n, n0, e₀⟩ := isOfFinOrder_iff_pow_eq_one.1 o₀
  obtain ⟨n', n0', e'⟩ := isOfFinOrder_iff_pow_eq_one.1 (key a ha ⟨_, u⟩ v)
  rw [one_div, inv_pow, inv_eq_one] at e₀
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n' * n, by positivity, ?_⟩
  have := congrArg (· ^ n) e'
  simp only [div_pow] at this
  rwa [pow_right_comm (Subtype.val _), e₀, one_pow, one_pow, div_one, ← pow_mul] at this
end ProPGrothendieck.MarkedExtensions₂.B
