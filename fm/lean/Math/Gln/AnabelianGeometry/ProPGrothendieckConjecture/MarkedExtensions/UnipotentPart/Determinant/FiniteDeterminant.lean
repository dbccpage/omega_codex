import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Foundations.WeakContinuity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.LiftingFiniteQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.CharacterLifting

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries Module
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W}
theorem mem_closed_submonoid_of_ker_of_basis_lifts (S : Submonoid L.O) (c : IsClosed (S : Set L.O)) (h0 : ∀ x, L.l x = 1 → x ∈ S) (h1 : ∀ x i, L.l x = ofAdd (Pi.single i 1) → x ∈ S) (x : L.O) : x ∈ S := by
  have k : IsClosed (S.map L.l.toMonoidHom : Set (Multiplicative (Fin L.d → ℤ_[p]))) := by
    have : T2Space (Multiplicative (Fin L.d → ℤ_[p])) := inferInstanceAs (T2Space (Fin L.d → ℤ_[p]))
    exact (c.isCompact.image L.l.continuous).isClosed
  have e : ∀ i (t : ℤ_[p]), ofAdd (Pi.single i t) ∈ S.map L.l.toMonoidHom := fun i t =>
    PadicInt.denseRange_natCast.induction_on (p := fun t : ℤ_[p] => ofAdd (Pi.single i t : Fin L.d → ℤ_[p]) ∈ S.map L.l.toMonoidHom) t (by exact k.preimage (continuous_ofAdd.comp (continuous_single i))) fun m => by
      obtain ⟨y, u⟩ := L.onto (ofAdd (Pi.single i 1))
      rw [← nsmul_one, Pi.single_nsmul, ofAdd_nsmul]
      exact pow_mem (Submonoid.mem_map.2 ⟨y, h1 y i u, u⟩) m
  obtain ⟨s, m, u⟩ : L.l x ∈ S.map L.l.toMonoidHom := by
    rw [← ofAdd_toAdd (L.l x), ← Finset.univ_sum_single (L.l x).toAdd, ofAdd_sum]
    exact prod_mem fun i _ => e i _
  replace u : L.l s = L.l x := u
  simpa using mul_mem m (h0 (s⁻¹ * x) (by simp [u]))
theorem isLocallyConstant_of_finiteOrderCharacter {R : Type} [Monoid R] {ψ : L.O →* R} (h : L.IsFiniteOrderMovingCharacter ψ) : IsLocallyConstant ψ := by
  obtain ⟨n, h⟩ := h
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ i, ∀ᶠ y in nhds x, ‖(L.l (x⁻¹ * y)).toAdd i‖ < (p : ℝ) ^ (-(n : ℤ)) := fun i =>
    (((continuous_apply i).comp (continuous_toAdd.comp (L.l.continuous.comp (continuous_const_mul x⁻¹)))).norm.tendsto x).eventually_lt_const (by
      simpa using pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos : (0 : ℝ) < p) n)
  filter_upwards [eventually_all.2 this] with y u
  rw [← mul_inv_cancel_left x y, map_mul, h _ fun i => Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (u i).le), mul_one]
variable {o : Subring (PadicAlgCl p)} (Φ : UniversalCharacter₂ L o) {a : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p}
theorem theta_pow_eq_one_of_one_add_X_pow_eq_one (c : Continuous a) {m : ℕ} (h : ∀ i, a (1 + X i) ^ m = 1) (x : L.O) : a (Φ.θ x) ^ m = 1 :=
  mem_closed_submonoid_of_ker_of_basis_lifts (MonoidHom.mker ((powMonoidHom m).comp (a.toMonoidHom.comp Φ.θ))) (isClosed_singleton.preimage ((c.comp Φ.ct.1).pow m))
    (fun x u => show a (Φ.θ x) ^ m = 1 by simp [(Φ.val x).1 u]) (fun x i u => show a (Φ.θ x) ^ m = 1 by rw [(Φ.val x).2 i u, h]) x
theorem finiteOrderCharacter_of_torsionPoint (h : IsTorsionPointEvaluation a) : L.IsFiniteOrderMovingCharacter (a.toMonoidHom.comp Φ.θ) := by
  obtain ⟨c, -, n, h⟩ := h
  refine ⟨n, fun x u => ?_⟩
  choose t u using u
  obtain ⟨y, v⟩ := L.onto (ofAdd t)
  have := (Φ.val ((y ^ p ^ n)⁻¹ * x)).1 (by
    rw [map_mul, map_inv, map_pow, v, inv_mul_eq_one]
    exact toAdd.injective (funext fun i => by simp [u]))
  show a (Φ.θ x) = 1
  rw [← mul_inv_cancel_left (y ^ p ^ n) x, map_mul, this, mul_one, map_pow, map_pow, theta_pow_eq_one_of_one_add_X_pow_eq_one Φ c h]
theorem exists_torsionPoint_of_finiteOrderCharacter (ev : SubstitutionsAndPoints) {ψ : L.O →* PadicAlgCl p} (h : L.IsFiniteOrderMovingCharacter ψ) : ∃ a, IsTorsionPointEvaluation a ∧ a.toMonoidHom.comp Φ.θ = ψ := by
  choose y u using fun i => L.onto (ofAdd (Pi.single i 1))
  obtain ⟨n, k⟩ := id h
  have k1 : ∀ x, L.l x = 1 → ψ x = 1 := fun x v => k x fun i => by simp [v]
  obtain ⟨a, ⟨t, e⟩, -⟩ := (ev p o _ Φ.oi).2.1 (ψ ∘ y) n fun i => (map_pow ψ _ _).symm.trans (k _ fun j => by simp [u])
  refine ⟨a, t, MonoidHom.ext (mem_closed_submonoid_of_ker_of_basis_lifts (MonoidHom.eqLocusM _ ψ) (isClosed_eq (t.1.comp Φ.ct.1) (isLocallyConstant_of_finiteOrderCharacter h).continuous) (fun x v => ?_) fun x i v => ?_)⟩
  · show a (Φ.θ x) = ψ x
    rw [(Φ.val x).1 v, map_one, k1 x v]
  · show a (Φ.θ x) = ψ x
    rw [(Φ.val x).2 i v, e, ← mul_inv_cancel_left (y i) x, map_mul, k1 ((y i)⁻¹ * x) (by simp [u, v]), mul_one]
    rfl
theorem stabilizes_torsionPoint_iff_stabilizes_character (ev : SubstitutionsAndPoints) (h : IsTorsionPointEvaluation a) (x : E) : a ∘ Φ.γ x = a ↔ a.toMonoidHom.comp Φ.θ ∘ L.κ x = a.toMonoidHom.comp Φ.θ := by
  refine ⟨fun e => funext fun y => (congrArg a (Φ.eqv x y).symm).trans (congrFun e _), fun e => ?_⟩
  obtain ⟨c, k, n, u⟩ := id h
  have v : ∀ i, a (Φ.γ x (1 + X i)) = a (1 + X i) := fun i => by
    obtain ⟨y, w⟩ := L.onto (ofAdd (Pi.single i 1))
    rw [← (Φ.val y).2 i w, Φ.eqv]
    exact congrFun e y
  exact congrArg DFunLike.coe (((ev p o _ Φ.oi).2.1 _ n u).unique (y₁ := a.comp (Φ.γ x).toRingEquiv.toRingHom)
    ⟨⟨c.comp (Φ.ct.2.comp (.prodMk_right x)), fun t => (congrArg a ((Φ.γ x).commutes t)).trans (k t), n, fun i => (congrArg (· ^ _) (v i)).trans (u i)⟩, v⟩ ⟨h, fun _ => rfl⟩)
variable {U : Subgroup E} {V : Type} [AddCommGroup V] [Module (PadicAlgCl p) V] {ρ : U →* End (PadicAlgCl p) V}
theorem continuous_det_of_Sh (h : W.IsSheafRepresentation ρ) : Continuous fun x => (ρ x).det := by
  obtain ⟨-, _, b, -⟩ := sh_iff.1 h
  simp only [← LinearMap.det_toMatrix (finBasis _ V)]
  refine Continuous.matrix_det (continuous_matrix fun i k => ?_)
  simpa [LinearMap.toMatrix_apply] using b.lin (LinearMap.applyₗ (finBasis _ V k)) ((finBasis _ V).coord i)
theorem isOfFinOrder_det (ax : W.Ax) (h : W.IsSheafRepresentation ρ) (x : U) (m : x.1 ∈ W.G) : IsOfFinOrder (ρ x).det := by
  obtain ⟨u, _, -, c⟩ := sh_iff.1 h
  have := (ax.2.2.2.2.2.2.2.2.2 U _ ((algebraMap _ (End (PadicAlgCl p) (PadicAlgCl p))).toMonoidHom.comp (LinearMap.det.comp ρ)) (sh_iff.2 ⟨u, inferInstance, fun l =>
    ((continuous_det_of_Sh h).mul (continuous_const (y := l 1))).congr fun x => by simp [Algebra.algebraMap_eq_smul_one], c.mono fun x u v => by simp [u v]⟩)).1 (finrank_self _) x m
  simpa [Algebra.algebraMap_eq_smul_one] using MonoidHom.isOfFinOrder LinearMap.det this
omit [TopologicalSpace E] in
theorem norm_det_sq_eq_pow_finrank [Module.Finite (PadicAlgCl p) V] (ι : PadicAlgCl p →+* ℂ) (A : End (PadicAlgCl p) V) {q : ℝ} (h : ∀ α, A.HasEigenvalue α → ‖ι α‖ ^ 2 = q) :
    ‖ι A.det‖ ^ 2 = q ^ finrank (PadicAlgCl p) V := by
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), ← A.charpoly_natDegree, ← IsAlgClosed.card_roots_eq_natDegree]
  replace h : ∀ α ∈ A.charpoly.roots, ‖ι α‖ ^ 2 = q := fun α m => h α ((End.hasEigenvalue_iff_isRoot_charpoly _ _).2 (Polynomial.isRoot_of_mem_roots m))
  generalize A.charpoly.roots = s at h
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih => rw [Multiset.prod_cons, map_mul, norm_mul, mul_pow, h α (by simp), ih fun β m => h β (by simp [m]), Multiset.card_cons, pow_succ']
theorem norm_det_sq_eq_pow_finrank_of_weight_one (h : W.IsSheafRepresentation ρ) (w : W.WeightsSatisfy ρ (· = 1)) (x : U) q (m : (x.1, q) ∈ W.Ph) : ‖W.ι (ρ x⁻¹).det‖ ^ 2 = q ^ finrank (PadicAlgCl p) V :=
  have := h.2.1
  norm_det_sq_eq_pow_finrank _ _ fun α e => by simpa using w x q α m e
theorem continuous_multiplier_character (c : Continuous fun z : E × L.O => L.κ z.1 z.2) : Continuous fun x => (W.χ x : ℤ_[p]) := by
  obtain ⟨l, m, e⟩ := pairing_exists_cupForm_eq_one surfaceGroupBasicProperties_holds L.S
  have k : ∀ y, Continuous fun x => L.κ x y := fun y => c.comp (.prodMk_left y)
  have : ∀ x, L.S.om (l ∘ L.κ x) (m ∘ L.κ x) = W.χ x := fun x => by rw [(L.ex x).2 l m (·.elim0) (·.elim0), e, mul_one]
  refine Continuous.congr ?_ this
  simp only [ProPSurfaceGroup.om, Function.comp_apply]
  fun_prop
end
theorem layerDeterminantStatement_of (r0 : ProPGrothendieck.MarkedExtensions₂.B.R0) (ev : ProPGrothendieck.MarkedExtensions₂.B.SubstitutionsAndPoints) (fe : ProPGrothendieck.MarkedExtensions₂.B.UniversalCharacterExists) (hs : ProPGrothendieck.MarkedExtensions₂.B.HS) (jd : ProPGrothendieck.MarkedExtensions₂.B.DeterminantOfComplex) (ll : ProPGrothendieck.MarkedExtensions₂.B.LL) : ProPGrothendieck.MarkedExtensions₂.B.LayerDeterminantStatement := by
  intro p _ E _ _ _ W hp ax L ψ U V _ _ ρ π p1 ch H x q m
  replace hs := hs p E W hp ax L
  obtain ⟨w, r, -⟩ := (hs ψ (isLocallyConstant_of_finiteOrderCharacter ch)).2.2 U V ρ π H
  by_cases n : ψ = 1
  · exact norm_det_sq_eq_pow_finrank_of_weight_one H.2.1 (w.1 (n ▸ p1)) x q m
  obtain ⟨o, oi⟩ := r0.1 p
  obtain ⟨ck, f⟩ := fe p E W hp ax L
  obtain ⟨Φ⟩ := f o oi
  obtain ⟨j, j1, j2⟩ := jd p E W hp ax L o Φ
  obtain ⟨a, t, rfl⟩ := exists_torsionPoint_of_finiteOrderCharacter Φ ev ch
  let a₀ := o.subtype.comp (constantCoeff (σ := Fin L.d))
  have t₀ : IsTorsionPointEvaluation a₀ := ⟨continuous_subtype_val.comp (WithPiTopology.continuous_constantCoeff _), fun x => by simp [a₀], 0, fun i => by simp [a₀]⟩
  have e₀ : ∀ y, a₀ (Φ.θ y) = 1 := fun y => by simpa using theta_pow_eq_one_of_one_add_X_pow_eq_one Φ t₀.1 (m := 1) (fun i => by simp [a₀]) y
  obtain ⟨⟨U₀, V₀, _, _, ρ₀, π₀, H₀⟩, -, k⟩ := hs _ (isLocallyConstant_of_finiteOrderCharacter (finiteOrderCharacter_of_torsionPoint Φ t₀))
  obtain ⟨w₀, -, r₀, -⟩ := k U₀ V₀ ρ₀ π₀ H₀
  have u₀ : ∀ y, y ∈ U₀ := fun y => (H₀.1 y).2 (funext fun z => (e₀ _).trans (e₀ _).symm)
  have d₀ := fun y => (j2 a₀ t₀ U₀ V₀ ρ₀ π₀ H₀ ⟨y, u₀ y⟩).2 e₀
  have e₁ : a₀.toMonoidHom.comp Φ.θ = 1 := MonoidHom.ext e₀
  have cj : Continuous fun y => a₀ (j y) := (((continuous_det_of_Sh H₀.2.1).comp (continuous_id.subtype_mk u₀)).mul
    ((continuous_algebraMap ℚ_[p] _).comp (continuous_subtype_val.comp (continuous_multiplier_character ck)))).congr fun y => (d₀ y).symm
  have fo := ll p E W hp ax L o Φ ⊤ (fun y => j y) (fun y z => j1 y z) ((((cj.comp continuous_subtype_val).sub continuous_const).norm.tendsto 1).eventually_lt_const (by
      have : a₀ (j 1) = 1 := (d₀ 1).trans (by rw [show (⟨1, u₀ 1⟩ : U₀) = 1 from rfl]; simp)
      simp [this])) (fun b s y v g => by
      obtain ⟨⟨U', V', _, _, ρ', π', H'⟩, -⟩ := hs _ (isLocallyConstant_of_finiteOrderCharacter (finiteOrderCharacter_of_torsionPoint Φ s))
      have y' := (H'.1 y).2 ((stabilizes_torsionPoint_iff_stabilizes_character Φ ev s y).1 v)
      obtain ⟨d1, d2⟩ := j2 b s U' V' ρ' π' H' ⟨y, y'⟩
      have := isOfFinOrder_det ax H'.2.1 ⟨y, y'⟩ g
      by_cases z : ∀ y, b (Φ.θ y) = 1
      · rw [d2 z, show W.χ y = 1 from ax.2.2.2.2.2.1 g]
        simpa using this
      · rwa [d1 (not_forall.1 z)]) a t ⟨x⁻¹, trivial⟩ ((stabilizes_torsionPoint_iff_stabilizes_character Φ ev t _).2 ((H.1 _).1 x⁻¹.2))
  have nm := (W.ι.toMonoidHom.isOfFinOrder fo).norm_eq_one
  change ‖W.ι (a (j x⁻¹.1) / a₀ (j x⁻¹.1))‖ = 1 at nm
  rw [(j2 a t U V ρ π H x⁻¹).1 (not_forall.1 fun z => n (MonoidHom.ext z)), d₀, map_div₀, norm_div] at nm
  obtain ⟨q1, q2, -⟩ := ax.2.2.2.2.2.2.2.2.1 _ _ m
  have s := norm_det_sq_eq_pow_finrank_of_weight_one H₀.2.1 (w₀.1 (e₁ ▸ p1)) ⟨x, u₀ x⟩ q m
  have c : ‖W.ι (algebraMap ℚ_[p] _ (W.χ x⁻¹.1 : ℤ_[p]))‖ * q = 1 := by
    rw [← q2, ← norm_mul, ← map_mul, ← map_mul, ← PadicInt.coe_mul, ← Units.val_mul, ← map_mul]
    simp
  rw [eq_of_div_eq_one nm, map_mul, norm_mul, mul_pow, r n, eq_inv_of_mul_eq_one_left c]
  refine (congrArg (· * _) s).trans ?_
  rw [r₀ e₁]
  field_simp
  ring
end ProPGrothendieck.MarkedExtensions₂.B
