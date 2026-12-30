import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.FormalLine.SingleRoot
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.FormalLine.Integrality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.FormalLine.CoordinateMatrices

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix Filter Topology ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p}
theorem formalLine_quotient {U : Subgroup Y.Q} {I : Type} [Finite I] [Nonempty I] {z : I → U} {χ} (u : IsUniversalCharacterBasis (p := p) z χ) {x : Y.Q → ℚ_[p]} (hx : IsZeroExtendedHom U (algebraMap _ ℂ_[p] ∘ x)) (x0 : algebraMap _ ℂ_[p] ∘ x ≠ 0) :
    ∃ (i : I) (π : U →* Multiplicative ℤ_[p]), Continuous π ∧ Function.Surjective π ∧ π (z i) = .ofAdd 1 ∧ x (z i) ≠ 0 ∧ ∀ y : U, x y = x (z i) * (π y).toAdd := by
  have := u.1
  have a : ∀ v w : U, x (v * w : U) = x v + x w := fun v w => (algebraMap _ ℂ_[p]).injective ((hx.2.2 _ v.2 _ w.2).trans (map_add _ _ _).symm)
  have c : Continuous fun y : U => x y := ((algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.continuous_iff.2 hx.1).comp continuous_subtype_val
  have o : x (1 : U) = 0 := by simpa using a 1 1
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖x (z i)‖
  have b : ∀ y : U, ‖x y‖ ≤ ‖x (z i)‖ := mem_closed_subgroup_of_generators_mem₄ u ⟨⟨⟨{y | ‖x y‖ ≤ ‖x (z i)‖}, fun {v w} s t => (congrArg norm (a v w)).trans_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le s t))⟩,
    (congrArg norm o).trans_le (norm_zero.trans_le (norm_nonneg _))⟩, fun {v} s => by
      have := a v v⁻¹
      rw [mul_inv_cancel, o] at this
      show ‖x (v⁻¹ : U)‖ ≤ _
      rwa [eq_neg_of_add_eq_zero_right this.symm, norm_neg]⟩ (isClosed_le c.norm continuous_const) hi
  have i0 : x (z i) ≠ 0 := fun e => x0 (funext fun y => (em (y ∈ U)).elim (fun m => by simpa [e] using b ⟨y, m⟩) (hx.2.1 y))
  let π : U →* Multiplicative ℤ_[p] := .mk' (fun y => .ofAdd ⟨x y / x (z i), by rw [norm_div]; exact div_le_one_of_le₀ (b y) (norm_nonneg _)⟩) fun v w => Subtype.ext ((congrArg (· / x (z i)) (a v w)).trans (add_div _ _ _))
  have cπ : Continuous π := (c.div_const _).subtype_mk _
  have π1 : π (z i) = .ofAdd 1 := Subtype.ext (div_self i0)
  refine ⟨i, π, cπ, fun v => ?_, π1, i0, fun y => (mul_div_cancel₀ _ i0).symm⟩
  exact PadicInt.denseRange_natCast.induction_on (p := fun v : ℤ_[p] => Multiplicative.ofAdd v ∈ Set.range π) v.toAdd (isCompact_range cπ).isClosed fun n => ⟨z i ^ n, by rw [map_pow, π1, ← ofAdd_nsmul, nsmul_one]⟩
theorem exists_coordinates_cocycles_mod_boundary {U : Subgroup Y.Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h} (u : IsUniversalSurfaceCharacter z χ) {R : Type} [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {ev : SurfacePowerSeriesRing p h →+* R} (ce : Continuous ev)
    {θ ρ : R} (θ0 : θ ≠ 0) {r η : Fin h ⊕ Fin h → R} (hr : ∀ i, ev (leD p h i) = θ * r i) (hη : ∀ i, ev (MvPowerSeries.X i) = θ * η i) {i₀ i₁} (ne : i₀ ≠ i₁) (h1 : r i₁ = ρ) (h2 : ρ * ρ = 1) (h3 : η i₀ = 1)
    {k : U →* U} (ck : Continuous k) (hk : ∀ y, ev (χ (k y)) = ev (χ y)) {J : Matrix _ _ (SurfacePowerSeriesRing p h)} (hJ : ∀ i, IsSurfaceFoxVector z χ (k (z i)) (J i)) {κ} (hκ : κ = (coordinateProjectionMatrix i₀ i₁ η).mulVecLin ∘ₗ leI z (ev.toMonoidHom.comp χ)) :
    ∃ (K : Module.End R (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ))) (b : twoPointComplement i₀ i₁ → _) (ζ : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)), (∀ c, (K c).1 = c.1 ∘ k) ∧ (∀ c, κ (K c) = (coordinateProjectionMatrix i₀ i₁ η * J.map ev * coordinateSectionMatrix i₀ i₁ r ρ) *ᵥ κ c) ∧
      (∀ y, θ * ζ.1 y = ev.toMonoidHom.comp χ y - 1) ∧ (∀ j, κ (b j) = Pi.single j 1) ∧ κ ζ = 0 ∧ ∀ c, ∃ g : R, c = ∑ j, κ c j • b j + g • ζ := by
  have inj := le_inj (ub_of_uv SO.U.proP_surfaceGroup₂ u) (ev.toMonoidHom.comp χ)
  have fx : ∀ w, r ⬝ᵥ w = 0 ↔ ∃ a, leI z (ev.toMonoidHom.comp χ) a = w := fun w => by
    rw [← fox_dotProduct_eq_zero_iff_exists_cocycle Y.odd SO.U.proP_surfaceGroup₂ u ce, show ev ∘ leD p h = θ • r from funext hr, smul_dotProduct, smul_eq_zero_iff_right θ0]
  let ξ : ContinuousTwistedCocycles (ev.toMonoidHom.comp χ) := ⟨_, character_sub_one_mem_Zc (ce.comp u.2.2.1)⟩
  have vξ : leI z _ ξ = θ • η := funext fun i => .trans (show ev (χ (z i)) - 1 = _ by rw [u.2.2.2]; simp) (hη i)
  have h4 : r ⬝ᵥ η = 0 := by simpa [θ0] using (fx _).2 ⟨ξ, vξ⟩
  obtain ⟨q1, q2, q3, q4⟩ := coordinateProjection_mul_coordinateSection i₀ i₁ ne h1 h2 h3 h4
  obtain ⟨ζ, vζ⟩ := (fx _).1 h4
  choose b vb using fun j => (fx _).1 (q3 (Pi.single j 1))
  have eζ : θ • ζ = ξ := inj (by rw [map_smul, vζ, vξ])
  let K : Module.End R (ContinuousTwistedCocycles (ev.toMonoidHom.comp χ)) := (LinearMap.funLeft R R k).restrict fun c m => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp ck, fun v w =>
    (congrArg c (map_mul k v w)).trans (((mem_Zc_iff_continuous_cocycle.1 m).2 _ _).trans (congrArg (c (k v) + · * c (k w)) (hk v)))⟩
  have vK : ∀ c, leI z _ (K c) = J.map ev *ᵥ leI z _ c := fun c => funext fun i => hJ i R ev ce c.1 c.2
  have Jη : J.map ev *ᵥ η = η := smul_right_injective _ θ0 (by
    show θ • _ = θ • _
    rw [← mulVec_smul, ← vξ, ← vK]
    exact funext fun i => congrArg (· - 1) (hk _))
  have kk : ∀ c, κ c = coordinateProjectionMatrix i₀ i₁ η *ᵥ leI z _ c := fun c => hκ ▸ rfl
  have dc := fun c => q4 _ ((fx _).2 ⟨c, rfl⟩)
  refine ⟨K, b, ζ, fun _ => rfl, fun c => ?_, congrFun (congrArg Subtype.val eζ), fun j => by rw [kk, vb, mulVec_mulVec, q2, one_mulVec], by rw [kk, vζ, q1], fun c => ⟨leI z _ c i₀, inj ((dc c).trans ?_)⟩⟩
  · rw [kk, vK, kk]
    refine (congrArg (fun v => coordinateProjectionMatrix i₀ i₁ η *ᵥ J.map ev *ᵥ v) (dc c)).trans ?_
    simp only [mulVec_add, mulVec_smul, Jη, q1, smul_zero, add_zero, mulVec_mulVec, Matrix.mul_assoc]
  · rw [map_add, map_smul, vζ, map_sum, ← kk]
    congr 1
    simp only [map_smul, vb]
    funext i; simp [mulVec, dotProduct, mul_comm, Pi.single_apply]
theorem mapMatrix_sub_smul_one_pow {R S ι : Type} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] (f : R →+* S) (a : Matrix ι ι R) (l : R) (m : ℕ) : f.mapMatrix ((a - l • 1) ^ m) = (a.map f - f l • 1) ^ m := by
  rw [map_pow]; congr 1; ext i j; by_cases o : i = j <;> simp [o]
theorem formalLine_statement_holds : OneRootOnLine := by
  rintro p _ Y S s e φ U D x _ ss he cU - ug sm ps rfl hx x0 es kx k kD
  obtain ⟨sU, N, lk⟩ := ug.2.2.2.1 k kD
  obtain ⟨h, z, χ, u⟩ := SO.U.u_as IR.universalStatement_holds Y U cU.1
  obtain ⟨fa, -, -, fs⟩ := SO.U.u_as IR.foxVectorStatement_holds Y U h z χ cU u
  have ub := ub_of_uv SO.U.proP_surfaceGroup₂ u
  have := ub.1
  have : Nonempty (Fin h ⊕ Fin h) := ⟨.inl ⟨0, by have := u.2.1.1; omega⟩⟩
  obtain ⟨i, π, cπ, sπ, π1, i0, xπ⟩ := formalLine_quotient ub hx x0
  obtain ⟨f, uf⟩ := SO.U.monicFamily_exists_ub (p := p)
  have cc : ∀ v, MvPowerSeries.constantCoeff (f v) = 1 := mem_closed_subgroup_of_generators_mem₄ uf (MvPowerSeries.constantCoeff.toMonoidHom.comp f).ker (isClosed_eq ((MvPowerSeries.WithPiTopology.continuous_constantCoeff _).comp uf.2.2.2.1) continuous_const)
    fun j => (congrArg MvPowerSeries.constantCoeff (uf.2.2.2.2.1 j)).trans (by simp)
  obtain ⟨σ, ⟨cσ, hσ⟩, -⟩ := fs Unit (f.comp π) (uf.2.2.2.1.comp cπ) fun y => cc _
  replace hσ : ∀ y, σ (χ y) = f (π y) := DFunLike.congr_fun hσ
  have σX : ∀ j, σ (.X j) = f (π (z j)) - 1 := fun j => by rw [← hσ, u.2.2.2]; simp
  have T0 : (MvPowerSeries.X () : MvPowerSeries Unit ℤ_[p]) ≠ 0 := PowerSeries.X_ne_zero (R := ℤ_[p])
  choose η hη using fun j => show MvPowerSeries.X () ∣ σ (.X j) from (PowerSeries.X_dvd_iff (R := ℤ_[p]) (φ := σ (.X j))).2 (show MvPowerSeries.constantCoeff (σ (.X j)) = 0 by simp [σX, cc])
  have η1 : η i = 1 := mul_left_cancel₀ T0 (by rw [← hη, σX, π1, uf.2.2.2.2.1 ()]; simp)
  let r : Fin h ⊕ Fin h → MvPowerSeries Unit ℤ_[p] := Sum.elim (fun j => -η (.inr j)) fun j => η (.inl j)
  have hr : ∀ j, σ (leD p h j) = MvPowerSeries.X () * r j := by rintro (j | j) <;> simp [leD, r, hη]
  have r2 : r i.swap * r i.swap = 1 := by cases i <;> simp [r, η1]
  have ne : i ≠ i.swap := by cases i <;> simp
  let κ : U →* U := (k.toMonoidHom.comp U.subtype).codRestrict U fun y => (sU.2.1 y).2 y.2
  have cκ : Continuous κ := (sU.1.comp continuous_subtype_val).subtype_mk _
  have πκ : ∀ y, π (κ y) = π y := fun y => Subtype.ext (mul_left_cancel₀ i0 ((xπ _).symm.trans ((congrFun (kx k kD) y).trans (xπ y))))
  choose α hα _ using fa
  obtain ⟨a, ha⟩ : ∃ a, a = coordinateProjectionMatrix i i.swap η * (of fun j => α (κ (z j))).map σ * coordinateSectionMatrix i i.swap r (r i.swap) := ⟨_, rfl⟩
  have co := fun (R : Type) [CommRing R] [IsDomain R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ε : MvPowerSeries Unit ℤ_[p] →+* R) (c : Continuous ε) (o : ε (.X ()) ≠ 0) =>
    And.intro (show coordinateProjectionMatrix i i.swap (ε ∘ η) * (of fun j => α (κ (z j))).map (ε.comp σ) * coordinateSectionMatrix i i.swap (ε ∘ r) (ε (r i.swap)) = a.map ε by rw [ha, Matrix.map_mul, Matrix.map_mul, coordinateProjectionMatrix_map, coordinateSectionMatrix_map]; rfl)
      (exists_coordinates_cocycles_mod_boundary u (ev := ε.comp σ) (c.comp cσ) o (r := ε ∘ r) (η := ε ∘ η) (fun j => (congrArg ε (hr j)).trans (map_mul ..)) (fun j => (congrArg ε (hη j)).trans (map_mul ..)) ne (ρ := ε (r i.swap)) rfl
        (by rw [← map_mul, r2, map_one]) ((congrArg ε η1).trans (map_one ε)) cκ (fun y => congrArg ε ((hσ _).trans ((congrArg f (πκ y)).trans (hσ _).symm))) (J := of fun j => α (κ (z j))) (fun j => hα _) rfl)
  obtain ⟨τ, M, hM⟩ : ∃ τ, ∃ M : ℕ, (a - f τ • 1) ^ M = 0 := by
    rcases isEmpty_or_nonempty (twoPointComplement i i.swap) with w | w
    · exact ⟨1, 0, Matrix.ext fun j => isEmptyElim j⟩
    obtain ⟨j, cj, hj⟩ := le_ev uf (x := fun v => algebraMap _ ℂ_[p] (x (z i)) * zC p v.toAdd) ((SurfaceActionWeightCriterion.continuous_zC.comp continuous_toAdd).const_mul _) (fun v w => by simp [mul_add]) (ψ := 1) (.const 1)
    replace hj : ∀ v, j (f v) = rescale (algebraMap _ ℂ_[p] (x (z i)) * zC p v.toAdd) (exp ℂ_[p]) := fun v => by simpa using hj v
    obtain ⟨ij, it⟩ := formalLine_integrality uf (by simpa using i0) cj hj
    have θ0 := (map_ne_zero_iff j ij).2 T0
    obtain ⟨q, K, b, ζ, k1, k2, k3, B⟩ := co _ j cj θ0
    rw [q] at k2
    obtain ⟨c, M, hc⟩ := formalLine_single_root cU hx (z := z) (q := coordinateProjectionMatrix i i.swap (j ∘ η)) (fun t => (congrArg j (hσ t)).trans ((hj _).trans (by rw [MonoidHom.one_apply, one_smul, Function.comp, xπ t, map_mul]; rfl))) k3 θ0 B ss (sm k kD) es he ps kD
      (congrArg (algebraMap _ ℂ_[p] ∘ ·) (kx k kD)) lk (fun c => lex_ext _ (fun y => (lex_in c.1 (κ y)).trans (congrFun (k1 c) y).symm) fun y v => lex_out _ (mt (sU.2.1 y).1 v)) k2
    have tr := (Matrix.isNilpotent_trace_of_isNilpotent ⟨M, hc⟩).eq_zero
    rw [trace_sub, trace_smul, trace_one, sub_eq_zero, smul_eq_mul, mul_comm] at tr
    obtain ⟨τ, rfl⟩ := it _ a.trace c Fintype.card_ne_zero ((map_sum j _ _).trans tr)
    exact ⟨.ofAdd τ, M, Matrix.map_injective ij ((mapMatrix_sub_smul_one_pow j ..).trans (by rw [hj]; exact hc.trans (map_zero j.mapMatrix).symm))⟩
  obtain ⟨t, rfl⟩ := sπ τ
  refine ⟨t, fun k' ψ A hk c kψ on => or_iff_not_imp_left.2 fun n1 => ?_⟩
  obtain rfl : k' = κ := funext fun y => Subtype.ext (hk y)
  have le : π.ker ≤ ψ.ker := fun y m => kψ y (by rw [Function.comp, xπ, show π y = 1 from m]; simp)
  obtain ⟨ε, cε, hε⟩ : ∃ ε : MvPowerSeries Unit ℤ_[p] →+* ℂ_[p], Continuous ε ∧ ∀ y, ε (f (π y)) = ψ y := by
    obtain ⟨Φ, rfl⟩ : ∃ Φ : Pt p _, ψ = Φ.comp π := ⟨(QuotientGroup.lift _ ψ le).comp (QuotientGroup.quotientKerEquivOfSurjective π sπ).symm.toMonoidHom,
      MonoidHom.ext fun y => congrArg (QuotientGroup.lift _ ψ le) ((QuotientGroup.quotientKerEquivOfSurjective π sπ).symm_apply_apply y).symm⟩
    obtain ⟨E, hE⟩ := exists_evaluation_universalCharacter uf
    have := hE Φ ((cπ.isClosedMap.isQuotientMap cπ sπ).continuous_iff.2 c)
    exact ⟨E Φ, this.1, fun y => this.2 _⟩
  have θ0 : ε (.X ()) ≠ 0 := fun o => n1 (MonoidHom.ext fun y => (hε y).symm.trans (mem_closed_subgroup_of_generators_mem₄ uf (ε.toMonoidHom.comp f).ker (isClosed_eq (cε.comp uf.2.2.2.1) continuous_const)
    (fun j => (congrArg ε (uf.2.2.2.2.1 j)).trans (by simp [o])) _))
  rw [← hε]
  obtain rfl : ψ = (ε.comp σ).toMonoidHom.comp χ := MonoidHom.ext fun y => (hε y).symm.trans (congrArg ε (hσ y).symm)
  obtain ⟨q, K, b, ζ, k1, k2, k3, -, -, B⟩ := co _ ε cε θ0
  rw [q] at k2
  have aK : ∀ c, A (Submodule.Quotient.mk c) = Submodule.Quotient.mk (K c) := fun c => let ⟨_, v, w⟩ := on c; w.trans (congrArg _ (Subtype.ext (v.trans (k1 c).symm)))
  have pw : ∀ (m : ℕ) c, ((A - ε (f (π t)) • 1) ^ m) (Submodule.Quotient.mk c) = Submodule.Quotient.mk (((K - ε (f (π t)) • 1) ^ m) c) := fun m c => by
    induction m with
    | zero => rfl
    | succ m i => rw [pow_succ', pow_succ', Module.End.mul_apply, i, LinearMap.sub_apply, aK]; rfl
  refine ⟨M, LinearMap.ext ((Submodule.Quotient.mk_surjective _).forall.2 fun c => (pw M c).trans ((Submodule.Quotient.mk_eq_zero _).2 ?_))⟩
  obtain ⟨g, hg⟩ := B (((K - ε (f (π t)) • 1) ^ M) c)
  rw [coords_sub_smul_one_pow_eq_mulVec _ k2, ← mapMatrix_sub_smul_one_pow, hM, map_zero, zero_mulVec] at hg
  rw [hg.trans ((congrArg (· + g • ζ) (Finset.sum_eq_zero fun j _ => zero_smul ℂ_[p] (b j))).trans (zero_add _))]
  refine Submodule.mem_span_singleton.2 ⟨g / ε (.X ()), funext fun y => ?_⟩
  rw [Pi.smul_apply, ← k3, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ θ0]
  rfl
theorem formalLine_statement_of (_ : LogarithmsOnPolynomialFunctions) (_ : P.CocyclesFromFoxValues) : OneRootOnLine := formalLine_statement_holds
end ProPGrothendieck.SO.F
