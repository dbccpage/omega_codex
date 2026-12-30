import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne.NeatLevel
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.CharacterCase.GlobalRankOne
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc Op
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K]
  {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Loc.Model 𝔈 (𝒦 v)} {𝔭 : Periods Q} (X : Op.Frame Q K 𝒦)

instance : Unique Weight.one.d := inferInstanceAs (Unique Unit)

theorem rep_one (a) : X.rep .one a = 1 := by
  have h (g : GL (Fin 1) ℂ_[p]) (x y) : Weight.one.rep g x y = 1 := by
    change ((g.det ^ (0 : ℤ) : ℂ_[p]ˣ) : ℂ_[p]) * evalMat g.1 1 = 1
    simp
  ext x y
  simp [Op.Frame.rep, Weight.twist, Weight.tens, h]
  exact (if_pos (Subsingleton.elim x y)).symm

def Φ₀ {F : PField p} (g : GL (Fin 1) F) : ℂ_[p] := if ‖g.1 0 0‖ = 1 then 1 else 0

theorem isCc_Φ₀ (F : PField p) [FiniteDimensional ℚ_[p] F] : IsCc (Φ₀ (F := F)) := by
  have := FiniteDimensional.proper ℚ_[p] F
  have r (A : Type) [NormedField A] : R1Space (GL (Fin 1) A) := T2Space.r1Space
  have := r F
  have s := C.Rec.LF.isSchwartz_onUnits₂ (K := F) (p := p) (η := 1) (by simp)
  refine ⟨?_, .intro ((Units.isEmbedding_val₀.isInducing.isCompact_preimage' (isCompact_sphere (0 : F) 1)
    fun x h => (ne_zero_of_mem_unit_sphere ⟨x, h⟩).isUnit).image (f := GeneralLinearGroup.scalar (Fin 1))
    (Continuous.units_map _ (continuous_pi fun _ => continuous_id).matrix_diagonal)) fun g h => if_neg fun e => h ⟨g.det, by simpa using e, ?_⟩⟩
  · convert s.1.comp_continuous ((Units.continuous_val (M := Matrix (Fin 1) (Fin 1) F)).matrix_elem 0 0)
    exact funext fun g => if_congr .rfl inv_one.symm rfl
  · exact Units.ext <| Matrix.ext fun i j => by rw [Fin.eq_zero i, Fin.eq_zero j]; exact det_fin_one g.1

theorem norm_π (v) (g : FiniteAdelicGeneralLinear₂ K 1) : ‖X.π v (g.1 0 0)‖ = 1 ↔ ‖cg (X.pl v) g‖ = 1 := by
  have lt x : ‖X.iso v x‖ < 1 ↔ ‖x‖ < 1 := by
    simp only [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, ← map_pow]
    rw [← map_zero (X.iso v)]; exact (X.homeo v).isInducing.tendsto_nhds_iff.symm
  have e {F : Type} [NormedField F] {x : F} (h : x ≠ 0) : ‖x‖ = 1 ↔ ¬ ‖x⁻¹‖ < 1 ∧ ¬ ‖x‖ < 1 := by
    rw [not_lt, not_lt, norm_inv, one_le_inv₀ (norm_pos_iff.2 h), le_antisymm_iff]
  have g0 := ((Group.isUnit g).map (cg (X.pl v))).ne_zero
  rw [X.π_eq, ← cg_eq, e g0, e ((map_ne_zero (X.iso v)).2 g0), ← map_inv₀, lt, lt]

theorem exists_tame_part_eq_one_map_eq (b : ∀ v, GL (Fin 1) (𝒦 v)) : ∃ β : FiniteAdelicGeneralLinear₂ K 1, part (tame p K) β = 1 ∧ ∀ v, β.map (X.π v) = b v := by
  classical
  have (w : RamanujanSelberg.Pl K) : ∃ x ≠ 0, (w ∉ Set.range X.pl → x = 1) ∧ ∀ v (y : FiniteAdeles₈ K), X.pl v = w → y w = x → X.π v y = (b v).1 0 0 := by
    by_cases h : w ∈ Set.range X.pl
    · obtain ⟨v, rfl⟩ := h
      refine ⟨(X.iso v).symm ((b v).1 0 0), by simpa using (b v).det_ne_zero, by simp, fun u y e h => ?_⟩
      obtain rfl := X.pl.injective e
      simp [X.π_eq, h]
    · exact ⟨1, one_ne_zero, fun _ => rfl, fun v _ e => (h ⟨v, e⟩).elim⟩
  choose x x0 x1 x2 using this
  obtain ⟨y, hy⟩ := exists_idele x x0 ((Set.finite_range X.pl).eventually_cofinite_notMem.mono fun w h => by simp [x1 w h])
  refine ⟨GeneralLinearGroup.scalar _ y, cg_ext fun w => ?_, fun v => Units.ext <| Matrix.ext fun i j => ?_⟩
  · rw [cg_part, map_one, ite_eq_right_iff, cg_eq]; exact fun h => (hy w).trans (x1 w (by simpa [X.range_place]))
  · rw [Fin.eq_zero i, Fin.eq_zero j]; exact x2 _ v y rfl (hy _)

open Classical in
theorem exists_std (A : Aux p K) : ∃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K 1)) (hU : IsNeat U), (X.level .one hU 1).IsStd p A.S 1 ∧ ∀ b : ∀ v, GL (Fin 1) (𝒦 v),
    ∃ β, X.cor .one (U := U) 1 (fun v g => Φ₀ (b v * g * 1)) = fun a => if β * a ∈ U then 1 else 0 := by
  obtain ⟨q, hq, -⟩ := A.supp
  obtain ⟨r, r0, U, hU, m⟩ := exists_level q
  have pt T u (h : u ∈ U) : part (K := K) T u ∈ U := by
    simp only [m, cg_part] at h ⊢
    exact ⟨fun w => by split_ifs <;> simp [h.1], by split_ifs <;> simp [h.2, r0]⟩
  refine ⟨U, hU, ⟨fun u h w => (cpt_mem_KO_iff_norm_eq_one w u).2 (((m u).1 h).1 w), pt, fun a h => ⟨⟨_, (m _).2 ?_⟩, rfl, rfl⟩, .const _,
    fun u _ => congrArg ((1 : ℂ_[p]) • ·) (rep_one X u.1)⟩, fun b => ?_⟩
  · simp only [cg_part, cpt_mem_KO_iff_norm_eq_one] at h ⊢
    exact ⟨fun w => by split_ifs <;> simp [h], by simpa [hq]⟩
  obtain ⟨β, β1, β2⟩ := exists_tame_part_eq_one_map_eq X b
  refine ⟨β, funext fun a => ?_⟩
  have nb a : nebentypusIndicator U (1 : U →* ℂ_[p]ˣ) a = if a ∈ U then 1 else 0 := by simp [nebentypusIndicator, Function.extend]
  rw [Op.Frame.cor, show part (tame p K) a = part (tame p K) (β * a) by rw [map_mul, β1, one_mul]]
  simp only [← β2, ← map_mul, mul_one, rep_one, nb, Φ₀, Fintype.prod_boole, ite_zero_mul_ite_zero, ite_smul, one_smul, zero_smul]
  refine if_congr ⟨fun ⟨h, k⟩ => ?_, fun h => ⟨pt _ _ h, fun v => (norm_π X v _).2 (((m _).1 h).1 _)⟩⟩ rfl rfl
  simp only [m, cg_part, if_pos (A.sub hq)] at h ⊢
  refine ⟨fun w => ?_, h.2⟩
  by_cases t : w ∈ tame p K; · simpa only [if_pos t] using h.1 w
  obtain ⟨v, rfl⟩ := X.range_place.ge t
  exact (norm_π X v _).1 (k v)

theorem gl_comm {R : Type} [CommRing R] (a b : GL (Fin 1) R) : a * b = b * a :=
  Units.ext <| Matrix.ext fun i j => by simp [Fin.eq_zero i, Fin.eq_zero j, mul_apply, mul_comm]

def η₀ : AdelicCochain K 1 ℂ_[p] (AllEmbeddings 𝒦 → Weight.one.d) := fun s _ _ => if s.length = 1 then 1 else 0

theorem cob_z {I A : Type} [AddCommGroup A] {c : List I → A} (h : ∀ s, c s = 0) (s) : Z.K.cob c s = 0 := by
  obtain rfl := funext h
  induction s <;> simp [Z.K.cob, *]

theorem isClass {U} (hU : IsNeat U) : IsClass (X.level .one hU 1).IsCo (fun _ => 1 - .X) η₀ where
  mem := ⟨rfl, fun _ _ _ => by ext; simp [η₀], fun u s a => by
    change _ = _ ᵥ* ((1 : ℂ_[p]) • X.rep .one u.1)
    rw [rep_one, one_smul, vecMul_one]; rfl⟩
  deg s h := funext₂ fun _ _ => if_neg (by simpa [Op.low] using h)
  closed := by
    ext s a i
    obtain _ | ⟨x, _ | ⟨y, _ | ⟨z, s⟩⟩⟩ := s <;> simp [Z.K.cob, η₀]
    rw [cob_z fun _ => by ext; simp [η₀]]; rfl
  eig := .of_forall fun w ϖ _ j hj => ⟨1, 0, ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => by simp⟩, by
    have o (y : GL (Fin 1) (w.adicCompletion K)) : MulAction.orbit (RamanujanSelberg.KO w 1) (y : _ ⧸ RamanujanSelberg.KO w 1) = {(y : _ ⧸ RamanujanSelberg.KO w 1)} :=
      Set.range_eq_singleton fun g => (congrArg _ (gl_comm g.1 y)).trans (QuotientGroup.mk_mul_of_mem y g.2)
    ext s a i
    rw [cob_z (c := 0) fun _ => rfl]
    interval_cases j <;> simp [Z.K.cob, sph, o, eigen, η₀, Polynomial.coeff_one]⟩

abbrev evM (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) : MonoidAlgebra (Witt p) (FiniteAdeles₈ K)ˣ →ₐ[Witt p] ℂ_[p] := MonoidAlgebra.lift _ _ _ (toChar χ)
theorem evM_single (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) (y c) : evM χ (.single y c) = c * χ y := MonoidAlgebra.lift_single ..

theorem not_dvd_norm {w : RamanujanSelberg.Pl K} (h : w ∈ tame p K) : ¬ p ∣ Ideal.absNorm w.asIdeal := fun d => by
  letI := Ideal.Quotient.field w.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := 𝓞 K ⧸ w.asIdeal) p d
  have := addOrderOf_nsmul_eq_zero x
  rw [hx, nsmul_eq_mul] at this
  obtain e | rfl := mul_eq_zero.1 this
  exacts [h (Ideal.Quotient.eq_zero_iff_mem.1 e), hp.1.ne_one (by simpa using hx.symm)]

theorem values_one (Z : Zeta F 1 𝔭 X) {A : Aux p K} {U : Subgroup (FiniteAdelicGeneralLinear₂ K 1)} {hU : IsNeat U} [DecidablePred (· ∈ U)] (std : (X.level .one hU 1).IsStd p A.S 1) {s χ f f'}
    (tw : Op.IsTwist p A.S (toChar χ)) (cr : X.IsCrit s .one χ f f') {b : ∀ v, GL (Fin 1) (𝒦 v)} {β}
    (hβ : X.cor .one (U := U) 1 (fun v g => Φ₀ (b v * g * 1)) = fun a => if β * a ∈ U then 1 else 0) (hf : ∀ w, (eulerAt K f w).map Q.ι = 1 - .X) :
    Z.std A (U := U) 1 (toChar χ) (X.t F s .one χ fun v g => Φ₀ (b v * g * 1)) η₀ [1] 1 default = (Z.sign s : ℤ) * 𝔭.value s A f' := by
  obtain ⟨θ, hθ, E⟩ := Z.values s .one A U hU 1 std χ tw f f' cr (fun v g => Φ₀ (b v * g * 1)) (fun v => (LocalModelProperties.isCc_translate (isCc_Φ₀ (𝒦 v)) (b v) 1 :)) (by
    rw [hβ]
    have : R1Space (FiniteAdelicGeneralLinear₂ K 1) := @_root_.instR1Space _ _ (IsTopologicalGroup.regularSpace _)
    refine ⟨.intro ((Homeomorph.mulLeft β).isCompact_preimage.2 hU.compact) fun _ h => if_neg h, fun (u u' : U) x => ?_⟩
    change (1 : ℂ_[p]) • X.rep .one u'.1 * _ * (1 : ℂ_[p]) • X.rep .one u.1 = _
    simp only [rep_one, one_smul, one_mul, mul_one]
    exact if_congr (by rw [gl_comm u.1, ← mul_assoc, ← mul_assoc, U.mul_mem_cancel_right u'.2, U.mul_mem_cancel_right u.2]) rfl rfl)
    η₀ (by simpa only [hf] using isClass X hU)
  have hk : hecke U (X.cor .one (U := U) 1 fun v g => Φ₀ (b v * g * 1)) η₀ = η₀ := funext₂ fun s a => by
    have e (x : FiniteAdelicGeneralLinear₂ K 1 ⧸ U) : β * x.out ∈ U ↔ x = (β⁻¹ : FiniteAdelicGeneralLinear₂ K 1) := by conv_rhs => rw [← x.out_eq', eq_comm, QuotientGroup.eq, inv_inv]
    rw [hβ, hecke, finsum_eq_single _ ((β⁻¹ : FiniteAdelicGeneralLinear₂ K 1) : _ ⧸ U) fun x h => by simp only [e, h, if_false, vecMul_zero]]
    simp only [e, if_true, vecMul_one]; rfl
  rw [hk] at E
  generalize Z.std A (U := U) 1 (toChar χ) (X.t F s .one χ fun v g => Φ₀ (b v * g * 1)) η₀ = t at E
  simpa [ArtinSoluble.Z.K.cob, hθ.nil, η₀, sub_eq_zero] using (congrFun₃ E [1] 1 default).symm

theorem value_one (ε : ℤˣ) {A : Aux p K} {s χ f f' ϖ} (tw : Op.IsTwist p A.S (toChar χ)) (cr : X.IsCrit s .one χ f f')
    (hf : ∀ w, (eulerAt K f w).map Q.ι = 1 - .X) (hq : (eulerAt K f' A.q').map Q.ι = 1 - .C (χ ϖ : ℂ_[p]) * .X) :
    -((ε : ℤ) : ℂ_[p]) * Ideal.absNorm A.q'.asIdeal * (χ ϖ / χ (Op.up K (𝔭.b s))) * ((ε : ℤ) * 𝔭.value s A f') =
      (1 - Ideal.absNorm A.q'.asIdeal * χ ϖ) * Op.Val Q.ι (𝔭.Ω s) f' {g | ∀ w ∈ f'.wt g, 1 ≤ w} (Op.above p A.S) := by
  have cen : IsCentral Q.ι f' χ := ⟨fun x => Units.ext (tw.global x), cr.twist.mono fun w h ϖ u => by
    have := congrArg (·.coeff 1) (h ϖ u)
    simp [hf, Polynomial.coeff_one] at this
    simp [eigen, cr.wt'.2.1, this]⟩
  have N0 : (Ideal.absNorm A.q'.asIdeal : ℂ_[p]) ≠ 0 := by simp [Ideal.absNorm_eq_zero_iff, A.q'.ne_bot]
  have hs : Q.ι (DualHeckeEulerFactor A.q' (eulerAt K f' A.q')) = ((Ideal.absNorm A.q'.asIdeal : ℂ_[p])⁻¹ - χ ϖ) / -χ ϖ := by
    generalize eulerAt K f' A.q' = H at hq
    have d : H.natDegree = 1 := by rw [← Polynomial.natDegree_map Q.ι, hq]; compute_degree!
    have c n := (Polynomial.coeff_map Q.ι n).symm.trans (congrArg (·.coeff n) hq)
    rw [DualHeckeEulerFactor, Polynomial.eq_X_add_C_of_natDegree_le_one (H.reverse_natDegree_le.trans d.le), Polynomial.coeff_reverse, Polynomial.coeff_reverse, Polynomial.leadingCoeff, d]
    simp [c, Polynomial.coeff_one, sub_eq_add_neg]
  rw [Periods.value, (Classical.epsilon_spec ⟨_, cen⟩).unique cen, hs]
  obtain e | e := Int.units_eq_one_or ε <;> rw [e] <;> push_cast <;> field_simp

theorem hs_congr {I : Type} {f g : I → ℂ_[p]} {a b} (h : HasSum f a) (e : ∀ i, f i = g i) (k : a = b) : HasSum g b := funext e ▸ k ▸ h

theorem exists_core (Z : Zeta F 1 𝔭 X) (A : Aux p K) (s : Bool) (ϖ : (FiniteAdeles₈ K)ˣ) : ∃ μ : Pole p (Op.Idx F 1) → MonoidAlgebra (Witt p) (FiniteAdeles₈ K)ˣ,
    ∀ χ f f', Op.IsTwist p A.S (toChar χ) → (∀ y, ‖(χ y : ℂ_[p]) ^ 2 - 1‖ < 1) → X.IsCrit s .one χ f f' → (∀ w, (eulerAt K f w).map Q.ι = 1 - .X) →
      (eulerAt K f' A.q').map Q.ι = 1 - .C (χ ϖ : ℂ_[p]) * .X → ∀ b : ∀ v, GL (Fin 1) (𝒦 v),
      HasSum (fun α => evM χ (μ α) * X.t F s .one χ (fun v g => Φ₀ (b v * g * 1)) α default default)
        ((1 - Ideal.absNorm A.q'.asIdeal * χ ϖ) * Op.Val Q.ι (𝔭.Ω s) f' {g | ∀ w ∈ f'.wt g, 1 ≤ w} (Op.above p A.S)) := by
  classical
  obtain ⟨U, hU, std, cor⟩ := exists_std X A
  obtain ⟨V, hV⟩ := exists_cond (p := p) A.finite (hp.1.prime.not_dvd_finsetProd (S := A.finite.toFinset) fun w h => not_dvd_norm (w := w) (A.sub (by simpa using h)))
    fun w h => by rw [Nat.cast_prod]; exact Ideal.prod_mem _ (A.finite.mem_toFinset.2 h) (Ideal.absNorm_mem _)
  have reg : IsReg A.cut A.S (A.fn (1 : U →* (Witt p)ˣ)) := Level.IsStd.isReg (L := (⟨U, hU, 1⟩ : Level K 1 (Witt p) Unit))
    ⟨std.le, std.prod, fun a h => (std.full a h).imp fun _ h => ⟨h.1, rfl⟩, .const _, by simp⟩
  obtain ⟨n, c, s', τ, a', len, hc⟩ := exists_cap_eq (Z.fund U) [1]
  choose l y m hm using fun i => Z.exists_coef_eq reg V 1 (a' i)
  refine ⟨fun α => .single (ϖ / Op.up K (𝔭.b s)) (-(Z.sign s : ℤ) * Ideal.absNorm A.q'.asIdeal) * ∑ i, c i • ∑ j, .single (y i j) (m i j (τ i) α),
    fun χ f f' tw sm cr hf hq b => ?_⟩
  obtain ⟨β, hβ⟩ := cor b
  have nl : Null (X.t F s .one χ fun v g => Φ₀ (b v * g * 1)) := null_tprod fun _ => Loc.Model.null_t
  have E := values_one X Z std tw cr hβ hf
  generalize (X.t F s .one χ fun v g => Φ₀ (b v * g * 1)) = t at E nl
  rw [Zeta.std, Zeta.op, hc] at E
  simp only [Finset.sum_apply, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_unique, η₀, len, List.length_singleton, if_true, one_mul] at E
  have H := hasSum_sum (s := .univ) fun i _ =>
    (Pi.hasSum.1 (Pi.hasSum.1 (Z.hasSum_ker (φ := A.fn (U := U) 1) std.isReg tw.ray nl (τ i) 1 (a' i)) default) default).const_smul (c i)
  rw [E] at H
  refine hs_congr
    (H.mul_left (-((Z.sign s : ℤ) : ℂ_[p]) * Ideal.absNorm A.q'.asIdeal * (χ ϖ / χ (Op.up K (𝔭.b s))))) (fun α => ?_) ?_
  · have this i := hm i ℂ_[p] (Algebra.ofId _ _) (toChar χ) (fun u h x => by
      rw [map_mul, hV (toChar χ) (Units.continuous_val.comp χ.continuous) sm u h, mul_one]) (τ i) α
    rw [show Algebra.ofId (Witt p) ℂ_[p] ∘ A.fn (U := U) 1 = A.fn (U := U) 1 from (A.map_fn (Witt p).subtype 1).trans (by rw [MonoidHom.comp_one])] at this
    simp only [map_mul, map_sum, map_zsmul, evM_single, this]
    rw [mul_assoc _ (∑ i, _), Finset.sum_mul]
    refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_mul_assoc]
    exact congrArg (fun x => c i • (x * t α default default)) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  exact value_one X (Z.sign s) tw cr hf hq
end ArtinSoluble.L.CharacterCase.GlobalRankOne
