import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.Automorphisms.LayerScalar
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CharacterExtension.CyclotomicIntegers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime]
theorem sum_characters_orthogonality {A : Type} [CommGroup A] [Finite A] : ∃ _ : Fintype (A →* ℂ_[p]ˣ), ∀ a, (a = 1 → ∑ j : A →* ℂ_[p]ˣ, (j a).1 = Nat.card A) ∧ (a ≠ 1 → ∑ j : A →* ℂ_[p]ˣ, (j a).1 = 0) := by
  have : NeZero (Monoid.exponent A : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have c := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A ℂ_[p]
  have := Nat.finite_of_card_ne_zero (c ▸ Nat.card_pos.ne')
  let := Fintype.ofFinite (A →* ℂ_[p]ˣ)
  refine ⟨this, fun a => ⟨fun e => by simp [e, ← c], fun n => sum_hom_units_eq_zero (G := A →* ℂ_[p]ˣ) ⟨⟨fun j => (j a).1, rfl⟩, fun _ _ => rfl⟩ fun z => ?_⟩⟩
  obtain ⟨j, m⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A ℂ_[p] n
  exact m (Units.ext (DFunLike.congr_fun z j))
theorem exists_elem_of_character_values_finite_order (hg : TorsionUnitsOfGroupRing) (hp : p ≠ 2) {A : Type} [CommGroup A] [Fintype A] (a : IsPGroup p A) (f : A → ℤ_[p]) (n : ℕ) (h : ∀ j : A →* ℂ_[p]ˣ, (∑ ω, j ω * zC p (f ω)) ^ p ^ n = 1) :
    ∃ b, ∀ j : A →* ℂ_[p]ˣ, ∑ ω, j ω * zC p (f ω) = j b := by
  classical
  obtain ⟨_, o⟩ := sum_characters_orthogonality (p := p) (A := A)
  let L (j : A →* ℂ_[p]ˣ) := MonoidAlgebra.liftNCRingHom (zC p) ((Units.coeHom _).comp j) fun _ _ => .all _ _
  have l : ∀ j, L j (∑ ω, .single ω (f ω)) = ∑ ω, j ω * zC p (f ω) := fun j => by simp [L, mul_comm]
  have k : ∀ b u, ∑ j, j b⁻¹ * L j u = Nat.card A * zC p (u.coeff b) := fun b u => by
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v s t => simp only [map_add, mul_add, Finset.sum_add_distrib, s, t, MonoidAlgebra.coeff_add, Finsupp.add_apply]
    | single ω r =>
      have : ∀ j, j b⁻¹ * L j (.single ω r) = j (b⁻¹ * ω) * zC p r := fun j => by simp [L]; ring
      simp only [this, ← Finset.sum_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with e
      · rw [(o _).1 (by simp [e])]
      · rw [(o _).2 (by simpa [inv_mul_eq_one, eq_comm] using e)]; simp
  obtain ⟨b, e⟩ := hg p A (∑ ω, .single ω (f ω)) n hp a (MonoidAlgebra.coeff_injective (Finsupp.ext fun b => Subtype.ext ((algebraMap ℚ_[p] ℂ_[p]).injective
    (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := A)).ne') ((k b _).symm.trans (.trans (by simp only [map_pow, l, h, map_one]) (k b 1)))))))
  exact ⟨b, fun j => by rw [← l, e]; simp [L]⟩
theorem map_eq_one_of_pow_eq_one_of_not_dvd {I R : Type} [CommRing R] (e : MvPowerSeries I ℤ_[p] →+* R) {s} (s1 : constantCoeff s = 1) {m : ℕ} (c : ¬ p ∣ m) (h : e s ^ m = 1) : e s = 1 := by
  have u : IsUnit (∑ i ∈ Finset.range m, s ^ i) := isUnit_iff_constantCoeff.2 (by
    simpa [s1, PadicInt.isUnit_iff] using (Fact.out : p.Prime).coprime_iff_not_dvd.2 c)
  have := congrArg e (geom_sum_mul s m)
  rwa [map_sub, map_pow, h, map_one, sub_self, map_mul, (u.map e).mul_right_eq_zero, map_sub, map_one, sub_eq_zero] at this
theorem centralizerDescentStep_of (hg : TorsionUnitsOfGroupRing) : CentralizerDescentStep := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG E _ _ _ _ κ M O O' h x χ _ _ cr _ _ u _ ir c ce hc fo U le cu cm
  classical
  obtain ⟨s, s1, hs⟩ := exists_scalar_on_layer p Q g a b G hp pp sf inn hG O h x χ c cr u ir ce hc
  obtain ⟨-, f2, f3, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨n, n0, fo⟩ := fo U cu
  obtain ⟨n, m, pm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0 p (Fact.out : p.Prime).ne_one
  have nU : U.Normal := ⟨fun y m q => cu.2 _ (hG _ (inn ⟨q, rfl⟩)).1 y m⟩
  have o : IsOpen (U.subgroupOf O : Set O) := cu.1.preimage continuous_subtype_val
  obtain ⟨e, ix⟩ := proP_of_isOpen_subgroup₅ pp cr.1 _ o inferInstance
  have i0 : (U.subgroupOf O).index ≠ 0 := ix ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have cm' : ∀ y z : O, y * z * y⁻¹ * z⁻¹ ∈ U.subgroupOf O := fun y z => cm (Subgroup.commutator_mem_commutator y.2 z.2)
  let : CommGroup (O ⧸ U.subgroupOf O) := ⟨QuotientGroup.mk_surjective.forall₂.2 fun y z => commutatorElement_eq_one_iff_mul_comm.1 ((QuotientGroup.eq_one_iff _).2 (cm' y z))⟩
  have := Nat.finite_of_card_ne_zero i0
  have := Fintype.ofFinite (O ⧸ U.subgroupOf O)
  have := QuotientGroup.discreteTopology o
  let ψ (j : O ⧸ U.subgroupOf O →* ℂ_[p]ˣ) : O →* ℂ_[p] := ((Units.coeHom _).comp j).comp (QuotientGroup.mk' _)
  have kψ : ∀ j, U.subgroupOf O ≤ (ψ j).ker := fun j y m => by simp [ψ, (QuotientGroup.eq_one_iff y).2 m]
  choose ev cv ee using fun j => show ∃ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev ∧ ev.toMonoidHom.comp χ = ψ j by
    obtain ⟨ev, ce, he⟩ := f3 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp (ψ j)) (TrivSqZeroExt.continuous_inl.comp
      ((continuous_of_discreteTopology (f := (Units.coeHom _).comp j)).comp QuotientGroup.continuous_mk))
    exact ⟨(TrivSqZeroExt.fstHom ℂ_[p] ℂ_[p] ℂ_[p]).toRingHom.comp ev, TrivSqZeroExt.continuous_fst.comp ce, MonoidHom.ext fun y => congrArg TrivSqZeroExt.fst (DFunLike.congr_fun he y)⟩
  have ex : ∀ j i, ev j (1 + X i) = ψ j (x i) := fun j i => u.2.2.2 i ▸ DFunLike.congr_fun (ee j) (x i)
  replace hs : ∀ j, ∀ z ∈ ContinuousTwistedCocycles (ψ j), ∀ y y' : O, y' = c y → y.1 ∈ U → z y' = ev j s * z y := fun j z m y y' e o =>
    hs _ (cv j) z (ee j ▸ m) y y' e ((DFunLike.congr_fun (ee j) y).trans (kψ j o))
  have cc := SurfaceActionWeightCriterion.continuous_zC.comp (WithPiTopology.continuous_constantCoeff (σ := Fin h ⊕ Fin h) ℤ_[p])
  obtain ⟨f, hf⟩ := t2_dec (fun i => (x i : O ⧸ U.subgroupOf O)) s
  replace hf : ∀ j, ∑ ω, j ω * zC p (constantCoeff (f ω)) = ev j s := fun j => (hf _ ((zC p).comp constantCoeff) _ ((Units.coeHom _).comp j) cc (cv j) fun i => by rw [ex]; simp [ψ]).symm
  obtain ⟨q, hq⟩ := exists_elem_of_character_values_finite_order hg hp (IsPGroup.of_card ix) (fun ω => constantCoeff (f ω)) n fun j => by
    rw [hf, ← map_pow]
    refine map_eq_one_of_pow_eq_one_of_not_dvd _ (by simp [s1]) pm ?_
    rw [map_pow, ← pow_mul]
    by_cases z : ∀ i, ev j (X i) = 0
    · simp [continuous_eval_mvPowerSeries_ext (e' := (zC p).comp constantCoeff) (cv j) cc fun i => by simp [z], s1]
    obtain ⟨i, z⟩ := not_forall.1 z
    obtain ⟨w, i', w1, w2⟩ := exists_orthogonal_minor_eq_sq u.2.1.1 (ev j ∘ X) i
    obtain ⟨d, k, rfl⟩ := (f2 _ _ (cv j) w).1 w1
    rw [ee] at k
    obtain ⟨l, l1, l2⟩ := exists_extension_of_continuous_additive₂ cu.1 (f := fun y => d (Subgroup.inclusion le y)) ((mem_continuousTwistedCocycles_iff₂.1 k).1.comp (continuous_inclusion le)) fun y z => by
      rw [map_mul, (mem_continuousTwistedCocycles_iff₂.1 k).2, kψ j y.2, one_mul]
    have it : ∀ t, ∀ y ∈ U, l ((c ^ t) y) = ev j s ^ t * l y := fun t => by
      induction t with
      | zero => simp
      | succ t ih => exact fun y o => by rw [pow_succ, MulAut.mul_apply, ih _ (cu.2 _ ce.1 _ o), l2 ⟨_, cu.2 _ ce.1 _ o⟩, l2 ⟨_, o⟩, hs j d k ⟨y, le o⟩ _ rfl o, pow_succ, mul_assoc]; rfl
    refine (left_eq_mul₀ ?_).1 (((congrFun (fo l l1) _).symm.trans (it _ _ (cm' (x i) (x i')))).trans (mul_comm _ _))
    have t := (mem_continuousTwistedCocycles_iff₂.1 k).2 (x i * x i' * (x i)⁻¹ * (x i')⁻¹) (x i')
    rw [inv_mul_cancel_right, twistedCocycle_conj₂ k, kψ j (cm' _ _), ← ex, ← ex, map_add, map_add, map_one] at t
    refine (l2 ⟨_, cm' _ _⟩).trans_ne fun o => pow_ne_zero 2 z ?_
    rw [show d (_ * _) = 0 from o] at t
    simp only [Function.comp] at w2
    linear_combination t - w2
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨q, q.2, fun l ho y => ?_⟩
  by_cases yU : y ∈ U
  swap
  · rw [ho.2.1 _ fun o => yU (by simpa using cu.2 c⁻¹ (ce.1.continuous_symm_of_equiv_compact_to_t2 (f := c.toEquiv)) _ o), ho.2.1 _ fun o => yU (by simpa [mul_assoc] using nU.conj_mem _ o q⁻¹)]
  obtain ⟨_, or⟩ := sum_characters_orthogonality (p := p) (A := O ⧸ U.subgroupOf O)
  obtain ⟨d, k, t, w⟩ := sh_holds O ℂ_[p] (U.subgroupOf O) _ 1 ψ (.mk0 _ (Nat.cast_ne_zero.2 i0)) o continuous_const rfl i0 kψ
    (fun y => ⟨fun m => (or y).1 ((QuotientGroup.eq_one_iff y).2 m), fun m => (or y).2 (mt (QuotientGroup.eq_one_iff y).1 m)⟩) (fun y => l y)
    (mem_continuousTwistedCocycles_iff₂.2 ⟨ho.1.comp (continuous_subtype_val.comp continuous_subtype_val), fun y z => by simpa using ho.2.2 _ y.2 _ z.2⟩)
  simp only [one_mul] at k
  refine (w ⟨⟨_, le (cu.2 _ ce.1 _ yU)⟩, cu.2 _ ce.1 _ yU⟩).trans (.trans (congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)) (w ⟨q * ⟨y, le yU⟩ * q⁻¹, nU.conj_mem _ yU q⟩).symm)
  rw [hs j _ (k j) ⟨y, le yU⟩ _ rfl yU, twistedCocycle_conj₂ (k j), kψ j (x := ⟨y, le yU⟩) yU, ← hf, hq, sub_self, mul_zero, add_zero]
  rfl
end ProPGrothendieck.IR
