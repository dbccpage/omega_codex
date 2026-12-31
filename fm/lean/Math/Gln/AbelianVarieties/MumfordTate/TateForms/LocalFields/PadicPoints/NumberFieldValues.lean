import Gln.AbelianVarieties.MumfordTate.TateForms.LocalFields.PadicPoints.Defs

open Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N t s p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {k : IntermediateField ℚ_[p] ℂ_[p]}

theorem coeff_natCast_mul_mvPowerSeries (d : ℕ) (x : MvPowerSeries (Fin n) ℂ_[p]) (β) :
    MvPowerSeries.coeff β ((d : MvPowerSeries (Fin n) ℂ_[p]) * x) = d * MvPowerSeries.coeff β x := by
  rw [← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])), MvPowerSeries.coeff_C_mul]

theorem mvPowerSeries_natCast_mul_left_cancel {x y : MvPowerSeries (Fin n) ℂ_[p]} {d : ℕ} (hd : d ≠ 0)
    (e : (d : MvPowerSeries (Fin n) ℂ_[p]) * x = d * y) : x = y := by
  ext β
  have := congrArg (MvPowerSeries.coeff β) e
  rw [coeff_natCast_mul_mvPowerSeries, coeff_natCast_mul_mvPowerSeries] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hd) this

def luvext_c (h : Std Φ K l) (X : Tow Φ K N) (f : TowerCoordinateSubring X) : ℕ := Classical.choose (sk_clear h X f.2)
theorem denominator_ne_zero₂ (h : Std Φ K l) (X : Tow Φ K N) (f : TowerCoordinateSubring X) : luvext_c h X f ≠ 0 :=
  (Classical.choose_spec (sk_clear h X f.2)).1
theorem denominator_mul_mem (h : Std Φ K l) (X : Tow Φ K N) (f : TowerCoordinateSubring X) : (luvext_c h X f : BaseFunction Φ) * f.1 ∈ X.S :=
  (Classical.choose_spec (sk_clear h X f.2)).2

def extendedTaylorSeries (h : Std Φ K l) (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) (f : TowerCoordinateSubring X) : MvPowerSeries (Fin n) ℂ_[p] :=
  MvPowerSeries.C ((luvext_c h X f : ℂ_[p])⁻¹) * X.tay h.fam φ ⟨_, denominator_mul_mem h X f⟩

theorem denominator_mul_extendedTaylorSeries (h : Std Φ K l) (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) (f : TowerCoordinateSubring X) :
    (luvext_c h X f : MvPowerSeries (Fin n) ℂ_[p]) * extendedTaylorSeries h X φ f = X.tay h.fam φ ⟨_, denominator_mul_mem h X f⟩ := by
  rw [extendedTaylorSeries, ← mul_assoc, ← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])), ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (denominator_ne_zero₂ h X f)), map_one, one_mul]

theorem taylor_natCast_mul (h : Std Φ K l) (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) (d : ℕ) (f : X.S) {q : X.S}
    (e : q.1 = (d : BaseFunction Φ) * f.1) : X.tay h.fam φ q = (d : MvPowerSeries (Fin n) ℂ_[p]) * X.tay h.fam φ f := by
  have : q = (d : X.S) * f := Subtype.ext (by rw [e]; simp)
  rw [this, map_mul, map_natCast]

theorem luvext_key (h : Std Φ K l) (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) (f : TowerCoordinateSubring X) {d : ℕ} (hd : d ≠ 0)
    (hm : (d : BaseFunction Φ) * f.1 ∈ X.S) : (d : MvPowerSeries (Fin n) ℂ_[p]) * extendedTaylorSeries h X φ f = X.tay h.fam φ ⟨_, hm⟩ := by
  apply mvPowerSeries_natCast_mul_left_cancel (denominator_ne_zero₂ h X f)
  have m : ((d * luvext_c h X f : ℕ) : BaseFunction Φ) * f.1 ∈ X.S := by
    have := X.S.mul_mem (natCast_mem X.S d) (denominator_mul_mem h X f)
    convert this using 1; push_cast; ring
  have e1 := taylor_natCast_mul h X φ d ⟨_, denominator_mul_mem h X f⟩ (q := ⟨_, m⟩) (by push_cast; ring)
  have e2 := taylor_natCast_mul h X φ (luvext_c h X f) ⟨_, hm⟩ (q := ⟨_, m⟩) (by push_cast; ring)
  rw [← mul_assoc, mul_comm ((luvext_c h X f : ℕ) : MvPowerSeries (Fin n) ℂ_[p]), mul_assoc, denominator_mul_extendedTaylorSeries, ← e1, e2]

theorem luvext_key1 (h : Std Φ K l) (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) (f : TowerCoordinateSubring X) (g : X.S) (e : f.1 = g.1) :
    extendedTaylorSeries h X φ f = X.tay h.fam φ g := by
  have hm : ((1 : ℕ) : BaseFunction Φ) * f.1 ∈ X.S := by rw [Nat.cast_one, one_mul, e]; exact g.2
  have := luvext_key h X φ f one_ne_zero hm
  rw [Nat.cast_one, one_mul] at this
  rw [this]; congr 1; exact Subtype.ext (by simp [e])

def extendedTaylorHom (h : Std Φ K l) (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) : TowerCoordinateSubring X →+* MvPowerSeries (Fin n) ℂ_[p] where
  toFun := extendedTaylorSeries h X φ
  map_one' := by
    rw [luvext_key1 h X φ 1 1 rfl, map_one]
  map_zero' := by
    rw [luvext_key1 h X φ 0 0 rfl, map_zero]
  map_mul' f f' := by
    obtain ⟨c, hc, hm⟩ := sk_clear h X f.2
    obtain ⟨d, hd, hm'⟩ := sk_clear h X f'.2
    have m : ((c * d : ℕ) : BaseFunction Φ) * (f * f').1 ∈ X.S := by
      have := X.S.mul_mem hm hm'; convert this using 1; push_cast; ring
    apply mvPowerSeries_natCast_mul_left_cancel (mul_ne_zero hc hd)
    show _ * extendedTaylorSeries h X φ (f * f') = _ * (extendedTaylorSeries h X φ f * extendedTaylorSeries h X φ f')
    have e : ((c * d : ℕ) : MvPowerSeries (Fin n) ℂ_[p]) * (extendedTaylorSeries h X φ f * extendedTaylorSeries h X φ f') =
        X.tay h.fam φ ⟨_, hm⟩ * X.tay h.fam φ ⟨_, hm'⟩ := by
      rw [Nat.cast_mul, mul_mul_mul_comm, luvext_key h X φ f hc hm, luvext_key h X φ f' hd hm']
    rw [luvext_key h X φ _ (mul_ne_zero hc hd) m, e, ← map_mul]
    congr 1; exact Subtype.ext (by push_cast; ring)
  map_add' f f' := by
    obtain ⟨c, hc, hm⟩ := sk_clear h X f.2
    obtain ⟨d, hd, hm'⟩ := sk_clear h X f'.2
    have m : ((c * d : ℕ) : BaseFunction Φ) * (f + f').1 ∈ X.S := by
      have := add_mem (X.S.mul_mem (natCast_mem X.S d) hm) (X.S.mul_mem (natCast_mem X.S c) hm')
      convert this using 1; push_cast; ring
    apply mvPowerSeries_natCast_mul_left_cancel (mul_ne_zero hc hd)
    show _ * extendedTaylorSeries h X φ (f + f') = _ * (extendedTaylorSeries h X φ f + extendedTaylorSeries h X φ f')
    have e : ((c * d : ℕ) : MvPowerSeries (Fin n) ℂ_[p]) * (extendedTaylorSeries h X φ f + extendedTaylorSeries h X φ f') =
        X.tay h.fam φ ((d : X.S) * ⟨_, hm⟩ + (c : X.S) * ⟨_, hm'⟩) := by
      rw [map_add, map_mul, map_mul, map_natCast, map_natCast, ← luvext_key h X φ f hc hm,
        ← luvext_key h X φ f' hd hm', Nat.cast_mul]
      ring
    rw [luvext_key h X φ _ (mul_ne_zero hc hd) m, e]
    congr 1; exact Subtype.ext (by push_cast; ring)

theorem exists_extendsTaylorMap_X_eq (h : Std Φ K l) (X : Tow Φ K N) {io φ} (c : ExtendsOnConstants X io φ) {U : Type} (w : U → MvPowerSeries (Fin n) ℂ_[p]) :
    ∃ T : MvPolynomial U (TowerCoordinateSubring X) →+* MvPowerSeries (Fin n) ℂ_[p], ExtendsTaylorMap X io φ T ∧ ∀ u, T (.X u) = w u := by
  refine ⟨MvPolynomial.eval₂Hom (extendedTaylorHom h X φ) w, fun f' => ⟨fun f e => ?_, fun r e => ?_⟩, fun u => ?_⟩
  · rw [MvPolynomial.eval₂Hom_C]
    exact luvext_key1 h X φ f' f e
  · rw [MvPolynomial.eval₂Hom_C]
    obtain ⟨d, hd, hi⟩ := exists_ne_zero_isIntegral_nat_mul h r
    have hob : ((d : ℂ) * r) ∈ IntegersAwayFrom₂ K 1 := mem_localizedIntegers_one_iff.mpr ⟨mul_mem (natCast_mem K d) r.2, hi⟩
    have hg := X.le (pol_le (cst_pol (Φ := Φ) hob))
    have e1 : (d : BaseFunction Φ) * f'.1 = cst Φ ((d : ℂ) * r) := by rw [e]; funext τ; simp [cst]
    have hm : (d : BaseFunction Φ) * f'.1 ∈ X.S := e1 ▸ hg
    have k := luvext_key h X φ f' hd hm
    have e2 : (⟨_, hm⟩ : X.S) = ⟨_, hg⟩ := Subtype.ext e1
    rw [e2, X.tay_cst h.fam φ _ hg] at k
    have e3 : φ ⟨_, hg⟩ = io ((d : K) * r) := c _ _ (by funext τ; simp [cst])
    rw [e3, map_mul, map_natCast, map_mul, map_natCast] at k
    exact mvPowerSeries_natCast_mul_left_cancel hd k
  · exact MvPolynomial.eval₂Hom_X' _ _ _

theorem mem_range_mvPowerSeries_map_intermediateField (L : IntermediateField ℚ ℂ_[p]) (F : MvPowerSeries (Fin n) ℂ_[p]) :
    F ∈ (MvPowerSeries.map (σ := Fin n) (algebraMap L ℂ_[p])).range ↔ ∀ β, MvPowerSeries.coeff β F ∈ L := by
  constructor
  · rintro ⟨G, rfl⟩ β
    rw [MvPowerSeries.coeff_map]; exact (MvPowerSeries.coeff β G).2
  · intro hF
    refine ⟨(fun β => ⟨MvPowerSeries.coeff β F, hF β⟩ : MvPowerSeries (Fin n) L), ?_⟩
    ext β; first | rfl | (simp [MvPowerSeries.coeff_map]; rfl) | simp [MvPowerSeries.coeff_map]

theorem coeff_mem_intermediateField_of_coeff_X_mem (h : Std Φ K l) (X : Tow Φ K N) {io φ} {U : Type} {T : MvPolynomial U (TowerCoordinateSubring X) →+* MvPowerSeries (Fin n) ℂ_[p]} (hT : ExtendsTaylorMap X io φ T)
    (L : IntermediateField ℚ ℂ_[p]) (a : ∀ f, φ f ∈ L) (b : ∀ u β, MvPowerSeries.coeff β (T (.X u)) ∈ L) (f β) : MvPowerSeries.coeff β (T f) ∈ L := by
  suffices T f ∈ (MvPowerSeries.map (σ := Fin n) (algebraMap L ℂ_[p])).range from (mem_range_mvPowerSeries_map_intermediateField L _).1 this β
  induction f using MvPolynomial.induction_on with
  | C x =>
    refine (mem_range_mvPowerSeries_map_intermediateField L _).2 fun β => ?_
    obtain ⟨c, hc, hm⟩ := sk_clear h X x.2
    have e := (hT ((c : TowerCoordinateSubring X) * x)).1 ⟨_, hm⟩ (by push_cast; rfl)
    rw [map_mul, map_natCast, map_mul, map_natCast] at e
    have := congrArg (MvPowerSeries.coeff β) e
    rw [coeff_natCast_mul_mvPowerSeries, Tow.coeff_residueDiscTaylorSeries] at this
    have hc' : (c : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hc
    rw [show MvPowerSeries.coeff β (T (.C x)) = (c : ℂ_[p])⁻¹ * (c * MvPowerSeries.coeff β (T (.C x))) by
      rw [← mul_assoc, inv_mul_cancel₀ hc', one_mul], this]
    exact mul_mem (inv_mem (natCast_mem L c)) (div_mem (a _) (natCast_mem L _))
  | add f f' hf hf' => rw [map_add]; exact add_mem hf hf'
  | mul_X f u hf => rw [map_mul]; exact mul_mem hf ((mem_range_mvPowerSeries_map_intermediateField L _).2 (b u))
theorem isIntegral_map_root_of_monic {R B : Type} [CommRing R] [CommRing B] (f : R →+* B) (ψ : B →+* ℂ_[p])
    (E : IntermediateField ℚ ℂ_[p]) [FiniteDimensional ℚ E] (hE : ∀ y, ψ (f y) ∈ E) (P : Polynomial R) (hm : P.Monic)
    {x : B} (e : P.eval₂ f x = 0) : IsIntegral ℚ (ψ x) := by
  have hx : IsIntegral E (ψ x) := by
    refine ⟨P.map ((ψ.comp f).codRestrict E hE), hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap E ℂ_[p]).comp ((ψ.comp f).codRestrict E hE) = ψ.comp f := by ext; rfl
    rw [this, ← Polynomial.hom_eval₂, e, map_zero]
  exact isIntegral_trans _ hx

theorem eval2_inclusion_eq_zero_of_aeval (X : Tow Φ K N) {A : Subring (BaseFunction Φ)} (hle : A ≤ X.S) (P : Polynomial A) (x : X.S)
    (e : Polynomial.aeval x.1 P = 0) : P.eval₂ (Subring.inclusion hle) x = 0 := by
  apply Subtype.ext
  have : X.S.subtype.comp (Subring.inclusion hle) = algebraMap A (BaseFunction Φ) := by ext; rfl
  change X.S.subtype (P.eval₂ (Subring.inclusion hle) x) = 0
  rw [Polynomial.hom_eval₂, this, ← Polynomial.aeval_def]; exact e

theorem map_mem_of_mem_map_comap (X : Tow Φ K N) (φ : X.S →+* ℂ_[p]) (E : IntermediateField ℚ ℂ_[p]) {f : BaseFunction Φ}
    (hf : f ∈ ((E.toSubring).comap φ).map X.S.subtype) (hS : f ∈ X.S) : φ ⟨f, hS⟩ ∈ E := by
  obtain ⟨y, hy, rfl⟩ := hf; exact hy

open NumberField in
theorem finiteDimensional_adjoin_range_of_algebraic (h : Std Φ K l) (X : Tow Φ K N) (B : X.Frame t s) (φ : X.S →+* ℂ_[p]) (h0 : φ B.h ≠ 0) (a : ∀ i, IsAlgebraic ℚ (φ (X.y i))) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range φ)) := by
  classical
  haveI : FiniteDimensional ℚ K := h.fin
  haveI : NumberField K := ⟨⟩
  have hmem : ∀ x : 𝓞 K, cst Φ (algebraMap K ℂ (algebraMap (𝓞 K) K x)) ∈ X.S := fun x =>
    X.le (pol_le (cst_pol (mem_localizedIntegers_one_iff.mpr ⟨(algebraMap (𝓞 K) K x).2, (RingOfIntegers.isIntegral_coe x).algebraMap⟩)))
  let ι : 𝓞 K →+* X.S := ((cst Φ).comp ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K))).codRestrict X.S hmem
  let ψ : 𝓞 K →+* ℂ_[p] := φ.comp ι
  let bs := RingOfIntegers.basis K
  have hψ : ∀ E : IntermediateField ℚ ℂ_[p], (∀ i, ψ (bs i) ∈ E) → ∀ x, ψ x ∈ E := fun E hb x => by
    rw [← bs.sum_repr x, map_sum]
    exact sum_mem fun i _ => by rw [map_zsmul]; exact zsmul_mem (hb i) _
  have hPol : ∀ E : IntermediateField ℚ ℂ_[p], (∀ i, ψ (bs i) ∈ E) → (∀ i, φ (X.y i) ∈ E) →
      Pol Φ K ≤ ((E.toSubring).comap φ).map X.S.subtype := fun E hb hy => by
    refine pol_ind (fun c hc => ?_) (fun i => ⟨X.y i, hy i, rfl⟩)
    obtain ⟨hK, hI⟩ := mem_localizedIntegers_one_iff.mp hc
    have hI' : IsIntegral ℤ (⟨c, hK⟩ : K) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ K ℂ) (algebraMap K ℂ).injective).1 hI
    exact ⟨ι ⟨⟨c, hK⟩, hI'⟩, hψ E hb ⟨⟨c, hK⟩, hI'⟩, rfl⟩
  have iB : ∀ i, IsIntegral ℚ (ψ (bs i)) := fun i => by
    obtain ⟨P, hPm, eP⟩ := Algebra.IsIntegral.isIntegral (R := ℤ) (bs i)
    refine ⟨P.map (Int.castRingHom ℚ), hPm.map _, ?_⟩
    rw [Polynomial.eval₂_map, RingHom.ext_int ((algebraMap ℚ ℂ_[p]).comp (Int.castRingHom ℚ)) (ψ.comp (algebraMap ℤ (𝓞 K))),
      ← Polynomial.hom_eval₂, eP, map_zero]
  have iY : ∀ i, IsIntegral ℚ (φ (X.y i)) := fun i => (a i).isIntegral
  obtain ⟨k, C, A, w, hA, e0, -⟩ := a_root h
  let θ : X.S := ⟨fun τ => Φ.b ^ k * Φ.a τ, X.le (pow_mul_mem_regularRing k)⟩
  let G1 : Set ℂ_[p] := Set.range (fun i => ψ (bs i)) ∪ Set.range (fun i => φ (X.y i))
  have f1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G1) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [iB i, iY i])
  have hle : Pol Φ K ≤ X.S := fun f hf => X.le (pol_le hf)
  have iθ : IsIntegral ℚ (φ θ) := by
    have hP := hPol (IntermediateField.adjoin ℚ G1) (fun i => IntermediateField.subset_adjoin _ _ (.inl ⟨i, rfl⟩))
      (fun i => IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩))
    exact isIntegral_map_root_of_monic (Subring.inclusion hle) φ _ (fun y => map_mem_of_mem_map_comap X φ _ (hP y.2) (hle y.2)) A hA (eval2_inclusion_eq_zero_of_aeval X hle A θ e0)
  let G2 : Set ℂ_[p] := G1 ∪ {φ θ}
  have s2 : ∀ x ∈ G2, x ∈ IntermediateField.adjoin ℚ G2 := fun x hx => IntermediateField.subset_adjoin _ _ hx
  have f2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G2) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl); exacts [iB i, iY i, iθ])
  set E2 := IntermediateField.adjoin ℚ G2
  have hP2 := hPol E2 (fun i => s2 _ (.inl (.inl ⟨i, rfl⟩))) (fun i => s2 _ (.inl (.inr ⟨i, rfl⟩)))
  have hb0 : (Φ.b : ℂ) ≠ 0 := by exact_mod_cast h.fam.b_dvd.2.1
  have h3 : cst Φ (Φ.b : ℂ)⁻¹ ∈ ((E2.toSubring).comap φ).map X.S.subtype := by
    refine ⟨⟨_, X.le bi_mem⟩, ?_, rfl⟩
    have e : (Φ.b : X.S) * ⟨_, X.le bi_mem⟩ = 1 := Subtype.ext (funext fun τ => by simp [cst, hb0])
    have e' := congrArg φ e
    rw [map_mul, map_natCast, map_one] at e'
    show φ _ ∈ E2
    rw [eq_inv_of_mul_eq_one_right e']
    exact inv_mem (natCast_mem E2 _)
  have h2 : (bd Φ)⁻¹ ∈ ((E2.toSubring).comap φ).map X.S.subtype := by
    refine ⟨⟨_, X.le inv_mem_regularFunctions⟩, ?_, rfl⟩
    have e : (⟨bd Φ, X.le (pol_le (bd_mem h))⟩ : X.S) * ⟨_, X.le inv_mem_regularFunctions⟩ = 1 :=
      Subtype.ext (funext fun τ => mul_inv_cancel₀ (bd_ne h.fam τ))
    have e' := congrArg φ e
    rw [map_mul, map_one] at e'
    show φ _ ∈ E2
    rw [eq_inv_of_mul_eq_one_right e']
    exact inv_mem (map_mem_of_mem_map_comap X φ E2 (hP2 (bd_mem h)) _)
  have hθ2 : (fun τ => Φ.b ^ k * Φ.a τ : BaseFunction Φ) ∈ ((E2.toSubring).comap φ).map X.S.subtype :=
    ⟨θ, s2 _ (.inr rfl), rfl⟩
  have h1 : (fun τ => Φ.a τ : BaseFunction Φ) ∈ ((E2.toSubring).comap φ).map X.S.subtype := by
    rw [a_eq h.fam k]; exact mul_mem (pow_mem h3 k) hθ2
  have hReg := reg_le hP2 h1 h2 h3
  have iBb : ∀ j, IsIntegral ℚ (φ (B.b j)) := fun j => by
    obtain ⟨P, hPm, eP⟩ := X.int _ (B.b j).2
    exact isIntegral_map_root_of_monic (Subring.inclusion X.le) φ E2 (fun y => map_mem_of_mem_map_comap X φ E2 (hReg y.2) (X.le y.2)) P hPm
      (eval2_inclusion_eq_zero_of_aeval X X.le P (B.b j) (by rw [Polynomial.aeval_def]; exact eP))
  let G3 : Set ℂ_[p] := G2 ∪ Set.range (fun j => φ (B.b j))
  have s3 : ∀ x ∈ G3, x ∈ IntermediateField.adjoin ℚ G3 := fun x hx => IntermediateField.subset_adjoin _ _ hx
  have f3 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ G3) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl) | ⟨j, rfl⟩); exacts [iB i, iY i, iθ, iBb j])
  have le23 : E2 ≤ IntermediateField.adjoin ℚ G3 := IntermediateField.adjoin_le_iff.2 fun x hx => s3 x (.inl hx)
  have hco : ∀ (f : X.S) j, φ (B.co f j) ∈ IntermediateField.adjoin ℚ G3 := fun f j =>
    le23 (map_mem_of_mem_map_comap X φ E2 (hReg (B.mem f j)) (B.co f j).2)
  have hsum : ∀ f : X.S, φ B.h * φ f ∈ IntermediateField.adjoin ℚ G3 := fun f => by
    rw [← map_mul, B.sum f, map_sum]
    exact sum_mem fun j _ => by rw [map_mul]; exact mul_mem (hco f j) (s3 _ (.inr ⟨j, rfl⟩))
  have hh : φ B.h ∈ IntermediateField.adjoin ℚ G3 := by simpa using hsum 1
  have hrange : Set.range φ ⊆ IntermediateField.adjoin ℚ G3 := by
    rintro _ ⟨f, rfl⟩
    have : φ f = (φ B.h)⁻¹ * (φ B.h * φ f) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    rw [this]; exact mul_mem (inv_mem hh) (hsum f)
  have hle3 := IntermediateField.adjoin_le_iff.2 hrange
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle3).toLinearMap
    (IntermediateField.inclusion hle3).toRingHom.injective
end MumfordTateTateForms.LU
