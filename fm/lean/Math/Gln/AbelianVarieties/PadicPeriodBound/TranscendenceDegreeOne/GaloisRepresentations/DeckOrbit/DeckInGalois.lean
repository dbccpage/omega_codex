import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.GaloisRepresentations.DeckOrbit.UnipotentProducts
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Recursion
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Complex Matrix MvPolynomial Filter
noncomputable section
namespace MumfordTateTateForms.LG
open Raw

theorem orInj {R S F : Type} [CommRing R] [CommRing S] [IsDomain S] [CommRing F] (i : R →+* S) (ψ : S →+* F)
    (hi : Function.Injective (ψ.comp i)) (alg : ∀ f, ∃ p : Polynomial R, p ≠ 0 ∧ p.eval₂ i f = 0) : Function.Injective ψ :=
  (injective_iff_map_eq_zero _).2 fun f hf => by_contra fun f0 => by
    obtain ⟨p, p0, hp⟩ := alg f
    obtain ⟨k, k0, hk⟩ := Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem (I := RingHom.ker ψ) f0 hf p0 hp
    exact k0 ((injective_iff_map_eq_zero _).1 hi _ hk)

theorem orAut {R F : Type} [CommRing R] [Countable R] [Field F] [IsAlgClosed F] (hF : Cardinal.aleph0 < Cardinal.mk F)
    (v w : R →+* F) (h : ∀ r, v r = 0 ↔ w r = 0) : ∃ σ : F ≃+* F, ∀ r, σ (v r) = w r := by
  have := RingHom.ker_isPrime v
  have : Countable (R ⧸ RingHom.ker v) := Ideal.Quotient.mk_surjective.countable
  let w' := Ideal.Quotient.lift (RingHom.ker v) w fun r => (h r).1
  have hw : Function.Injective w' := RingHom.lift_injective_of_ker_le_ideal _ _ fun r => (h r).2
  obtain ⟨σ, hσ⟩ := @aut_gen (R ⧸ RingHom.ker v) F F _ _ _ _ _ _ _ v.kerLift.toAlgebra w'.toAlgebra
    ((@faithfulSMul_iff_algebraMap_injective _ _ _ _ v.kerLift.toAlgebra).2 v.kerLift_injective)
    ((@faithfulSMul_iff_algebraMap_injective _ _ _ _ w'.toAlgebra).2 hw) hF rfl
  exact ⟨σ, fun r => hσ (Ideal.Quotient.mk _ r)⟩

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem orTowInj (h : Std Φ K l) (ha : Φ.a = 0) {N} (X : Tow Φ K N) {F : Type} [CommRing F] [Algebra ℤ F] (ψ : X.S →+* F)
    (hx : AlgebraicIndependent ℤ fun i => ψ (X.y i)) : Function.Injective ψ := by
  have : IsDomain X.S := isDomain_of_le_analyticSubring h.fam X.an
  have : IsDomain (RegK Φ K) := isDomain_of_le_analyticSubring h.fam (regularSubring_le_analyticSubring h.fam)
  have ym : ∀ i, yy Φ i ∈ RegK Φ K := fun i => pol_le (Subring.subset_closure (.inr ⟨i, rfl⟩))
  let i₀ : MvPolynomial (Fin n) ℤ →+* RegK Φ K := (aeval fun i => (⟨_, ym i⟩ : RegK Φ K)).toRingHom
  refine orInj (Subring.inclusion X.le) ψ (orInj i₀ _ ?_ ?_) fun f => ?_
  · have : (ψ.comp (Subring.inclusion X.le)).comp i₀ = (aeval (R := ℤ) fun i => ψ (X.y i)).toRingHom :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [i₀]; rfl
    rw [this]; exact hx
  · let := i₀.toAlgebra
    let A := (Subalgebra.algebraicClosure (MvPolynomial (Fin n) ℤ) (RegK Φ K)).toSubring.map (RegK Φ K).subtype
    have inv : ∀ u ∈ A, ∀ v ∈ RegK Φ K, u * v = 1 → v ∈ A := by
      rintro _ ⟨u, hu, rfl⟩ v hv e
      have e' : u * ⟨v, hv⟩ = 1 := Subtype.ext e
      exact ⟨⟨v, hv⟩, IsAlgebraic.of_mul (IsUnit.of_mul_eq_one _ e').mem_nonZeroDivisors hu (e' ▸ isAlgebraic_one), rfl⟩
    have p : Pol Φ K ≤ A := Subring.closure_le.2 (by
      rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
      · refine ⟨⟨_, pol_le (Subring.subset_closure (.inl ⟨c, hc, rfl⟩))⟩, IsIntegral.isAlgebraic (IsIntegral.tower_top (R := ℤ) ?_), rfl⟩
        exact (isIntegral_algHom_iff (RegK Φ K).subtype.toIntAlgHom Subtype.val_injective).1
          ((mem_localizedIntegers_one_iff.1 hc).2.map (cst Φ).toIntAlgHom)
      · exact ⟨_, isAlgebraic_algebraMap (MvPolynomial.X i), congrArg Subtype.val (aeval_X _ i)⟩)
    have q : RegK Φ K ≤ A := Subring.closure_le.2 fun v hv => by
      have m : v ∈ RegK Φ K := Subring.subset_closure hv
      rcases hv with hv | rfl | rfl | rfl
      · exact p hv
      · simp only [ha]; exact A.zero_mem
      · obtain ⟨D, hD, -⟩ := bd_pol h
        exact inv _ (p (pol_range.le ⟨_, hD⟩)) _ m (funext fun τ => mul_inv_cancel₀ (bd_ne h.fam τ))
      · exact inv _ (natCast_mem A Φ.b) _ m (funext fun τ => mul_inv_cancel₀ (Nat.cast_ne_zero.2 h.fam.b_dvd.2.1))
    intro f
    obtain ⟨u, hu, e⟩ := q f.2
    obtain rfl : u = f := Subtype.ext e
    exact hu
  · obtain ⟨p, m, e⟩ := X.int _ f.2
    exact ⟨p, m.ne_zero, Subtype.ext ((Polynomial.hom_eval₂ p _ X.S.subtype f).trans e)⟩

theorem derivZero_eq_raw_Y (N m i) : dz Φ N m i 0 = fun τ : Φ.T => Φ.Y N m i τ := funext fun τ => by simp [dz, taylorCoeff_zero₄, Y]

theorem orPull {τ τ' i N m} {γ : Mx g ℤ} (e1 : Φ.θ i τ' = Φ.θ i τ) (e2 : Φ.P τ' = Φ.P τ * γ.map (↑)) (e3 : Φ.η τ' = Φ.η τ * γ.map (↑)) :
    Φ.Y N (γ *ᵥ m) i τ = Φ.Y N m i τ' := by
  have : rq N (8 • γ *ᵥ m) = γ.map (↑) *ᵥ rq N (8 • m) := funext fun s => by
    simp [rq, mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold Y Ψ
  rw [e1, e2, e3, this, mulVec_mulVec, mulVec_mulVec]; rfl

theorem orFix {F : Type} [Field F] [Algebra ℚ F] (σ : F ≃+* F) (S : Set F) (h : ∀ w ∈ S, σ w = w) :
    ∀ w ∈ IntermediateField.adjoin ℚ S, σ w = w := fun _ hw =>
  (IntermediateField.adjoin_le_iff (T := ((σ : F →+* F).eqLocusField (RingHom.id _)).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ F) q]; exact map_ratCast σ q)).2 h hw

theorem deck_gal {p : ℕ} [Fact p.Prime] [Fact l.Prime] (h : Std Φ K l) (ha : Φ.a = 0) (X : ∀ ν, Tow Φ K (l ^ ν)) (io : ℂ →+* ℂ_[p]) {z x}
    (hz : z ∈ Φ.T) (hx : AlgebraicIndependent ℤ x) (ψ : ∀ ν, (X ν).S →+* ℂ_[p]) (hψ : ∀ ν f, ψ ν f = Φ.val io z x (ext Φ f))
    (hy : ∀ ν i, ψ ν ((X ν).y i) = x i) {K'} (le : K' ≤ K) {γ : Mx g ℤ} (d : Φ.Deck γ) : γ.map ((↑) : ℤ → ℤ_[l]) ∈ Φ.Gal io K' z x := by
  obtain ⟨φ, bj, hφ⟩ := d
  have := h.fin
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let J := {c : K // IsIntegral ℤ (c : ℂ)} ⊕ Fin n ⊕ ℕ × (Fin (g + g) → ℤ) × Φ.ι
  let gen : J → BaseFunction Φ := Sum.elim (fun c => cst Φ c.1) (Sum.elim (yy Φ) fun t => dz Φ (l ^ t.1) t.2.1 t.2.2 0)
  let π : J → J := Sum.map id (Sum.map id fun t => (t.1, γ *ᵥ t.2.1, t.2.2))
  let v := aeval (R := ℤ) fun j => Φ.val io z x (ext Φ (gen j))
  have l0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have mem : ∀ j, ∀ᶠ ν in atTop, gen j ∈ (X ν).S := by
    rintro (c | i | ⟨a, m, i⟩)
    · exact .of_forall fun ν => (X ν).le (pol_le (Subring.subset_closure (.inl ⟨c.1, mem_localizedIntegers_one_iff.2 ⟨c.1.2, c.2⟩, rfl⟩)))
    · exact .of_forall fun ν => ((X ν).y i).2
    · filter_upwards [eventually_ge_atTop a] with ν hν
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hν
      have : rq (l ^ (a + b)) (8 • (l ^ b • m)) = rq (l ^ a) (8 • m) := funext fun s => by simp [rq, pow_add]; field_simp
      have e := (X (a + b)).fibreDerivative_mem (l ^ b • m) i 0
      unfold dz at e; rw [this] at e; exact e
  have key : ∀ P, ∀ᶠ ν in atTop, ∃ f : (X ν).S, f.1 = aeval gen P ∧ ψ ν f = v P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact .of_forall fun ν => ⟨c, by simp, by rw [eq_intCast C c, map_intCast, map_intCast]⟩
    | add P Q hP hQ =>
      filter_upwards [hP, hQ] with ν ⟨f, a, b⟩ ⟨f', a', b'⟩ using ⟨f + f', by simp [a, a'], by simp [b, b']⟩
    | mul_X P j hP =>
      filter_upwards [hP, mem j] with ν ⟨f, a, b⟩ m
      exact ⟨f * ⟨_, m⟩, by simp [a], by rw [map_mul, map_mul, b, hψ, aeval_X]⟩
  have ker : ∀ P, v P = 0 ↔ aeval gen P = 0 := fun P => by
    obtain ⟨ν, f, a, b⟩ := (key P).exists
    rw [← a, ← b, map_eq_zero_iff _ (orTowInj h ha _ _ (by simpa only [hy] using hx)), ZeroMemClass.coe_eq_zero]
  let φ' : Φ.T → Φ.T := bj.mapsTo.restrict
  have pull : ∀ P, aeval gen (rename π P) = aeval gen P ∘ φ' := fun P => by
    have : ∀ j, gen (π j) = gen j ∘ φ' := by
      rintro (c | i | ⟨a, m, i⟩)
      · rfl
      · exact funext fun τ => (congrFun (hφ τ τ.2).1 i).symm
      · funext τ
        obtain ⟨-, -, e1, e2, e3⟩ := hφ τ τ.2
        exact (congrFun (derivZero_eq_raw_Y _ _ i) τ).trans ((orPull (e1 i) e2 e3).trans (congrFun (derivZero_eq_raw_Y _ m i) (φ' τ)).symm)
    induction P using MvPolynomial.induction_on with
    | C c => rw [eq_intCast C c, map_intCast, map_intCast]; rfl
    | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]; rfl
    | mul_X P j hP => rw [map_mul, map_mul, map_mul, hP, rename_X, aeval_X, aeval_X, this]; rfl
  obtain ⟨σ, hσ⟩ := orAut (F := ℂ_[p]) (lt_of_lt_of_le (Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum)
    (Cardinal.mk_le_of_injective io.injective)) v.toRingHom (v.comp (rename π)).toRingHom fun P => by
      change v P = 0 ↔ v (rename π P) = 0
      rw [ker, ker, pull]
      exact ⟨fun e => by rw [e]; rfl, fun e => funext fun τ => by
        obtain ⟨τ', rfl⟩ := bj.bijective.2 τ
        exact congrFun e τ'⟩
  have hg : ∀ j, σ (Φ.val io z x (ext Φ (gen j))) = Φ.val io z x (ext Φ (gen (π j))) := fun j => by
    simpa [v] using hσ (MvPolynomial.X j)
  have vc : ∀ c, Φ.val io z x (ext Φ (cst Φ c)) = io c := fun c => by
    classical
    unfold val; rw [ser_cst h.fam c ⟨z, hz⟩, tsum_eq_single 0 fun d hd => by simp [MvPowerSeries.coeff_C, hd]]; simp
  have vr : ∀ F : Fn n, Φ.val io z x (ext Φ fun τ => F τ) = Φ.val io z x F := fun F => by unfold val; rw [ser_res h.fam F hz]
  have fix : ∀ w ∈ Φ.Kx io K' z x, σ w = w := by
    refine orFix σ _ ?_
    rintro _ (rfl | ⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
    · have : Φ.val io z x Φ.a = 0 := by rw [ha, ← vr, ← map_zero io, ← vc]; rfl
      rw [this, map_zero]
    · obtain ⟨d, H, d0, hd⟩ := exists_nat_mul_isSmallAlgebraicInteger (x := c) (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, le hc⟩ : K)))
      have := hg (.inl ⟨⟨d * c, mul_mem (natCast_mem K d) (le hc)⟩, hd.1⟩)
      change σ (Φ.val io z x (ext Φ (cst Φ (d * c)))) = Φ.val io z x (ext Φ (cst Φ (d * c))) at this
      rw [vc, map_mul, map_mul, map_natCast, map_natCast] at this
      exact mul_left_cancel₀ (Nat.cast_ne_zero.2 d0) this
    · have := hg (.inr (.inl i))
      change σ (Φ.val io z x (ext Φ ((X 0).y i))) = Φ.val io z x (ext Φ ((X 0).y i)) at this
      rwa [← hψ, hy] at this
  refine ⟨{ σ with commutes' := fun w => fix w w.2 }, fun a m m' e => ?_⟩
  obtain ⟨k, hk⟩ := (X a).law 1 (γ *ᵥ m) m' (by
    rw [map_one, one_mulVec, e]; funext s; simp [mulVec, dotProduct])
  refine ⟨ψ a (⟨_, (X a).rootOfUnity_mem₃⟩ ^ k), fun i => ?_⟩
  have e1 := congrArg (ψ a) (hk i 0)
  have e2 := hg (.inr (.inr (a, m, i)))
  change ψ a ⟨_, _⟩ = _ at e1
  rw [map_mul, hψ, hψ a ⟨dz _ _ m' _ _, _⟩] at e1
  change σ (Φ.val io z x (ext Φ (dz Φ _ m i 0))) = Φ.val io z x (ext Φ (dz Φ _ (γ *ᵥ m) i 0)) at e2
  rw [e1, Subtype.coe_mk, derivZero_eq_raw_Y, derivZero_eq_raw_Y, vr, vr] at e2
  exact e2

end MumfordTateTateForms.LG
