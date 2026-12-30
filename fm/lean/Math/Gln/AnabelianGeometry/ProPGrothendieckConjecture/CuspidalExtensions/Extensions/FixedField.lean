import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.LocalRestriction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily IsCanonicalGeneratorAt₂ Ine)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections

theorem normal_of_isOpen_stabilizer_of_fixed {G N L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Field N] [Field L] [Algebra L N]
    (Φ : G →* RingAut N) (hΦ : ∀ z : N, IsOpen {e : G | Φ e z = z}) (hL : ∀ z : N, (∀ e, Φ e z = z) → ∃ y, algebraMap L N y = z) : Normal L N := by
  classical
  refine normal_iff.2 fun z => ?_
  set O := (finite_orbit_of_isOpen_stabilizer Φ hΦ z).toFinset with hO
  have hmO : ∀ w, w ∈ O ↔ ∃ e : G, Φ e z = w := fun w => by simp [hO]
  set f : N[X] := ∏ w ∈ O, (X - C w) with hf
  have hfix : ∀ e : G, f.map (Φ e : N ≃+* N).toRingHom = f := by
    intro e
    rw [hf, Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_nbij' (fun w => Φ e w) (fun w => Φ e⁻¹ w) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨a, rfl⟩ := (hmO w).1 hw
      exact (hmO _).2 ⟨e * a, ringAut_action_mul_apply Φ e a z⟩
    · intro w hw
      obtain ⟨a, rfl⟩ := (hmO w).1 hw
      exact (hmO _).2 ⟨e⁻¹ * a, ringAut_action_mul_apply Φ e⁻¹ a z⟩
    · intro w _
      exact ringAut_action_inv_apply Φ e w
    · intro w _
      simp
    · intro w _
      rfl
  have hl : f ∈ lifts (algebraMap L N) := (lifts_iff_coeff_lifts f).2 fun n => hL _ fun e => by
    have := congrArg (fun p : N[X] => p.coeff n) (hfix e)
    simpa using this
  have hm : f.Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C w
  obtain ⟨q, q1, -, q3⟩ := lifts_and_degree_eq_and_monic hl hm
  have hz : aeval z q = 0 := by
    rw [← eval_map_algebraMap, q1, hf, eval_prod]
    exact Finset.prod_eq_zero ((hmO z).2 ⟨1, ringAut_action_one_apply Φ z⟩) (by simp)
  refine ⟨⟨q, q3, hz⟩, ?_⟩
  have hs : f.Splits := Splits.prod fun w _ => Splits.X_sub_C w
  refine hs.of_dvd hm.ne_zero ?_
  rw [← q1]
  exact Polynomial.map_dvd _ (minpoly.dvd L z hz)

theorem isLocallyConstant_orbit_of_isOpen_stabilizer {G N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field N]
    (Φ : G →* RingAut N) (hΦ : ∀ z : N, IsOpen {e : G | Φ e z = z}) (z : N) : IsLocallyConstant fun e => Φ e z := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun e => ⟨(fun τ => e⁻¹ * τ) ⁻¹' {e : G | Φ e z = z},
    (hΦ z).preimage (continuous_const.mul continuous_id), ?_, fun τ hτ => ?_⟩
  · show Φ (e⁻¹ * e) z = z
    rw [inv_mul_cancel, map_one]; rfl
  · have h : Φ (e⁻¹ * τ) z = z := hτ
    conv_rhs => rw [← h]
    rw [← show Φ (e * (e⁻¹ * τ)) z = Φ e (Φ (e⁻¹ * τ) z) by rw [map_mul Φ e]; rfl, mul_inv_cancel_left]

theorem padicCyclotomicChar_eq_of_compatible (p : ℕ) [Fact p.Prime] {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] (κ : Qb p →+* Ω) (γ : Ω ≃ₐ[L] Ω) (τ : padicAbsGaloisGroup p)
    (h : ∀ c, γ (κ c) = κ (τ c)) : padicCyclotomicChar τ = cy p L Ω γ := by
  have hl0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : CharZero Ω := charZero_of_injective_ringHom κ.injective
  have : NeZero (p : Ω) := ⟨Nat.cast_ne_zero.2 hl0⟩
  have : NeZero (p : ℚ_[p]) := ⟨Nat.cast_ne_zero.2 hl0⟩
  have : ∀ i : ℕ, HasEnoughRootsOfUnity Ω (p ^ i) := fun i => by
    have : NeZero ((p ^ i : ℕ) : Ω) := ⟨Nat.cast_ne_zero.2 (pow_ne_zero i hl0)⟩
    infer_instance
  have := fun i : ℕ => AlgebraicClosure.hasEnoughRootsOfUnity_pow ℚ_[p] p i
  ext1
  rw [← PadicInt.ext_of_toZModPow]
  intro n
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hl0⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) (p ^ n)
  apply ZMod.val_injective
  refine (hz.map_of_injective κ.injective).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← map_pow, ← padicCyclotomicChar_bar n z hz.pow_eq_one τ, ← h]
  exact cyclotomicCharacter.spec p (MulSemiringAction.toRingAut (Ω ≃ₐ[L] Ω) Ω γ) (κ z) (by rw [← map_pow, hz.pow_eq_one, map_one])

def ringAutFixedField {G M : Type} [Group G] [Field M] (a : G →* RingAut M) : Subfield M where
  carrier := {z | ∀ σ, a σ z = z}
  mul_mem' := fun ha hb σ => by rw [map_mul, ha σ, hb σ]
  one_mem' := fun σ => map_one _
  add_mem' := fun ha hb σ => by rw [map_add, ha σ, hb σ]
  zero_mem' := fun σ => map_zero _
  neg_mem' := fun ha σ => by rw [map_neg, ha σ]
  inv_mem' := fun _ ha σ => by rw [map_inv₀, ha σ]

theorem exists_surjective_galois_restriction {X L N Ω : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [Field L] [Field N] [Field Ω]
    [Algebra L N] [Algebra L Ω] [Algebra N Ω] [Normal L N] [Normal L Ω] (h0 : ∀ y, algebraMap L Ω y = algebraMap N Ω (algebraMap L N y)) (Φ : X →* RingAut N) (hi : Function.Injective Φ)
    (hΦ : ∀ z : N, IsOpen {e : X | Φ e z = z}) (h1 : ∀ e y, Φ e (algebraMap L N y) = algebraMap L N y)
    (h2 : ∀ T : RingAut N, (∀ y, T (algebraMap L N y) = algebraMap L N y) → ∃ e, Φ e = T) :
    ∃ i : (Ω ≃ₐ[L] Ω) →* X, Continuous i ∧ Function.Surjective i ∧ ∀ γ e, i γ = e ↔ ∀ z, algebraMap N Ω (Φ e z) = γ (algebraMap N Ω z) := by
  have : IsScalarTower L N Ω := IsScalarTower.of_algebraMap_eq h0
  have ex : ∀ γ : Ω ≃ₐ[L] Ω, ∃ e, ∀ z, algebraMap N Ω (Φ e z) = γ (algebraMap N Ω z) := fun γ => by
    obtain ⟨e, he⟩ := h2 (γ.restrictNormal N).toRingEquiv (γ.restrictNormal N).commutes
    exact ⟨e, fun z => by rw [he]; exact γ.restrictNormal_commutes N z⟩
  choose i hi' using ex
  have un : ∀ γ e, i γ = e ↔ ∀ z, algebraMap N Ω (Φ e z) = γ (algebraMap N Ω z) := fun γ e =>
    ⟨fun h => h ▸ hi' γ, fun h => hi (RingEquiv.ext fun z => (algebraMap N Ω).injective ((hi' γ z).trans (h z).symm))⟩
  refine ⟨MonoidHom.mk' i fun a b => (un _ _).2 fun z => ?_, ?_, fun e => ?_, un⟩
  · rw [ringAut_action_mul_apply, hi', hi']; rfl
  · let : TopologicalSpace Ω := ⊥
    have : DiscreteTopology Ω := ⟨rfl⟩
    let m : X → N → Ω := fun e z => algebraMap N Ω (Φ e z)
    have m1 : Continuous m := continuous_pi fun z => ((isLocallyConstant_orbit_of_isOpen_stabilizer Φ hΦ z).comp (algebraMap N Ω)).continuous
    have m2 : Function.Injective m := fun a b h => hi (RingEquiv.ext fun z => (algebraMap N Ω).injective (congrFun h z))
    refine (m1.isClosedEmbedding m2).isInducing.continuous_iff.2 (continuous_pi fun z => ?_)
    have : (fun γ => (m ∘ i) γ z) = fun γ : Ω ≃ₐ[L] Ω => γ (algebraMap N Ω z) := funext fun γ => hi' γ z
    exact this ▸ (AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover.gm_lc (K := L) (algebraMap N Ω z)).continuous
  · let T : N ≃ₐ[L] N := { (Φ e : N ≃+* N) with commutes' := h1 e }
    exact ⟨T.liftNormal Ω, (un _ _).2 fun z => (T.liftNormal_commutes Ω z).symm⟩

theorem exists_cuspidal_data_restrictScalars (p : ℕ) [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {X F : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [Group F] [TopologicalSpace F] (ι : F →* X) (pr : X →* Γ) (hs : Function.Surjective pr) {n : ℕ} (x : Fin n → F) (g : ℕ)
    (h : AbsoluteGrothendieck.CrossedProductExtension.IsCurveE p ι pr x g) : ∃ (C : FunctionFieldGaloisData) (i : C.G →* X), Continuous i ∧ Function.Surjective i ∧ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen C.k C.M = g ∧
      (∀ γ, padicCyclotomicChar (pr (i γ) : padicAbsGaloisGroup p) = cy p C.L C.Ω γ) ∧
      ∃ (S : Finset (Place C.k C.M)) (b : Fin n → Place C.k C.M) (ε : ℕ → C.k) (π : (C.Ω ≃ₐ[C.M] C.Ω) →* F), AbsoluteGrothendieck.CurveSurfaceGroup.Eps p ε ∧ Grp p S π ∧
        IsCuspGeneratorFamily p ε S π b x ∧ ∀ γ, i (γ.restrictScalars C.L) = ι (π γ) := by
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  let Ω := AlgebraicClosure M
  let N := AbsoluteGrothendieck.CrossedProductExtension.Fx π
  let L := ringAutFixedField a
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have nM : Normal L M := normal_of_isOpen_stabilizer_of_fixed (a.comp pr) (fun z => by
      convert h9 (algebraMap M N z) using 2 with e
      ext e
      rw [h11]
      exact (algebraMap M N).injective.eq_iff.symm)
    fun z hz => ⟨⟨z, fun σ => by obtain ⟨e, rfl⟩ := hs σ; exact hz e⟩, rfl⟩
  have nN : Normal L N := normal_of_isOpen_stabilizer_of_fixed Φ h9 fun z hz => by
    have hb : (z : Ω) ∈ (⊥ : IntermediateField M Ω) := by
      rw [← InfiniteGalois.fixedField_bot]
      intro γ
      exact (h10 γ z).symm.trans (congrArg Subtype.val (hz _))
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.1 hb
    obtain rfl : algebraMap M N y = z := Subtype.ext hy
    refine ⟨⟨y, fun σ => ?_⟩, rfl⟩
    obtain ⟨e, rfl⟩ := hs σ
    exact (algebraMap M N).injective ((h11 e y).symm.trans (hz e))
  have : Algebra.IsAlgebraic L Ω := Algebra.IsAlgebraic.trans L M Ω
  have : IsAlgClosure L Ω := ⟨inferInstance, this⟩
  have : IsGalois L Ω := inferInstance
  obtain ⟨i, i1, i2, i3⟩ := exists_surjective_galois_restriction (L := L) (N := N) (Ω := Ω) (fun _ => rfl) Φ h8 h9 (fun e y => (h11 e y).trans (congrArg _ (y.2 _))) fun T hT =>
    h12 T fun z hz => hT ⟨z, hz⟩
  have k1 : ∀ (γ : Ω ≃ₐ[L] Ω) (c : Qb p), γ (algebraMap M Ω (algebraMap (Qb p) M c)) =
      algebraMap M Ω (algebraMap (Qb p) M ((pr (i γ) : padicAbsGaloisGroup p) c)) := fun γ c => by
    have t := (i3 γ _).1 rfl (algebraMap M N (algebraMap (Qb p) M c))
    rw [h11, (h7 _).1] at t
    exact t.symm
  refine ⟨{ k := Qb p, M := M, Ω := Ω, L := L, kp := fun γ c => ⟨_, k1 γ c⟩ }, i, i1, i2, h1,
    fun γ => padicCyclotomicChar_eq_of_compatible p ((algebraMap M Ω).comp (algebraMap (Qb p) M)) γ _ (k1 γ), S, b, ε, π, h13, ⟨h4, h5, fun γ => (h6 γ).trans ?_⟩,
    ⟨h2, h3, fun c => ?_⟩, fun γ => (i3 _ _).2 (h10 γ)⟩
  · exact ⟨fun H N' a1 a2 a3 a4 => H N' a1 a2 a3 fun V O c1 c2 δ c3 => a4 V O δ c1 ⟨c2, c3⟩,
      fun H N' a1 a2 a3 a4 => H N' a1 a2 a3 fun V O δ c1 c2 => a4 V O c1 c2.1 δ c2.2⟩
  · obtain ⟨O, γ, a1, a2, a3, a4⟩ := h14 c
    exact ⟨γ, ⟨O, ⟨a1, a2⟩, a4⟩, a3⟩
end ProPGrothendieck.CuspidalExtension
