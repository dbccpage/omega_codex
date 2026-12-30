import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CompositionFactors.Lemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Specialisation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule Matrix
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O V Γ J : Type} [Group O] [TopologicalSpace O] [Group V] [TopologicalSpace V] [Group Γ] [Fintype J] {x : J → O} {r : Γ → O → O}
theorem map_cocycle_eq_sum_coordinates {ψ : Pt p O} {a : O → J → ℂ_[p]} (h : ∀ y, ∀ c ∈ ContinuousTwistedCocycles ψ, c y = ∑ i, a y i * c (x i)) (f : (O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) {c} (m : c ∈ ContinuousTwistedCocycles ψ) : f c = ∑ i, f (a · i) * c (x i) := by
  conv_lhs => rw [show c = ∑ i, c (x i) • (a · i) from funext fun y => by rw [h y c m]; simp [mul_comm]]
  simp [mul_comm]
theorem exists_localRing_lift_div {R C : Type} [CommRing R] [IsNoetherianRing R] [Field C] (e e₀ : R →+* C) (h : ∀ a, e a = 0 → e₀ a = 0) : ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A) (_ : Algebra A C) (ι : R →+* A),
    (∀ a, algebraMap A C (ι a) = e a) ∧ (∀ a, e₀ a = 0 → ι a ∈ IsLocalRing.maximalIdeal A) ∧ ∀ a b, e₀ b ≠ 0 → ∃ z, algebraMap A C z = e a / e b := by
  have : (RingHom.ker e₀).IsPrime := RingHom.ker_isPrime _
  have un : ∀ y : (RingHom.ker e₀).primeCompl, IsUnit (e y) := fun y => IsUnit.mk0 _ fun o => y.2 (h _ o)
  exact ⟨Localization.AtPrime (RingHom.ker e₀), inferInstance, inferInstance, inferInstance, (IsLocalization.lift un).toAlgebra, algebraMap _ _, IsLocalization.lift_eq un,
    fun a o => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (RingHom.ker e₀) _).2 o, fun a b o => ⟨IsLocalization.mk' _ a ⟨b, o⟩, (IsLocalization.lift_mk'_spec un _ _ _).2 (mul_div_cancel₀ _ (mt (h b) o)).symm⟩⟩
theorem bilinear_eq_zero_of_vanishing_and_dual [IsTopologicalGroup V] [CompactSpace O] (fv : HasFreeFiniteRankHomology p V) {j j' : O →* V} (cj : Continuous j) (cj' : Continuous j') {Ψ : ContinuousCharacterPoint p V} (iy : SpecialisesTrivialAlong j j' Ψ.1) (rm : ∀ g h y, r (g * h) y = r g (r h y))
    (rz : ∀ ψ : Pt p O, Continuous ψ → ∀ g, ∀ c ∈ ContinuousTwistedCocycles ψ, c ∘ r g ∈ ContinuousTwistedCocycles ψ) (r1 : ∀ g, ∀ c ∈ ContinuousTwistedCocycles (1 : Pt p O), c ∘ r g = c) (e1 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles (1 : Pt p O), c ∘ x = w)
    (α : O → J → Br p V) (hα : ∀ y (Ψ : ContinuousCharacterPoint p V), ∀ c ∈ ContinuousTwistedCocycles (Ψ.1.comp j), c y = ∑ i, vl Ψ (α y i) * c (x i)) (α' : O → J → Br p O) (hα' : ∀ y (Ψ : ContinuousCharacterPoint p O), ∀ c ∈ ContinuousTwistedCocycles Ψ.1, c y = ∑ i, vl Ψ (α' y i) * c (x i))
    (zs : Ψ.1.comp j ≠ 1 → ContinuousTwistedCocycles (Ψ.1.comp j) ≤ span _ {c | c ∈ ContinuousTwistedCocycles (Ψ.1.comp j) ∧ ∀ y, ∃ a, vl Ψ a = c y}) {n m : ℕ} {W : Γ →* Matrix (Fin n) (Fin n) ℂ_[p]} {β : Γ →* Matrix (Fin m) (Fin m) ℂ_[p]}
    (hW : IsSimpleCocycleCoefficientModule r (Ψ.1.comp j') W) (hβ : IsSimpleCocycleCoefficientModule r (Ψ.1.comp j) β) (B : Matrix (Fin n) (Fin n) ℂ_[p] →ₗ[ℂ_[p]] Matrix (Fin m) (Fin m) ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]) :
    ((∀ g, B (W g) (β g) = 0) → B = 0) ∧ ((∀ g, B (W g⁻¹)ᵀ (β g) = 0) → B = 0) := by
  obtain ⟨ψ₀, c0, i1, i2, i3⟩ := iy
  obtain ⟨no, -, -, -, -, kr⟩ := boundedRingNoetherianFactorial_holds p V fv
  let Ψ₀ : ContinuousCharacterPoint p V := ⟨ψ₀, c0⟩
  obtain ⟨A, _, _, _, _, ι, al, mx, dv⟩ := exists_localRing_lift_div (vl Ψ) (vl Ψ₀) fun y o => by
    obtain ⟨φ, a, b⟩ := exists_boundedFunction_eq_value y
    exact (b Ψ₀).symm.trans (i1 φ a ((b Ψ).trans o))
  let Ψ' : ContinuousCharacterPoint p O := ⟨Ψ.1.comp j', Ψ.2.comp cj'⟩
  have pb : ∀ a : Br p O, ∃ b : Br p V, vl Ψ b = vl Ψ' a ∧ (vl Ψ₀ b = 0 → vl Ψ' a = 0) := fun a => by
    obtain ⟨φ, s, t⟩ := exists_boundedFunction_eq_value a
    exact ⟨bq (kr O j' (·.comp j') 1 (IsLocallyConstant.const 1) cj' (by simp) φ s), t Ψ', fun o => (t Ψ').symm.trans (i3 φ s o)⟩
  choose c m1 f hf using hW.2
  have cz := rz _ Ψ'.2
  obtain ⟨F, f1, f2⟩ := traces_mem_finite_extension W (A := A) (Subfield.closure (vl Ψ').range) (fun z o => by
      obtain ⟨u, s, v, t, rfl⟩ := Subfield.mem_closure_iff.1 o
      rw [Subring.closure_eq] at s t
      obtain ⟨u, rfl⟩ := s
      obtain ⟨v, rfl⟩ := t
      by_cases k : vl Ψ' v = 0
      · exact ⟨0, by simp [k]⟩
      obtain ⟨a, s, -⟩ := pb u
      obtain ⟨b, t, t'⟩ := pb v
      rw [← s, ← t]
      exact dv a b (mt t' k))
    (fun g (i : J × J) => vl Ψ' (α' (r g (x i.1)) i.2)) (fun g i => Subfield.subset_closure ⟨_, rfl⟩)
    (Fintype.linearCombination _ fun i : J × J => of fun a b => f a b (fun y => vl Ψ' (α' y i.1)) * c a b (x i.2)) fun g => Matrix.ext fun a b => by
      rw [hf, map_cocycle_eq_sum_coordinates (fun y => hα' y Ψ') _ (cz g _ (m1 a b)), Fintype.linearCombination_apply, Matrix.sum_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Function.comp, hα' _ Ψ' _ (m1 a b), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  let Φ : Set (Γ → ℂ_[p]) := insert 1 {φ | ∃ c ∈ ContinuousTwistedCocycles (Ψ.1.comp j), (∀ y, ∃ a, vl Ψ a = c y) ∧ ∃ i, φ = fun g => c (r g (x i))}
  have cz' := rz (Ψ.1.comp j) (Ψ.2.comp cj)
  have hΦ : ∀ φ ∈ Φ, (∀ g, ∃ a, algebraMap A ℂ_[p] a = φ g) ∧ ∀ h, (fun g => φ (g * h)) - φ ∈ IsLocalRing.maximalIdeal A • span A Φ := by
    rintro _ (rfl | ⟨c, s, t, i, rfl⟩)
    · exact ⟨fun _ => ⟨1, map_one _⟩, fun h => (sub_self (1 : Γ → ℂ_[p])).symm ▸ Submodule.zero_mem _⟩
    refine ⟨fun g => (t _).elim fun a k => ⟨_, (al a).trans k⟩, fun h => ?_⟩
    convert sum_mem (t := Finset.univ) fun k _ => smul_mem_smul (r := ι (α (r h (x i)) k - if i = k then 1 else 0)) (n := fun g => c (r g (x k))) ?_ (subset_span (s := Φ) (Or.inr ⟨c, s, t, k, rfl⟩)) using 1
    · funext g
      have := hα (r h (x i)) Ψ _ (cz' g c s)
      simp only [Function.comp] at this
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
      simp only [Algebra.smul_def, al, rm, this]
      simp [sub_mul, Finset.sum_sub_distrib, apply_ite (vl Ψ)]
    · refine mx _ ?_
      obtain ⟨d, u, v⟩ := e1 (Pi.single k 1)
      have := hα (r h (x i)) Ψ₀ d (by rw [show Ψ₀.1.comp j = 1 from i2]; exact u)
      rw [show d (r h (x i)) = d (x i) from congrFun (r1 h d u) _] at this
      simp only [show ∀ l, d (x l) = (Pi.single k 1 : J → ℂ_[p]) l from congrFun v] at this
      simpa [apply_ite (vl Ψ₀), Pi.single_apply, sub_eq_zero] using this.symm
  have mβ : ∀ a b, (β · a b) ∈ span ℂ_[p] Φ := fun a b => by
    obtain ⟨d, u, l, v⟩ := hβ.2 a b
    by_cases k : Ψ.1.comp j = 1
    · convert smul_mem _ (l d) (subset_span (show 1 ∈ Φ from .inl rfl)) using 1
      exact funext fun g => by rw [v, r1 g d (k ▸ u)]; simp
    have w : ∀ i, (fun g => d (r g (x i))) ∈ span ℂ_[p] Φ := fun i => by
      exact (span_le (p := (span ℂ_[p] Φ).comap (LinearMap.funLeft _ _ fun g => r g (x i)))).2 (fun c o => subset_span (Or.inr ⟨c, o.1, o.2, i, rfl⟩)) (zs k u)
    convert sum_mem (t := Finset.univ) fun i _ => smul_mem _ (l fun y => vl Ψ (α y i)) (w i) using 1
    exact funext fun g => by rw [v, map_cocycle_eq_sum_coordinates (fun y => hα y Ψ) _ (cz' g d u)]; simp
  exact ⟨bilinear_eq_zero_of_tsI β hβ.1 (independent_over_span_of_unipotent_at_place (A := A) W hW.1 F f1 f2 Φ hΦ) mβ B, bilinear_eq_zero_of_tsI β hβ.1 (independent_over_span_of_unipotent_at_place (dualMatrixRepresentation W) (span_dualMatrixRepresentation_eq_top W hW.1) F f1 (fun g => (congrArg (· ∈ F) (trace_transpose (W g⁻¹))).mpr (f2 g⁻¹)) Φ hΦ) mβ B⟩
open Kronecker in
theorem span_range_kronecker_eq_top {C : Type} [Field C] {n m : ℕ} (α : Γ → Matrix (Fin n) (Fin n) C) (β : Γ → Matrix (Fin m) (Fin m) C)
    (h : ∀ B : Matrix (Fin m) (Fin m) C →ₗ[C] Matrix (Fin n) (Fin n) C →ₗ[C] C, ((∀ g, B (β g) (α g) = 0) → B = 0) ∧ ((∀ g, B (β g⁻¹)ᵀ (α g) = 0) → B = 0)) :
    span C (Set.range fun g => α g ⊗ₖ β g) = ⊤ ∧ span C (Set.range fun g => (α g⁻¹)ᵀ ⊗ₖ β g) = ⊤ := by
  refine ⟨span_kronecker_eq_top _ _ fun B z => LinearMap.ext₂ fun s t => LinearMap.congr_fun₂ ((h B.flip).1 z) t s, span_kronecker_eq_top _ _ fun B z => ?_⟩
  have := (h (B.flip.compl₁₂ (transposeLinearEquiv _ _ C _).toLinearMap (transposeLinearEquiv _ _ C _).toLinearMap)).2 fun s => by
    have := z s⁻¹
    rwa [inv_inv] at this
  exact LinearMap.ext₂ fun s t => LinearMap.congr_fun₂ this tᵀ sᵀ
omit [TopologicalSpace O] in
theorem value_comp_universalCharacter_comp (j : O →* V) (Ψ : ContinuousCharacterPoint p V) : (vl Ψ).toMonoidHom.comp ((uc p V).comp j) = Ψ.1.comp j := MonoidHom.ext fun _ => rfl
theorem auxiliary_proposition_holds : TensorAtIndependentPointsSimple := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 O le oO K lK r V _ _ _ j j' Ψ n m α β hr fv cj cj' cΨ iy hα hβ
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 O oO
  have := (ub_of_uv hQ u).1
  obtain ⟨_, _, _, u'⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 ⊤ isOpen_univ
  obtain ⟨O', o1, o2⟩ := exists_le_cr_of_ub (ub_of_uv hQ u') oO
  obtain ⟨ρ, -, k⟩ := ((deepGroupProperties_holds p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 O le oO).2 O' o1 o2).2.2 K lK
  obtain rfl : r = fun k => ⇑(ρ k) := funext fun s => funext fun y => Subtype.ext ((hr s y).trans ((k s).2.1 y).symm)
  have kz : ∀ (V : Type) [Group V] [TopologicalSpace V] [IsTopologicalGroup V], HasFreeFiniteRankHomology p V → ∀ j : O →* V, Continuous j → (∃ α : O → _ → Br p V, ∀ y (Ψ : ContinuousCharacterPoint p V), ∀ c ∈ ContinuousTwistedCocycles (Ψ.1.comp j), c y = ∑ i, vl Ψ (α y i) * c (x i)) ∧
      ∀ Ψ : ContinuousCharacterPoint p V, (Ψ.1.comp j ≠ 1 → ContinuousTwistedCocycles (Ψ.1.comp j) ≤ span _ {c | c ∈ ContinuousTwistedCocycles (Ψ.1.comp j) ∧ ∀ y, ∃ a, vl Ψ a = c y}) ∧ ∀ w, SurfaceGroupOuterActions.mu (Ψ.1.comp j ∘ x - 1) w = 0 → ∃ c ∈ ContinuousTwistedCocycles (Ψ.1.comp j), c ∘ x = w := fun V _ _ _ fv j cj => by
    obtain ⟨-, c1, c2⟩ := sectionsFoxVectorsFibres_holds p Q g a b G₀ p2 hQ h3 h4 h5 O h x χ V u fv ((uc p V).comp j) ⟨j, 1, cj, IsLocallyConstant.const 1, fun _ _ => (mul_one _).symm⟩
    choose α₀ _ a1 using c1
    refine ⟨⟨α₀, fun y Ψ c o => a1 y Ψ c (value_comp_universalCharacter_comp j Ψ ▸ o)⟩, fun Ψ => ?_⟩
    obtain ⟨d1, d2, d3⟩ := c2 Ψ _ (value_comp_universalCharacter_comp j Ψ).symm
    refine ⟨fun o => (d2 o).1.le.trans (span_mono ?_), fun w => (d3 w).1⟩
    rintro _ ⟨s, t, rfl⟩
    exact ⟨d1 s t, fun y => ⟨_, rfl⟩⟩
  obtain ⟨⟨α', a2⟩, a3⟩ := kz O (fv_holds₂ (ub_of_uv hQ u)) (.id _) continuous_id
  simp only [MonoidHom.comp_id] at a2 a3
  have b1 : ∀ ψ : Pt p O, Continuous ψ → ∀ s, ∀ d ∈ ContinuousTwistedCocycles ψ, d ∘ ρ s ∈ ContinuousTwistedCocycles ψ := fun ψ c s d o => mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.comp (k s).1, fun y z => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2, (k s).2.2 ψ c]⟩
  have b2 : ∀ s, ∀ d ∈ ContinuousTwistedCocycles (1 : Pt p O), d ∘ ρ s = d := fun s d o => funext fun y => by
    obtain ⟨l, l1, l2⟩ := exists_extension_of_additive_on_open oO d (mem_Zc_iff_continuous_cocycle.1 o).1 fun y z => by simpa using (mem_Zc_iff_continuous_cocycle.1 o).2 y z
    rw [Function.comp, ← l2, ← l2, (k s).2.1]
    exact congrFun ((mem_nn_iff.1 (lK s.2)).2.2 l l1) y
  have b3 : ∀ w, ∃ c ∈ ContinuousTwistedCocycles (1 : Pt p O), c ∘ x = w := fun w => (a3 ⟨1, continuous_const⟩).2 w (by simp [SurfaceGroupOuterActions.mu])
  have fr : ∀ (j j' : O →* V), Continuous j → Continuous j' → SpecialisesTrivialAlong j j' Ψ → ∀ {n m : ℕ} {W : K →* Matrix (Fin n) (Fin n) ℂ_[p]} {β : K →* Matrix (Fin m) (Fin m) ℂ_[p]}, IsSimpleCocycleCoefficientModule (fun k => ⇑(ρ k)) (Ψ.comp j') W → IsSimpleCocycleCoefficientModule (fun k => ⇑(ρ k)) (Ψ.comp j) β →
      ∀ B : Matrix (Fin n) (Fin n) ℂ_[p] →ₗ[ℂ_[p]] Matrix (Fin m) (Fin m) ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p], ((∀ g, B (W g) (β g) = 0) → B = 0) ∧ ((∀ g, B (W g⁻¹)ᵀ (β g) = 0) → B = 0) := fun j j' cj cj' iy n m W β s t => by
    obtain ⟨⟨α₀, a1⟩, c2⟩ := kz V fv j cj
    exact bilinear_eq_zero_of_vanishing_and_dual (x := x) fv cj cj' (Ψ := ⟨Ψ, cΨ⟩) iy (fun _ _ _ => by rw [map_mul]; rfl) b1 b2 b3 α₀ a1 α' a2 (c2 ⟨Ψ, cΨ⟩).1 s t
  exact iy.elim (fun iy => span_range_kronecker_eq_top α β (fr j j' cj cj' iy hβ hα)) fun iy => ⟨span_kronecker_eq_top _ _ fun B => (fr j' j cj' cj iy hα hβ B).1, span_kronecker_eq_top _ _ fun B => (fr j' j cj' cj iy hα hβ B).2⟩
end ProPGrothendieck.VirtuallySolubleAction
