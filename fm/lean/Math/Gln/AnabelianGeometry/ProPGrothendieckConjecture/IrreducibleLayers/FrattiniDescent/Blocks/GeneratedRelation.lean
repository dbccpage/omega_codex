import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocycleExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [Fact p.Prime] {I J : Type} [Finite I]
theorem continuous_padicInt_to_padicComplex₃ : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
theorem continuous_map_of_continuous_ringHom {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B] {f : A →+* B} (c : Continuous f) : Continuous (map (σ := J) f) :=
  continuous_pi fun d => c.comp (continuous_coeff _ d)
theorem exists_translated_substitution (ζ : I → ℂ_[p]) {n : ℕ} (h : ∀ i, ζ i ^ p ^ n = 1) (a : I → MvPowerSeries J ℤ_[p]) (ha : ∀ i, constantCoeff (a i) = 0) :
    ∃ ev : MvPowerSeries I ℤ_[p] →+* SurfaceGroupOuterActions.PS p J, Continuous ev ∧ ∀ i, ev (X i) = C (ζ i) * (1 + map (zC p) (a i)) - 1 := by
  let S : Subring ℂ_[p] :=
    { carrier := Metric.closedBall 0 1
      mul_mem' := fun u v => mem_closedBall_zero_iff.2 ((norm_mul_le _ _).trans (mul_le_one₀ (mem_closedBall_zero_iff.1 u) (norm_nonneg _) (mem_closedBall_zero_iff.1 v)))
      one_mem' := by simp
      add_mem' := fun u v => mem_closedBall_zero_iff.2 ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_closedBall_zero_iff.1 u) (mem_closedBall_zero_iff.1 v)))
      zero_mem' := by simp
      neg_mem' := fun u => by simpa using u }
  have : CompleteSpace S := (Metric.isClosed_closedBall (x := (0 : ℂ_[p])) (ε := 1)).completeSpace_coe
  have := isLinearTopology_of_norm_le_one (S := S) fun x => mem_closedBall_zero_iff.1 x.2
  let φ : ℤ_[p] →+* S := (zC p).codRestrict S fun z => mem_closedBall_zero_iff.2 ((norm_algebraMap' ℂ_[p] z.1).trans_le z.2)
  have l : ∀ i, ‖ζ i - 1‖ < 1 := fun i => HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ (e := n) (by simp [h])
  let z : I → S := fun i => ⟨ζ i - 1, mem_closedBall_zero_iff.2 (l i).le⟩
  have he : HasEval fun i => C (z i + 1) * (1 + map φ (a i)) - 1 := ⟨fun k => LinearTopology.isTopologicallyNilpotent_of_constantCoeff (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
    simpa [ha] using l k)), by simp [Filter.cofinite_eq_bot]⟩
  have c' : Continuous ((C : S →+* MvPowerSeries J S).comp φ) := continuous_C.comp (continuous_padicInt_to_padicComplex₃.subtype_mk _)
  refine ⟨(map S.subtype).comp (eval₂Hom c' he), (continuous_map_of_continuous_ringHom (f := S.subtype) continuous_subtype_val).comp (coe_eval₂Hom c' he ▸ continuous_eval₂ c' he), fun k => ?_⟩
  rw [RingHom.comp_apply, coe_eval₂Hom, eval₂_X, show zC p = S.subtype.comp φ from rfl, map_comp]
  simp [z]
theorem exists_deformed_substitution (a : I → MvPowerSeries J ℤ_[p]) (ha : ∀ i, constantCoeff (a i) = 1) (n : I → ℤ) : ∃ e : MvPowerSeries I ℤ_[p] →+* PowerSeries (SurfaceGroupOuterActions.PS p J),
    (∀ k, Continuous fun f => PowerSeries.coeff k (e f)) ∧ ∀ i, e (1 + X i) = PowerSeries.C (map (zC p) (a i)) * (1 + n i • PowerSeries.X) := by
  have := isLinearTopology_of_norm_le_one (S := ℤ_[p]) PadicInt.norm_le_one
  have he : HasEval (S := MvPowerSeries Unit (MvPowerSeries J ℤ_[p])) fun i => C (a i) * (1 + n i • X ()) - 1 := ⟨fun k => LinearTopology.isTopologicallyNilpotent_of_constantCoeff
    (isTopologicallyNilpotent_of_constantCoeff_zero (by simp [ha])), by simp [Filter.cofinite_eq_bot]⟩
  have c' : Continuous ((C : _ →+* MvPowerSeries Unit (MvPowerSeries J ℤ_[p])).comp C) := continuous_C.comp continuous_C
  refine ⟨(map (map (zC p))).comp (eval₂Hom c' he), fun k => (continuous_coeff _ (.single () k)).comp ((continuous_map_of_continuous_ringHom (continuous_map_of_continuous_ringHom continuous_padicInt_to_padicComplex₃)).comp (coe_eval₂Hom c' he ▸ continuous_eval₂ c' he)), fun k => ?_⟩
  rw [RingHom.comp_apply, map_add, map_one, coe_eval₂Hom, eval₂_X]
  simp
  rfl
end
section
variable {V R : Type} [Group V] [CommRing R]
theorem exists_freeGroup_cochain_with_values {I : Type} (x : I → V) (ω : V →* R) (z : V → V → R) (z1 : ∀ a, z 1 a = 0) (z2 : ∀ a b c, z a b + z (a * b) c = ω a * z b c + z a (b * c)) (w : I → R) :
    ∃ B : FreeGroup I → R, (∀ i, B (.of i) = w i) ∧ ∀ s t, B (s * t) = B s + ω (FreeGroup.lift x s) * B t + z (FreeGroup.lift x s) (FreeGroup.lift x t) := by
  let E := cocycleExtensionType (A := ⊤) (ψ := ω) (z := fun a b => ⟨z a b, trivial⟩) ⟨fun _ _ _ => trivial, fun a => Subtype.ext (z1 a), z2⟩
  let φ : FreeGroup I →* E := FreeGroup.lift fun i => (⟨w i, trivial⟩, x i)
  have o : ∀ i, φ (.of i) = (⟨w i, trivial⟩, x i) := fun i => FreeGroup.lift_apply_of
  have : (MonoidHom.mk' (fun a : E => a.2) fun _ _ => rfl).comp φ = FreeGroup.lift x := FreeGroup.ext_hom _ _ fun i => (congrArg (·.2) (o i)).trans (FreeGroup.lift_apply_of (f := x) (x := i)).symm
  exact ⟨fun a => (φ a).1.1, fun i => congrArg (·.1.1) (o i), fun a b => by rw [← this]; simp only [map_mul]; rfl⟩
theorem obstruction_killed_by_denominator {g : ℕ} {x : Fin g ⊕ Fin g → V} (hx : rel (x ∘ .inl) (x ∘ .inr) = 1) (χ ψ : V →* R) {v c : V → R} (hc : ∀ s t, c (s * t) = c s + χ s * c t) (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (i : Fin g) :
    ∃ w : _ → R, ∀ M : _ → GL (Fin 3) R, (∀ k, (M k).1 = !![ψ (x k) * χ (x k), (ψ (x (.inl i)) * χ (x (.inl i)) - 1) * v (x k) * χ (x k), w k; 0, χ (x k), c (x k); 0, 0, 1]) → rel (M ∘ .inl) (M ∘ .inr) = 1 := by
  obtain ⟨B, b1, b2⟩ := exists_freeGroup_cochain_with_values x (ψ * χ) (fun s t => v s * χ s * c t) (fun a => by simp [twistedCocycle_one hv]) (fun r s t => by simp only [hv, hc, map_mul, MonoidHom.mul_apply]; ring) 0
  set π := FreeGroup.lift x
  let ρ := rel (FreeGroup.of ∘ .inl) ((FreeGroup.of : Fin g ⊕ Fin g → _) ∘ .inr)
  obtain ⟨D, d1, d2⟩ := exists_freeGroup_cochain_with_values x (ψ * χ) 0 (fun _ => rfl) (fun _ _ _ => by simp) (Pi.single (.inr i) (-B ρ))
  have o : ∀ k, π (.of k) = x k := fun k => FreeGroup.lift_apply_of
  refine ⟨Pi.single (.inr i) (-B ρ), fun M hM => ?_⟩
  generalize hd : ψ (x (.inl i)) * χ (x (.inl i)) - 1 = d at hM
  obtain ⟨φ, hφ⟩ := f3_mat (χ.comp π) (ψ.comp π) (v := fun s => d * v (π s)) (c := c ∘ π) (b := fun s => d * B s + D s) (fun s t => by simp [hc]) (fun s t => by simp [hv]; ring)
    fun s t => by simp [b2, d2, π]; ring
  obtain rfl : M = φ ∘ .of := funext fun k => Units.ext (by rw [hM, Function.comp, hφ]; simp [o, b1, d1])
  have r : π ρ = 1 := (ProSigmaSurfaceGroups.rel_comp_map π _ _).symm.trans (by simpa only [← Function.comp_assoc, show π ∘ .of = x from funext o] using hx)
  have s : D ρ = -(d * B ρ) := by
    rw [twistedCocycle_rel (ψ := (ψ * χ).comp π) (c := D) fun s t => by simp [d2, π]]
    simp [o, d1, Pi.single_apply, hd]
  refine (ProSigmaSurfaceGroups.rel_comp_map φ _ _).trans (Units.ext ((hφ ρ).trans ?_))
  simp [r, s, twistedCocycle_one hv, twistedCocycle_one hc, Matrix.one_fin_three]
theorem exists_characters_of_finite_abelian_quotient {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (U : Subgroup V) [U.Normal] [U.FiniteIndex] (h : ∀ a b, a * b * a⁻¹ * b⁻¹ ∈ U) : ∃ (I : Type) (_ : CommGroup I) (_ : Fintype I) (ψ : I →* V →* F),
    Function.Injective ψ ∧ (∀ φ, (∃ i, ψ i = φ) ↔ U ≤ φ.ker) ∧ ∀ y, (y ∈ U → ∑ i, ψ i y = U.index) ∧ (y ∉ U → ∑ i, ψ i y = 0) := by
  let _ : CommGroup (V ⧸ U) := { QuotientGroup.Quotient.group U with
    mul_comm := fun a b => QuotientGroup.induction_on a fun a => QuotientGroup.induction_on b fun b => QuotientGroup.eq.2 (by simpa [mul_assoc] using h b⁻¹ a⁻¹) }
  have : NeZero (Monoid.exponent (V ⧸ U)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have c := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (V ⧸ U) F
  have : Finite ((V ⧸ U) →* Fˣ) := Nat.finite_of_card_ne_zero (c ▸ Nat.card_pos.ne')
  have := Fintype.ofFinite ((V ⧸ U) →* Fˣ)
  let ψ : ((V ⧸ U) →* Fˣ) →* V →* F := ⟨⟨fun i => (Units.coeHom F).comp (i.comp (QuotientGroup.mk' U)), rfl⟩, fun _ _ => rfl⟩
  have k : ∀ i, ∀ y ∈ U, ψ i y = 1 := fun i y m => show (i y).1 = 1 by simp [(QuotientGroup.eq_one_iff y).2 m]
  refine ⟨_, inferInstance, this, ψ, fun i j e => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun y => Units.ext (DFunLike.congr_fun e y)), fun φ => ⟨?_, fun m => ?_⟩, fun y => ⟨fun m => ?_, fun m => ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact k i
  · exact ⟨QuotientGroup.lift U φ.toHomUnits fun y t => Units.ext (m t), rfl⟩
  · simp [k _ y m, ← Nat.card_eq_fintype_card, c, Subgroup.index]
  · obtain ⟨i, t⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (V ⧸ U) F (mt (QuotientGroup.eq_one_iff y).1 m)
    exact sum_hom_units_eq_zero (ψ.flip y) fun e => t (Units.ext (DFunLike.congr_fun e i))
theorem reflTransGen_of_closure_eq_top {I Z : Type} [CommGroup I] [Finite I] [Group Z] {z : I →* Z} (b : Function.Bijective z) {S : Set Z} (h : Subgroup.closure S = ⊤) {r : I → I → Prop}
    (k : ∀ g, z g ∈ S → g ≠ 1 → ∀ i, r i (g * i)) (i j : I) : Relation.ReflTransGen r i j := by
  let T : Submonoid I := ⟨⟨{g | ∀ i, Relation.ReflTransGen r i (g * i)}, fun a b i => (b i).trans (mul_assoc _ _ i ▸ a _)⟩, fun i => by rw [one_mul]⟩
  let T' : Subgroup I := ⟨T, fun {g} a => Submonoid.powers_le.2 a (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers g)))⟩
  obtain ⟨g, a, e⟩ := (h.ge.trans ((Subgroup.closure_le (T'.map z)).2 fun s m => by
    obtain ⟨g, rfl⟩ := b.2 s
    refine ⟨g, ?_, rfl⟩
    by_cases n : g = 1
    · exact n ▸ T'.one_mem
    · exact fun i => .single (k g m n i))) (Subgroup.mem_top (z (j / i)))
  simpa [b.1 e] using a i
end
end ProPGrothendieck.IR
