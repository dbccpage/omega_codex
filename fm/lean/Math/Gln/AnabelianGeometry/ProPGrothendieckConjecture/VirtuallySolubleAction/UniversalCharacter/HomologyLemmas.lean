import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology Classical
theorem exists_freeGroup_cochain_eq {I K : Type} [CommRing K] (ψ χ : FreeGroup I →* K) {v c : FreeGroup I → K} (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (hc : ∀ s t, c (s * t) = c s + χ s * c t) (w : I → K) :
    ∃ B : FreeGroup I → K, (∀ i, B (.of i) = w i) ∧ ∀ s t, B (s * t) = B s + ψ s * χ s * B t + v s * χ s * c t := by
  simpa only [FreeGroup.lift_of_apply, MonoidHom.mul_apply] using exists_freeGroup_cochain_with_values FreeGroup.of (ψ * χ) (fun s t => v s * χ s * c t) (by simp [twistedCocycle_one hv]) (fun a b d => by simp only [hv, hc, map_mul, MonoidHom.mul_apply]; ring) w
theorem freeGroup_cocycle_eq_zero_of_generators {I K : Type} [CommRing K] {ψ : FreeGroup I →* K} {v : FreeGroup I → K} (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (h : ∀ i, v (.of i) = 0) (s) : v s = 0 := by
  induction s using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => exact twistedCocycle_one hv
  | of i => exact h i
  | inv_of i a => rw [twistedCocycle_inv hv, a]; simp
  | mul s t a b => simp [hv, a, b]
theorem exists_smul_dual_eq_of_ker_le {K W : Type} [Field K] [AddCommGroup W] [Module K W] (f g : Module.Dual K W) (h : ∀ a, f a = 0 → g a = 0) : ∃ l : K, l • f = g :=
  Submodule.mem_span_singleton.1 (Submodule.span_mono Set.range_const_subset (mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => f) fun a m => h a ((Submodule.mem_iInf _).1 m ())))
theorem foxDerivative_specialisation_aux {I A K : Type} [Fintype I] [DecidableEq I] [CommRing A] [CommRing K] (e : A →+* K) {θ : FreeGroup I →* A} {ψ : FreeGroup I →* K} {δ : I → FreeGroup I → A} (d1 : ∀ i j, δ i (.of j) = Pi.single (M := fun _ => A) i 1 j)
    (d2 : ∀ i s t, δ i (s * t) = δ i s + θ s * δ i t) (h : ∀ s, ψ s = e (θ s)) {v : FreeGroup I → K} (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (s) : v s = ∑ i, e (δ i s) * v (.of i) :=
  sub_eq_zero.1 (freeGroup_cocycle_eq_zero_of_generators (ψ := ψ) (v := fun s => v s - ∑ i, e (δ i s) * v (.of i)) (fun s t => by
    simp only [hv, d2, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, h]; ring) (fun i => by simp [d1, Pi.single_apply, apply_ite e]) s)
theorem fox_derivative_aux_key {I A K : Type} [Fintype I] [DecidableEq I] [CommRing A] [CommRing K] (e : A →+* K) {θ θ' : FreeGroup I →* A} {ψ χ : FreeGroup I →* K} {δ δ' : I → FreeGroup I → A} {β : I → I → FreeGroup I → A}
    (d1 : ∀ i j, δ i (.of j) = Pi.single (M := fun _ => A) i 1 j) (d2 : ∀ i s t, δ i (s * t) = δ i s + θ s * δ i t) (d1' : ∀ i j, δ' i (.of j) = Pi.single (M := fun _ => A) i 1 j) (d2' : ∀ i s t, δ' i (s * t) = δ' i s + θ' s * δ' i t)
    (b2 : ∀ i j s t, β i j (s * t) = β i j s + θ s * θ' s * β i j t + δ i s * θ' s * δ' j t) (h : ∀ s, ψ s = e (θ s)) (h' : ∀ s, χ s = e (θ' s)) {v c B : FreeGroup I → K} (hv : ∀ s t, v (s * t) = v s + ψ s * v t)
    (hc : ∀ s t, c (s * t) = c s + χ s * c t) (hB : ∀ s t, B (s * t) = B s + ψ s * χ s * B t + v s * χ s * c t) (s t) : B (s * t) - ∑ i, ∑ j, e (β i j (s * t)) * v (.of i) * c (.of j) =
      B s - ∑ i, ∑ j, e (β i j s) * v (.of i) * c (.of j) + (ψ * χ) s * (B t - ∑ i, ∑ j, e (β i j t) * v (.of i) * c (.of j)) := by
  have : ∀ i j, e (β i j (s * t)) * v (.of i) * c (.of j) = e (β i j s) * v (.of i) * c (.of j) + ψ s * χ s * (e (β i j t) * v (.of i) * c (.of j)) + χ s * (e (δ i s) * v (.of i) * (e (δ' j t) * c (.of j))) := fun i j => by
    simp only [b2, map_add, map_mul, h, h']; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => this i j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← foxDerivative_specialisation_aux e d1' d2' h' hc]
  rw [← Finset.sum_mul, ← foxDerivative_specialisation_aux e d1 d2 h hv, hB, MonoidHom.mul_apply]
  ring
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {ω : O →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x ω)
include p2 hQ u
theorem pr_apply_eq_sum_generators (y) : ∃ (α : _ → SurfacePowerSeriesRing p h) (γ : Matrix _ _ (MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p])), ∀ (e : _ →+* ℂ_[p]) (e₁ e₂ e₃ : SurfacePowerSeriesRing p h →+* ℂ_[p]) ψ χ v c b, Continuous e → Continuous e₁ → Continuous e₂ → Continuous e₃ →
    (∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i)) → (∀ y, e₃ (ω y) = e₂ (ω y) * e₁ (ω y)) → ψ = e₂.toMonoidHom.comp ω → χ = e₁.toMonoidHom.comp ω → v ∈ ContinuousTwistedCocycles ψ → c ∈ ContinuousTwistedCocycles χ → IsCupProductPrimitive₂ ψ χ v c b →
    b y = ∑ i, e₃ (α i) * b (x i) + ∑ i, ∑ j, e (γ i j) * v (x i) * c (x j) := by
  obtain ⟨α, γ, k⟩ := t_conj_range_of_uv f2_holds p2 hQ u ⟨y, trivial⟩
  refine ⟨α, γ, ?_⟩
  rintro e e₁ e₂ e₃ _ _ v c b c0 c1 c2 c3 q q3 rfl rfl hv hc hb
  exact k ℂ_[p] e e₁ e₂ e₃ (v ∘ Subtype.val) (c ∘ Subtype.val) (b ∘ Subtype.val) c0 c1 c2 c3 (fun i => ⟨(q i).1, (q i).2, by rw [← u.2.2.2, q3, mul_comm]⟩)
    ((comp_val_top_mem_cocycles_iff (ψ := e₁.toMonoidHom.comp ω)).2 hc) ((comp_val_top_mem_cocycles_iff (ψ := e₂.toMonoidHom.comp ω)).2 hv) (hb.1.comp continuous_subtype_val) fun s t => (hb.2 s t).trans (by simp [q3])
theorem exists_pr_comp_eq_of_rel_eq_one {e : MvPowerSeries ((Fin h ⊕ Fin h) × Bool) ℤ_[p] →+* ℂ_[p]} {e₁ e₂ : SurfacePowerSeriesRing p h →+* ℂ_[p]} {ψ χ v c w} (c0 : Continuous e) (c1 : Continuous e₁) (c2 : Continuous e₂) (q : ∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i))
    (a : ψ = e₂.toMonoidHom.comp ω) (b : χ = e₁.toMonoidHom.comp ω) (hv : v ∈ ContinuousTwistedCocycles ψ) (hc : c ∈ ContinuousTwistedCocycles χ) (M : Fin h ⊕ Fin h → GL (Fin 3) ℂ_[p])
    (hM : ∀ i, (M i).1 = !![ψ (x i) * χ (x i), v (x i) * χ (x i), w i; 0, χ (x i), c (x i); 0, 0, 1]) (r : rel (M ∘ .inl) (M ∘ .inr) = 1) : ∃ b, IsCupProductPrimitive₂ ψ χ v c b ∧ b ∘ x = w := by
  subst a b
  obtain ⟨b, l, m, n⟩ := (t_conj_range_of_uv f3_holds p2 hQ u ℂ_[p] e e₁ e₂ (v ∘ Subtype.val) (c ∘ Subtype.val) w c0 c1 c2 q ((comp_val_top_mem_cocycles_iff (ψ := e₁.toMonoidHom.comp ω)).2 hc) ((comp_val_top_mem_cocycles_iff (ψ := e₂.toMonoidHom.comp ω)).2 hv)).2 fun M' h' => by
    rwa [show M' = M from funext fun i => Units.ext (by rw [h', hM, ← u.2.2.2]; rfl)]
  exact ⟨fun y => b ⟨y, trivial⟩, ⟨l.comp (continuous_id.subtype_mk _), fun s t => m ⟨s, trivial⟩ ⟨t, trivial⟩⟩, n⟩
end
attribute [local irreducible] vl CocycleSectionsAlongFamily ContinuousTwistedCocycles
set_option maxHeartbeats 600000 in
theorem primitivesFromValuesAndPairing_holds : PrimitivesFromValuesAndPairing := by
  rintro p _ Q _ _ _ _ _ _ g a b G p2 hQ h3 h4 h5 U h x ω V _ _ _ u fv θ θ' F F'
  obtain ⟨-, α1, z1⟩ := sectionsFoxVectorsFibres_holds p Q g a b G p2 hQ h3 h4 h5 U h x ω V u fv θ F
  obtain ⟨-, α2, z2⟩ := sectionsFoxVectorsFibres_holds p Q g a b G p2 hQ h3 h4 h5 U h x ω V u fv θ' F'
  obtain ⟨j, ζ, cj, z, hθ⟩ := F
  obtain ⟨j', ζ', cj', z', hθ'⟩ := F'
  have ub := ub_of_uv hQ u
  obtain ⟨ω₂, u₂⟩ := exists_isUniversalCharacterBasis_pi ub Bool
  obtain ⟨e, ce, he⟩ := exists_continuous_ringHom_comp_eq u₂ fv (θ := θ'.comp (Pi.evalMonoidHom _ true) * θ.comp (Pi.evalMonoidHom _ false)) (j := fun y => j' (y true) * j (y false)) (ζ := ζ'.comp (Pi.evalMonoidHom _ true) * ζ.comp (Pi.evalMonoidHom _ false))
    (by fun_prop) ((IsLocallyConstant.comp_continuous z' (continuous_apply true)).mul (IsLocallyConstant.comp_continuous z (continuous_apply false))) fun Ψ y => by simp [hθ, hθ']; ring
  obtain ⟨e₃, c3, h3⟩ := exists_continuous_ringHom_comp_eq ub fv (θ := θ * θ') (j := fun y => j y * j' y) (ζ := ζ * ζ') (by fun_prop) (IsLocallyConstant.mul z z') fun Ψ y => by simp [hθ, hθ']; ring
  obtain ⟨e₂, c2, rfl⟩ := exists_continuous_ringHom_comp_eq ub fv cj z hθ
  obtain ⟨e₁, c1, rfl⟩ := exists_continuous_ringHom_comp_eq ub fv cj' z' hθ'
  have q0 : ∀ b i, ω₂ (Pi.mulSingle b (x i)) = 1 + X (i, b) := fun b i => by convert u₂.2.2.2.2.1 (i, b); skip
  have q : ∀ i, e (X (i, true)) = e₁ (X i) ∧ e (X (i, false)) = e₂ (X i) := fun i =>
    ⟨by simpa [q0, u.2.2.2] using DFunLike.congr_fun he (Pi.mulSingle true (x i)), by simpa [q0, u.2.2.2] using DFunLike.congr_fun he (Pi.mulSingle false (x i))⟩
  have q3 : ∀ y, e₃ (ω y) = e₂ (ω y) * e₁ (ω y) := DFunLike.congr_fun h3
  have cv := fun Ψ {I : Type} {e : MvPowerSeries I ℤ_[p] →+* Br p V} (c : Continuous e) => show Continuous ((vl Ψ).comp e) from (continuous_boundedFunctionRing_value Ψ).comp c
  let π : FreeGroup (Fin h ⊕ Fin h) →* U := FreeGroup.lift x
  let r : FreeGroup (Fin h ⊕ Fin h) := rel (.of ∘ .inl) (.of ∘ .inr)
  have πr : π r = 1 := (ProSigmaSurfaceGroups.rel_comp_map π _ _).symm.trans (by simpa [π, Function.comp_def] using u.2.1.2.1)
  have q' : ∀ Ψ i, (vl Ψ).comp e (X (i, true)) = (vl Ψ).comp e₁ (X i) ∧ (vl Ψ).comp e (X (i, false)) = (vl Ψ).comp e₂ (X i) := fun Ψ i => by simp [q]
  have E : ∀ Ψ (e : SurfacePowerSeriesRing p h →+* Br p V), (vl Ψ).toMonoidHom.comp (e.toMonoidHom.comp ω) = ((vl Ψ).comp e).toMonoidHom.comp ω := fun _ _ => MonoidHom.ext fun _ => rfl
  have E1 := (E · e₁)
  have E2 := (E · e₂)
  generalize e₂.toMonoidHom.comp ω = θ, e₁.toMonoidHom.comp ω = θ' at *
  choose δ d1 d2 using fun (φ : U →* Br p V) i => exists_freeGroup_cochain_eq (φ.comp π) 1 (v := 0) (c := 0) (by simp) (by simp) (Pi.single i 1)
  simp only [MonoidHom.one_apply, mul_one, Pi.zero_apply, add_zero, mul_zero] at d2
  choose β b1 b2 using fun i j => exists_freeGroup_cochain_eq _ _ (d2 θ i) (d2 θ' j) 0
  refine ⟨fun i j => -β i j r, fun y => ?_, ?_⟩
  · obtain ⟨α, γ, k⟩ := pr_apply_eq_sum_generators p2 hQ u y
    exact ⟨e₃ ∘ α, γ.map e, fun Ψ ψ χ v c b s t hv hc hb => by
      simpa only [Function.comp_apply, Matrix.map_apply, RingHom.comp_apply] using k _ _ _ _ ψ χ v c b (cv Ψ ce) (cv Ψ c1) (cv Ψ c2) (cv Ψ c3) (q' Ψ) (by simp [q3]) (s.trans (E2 Ψ)) (t.trans (E1 Ψ)) hv hc hb⟩
  intro Ψ ψ χ hψ hχ
  have key : ∀ v c B : _ → ℂ_[p], (∀ s t, v (s * t) = v s + ψ.comp π s * v t) → (∀ s t, c (s * t) = c s + χ.comp π s * c t) → (∀ s t, B (s * t) = B s + ψ.comp π s * χ.comp π s * B t + v s * χ.comp π s * c t) →
      B r = mu ((ψ * χ) ∘ x - 1) (B ∘ .of) - ∑ i, ∑ j, vl Ψ (-β i j r) * v (.of i) * c (.of j) := fun v c B hv hc hB => by
    rw [eq_add_of_sub_eq (twistedCocycle_rel (c := fun s => B s - ∑ i, ∑ j, vl Ψ (β i j s) * v (.of i) * c (.of j)) (fox_derivative_aux_key (vl Ψ) (d1 θ) (d2 θ) (d1 θ') (d2 θ') b2 (by simp [hψ]) (by simp [hχ]) hv hc hB) (.of ∘ .inl) (.of ∘ .inr))]
    simp [mu, b1, π, r, -Fintype.sum_sum_type]
  have A : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ w, (∃ b, IsCupProductPrimitive₂ ψ χ v c b ∧ b ∘ x = w) ↔ mu ((ψ * χ) ∘ x - 1) w = ∑ i, ∑ j, vl Ψ (-β i j r) * v (x i) * c (x j) := fun v hv c hc w => by
    have k := key (v ∘ π) (c ∘ π)
    have hv' : ∀ s t, (v ∘ π) (s * t) = (v ∘ π) s + ψ.comp π s * (v ∘ π) t := fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 hv).2]
    have hc' : ∀ s t, (c ∘ π) (s * t) = (c ∘ π) s + χ.comp π s * (c ∘ π) t := fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 hc).2]
    refine ⟨?_, fun o => ?_⟩
    · rintro ⟨b, hb, rfl⟩
      have := k (b ∘ π) hv' hc' fun s t => by simp [hb.2]
      rw [Function.comp, πr, show b 1 = 0 by simpa [twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hv).2] using hb.2 1 1, eq_comm, sub_eq_zero] at this
      simpa [π, Function.comp_def, -Fintype.sum_sum_type] using this
    · obtain ⟨B, B1, B2⟩ := exists_freeGroup_cochain_eq _ _ hv' hc' w
      have := k B hv' hc' B2
      rw [show B ∘ .of = w from funext B1, o] at this
      obtain ⟨φ, hφ⟩ := f3_mat _ _ hc' hv' B2
      refine exists_pr_comp_eq_of_rel_eq_one p2 hQ u (cv Ψ ce) (cv Ψ c1) (cv Ψ c2) (q' Ψ) (hψ.trans (E2 Ψ)) (hχ.trans (E1 Ψ)) hv hc (φ ∘ .of) (fun i => by rw [Function.comp_apply, hφ, B1]; simp [π])
        ((ProSigmaSurfaceGroups.rel_comp_map φ _ _).trans (Units.ext ((hφ r).trans ?_)))
      rw [this]
      simp [πr, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hv).2, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 hc).2, π, Matrix.one_fin_three]
  refine ⟨A, fun o => ?_⟩
  have o' : ∀ y, ψ y * χ y = 1 := DFunLike.congr_fun o
  have uq : ∀ ψ' : Pt p U, ψ' * χ = 1 → ψ' = ψ := fun ψ' k => by rw [← mul_one ψ', ← o, mul_comm ψ, ← mul_assoc, k, one_mul]
  have cχ : Continuous χ := by rw [hχ, E1]; exact (cv Ψ c1).comp u.2.2.1
  refine ⟨le_antisymm (Submodule.span_le.2 fun c ⟨hc, k⟩ => ?_) (Submodule.span_mono ?_), le_antisymm (Submodule.span_le.2 fun c m => m.1) fun c hc => Submodule.subset_span ⟨hc, fun v m ψ' k => ?_⟩⟩
  · let L : Module.Dual ℂ_[p] (Fin h ⊕ Fin h → ℂ_[p]) := ∑ i, ∑ j, (vl Ψ (-β i j r) * c (x j)) • LinearMap.proj i
    have hL : ∀ α, L α = ∑ i, ∑ j, vl Ψ (-β i j r) * α i * c (x j) := fun α => by simp [L, mul_right_comm, -Fintype.sum_sum_type]
    obtain ⟨l, hl⟩ := exists_smul_dual_eq_of_ker_le (kaPhi (ψ ∘ x - 1)) L (fun α m => by
      obtain ⟨v, hv, rfl⟩ := ((z1 Ψ ψ hψ).2.2 α).1 ((koszulMap_eq_mu _ _).symm.trans m)
      obtain ⟨b, hb⟩ := k v hv ψ o
      exact (hL _).trans (((A v hv c hc _).1 ⟨b, hb, rfl⟩).symm.trans (by simp [o, mu])))
    have hc' := add_mem hc (Submodule.smul_mem _ l (character_sub_one_mem_Zc cχ))
    have := (cocycle_generators_eq_zero_of_rel (ψ := ψ.comp π) (χ := χ.comp π) (c := (c + l • fun u => χ u - 1) ∘ π) (fun _ => o' _) (fun s t => by simp only [Function.comp, map_mul π, (mem_Zc_iff_continuous_cocycle.1 hc').2]; rfl) (.of ∘ .inl) (.of ∘ .inr)).2 fun α α' => by
      obtain ⟨v, v1, hv⟩ := exists_freeGroup_cochain_eq (ψ.comp π) 1 (v := 0) (c := 0) (by simp) (by simp) (Sum.elim α α')
      simp only [MonoidHom.one_apply, mul_one, Pi.zero_apply, add_zero, mul_zero] at hv
      have hc' : ∀ s t, (c ∘ π) (s * t) = (c ∘ π) s + χ.comp π s * (c ∘ π) t := fun s t => by simp [(mem_Zc_iff_continuous_cocycle.1 hc).2]
      obtain ⟨B, -, B2⟩ := exists_freeGroup_cochain_eq _ _ hv hc' 0
      refine ⟨v, fun s => B s + l * (v s * χ (π s)), hv, fun s t => ?_, fun i => ⟨v1 _, v1 _⟩, ?_⟩
      · simp only [B2, hv, map_mul, MonoidHom.comp_apply, Function.comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (B t + l * v t * χ (π t)) * o' (π s)
      · have := LinearMap.congr_fun hl (v ∘ .of)
        rw [hL, LinearMap.smul_apply, koszulMap_eq_mu] at this
        show B r + l * (v r * χ (π r)) = 0
        rw [key v _ B hv hc' B2, πr, twistedCocycle_rel hv, o]
        simp only [π, Function.comp, FreeGroup.lift_apply_of, MonoidHom.comp_apply] at this ⊢
        rw [← this]; simp [mu]
    refine Submodule.mem_span_singleton.2 ⟨-l, funext fun y => ?_⟩
    obtain ⟨α, -, f⟩ := α2 y
    have f := f Ψ (c + l • fun u => χ u - 1) (by rwa [← hχ])
    rw [Finset.sum_eq_zero (by rintro (i | i) -; exacts [mul_eq_zero_of_right _ (by simpa [π] using (this i).1), mul_eq_zero_of_right _ (by simpa [π] using (this i).2)])] at f
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at f ⊢
    linear_combination -f
  · rintro _ rfl
    exact ⟨character_sub_one_mem_Zc cχ, fun v hv ψ' k => uq ψ' k ▸ ⟨v * χ, (mem_Zc_iff_continuous_cocycle.1 hv).1.mul cχ, fun s t => by simp only [Pi.mul_apply, (mem_Zc_iff_continuous_cocycle.1 hv).2, map_mul]; ring⟩⟩
  · obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.1 m
    exact uq ψ' k ▸ ⟨-l • c, (mem_Zc_iff_continuous_cocycle.1 hc).1.const_smul _, fun s t => by simp only [Pi.smul_apply, (mem_Zc_iff_continuous_cocycle.1 hc).2, smul_eq_mul]; ring⟩
end ProPGrothendieck.VirtuallySolubleAction
