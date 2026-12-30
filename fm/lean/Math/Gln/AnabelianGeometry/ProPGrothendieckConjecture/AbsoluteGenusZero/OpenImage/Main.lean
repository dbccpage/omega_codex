import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open PadicInt ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [Fact p.Prime]
theorem pow_toZModPow_pow_appr {k : Type} [Field k] {z : k} {n : ℕ} (h : z ^ p ^ n = 1) (s t : ℤ_[p]) : (z ^ (toZModPow n s).val) ^ t.appr n = z ^ (s * t).appr n := by
  rw [← pow_mul]
  refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).1 ?_) h
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact (map_mul (toZModPow n) s t).symm
theorem apply_rootOfUnity_eq_pow_cyclotomicCharacter {K Ω k : Type} [Field K] [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [Field k] (ι : Ω →+* k) {σ : Ω ≃ₐ[K] Ω} {g : k → k}
    (a : ∀ y, ι (σ y) = g (ι y)) {z : k} {n : ℕ} (h : z ^ p ^ n = 1) : g z = z ^ (toZModPow n (cy p K Ω σ).1).val := by
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ n)
  obtain ⟨i, -, rfl⟩ := (hw.map_of_injective ι.injective).eq_pow_of_pow_eq_one h
  rw [← map_pow, ← a, ← map_pow]
  exact congrArg ι (cyclotomicCharacter.spec p (MulSemiringAction.toRingAut _ _ σ) _ (by rw [pow_right_comm, hw.pow_eq_one, one_pow]))
theorem exists_openSubgroup_subset_image {K Ω E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group E] [TopologicalSpace E] [Pf E]
    (π : E →ₜ* (Ω ≃ₐ[K] Ω)) (s : Function.Surjective π) {W : Set E} (o : IsOpen W) (m : 1 ∈ W) : ∃ U : OpenSubgroup (Ω ≃ₐ[K] Ω), ∀ σ ∈ U, ∃ e ∈ W, π e = σ := by
  have := π.toMonoidHom.isOpenMap_of_sigmaCompact s π.continuous W o
  obtain ⟨L, f, l⟩ := (krullTopology_mem_nhds_one_iff K Ω _).1 (this.mem_nhds ⟨1, m, map_one _⟩)
  exact ⟨⟨L.fixingSubgroup, L.fixingSubgroup_isOpen⟩, fun σ h => l h⟩
theorem kp_one₂ {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} (O : Subgroup P) : CuspidalAut.PreservesLayerAndCuspClasses (1 : CuspidalAut S) O := ⟨O.map_id, fun _ => .rfl⟩
theorem crossRatioTransport_of_layersGenusZero (ly : LayersGenusZero) (ex : SubfieldMapExtension) (sa : RootsInFiniteCyclotomicExtension) : CrossRatioTransport := by
  intro p _ r K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ κ ι u ζ ka A al O a b c d e g α l s t pa hα ⟨U, hU⟩ ⟨U', hU'⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have H : AllLayersGenusZero X.S := ly p r P X.S
  obtain ⟨l', q⟩ := (H O l).2.2.2 α
  have y : ∀ c, ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses (CuspidalAut.mp α O) (α.1.2.2 a) (α.1.2.2 b) (α.1.2.2 c) := fun c s => ⟨mt (q _ _).1.1 s.1, mt (q _ _).1.1 s.2.1, mt (q _ _).1.1 s.2.2⟩
  have s' := y c s
  have t' := y d t
  choose v hv using fun n => al _ a b c d (l.step n s.1)
  choose v' hv' using fun n => al _ (α.1.2.2 a) (α.1.2.2 b) (α.1.2.2 c) (α.1.2.2 d) (l'.step n s'.1)
  obtain ⟨x, hx⟩ := al O a b c d l
  obtain ⟨x', hx'⟩ := al _ (α.1.2.2 a) (α.1.2.2 b) (α.1.2.2 c) (α.1.2.2 d) l'
  have n0 := fun n => (H.mv l A (kp_one₂ O) s t (one_mem _) (one_mem _) (one_smul _ _).symm (one_smul _ _).symm n).1
  have n1 := fun n => (H.mv l' A (kp_one₂ _) s' t' (one_mem _) (one_mem _) (one_smul _ _).symm (one_smul _ _).symm n).1
  have rt : ∀ n, (v' n / X.π e (v n)) ^ p ^ n = x' / X.π e x := fun n => ι.injective (by
    rw [map_pow, map_div₀, map_div₀, pa, pa, div_pow, ← map_pow, ← map_pow g, map_pow, hv, hv', hx, hx', A.root _ _ _ _ _ _ l s t, A.root _ _ _ _ _ _ l' s' t'])
  have cj : Continuous fun f : E => e⁻¹ * f * e := by fun_prop
  obtain ⟨V, hV⟩ := exists_openSubgroup_subset_image X.π X.surj (((U'.isOpen.inter (ka.2 _ l')).inter ((U.isOpen.inter (ka.2 _ l)).preimage cj))) (by
    refine ⟨⟨one_mem U', ?_⟩, ?_⟩
    · show CuspidalAut.PreservesLayerAndCuspClasses (κ 1) _
      rw [map_one]; exact kp_one₂ _
    · show e⁻¹ * 1 * e ∈ (U : Set E) ∩ _
      rw [mul_one, inv_mul_cancel]
      refine ⟨one_mem U, show CuspidalAut.PreservesLayerAndCuspClasses (κ 1) _ from ?_⟩
      rw [map_one]; exact kp_one₂ _)
  rw [← hx, ← hx', ← pa, ← map_div₀]
  refine ι.toMonoidHom.isOfFinOrder (sa p K Ω V _ (fun n => v' n / X.π e (v n)) ?_ fun n => ⟨rt n, fun σ m c1 => ?_⟩)
  · rw [← rt 0]
    refine pow_ne_zero _ (div_ne_zero (fun z => n1 0 (by rw [← hv', z, map_zero])) ((map_ne_zero _).2 fun z => n0 0 (by rw [← hv, z, map_zero])))
  obtain ⟨f, ⟨⟨m1, k1⟩, m2, k2⟩, rfl⟩ := hV σ m
  obtain ⟨γ, hγ⟩ := letI := ι.toAlgebra; (ex Ω (PadicAlgCl p) (X.π f).toRingEquiv).1
  have pf : ExtendsGaloisImage X ι f γ := fun y => (hγ y).symm
  have pc : ExtendsGaloisImage X ι (e⁻¹ * f * e) (g⁻¹ * γ * g) := fun y => g.injective (by
    rw [← pa, ← AlgEquiv.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel_left, map_mul, AlgEquiv.mul_apply, pf, pa]
    exact (g.apply_symm_apply _).symm)
  have c2 : cy p K Ω (X.π (e⁻¹ * f * e)) = 1 := by rw [map_mul, map_mul, map_mul, map_mul, c1, mul_one, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  obtain ⟨i, mi, ei⟩ := k2.2 c
  obtain ⟨j, mj, ej⟩ := k2.2 d
  have w : ∀ {c i}, (κ (e⁻¹ * f * e)).1.2.2 c = i • c → (κ f).1.2.2 (α.1.2.2 c) = α.1.1 i • α.1.2.2 c := fun {c i} h => by
    rw [← CuspidalAut.smul, ← h, hα]
    show (κ f * κ e).1.2.2 c = (κ e * κ (e⁻¹ * f * e)).1.2.2 c
    rw [← map_mul, ← map_mul, mul_assoc, mul_inv_cancel_left]
  have e1 := (H.mv l A k2 s t mi mj ei ej n).2
  have e2 := (H.mv l' A k1 s' t' (x := α.1.1 i) (y := α.1.1 j) ⟨i, mi, rfl⟩ ⟨j, mj, rfl⟩ (w ei) (w ej) n).2
  rw [hU _ m2 _ pc c2 n] at e1
  rw [hU' _ m1 _ pf c1 n, (q a b).2.1 i mi, (q a b).2.1 j mj] at e2
  have z := (A.prim n).pow_eq_one
  replace e1 := congrArg g e1
  rw [map_mul, map_mul, map_pow, map_pow, apply_rootOfUnity_eq_pow_cyclotomicCharacter ι pa z, pow_toZModPow_pow_appr z, pow_toZModPow_pow_appr z, ← (ka.1 e).2, ← hα,
    show g ((g⁻¹ * γ * g : RingAut _) _) = γ (g _) from g.apply_symm_apply _] at e1
  apply ι.injective
  rw [pf, map_div₀, pa, hv, hv', map_div₀, div_eq_div_iff ((map_ne_zero _).2 ((map_ne_zero _).2 (n0 n))) ((map_ne_zero _).2 (n0 n))]
  refine mul_left_cancel₀ (pow_ne_zero ((α.1.2.1 * ps O a b i).appr n) ((A.prim n).ne_zero (pow_ne_zero n (Fact.out : p.Prime).ne_zero))) ?_
  rw [← mul_assoc, e2, mul_left_comm, e1]; ring
end ProPGrothendieck.AbsoluteGenusZero
