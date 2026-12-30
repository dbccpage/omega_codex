import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.TowerMaps.ClosedSubfield

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem n4_fs (fs : ProjectivelyMultiplicativeMap) {k F G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field G] (α : k →+* F) (β : k →+* G) (φ : F → G)
    (h1 : ∀ x a b, φ (α a * x + α b) = β a * φ x + β b) (h2 : ∀ x c, β c = φ x → α c = x) (h3 : ∀ x y, ∃ c ≠ 0, φ (x * y) = β c * (φ x * φ y)) :
    ∃ Φ : F →+* G, ∀ x, Φ x = φ x := by
  let := α.toAlgebra
  let := β.toAlgebra
  have h := fs k F G φ h1 (fun x ⟨c, e⟩ => ⟨c, h2 x c e⟩) fun x y => let ⟨c, a, b⟩ := h3 x y; ⟨.mk0 c a, b⟩
  exact ⟨⟨⟨⟨φ, by simpa using h1 0 0 1⟩, fun x y => (h x y).2⟩, by simpa using h1 0 0 0, fun x y => (h x y).1⟩, fun _ => rfl⟩
theorem n4_ext {T A B : Type} [Field T] [Field A] [Field B] [Algebra T A] [Algebra.IsAlgebraic T A] [IsAlgClosed B] (Φ : T →+* B) :
    ∃ θ : A →+* B, ∀ z, θ (algebraMap T A z) = Φ z := by
  let := Φ.toAlgebra
  exact ⟨(IsAlgClosed.lift : A →ₐ[T] B), (IsAlgClosed.lift : A →ₐ[T] B).commutes⟩
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K Ω Ω' E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {L' : IntermediateField K Ω'}
  [Algebra.IsAlgebraic L' Ω'] {e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E}
variable (P e φ j) in
def TowerMapRelation (x : Ω') (y : Ω) : Prop := ∃ (A : Type) (_ : Field A) (_ : Algebra K A) (_ : IsAlgClosed A) (ι : A →ₐ[K] Ω') (θ : A →ₐ[K] Ω) (S : Finset Ω) (a : A),
  IsEquivariantNearOneOnTower P e φ j ι θ S ∧ ι a = x ∧ θ a = y
theorem n4_ex (n3p : N3') (H : n4D p P e φ j) {x} (hx : MemMaximalProPExtension L' P x) : ∃ y, TowerMapRelation P e φ j x y := by
  by_cases a : IsAlgebraic K x
  · exact ⟨_, algebraicClosure K Ω', _, _, IsAlgClosure.isAlgClosed K, val _, (val _).comp e.toAlgHom, ∅, ⟨x, mem_algebraicClosure_iff.2 a⟩,
      ⟨fun a c h => congrArg (fun z => (e z : Ω)) (Subtype.ext h), fun s _ t h a b _ => H.compatOnConstants s t h a b⟩, rfl, rfl⟩
  · obtain ⟨B, _, _, _, ι, b, e0, -, h⟩ := n4_loc n3p H hx a
    obtain ⟨S, -, ⟨θ, h⟩, -⟩ := h ∅
    exact ⟨_, B, _, _, inferInstance, ι, θ, S, b, h, e0, rfl⟩
theorem towerMapRelation_unique (n3p : N3') (H : n4D p P e φ j) {x y y'} (hx : MemMaximalProPExtension L' P x) (h : TowerMapRelation P e φ j x y) (h' : TowerMapRelation P e φ j x y') : y = y' := by
  classical
  obtain ⟨A, _, _, _, ι1, θ1, S1, a1, g1, e1, rfl⟩ := h
  obtain ⟨A', _, _, _, ι2, θ2, S2, a2, g2, e2, rfl⟩ := h'
  by_cases a : IsAlgebraic K x
  · exact (g1.1 a1 ⟨x, mem_algebraicClosure_iff.2 a⟩ e1).trans (g2.1 a2 ⟨x, mem_algebraicClosure_iff.2 a⟩ e2).symm
  obtain ⟨B, _, _, _, ι, b, e0, u, h⟩ := n4_loc n3p H hx a
  obtain ⟨S, hS, -, h⟩ := h (S1 ∪ S2)
  obtain ⟨κ1, k1⟩ := u _ ι1 a1 e1
  obtain ⟨κ2, k2⟩ := u _ ι2 a2 e2
  rw [← ι1.toRingHom.injective ((k1 b).trans (e0.trans e1.symm)), ← ι2.toRingHom.injective ((k2 b).trans (e0.trans e2.symm))]
  exact h (θ1.comp κ1) (θ2.comp κ2)
    ⟨fun a c h => g1.1 _ c ((k1 a).trans h), fun s hs t h a b ha hb => g1.2 s (fun z hz => hs z (hS (Finset.mem_union_left _ hz))) t h (κ1 a) (κ1 b) (k1 a ▸ ha) (by rwa [k1, k1])⟩
    ⟨fun a c h => g2.1 _ c ((k2 a).trans h), fun s hs t h a b ha hb => g2.2 s (fun z hz => hs z (hS (Finset.mem_union_right _ hz))) t h (κ2 a) (κ2 b) (k2 a ▸ ha) (by rwa [k2, k2])⟩
theorem n4_eqv (H : n4D p P e φ j) {x y s t} (h : TowerMapRelation P e φ j x y) (e0 : φ s = j t) : TowerMapRelation P e φ j (t x) (s y) := by
  classical
  obtain ⟨A, _, _, _, ι, θ, S, a, g, rfl, rfl⟩ := h
  refine ⟨A, _, _, inferInstance, (t.restrictScalars K).toAlgHom.comp ι, (s.restrictScalars K).toAlgHom.comp θ, S.image s, a, ⟨fun a c h => ?_, fun s' hs t' h a b ha hb => ?_⟩, rfl, rfl⟩
  · have m : ι a ∈ algebraicClosure K Ω' := mem_algebraicClosure_iff.2 ((isAlgebraic_algHom_iff (t.restrictScalars K).toAlgHom t.injective).1
      ((show (c : Ω') = t (ι a) from h.symm) ▸ mem_algebraicClosure_iff.1 c.2))
    exact (congrArg s (g.1 a ⟨_, m⟩ rfl)).trans (H.compatOnConstants s t e0 ⟨_, m⟩ c h.symm).symm
  · refine s.eq_symm_apply.1 (g.2 (s⁻¹ * s' * s) (fun z hz => s.symm_apply_eq.2 (hs _ (Finset.mem_image_of_mem _ hz))) (t⁻¹ * t' * t)
      (by simp only [map_mul, map_inv, h, e0]) a b ?_ (t.eq_symm_apply.2 hb))
    exact t.symm_apply_apply (ι a) ▸ n4_st ha t⁻¹
omit [CharZero K] [IsAlgClosed Ω] [IsAlgClosed Ω'] [Algebra.IsAlgebraic L Ω] [Algebra.IsAlgebraic L' Ω'] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] in
theorem n4_cs {A : Type} [Field A] [Algebra K A] [IsAlgClosed A] {ι : A →ₐ[K] Ω'} {θ : A →ₐ[K] Ω} {S} (g : IsEquivariantNearOneOnTower P e φ j ι θ S) (c : algebraicClosure K Ω') :
    ∃ a, ι a = c ∧ θ a = e c :=
  let ⟨a, h⟩ := n4_rng ι ι.fieldRange.algebraMap_mem (mem_algebraicClosure_iff.1 c.2); ⟨a, h, g.1 a c h⟩
theorem n4_mul (ki : ConstantOfAllPPowerRoots) (H : n4D p P e φ j) {x y x' y' w} (hx : MemMaximalProPExtension L' P x) (hy : MemMaximalProPExtension L' P y) (x0 : x ≠ 0) (y0 : y ≠ 0) (h1 : TowerMapRelation P e φ j x x') (h2 : TowerMapRelation P e φ j y y')
    (h3 : TowerMapRelation P e φ j (x * y) w) : ∃ c ≠ 0, w = e c * (x' * y') := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨A1, _, _, _, ι1, θ1, S1, a1, g1, rfl, rfl⟩ := h1
  obtain ⟨A2, _, _, _, ι2, θ2, S2, a2, g2, rfl, rfl⟩ := h2
  obtain ⟨A3, _, _, _, ι3, θ3, S3, a3, g3, e3, rfl⟩ := h3
  obtain ⟨S4, g4⟩ := exists_finset_fix_of_memMaximalProPExtension H hx
  obtain ⟨S5, g5⟩ := exists_finset_fix_of_memMaximalProPExtension H hy
  obtain ⟨M, f1, hL, hB, _, -⟩ := n4_up H.fg (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5)
  have z3 : θ3 a3 ≠ 0 := (map_ne_zero _).2 ((map_ne_zero ι3).1 (e3 ▸ mul_ne_zero x0 y0))
  have z0 : θ1 a1 * θ2 a2 ≠ 0 := mul_ne_zero ((map_ne_zero _).2 ((map_ne_zero _).1 x0)) ((map_ne_zero _).2 ((map_ne_zero _).1 y0))
  have key : ∀ n, ∃ u ∈ M, u ^ p ^ n = θ3 a3 / (θ1 a1 * θ2 a2) := fun n => by
    have pn := pow_pos hp.pos n
    obtain ⟨b1, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a1 pn
    obtain ⟨b2, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a2 pn
    simp only [map_pow] at *
    obtain ⟨b3, e4⟩ := n4_rng (F := ι3.fieldRange) ι3 (fun c => c.2) (z := ι1 b1 * ι2 b2)
      (.of_pow pn (by rw [mul_pow, ← e3]; exact isAlgebraic_algebraMap (⟨_, a3, rfl⟩ : ι3.fieldRange)))
    replace e4 : ι3 b3 = ι1 b1 * ι2 b2 := e4
    obtain rfl : b3 ^ p ^ n = a3 := ι3.toRingHom.injective (show ι3 _ = ι3 _ by rw [map_pow, e4, e3, mul_pow])
    refine ⟨θ3 b3 / (θ1 b1 * θ2 b2), mem_of_forall_algEquiv_fix fun s0 => ?_, by rw [div_pow, mul_pow, map_pow]⟩
    obtain ⟨s, hs, e5⟩ : ∃ s : Ω ≃ₐ[L] Ω, (∀ z ∈ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5, s z = z) ∧ ∀ z, s0 z = s z :=
      ⟨hsC 1 hL s0, fun z hz => s0.commutes ⟨z, hB z hz⟩, fun _ => rfl⟩
    simp only [Finset.mem_union, or_imp, forall_and] at hs
    obtain ⟨t, ht⟩ := H.js (φ s)
    have ku : ∀ z : Ω', z ^ p ^ n ≠ 0 → t z ^ p ^ n = z ^ p ^ n → ∃ c : algebraicClosure K Ω', c * z = t z := fun z a b =>
      ⟨⟨t z / z, mem_algebraicClosure_iff.2 (.of_pow pn (by rw [div_pow, b, div_self a]; exact isAlgebraic_one))⟩, div_mul_cancel₀ _ (fun c => a (by rw [c, zero_pow pn.ne']))⟩
    obtain ⟨c1, k1⟩ := ku _ x0 (g4 s hs.1.2 t ht.symm)
    obtain ⟨c2, k2⟩ := ku _ y0 (g5 s hs.2 t ht.symm)
    obtain ⟨d1, i1, j1⟩ := n4_cs g1 c1
    obtain ⟨d2, i2, j2⟩ := n4_cs g2 c2
    obtain ⟨d3, i3, j3⟩ := n4_cs g3 (c1 * c2)
    have t1 := n4_root hp H.pP hx
    have t2 := n4_root hp H.pP hy
    have l1 := g1.2 s hs.1.1.1.1 t ht.symm b1 (d1 * b1) t1 (by rw [map_mul, i1, k1])
    have l2 := g2.2 s hs.1.1.1.2 t ht.symm b2 (d2 * b2) t2 (by rw [map_mul, i2, k2])
    have l3 := g3.2 s hs.1.1.2 t ht.symm b3 (d3 * b3) (fun u hu => by rw [e4, map_mul, t1 u hu, t2 u hu])
      (by rw [map_mul, i3, e4, map_mul, ← k1, ← k2, MulMemClass.coe_mul]; ring)
    have z4 : θ3 (d3 * b3) ≠ 0 := l3 ▸ (map_ne_zero s).2 fun a => z3 (by rw [map_pow, a, zero_pow pn.ne'])
    rw [e5, map_div₀, map_mul, ← l1, ← l2, ← l3]
    rw [map_mul, j3, map_mul, MulMemClass.coe_mul] at z4 ⊢
    rw [map_mul, map_mul, j1, j2, mul_mul_mul_comm, mul_div_mul_left _ _ (left_ne_zero_of_mul z4)]
  have m : θ3 a3 / (θ1 a1 * θ2 a2) ∈ M := let ⟨u, a, b⟩ := key 0; b ▸ pow_mem a _
  have a := (ki p K M hp.one_lt (fg_top_iff.2 (essFiniteType_iff.2 f1)) ⟨_, m⟩ fun n => let ⟨u, a, b⟩ := key n; ⟨⟨u, a⟩, Subtype.ext b⟩).algHom M.val
  refine ⟨e.symm ⟨_, mem_algebraicClosure_iff.2 a⟩, (map_ne_zero _).2 fun b => div_ne_zero z3 z0 (congrArg Subtype.val b), ?_⟩
  rw [e.apply_symm_apply]
  exact (div_mul_cancel₀ _ z0).symm
theorem n4_core (n3p : N3') (fs : ProjectivelyMultiplicativeMap) (ki : ConstantOfAllPPowerRoots) (H : n4D p P e φ j) :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  let T := (fixedField ((MaximalProPKernel L' P).map (ProPGrothendieck.Ge L').subtype)).restrictScalars K
  have hT : ∀ z, z ∈ T ↔ MemMaximalProPExtension L' P z := fun z => IntermediateField.mem_fixedField_iff _ z
  have hL : L' ≤ T := fun z hz => (hT z).2 fun t _ => t.commutes ⟨z, hz⟩
  have hk : algebraicClosure K Ω' ≤ T := fun z hz => (hT z).2 (n4_c (mem_algebraicClosure_iff.1 hz))
  clear_value T
  have := hs_alg hL
  have := hs_gal L'
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω') := charZero_of_injective_algebraMap (algebraMap K _).injective
  choose ψ hψ using fun z : T => n4_ex n3p H ((hT z).1 z.2)
  have un : ∀ (z : T) y, TowerMapRelation P e φ j z y → ψ z = y := fun z y => towerMapRelation_unique n3p H ((hT z).1 z.2) (hψ z)
  have h1 : ∀ x a b, ψ (inclusion hk a * x + inclusion hk b) = e a * ψ x + e b := fun x a b => un _ _ <| by
    obtain ⟨A, _, _, _, ι, θ, S, c, g, e1, e2⟩ := hψ x
    obtain ⟨d1, i1, j1⟩ := n4_cs g a
    obtain ⟨d2, i2, j2⟩ := n4_cs g b
    exact ⟨A, _, _, inferInstance, ι, θ, S, d1 * c + d2, g, by rw [map_add, map_mul, i1, i2, e1]; rfl, by rw [map_add, map_mul, j1, j2, e2]⟩
  have h0 : ψ 0 = 0 := by simpa using h1 0 0 0
  obtain ⟨Φ, hΦ⟩ := n4_fs fs (inclusion hk).toRingHom ((val _).comp e.toAlgHom).toRingHom ψ h1 (fun x c h => by
    obtain ⟨A, _, _, _, ι, θ, S, a, g, e1, e2⟩ := hψ x
    obtain ⟨d, i1, j1⟩ := n4_cs g c
    obtain rfl : d = a := θ.toRingHom.injective (j1.trans (h.trans e2.symm))
    exact Subtype.ext (i1.symm.trans e1)) fun x y => by
      rcases eq_or_ne x 0 with rfl | x0
      · exact ⟨1, one_ne_zero, by rw [zero_mul, h0, zero_mul, mul_zero]⟩
      rcases eq_or_ne y 0 with rfl | y0
      · exact ⟨1, one_ne_zero, by rw [mul_zero, h0, mul_zero, mul_zero]⟩
      exact n4_mul ki H ((hT x).1 x.2) ((hT y).1 y.2) (fun a => x0 (Subtype.ext a)) (fun a => y0 (Subtype.ext a)) (hψ x) (hψ y) (hψ (x * y))
  obtain ⟨θ0, hθ⟩ := n4_ext (A := Ω') Φ
  have a1 : ∀ z, MemMaximalProPExtension L' P z → TowerMapRelation P e φ j z (θ0 z) := fun z hz => ((hθ ⟨z, (hT z).2 hz⟩).trans (hΦ _)).symm ▸ hψ ⟨z, (hT z).2 hz⟩
  have a2 : ∀ c : algebraicClosure K Ω', θ0 c = e c := fun c => by
    obtain ⟨A, _, _, _, ι, θ, S, a, g, e1, e2⟩ := a1 c ((hT _).1 (hk c.2))
    exact e2.symm.trans (g.1 a c e1)
  have a3 : ∀ s t, φ s = j t → ∀ z, MemMaximalProPExtension L' P z → θ0 (t z) = s (θ0 z) := fun s t h z hz => towerMapRelation_unique n3p H (n4_st hz t) (a1 _ (n4_st hz t)) (n4_eqv H (a1 z hz) h)
  let θ : Ω' →ₐ[K] Ω := ⟨θ0, fun c => (a2 (algebraMap K _ c)).trans (congrArg Subtype.val (e.commutes c))⟩
  have m : ∀ z : L', θ z ∈ L := fun z => mem_of_forall_algEquiv_fix fun s => by
    obtain ⟨t, h⟩ := H.js (φ s)
    exact (a3 s t h.symm z ((hT z).1 (hL z.2))).symm.trans (congrArg θ0 (t.commutes z))
  refine ⟨(θ.comp L'.val).codRestrict L.toSubalgebra m, ⟨θ, a2, fun _ => rfl, fun s t h => ?_⟩, fun f ⟨θ', b1, b2, b3⟩ => AlgHom.ext fun z => Subtype.ext ?_⟩
  · obtain ⟨u, hu⟩ := H.js (φ s)
    have : u⁻¹ * t ∈ j.ker := H.jk.ge (n4_mem fun z hz => u.symm_apply_eq.2 (θ0.injective ((h z).trans (a3 s u hu.symm z hz).symm)))
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm.trans hu
  · obtain ⟨ρ, -, ρ2⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := L') (L' := L) θ'.toRingHom fun c => ⟨f c, (b2 c).symm⟩
    refine towerMapRelation_unique n3p H ((hT z).1 (hL z.2)) ⟨Ω', _, _, inferInstance, .id K Ω', θ', ∅, z, ⟨fun a c h => (congrArg θ' h).trans (b1 c), fun s _ t h a b ha hb => ?_⟩, rfl, b2 z⟩
      (a1 z ((hT z).1 (hL z.2)))
    exact (congrArg θ' (hb.trans (n4_eq H (h.symm.trans (b3 s _ (ρ2 s)).symm) ha))).trans (ρ2 s a)
set_option linter.unusedVariables false in
theorem n4_of (hY : CharacterDiscOfFreeGroup ∧ ProperRingLawsAndGerms ∧ ProperSmallGrowthVanishing ∧ AnalyticAlgebraDomainProperties ∧ TT ∧ SL ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ KoszulCocycleRows ∧ KernelValuesFinrank) (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (n3p : N3') (fs : ProjectivelyMultiplicativeMap) (ki : ConstantOfAllPPowerRoots) : N4 := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ N e _ _ _ _ φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 _ b3 b4
  subst b3
  exact n4_core n3p fs ki ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b4⟩
end ProPGrothendieck.HyperbolicCurves
