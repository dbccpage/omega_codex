import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.PurityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.TowerMaps.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.RootOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.Lemmas.Part03

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField ProPGrothendieck.HyperbolicCurves
section
variable {K Ω Ω' : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω]
  {L' : IntermediateField K Ω'} [Algebra.IsAlgebraic L' Ω'] (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) (α : (Ω ≃ₐ[L] Ω) ≃ₜ* (Ω' ≃ₐ[L'] Ω'))
def isLocallyEquivariantOnSubfield {A : Type} [Field A] [Algebra K A] (ι : A →ₐ[K] Ω') (θ : A →ₐ[K] Ω) (S : Finset Ω) : Prop :=
  (∀ a (c : algebraicClosure K Ω'), ι a = c → θ a = e c) ∧ ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ S, s x = x) → ∀ t, α s = t → ∀ a b, ι b = t (ι a) → θ b = s (θ a)
def closedSubfieldRelation (x : Ω') (y : Ω) : Prop := ∃ (A : Type) (_ : Field A) (_ : Algebra K A) (_ : IsAlgClosed A) (ι : A →ₐ[K] Ω') (θ : A →ₐ[K] Ω) (S : Finset Ω) (a : A),
  isLocallyEquivariantOnSubfield e α ι θ S ∧ ι a = x ∧ θ a = y
theorem exists_finset_fixed_imp_image_fixed (S' : Finset Ω') : ∃ S : Finset Ω, ∀ s : Ω ≃ₐ[L] Ω, (∀ z ∈ S, s z = z) → ∀ z ∈ S', α s z = z :=
  hs_fin (((isOpen_fixing_finset S').preimage α.continuous).mem_nhds (x := 1) fun z _ => DFunLike.congr_fun (map_one α) z)
variable {e α}
theorem q4_rng (fg : L.FG) {A B : Type} [Field A] [Algebra K A] [IsAlgClosed A] [Field B] [IsAlgClosed B] (θ : A →ₐ[K] Ω) (η : B →+* Ω) (S : Finset Ω)
    (h : ∀ s : Ω ≃ₐ[L] Ω, (∀ z ∈ S, s z = z) → (∀ a, s (θ a) = θ a) → ∀ b, s (η b) = η b) (b : B) : η b ∈ θ.fieldRange := by
  classical
  have := hs_gal L
  let : Algebra A Ω := θ.toRingHom.toAlgebra
  obtain ⟨T, hT⟩ := fg
  let E := adjoin A ((T ∪ S : Finset Ω) : Set Ω)
  have le : ∀ x ∈ L, x ∈ E := fun x m => (adjoin_le_iff (F := K) (T := E.toSubfield.toIntermediateField fun y => θ.commutes y ▸ E.algebraMap_mem (algebraMap K A y))).2
    (fun y o => subset_adjoin A _ (Finset.mem_coe.2 (Finset.mem_union_left _ o))) (hT.ge m)
  have m : ∀ b, η b ∈ E := fun b => by
    let M : IntermediateField L Ω := E.toSubfield.toIntermediateField fun y => le _ y.2
    show η b ∈ M
    rw [← InfiniteGalois.fixedField_fixingSubgroup M, mem_fixedField_iff]
    exact fun s m => h s (fun z o => (mem_fixingSubgroup_iff _ _).1 m _ (subset_adjoin A _ (Finset.mem_coe.2 (Finset.mem_union_right _ o))))
      (fun a => (mem_fixingSubgroup_iff _ _).1 m _ (E.algebraMap_mem a)) b
  exact n4_rng θ (F := A) (fun c => ⟨c, rfl⟩) ((rootOrder_holds 2 A E one_lt_two (fg_top_iff.2 (essFiniteType_iff.2 (fg_adjoin_finset _))) ⟨_, m b⟩ fun n =>
    (IsAlgClosed.exists_pow_nat_eq b (n := 2 ^ n) (by positivity)).elim fun y o => ⟨⟨_, m y⟩, Subtype.ext ((map_pow η y _).symm.trans (congrArg η o))⟩).algHom E.val)
theorem closedSubfieldRelation_unique (z0 : Z0) (fg : L.FG) (fg' : L'.FG) {x y y'} (h : closedSubfieldRelation e α x y) (h' : closedSubfieldRelation e α x y') : y = y' := by
  classical
  obtain ⟨A, _, _, _, ι1, θ1, S1, a1, g1, e1, rfl⟩ := h
  obtain ⟨A', _, _, _, ι2, θ2, S2, a2, g2, e2, rfl⟩ := h'
  by_cases a : IsAlgebraic K x
  · exact (g1.1 a1 ⟨x, mem_algebraicClosure_iff.2 a⟩ e1).trans (g2.1 a2 ⟨x, mem_algebraicClosure_iff.2 a⟩ e2).symm
  obtain ⟨S', hS'⟩ := exists_finset_fixed_imp_image_fixed α.symm (S1 ∪ S2)
  obtain ⟨L2, f2, h, x2, _, h2⟩ := n4_up fg' (insert x S')
  obtain ⟨S, hS⟩ := exists_finset_fixed_imp_image_fixed α (insert x S')
  obtain ⟨B, _, _, _, ι, M, _, hf, tr, hM, ⟨b, e0⟩, u⟩ := n4_geo L2 f2 (x2 x (Finset.mem_insert_self _ _)) a
  obtain ⟨κ1, k1⟩ := u _ ι1 a1 e1
  obtain ⟨κ2, k2⟩ := u _ ι2 a2 e2
  rw [← ι1.toRingHom.injective ((k1 b).trans (e0.trans e1.symm)), ← ι2.toRingHom.injective ((k2 b).trans (e0.trans e2.symm))]
  have := hs_gal L2
  have := hs_gal M
  obtain ⟨r, r1, r2⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := M) (L' := L2) ι.toRingHom fun c => ⟨⟨_, (hM c).1 c.2⟩, rfl⟩
  have r3 : Function.Surjective r := fun t => n4_gal r.range (isCompact_range r1).isClosed t fun z hz =>
    t.commutes ⟨z, (hM z).2 (mem_of_forall_algEquiv_fix fun s => (r2 s z).symm.trans (congrArg ι (hz _ ⟨s, rfl⟩)))⟩
  let i := hsC (M1 := L') (M2 := L2) 1 h
  have f : ∀ t, ∀ z ∈ S1 ∪ S2, α.symm (i t) z = z := fun t => hS' _ fun z o => t.commutes ⟨z, x2 z (Finset.mem_insert_of_mem o)⟩
  have q1 : ∀ t b, (θ1.comp κ1) (r t b) = α.symm (i t) ((θ1.comp κ1) b) := fun t b =>
    g1.2 _ (fun z o => f t z (Finset.mem_union_left _ o)) _ (α.apply_symm_apply _) (κ1 b) (κ1 (r t b)) (by rw [k1, k1]; exact r2 t b)
  have q2 : ∀ t b, (θ2.comp κ2) (r t b) = α.symm (i t) ((θ2.comp κ2) b) := fun t b =>
    g2.2 _ (fun z o => f t z (Finset.mem_union_right _ o)) _ (α.apply_symm_apply _) (κ2 b) (κ2 (r t b)) (by rw [k2, k2]; exact r2 t b)
  change (θ1.comp κ1) b = (θ2.comp κ2) b
  generalize θ1.comp κ1 = φ at *
  generalize θ2.comp κ2 = ψ at *
  have le : ∀ φ ψ : B →ₐ[K] Ω, (∀ t b, φ (r t b) = α.symm (i t) (φ b)) → (∀ t b, ψ (r t b) = α.symm (i t) (ψ b)) → ψ.fieldRange ≤ φ.fieldRange := fun φ ψ q1 q2 _ ⟨b, o⟩ =>
    o ▸ q4_rng fg φ ψ.toRingHom S (fun s v w b => by
      have k : α.symm (i (hsU (α s) (h2 _ (hS s v)))) = s := α.symm_apply_eq.2 (AlgEquiv.ext fun _ => rfl)
      have := q2 (hsU (α s) (h2 _ (hS s v))) b
      rw [φ.toRingHom.injective ((q1 _ b).trans (by rw [k]; exact w b)), k] at this
      exact this.symm) b
  let c : B ≃ₐ[K] B := ((AlgEquiv.ofInjectiveField ψ).trans (equivOfEq (le_antisymm (le φ ψ q1 q2) (le ψ φ q2 q1)))).trans (AlgEquiv.ofInjectiveField φ).symm
  have hc : ∀ b, φ (c b) = ψ b := fun b => congrArg Subtype.val ((AlgEquiv.ofInjectiveField φ).apply_symm_apply _)
  have := z0 (.mk K B M hf (tr.trans_ne one_ne_zero)) c.toRingEquiv ∅ fun g _ _ y => by
    obtain ⟨t, rfl⟩ := r3 g
    exact φ.toRingHom.injective (((hc _).trans (q2 t y)).trans ((q1 t (c y)).trans (congrArg _ (hc y))).symm)
  exact (congrArg φ (DFunLike.congr_fun this b)).symm.trans (hc b)
theorem q4_eqv (ov : ∀ s, ∀ x y : algebraicClosure K Ω', (y : Ω') = α s x → (e y : Ω) = s (e x)) {x y s t} (h : closedSubfieldRelation e α x y) (e0 : α s = t) : closedSubfieldRelation e α (t x) (s y) := by
  classical
  obtain ⟨A, _, _, _, ι, θ, S, a, g, rfl, rfl⟩ := h
  refine ⟨A, _, _, inferInstance, (t.restrictScalars K).toAlgHom.comp ι, (s.restrictScalars K).toAlgHom.comp θ, S.image s, a, ⟨fun a c h => ?_, fun s' hs t' h a b hb => ?_⟩, rfl, rfl⟩
  · have m : ι a ∈ algebraicClosure K Ω' := mem_algebraicClosure_iff.2 ((isAlgebraic_algHom_iff (t.restrictScalars K).toAlgHom t.injective).1
      ((show (c : Ω') = t (ι a) from h.symm) ▸ mem_algebraicClosure_iff.1 c.2))
    exact (congrArg s (g.1 a ⟨_, m⟩ rfl)).trans (ov s ⟨_, m⟩ c (e0 ▸ h.symm)).symm
  · exact s.eq_symm_apply.1 (g.2 (s⁻¹ * s' * s) (fun z hz => s.symm_apply_eq.2 (hs _ (Finset.mem_image_of_mem _ hz))) (t⁻¹ * t' * t)
      (by simp only [map_mul, map_inv, h, e0]) a b (t.eq_symm_apply.2 hb))
theorem q4_cs {A : Type} [Field A] [Algebra K A] [IsAlgClosed A] {ι : A →ₐ[K] Ω'} {θ : A →ₐ[K] Ω} {S} (g : isLocallyEquivariantOnSubfield e α ι θ S) (c : algebraicClosure K Ω') :
    ∃ a, ι a = c ∧ θ a = e c :=
  let ⟨a, h⟩ := n4_rng ι ι.fieldRange.algebraMap_mem (mem_algebraicClosure_iff.1 c.2); ⟨a, h, g.1 a c h⟩
theorem q4_mul (fg : L.FG) {x y x' y' w} (x0 : x ≠ 0) (y0 : y ≠ 0) (h1 : closedSubfieldRelation e α x x') (h2 : closedSubfieldRelation e α y y')
    (h3 : closedSubfieldRelation e α (x * y) w) : ∃ c ≠ 0, w = e c * (x' * y') := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p.Prime := ⟨2, Nat.prime_two⟩
  obtain ⟨A1, _, _, _, ι1, θ1, S1, a1, g1, rfl, rfl⟩ := h1
  obtain ⟨A2, _, _, _, ι2, θ2, S2, a2, g2, rfl, rfl⟩ := h2
  obtain ⟨A3, _, _, _, ι3, θ3, S3, a3, g3, e3, rfl⟩ := h3
  obtain ⟨S4, g4⟩ := exists_finset_fixed_imp_image_fixed α {ι1 a1}
  obtain ⟨S5, g5⟩ := exists_finset_fixed_imp_image_fixed α {ι2 a2}
  simp only [Finset.mem_singleton, forall_eq] at g4 g5
  obtain ⟨M, f1, hL, hB, _, -⟩ := n4_up fg (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5)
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
    obtain ⟨t, ht⟩ : ∃ t, t = α s := ⟨_, rfl⟩
    have ku : ∀ z : Ω', z ^ p ^ n ≠ 0 → t z ^ p ^ n = z ^ p ^ n → ∃ c : algebraicClosure K Ω', c * z = t z := fun z a b =>
      ⟨⟨t z / z, mem_algebraicClosure_iff.2 (.of_pow pn (by rw [div_pow, b, div_self a]; exact isAlgebraic_one))⟩, div_mul_cancel₀ _ (fun c => a (by rw [c, zero_pow pn.ne']))⟩
    obtain ⟨c1, k1⟩ := ku _ x0 (ht ▸ g4 s hs.1.2)
    obtain ⟨c2, k2⟩ := ku _ y0 (ht ▸ g5 s hs.2)
    obtain ⟨d1, i1, j1⟩ := q4_cs g1 c1
    obtain ⟨d2, i2, j2⟩ := q4_cs g2 c2
    obtain ⟨d3, i3, j3⟩ := q4_cs g3 (c1 * c2)
    have l1 := g1.2 s hs.1.1.1.1 t ht.symm b1 (d1 * b1) (by rw [map_mul, i1, k1])
    have l2 := g2.2 s hs.1.1.1.2 t ht.symm b2 (d2 * b2) (by rw [map_mul, i2, k2])
    have l3 := g3.2 s hs.1.1.2 t ht.symm b3 (d3 * b3)
      (by rw [map_mul, i3, e4, map_mul, ← k1, ← k2, MulMemClass.coe_mul]; ring)
    have z4 : θ3 (d3 * b3) ≠ 0 := l3 ▸ (map_ne_zero s).2 fun a => z3 (by rw [map_pow, a, zero_pow pn.ne'])
    rw [e5, map_div₀, map_mul, ← l1, ← l2, ← l3]
    rw [map_mul, j3, map_mul, MulMemClass.coe_mul] at z4 ⊢
    rw [map_mul, map_mul, j1, j2, mul_mul_mul_comm, mul_div_mul_left _ _ (left_ne_zero_of_mul z4)]
  have m : θ3 a3 / (θ1 a1 * θ2 a2) ∈ M := let ⟨u, a, b⟩ := key 0; b ▸ pow_mem a _
  have a := (rootOrder_holds p K M hp.one_lt (fg_top_iff.2 (essFiniteType_iff.2 f1)) ⟨_, m⟩ fun n => let ⟨u, a, b⟩ := key n; ⟨⟨u, a⟩, Subtype.ext b⟩).algHom M.val
  refine ⟨e.symm ⟨_, mem_algebraicClosure_iff.2 a⟩, (map_ne_zero _).2 fun b => div_ne_zero z3 z0 (congrArg Subtype.val b), ?_⟩
  rw [e.apply_symm_apply]
  exact (div_mul_cancel₀ _ z0).symm
end
theorem q4_of (z0 : Z0) (q3 : Q3) : Q4 := by
  intro p n _ K Ω Ω' _ _ _ _ _ _ _ _ L _ L' _ e α fg d fg' d' p2 gt mi ov ik
  replace q3 := q3 p n K Ω Ω' L L' e α fg d fg' d' p2 gt mi ov ik
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω') := charZero_of_injective_algebraMap (algebraMap K _).injective
  have ex : ∀ x, ∃ y, closedSubfieldRelation e α x y := fun x => by
    by_cases a : IsAlgebraic K x
    · exact ⟨_, algebraicClosure K Ω', _, _, inferInstance, val _, (val _).comp e.toAlgHom, ∅, ⟨x, mem_algebraicClosure_iff.2 a⟩,
        ⟨fun a c h => congrArg (fun z => (e z : Ω)) (Subtype.ext h), fun s _ t h a b => h ▸ ov s a b⟩, rfl, rfl⟩
    · obtain ⟨θ, t1, S, t2⟩ := q3 x a
      exact ⟨_, algebraicClosure K⟮x⟯ Ω', _, _, IsAlgClosure.isAlgClosed K⟮x⟯, (val _).restrictScalars K, ⟨θ, fun c => (t1 _ (algebraMap K _ c) rfl).trans (congrArg Subtype.val (e.commutes c))⟩, S,
        algebraMap K⟮x⟯ _ (AdjoinSimple.gen K x), ⟨t1, fun s o t h a b => h ▸ t2 s o a b⟩, rfl, rfl⟩
  choose ψ hψ using ex
  have un : ∀ z y, closedSubfieldRelation e α z y → ψ z = y := fun z y => closedSubfieldRelation_unique z0 fg fg' (hψ z)
  have h1 : ∀ x (a b : algebraicClosure K Ω'), ψ (a * x + b) = e a * ψ x + e b := fun x a b => un _ _ <| by
    obtain ⟨A, _, _, _, ι, θ, S, c, g, e1, e2⟩ := hψ x
    obtain ⟨d1, i1, j1⟩ := q4_cs g a
    obtain ⟨d2, i2, j2⟩ := q4_cs g b
    exact ⟨A, _, _, inferInstance, ι, θ, S, d1 * c + d2, g, by rw [map_add, map_mul, i1, i2, e1], by rw [map_add, map_mul, j1, j2, e2]⟩
  have h0 : ψ 0 = 0 := by simpa using h1 0 0 0
  obtain ⟨Φ, hΦ⟩ := n4_fs fs_holds (algebraicClosure K Ω').val.toRingHom ((val _).comp e.toAlgHom).toRingHom ψ h1 (fun x c h => by
    obtain ⟨A, _, _, _, ι, θ, S, a, g, e1, e2⟩ := hψ x
    obtain ⟨d, i1, j1⟩ := q4_cs g c
    obtain rfl : d = a := θ.toRingHom.injective (j1.trans (h.trans e2.symm))
    exact i1.symm.trans e1) fun x y => by
      rcases eq_or_ne x 0 with rfl | x0
      · exact ⟨1, one_ne_zero, by rw [zero_mul, h0, zero_mul, mul_zero]⟩
      rcases eq_or_ne y 0 with rfl | y0
      · exact ⟨1, one_ne_zero, by rw [mul_zero, h0, mul_zero, mul_zero]⟩
      exact q4_mul fg x0 y0 (hψ x) (hψ y) (hψ (x * y))
  obtain rfl : ⇑Φ = ψ := funext hΦ
  have a2 : ∀ c : algebraicClosure K Ω', Φ c = e c := fun c => by simpa using h1 0 0 c
  have a3 : ∀ s z, Φ (α s z) = s (Φ z) := fun s z => un _ _ (q4_eqv ov (hψ z) rfl)
  refine ⟨.ofBijective Φ ⟨Φ.injective, q4_rng fg ⟨Φ, fun c => (a2 (algebraMap K _ c)).trans (congrArg Subtype.val (e.commutes c))⟩ (.id Ω) ∅ fun s _ w b => ?_⟩, a2, a3⟩
  rw [α.injective ((AlgEquiv.ext fun z => Φ.injective ((a3 s z).trans (w z))).trans (map_one α).symm)]
  rfl
end ProPGrothendieck.Birational₂
