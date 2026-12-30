import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part04

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Filter Topology IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
open ProPGrothendieck.AbsoluteGenusZero.N (GaloisGroupOverLine)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι : Ω →+* Qb p} {Y : LocalTripod X ι}
  {F : Type} [Field F] [Algebra (Qb p) F] {u : F} {r : Ge (Qb p)⟮u⟯ →* Y.D} {k : IntermediateField ℚ_[p] (Qb p)} {f : GaloisGroupOverLine k u →* E} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p}
variable [Pf P] {O : Subgroup P} {ψ : O →* ℂ_[p]} {θ : ℂ_[p]}
theorem k1_fd (o : IsOpen (O : Set P)) [FiniteDimensional ℚ_[p] ℚ_[p]⟮θ⟯] {d : O} (h : ψ d ≠ 1) (A : Set P) : FiniteDimensional ℚ_[p] (ClassesVanishingOn₂ X ψ θ A) := by
  obtain ⟨T, gn⟩ := k1_fg X.S o
  have a : ∀ l ∈ ClassesVanishingOn₂ X ψ θ A, (∀ y, l y ∈ ℚ_[p]⟮θ⟯.toSubmodule) ∧ ∃ c ∈ ContinuousTwistedCocycles ψ, l = c ∘ (↑) := fun l m => Submodule.span_induction (fun l ⟨a, c, b, e⟩ => ⟨a, c, b.1, e⟩) ⟨fun _ => zero_mem _, 0, zero_mem _, rfl⟩
    (by rintro _ _ _ _ ⟨a, c, b, rfl⟩ ⟨a', c', b', rfl⟩; exact ⟨fun y => add_mem (a y) (a' y), _, add_mem b b', rfl⟩)
    (by rintro t _ _ ⟨a, c, b, rfl⟩; exact ⟨fun y => Submodule.smul_mem _ t (a y), _, (ContinuousTwistedCocycles ψ).smul_of_tower_mem t b, rfl⟩) m
  have : FiniteDimensional ℚ_[p] ℚ_[p]⟮θ⟯.toSubmodule := ‹_›
  refine FiniteDimensional.of_injective (LinearMap.pi fun y : T => (LinearMap.proj (k1k ψ d y) ∘ₗ (ClassesVanishingOn₂ X ψ θ A).subtype).codRestrict _ fun l => (a l l.2).1 _) ((injective_iff_map_eq_zero _).2 fun l e => Subtype.ext (funext fun x => ?_))
  obtain ⟨-, c, b, q⟩ := a l l.2
  obtain ⟨z1, z2⟩ := commutator_comp_mem_crossedHoms d (crossedHom_restrict_ker_equivariant b).1 (crossedHom_restrict_ker_equivariant b).2
  rw [← q] at z1 z2
  exact (mul_eq_zero.1 ((z2 x).symm.trans (k1_in gn (L := ⊤) (fun _ => trivial) z1 ⊥ isClosed_singleton (fun y m => congrArg Subtype.val (congrFun e ⟨y, m⟩)) x))).resolve_left (sub_ne_zero.2 h.symm)
variable [Pf E] [IsAlgClosed F] {y : F} {ζ : Qb p} {m : ℕ} {d : GaloisGroupOverLine k u} {A : Set P}
set_option maxHeartbeats 1600000 in
theorem k1_pt (fd : IsTripodField Y u r) (p2 : p ≠ 2) (l : k1L r f π) (o : IsOpen (O : Set P)) (i : Y.D →* O) (hi : ∀ x, (i x).1 = Y.i x) (lc : IsLocallyConstant ψ) (t1 : IsPrimitiveRoot θ (p ^ (m + 1))) (z1 : IsPrimitiveRoot ζ (p ^ (m + 1)))
    (pq : ψ ^ p ^ (m + 1) = 1) (y0 : y ≠ 0) (hy : ∀ s : Ge (Qb p)⟮u⟯, ∃ n, s.1 y = ζ ^ n • y ∧ ψ (i (r s)) = θ ^ n) {s₀} (d1 : ∀ z, d z = s₀.1 z) (d2 : ψ (i (r s₀)) = θ) (U : OpenSubgroup E) (fU : ∀ γ, f γ ∈ U)
    (hU : ∀ s ∈ U, ActionSetCondition X s O ∧ ∀ x y : O, ActionSendsTo X s x y → ψ y = ψ x) (inj : VanishingCrossedHoms X ψ (Set.range Y.i ∪ A) ⊆ VanishingCrossedHoms X ψ O) (st : ∀ γ, ∀ c ∈ VanishingCrossedHoms X ψ A, ∃ μ, IsEigenclass₂ X ψ c (f γ) μ)
    (mb : ∀ (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, ActionSendsTo X e x y ∧ ψ y = ψ x) → (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) →
      (∀ (e : Γ) (l : H) (x y : ψ.ker), ActionSendsTo X e x.1 y.1 → (η e l).1 y = l.1 x) → H ≠ ⊥ → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra (Qb p) Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω') (ε : _) (B : Set (H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C)),
      (∀ T ∈ Submodule.span ℂ_[p] B, T ≠ 0 → Function.Injective T) ∧ ∀ (Γ' : Type) [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] (f : Γ' →* Γ) (π' : Γ' →* RingAut (Qb p)), Continuous f → (∀ z, IsOpen {γ | π' γ z = z}) →
        (∀ γ y, ι (X.π (f γ) y) = π' γ (ι y)) → AbsoluteGenusZero.IsCurveMotiveRealization C (fun γ => π' γ) (η.comp f) (Subfield.closure (Set.range ψ)) ε B) (c0 : ∀ j, ψ (i (Y.c j)) ≠ 1) :
    Cv (Qb p)⟮u, y⟯ ∅ ∧ ∃ g₁ : GaloisGroupOverLine k u →* End ℚ_[p] (ClassesVanishingOn₂ X ψ θ (Set.range Y.i)), (∀ γ l (x y : ψ.ker), ActionSendsTo X (f γ) x.1 y.1 → (g₁ γ l).1 y = l.1 x) ∧ (∀ γ s, f γ = X.j (Y.i s) → ∀ l, ψ (i s) • (g₁ γ l).1 = l.1) ∧ ∀ ev : Prop → Prop, ev True → (∀ a b : Prop, (a → b) → ev a → ev b) →
    (∀ (Y : Fin 1 → IntermediateField (Qb p) F) (θ : ℂ_[p]) (τ : GaloisGroupOverLine k u → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p Y)) (H : Type) [AddCommGroup H] [Module ℂ_[p] H] (η : GaloisGroupOverLine k u →* End ℂ_[p] H) (l : AbsoluteGenusZero.CurveHomProduct p Y) (f : H)
      (P : _ →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H), Y 0 = (Qb p)⟮u, y⟯ → IsPrimitiveRoot θ (p ^ (m + 1)) → l ≠ 0 → (τ d).eigenspace θ = ℂ_[p] ∙ l → η d = θ • 1 → Submodule.span ℂ_[p] (insert f (Set.range P)) = ⊤ →
      (∀ γ, AbsoluteGenusZero.IsCurvePermutingAction Y (π γ) 1 (fun _ => γ.toRingEquiv) (τ γ) ∧ (∀ μ : ℂ_[p], τ γ l = μ • l → η γ f = μ • f) ∧ ∀ v, P (g₁ γ v) = η γ (P v)) →
      ∀ (Ω' : Type) [Field Ω'] [Algebra (Qb p) Ω'] [IsAlgClosed Ω'] (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω') ε B, AbsoluteGenusZero.IsCurveMotiveRealization C (fun γ => π γ) η (Subfield.closure {θ}) ε B → (∃ T ∈ B, T f ≠ 0) →
        ev (∃ T ∈ Submodule.span ℂ_[p] B, T f ≠ 0 ∧ ∃ (J : Finset F) (J' : Finset Ω'), ∀ g s ρ s' ρ' (μ : ℂ_[p]), AbsoluteGenusZero.IsCurvePermutingAction Y g 1 s ρ → AbsoluteGenusZero.IsCurvePermutingAction C g 1 s' ρ' → (∀ z ∈ J, s 0 z = z) → (∀ i, ∀ z ∈ J', z ∈ C i → s' i z = z) → ρ l = μ • l → ρ' (T f) = μ • T f)) →
    ev (ActsAsFieldMapsNearOne ψ Y A r) := by
  classical
  obtain ⟨C₀, mc⟩ := fd.1
  have hs := mc.2.2.1
  have n0 : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  have ci : Continuous i := Y.i.continuous.subtype_mk (fun x => hi x ▸ (i x).2) |>.congr fun x => Subtype.ext (hi x).symm
  have pw : ∀ {a b : ℕ}, ζ ^ a • y = ζ ^ b • y ↔ θ ^ a = θ ^ b := by intro a b; rw [(smul_left_injective _ y0).eq_iff, AbsoluteGenusZero.primitiveRoot_pow_eq_pow_iff_zmod_eq z1 n0.1, AbsoluteGenusZero.primitiveRoot_pow_eq_pow_iff_zmod_eq t1 n0.1]
  have ky : ∀ s, ψ (i (r s)) = 1 ↔ s.1 y = y := fun s => by obtain ⟨n, a, b⟩ := hy s; rw [a, b, ← pow_zero θ, ← pw, pow_zero, one_smul]
  let ω := (ψ.comp i).comp (⊤ : OpenSubgroup Y.D).toSubgroup.subtype
  have lω : IsLocallyConstant ω := lc.comp_continuous (ci.comp continuous_subtype_val)
  have θ0 := t1.ne_zero n0.1
  have hn : ∀ x, ∃ n : ℕ, ψ x = θ⁻¹ ^ n := fun x => let ⟨n, _, e⟩ := t1.inv.eq_pow_of_pow_eq_one (DFunLike.congr_fun pq x); ⟨n, e.symm⟩
  have le : (Qb p)⟮u⟯ ≤ (Qb p)⟮u, y⟯ := adjoin.mono _ _ _ (by simp)
  have dic := fun h C (a : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} (CuspGroups₄ Y.T) _ C h) => CurveTowers.A.exists_Sy_of_character_part (B := {u}) a
  rw [Finset.coe_singleton] at dic
  obtain ⟨cv, Δ, L, κ, τ, Φ, hΔ, hL, hκ, Φi, Φe, rg, sy⟩ := dic r _ mc ⊤ ω (lω {1}) (Qb p)⟮u, y⟯ (fun z => ⟨fun a s ⟨x, b, c⟩ => em_eq (k := Qb p) s.1.toRingEquiv.toRingHom (.id F) (k1_gc s) (by
      rintro _ (rfl | rfl)
      exacts [s.1.commutes ⟨_, mem_adjoin_simple_self _ _⟩, (ky s).1 (c ▸ b)]) a, fun a => by
      have : CharZero F := charZero_of_injective_algebraMap (algebraMap (Qb p) F).injective
      have := k1_g0 (A := (Qb p)⟮u, y⟯) ⟨fun z => (mc.1.2.2.2.1.1 z).tower_top_of_subalgebra_le (A := (Qb p)⟮u⟯.toSubalgebra) (B := (Qb p)⟮u, y⟯.toSubalgebra) le⟩
      obtain ⟨w, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (Qb p)⟮u, y⟯) z).2 fun s => by
        obtain ⟨v, e⟩ := AbsoluteGenusZero.exists_geometric_restriction_of_le le ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩
        exact (e z).trans (a v ⟨⟨r v, trivial⟩, (ky v).2 ((e y).symm.trans (s.commutes ⟨y, subset_adjoin _ _ (by simp)⟩)), rfl⟩)
      exact w.2⟩) θ⁻¹ ⟨r s₀, trivial⟩ ((congrArg _ d2).trans (inv_mul_cancel₀ θ0)) fun x => hn _
  have θ1 : θ ≠ 1 := t1.ne_one (Nat.one_lt_pow m.succ_ne_zero hp.1.one_lt)
  have nr : X.j.toMonoidHom.range.Normal := (Subgroup.ext X.ex : X.π.toMonoidHom.ker = X.j.toMonoidHom.range) ▸ X.π.toMonoidHom.normal_ker
  obtain ⟨q, qc, qe⟩ := e1_kap (j := X.j.toMonoidHom) X.j.continuous X.inj
  have qj : ∀ {e x y}, ActionSendsTo X e x y ↔ y = q e x := fun {e x y} => ⟨fun h => X.inj (h.trans (qe e x).symm), fun h => h ▸ qe e x⟩
  have qd : ∀ e, Continuous (q e) ∧ ∀ y, q e y ∈ ⋃₀ CuspGroups₄ X.S ↔ y ∈ ⋃₀ CuspGroups₄ X.S := fun e => by
    have : ∀ e, ∀ y ∈ ⋃₀ CuspGroups₄ X.S, q e y ∈ ⋃₀ CuspGroups₄ X.S := fun e y n => let ⟨z, a, b⟩ := cusp_union_conj_stable X rfl e y n; qj.1 b ▸ a
    exact ⟨qc.comp (Continuous.prodMk_right e), fun y => ⟨fun n => by simpa using this e⁻¹ _ n, this e y⟩⟩
  obtain ⟨Θ, c, hΘ, hc, cψ⟩ := CurveTowers.A.exists_action_openSubgroup_preserving_character (⋃₀ CuspGroups₄ X.S) ⟨O, o⟩ ψ
  have cc : ∀ α, Continuous (c α) := fun α => continuous_induced_rng.2 ((((hΘ _).1 α.2).1.1.comp continuous_subtype_val).congr fun y => (hc α y).symm)
  obtain ⟨H, η, -, -, hH, hη, -⟩ := AbsoluteGenusZero.character_part_of_additive_maps_on_ker ψ {x | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} c cc cψ (fun α x m => show (c α x.1).1 ∈ ⋃₀ CuspGroups₄ X.S from hc α x.1 ▸ (((hΘ _).1 α.2).1.2 _).2 m) (.refl _ _) θ⁻¹ _ ((congrArg _ d2).trans (inv_mul_cancel₀ θ0)) hn
  have uΘ : ∀ e ∈ U, e ∈ Θ.comap q := fun e m => (hΘ _).2 ⟨qd e, fun x => ⟨⟨_, ((hU e m).1 x _ (qj.2 rfl)).1 x.2⟩, rfl, (hU e m).2 _ _ (qj.2 rfl)⟩⟩
  let β := q.subgroupComap Θ
  let φ := f.codRestrict _ fun γ => uΘ _ (fU γ)
  have cj : ∀ {e} {x y : O}, ActionSendsTo X e.1 x y ↔ y = c (β e) x := by intro e x y; rw [qj, Subtype.ext_iff, hc]; rfl
  let g₁ : GaloisGroupOverLine k u →* End ℚ_[p] (ClassesVanishingOn₂ X ψ θ (Set.range Y.i)) := ⟨⟨fun γ => (LinearMap.funLeft _ _ (AbsoluteGenusZero.restrictToKer cψ (β (φ γ⁻¹)))).restrict fun _ m => (Submodule.span_le (p := (ClassesVanishingOn₂ X ψ θ (Set.range Y.i)).comap (LinearMap.funLeft ℚ_[p] ℂ_[p] (AbsoluteGenusZero.restrictToKer cψ (β (φ γ⁻¹)))))).2 (by
      rintro _ ⟨a, z, b, rfl⟩
      exact Submodule.subset_span ⟨fun y => a _, z ∘ c (β (φ γ⁻¹)), ⟨Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ b.1).1.comp (cc _), fun x y => by simp only [Function.comp_apply, map_mul, (continuous_and_cocycle_of_mem_Zc₂ b.1).2, cψ]⟩,
        fun x m w => b.2 _ (m.imp (normalizes_range_leaf_inclusion fd l γ⁻¹ _ _ ((cj (e := φ γ⁻¹)).2 rfl)).1 fun m => hc _ x ▸ ((qd _).2 _).2 m) ((cψ _ x).trans w)⟩, rfl⟩) m,
    by ext l y; exact congrArg l.1 (Subtype.ext (by simp [AbsoluteGenusZero.restrictToKer]))⟩, fun a b => by ext l y; exact congrArg l.1 (Subtype.ext (by simp [AbsoluteGenusZero.restrictToKer]))⟩
  have hg : ∀ γ l (x y : ψ.ker), ActionSendsTo X (f γ) x.1 y.1 → (g₁ γ l).1 y = l.1 x := fun γ l x y e => congrArg l.1 (Subtype.ext (by simp [AbsoluteGenusZero.restrictToKer, (cj (e := φ γ)).1 e]))
  clear_value g₁
  clear dic
  have zH : ∀ {B} {z}, z ∈ VanishingCrossedHoms X ψ B → z ∘ (↑) ∈ H := fun b => (hH _).2 ⟨⟨(crossedHom_restrict_ker_equivariant b.1).1.1, (crossedHom_restrict_ker_equivariant b.1).1.2.1, fun x m => b.2 _ (.inr m) x.2⟩, (crossedHom_restrict_ker_equivariant b.1).2⟩
  have vH : ClassesVanishingOn₂ X ψ θ (Set.range Y.i) ≤ H.restrictScalars _ := Submodule.span_le.2 (by rintro _ ⟨-, z, b, rfl⟩; exact zH b)
  have ex : ∀ e (y : ψ.ker), ∃ x : ψ.ker, ActionSendsTo X e.1 x.1 y.1 ∧ y.1 = c (β e) x.1 := fun e y => ⟨AbsoluteGenusZero.restrictToKer cψ (β e)⁻¹ y, by simp [cj, AbsoluteGenusZero.restrictToKer]⟩
  have inn : ∀ (e : Θ.comap q) s, e.1 = X.j (Y.i s) → ∀ l ∈ H, ∀ x y : ψ.ker, ActionSendsTo X e.1 x.1 y.1 → ψ (i s) * l x = l y := fun e s a l m x y b => (((hH l).1 m).2 _ _).symm.trans
    (congrArg l (Subtype.ext (Subtype.ext (X.inj (Eq.trans (by simp [a, hi]) b.symm)))))
  refine ⟨cv, g₁, hg, fun γ s e v => funext fun y => (ex (φ γ) y).elim fun x a => (congrArg _ (hg γ v x y a.1)).trans (inn (φ γ) s e _ (vH v.2) x y a.1), fun ev e1 e2 hl => ?_⟩
  let ik : ω.ker → ψ.ker := fun x => ⟨i x.1.1, x.2⟩
  let R : H →ₗ[ℂ_[p]] L := (LinearMap.funLeft _ _ ik).restrict fun z m => by
    obtain ⟨⟨a1, a2, -⟩, a4⟩ := (hH z).1 m
    have a5 : ∀ d x, z (ik (MulAut.conjNormal d x)) = ω d * z (ik x) := fun d x => (congrArg z (Subtype.ext (by simp [ik]))).trans (a4 (i d.1) (ik x))
    refine (hL _).2 ⟨⟨a1.comp ((ci.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _), fun x y => (congrArg z (Subtype.ext (map_mul i _ _))).trans (a2 (ik x) (ik y)), ?_⟩, a5⟩
    rintro x ⟨_, rfl | ⟨j, w, rfl⟩, m⟩
    · rw [show x = 1 from Subtype.ext (Subtype.ext m)]
      exact (congrArg z (Subtype.ext (map_one i))).trans (by simpa using a2 1 1)
    obtain ⟨t, e⟩ := m
    have := a5 ⟨w * Y.c j * w⁻¹, trivial⟩ x
    rw [show MulAut.conjNormal _ x = x from Subtype.ext (Subtype.ext (by simp [← e, LocalTripod.c, mul_assoc, ← map_inv, ← mul_assoc (Y.T.c j _), ← map_mul]))] at this
    refine (mul_right_eq_self₀.1 ((mul_comm _ _).trans this.symm)).resolve_left fun o => c0 j ?_
    replace o : (ψ.comp i) (w * Y.c j * w⁻¹) = 1 := o
    rwa [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul] at o
  have gl : ∀ (γ : RingAut F) (σ : RingAut (Qb p)), γ u = u → AbsoluteGenusZero.Og γ σ → ActsByRelation r γ (fun a b => ψ (i b) = ψ (i a)) → ∃ α : Δ, (∀ c, ActsByRelation r γ c ↔ ∀ d, c d (α.1 d)) ∧ AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => (Qb p)⟮u, y⟯) σ 1 (fun _ => γ) (τ α) ∧
      ∀ (z : L) (x : ω.ker), ∃ h, (κ α z).1 ⟨⟨α.1 x.1.1, trivial⟩, h⟩ = z.1 x := fun γ σ a b w => by
    obtain ⟨α, a1, a2, a3⟩ := exists_cusp_preserving_mulAut_of_action fd a b
    exact ⟨⟨α, (hΔ _).2 ⟨a1, fun x => ⟨⟨_, trivial⟩, rfl, (a2 _).1 w _⟩⟩⟩, a2, sy _ _ _ b ((a2 _).2 fun _ => rfl) a3, fun z x => ⟨((a2 _).1 w _).trans x.2, hκ _ _ _ _ rfl⟩⟩
  have g0 : ∀ (γ : RingAut F) (σ : RingAut (Qb p)), (∀ z ∈ ({u, y, algebraMap _ F ζ} : Finset F), γ z = z) → AbsoluteGenusZero.Og γ σ → ActsByRelation r γ fun a b => ψ (i b) = ψ (i a) := fun γ σ a b s => by
    obtain ⟨v, e⟩ := exists_galois_conj_adjoin γ σ b (by rintro _ rfl; exact a _ (by simp)) s
    obtain ⟨n, a1, a2⟩ := hy s
    obtain ⟨n', b1, b2⟩ := hy v
    refine ⟨v, e, b2.trans ((pw.1 ?_).trans a2.symm)⟩
    have := e y
    rwa [a1, Algebra.smul_def, map_mul, map_pow, map_pow, a y (by simp), a (algebraMap _ _ ζ) (by simp), b1, ← map_pow, ← Algebra.smul_def] at this
  have io : ∀ {x : O} {s}, x.1 = Y.i s → x = i s := fun e => Subtype.ext (e.trans (hi _).symm)
  by_cases h0 : VanishingCrossedHoms X ψ A ⊆ VanishingCrossedHoms X ψ (Set.range Y.i)
  · refine e2 _ _ (fun _ z b => ⟨{u, y, algebraMap _ F ζ}, (U.isOpen.eventually_mem U.one_mem).mono fun e w γ a ⟨σ, s, _⟩ => ?_⟩) e1
    have := fun (x : O) => (inj ⟨b.1, fun x m => m.elim (·.elim (fun m => (h0 b).2 x (.inl m)) fun m => b.2 x (.inl m)) fun m => b.2 x (.inr m)⟩).2 x (.inl x.2)
    exact ⟨0, fun x y j t => (this y (((hU e w).2 x y j).trans t)).trans (zero_mul _).symm, fun t => (g0 γ σ a s t).imp fun v o => ⟨o.1, fun x y i1 i2 t => (this y (by rw [io i2, o.2, ← io i1, t])).trans (zero_mul _).symm⟩⟩
  obtain ⟨z₀, b₀, n₀⟩ := Set.not_subset.1 h0
  have kR : ∀ {B z} (b : z ∈ VanishingCrossedHoms X ψ B), R ⟨_, zH b⟩ = 0 → z ∈ VanishingCrossedHoms X ψ (Set.range Y.i ∪ B) := fun b e => ⟨b.1, fun x m t => m.elim (·.elim (fun ⟨s, w⟩ => by
    obtain rfl := io w.symm; exact congrFun (congrArg Subtype.val e) ⟨⟨s, trivial⟩, t⟩) fun m => b.2 x (.inl m) t) fun m => b.2 x (.inr m) t⟩
  have r0 : R ⟨_, zH b₀⟩ ≠ 0 := fun e => n₀ ⟨b₀.1, fun x m => (kR b₀ e).2 x (m.imp_left .inl)⟩
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : H, f₀ = ⟨_, zH b₀⟩ := ⟨_, rfl⟩
  rw [← hf₀] at r0
  have ln : ∀ z : L, ∃ a : ℂ_[p], a • R f₀ = z := fun z => by
    have : FiniteDimensional ℂ_[p] (Submodule.span ℂ_[p] {z.1, (R f₀).1}) := .span_of_finite _ (Set.toFinite _)
    have sl : Submodule.span ℂ_[p] {z.1, (R f₀).1} ≤ L := Submodule.span_le.2 (Set.insert_subset z.2 (by simp))
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 (CurveTowers.A.finrank_eigenspace_le_succ (s := 0) ω lω.continuous ⟨_, trivial⟩ (c0 0) (fun j => ⟨Y.c j.castSucc, trivial⟩) ∅ (fun D c a _ x => CuspidalExtension.mem_closed_subgroup_of_generators_mem₅ Y.T (D.comap ((MonoidHom.id Y.D).codRestrict (⊤ : OpenSubgroup Y.D).toSubgroup fun _ => trivial))
      (c.preimage (continuous_id.subtype_mk _)) nofun nofun (Fin.lastCases (by
        have := Y.T.one
        simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, one_mul, ← mul_assoc] at this
        exact eq_inv_of_mul_eq_one_right this ▸ inv_mem (mul_mem (a 0) (a 1))) a) x.1) _ fun w m => ⟨⟨((hL w).1 (sl m)).1.1, ((hL w).1 (sl m)).1.2.1, nofun⟩, ((hL w).1 (sl m)).2⟩)
    obtain ⟨a, ha⟩ := hv ⟨z, Submodule.subset_span (by simp)⟩
    obtain ⟨b, hb⟩ := hv ⟨(R f₀).1, Submodule.subset_span (by simp)⟩
    replace hb : b • v.1 = _ := congrArg Subtype.val hb
    have b0 : b ≠ 0 := fun o => r0 (Subtype.ext (by rw [← hb, o, zero_smul]; rfl))
    exact ⟨a / b, Subtype.ext (by rw [Submodule.coe_smul, ← hb, smul_smul, div_mul_cancel₀ _ b0]; exact congrArg Subtype.val ha)⟩
  choose α a1 a2 a3 using fun γ : GaloisGroupOverLine k u => gl γ.toRingEquiv (π γ).toRingEquiv (k1_u γ) (l.2.2 γ).2.1 fun s => ((l.2.2 γ).2.2 s).imp fun v w => ⟨w.1, (hU _ (fU γ)).2 _ _ (by rw [hi, hi]; exact w.2)⟩
  have a4 : ∀ γ s, ActionSendsTo X (f γ) (i s) (i ((α γ).1 s)) := fun γ s => by rw [hi, hi]; exact (a1 γ _).1 (l.2.2 γ).2.2 s
  have fd2 := (k1_ge fd p2 l d1).2
  obtain ⟨Ω', _, _, _, r', C, ε, B, bi, W⟩ := mb (Θ.comap q) H (η.comp β) (fun e => (hΘ _).trans (by simp only [qj]; exact and_iff_right (qd e))) hH (fun e z x y j => hη _ z x y (cj.1 j)) fun o => r0 (by subst o; rw [Subsingleton.elim f₀ 0, map_zero])
  rw [show Subfield.closure (Set.range ψ) = Subfield.closure {θ⁻¹} from le_antisymm (Subfield.closure_le.2 (by rintro _ ⟨x, rfl⟩; obtain ⟨n, e⟩ := hn x; rw [e]; exact pow_mem (Subfield.subset_closure (Set.mem_singleton _)) _))
    (Subfield.closure_le.2 (by rintro _ rfl; exact inv_mem (Subfield.subset_closure ⟨_, d2⟩)))] at W
  have mo := W _ φ ((MulSemiringAction.toRingAut _ _).comp π) (l.2.1.subtype_mk _) (fun z => (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) z).preimage (continuous_galois_projection fd l)) fun γ => (l.2.2 γ).1
  have fin : FiniteDimensional ℚ_[p] ℚ_[p]⟮θ⟯ := adjoin.finiteDimensional (.of_pow (NeZero.pos _) (t1.pow_eq_one ▸ isIntegral_one))
  let Q : ClassesVanishingOn₂ X ψ θ (Set.range Y.i) →ₛₗ[algebraMap ℚ_[p] ℂ_[p]] H := ⟨⟨fun v => ⟨v.1, vH v.2⟩, fun _ _ => rfl⟩, fun a v => Subtype.ext (algebraMap_smul _ a v.1).symm⟩
  refine e2 _ _ ?_ (hl _ θ⁻¹ (fun γ => τ (α γ)) H _ (Φ (R f₀)) f₀ Q rfl t1.inv ((map_ne_zero_iff _ Φi).2 r0) ?_ ?_ ?_ (fun γ => ⟨a2 γ, fun μ e => ?_, fun v => Subtype.ext (funext fun y => (ex (φ γ) y).elim fun x a =>
    (hg γ v x y a.1).trans (hη _ (Q v) x y a.2).symm)⟩) Ω' r' C ε B mo ?_)
  · rintro ⟨T, tB, t0, J, J', hT⟩ z b
    obtain ⟨a, ha⟩ := ln (R ⟨_, zH b⟩)
    have ez : ∀ x : ψ.ker, z x = a * f₀.1 x := fun x => by
      have b' : z - a • z₀ ∈ VanishingCrossedHoms X ψ A := ⟨sub_mem b.1 ((ContinuousTwistedCocycles ψ).smul_mem a b₀.1), fun x m t => by simp [b.2 x m t, b₀.2 x m t]⟩
      exact hf₀ ▸ sub_eq_zero.1 ((inj (kR b' ((map_sub R ⟨_, zH b⟩ (a • ⟨_, zH b₀⟩)).trans (by rw [map_smul, ← hf₀, ha, sub_self])))).2 x (.inl x.1.2) x.2)
    obtain ⟨_, _, bs⟩ := e1_top (Qb p)
    let G : Subgroup (Θ.comap q × RingAut (Qb p)) := ⟨⟨⟨{x | ∀ y, ι (X.π x.1 y) = x.2 (ι y)}, fun {x w} s t y => by simp [s _, t y]⟩, by simp⟩, fun {x} s y => x.2.injective (by simp [← s _])⟩
    obtain ⟨σ, s, ρ, w₀, w, -⟩ := W G ((MonoidHom.fst _ _).comp G.subtype) ((MonoidHom.snd _ _).comp G.subtype) continuous_subtype_val.fst
      (fun z => (e1_loc z (bs.eventually_iff.2 ⟨{z}, trivial, fun γ o => o z (by simp)⟩)).comp_continuous continuous_subtype_val.snd {z}) fun x => x.2
    have ev : ∀ i, ∀ z ∈ C i, ∀ᶠ x in 𝓝 (1 : G), σ x i = i ∧ s x i z = z := fun i z n => ((w₀ i).2 z n).1.mem_nhds ⟨by rw [map_one]; rfl, by
      have := ((w₀ i).2 z n).2 1 1
      rw [mul_one, map_one, Equiv.Perm.one_apply] at this
      exact (s 1 i).injective this.symm⟩
    obtain ⟨V, v1, v2⟩ := (mem_nhds_induced _ _ _).1 ((eventually_all.2 fun i => ev i 0 (zero_mem _)).and (eventually_all.2 fun i => (eventually_all_finset J').2 fun z _ => eventually_imp_distrib_left.2 (ev i z)))
    obtain ⟨W₁, w₁, W₂, w₂, v3⟩ := mem_nhds_prod_iff.1 v1
    obtain ⟨S, -, s₁⟩ := bs.mem_iff.1 w₂
    obtain ⟨W₃, w₃, s₃⟩ := (mem_nhds_induced _ _ _).1 w₁
    refine ⟨({u, y, algebraMap _ F ζ} ∪ J) ∪ S.image (algebraMap _ F), ((U.isOpen.eventually_mem U.one_mem).and w₃).mono fun e eu γ fx ⟨t, og, pa⟩ => ?_⟩
    simp only [Finset.forall_mem_union, Finset.forall_mem_image] at fx
    let x : G := ⟨(⟨e, uΘ e eu.1⟩, t), pa⟩
    obtain ⟨x1, x2⟩ := v2 (a := x) (v3 ⟨s₃ eu.2, s₁ fun z o => (algebraMap _ F).injective ((og z).symm.trans (fx.2 o))⟩)
    obtain ⟨ν, b1, b2, b3⟩ := gl γ t (fx.1.1 u (by simp)) og (g0 γ t fx.1.1 og)
    obtain ⟨μ, hμ⟩ := ln (κ ν (R f₀))
    have μ0 : μ ≠ 0 := fun o => r0 (by rw [← End.one_apply (R := ℂ_[p]) (R f₀), ← map_one κ, ← inv_mul_cancel ν, map_mul, End.mul_apply, ← hμ, o, zero_smul, map_zero])
    have y1 := (w x).1
    rw [show σ x = 1 from Equiv.ext fun i => (x1 i).1] at y1
    have := bi T tB (fun o => t0 (by rw [o]; rfl)) ((LinearMap.congr_fun (M.ci_span (w x).2.2 tB) f₀).trans ((hT _ _ _ _ _ μ b2 y1 fx.1.2 (fun i z n k => (x2 i z n k).2) ((Φe ν _).symm.trans ((congrArg Φ hμ.symm).trans (Φ.map_smul μ _)))).trans (map_smul T μ f₀).symm))
    refine ⟨μ⁻¹, fun x' y' j t => ?_, (b1 _).2 fun s x' y' i1 i2 t => ?_⟩
    · rw [ez ⟨x', t⟩, ez ⟨y', ((hU e eu.1).2 _ _ j).trans t⟩, ← hη (β x.1.1) f₀ ⟨x', t⟩ ⟨y', ((hU e eu.1).2 _ _ j).trans t⟩ (cj.1 j), show η (β x.1.1) f₀ = _ from this, mul_left_comm]
      exact congrArg _ (inv_mul_cancel_left₀ μ0 _).symm
    obtain rfl := io i1
    obtain rfl := io i2
    obtain ⟨h, e⟩ := b3 (R f₀) ⟨⟨s, trivial⟩, t⟩
    rw [ez ⟨_, t⟩, ez ⟨i (ν.1 s), h⟩, mul_left_comm, ← show _ = f₀.1 ⟨_, t⟩ from e, ← hμ]
    exact congrArg _ (inv_mul_cancel_left₀ μ0 _).symm
  · rw [← rg (α d) fun s => Y.inj (X.inj (by rw [← hi, show X.j _ = _ from a4 d s, fd2, hi]; simp))]
    exact le_antisymm (by rintro _ ⟨z, rfl⟩; obtain ⟨a, rfl⟩ := ln z; exact Submodule.mem_span_singleton.2 ⟨a, (map_smul ..).symm⟩) ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, rfl⟩)
  · refine LinearMap.ext fun z => Subtype.ext (funext fun y => (ex (φ d) y).elim fun x a => (hη _ z x y a.2).trans ?_)
    exact (inv_mul_cancel_left₀ θ0 _).symm.trans (congrArg _ (d2 ▸ inn (φ d) _ fd2 _ z.2 x y a.1))
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, ha⟩ := ln (R z)
    rw [← sub_add_cancel z (a • f₀)]
    refine add_mem ?_ (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
    have e : R (z - a • f₀) = 0 := by rw [map_sub, map_smul, ha, sub_self]
    generalize z - a • f₀ = z at e
    obtain ⟨T, gn⟩ := k1_fg X.S o
    obtain ⟨z1, z2⟩ := commutator_comp_mem_crossedHoms (i (r s₀)) ((hH _).1 z.2).1 ((hH _).1 z.2).2
    obtain ⟨w, w1, w2⟩ := (Submodule.span_le (s := {c | c ∈ ContinuousTwistedCocycles ψ ∧ ∀ y, c y ∈ ℚ_[p]⟮θ⟯ ∧ ((z.1 ∘ k1k ψ (i (r s₀))) y = 0 → c y = 0)}) (p := ((Submodule.span ℂ_[p] (insert f₀ (Set.range Q))).map H.subtype).comap (LinearMap.funLeft _ _ Subtype.val))).2 (fun w ⟨w1, w2⟩ => ⟨_, Submodule.subset_span (.inr ⟨⟨_, Submodule.subset_span ⟨fun y => (w2 _).1, w,
      ⟨w1, fun x m t => (w2 x).2 ((z2 ⟨x, t⟩).trans (mul_eq_zero_of_right _ (m.elim (fun ⟨s, w⟩ => by obtain rfl := io w.symm; exact congrFun (congrArg Subtype.val e) ⟨⟨s, trivial⟩, t⟩) (((hH _).1 z.2).1.2.2 ⟨x, t⟩))))⟩, rfl⟩⟩, rfl⟩), rfl⟩)
      (crossedHom_mem_span_rational_values gn (L := ℚ_[p]⟮θ⟯) (fun x => (hn x).elim fun n e => e ▸ pow_mem (inv_mem (mem_adjoin_simple_self _ _)) n) z1)
    rwa [show w = (1 - θ) • z from Subtype.ext (w2.trans (funext fun x => d2 ▸ z2 x)), SetLike.mem_coe, Submodule.smul_mem_iff _ (sub_ne_zero.2 θ1.symm)] at w1
  · obtain ⟨ν, hν⟩ := st γ⁻¹ _ b₀
    have e1 : η (β (φ γ)) f₀ = ν • f₀ := Subtype.ext (funext fun y => (ex (φ γ) y).elim fun x a => (hη _ f₀ x y a.2).trans (hf₀ ▸ hν y x (by rw [ActionSendsTo, show X.j y = _ from a.1]; simp [φ, mul_assoc]) y.2))
    obtain ⟨x, n⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 r0)
    obtain ⟨h, e2⟩ := a3 γ (R f₀) x
    have e3 := hη (β (φ γ)) f₀ (ik x) ⟨_, h⟩ (cj.1 (a4 γ _))
    rw [Φi ((Φe _ _).trans (e.trans (map_smul ..).symm))] at e2
    rw [e1] at e3
    exact e1.trans (congrArg (· • f₀) (mul_right_cancel₀ (right_ne_zero_of_mul (e3.trans_ne n)) (e3.trans e2.symm)))
  obtain ⟨-, -, -, -, -, -, -, m1, m2⟩ := mo
  by_contra! h
  exact m1 (LinearMap.range_eq_bot.1 (m2.trans (iSup₂_eq_bot.2 fun T b => LinearMap.range_eq_bot.2 (by_contra fun n => r0 (by rw [bi T (Submodule.subset_span b) n ((h T b).trans (map_zero T).symm), map_zero])))))
end ProPGrothendieck.MotivicMarkedExtensions.G
