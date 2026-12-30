import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.InfiniteImage
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.CommutingLinearMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.LevelMaps.ThricePuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
variable {p : ℕ} [Fact p.Prime] {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {C : Set (ValuationSubring L)}
omit [CharZero K] [IsAlgClosed Ω] in
theorem mem_kernel_restrictScalars_iff {A : IntermediateField K Ω} [Algebra.IsAlgebraic K A] (M : IntermediateField A Ω) (D : Set (ValuationSubring M)) (s : ProPGrothendieck.Ge (M.restrictScalars K)) (t : ProPGrothendieck.Ge M) (e : s.1 = t.1) :
    s ∈ NuS (M.restrictScalars K) D {p} ↔ t ∈ NuS M D {p} := by
  rw [proSigmaKernel_singleton_eq_maxProPUnramifiedKernel M D Fact.out]
  obtain ⟨s, m⟩ := s
  obtain rfl : s = t.1 := e
  exact (SetLike.ext_iff.1 (proSigmaKernel_singleton_eq_maxProPUnramifiedKernel (M.restrictScalars K) D Fact.out) _).trans ((Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge _).subtype_injective).symm.trans
    ((SetLike.ext_iff.1 (maxProPUnramifiedKernel_restrictScalars_map (K := K) M D p) t.1).trans (Subgroup.mem_map_iff_mem (ProPGrothendieck.Ge M).subtype_injective)))
theorem exists_level_hyperbolic_completion (hp : p ≠ 2) (ι : Nonempty (AlgebraicClosure K →+* PadicAlgCl p)) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (na : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}) :
    ∃ M, L ≤ M ∧ M.FG ∧ (∀ u ∈ NuS L C {p}, ∀ x ∈ M, u.1 x = x) ∧ ∃ x y : ProPGrothendieck.Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M ∅ {p} := by
  obtain ⟨A, le, al, a⟩ : ∃ A ≤ L, Algebra.IsAlgebraic K A ∧ ∀ x ∈ L, IsAlgebraic K x → x ∈ A := ⟨L ⊓ algebraicClosure K Ω, inf_le_left,
    ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩, fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
  obtain ⟨M, rfl⟩ : ∃ M : IntermediateField A Ω, M.restrictScalars K = L := ⟨extendScalars le, rfl⟩
  have aM : Algebra.IsAlgebraic M Ω := ‹Algebra.IsAlgebraic (M.restrictScalars K) Ω›
  have : Algebra.EssFiniteType K M := essFiniteType_iff.2 f
  have : CharZero A := algebraRat.charZero _
  have : Algebra.IsAlgebraic K (AlgebraicClosure A) := .trans K A _
  obtain ⟨x, y, na⟩ := na
  obtain ⟨N, l, ⟨S, hS⟩, fx, u, v, n⟩ := exists_complete_level_nonabelian (p := p) (L := M) (C := C) hp ⟨essFiniteType_iff.1 (.of_comp K A M),
    by rw [← d, hs_tr, hs_tr, ← trdeg_add_eq K A, trdeg_eq_zero (R := K), zero_add],
    bot_unique fun x u => ⟨⟨x, a _ x.2 ((isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).restrictScalars K)⟩, rfl⟩, aM, c⟩
    (ι.map fun i => i.comp (IsAlgClosed.lift : _ →ₐ[K] AlgebraicClosure K).toRingHom)
    ⟨⟨x.1, (hn_ge (K := K) M).le x.2⟩, ⟨y.1, (hn_ge (K := K) M).le y.2⟩, fun m => na ((mem_kernel_restrictScalars_iff M C _ _ rfl).2 m)⟩
  refine ⟨N.restrictScalars K, l, ?_, fun s m => fx ⟨s.1, (hn_ge (K := K) M).le s.2⟩ ((mem_kernel_restrictScalars_iff M C _ _ rfl).1 m),
    ⟨u.1, (hn_ge (K := K) N).ge u.2⟩, ⟨v.1, (hn_ge (K := K) N).ge v.2⟩, fun m => n ((mem_kernel_restrictScalars_iff N ∅ _ _ rfl).1 m)⟩
  have e : N.restrictScalars K = A ⊔ adjoin K (S : Set Ω) := by rw [← hS, restrictScalars_adjoin_eq_sup]
  rw [show N.restrictScalars K = M.restrictScalars K ⊔ adjoin K (S : Set Ω) from le_antisymm (e.trans_le (sup_le_sup_right le _)) (sup_le l (le_sup_right.trans e.ge))]
  exact fg_sup f ⟨S, rfl⟩
theorem exists_level_hasInfiniteOuterImage (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (fg : FiniteImageActsLinearly) (hp : p ≠ 2) (g : IsGaloisOverSubPadic p K) (f : L.FG) (d : Algebra.trdeg K L = 1) (c : C.Finite) (n : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L ∅ {p})
    {P : Set ℕ} (iu : HasInfiniteOuterImage₂ P L C) : ∃ M : IntermediateField K Ω, L ≤ M ∧ M.FG ∧ (∀ s ∈ NuS L C P, ∀ x ∈ M, s.1 x = x) ∧ HasInfiniteOuterImage₂ {p} M ∅ := by
  classical
  by_contra no
  push Not at no
  have ι := (gs p K K g).1
  have := hs_gal L
  have := Ge_normal₃ L
  have b := no L le_rfl f fun s _ x m => s.1.commutes ⟨x, m⟩
  rw [HasInfiniteOuterImage₂] at b
  push Not at b
  obtain ⟨U, b⟩ := b
  obtain ⟨s, sU, iu⟩ := iu U
  obtain ⟨t, tG, b⟩ := b s sU
  generalize hs : t * s = s0 at b
  obtain ⟨-, nN, cN, -⟩ := kl_main p P K Ω L L le_rfl C _ f f d c rfl
  generalize hN : (NuS L C P).map (ProPGrothendieck.Ge L).subtype = N at iu nN cN
  let A : Finset (fixedField N) → Set (Ω ≃ₐ[L] Ω) := fun S => {θ | θ ∈ ProPGrothendieck.Ge L ∧ ∀ u ∈ ProPGrothendieck.Ge L, ∀ x ∈ S, (θ * s0 * u * (θ * s0)⁻¹ * u⁻¹) x = x}
  have cl : ∀ S, IsClosed (A S) := fun S => (isClosed_Ge L).inter (show IsClosed {θ : Ω ≃ₐ[L] Ω | ∀ u ∈ ProPGrothendieck.Ge L, ∀ x ∈ S, (θ * s0 * u * (θ * s0)⁻¹ * u⁻¹) x = x} by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact ((MulAction.stabilizer (Ω ≃ₐ[L] Ω) x.1).isClosed_of_isOpen (isOpen_stabilizer_algEquiv L x.1)).preimage (continuous_commutator_mul_left s0 u))
  suffices ne : ∀ S, (A S).Nonempty by
    obtain ⟨θ, hθ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed A (fun S T => ⟨S ∪ T, fun _ h => ⟨h.1, fun u m x o => h.2 u m x (Finset.mem_union_left _ o)⟩,
      fun _ h => ⟨h.1, fun u m x o => h.2 u m x (Finset.mem_union_right _ o)⟩⟩) ne (fun S => (cl S).isCompact) cl
    obtain ⟨u, m, o⟩ := iu _ (mul_mem (Set.mem_iInter.1 hθ ∅).1 tG)
    rw [mul_assoc θ, hs] at o
    exact o ((InfiniteGalois.fixingSubgroup_fixedField ⟨N, cN⟩).le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      (Set.mem_iInter.1 hθ {⟨x, hx⟩}).2 u m _ (Finset.mem_singleton_self _)))
  intro S
  have fO : (⋃ x ∈ S, Set.range fun σ : Ω ≃ₐ[L] Ω => σ x.1).Finite := S.finite_toSet.biUnion fun x _ => ((minpoly L x.1).rootSet_finite Ω).subset (by
    rintro _ ⟨σ, rfl⟩
    exact Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩)
  obtain ⟨M, h, fM, sM, st, fx⟩ : ∃ M : IntermediateField K Ω, L ≤ M ∧ M.FG ∧ (∀ x ∈ S, x.1 ∈ M) ∧ (∀ σ : Ω ≃ₐ[L] Ω, ∀ x ∈ M, σ x ∈ M) ∧ ∀ s ∈ NuS L C P, ∀ x ∈ M, s.1 x = x := by
    have o : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x.1 ∈ L ⊔ adjoin K fO.toFinset := fun σ x m =>
      (le_sup_right : adjoin K _ ≤ _) (subset_adjoin _ _ (fO.mem_toFinset.2 (Set.mem_biUnion m ⟨σ, rfl⟩)))
    have w : ∀ (σ : Ω ≃ₐ[L] Ω) (T : IntermediateField K Ω), L ≤ T → (∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x.1 ∈ T) → ∀ x ∈ L ⊔ adjoin K fO.toFinset, σ x ∈ T := fun σ T a b =>
      (sup_le (fun z hz => show σ z ∈ T from (σ.commutes ⟨z, hz⟩).symm ▸ a hz) (adjoin_le_iff.2 fun z hz => by
        obtain ⟨x, m, τ, rfl⟩ := Set.mem_iUnion₂.1 (fO.mem_toFinset.1 hz)
        exact b (σ * τ) x m) : _ ≤ T.comap (σ.restrictScalars K).toAlgHom)
    refine ⟨_, le_sup_left, fg_sup f ⟨_, rfl⟩, o 1, fun σ => w σ _ le_sup_left o, fun s m x hx => (mem_fixedField_iff _ x).1
      (w 1 ((fixedField N).restrictScalars K) (fun z hz => (fixedField N).algebraMap_mem ⟨z, hz⟩) (fun σ y _ => (mem_fixedField_iff _ _).2 fun u hu => ?_) x hx) _ (hN ▸ ⟨s, m, rfl⟩)⟩
    exact σ.symm_apply_eq.1 ((mem_fixedField_iff _ _).1 y.2 (σ⁻¹ * u * σ) (nN.conj_mem' u hu σ))
  have := hs_alg h
  have dM : Algebra.trdeg K M = 1 := by rw [hs_tr, ← hs_tr L, d]
  obtain ⟨cM, -, -, dn, -⟩ := kl_main p {p} K Ω L M h ∅ ∅ f fM d Set.finite_empty rfl
  have nM := (sm p {p} K Ω L ∅ hp rfl g f d Set.finite_empty n M h ∅ fM (fun _ h => h) cM).1
  obtain ⟨y, yL, hy, -⟩ := exists_transcendental_over_algebraicClosure L d
  obtain ⟨θ, θ1, θ2⟩ := fg p {p} K Ω M _ hp rfl g fM dM cM nM (no M h fM fx) (s0.restrictScalars K) ⟨y, h yL, fun a => hy (a.tower_top _), s0.commutes ⟨y, yL⟩⟩
    (fun x => ⟨fun m => by simpa using st s0⁻¹ _ m, st s0 x⟩) fun V => Iff.rfl
  let ρ : ProPGrothendieck.Ge M →* (Ω ≃ₐ[L] Ω) := (hsC (M1 := L) (M2 := M) 1 h).comp (ProPGrothendieck.Ge M).subtype
  have ρG : ∀ u, ρ u ∈ ProPGrothendieck.Ge L := fun u => (hs_mem _).2 ((hs_mem _).1 u.2)
  have ρr : ∀ u ∈ ProPGrothendieck.Ge L, (∀ x ∈ M, u x = x) → u ∈ ρ.range := fun u a b => ⟨⟨hsU u b, (hs_mem _).2 ((hs_mem u).1 a)⟩, rfl⟩
  have ρi : Function.Injective ρ := fun u v e => Subtype.ext (AlgEquiv.ext (AlgEquiv.ext_iff.1 e :))
  have θL : ∀ z ∈ L, θ z = z := by
    obtain ⟨T, rfl⟩ := fM
    refine fixes_curve_of_commutes_open_subgroup hp ι f d Set.finite_empty n θ.toRingEquiv θ1 T fun ⟨u, m⟩ o => ?_
    obtain ⟨u, rfl⟩ := ρr u m (hs_fix u o)
    obtain ⟨_, w, w1, -, w2⟩ := θ2 u
    obtain ⟨v, v1, v2⟩ := b _ (ρG w)
    refine ⟨⟨_, (Ge_normal₃ L).conj_mem _ (ρG w) s0⟩, fun x => (congrArg (fun y => u.1 (θ y)) (s0.apply_symm_apply x).symm).trans (w1 (s0.symm x)).2, ?_⟩
    convert mul_mem v1 ((dn _ ⟨_, ρG (w * u⁻¹)⟩ fun _ => rfl).1 w2) using 1
    refine Subtype.ext ?_
    change s0 * ρ w * s0⁻¹ * (ρ u)⁻¹ = (ProPGrothendieck.Ge L).subtype v * ρ (w * u⁻¹)
    rw [v2, map_mul, map_inv]; group
  let θ' : Ω ≃ₐ[L] Ω := .ofRingEquiv (f := θ.toRingEquiv) fun z => θL z z.2
  have n1 : ρ.range.Normal := ⟨by
    rintro _ ⟨u, rfl⟩ σ
    exact ρr _ ((Ge_normal₃ L).conj_mem _ (ρG u) σ) fun x m => (congrArg σ (u.1.commutes ⟨_, st σ⁻¹ x m⟩)).trans (σ.apply_symm_apply x)⟩
  have n2 : ((NuS M ∅ {p}).map ρ).Normal := ⟨by
    rintro _ ⟨u, m, rfl⟩ σ
    obtain ⟨v, v1, v2⟩ := hsN_conj_of_maps_to (P := {p}) (C := ∅) h h σ⁻¹ (st σ⁻¹) (t := ρ u) ⟨u, m, fun _ => rfl⟩
    exact ⟨v, v1, AlgEquiv.ext fun x => (v2 x).symm⟩⟩
  refine ⟨θ', (hs_mem _).2 θ1, fun u m x o => fixes_curve_of_commutes_open_subgroup hp ι fM dM cM nM (θ' * s0 * u * (θ' * s0)⁻¹ * u⁻¹).toRingEquiv
    ((hs_mem _).1 (mul_mem ((Ge_normal₃ L).conj_mem _ m _) (inv_mem m))) ∅ (fun v _ => ?_) _ (sM x o)⟩
  have q := commutator_commutator_mem_of_normal (R := ρ.range) (N := (NuS M ∅ {p}).map ρ) (τ := θ' * s0) (by
    rintro _ ⟨v, rfl⟩
    obtain ⟨_, w, w1, -, w2⟩ := θ2 v
    refine ⟨_, w2, ?_⟩
    rw [map_mul, map_inv, mul_left_inj, mul_assoc, eq_inv_mul_iff_mul_eq]
    exact AlgEquiv.ext fun x => (w1 x).2.symm) u ⟨v, rfl⟩
  generalize θ' * s0 * u * (θ' * s0)⁻¹ * u⁻¹ = e at q
  obtain ⟨w, hw⟩ := n1.conj_mem' _ ⟨v, rfl⟩ e
  rw [← hw, ← map_inv, ← map_mul, Subgroup.mem_map_iff_mem ρi] at q
  exact ⟨w, fun x => e.symm_apply_eq.1 (DFunLike.congr_fun hw x).symm, q⟩
theorem infiniteImageOnCompletedLevel_of_finiteImageActsLinearly (gs : SubPadicGaloisFieldClass) (sm : TrivialCentraliserInfiniteImageUp) (fg : FiniteImageActsLinearly) : InfiniteImageOnCompletedLevel := by
  intro p _ P K Ω _ _ _ _ _ L _ C hp _ g f d c n iu
  obtain ⟨M, h, fM, fx, nM⟩ := exists_level_hyperbolic_completion hp (gs p K K g).1 f d c n
  have := hs_alg h
  have dM : Algebra.trdeg K M = 1 := by rw [hs_tr, ← hs_tr L, d]
  obtain ⟨cM, -, -, dn, -⟩ := kl_main p {p} K Ω L M h C (valuationSubringsOver h C) f fM d c rfl
  obtain ⟨N, l, fN, fy, i⟩ := exists_level_hasInfiniteOuterImage gs sm fg hp g fM dM cM nM ((sm p {p} K Ω L C hp rfl g f d c n M h _ fM le_rfl cM).2.1 iu)
  exact ⟨N, h.trans l, fN, fun s m => fy ⟨hsU s.1 (fx s m), (hs_mem _).2 ((hs_mem _).1 s.2)⟩ ((dn _ s fun _ => rfl).2 rfl fx m),
    (sm p {p} K Ω M ∅ hp rfl g fM dM Set.finite_empty nM N l ∅ fN (fun _ h => h) Set.finite_empty).1, i⟩
end ProPGrothendieck.HyperbolicCurves
