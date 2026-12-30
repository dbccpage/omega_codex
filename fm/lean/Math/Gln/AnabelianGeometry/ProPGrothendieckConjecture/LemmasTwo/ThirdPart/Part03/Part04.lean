import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {O : Type} [Group O] [TopologicalSpace O] (S : Set O)
def up : H1 l S →ₗ[ℚ_[l]] Submodule.span ℂ_[l] (AbsoluteGenusZero.PadicComplexHoms l S) where
  toFun v := ⟨_, j1_up v.2 1⟩
  map_add' _ _ := Subtype.ext (funext fun _ => add_smul ..)
  map_smul' _ _ := Subtype.ext (funext fun _ => mul_smul ..)
def dn (f : ℂ_[l] →ₗ[ℚ_[l]] ℚ_[l]) : Submodule.span ℂ_[l] (AbsoluteGenusZero.PadicComplexHoms l S) →ₗ[ℚ_[l]] O → ℚ_[l] := f.compLeft O ∘ₗ (Submodule.subtype _).restrictScalars _
theorem contraction_smul_base_change (f c) (v : H1 l S) : dn S f (c • up S v) = f c • v.1 := funext fun u => show f (c * v.1 u • 1) = _ by simp [mul_comm]
theorem span_range_base_change_of_dense_finset (h : ∃ J : Finset O, Dense (Subgroup.closure (J : Set O) : Set O)) : Submodule.span ℂ_[l] (Set.range (up (l := l) S)) = ⊤ := top_unique fun w _ => by
  obtain ⟨J, h⟩ := h
  obtain ⟨c, a, z⟩ := hc_mem.1 w.2
  let Z := Submodule.span ℚ_[l] (w.1 '' J)
  have : FiniteDimensional ℚ_[l] Z := .span_of_finite _ (J.finite_toSet.image _)
  have m : ∀ u, w.1 u ∈ Z := fun u => (Z.closed_of_finiteDimensional.preimage c).closure_subset_iff.2
    ((Subgroup.closure_le (Z.toAddSubgroup.toSubgroup.comap (MonoidHom.mk' (M := O) (G := Multiplicative ℂ_[l]) w.1 a))).2 fun x o => Submodule.subset_span ⟨x, o, rfl⟩) (h u)
  let b := finBasis ℚ_[l] Z
  convert sum_mem fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (b i).1 (Submodule.subset_span (s := Set.range (up S)) ⟨⟨fun u => b.coord i ⟨_, m u⟩, ge_h1.2 ⟨(b.coord i).continuous_of_finiteDimensional.comp (c.subtype_mk _),
    fun x y => (congrArg _ (Subtype.ext (a x y))).trans (map_add _ _ _), fun x o => (congrArg _ (Subtype.ext (z x o))).trans (map_zero _)⟩⟩, rfl⟩)
  ext u
  simpa [up, mul_comm, -Basis.sum_repr] using congrArg Subtype.val (b.sum_repr ⟨_, m u⟩).symm
end
variable {k K Ω F : Type} [Field k] [Field K] [Algebra k K] [Field Ω] [Field F] [Algebra Ω F] {r : ℕ} {C₀ : Fin r → IntermediateField k K} {C : Fin r → IntermediateField Ω F} (R : ∀ i, Ge (C i) →* Ge (C₀ i)) {l : ℕ} [Fact l.Prime]
def gg (f : ℂ_[l] →ₗ[ℚ_[l]] ℚ_[l]) : CurveHomProduct l C₀ →ₗ[ℚ_[l]] Fin r → PadicGermSpace l Ω F := .pi fun i => groupMapGerm l (C i) ∘ₗ .funLeft _ _ (R i) ∘ₗ dn _ f ∘ₗ .proj i
variable [IsAlgClosed Ω] [IsAlgClosed F] [CharZero Ω] (cv : ∀ i, Cv (C i) ∅) {J : K →+* F} (h : ∀ i u z, J ((R i u).1 z) = u.1 (J z))
include cv h in
omit [IsAlgClosed F] [CharZero Ω] in
theorem c_co [IsAlgClosed K] [CharZero k] [IsAlgClosed k] (c₀ : ∀ i, Cv (C₀ i) ∅) (ex : ∀ a : K ≃ₐ[k] K, ∃ b : ConstantPreservingAutomorphisms Ω F, b.1.2 = 1 ∧ ∀ z, b.1.1 (J z) = J (a z)) (c : PrimeFreeCorrespondence C₀) : ∃ A, RationalSumMatrix A ∧ ∀ (l : ℕ) [Fact l.Prime] f (w w' : CurveHomProduct l C₀), (∀ j ≠ c.j, w' j = 0) →
    (∀ u : c.N, (w' c.j).1 u = ∑ᶠ t : Ge (C₀ c.j) ⧸ c.N.toSubgroup, (w c.i).1 (c.f (MulAut.conjNormal (H := c.N.toSubgroup) t.out u))) → gg R f w' = A l (gg R f w) := by
  obtain ⟨i, j, a, N, c, h1⟩ := c
  have := (c₀ j).2.2.2.1
  have := (cv j).2.2.2.1
  have : CompactSpace (Ge (C₀ j)) := compactSpace_geometricGroup₂
  have : Finite (Ge (C₀ j) ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Ge (C₀ j) ⧸ N.toSubgroup)
  choose b b1 b2 using fun t : Ge (C₀ j) ⧸ N.toSubgroup => ex (a * t.out.1.restrictScalars k)
  obtain ⟨s, hs, e⟩ := (mem_nhds_subtype _ _ _).1 (N.isOpen.mem_nhds N.toSubgroup.one_mem)
  obtain ⟨Z, hZ⟩ := exists_finset_fixing_subset_of_mem_nhds hs
  refine ⟨fun l _ => .single _ _ j ∘ₗ (∑ t, ac l (b t)⁻¹) ∘ₗ .proj i, .pm (fun _ => i) (b := fun n => if n = j then fun l _ => ∑ t, ac l (b t)⁻¹ else fun _ _ => 0) (fun n => by
    split_ifs; exacts [.sum _ fun t => .ac _ (inv_eq_one.2 (b1 t)), .zero]) fun l _ v n => by by_cases o : n = j <;> simp [o], fun l _ f w w' w1 w2 => funext fun n => ?_⟩
  obtain rfl | o := eq_or_ne n j
  swap
  · simp [gg, w1 n o, o]
  refine .trans (Germ.coe_eq.2 ?_) (((map_sum (Germ.coeAddHom _) (fun t u => f ((w i).1 (R i (geT (C i) ((b t)⁻¹⁻¹ * u * (b t)⁻¹))))) _).trans (LinearMap.sum_apply .univ (fun t => ac l (b t)⁻¹) (gg R f w i)).symm).trans (Pi.single_eq_same (M := fun _ => PadicGermSpace l Ω F) n _).symm)
  filter_upwards [ge_ev (cv n).1, eventually_all.2 fun t => (tendsto_conj_nhds_constantPreserving (b t)⁻¹).eventually (ge_ev (cv i).1), (eventually_all_finset Z).2 fun z _ => (mem_inf_of_left (mem_iInf_of_mem (J z) fun _ h => h) : ∀ᶠ u in NearIdentityFilter₃ Ω F, u.1.1 (J z) = J z)] with u ⟨v, o⟩ x y
  have m : R n v ∈ N := e (hZ _ fun z q => J.injective ((h n v z).trans ((o _).symm.trans (y z q))))
  refine (congrArg (f <| (w' n).1 <| R n ·) (groupElement_eq_of_apply_eq o)).trans ((congrArg f (w2 ⟨_, m⟩)).trans ?_)
  rw [finsum_eq_sum_of_fintype, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => congrArg (f <| (w i).1 ·) (Subtype.ext (AlgEquiv.ext fun z => J.injective ?_))
  obtain ⟨v', q⟩ := x t
  obtain ⟨z, rfl⟩ := (a * t.out.1.restrictScalars k).surjective z
  rw [groupElement_eq_of_apply_eq q, h, ← q, ← b2, inv_inv]
  refine (congrArg J (h1 _ _)).trans (.trans ?_ (congrArg ((b t).1.1 <| u.1.1 ·) ((b t).1.1.symm_apply_apply _).symm))
  rw [o, ← h, b2]
  exact congrArg (J <| a <| t.out.1 <| (R n v).1 ·) (t.out.1.symm_apply_apply z)
variable (rb : CompleteCurveMapsFreeValues) (m : Nonempty (Ω →+* Qb l)) (bj : ∀ i, Set.BijOn (· ∘ R i) (AbsoluteGenusZero.PadicComplexHoms l (MaxProPUnramifiedKernel (C₀ i) ∅ l : Set (Ge (C₀ i)))) (AbsoluteGenusZero.PadicComplexHoms l (MaxProPUnramifiedKernel (C i) ∅ l : Set (Ge (C i)))))
include cv rb m bj
theorem linear_comp_mem_rational_classes (f : ℂ_[l] →ₗ[ℚ_[l]] ℚ_[l]) (w : CurveHomProduct l C₀) (i) : f ∘ (w i).1 ∘ R i ∈ PadicH1OfSubfield l (C i) := let ⟨_, _, _, _, _, h⟩ := g_dn (cv i) rb m; (h _ ((bj i).1 (hc_mem.1 (w i).2))).2 f
include h in
theorem action_on_class_compatible {g σ a ρ} (s : IsCurvePermutingAction C₀ g σ a ρ) {i} {b : ConstantPreservingAutomorphisms Ω F} (e : ∀ z, b.1.1 (J z) = J (a i z)) (o : ∀ z ∈ C i, b.1.1 z ∈ C (σ i)) (f w) : ac l b (gg R f w i) = gg R f (ρ w) (σ i) :=
  (g_mv (cv _) (cv _) o ⟨_, linear_comp_mem_rational_classes R cv rb m bj f w i⟩ ⟨_, linear_comp_mem_rational_classes R cv rb m bj f (ρ w) _⟩).1 fun u v q => congrArg f ((s i).2.2 w _ _ fun z => J.injective (by rw [h, ← e, q, ← h, e]))
theorem c_u : ∃ u : Submodule.pi .univ (fun i => GermSpanOfClasses l (C i)) →ₗ[ℚ_[l]] CurveHomProduct l C₀, (∀ f c y, gg R f (c • u y) = f c • y.1) ∧ Submodule.span ℂ_[l] (Set.range u) = ⊤ ∧ (∀ w w' : CurveHomProduct l C₀, (∀ f, gg R f w = gg R f w') → w = w') ∧
    FiniteDimensional ℚ_[l] (Submodule.pi .univ fun i => GermSpanOfClasses l (C i)) := by
  have al := fun i => (cv i).2.2.2.1
  have i0 : ∀ w w' : CurveHomProduct l C₀, (∀ f, gg R f w = gg R f w') → w = w' := fun w w' e => funext fun i => Subtype.ext ((bj i).injOn (hc_mem.1 (w i).2) (hc_mem.1 (w' i).2) (funext fun u => sub_eq_zero.1
    ((forall_dual_apply_eq_zero_iff ℚ_[l] _).1 fun f => (map_sub ..).trans (sub_eq_zero.2 (congrFun (congrArg Subtype.val (ge_inj (l := ⟨_, linear_comp_mem_rational_classes R cv rb m bj f w i⟩) (l' := ⟨_, linear_comp_mem_rational_classes R cv rb m bj f w' i⟩)
      (gof_groupMapGerm _) ((gof_iff_eq_groupMapGerm (cv i).1).2 (congrFun (e f) i)))) u)))))
  choose u hu using fun y : Submodule.pi .univ (fun i => GermSpanOfClasses l (C i)) => show ∃ w, ∀ f c, gg R f (c • w) = f c • y.1 by
    choose v e using fun i => (g_hg (cv i)).1 (y.2 i trivial)
    choose w a b using fun i => (bj i).surjOn (hc_mem.1 (up _ (v i)).2)
    exact ⟨fun i => ⟨w i, hc_mem.2 (a i)⟩, fun f c => funext fun i => (congrArg (groupMapGerm l _) ((congrArg (fun z : Ge (C i) → ℂ_[l] => f ∘ (c • z)) (b i)).trans (contraction_smul_base_change _ f c (v i)))).trans ((map_smul ..).trans (congrArg _ (e i)))⟩
  have u1 := fun y f => one_smul ℂ_[l] (u y) ▸ hu y f 1
  choose I _ x v d1 d2 using fun i => g_dn (cv i) rb m
  let y := fun z : Σ i, I i => (⟨Pi.single z.1 (groupMapGerm l _ (v z.1 z.2).1), fun i _ => by
    obtain rfl | o := eq_or_ne i z.1
    exacts [(g_hg (cv _)).2 ⟨_, (Pi.single_eq_same (M := fun _ => PadicGermSpace l Ω F) ..).symm⟩, Pi.single_eq_of_ne (M := fun _ => PadicGermSpace l Ω F) o _ ▸ zero_mem _]⟩ : Submodule.pi .univ fun i => GermSpanOfClasses l (C i))
  have e : ∀ f w, gg R f w = ∑ z, f ((w z.1).1 (R _ (x z.1 z.2))) • (y z).1 := fun f w => funext fun i => by
    rw [Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun j o => by simp [y, o.symm]]
    simp only [y, Pi.smul_apply, Pi.single_eq_same, ← map_smul]
    refine .trans ?_ (map_sum (groupMapGerm l (C i)) _ _)
    exact congrArg (groupMapGerm l _) ((congrArg (f ∘ ·) (d2 i _ ((bj i).1 (hc_mem.1 (w i).2))).1).trans (funext fun u => .trans (by simp [mul_comm]) (Finset.sum_apply u .univ fun j => f ((w i).1 (R i (x i j))) • (v i j).1).symm))
  refine ⟨⟨⟨u, fun a b => i0 _ _ fun f => by simp [u1]⟩, fun c a => i0 _ _ fun f => by simp [u1, smul_comm c]⟩, fun f c y => hu y f c, top_unique fun w _ => ?_, i0, ⟨Submodule.fg_def.2 ⟨_, Set.finite_range y, top_unique fun a _ => ?_⟩⟩⟩
  · rw [i0 w (∑ z, (w z.1).1 (R _ (x z.1 z.2)) • u (y z)) fun f => by simp only [map_sum, hu, ← e]]
    exact sum_mem fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  obtain ⟨f, o⟩ := Projective.exists_dual_eq_one ℚ_[l] (one_ne_zero (α := ℂ_[l]))
  rw [show a = ∑ z, f ((u a z.1).1 (R _ (x z.1 z.2))) • y z from Subtype.ext (by simpa [u1, o] using e f (u a))]
  exact sum_mem fun z _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
theorem c_lt {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [Module ℤ_[l] V] [IsScalarTower ℤ_[l] ℚ_[l] V] (τ : V →ₗ[ℚ_[l]] CurveHomProduct l C₀) (f) (i : ∀ v, gg R f (τ v) = 0 → v = 0) : ∃ Λ : Submodule ℤ_[l] V, Λ.FG ∧ Submodule.span ℚ_[l] (Λ : Set V) = ⊤ ∧
    ∀ (σ : Equiv.Perm (Fin r)) (b : Fin r → ConstantPreservingAutomorphisms Ω F), (∀ i, ∀ z ∈ C i, (b i).1.1 z ∈ C (σ i)) → ∀ v ∈ Λ, ∀ v', (∀ i, ac l (b i) (gg R f (τ v) i) = gg R f (τ v') (σ i)) → v' ∈ Λ := by
  choose I _ x _ d _ using fun i => g_dn (cv i) rb m
  have q := fun v => linear_comp_mem_rational_classes R cv rb m bj f (τ v)
  refine (t_lt (.pi fun t : Σ i, Ge (C i) => .proj (R t.1 t.2) ∘ₗ dn _ f ∘ₗ .proj t.1 ∘ₗ τ) (fun z : Σ i, I i => ⟨z.1, x z.1 z.2⟩) (fun v o => i v (funext fun j =>
    (congrArg (groupMapGerm l _ ·.1) (d j ⟨_, q v j⟩ fun n => o ⟨j, n⟩)).trans (map_zero _))) fun v => ?_).imp fun Λ => .imp_right (.imp_right fun e σ b s v a v' o => (e _).2 fun ⟨j, u'⟩ => ?_)
  · choose c e using fun j => have := (cv j).2.2.2.1; (compactSpace_geometricGroup₂ (M := C j)).1.exists_bound_of_continuousOn (ge_h1.1 (q v j)).1.continuousOn
    exact (Finite.bddAbove_range c).imp fun _ o t => (e _ _ trivial).trans (o ⟨_, rfl⟩)
  obtain ⟨j, rfl⟩ := σ.surjective j
  obtain ⟨u, t⟩ := exists_galois_intertwining_ringAut _ (s j) u'
  exact (congrArg norm ((g_mv (cv _) (cv _) (s j) ⟨_, q v j⟩ ⟨_, q v' _⟩).2 (o j) u u' t)).trans_le ((e v).1 a ⟨j, u⟩)
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
