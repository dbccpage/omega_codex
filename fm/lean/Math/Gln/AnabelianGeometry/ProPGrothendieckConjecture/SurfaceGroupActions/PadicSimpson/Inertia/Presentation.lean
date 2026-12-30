import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.Relation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GraphClassStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors.FiniteSupport

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise

section
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
theorem inertia_presentation_of_gn_of_rc (w0 : W0) (kt : SurfaceActionWeightCriterion.CurveGroupComparison) {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {t : X.Ω} {B : Set (Qb p)} {M : IntermediateField (Qb p) X.Ω} {g : ℕ}
    (ht : t ∈ M) (hB : B.Nonempty) (hg : IsFunctionFieldOfGenus (Qb p) M g) (h0 : IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (n := 0) 1) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : TotallyDisconnectedSpace F) (π : X.PointwiseFixingSubgroup M →* F)
      (n : ℕ) (V : Fin n → X.ValuationRings) (s : Fin n → X.PointwiseFixingSubgroup M) (x : Ix g → X.PointwiseFixingSubgroup M), Nonempty (Fin n) ∧ AreBoundaryPlaceRepresentatives t B M V ∧ (∀ i, IsCanonicalInertiaGenerator X M (V i) (s i)) ∧ AbsoluteGrothendieck.SecondMomentDistributions.ProP p F ∧
      AbsoluteGrothendieck.CurveSurfaceGroup.Pre p ((π ∘ x) ∘ .inl) ((π ∘ x) ∘ .inr) (π ∘ s) ∧
      (∀ m (σ : F → Matrix (Fin m) (Fin m) ℂ_[p]) ρ, Continuous σ → σ 1 = 1 → (∀ u v, σ (u * v) = σ u * σ v) → (∀ a : X.PointwiseFixingSubgroup M, ρ a = σ (π a)) → IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) ρ) ∧
      ∀ l : X.Au → ℂ_[p], IsUnramifiedContinuousRep X t B (X.PointwiseFixingSubgroup M) (fun s => !![1, l s; 0, 1]) → ∃ L : F → ℂ_[p], Continuous L ∧ (∀ u v, L (u * v) = L u + L v) ∧ ∀ a : X.PointwiseFixingSubgroup M, L (π a) = l a := by
  obtain ⟨al, ψ, hψ, op, pl⟩ := kt p X hp M g hg
  obtain ⟨_, _, _, rfl⟩ := hg
  have : IsAlgClosure M X.Ω := ⟨inferInstance, al⟩
  have : CharZero M := algebraRat.charZero _
  have : IsGalois M X.Ω := isGalois_of_isAlgClosed_charZero _ _
  let Z : Set (Place (Qb p) M) := {b | ∃ W : X.ValuationRings, (IsPlaceTrivialOnConstants ℚ_[p] W ∧ W ∉ X.PP t Bᶜ) ∧ W.comap (algebraMap M _) = b.1}
  have hZ : Z.Finite := by
    refine ((AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.finite_setOf_poles₂ (k := Qb p) (⟨t, ht⟩ : M)).union (h0.2.1.biUnion fun z _ =>
      AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.finite_setOf_poles₂ (k := Qb p) ((⟨t, ht⟩ : M) - algebraMap _ _ z)⁻¹)).subset ?_
    rintro b ⟨W, ⟨h, k⟩, e⟩
    by_cases m : t ∈ W
    · refine .inr (Set.mem_biUnion (x := X.ev W t) (by_contra fun b => k ⟨h, m, b⟩) ?_)
      change _ ∉ b.1
      rw [← e]
      exact (Vs_valuation_lt_one_iff_eq_zero_or_inv_notMem.1 (valuation_sub_placeValue_lt_one h m)).resolve_left fun q => h0.1 (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, (sub_eq_zero.1 q).symm⟩)
    · refine .inl ?_
      change _ ∉ b.1
      rw [← e]; exact m
  have zz : ∀ (W : X.ValuationRings) (b : Place (Qb p) M), W.comap (algebraMap M _) = b.1 → (b ∉ hZ.toFinset ↔ W ∈ X.PP t Bᶜ) := fun W b e => by
    rw [hZ.mem_toFinset]
    refine ⟨fun h => by_contra fun k => h ⟨W, ⟨(pl W).1.2 ⟨b, e⟩, k⟩, e⟩, ?_⟩
    rintro h ⟨W', k, e'⟩
    obtain ⟨s, hs, rfl⟩ := (((pl W).2 b e).2.2.2.1 W').1 e'
    exact k.2 (smul_mem_PP_of_mem_Fx_insert_Cs (fx_le_fx_insert_Cs ht hs) h)
  have ine : ∀ (W : X.ValuationRings) γ, (∀ z, z ∈ W ↔ γ z ∈ W) ↔ (ψ γ).1 • W = W := fun W γ => by
    rw [smul_valuationSubring_eq_iff₂]; simp only [hψ, iff_comm]
  obtain ⟨-, ⟨F, _, _, _, _, _, _, π, G⟩, H⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M X.Ω hZ.toFinset
  let b : Fin hZ.toFinset.card → Place (Qb p) M := fun i => hZ.toFinset.equivFin.symm i
  have bi : Function.Injective b := Subtype.val_injective.comp hZ.toFinset.equivFin.symm.injective
  have bs : ∀ V, V ∈ hZ.toFinset ↔ ∃ c, b c = V := fun V =>
    ⟨fun h => ⟨hZ.toFinset.equivFin ⟨V, h⟩, by simp [b]⟩, by rintro ⟨c, rfl⟩; exact (hZ.toFinset.equivFin.symm c).2⟩
  choose O hO eO using fun c => hZ.mem_toFinset.1 ((bs _).2 ⟨c, rfl⟩)
  choose γ hγ using fun c => (H F π G).2 X.ζ X.ep (b c) (O c) (eO c)
  obtain ⟨pro, α, β, y, cj, pre, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupMarkedType_holds p hp M X.Ω F π hZ.toFinset X.ζ _ b (fun c => π (γ c)) G X.ep ⟨bi, bs, fun c => ⟨γ c, ⟨O c, hγ c⟩, .refl _⟩⟩
  choose f hf using fun c => isConj_iff.1 (cj c)
  choose δ hδ using fun c => G.2.1 (f c)
  choose x hx using fun i => G.2.1 (Sum.elim α β i)
  have eV : ∀ c, ((ψ (δ c)).1 • O c).comap (algebraMap M _) = (b c).1 := fun c => (((pl _).2 _ (eO c)).2.2.2.1 _).2 ⟨_, (ψ (δ c)).2, rfl⟩
  have rp : AreBoundaryPlaceRepresentatives t B M fun c => (ψ (δ c)).1 • O c := by
    refine ⟨fun c => exists_pm_iff_pl_and_notMem_PP.2 ⟨(pl _).1.2 ⟨_, eV c⟩, fun k => (zz _ _ (eV c)).2 k ((bs _).2 ⟨c, rfl⟩)⟩, fun W w w' h => ?_⟩
    have k := exists_pm_iff_pl_and_notMem_PP.1 ⟨_, _, h⟩
    obtain ⟨q, e⟩ := (pl W).1.1 k.1
    obtain ⟨c, rfl⟩ := (bs q).1 (hZ.mem_toFinset.2 ⟨W, k, e⟩)
    exact ⟨c, (((pl _).2 _ (eV c)).2.2.2.1 W).1 e, fun c' h' => bi (Subtype.ext (((((pl _).2 _ (eV c')).2.2.2.1 W).2 h').symm.trans e))⟩
  refine ⟨F, _, _, ‹_›, ‹_›, ‹_›, π.comp ψ.symm.toMonoidHom, _, _, fun c => ψ (δ c * γ c * (δ c)⁻¹), ψ ∘ x, ?_, rp, fun c => ?_, pro, ?_, fun m σ ρ c1 c2 c3 c4 => ?_, fun l hl => ?_⟩
  · obtain ⟨z, hz⟩ := hB
    obtain ⟨W, hW⟩ := (((w0.ev p X hp).2 t h0.1).2.1 z).1
    exact ⟨(rp.2 W _ _ (.inl ⟨PP_mono (Set.singleton_subset_iff.2 hz) hW, rfl, rfl⟩)).choose⟩
  · simp only [map_mul, map_inv]
    exact cg_smul_conj (ψ (δ c)).2 ((((pl _).2 _ (eO c)).2.2.1 _).2 (hγ c)) fun u hu =>
      (((pl _).2 _ (eO c)).2.1 ⟨u, hu.1⟩).2 ((((pl _).2 _ (eV c)).2.1 ⟨u, hu.1⟩).1 hu)
  · convert pre using 1 <;> funext i <;> simp [hx, hδ, hf]
  · refine ⟨h0.1, h0.2.1, h0.2.2.1, (c4 1).trans (by rw [map_one, c2]), fun a ha a' ha' => ?_, fun ε hε => ?_, fun W hW a ha e => ?_⟩
    · rw [c4 ⟨a, ha⟩, c4 ⟨a', ha'⟩, ← c3, ← map_mul]; exact c4 (⟨a, ha⟩ * ⟨a', ha'⟩)
    · obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := ⋂ i, ⋂ j, {u | ‖(σ u - 1) i j‖ < ε})
        (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_lt (((c1.sub continuous_const).matrix_elem i j).norm) continuous_const) (by simp [c2, hε])
      obtain ⟨S, f1, f2⟩ := (op (U.toSubgroup.comap (π.comp ψ.symm.toMonoidHom))).1 (by
        convert U.isOpen'.preimage G.1 using 1
        ext; simp)
      obtain ⟨T, g1, g2⟩ := h0.2.2.2.2.2.1 1 one_pos
      refine ⟨S ∪ T, f1.union g1, fun a ha => ?_⟩
      have k := (g2 a (Fx_le_Fx_of_subset (Set.union_subset_union_left _ Set.subset_union_right) ha)).1
      refine ⟨k, fun i j => ?_⟩
      have := hU (f2 (x := ⟨a, k⟩) (Fx_le_Fx_of_subset (Set.subset_union_left.trans Set.subset_union_left) ha))
      rw [c4 ⟨a, k⟩]
      exact (Set.mem_iInter₂.1 this i j).le
    · have k := (h0.2.2.2.2.2.2 W hW a ha e).1
      obtain ⟨q, eq⟩ := (pl W).1.1 hW.1
      refine ⟨k, (c4 ⟨a, k⟩).trans (c2 ▸ congrArg σ ((G.2.2 _).2 fun N _ _ _ h => h q W _ ((zz W q eq).2 hW) ⟨eq, (ine W _).2 (by simpa using e)⟩))⟩
  · let l' : X.PointwiseFixingSubgroup M →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun a => .ofAdd (l a)) fun a a' => by
      have := congrFun (congrFun (hl.2.2.2.2.1 a a.2 a' a'.2) 0) 1
      rw [← ofAdd_add, add_comm]; exact congrArg _ (by simpa [Matrix.mul_apply] using this)
    obtain ⟨L, l1, l2, l3⟩ := exists_continuous_additive_descent π G.1 G.2.1 (l'.comp ψ.toMonoidHom) (fun ε h => (op (smallHomSubgroup l' ε h)).2 (by
      obtain ⟨S, f1, f2⟩ := hl.2.2.2.2.2.1 ε h
      refine ⟨S, f1, fun a ha => ?_⟩
      change ‖l a‖ ≤ ε
      simpa using (f2 a (by rw [Fx_union_eq_inf]; exact ⟨ha, h0.2.2.1 a.2⟩)).2 0 1)) fun a ha N n1 n2 n3 n4 => (G.2.2 a).1 ha N n1 n2 n3 fun q W d hq hd => n4 (by
      change l (ψ d) = 0
      simpa using congrFun (congrFun (hl.2.2.2.2.2.2 W ((zz W q hd.1).1 hq) _ (fx_le_fx_insert_Cs ht (ψ d).2) ((ine W d).1 hd.2)).2 0) 1)
    exact ⟨L, l1, l2, fun a => by simpa [l'] using l3 (ψ.symm a)⟩
end

theorem inertia_presentation_of_base : W0 → SurfaceActionWeightCriterion.CurveGroupComparison → BoundaryPlaceGenerators := by
  intro w0 kt p _ X hp t B M g ht hB hg h0
  classical
  obtain ⟨F, _, _, _, _, _, π, n, V, s, x, ⟨i0⟩, rp, cg, pro, pre, up, dn⟩ := inertia_presentation_of_gn_of_rc w0 kt hp ht hB hg h0
  obtain ⟨ex, bd⟩ := exists_group_heisenberg_lift_and_hom_bound pro pre
  let E : (F → ℂ_[p]) → X.Au → ℂ_[p] := fun A a => if h : a ∈ X.PointwiseFixingSubgroup M then A (π ⟨a, h⟩) else 0
  have hE : ∀ A (a : X.PointwiseFixingSubgroup M), E A a = A (π a) := fun A a => dif_pos a.2
  have z : ∀ A : F → ℂ_[p], (∀ u v, A (u * v) = A u + A v) → A 1 = 0 := fun A h => by simpa using h 1 1
  refine ⟨n, V, fun i => s i, fun i => x i, rp, cg, fun i => (x i).2, fun α r hr => ?_, fun l' hl' => ?_⟩
  · obtain ⟨_, L, _, -, c, -, -, e1, -, e2, -, m⟩ := ex 0 α r 0 hr (by simp [sy])
    refine ⟨E L, up 2 (fun u => !![1, L u; 0, 1]) _ (by fun_prop) ?_ (fun u v => ?_) fun a => by rw [hE], funext fun i => (hE L _).trans (congrFun e1 i),
      funext fun i => (hE L _).trans (congrFun e2 i)⟩
    · rw [z L fun u v => (m u v).2.1, Matrix.one_fin_two]
    · simp [(m u v).2.1, add_comm]
  obtain ⟨L', c', m', e'⟩ := dn l' hl'
  have x' : L' ∘ π ∘ x = l' ∘ fun i => (x i).1 := funext fun i => e' _
  have s' : L' ∘ π ∘ s = l' ∘ fun i => (s i).1 := funext fun i => e' _
  have S' : ∑ i, l' (s i) = 0 := by simpa [e'] using (bd L' c' m').1
  refine ⟨S', fun a ha => by rw [← x', ← s', ← e' ⟨a, ha⟩]; exact (bd L' c' m').2 _, fun l hl h => ?_⟩
  obtain ⟨L, c, m, e⟩ := dn l hl
  obtain ⟨A, A', C, a1, a2, a3, b1, b2, b3, b4, b5, k⟩ := ex (l ∘ fun i => (x i).1) (l' ∘ fun i => (x i).1) (l' ∘ fun i => (s i).1)
    (Pi.single i0 (-sy (l ∘ fun i => (x i).1) (l' ∘ fun i => (x i).1))) S' (by simp)
  have un : ∀ A L : F → ℂ_[p], Continuous A → Continuous L → (∀ u v, A (u * v) = A u + A v) → (∀ u v, L (u * v) = L u + L v) →
      A ∘ π ∘ x = L ∘ π ∘ x → A ∘ π ∘ s = L ∘ π ∘ s → A = L := fun A L h1 h2 h3 h4 h5 h6 => funext fun u => by
    have := (bd (A - L) (h1.sub h2) fun u v => by simp only [Pi.sub_apply, h3, h4]; ring).2 u
    rwa [Pi.sub_comp, Pi.sub_comp, h5, h6, sub_self, sub_self, norm_zero, norm_zero, max_self, norm_le_zero_iff, Pi.sub_apply, sub_eq_zero] at this
  obtain rfl := un A L a1 c (fun u v => (k u v).1) m (b1.trans (funext fun i => (e _).symm)) (b3.trans (h.symm.trans (funext fun i => (e _).symm)))
  obtain rfl := un A' L' a2 c' (fun u v => (k u v).2.1) m' (b2.trans x'.symm) (b4.trans s'.symm)
  refine ⟨E C, up 3 (fun u => !![1, A u, C u; 0, 1, A' u; 0, 0, 1]) _ (by fun_prop) ?_ (fun u v => ?_) fun a => by rw [hE, e, e'], ?_⟩
  · have : C 1 = 0 := by simpa [z A m] using (k 1 1).2.2
    rw [z A m, z A' m', this, Matrix.one_fin_three]
  · simp [m, m', (k u v).2.2, add_comm, add_left_comm, add_assoc]
  · simp only [hE]
    rw [show ∑ i, C (π (s i)) = ∑ i, (C ∘ π ∘ s) i from rfl, b5]; simp
end ProPGrothendieck.PadicSimpsonCocycles
