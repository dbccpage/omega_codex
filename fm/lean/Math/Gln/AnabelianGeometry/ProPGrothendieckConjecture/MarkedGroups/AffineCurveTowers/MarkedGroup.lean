import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.AffineCurveTowers.PuncturedCurveTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.SenTheoryCharts
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {k Q E M : Type} [Field k] [Group Q] [TopologicalSpace Q] [T2Space Q] [Group E] [TopologicalSpace E] [Field M] [Algebra k M] [CharZero k]
  {S S' : Finset (Place k M)} {π : GaM M →* Q} {ρ : GaM M →* E} {q : E →* Q}
theorem finite_pGroup_hom_descends_of_kills_inertia (hπ : Grp p S π) (hc : Continuous ρ) (hs : Function.Surjective ρ) (hq : ∀ γ, q (ρ γ) = π γ) {P : Type} [Group P] [Finite P] (hP : IsPGroup p P) (t : E →* P) (h1 : IsLocallyConstant t)
    (h2 : ∀ V O δ, V ∉ S → Ine V O δ → t (ρ δ) = 1) : ∃ s : Q →* P, IsLocallyConstant s ∧ (∀ y, s (q y) = t y) ∧ ∀ s' : Q →* P, s'.comp q = t → s' = s := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have hl : IsLocallyConstant (t.comp ρ) := h1.comp_continuous hc
  obtain ⟨s, hsc, hsπ⟩ := as_lift π (t.comp ρ) hπ.1 hπ.2.1 hl.continuous fun γ h => eq_one_of_kills_inertia_of_mem_unramifiedKernel hP _ hl h2 ((hπ.2.2 γ).1 h)
  have hst : ∀ y, s (q y) = t y := fun y => by
    obtain ⟨γ, rfl⟩ := hs y
    rw [hq, hsπ]; rfl
  refine ⟨s, (IsLocallyConstant.iff_continuous _).2 hsc, hst, fun s' e => MonoidHom.ext fun y => ?_⟩
  obtain ⟨γ, rfl⟩ := hπ.2.1 y
  rw [← hq, hst, ← e]; rfl
variable [IsTopologicalGroup Q] [IsTopologicalGroup E] [CompactSpace E]
omit [CharZero k] in
theorem inertia_image_iff_mem_cyc_map (cq : Continuous q) (hq : ∀ γ, q (ρ γ) = π γ) {V : Place k M} {O} {x : E} (hI : ∀ f, (∃ γ, Ine V O γ ∧ ρ γ = f) ↔ f ∈ Cyc x) (f) :
    (∃ γ, Ine V O γ ∧ π γ = f) ↔ f ∈ Cyc (q x) := by
  rw [← CurveGroupType.Cv.procyclic_map_of_compact q cq]
  exact ⟨fun ⟨γ, h, e⟩ => ⟨ρ γ, (hI _).1 ⟨γ, h, rfl⟩, (hq γ).trans e⟩, fun ⟨y, h, e⟩ => ((hI y).2 h).imp fun γ h => ⟨h.1, by rw [← hq, h.2, e]⟩⟩
omit [IsTopologicalGroup Q] [CompactSpace E] in
theorem markSys_fill_in_all_but_first {g n : ℕ} {V : Fin (n + 1) → Place k M} {a b : Fin g → E} {x : Fin (n + 1) → E} (hg : 1 ≤ g) (hρ : Grp p S ρ) (hπ : Grp p {V 0} π) (cq : Continuous q) (hq : ∀ γ, q (ρ γ) = π γ)
    (hL : CurveGroupType.Lists V S) (hM : MarkSys p a b x) (hI : CurveGroupType.GeneratesInertiaImages V ρ x) : MarkSys p (q ∘ a) (q ∘ b) ![q (x 0)] ∧ ∀ c ≠ 0, q (x c) = 1 := by
  have sf : ∀ y : E, y ∈ Cyc y := fun y => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)
  have h0 : ∀ c ≠ 0, q (x c) = 1 := fun c hc => by
    obtain ⟨O, -, h⟩ := hI c
    obtain ⟨γ, h1, h2⟩ := (h _).2 (sf _)
    rw [← h2, hq]
    exact (hπ.2.2 γ).2 fun N _ _ _ hN => hN _ O γ (fun e => hc (hL.1 (Finset.mem_singleton.1 e))) h1
  have rl : ∀ {P : Type} [Group P] (a b : Fin g → P) (ξ : Fin 1 → P), CuspedSurfaceGroupWeights.rel a b (Fin.cons (ξ 0) fun _ : Fin n => 1) = CuspedSurfaceGroupWeights.rel a b ξ := fun a b ξ => by
    simp [CuspedSurfaceGroupWeights.rel, List.ofFn_succ]
  have cs : ∀ {P : Type} [Group P] (s : Q →* P) c, s (q (x c)) = (Fin.cons (s (q (x 0))) fun _ : Fin n => 1 : Fin (n + 1) → P) c := fun s c => by
    induction c using Fin.cases with
    | zero => rfl
    | succ c => rw [h0 _ (Fin.succ_ne_zero c), map_one]; rfl
  refine ⟨⟨le_rfl, by omega, ?_, fun P _ _ hP a' b' ξ hr => ?_⟩, h0⟩
  · have := congrArg q hM.2.2.1
    rw [as_rel_map, map_one, show (fun c => q (x c)) = _ from funext (cs (.id Q))] at this
    exact (rl _ _ _).symm.trans this
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, hu⟩ := hM.2.2.2 P hP a' b' _ ((rl a' b' ξ).trans hr)
  obtain ⟨s, k1, k2, k3⟩ := finite_pGroup_hom_descends_of_kills_inertia hπ hρ.1 hρ.2.1 hq hP t h1 fun W O' δ hW hδ => by
    by_cases hS : W ∈ S
    · obtain ⟨c, rfl⟩ := (hL.2 W).1 hS
      obtain ⟨O, hO, h⟩ := hI c
      obtain ⟨γ, hγ⟩ := exists_galois_conj_valuationSubring_of_comap_eq hO hδ.1
      have m : ρ (γ⁻¹ * δ * γ) ∈ Cyc (x c) := (h _).1 ⟨_, ⟨hO, fun z => by
        rw [hγ, hδ.2, hγ]
        exact iff_of_eq (congrArg _ (γ.apply_symm_apply _).symm)⟩, rfl⟩
      have m2 : ρ (γ⁻¹ * δ * γ) ∈ t.ker := Subgroup.topologicalClosure_minimal _ (by
        rw [Subgroup.zpowers_le, MonoidHom.mem_ker, h4]
        induction c using Fin.cases with
        | zero => exact absurd (Finset.mem_singleton_self _) hW
        | succ c => rfl) (h1.isClosed_fiber 1) m
      have := t.normal_ker.conj_mem _ m2 (ρ γ)
      rw [← map_inv, ← map_mul, ← map_mul] at this
      simpa [mul_assoc] using this
    · rw [(hρ.2.2 δ).2 fun N _ _ _ hN => hN W O' δ hS hδ, map_one]
  refine ⟨s, ⟨k1, fun i => (k2 _).trans (h2 i), fun i => (k2 _).trans (h3 i), fun c => ?_⟩, fun s' ⟨l1, l2, l3, l4⟩ => k3 _ (hu _ ⟨l1.comp_continuous cq, l2, l3, fun c => ?_⟩)⟩
  · rw [Subsingleton.elim c 0]
    exact (k2 _).trans (h4 0)
  · rw [← l4 0]
    exact cs s' c
variable [IsAlgClosed k] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [IsScalarTower k (RatFunc k) M]
theorem exists_markSys_generating_inertia (ι : k →+* Qb p) (hπ : Grp p S π) {n : ℕ} {V : Fin (n + 1) → Place k M} (hL : CurveGroupType.Lists V S) (hg : 1 ≤ FunctionFieldAdelesRiemannRoch.gen k M) :
    ∃ (a b : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → Q) (x : _), MarkSys p a b x ∧ CurveGroupType.GeneratesInertiaImages V π x := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hk⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  obtain ⟨α, β, x, -, hE, hI, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E _ V S ρ (CurveFundamentalGroupGenerators.padicAlgClCardContinuum_holds p ▸ Cardinal.mk_le_of_injective ι.injective) hL ⟨hc, hs, hk⟩
  obtain ⟨q, hq, hqπ⟩ := as_lift ρ π hc hs hπ.1 fun γ h => (hπ.2.2 γ).2 fun N h1 h2 _ h4 => (hk γ).1 h N h1 h2 h4
  refine ⟨q ∘ α, q ∘ β, q ∘ x, ⟨by omega, by omega, ?_, fun P _ _ hP a b ξ hr => ?_⟩, fun c => (hI c).imp fun O h => ⟨h.1, inertia_image_iff_mem_cyc_map hq hqπ h.2⟩⟩
  · exact (as_rel_map q α β x).symm.trans (by rw [hE.1, map_one])
  obtain ⟨t, ⟨h1, h2, h3, h4⟩, hu⟩ := hE.2 P a b ξ hr
  obtain ⟨s, k1, k2, k3⟩ := finite_pGroup_hom_descends_of_kills_inertia hπ hc hs hqπ hP t h1 fun V O δ hV hδ => by rw [(hk δ).2 fun N _ _ h4 => h4 V O δ hV hδ, map_one]
  exact ⟨s, ⟨k1, fun i => (k2 _).trans (h2 i), fun i => (k2 _).trans (h3 i), fun i => (k2 _).trans (h4 i)⟩,
    fun s' ⟨l1, l2, l3, l4⟩ => k3 _ (hu _ ⟨l1.comp_continuous hq, l2, l3, l4⟩)⟩
end
theorem multiplyPuncturedCurveTower_of_doubleExists (db : DoubleExists) : MultiplyPuncturedCurveTower := by
  rintro p _ k L _ _ _ _ _ g V₀ hp ⟨ι₀⟩ hg ⟨_, _, _, rfl⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨-, ⟨R, _, _, _, _, _, _, π, hπ⟩, h3⟩ := curveGroupExists_holds p k L (AlgebraicClosure L) {V₀}
  obtain ⟨T', ι', μ', e1, e2, e3, e4⟩ := exists_tower_isRamifiedOnlyAtMarks hπ
  have one : ∀ W, W ∈ ({V₀} : Finset _) ↔ ∃ _ : Fin (0 + 1), V₀ = W := fun W => by simp [eq_comm]
  refine ⟨R, _, _, ‹_›, ‹_›, ‹_›, ‹_›, T', μ', (h3 R π hπ).1, ?_, fun n V hV h0 => ?_⟩
  · obtain ⟨a, b, x, hM, hI⟩ := exists_markSys_generating_inertia (V := fun _ => V₀) ι₀ hπ ⟨Function.injective_of_subsingleton (α := Fin 1) _, one⟩ hg
    choose O hO using hI
    obtain ⟨P, -, -, h⟩ := e4 _ _ O x one hO
    exact h fun c => ((CuspedSurfaceGroupWeights.cuspDifferenceLowersWeight_holds₂ p hp R _ _ a b x (h3 R π hπ).1 hM).1 c).1
  subst h0
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, ρ, hρ⟩, h4⟩ := curveGroupExists_holds p k L (AlgebraicClosure L) (Finset.univ.image V)
  have hL : CurveGroupType.Lists V (Finset.univ.image V) := ⟨hV, fun W => by simp⟩
  have pro := (h4 Q ρ hρ).1
  obtain ⟨a, b, x, hM, hI⟩ := exists_markSys_generating_inertia ι₀ hρ hL hg
  have ke : ∀ γ, ρ γ = 1 → π γ = 1 := fun γ h => (hπ.2.2 γ).2 fun N h1 h2 h3 h4 => (hρ.2.2 γ).1 h N h1 h2 h3 fun W O δ hW =>
    h4 W O δ fun e => hW ((hL.2 W).2 ⟨0, (Finset.mem_singleton.1 e).symm⟩)
  obtain ⟨q, cq, hq⟩ := as_lift ρ π hρ.1 hρ.2.1 hπ.1 ke
  obtain ⟨c1, c2⟩ := markSys_fill_in_all_but_first hg hρ hπ cq hq hL hM hI
  obtain ⟨T, ι, μ, f1, f2, f3, f4⟩ := exists_tower_isRamifiedOnlyAtMarks hρ
  choose O hO using hI
  obtain ⟨P, p1, p2, p3⟩ := f4 _ _ O x hL.2 hO
  obtain ⟨P', r1, r2, -⟩ := e4 _ _ (fun _ => O 0) ![q (x 0)] one fun c => by
    rw [Subsingleton.elim (α := Fin 1) c 0]
    exact ⟨(hO 0).1, inertia_image_iff_mem_cyc_map cq hq (hO 0).2⟩
  have ij : Function.Injective ι := ι.toRingHom.injective
  obtain ⟨i, hi⟩ : ∃ i : T'.KK →ₐ[k] T.KK, ∀ z, ι (i z) = ι' z := ⟨(AlgEquiv.ofInjective ι ij).symm.toAlgHom.comp (ι'.codRestrict ι.range fun z =>
    (f2 _).2 fun γ h => (e2 _).1 ⟨z, rfl⟩ γ (ke γ h)), fun z => congrArg Subtype.val ((AlgEquiv.ofInjective ι ij).apply_symm_apply _)⟩
  have im : ∀ z, i (μ' z) = μ z := fun z => ij (by rw [hi, e3, f3])
  have : ∀ c, ∃ u : Multiplicative ℤ_[p] →* Q, Continuous u ∧ u (.ofAdd 1) = x c := fun c => by
    obtain ⟨-, u, hu, h1, -⟩ := MarkedGraphOfGroups.exists_padicPower pro (x c) 0
    exact ⟨u, hu, h1⟩
  choose u hu using this
  obtain ⟨Y, j, j', r, t, o, d1, d2⟩ := db p Q _ n a b x hp pro hM
  refine ⟨⟨Q, _, n, a, b, x, u, Y, j, j', r, t, o, pro, hM, hu, d1, d2⟩, rfl, T, P, q, i, P' 0, rfl, p3 fun c => ((CuspedSurfaceGroupWeights.cuspDifferenceLowersWeight_holds₂ p hp Q _ _ a b x pro hM).1 c).1, p1, cq, c1, c2,
    ?_, fun d z => ?_, ?_, fun z => ?_, fun z => by rw [r2, p2, hi], fun c z => ?_⟩
  · rw [show ![P' 0] = P' from funext fun c => by rw [Subsingleton.elim (α := Fin 1) c 0]; rfl]
    exact r1
  · obtain ⟨γ, rfl⟩ := hρ.2.1 d
    exact ij (by rw [hi, hq, e1, f1, hi])
  · refine IntermediateField.ext fun z => ⟨fun ⟨y, hy, e⟩ => ?_, fun hz => ?_⟩
    · obtain ⟨w, hw⟩ := μ'.surjective ⟨y, hy⟩
      have := im w
      rw [hw] at this
      exact (show (μ w).1 = z from this.symm.trans e) ▸ (μ w).2
    · obtain ⟨w, hw⟩ := μ.surjective ⟨z, hz⟩
      exact ⟨μ' w, (μ' w).2, (im w).trans (congrArg Subtype.val hw)⟩
  · refine Iff.trans ⟨fun ⟨y, e⟩ => ⟨y, (hi y).symm.trans (congrArg ι e)⟩, fun ⟨y, e⟩ => ⟨y, ij ((hi y).trans e)⟩⟩ ((e2 (ι z)).trans ⟨fun h d hd => ?_, fun h γ hγ => ?_⟩)
    · obtain ⟨γ, rfl⟩ := hρ.2.1 d
      exact ij ((f1 γ z).trans (h γ ((hq γ).symm.trans hd)))
    · rw [← f1, h (ρ γ) ((hq γ).trans hγ)]
  · show i (μ' z) ∈ (P c).1 ↔ _
    rw [p2, hi, e3]
    exact SetLike.ext_iff.1 (hO c).1 z
end ProPGrothendieck.MarkedSurfaceGroups
