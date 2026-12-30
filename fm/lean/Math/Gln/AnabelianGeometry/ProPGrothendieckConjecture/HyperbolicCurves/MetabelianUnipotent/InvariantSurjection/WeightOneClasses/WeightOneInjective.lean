import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.FinitePlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.GenericForms.PullbackUpToFactor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Forms.Eigenvectors

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A : Cu X Q} {A₀ : Cu X P} {ψ : P →* Q} {τ : X.Au}
theorem weight_sub₂ {k : ℕ} {a b : Q → ℂ_[p]} (h : A.HasWeight₂ ⊤ k a) (h' : A.HasWeight₂ ⊤ k b) : A.HasWeight₂ ⊤ k (a - b) :=
  ⟨by simpa [neg_add_eq_sub] using d1_lin (-1) h'.1 h.1, nearOne_mono (nearOne_and h.2 h'.2) fun s o κ g u m => by
    rw [Pi.sub_apply, Pi.sub_apply, o.1 κ g u m, o.2 κ g u m, ← mul_sub]
    exact congrArg _ (map_sub (galoisExtendCompletion _) _ _).symm⟩
theorem hom_apply_one_eq_zero {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : l 1 = 0 := by simpa using (z.2.2.2 1 trivial 1 trivial).2
theorem z5f_ex : keepsWeightOneWithNearCocycle A₀ A 1 1 := ⟨continuous_const, fun l w => by
  rw [show l ∘ ⇑(1 : P →* Q) = 0 from funext fun _ => hom_apply_one_eq_zero w.1]
  exact ⟨⟨continuousOn_const, continuousOn_const, rfl, by simp⟩, ∅, Set.finite_empty, fun s _ κ _ a _ => by rw [Pi.zero_apply, Pi.zero_apply, padicAbsGalois_smul_def, map_zero, mul_zero]⟩, ∅, Set.finite_empty, by simp⟩
theorem eventually_mul_conj_inv_mem (c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) : HoldsNearIdentity₃ X fun s => s * (τ⁻¹ * s * τ)⁻¹ ∈ A.J := by
  obtain ⟨S, f, k⟩ := gm_mem_of_rc A.mp.rc
  exact ⟨S ∪ τ '' S, f.union (f.image _), fun s m => k _ (mem_fixing_union_iff₂.2 ⟨mul_mem (mem_fixing_union_iff₂.1 m).1 (inv_mem (f3_conj (mem_fixing_union_iff₂.1 m).2)), res_eq_one_iff_fixes_Cs.1 (by simp [res_eq_one_iff_fixes_Cs.2 c])⟩)⟩
theorem isClassImageUpToCocycle_of_conjugate (c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (h : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₀.π s)) {z : A₀.P} {z' W : A.P} (e : τ • W.1 = z.1) (j : A.AreConjugatePlaces₂ ⊤ z' W) :
    isClassImageUpToCocycle A₀ A ψ (fun s => A.π (s * (τ⁻¹ * s * τ)⁻¹)) z z' := by
  obtain ⟨γ, ⟨m, -⟩, j⟩ := j
  refine ⟨A.π γ⁻¹, nearOne_mono (eventually_mul_conj_inv_mem (A := A) c) fun s o g a g' a' κ b b' k => ?_⟩
  obtain ⟨k1, -, k2⟩ := k.2 _ (inv_mem m)
  rw [← k2, ← (h g a).2, ← A.mp.mul _ k1 _ o, ← A.mp.mul _ (mul_mem k1 o) _ (h g a).1, ← A.mp.mul _ a' _ (inv_mem m)]
  refine k2_pi A (V := W) (mul_mem a' (inv_mem m)) (mul_mem (mul_mem k1 o) (h g a).1) ?_
  rw [show s * γ⁻¹ * s⁻¹ * (s * (τ⁻¹ * s * τ)⁻¹) * (τ⁻¹ * g * τ) = s * γ⁻¹ * τ⁻¹ * s⁻¹ * g * τ by group]
  simp only [mul_smul, e, ← b, inv_smul_smul]
  rw [← e, ← j]
  simp [b']
variable (hp : p ≠ 2) [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (tg : A.IsProPGroupOfCurve₂)
include hp tg
theorem weight_one_class_eq_zero_of_form {c} (w : A.HasWeight₂ ⊤ 1 c) (z : A.bz 1 c = 0) : c = 0 := by
  obtain ⟨m, n, e, l, G, li, lw, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨b, hb⟩ := exists_eq_sum_mul_of_wv hp ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1 (fun i => (he i).1) (fun i => (hl i).1) un w
  have s := (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ (fun i => (hl i).1.1) b).2
  rw [show ∑ i, b i • l i = c from funext fun u => by simpa using (hb u trivial).symm, z] at s
  have := coefficient_eq_zero_of_values_sum_eq_zero hp A li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) b fun V => by simpa [(hl _).2] using (congrFun s V).symm
  exact funext fun u => by simp [hb u trivial, this]
theorem conjugate_of_isParallelPair_nonhyperelliptic (nh : A.NonhyperellipticSeparation) {u} {z : A₀.P} {V W : A.P} (a : IsParallelPair A₀ A u z V) (b : IsParallelPair A₀ A u z W) : A.AreConjugatePlaces₂ ⊤ V W := nh _ _ fun G g o => by
  obtain ⟨c, zc, hc⟩ := (cocycle_forms_eq_eigenforms hp tg ⊤ (ζ := 1) (d1_zero _) (M := 0) (by simp) (η := 1) (by simp)).2.1 G (fun s m => by simpa using g.1 s m) g.2
  have := (b c zc).1 ((a c zc).2 ((hc V).trans (by simp [o])))
  simpa using (hc W).symm.trans this
theorem weight_comp_of_curve_map [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (t0 : A₀.IsProPGroupOfCurve₂) (c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃) (cψ : Continuous ψ)
    (h : ∀ s ∈ A₀.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₀.π s)) {k : ℕ} (l : Q → ℂ_[p]) (w : A.HasWeight₂ ⊤ k l) : A₀.HasWeight₂ ⊤ k (l ∘ ψ) := by
  refine ⟨⟨continuousOn_const, w.1.2.1.comp cψ.continuousOn fun _ _ => trivial, rfl, fun a _ b _ => by simp [trivial_cocycle_map_mul w.1]⟩,
    nearOne_mono (eventually_near_one_conj (nearOne_and w.2 ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1) τ⁻¹) fun s ⟨a, κ, b, _⟩ μ d u _ => ?_⟩
  obtain ⟨g, m, rfl⟩ := (galoisActionAndLayers_holds p X hp _ A₀ t0).1 u
  have := a κ b (ψ (A₀.π g)) trivial
  rw [show X.χ _ = X.χ s by simp, show X.res _ = X.res s by simp [res_eq_one_iff_fixes_Cs.2 c]] at this
  refine Eq.trans (congrArg l ?_) this
  rw [← (d.2 g m).2.2, ← (h g m).2, ← (b.2 _ (h g m).1).2.2, ← (h _ (d.2 g m).1).2]
  congr 1; group
end
theorem z5f_of (zb : Z5B) (zm : Z5M) (zc : Z5C) (zt : Z5T) (zl : Z5L) : Z5 := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 inj P _ _ _ _ _ _ A₀ y u t0 fr₀ uq mt
  obtain ⟨gA, -, n, l, g, G, -, ⟨-, -, hl, dc⟩, -, -, hu, -⟩ := zb p X hp Q A _ r x r1 fr rfl tg r5 inj P A₀ y u t0 fr₀ uq
  replace zl := zl p X hp Q A _ r x r1 fr rfl tg r5 inj P
  obtain ⟨θ, τ, hθ, hJ, ev⟩ := zm p X hp Q A _ r x r1 fr rfl tg r5 inj P A₀ y u t0 fr₀ uq (frequently_iff.2 fun {T} hT => by
    obtain ⟨z, z', k⟩ := zl A₀ y u t0 fr₀ uq mt P A₀ (MonoidHom.id P) 1 1 t0 ⟨rfl, rfl, rfl, rfl⟩ (fun _ w => w) z5f_ex T hT
    exact (k 0 1 (by decide)).2.2.1.elim (fun a => ⟨_, (k 0 1 (by decide)).2.1, _, a⟩) fun a => ⟨_, (k 1 0 (by decide)).2.1, _, a⟩)
  have c : τ ∈ X.PointwiseFixingSubgroup X.ConstantField₃ := mem_Fx_iff_forall_apply_eq.2 fun _ ⟨a, e⟩ => e ▸ (hθ _).trans (θ.commutes a)
  obtain ⟨B, h, f, R, _, _, _, _, _, _, A₂, φ, ψ, t2, cm, cφ, cψ, hψ⟩ := zc p X hp Q A _ r x r1 fr rfl tg r5 inj P A₀ y u t0 fr₀ uq τ c hJ
  have eJ : A₀.J = A₂.J := cm.2.2.1
  have eπ : A₀.π = φ ∘ A₂.π := cm.2.2.2
  have hτ : ∀ s ∈ A₂.J, τ⁻¹ * s * τ ∈ A.J ∧ A.π (τ⁻¹ * s * τ) = ψ (A₂.π s) := fun s m => ⟨hJ s (eJ ▸ m), hψ s (eJ ▸ m)⟩
  have wφ := weight_comp_of_curve_map hp t0 t2 (one_mem _) cφ (k := 1) fun s m => by simpa [eπ, eJ] using m
  have wψ := weight_comp_of_curve_map hp tg t2 c cψ hτ (k := 1)
  obtain ⟨z, z', k⟩ := zl (A₀.enlargeMarkedValues B h f) y u t0 fr₀ uq (zt p X hp Q A _ r x r1 fr rfl tg r5 inj P A₀ y u t0 fr₀ uq mt B h f) R A₂ φ ψ
    (fun s => A.π (s * (τ⁻¹ * s * τ)⁻¹)) t2 cm wφ ⟨cψ, wψ, (eventually_mul_conj_inv_mem (A := A) c).imp fun S o => ⟨o.1, fun s a t b κ k => by
      rw [← (k.2 _ (o.2 t b)).2.2, ← A.mp.mul _ (k.2 _ (o.2 t b)).1 _ (o.2 s a)]
      congr 1; group⟩⟩ {z | ∃ W : A.P, τ • W.1 = z.1 ∧ IsParallelPair (A₀.enlargeMarkedValues B h f) A u z W}
    (eventually_comap.2 ((eventually_comap.1 ev).mono fun a o z e => o ⟨z, PP_mono (Set.compl_subset_compl.2 h) z.2⟩ e))
  have b0 : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → A₂.bz 1 (u c ∘ φ - c ∘ ψ) = 0 := fun l₀ z₀ => by_contra fun nz => by
    have q : ∀ i j, i ≠ j → IsParallelPair (A₀.enlargeMarkedValues B h f) A u (z j) (z' i) := fun i j n => by
      obtain ⟨-, ⟨W, e, w⟩, a | a, b⟩ := k i j n
      · exact b ⟨l₀, z₀, nz⟩ ⟨(z i).1, by rw [← cm.1, ← cm.2.1]; exact (z i).2⟩ rfl (isClassImageUpToCocycle_of_conjugate c hτ e (conjugate_of_isParallelPair_nonhyperelliptic hp tg gA.2.2.1 a w))
      · exact a
    exact (k 0 1 (by decide)).1 (conjugate_of_isParallelPair_nonhyperelliptic hp tg gA.2.2.1 (q 0 2 (by decide)) (q 1 2 (by decide)))
  have E : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∀ s ∈ A₀.J, u c (A₀.π s) = c (A.π (τ⁻¹ * s * τ)) := fun c o s m => by
    obtain ⟨b, rfl⟩ := dc c o
    rw [hψ s m, eπ, ← sub_eq_zero]
    exact (cocycle_sum_smul_and_map_eq_zero (Φ := fun c => u c (φ (A₂.π s)) - c (ψ (A₂.π s))) (fun a c c' z z' => by simp [(uq.1 _ z).2.2 a _ z']; ring) _ _ fun i =>
      ⟨(hl i).1.1, congrFun (weight_one_class_eq_zero_of_form hp t2 (weight_sub₂ (wφ _ (hu i).1) (wψ _ (hl i).1)) (b0 _ (hl i).1.1)) _⟩).2
  obtain ⟨ρ, A₁, -, cn, hρ⟩ := exists_groupMap_of_curve_map fr.2.1 t0 hJ fun V v s m e o => gA.2.2.2.2 _ (Pl_smul_valuationSubring v τ⁻¹) _ (hJ s m) (by rw [mul_smul, smul_inv_smul, mul_smul, e]) fun c w => by
    rw [← E c w s m, o, hom_apply_one_eq_zero (uq.1 c w).1]
  refine ⟨ρ, A₁, θ, cn, fun s o => ⟨_, hJ s (cn.2.2.1 ▸ o), fun a => by rw [← hθ, ← hθ]; exact (τ.apply_symm_apply _).symm, by rw [cn.2.2.2]; exact (hρ s (cn.2.2.1 ▸ o)).symm⟩,
    fun c w => funext fun q => ?_⟩
  obtain ⟨s, m, rfl⟩ := (galoisActionAndLayers_holds p X hp _ A₀ t0).1 q
  rw [E c w s m, ← hρ s m]; rfl
end ProPGrothendieck.HyperbolicCurves
