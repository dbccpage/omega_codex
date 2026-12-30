import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part10

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open Filter Topology Function Module Polynomial ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
section
variable {k V W : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
theorem trace_aeval_eq_rootMultiplicity (A : End k V) {α m} {u w : k[X]} (h : A.charpoly ∣ (X - C α) ^ (m + 1) * w) (e : u * (X - C α) ^ (m + 1) + w = 1) : (aeval A w).trace k V = A.charpoly.rootMultiplicity α := by
  have z : (A - α • 1) ^ (m + 1) * aeval A w = 0 := by simpa [Algebra.algebraMap_eq_smul_one] using aeval_eq_zero_of_dvd_aeval_eq_zero h A.aeval_self_charpoly
  rw [← LinearMap.finrank_maxGenEigenspace_eq]
  refine LinearMap.IsProj.trace ⟨fun v => (End.mem_maxGenEigenspace ..).2 ⟨m + 1, LinearMap.congr_fun z v⟩, fun v o => ?_⟩
  obtain ⟨n, o⟩ := (End.mem_maxGenEigenspace ..).1 o
  have i : IsIdempotentElem (aeval A (u * (X - C α) ^ (m + 1))) := by simpa [IsIdempotentElem, mul_add, mul_assoc, z, Algebra.algebraMap_eq_smul_one] using congrArg (aeval A) (show u * (X - C α) ^ (m + 1) * _ = _ * 1 from congrArg _ e)
  rw [eq_sub_of_add_eq' e, map_sub, ← i.pow_succ_eq n, ← map_pow, show (u * (X - C α) ^ (m + 1)) ^ (n + 1) = u ^ (n + 1) * (X - C α) ^ (m * (n + 1) + 1) * (X - C α) ^ n by rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring, map_mul]
  simp [Algebra.algebraMap_eq_smul_one, o]
omit [FiniteDimensional k V] in
theorem eigenvalue_eq_one_of_forall_fixed {β} {A : End k V} (h : ∀ v, A v = v) (o : A.HasEigenvalue β) : β = 1 := o.exists_hasEigenvector.elim fun v o => smul_left_injective _ o.2 (o.apply_eq_smul.symm.trans ((h v).trans (one_smul ..).symm))
theorem charpoly_eq_of_trace_pow_eq [CharZero k] [IsAlgClosed k] (A : End k V) (B : End k W) (h : ∀ n, (A ^ n).trace k V = (B ^ n).trace k W) : A.charpoly = B.charpoly := by
  classical
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic, (IsAlgClosed.splits _).eq_prod_roots_of_monic B.charpoly_monic, show A.charpoly.roots = B.charpoly.roots from Multiset.ext' fun α => ?_]
  obtain ⟨g, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (A.charpoly_monic.mul B.charpoly_monic).ne_zero α
  obtain ⟨u, w, c⟩ := ((irreducible_X_sub_C α).coprime_iff_not_dvd.2 n).pow_left (m := rootMultiplicity α (A.charpoly * B.charpoly) + 1)
  have d := (dvd_of_eq e).trans (mul_dvd_mul (pow_dvd_pow _ (Nat.le_succ _)) (dvd_mul_left g w))
  rw [count_roots, count_roots, ← Nat.cast_inj (R := k), ← trace_aeval_eq_rootMultiplicity A ((dvd_mul_right ..).trans d) c, ← trace_aeval_eq_rootMultiplicity B ((dvd_mul_left ..).trans d) c]
  simp only [aeval_eq_sum_range, map_sum, map_smul, h]
theorem eigenvalue_finrank_det_of_trace_eq [CharZero k] [IsAlgClosed k] {Γ : Type} [Group Γ] (θ : Γ →* End k V) {ρ : Γ → End k W} (h : (∀ l, ρ 1 l = l) ∧ ∀ e' e l, ρ (e' * e) l = ρ e' (ρ e l)) (t : ∀ e, (θ e).trace k V = (ρ e).trace k W) (e) :
    (∀ α, (θ e).HasEigenvalue α → (ρ e).HasEigenvalue α) ∧ finrank k V = finrank k W ∧ (θ e).det = (ρ e).det := by
  have cp := charpoly_eq_of_trace_pow_eq (θ e) (ρ e) fun n => by rw [← map_pow, t]; exact congrArg _ (map_pow (⟨⟨ρ, LinearMap.ext h.1⟩, fun _ _ => LinearMap.ext (h.2 _ _)⟩ : Γ →* End k W) e n)
  have d := (θ e).charpoly_natDegree.symm.trans ((congrArg _ cp).trans (ρ e).charpoly_natDegree)
  exact ⟨by simp [End.hasEigenvalue_iff_isRoot_charpoly, cp], d, by rw [LinearMap.det_eq_sign_charpoly_coeff, LinearMap.det_eq_sign_charpoly_coeff, d, cp]⟩
end
variable {p : ℕ} [Fact p.Prime] {κ F Γ : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] [IsAlgClosed F] [Group Γ] {r : ℕ} {C : Fin r → IntermediateField κ F}
set_option maxHeartbeats 800000 in
theorem curve_class_action_one_mul {ϖ : Γ → κ → κ} {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut F} {ρ : Γ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)} (h : ∀ i, ∀ z ∈ C i, ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) (sy : ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (ϖ e) (σ e) (a e) (ρ e)) : 
    (∀ l, ρ 1 l = l) ∧ ∀ e' e l, ρ (e' * e) l = ρ e' (ρ e l) := by
  refine ⟨fun l => funext fun i => Subtype.ext (funext fun v => ?_), fun e' e l => funext ((σ e').surjective.forall.2 ((σ e).surjective.forall.2 fun i => Subtype.ext (funext fun v => ?_)))⟩
  · have y := sy 1
    rw [map_one σ] at y
    let t : Ge (C i) := ⟨.ofRingEquiv (f := (a 1 i).symm) fun z => (a 1 i).symm_apply_eq.2 (by simpa using h i z z.2 1 1), algEquiv_mem_geometric_group _⟩
    exact ((y i).2.2 l (t * v * t⁻¹) v fun z => ((a 1 i).apply_symm_apply _).symm).trans (conj_invariant_of_hasTopPowerWeightCofinally (mem_hasTopPowerWeightCofinally_of_mem_span (l i).2) ..)
  have y := sy (e' * e)
  rw [map_mul σ] at y
  obtain ⟨u', w'⟩ := exists_intertwining_geometric_element (sy e') (σ e i) v
  obtain ⟨u, w⟩ := exists_intertwining_geometric_element (sy e) i u'
  let t : Ge (C i) := ⟨.ofRingEquiv (f := ((a e i).trans (a e' (σ e i))).trans (a (e' * e) i).symm) fun z => (a (e' * e) i).symm_apply_eq.2 (h i z z.2 e e').symm, algEquiv_mem_geometric_group _⟩
  have ht z : a (e' * e) i (t.1 z) = a e' (σ e i) (a e i z) := (a _ i).apply_symm_apply _
  exact ((y i).2.2 l (t * u * t⁻¹) v (t.1.surjective.forall.2 fun z => by simp [ht, ← w]; exact w' _)).trans ((conj_invariant_of_hasTopPowerWeightCofinally (mem_hasTopPowerWeightCofinally_of_mem_span (l i).2) ..).trans (((sy e' _).2.2 _ u' v w').trans ((sy e i).2.2 l u u' w)).symm)
theorem finite_curve_classes [CharZero κ] [Algebra.IsAlgebraic ℚ κ] (h : ∀ i, Cv (C i) ∅) : Module.Finite ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C) :=
  have : ∀ i, Module.Finite ℂ_[p] (Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) := fun i => by
    obtain ⟨_, z, -, -, b2⟩ := AbsoluteGenusZero.completeCurveMapsFreeValues_holds p κ F (C i) ⟨(IsAlgClosed.lift : κ →ₐ[ℚ] PadicAlgCl p).toRingHom⟩ (h i)
    exact .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] z ∘ₗ Submodule.subtype _) fun u v e => Subtype.ext (b2.injOn (mem_hasTopPowerWeightCofinally_of_mem_span u.2) (mem_hasTopPowerWeightCofinally_of_mem_span v.2) e)
  inferInstance
set_option maxHeartbeats 800000 in
theorem layerActionLemma1_holds : LayerActionLemma1 := by
  intro p _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π _ x fg h O
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, a, ρ, cf, of, m1, m2⟩ := h O
  have := IsAlgClosure.isAlgClosed K (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap K κ).injective
  have : Algebra.IsAlgebraic ℚ κ := .trans ℚ K κ
  obtain ⟨N, D, _, H, ϖ, η, h1, -, h3, -, h5⟩ := k_dat (p := p) x O
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective (h3.trans (m_hc O))
  obtain ⟨θ, ac⟩ : ∃ θ : Δ →* End ℂ_[p] (additiveMapsSubmodule p (∅ : Set O)), ∀ e, IsLayerAction j (f e) (θ e) := ⟨η.comp ((QuotientGroup.mk' D).comp (f.codRestrict N fun e => (h1 _).2 (m2 e).2.1)), fun e => ⟨rfl, h5 ⟨_, (h1 _).2 (m2 e).2.1⟩⟩⟩
  have := fd_fin fg O
  have := finite_curve_classes (p := p) fun i => (m1 i).1
  have cp := eigenvalue_finrank_det_of_trace_eq (W := AbsoluteGenusZero.CurveHomProduct p C) θ (ρ := ρ) (curve_class_action_one_mul (fun i z m => ((m1 i).2 z m).2) fun e => (m2 e).1) fun e => (m2 e).2.2 _ _ (ac e)
  have bk e (y : O) : ∃ z : O, j y = f e * j z * (f e)⁻¹ := ((m2 e⁻¹).2.1 y).imp fun z w => by rw [w, map_inv]; group
  refine ⟨Δ, F, _, _, ‹_›, _, _, ‹_›, f, r, C, σ, a, ρ, cf, of, m1, fun e => ⟨(m2 e).1, (m2 e).2.1, fun α ⟨l, m, n, w⟩ => ?_, fun H η ⟨u, v⟩ => ?_⟩⟩
  · exact (cp e).1 α <| End.hasEigenvalue_of_hasEigenvector (x := ⟨l, m⟩) ⟨End.mem_eigenspace_iff.2 (Subtype.ext (funext fun y => (bk e y).elim fun z o => ((ac e).2 _ z y o).trans (w z y o))), mt Subtype.ext_iff.1 n⟩
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective u
  obtain rfl : η = θ e := LinearMap.ext fun l => Subtype.ext (funext fun y => (bk e y).elim fun z o => (v l z y o).trans ((ac e).2 l z y o).symm)
  exact (cp e).2
theorem layerActionLemma2_of (p2 : P2) (ua : CurveUnramifiedAlmostEverywhere) : LayerActionLemma2 := by
  intro q _ K κ P E _ _ _ _ _ _ _ _ _ _ _ j π q2 x fg m
  classical
  have := IsAlgClosure.isAlgClosed K (K := κ)
  refine forall_and.1 fun O => ?_
  obtain ⟨Δ, F, _, _, _, _, _, _, f, r, C, σ, α, ρ, cf, of, h1, h2⟩ := m O
  refine ⟨fun T U u => ?_, ?_⟩
  · obtain _ | r := r
    · have := fd_fin fg O
      have := fd_ne fg O
      exact (finrank_pos.ne' (((h2 1).2.2.2 (additiveMapsSubmodule q ∅) 1 ⟨rfl, fun l y z w => congrArg l.1 (Subtype.ext (x.2.1 (by simpa using w)))⟩).1.trans finrank_zero_of_subsingleton)).elim
    exact (p2 q K κ F Δ r C (π.comp f) σ α ρ (x.2.2.1.comp cf) (m_op x of) h1 (fun e => (h2 e).1) T _ (cf.tendsto' 1 1 f.map_one u)).imp fun c H A v m => (H A v m).imp fun g => .imp fun n H =>
      ⟨H.1, H.2.1, H.2.2.1, fun τ m => (H.2.2.2 τ m).elim fun e o => ⟨f e, o.1, o.2.1, fun β w => o.2.2 β ((h2 e).2.2.1 β w)⟩⟩
  choose t c hu using fun i => ua q K κ F (C i) q2 (h1 i).1
  have o : ∀ i, ∀ z ∈ C i, ∀ᶠ e in 𝓝 1, σ e i = i ∧ α e i z = z := fun i z m => ((h1 i).2 z m).1.mem_nhds ⟨by simp, by simpa [eq_comm] using ((h1 i).2 z m).2 1 1⟩
  have ev : ∀ᶠ e in 𝓝 (1 : Δ), ∀ i, σ e i = i ∧ ∀ z ∈ t i, α e i z = z :=
    eventually_all.2 fun i => ((o i 0 (zero_mem _)).and ((t i).eventually_all.2 fun z _ => o i z z.2)).mono fun e h => ⟨h.1.1, fun z m => (h.2 z m).2⟩
  refine ⟨Finset.univ.biUnion c, mem_of_superset (f.map_one ▸ (isOpenMap_of_isOpen_range₄ cf of).image_mem_nhds ev) ?_⟩
  rintro _ ⟨n, hn, rfl⟩ A hc hi β w
  have r1 : ∀ v, ρ n v = v := fun v => funext fun i => Subtype.ext (funext fun w => by
    have sy := (h2 n).1 i
    rw [(hn i).1] at sy
    let u : Ge (C i) := ⟨.ofRingEquiv (f := ((α n i).trans w.1.toRingEquiv).trans (α n i).symm) fun z => (α n i).symm_apply_eq.2 (w.1.commutes ⟨_, (sy.2.1 _).2 z.2⟩), algEquiv_mem_geometric_group _⟩
    have f' : ∀ z, w.1 (α n i z) = α n i (u.1 z) := fun z => ((α n i).apply_symm_apply _).symm
    exact (sy.2.2 v u w f').trans (hu i A (α n i) _ (fun _ h => hc (by simpa using ⟨i, h⟩)) hi sy.1 (fun z h => (hn i).2 z h) _ (mem_hasTopPowerWeightCofinally_of_mem_span (v i).2) u w f').symm)
  exact eigenvalue_eq_one_of_forall_fixed r1 ((h2 n).2.2.1 β w)
end ProPGrothendieck.MonodromyTensorLemmas.E
