import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.Germ
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {r : ℕ} {C : Fin r → IntermediateField (Qb p) F}
theorem exists_forward_conj_of_symmetry {g σ s} {ρ : End ℂ_[p] (CurveHomProduct p C)} (h : IsCurvePermutingAction C g σ s ρ) (i) (u : Ge (C i)) : ∃ v : Ge (C (σ i)), ∀ z, v.1 (s i z) = s i (u.1 z) := by
  obtain ⟨v, e⟩ := exists_conj_of_mapsTo (C := C (σ i)) (s i)⁻¹ (fun z m => ((h i).2.1 _).1 (by rwa [show s i ((s i)⁻¹ z) = z from (s i).apply_symm_apply z])) u
  refine ⟨v, fun z => ?_⟩
  have := e (s i z)
  rw [show (s i)⁻¹ (s i z) = z from (s i).symm_apply_apply z] at this
  rw [this]
  exact ((s i).apply_symm_apply _).symm
theorem j2_inj {g σ s} {ρ : End ℂ_[p] (CurveHomProduct p C)} (h : IsCurvePermutingAction C g σ s ρ) : Function.Injective ρ := fun l l' e => funext fun i => Subtype.ext (funext fun u => by
  obtain ⟨v, o⟩ := exists_forward_conj_of_symmetry h i u
  rw [← (h i).2.2 l u v o, ← (h i).2.2 l' u v o, e])
theorem symmetry_conj {g g' g₀ σ s a} {ρ τ ρ₀ : End ℂ_[p] (CurveHomProduct p C)} (h : IsCurvePermutingAction C g σ s ρ) (k : IsCurvePermutingAction C g' 1 a τ) (e : ∀ c, g (g₀ c) = g' (g c)) (f : ∀ l, ρ (ρ₀ l) = τ (ρ l)) :
    IsCurvePermutingAction C g₀ 1 (fun i => (s i)⁻¹ * a (σ i) * s i) ρ₀ := fun i => by
  have w : ∀ z, s i (((s i)⁻¹ * a (σ i) * s i) z) = a (σ i) (s i z) := fun z => (s i).apply_symm_apply _
  refine ⟨fun c => (s i).injective ?_, fun z => ?_, fun l u (v : Ge (C i)) o => ?_⟩
  · rw [w, (h i).1, (h i).1, (k _).1, e]
  · exact ((h i).2.1 _).symm.trans (by rw [w]; exact ((k _).2.1 _).trans ((h i).2.1 z))
  · obtain ⟨v', a'⟩ := exists_forward_conj_of_symmetry h i v
    obtain ⟨u', b'⟩ := exists_forward_conj_of_symmetry h i u
    refine ((h i).2.2 (ρ₀ l) v v' a').symm.trans ?_
    rw [f, ← (h i).2.2 l u u' b']
    refine (k (σ i)).2.2 (ρ l) u' v' fun z => ?_
    obtain ⟨z, rfl⟩ := (s i).surjective z
    rw [b', ← w, ← w]
    exact (a' _).trans (congrArg _ (o z))
theorem j2_fd [IsAlgClosed F] (rb : CompleteCurveMapsFreeValues) (cv : ∀ i, Cv (C i) ∅) : FiniteDimensional ℂ_[p] (CurveHomProduct p C) := by
  have : ∀ i, FiniteDimensional ℂ_[p] (Submodule.span ℂ_[p] (PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))))) := fun i => by
    obtain ⟨g, x, -, -, c⟩ := rb p (Qb p) F (C i) ⟨RingHom.id _⟩ (cv i)
    exact FiniteDimensional.of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ Submodule.subtype _) fun l l' e => Subtype.ext (c.injOn (hc_mem.1 l.2) (hc_mem.1 l'.2) e)
  infer_instance
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem surjective_on_constants_of_stabilizes_curve {K : Type} [Field K] [IsAlgClosed K] [Algebra K F] {Y : IntermediateField K F} (cv : Cv Y ∅) {s : RingAut F} {g : K → K} (h : ∀ c, s (algebraMap K F c) = algebraMap K F (g c))
    (k : ∀ z, s z ∈ Y ↔ z ∈ Y) : Function.Surjective g := fun c => by
  have m : ∀ c, s.symm (algebraMap K F c) ∈ Y := fun c => (k _).1 (by rw [s.apply_symm_apply]; exact Y.algebraMap_mem c)
  by_cases a : IsAlgebraic K (⟨_, m c⟩ : Y)
  · obtain ⟨b, e⟩ := IntermediateField.mem_bot.1 (cv.2.2.1 ▸ mem_algebraicClosure_iff.2 a)
    refine ⟨b, (algebraMap K F).injective ?_⟩
    rw [← h, show algebraMap K F b = s.symm (algebraMap K F c) from congrArg Subtype.val e, s.apply_symm_apply]
  exfalso
  let φ : K →+* Y := (s.symm.toRingHom.comp (algebraMap K F)).codRestrict Y m
  let L : IntermediateField K Y := φ.fieldRange.toIntermediateField fun b => ⟨g b, Subtype.ext (s.symm_apply_eq.2 (h b).symm)⟩
  have : IsAlgClosed L := IsAlgClosed.of_ringEquiv K L φ.rangeRestrictFieldEquiv
  have t : Algebra.Transcendental K L := ⟨⟨⟨_, ⟨c, rfl⟩⟩, fun o => a (o.algHom L.val)⟩⟩
  have q := trdeg_add_eq K L (A := Y)
  rw [cv.2.1] at q
  have z : Algebra.trdeg L Y = 0 := by
    by_contra n
    have := (add_le_add (Cardinal.one_le_iff_ne_zero.2 (trdeg_pos K L).ne') (Cardinal.one_le_iff_ne_zero.2 n)).trans_eq q
    norm_num at this
  have := trdeg_eq_zero_iff.1 z
  have al : Algebra.IsAlgebraic K Y := ⟨fun y => by
    obtain ⟨⟨_, b, rfl⟩, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := L) (K := Y)).2 ⟨s.symm y, (k _).1 (by rw [s.apply_symm_apply]; exact y.2)⟩
    rw [show y = algebraMap K Y b from Subtype.ext (s.symm.injective (congrArg Subtype.val e).symm)]
    exact isAlgebraic_algebraMap b⟩
  exact zero_ne_one (trdeg_eq_zero.symm.trans cv.2.1)
theorem isIntegral_of_isCyclicCoveringOfLine {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π} {d : GaloisGroupOverLine k u} {m} (h : IsCyclicCoveringOfLine y π d m) (z : F) : IsIntegral k⟮u⟯ z := by
  let A := algebraicClosure k⟮u⟯ F
  have c : ∀ c, algebraMap (Qb p) F c ∈ A := fun c => mem_algebraicClosure_iff.2
    (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).tower_top k).algebraMap.tower_top k⟮u⟯)
  have le : (Qb p)⟮u, y⟯ ≤ A.toSubfield.toIntermediateField c := adjoin_le_iff.2 (by
    rintro _ (rfl | rfl)
    · exact A.algebraMap_mem ⟨_, mem_adjoin_simple_self _ _⟩
    · exact mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow (pow_pos (Fact.out : p.Prime).pos _) (isAlgebraic_algebraMap (⟨_, h.2.2.2.2.2.2.1⟩ : k⟮u⟯))))
  have := h.2.2.1.2.2.2.1
  have i : IsIntegral A z := (Algebra.IsIntegral.isIntegral (R := (Qb p)⟮u, y⟯) z).map_of_comp_eq ((Qb p)⟮u, y⟯.val.toRingHom.codRestrict A fun x => le x.2) (RingHom.id F) rfl
  exact isIntegral_trans z i
theorem j2_ev {K : Type} [Field K] [Algebra K F] {z : F} (h : IsIntegral K z) : ∀ᶠ γ : F ≃ₐ[K] F in nhds 1, γ z = z := by
  have := adjoin.finiteDimensional h
  filter_upwards [(IntermediateField.fixingSubgroup_isOpen K⟮z⟯).mem_nhds (one_mem _)] with γ m
  exact (IntermediateField.mem_fixingSubgroup_iff _ γ).1 m z (mem_adjoin_simple_self _ _)
theorem j2_core {L H N N' Γ : Type} [Field L] [AddCommGroup H] [Module L H] [AddCommGroup N] [Module L N] [AddCommGroup N'] [Module L N'] [FiniteDimensional L N] [FiniteDimensional L N']
    {f : Filter Γ} {j : H →ₗ[L] N} {η : Γ → End L H} {τ : Γ → End L N} {ρ₁ : Γ → End L N'} {ρ z : End L N} {ρ' : End L N'} {M : End L H} {θ : L} {B : Set (H →ₗ[L] N')} {T : H →ₗ[L] N'}
    (ji : Function.Injective j) (jr : j.range = z.eigenspace θ) (cm : Commute ρ z) (ρi : Function.Injective ρ) (ρi' : Function.Injective ρ') (sy : ∀ γ l, j (η γ l) = τ γ (j l))
    (sc : ∀ A, (∀ᶠ γ in f, Commute A (η γ)) → ∃ x : L, A = x • 1) (tB : T ∈ Submodule.span L B) (ti : Function.Injective T) (hM : ∀ T ∈ B, T ∘ₗ M = ρ' ∘ₗ T) (c2 : ∀ γ, ∀ T ∈ B, T ∘ₗ η γ = ρ₁ γ ∘ₗ T)
    (hT : ∀ᶠ γ in f, ∀ (X : End L N) (X' : End L N'), (∀ l, ρ (X l) = τ γ (ρ l)) → (∀ l, ρ' (X' l) = ρ₁ γ (ρ' l)) → ∀ l l', j l' = X (j l) → T l' = X' (T l)) : ∃ x : L, ∀ l, ρ (j l) = x • j (M l) := by
  have sp : ∀ (X : End L H) (Z : End L N'), (∀ S ∈ B, S ∘ₗ X = Z ∘ₗ S) → ∀ l, T (X l) = Z (T l) := fun X Z o l =>
    Submodule.span_induction (p := fun S _ => S (X l) = Z (S l)) (fun S n => LinearMap.congr_fun (o S n) l) (by simp) (fun _ _ _ _ a b => by simp [a, b]) (fun _ _ _ a => by simp [a]) tB
  have := FiniteDimensional.of_injective j ji
  let P := LinearEquiv.ofInjectiveEndo ρ ρi
  let P' := LinearEquiv.ofInjectiveEndo ρ' ρi'
  have st : ∀ l, ρ (j l) ∈ j.range := fun l => by
    have o := End.mem_eigenspace_iff.1 (jr ▸ LinearMap.mem_range_self j l)
    rw [jr, End.mem_eigenspace_iff, ← End.mul_apply, ← cm.eq, End.mul_apply, o, map_smul]
  let R₀ : End L H := (LinearEquiv.ofInjective j ji).symm.toLinearMap ∘ₗ (ρ ∘ₗ j).codRestrict _ st
  have r0 : ∀ l, j (R₀ l) = ρ (j l) := fun l => congrArg Subtype.val ((LinearEquiv.ofInjective j ji).apply_symm_apply ⟨_, st l⟩)
  let R := LinearEquiv.ofInjectiveEndo R₀ fun l l' e => ji (ρi (by rw [← r0, e, r0]))
  have r1 : ∀ l, j (R l) = ρ (j l) := r0
  obtain ⟨x, hx⟩ := sc (M ∘ₗ R.symm.toLinearMap) (by
    filter_upwards [hT] with γ k
    have := k (P.symm.toLinearMap ∘ₗ τ γ ∘ₗ ρ) (P'.symm.toLinearMap ∘ₗ ρ₁ γ ∘ₗ ρ') (fun l => P.apply_symm_apply _) fun l => P'.apply_symm_apply _
    refine LinearMap.ext fun l => ti ?_
    obtain ⟨l, rfl⟩ := R.surjective l
    have o := this l (R.symm (η γ (R l))) (P.eq_symm_apply.2 ((r1 _).symm.trans (by rw [R.apply_symm_apply, sy, r1]; rfl)))
    show T (M (R.symm (η γ (R l)))) = T (η γ (M (R.symm (R l))))
    rw [R.symm_apply_apply, sp _ _ hM, sp _ _ (c2 γ), sp _ _ hM, o]
    exact P'.apply_symm_apply _)
  have e : ∀ l, M l = x • R l := fun l => by simpa using LinearMap.congr_fun hx (R l)
  refine ⟨x⁻¹, fun l => ?_⟩
  by_cases o : x = 0
  · have : l = 0 := ti (ρi' (by rw [← sp _ _ hM, e, o]; simp))
    simp [this]
  · rw [e, map_smul, inv_smul_smul₀ o, r1]
theorem eventually_fixes_index_and_point {Γ : Type} [Group Γ] [TopologicalSpace Γ] {σ : Γ →* Equiv.Perm (Fin r)} {a : Γ → Fin r → RingAut F} {i z}
    (h : IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) : ∀ᶠ γ in nhds 1, σ γ i = i ∧ a γ i z = z := h.1.mem_nhds ⟨by rw [map_one]; rfl, by
  have := h.2 1 1
  rw [mul_one, map_one] at this
  exact ((a 1 i).injective this).symm⟩
theorem j2_of (rb : CompleteCurveMapsFreeValues) (j0 : J0) (j1 : J1) : J2 := by
  intro p _ F _ _ _ k u y π d m V _ _ ι G cc nw Y θ τ H _ _ j η ji jr hY hθ sy si ce ag Ω' _ _ _ r C ε B mo g s ρ σ s' ρ' M h cm h' hM
  obtain ⟨-, sc⟩ := j0 p F k u y π d m V ι G cc nw Y θ τ H j η ji jr hY hθ sy si ce
  obtain ⟨T, tB, ti, J, J', hT⟩ := j1 p F k u y π d m V ι G cc nw Y θ τ H j η ji jr hY hθ sy si ce ag Ω' r C ε B mo
  obtain ⟨σ₁, a, ρ₁, c1, c2, -⟩ := mo
  have cy : ∀ i, Cv (Y i) ∅ := fun i => by rw [Subsingleton.elim i 0, hY]; exact cc.2.2.1
  have := j2_fd rb cy
  have := j2_fd rb fun i => (c1 i).1
  have i1 := j2_inj h
  have i2 := j2_inj h'
  refine j2_core (N := CurveHomProduct p Y) (N' := CurveHomProduct p C) (ρ₁ := ρ₁) ji jr cm i1 i2 (fun γ => (sy γ).2) sc tB ti hM (fun γ => (c2 γ).2.2) ?_
  have gs := surjective_on_constants_of_stabilizes_curve (cy 0) (h 0).1 (h 0).2.1
  have e1 : ∀ᶠ γ : GaloisGroupOverLine k u in nhds 1, ∀ z ∈ J, γ (s 0 z) = s 0 z := (eventually_all_finset _).2 fun z _ => j2_ev (isIntegral_of_isCyclicCoveringOfLine cc _)
  have e0 : ∀ i, ∀ z ∈ C i, ∀ᶠ γ : GaloisGroupOverLine k u in nhds 1, σ₁ γ i = i ∧ a γ i z = z := fun i z n => eventually_fixes_index_and_point ((c1 i).2 z n)
  have e2 : ∀ᶠ γ : GaloisGroupOverLine k u in nhds 1, ∀ i, σ₁ γ i = i := eventually_all.2 fun i => (e0 i 0 (zero_mem _)).mono fun _ o => o.1
  have e3 : ∀ᶠ γ : GaloisGroupOverLine k u in nhds 1, ∀ i, ∀ z ∈ J' i, a γ (σ i) (s' i z) = s' i z := eventually_all.2 fun i => (eventually_all_finset _).2 fun z _ =>
    (e0 _ _ (((h' i).2.1 _).2 z.2)).mono fun _ o => o.2
  filter_upwards [e1, e2, e3] with γ f1 f2 f3 X X' x x'
  obtain ⟨g₀, gg⟩ := Classical.skolem.1 fun c => gs (π γ (g c))
  have k1 := (c2 γ).1
  rw [show σ₁ γ = 1 from Equiv.ext f2] at k1
  exact hT g₀ _ X _ X' (symmetry_conj h (sy γ).1 gg x) (symmetry_conj h' k1 gg x') (fun z n => (s 0).symm_apply_eq.2 (f1 z n)) fun i z n => (s' i).symm_apply_eq.2 (f3 i z n)
end ProPGrothendieck.AbsoluteGenusZero.N
