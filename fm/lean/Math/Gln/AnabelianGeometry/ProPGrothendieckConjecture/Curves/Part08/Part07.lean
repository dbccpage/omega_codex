import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part08.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.OperatorCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.LinearFunctional

noncomputable section
namespace ProPGrothendieck.CurveTowers.N
open Module Function Polynomial ProPGrothendieck.AbsoluteGenusZero.N
def curveTowerFourthStatement : Prop := N.ForAllModuleConfigurations fun p _ G E M _ _ _ _ _ C g L S d _ => ∀ (W : Type) [AddCommGroup W] [Module ℚ_[p] W] [FiniteDimensional ℚ_[p] W] (g' : G → End ℚ_[p] W) (L' : Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E))
  (Ψ : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] W)), IndependenceExtendsToPadics L' → L' ≠ ⊥ → C.IsStableMapSet g' S L' → ⨆ ψ ∈ Ψ, ψ.range = ⊤ → (∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ (∀ σ ∈ S, ψ ∘ₗ g σ = g' σ ∘ₗ ψ) ∧ ∀ j ∈ L', j ∘ₗ ψ ∈ C.EquivariantMaps₂ g) →
  ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ j ∈ L', j ∘ₗ ψ ∈ L
theorem t1_s4 : curveTowerFourthStatement := by
  intro p _ G E M _ _ _ _ _ C g L S d m N o so W _ _ _ g' L' Ψ hI hne hK htop hΨ
  obtain ⟨-, -, hD, -, -, hs, he⟩ := t1_s1 p G E M C g L S d m N o so _ rfl
  have := so.ac.1
  set D := Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E))
  let D' := Submodule.span ℚ_[p] (L' : Set (W →ₗ[ℚ_[p]] E))
  let P : (M →ₗ[ℚ_[p]] W) →ₗ[ℚ_[p]] (W →ₗ[ℚ_[p]] E) →ₗ[ℚ_[p]] (M →ₗ[ℚ_[p]] E) := (LinearMap.llcomp ℚ_[p] M W E).flip
  have hP : ∀ ψ j, P ψ j = j ∘ₗ ψ := fun _ _ => rfl
  have hinj : ∀ j : W →ₗ[ℚ_[p]] E, (∀ ψ ∈ Ψ, j ∘ₗ ψ = 0) → j = 0 := fun j h => by
    rw [← LinearMap.ker_eq_top, eq_top_iff, ← htop]
    exact iSup₂_le fun ψ hψ => LinearMap.range_le_ker_iff.2 (h ψ hψ)
  have hK' := (stable_iff_forall_operator_mem C g' S _).1 hK
  have hKL : ∀ i, ∀ x ∈ L, s4_op C g S i x ∈ L := fun i x hx =>
    (stable_iff_forall_operator_mem C g S _).1 (fun j hj => ⟨(so.la.2.2 j hj).1, fun σ hσ => (so.la.2.2 j hj).2 σ (so.dk.1 hσ)⟩) x hx i
  have hD' : ∀ i, ∀ x ∈ D', s4_op C g' S i x ∈ D' := fun i =>
    show D' ≤ D'.comap (s4_op C g' S i) from Submodule.span_le.2 fun x hx => Submodule.subset_span (hK' x hx i)
  have hPD : ∀ ψ ∈ Ψ, ∀ x ∈ D', P ψ x ∈ D := fun ψ hψ =>
    show D' ≤ D.comap (P ψ) from Submodule.span_le.2 fun x hx => by
      have := (hΨ ψ hψ).2.2 x hx
      rwa [← hD] at this
  have hPT : ∀ ψ ∈ Ψ, ∀ x i, P ψ (s4_op C g' S i x) = s4_op C g S i (P ψ x) := fun ψ hψ x i => match i with
    | .inl i => rfl
    | .inr σ => by
      change (C.t σ.1⁻¹ ∘ₗ x) ∘ₗ (g' σ ∘ₗ ψ) = (C.t σ.1⁻¹ ∘ₗ x) ∘ₗ (ψ ∘ₗ g σ)
      rw [(hΨ ψ hψ).2.1 σ σ.2]
  have hpoly : ∀ c : ℚ_[p][X], ∀ ψ ∈ Ψ, ψ ∘ₗ aeval (g d) c ∈ Ψ := fun c => by
    induction c using Polynomial.induction_on with
    | C a => intro ψ hψ; simpa [Algebra.algebraMap_eq_smul_one, LinearMap.comp_smul, End.one_eq_id] using Ψ.smul_mem a hψ
    | add a b h1 h2 => intro ψ hψ; rw [map_add, LinearMap.comp_add]; exact Ψ.add_mem (h1 ψ hψ) (h2 ψ hψ)
    | monomial n a h => intro ψ hψ; rw [pow_succ, ← mul_assoc, map_mul, aeval_X]; exact (hΨ _ (h ψ hψ)).1
  obtain ⟨j, hj, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨ψ, hψ, hjψ⟩ : ∃ ψ ∈ Ψ, j ∘ₗ ψ ≠ 0 := by
    by_contra h
    push Not at h
    exact hj0 (hinj j h)
  obtain ⟨r, hr0, hrL, hrT⟩ := s4_proj L so.la.1 (P ψ j) (hPD ψ hψ j (Submodule.subset_span hj)) hjψ
  obtain ⟨φ, hφ⟩ := s4_ext L' hI (r ∘ₗ (P ψ).restrictScalars (RationalSubfieldOfPadics p))
  replace hφ : ∀ x ∈ L', φ x = r (P ψ x) := hφ
  obtain ⟨s, hsΨ⟩ : Ψ.FG := IsNoetherian.noetherian Ψ
  have hsm : ∀ x ∈ s, x ∈ Ψ := fun x hx => hsΨ ▸ Submodule.subset_span hx
  obtain ⟨_, ⟨ψ', hψ', rfl⟩, h⟩ := s4_dens (s4_op C g S) (s4_op C g' S) D D' (Ψ.map P) hD'
    (fun N hN h => hs N hN ((stable_iff_forall_operator_mem C g S _).2 h))
    (by rintro _ ⟨ψ, hψ, rfl⟩ x hx; exact ⟨hPD ψ hψ x hx, hPT ψ hψ x⟩)
    (by
      rintro h hh _ ⟨ψ, hψ, rfl⟩
      obtain ⟨c, hc⟩ := he h fun j hj => ⟨(hh j hj).1, fun i => (hh j hj).2 (.inl i), fun σ hσ => (hh j hj).2 (.inr ⟨σ, hσ⟩)⟩
      exact ⟨_, ⟨_, hpoly c ψ hψ, rfl⟩, fun x hx => (hc _ (hPD ψ hψ x hx)).symm⟩)
    (s.toList.map P) (by simp only [List.mem_map, Finset.mem_toList]; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, hsm x hx, rfl⟩) φ
    (fun x hx => ⟨(show D' ≤ D.comap φ from Submodule.span_le.2 fun x hx => by
        have := Submodule.subset_span (R := ℚ_[p]) (hrL (P ψ x))
        rwa [← hφ x hx] at this) hx,
      fun i => LinearMap.eqOn_span' (f := φ ∘ₗ s4_op C g' S i) (g := s4_op C g S i ∘ₗ φ) (fun x hx => by
        change φ (s4_op C g' S i x) = s4_op C g S i (φ x)
        rw [hφ _ (hK' x hx i), hφ x hx, hPT ψ hψ, hrT _ (hKL i) _ (hPD ψ hψ x (Submodule.subset_span hx))]) hx⟩)
    (fun x _ h => by
      have : Ψ ≤ LinearMap.ker (P.flip x) := by
        rw [← hsΨ, Submodule.span_le]
        intro y hy
        exact h _ (List.mem_map.2 ⟨y, Finset.mem_toList.2 hy, rfl⟩)
      rw [hinj x this, map_zero])
  refine ⟨ψ', hψ', ?_, fun x hx => ?_⟩
  · rintro rfl
    have := h j (Submodule.subset_span hj)
    rw [hφ j hj, map_zero] at this
    exact hr0 this.symm
  · rw [← hP, h x (Submodule.subset_span hx), hφ x hx]
    exact hrL _
theorem t1_holds : T1 := by
  intro p _ G E M _ _ _ _ _ C g L S d m N o so
  obtain ⟨a, b, e, f, z, -, h⟩ := t1_s1 p G E M C g L S d m N o so _ rfl
  refine ⟨a, b, f, t1_s2 p G E M C g L S d m N o so, fun u c => ?_⟩
  obtain ⟨q, h⟩ := h (LinearMap.lcomp ℚ_[p] E u) fun j m => ⟨e.ge fun σ s => (congrArg (j ∘ₗ ·) (c σ (.inl s)).eq).trans (congrArg (· ∘ₗ u) (e.le m σ s)), fun _ => rfl,
    fun σ s => congrArg (C.t σ⁻¹ ∘ₗ j ∘ₗ ·) (c σ (.inr (so.dk.1 s))).eq.symm⟩
  rw [show u = aeval (g d) q from LinearMap.ext fun x => sub_eq_zero.1 (z _ fun j m => by
    rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun (h j (Submodule.subset_span m)) x)]
  exact aeval_mem_adjoin_singleton _ _
open LinearMap in
theorem t2_holds : T2 := by
  intro p _ G E X _ _ _ _ _ C g L S d m N p2 so U _ _ _ r L' Ψ id lq n0 h hB
  obtain ⟨W, hW⟩ : ∃ W, W = ⨆ ψ ∈ Ψ, ψ.range := ⟨_, rfl⟩
  have mw : ∀ ψ ∈ Ψ, ∀ v, ψ v ∈ W := fun ψ a v => hW ▸ Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem a ⟨v, rfl⟩)
  have top : ∀ T : Submodule ℚ_[p] W, (∀ ψ a v, ⟨_, mw ψ a v⟩ ∈ T) → T = ⊤ := fun T o => eq_top_iff.2 fun w _ => by
    obtain ⟨w', a, b⟩ := (hW.le.trans (iSup₂_le fun ψ a => by rintro _ ⟨v, rfl⟩; exact ⟨_, o ψ a v, rfl⟩) : W ≤ T.map W.subtype) w.2
    exact Subtype.ext b ▸ a
  rw [← hW] at hB
  have : ∀ γ, ∃ e : Fin r → U →ₗ[ℚ_[p]] W, γ ∈ insert 1 S → (∀ i k, ∀ j ∈ L', C.t γ⁻¹ ∘ₗ j ∘ₗ (proj i ∘ₗ W.subtype) ∘ₗ e k ∈ L') ∧ ∀ ψ a v, ⟨_, mw ψ a (g γ v)⟩ = ∑ k, e k (ψ v k) := fun γ => by
    by_cases o : γ ∈ insert 1 S
    · obtain ⟨B, a, b, c⟩ := hB γ o
      exact ⟨fun k => (LinearMap.pi fun i => B i k).codRestrict W (c · k), fun _ => ⟨a, fun ψ n v => Subtype.ext (funext fun i => (b ψ n v i).trans (by simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl))⟩⟩
    · exact ⟨0, fun n => (o n).elim⟩
  choose e he using this
  let c : (X →ₗ[ℚ_[p]] W) →ₗ[ℚ_[p]] X →ₗ[ℚ_[p]] Fin r → U := llcomp _ _ _ _ W.subtype
  have gen : ∀ j ∈ L', ∀ i, j ∘ₗ proj i ∘ₗ W.subtype ∈ Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L', ∃ i, x = j ∘ₗ proj i ∘ₗ W.subtype} := fun j a i => Submodule.subset_span ⟨j, a, i, rfl⟩
  obtain ⟨ψ, a, b, f⟩ := t1_s4 p G E X C g L S d m N p2 so W (fun γ => ∑ k, e γ k ∘ₗ proj k ∘ₗ W.subtype) _ (Ψ.comap c)
    (s5_holds p r E U W L' (fun i => proj i ∘ₗ W.subtype) (e 1) id (top _ fun ψ a v => by
        have := (he 1 (.inl rfl)).2 ψ a v
        simp only [so.ac.2.2.1, End.one_apply] at this
        exact this ▸ sum_mem fun k _ => Submodule.mem_iSup_of_mem k ⟨_, rfl⟩) fun j a i k => by simpa only [inv_one, C.mul.1, End.one_eq_id, LinearMap.id_comp] using (he 1 (.inl rfl)).1 i k j a)
    (fun o => n0 (eq_bot_iff.2 fun ψ a => LinearMap.ext fun v => funext fun i => ((h ψ a).2 i).1 v fun j b => LinearMap.congr_fun (o.le (gen j b i)) ⟨_, mw ψ a v⟩))
    (fun x o => by
      induction o using Submodule.span_induction with
      | mem _ o =>
        obtain ⟨j, a, i, rfl⟩ := o
        refine ⟨fun k => gen _ (lq j a k) i, fun σ s => ?_⟩
        exact Set.mem_of_eq_of_mem (LinearMap.ext fun w => by simp) (sum_mem fun k (_ : k ∈ Finset.univ) => gen _ ((he σ (.inr s)).1 i k j a) k)
      | zero => simp
      | add _ _ _ _ a b => exact ⟨fun k => by simpa only [SetLike.mem_coe, comp_add] using add_mem (a.1 k) (b.1 k), fun σ s => by simpa only [SetLike.mem_coe, comp_add, LinearMap.add_comp] using add_mem (a.2 σ s) (b.2 σ s)⟩
      | smul t _ _ a => exact ⟨fun k => by simpa only [SetLike.mem_coe, Subfield.smul_def, comp_smul] using Submodule.smul_mem _ t (a.1 k), fun σ s => by
          simpa only [SetLike.mem_coe, Subfield.smul_def, comp_smul, LinearMap.smul_comp] using Submodule.smul_mem _ t (a.2 σ s)⟩)
    (top _ fun ψ a v => Submodule.mem_iSup_of_mem (ψ.codRestrict W (mw ψ a)) (Submodule.mem_iSup_of_mem a ⟨v, rfl⟩))
    fun ψ a => ⟨(h _ a).1, fun σ s => LinearMap.ext fun v => ((he σ (.inr s)).2 _ a v).trans (by simp [c]), fun x o σ s => by
      induction o using Submodule.span_induction with
      | mem _ o => obtain ⟨j, b, i, rfl⟩ := o; exact ((h _ a).2 i).2 j b σ s
      | zero => simp
      | add _ _ _ _ a b => simp only [LinearMap.add_comp, comp_add, a, b]
      | smul t _ _ a => simp only [Subfield.smul_def, LinearMap.smul_comp, comp_smul, a]⟩
  exact ⟨_, a, fun o => b (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun o v)), fun j n i => f _ (gen j n i)⟩
end ProPGrothendieck.CurveTowers.N
