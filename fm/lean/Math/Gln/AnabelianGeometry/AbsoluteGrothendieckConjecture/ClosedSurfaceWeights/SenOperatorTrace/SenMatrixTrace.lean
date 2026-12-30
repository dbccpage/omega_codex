import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorSurfaceGroup.FreeCover.SeriesValue

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces Polynomial Matrix
  Module
noncomputable section
open scoped Classical

section LA
variable {K : Type} [Field K]

theorem gt_finrank_Z {M : Type} [AddCommGroup M] [Module K M] (Z : Submodule K M) {m : ℕ}
    (w : Fin m → M) (u : M) (hwZ : ∀ i, w i ∈ Z) (huZ : u ∈ Z)
    (hind : ∀ (c : Fin m → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v ∈ Z, ∃ (c : Fin m → K) (b : K), v = ∑ i, c i • w i + b • u) :
    finrank K Z = m + if u = 0 then 0 else 1 := by
  set w' : Fin m → Z := fun i => ⟨w i, hwZ i⟩ with hw'
  set u' : Z := ⟨u, huZ⟩ with hu'
  have hind' : ∀ (c : Fin m → K) (b : K), ∑ i, c i • w' i + b • u' = 0 → c = 0 ∧ b • u' = 0 := by
    intro c b h
    have h2 := hind c b (by
      have := congrArg Subtype.val h
      simpa [hw', hu', Submodule.coe_sum] using this)
    exact ⟨h2.1, Subtype.ext (by simpa [hu'] using h2.2)⟩
  have hspan' : ∀ v : Z, ∃ (c : Fin m → K) (b : K), v = ∑ i, c i • w' i + b • u' := by
    intro v
    obtain ⟨c, b, hv⟩ := hspan v v.2
    exact ⟨c, b, Subtype.ext (by simpa [hw', hu', Submodule.coe_sum] using hv)⟩
  by_cases hu0 : u = 0
  · have hu0' : u' = 0 := Subtype.ext (by simp [hu', hu0])
    have hli : LinearIndependent K w' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have := (hind' c 0 (by rw [hc, zero_smul, add_zero])).1
      exact fun i => congrFun this i
    have hsp : ⊤ ≤ Submodule.span K (Set.range w') := by
      intro v _
      obtain ⟨c, b, rfl⟩ := hspan' v
      rw [hu0', smul_zero, add_zero]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [finrank_eq_card_basis (Basis.mk hli hsp), if_pos hu0, Fintype.card_fin, add_zero]
  · have hu0' : u' ≠ 0 := fun h => hu0 (by simpa [hu'] using congrArg Subtype.val h)
    set v : Option (Fin m) → Z := fun o => Option.elim o u' w' with hv
    have hli : LinearIndependent K v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fintype.sum_option] at hc
      have h2 := hind' (fun i => c (some i)) (c none) (by rw [add_comm]; simpa [hv] using hc)
      have hb : c none = 0 := by
        by_contra hne
        exact hu0' ((smul_eq_zero.1 h2.2).resolve_left hne)
      intro o
      cases o with
      | none => exact hb
      | some i => exact congrFun h2.1 i
    have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
      intro x _
      obtain ⟨c, b, rfl⟩ := hspan' x
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨some i, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)
    rw [finrank_eq_card_basis (Basis.mk hli hsp), if_neg hu0, Fintype.card_option,
      Fintype.card_fin]

theorem gt_trace_end {M : Type} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (L : M →ₗ[K] M) (Z : Submodule K M) (hL : ∀ v, L v - v ∈ Z) {m : ℕ} (w : Fin m → M)
    (u : M) (k a : Fin m → K) (hwZ : ∀ i, w i ∈ Z) (huZ : u ∈ Z)
    (hw : ∀ i, L (w i) = k i • w i + a i • u) (hu : L u = 0)
    (hind : ∀ (c : Fin m → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v ∈ Z, ∃ (c : Fin m → K) (b : K), v = ∑ i, c i • w i + b • u) :
    LinearMap.trace K M L = ∑ i, k i + ((finrank K M : K) - finrank K Z) := by
  have hZ : ∀ x ∈ Z, L x ∈ Z := fun x hx => by
    have := Z.add_mem (hL x) hx
    rwa [sub_add_cancel] at this
  have hmem : ∀ x, (L - 1) x ∈ Z := fun x => by
    rw [LinearMap.sub_apply, Module.End.one_apply]
    exact hL x
  have h1 : LinearMap.trace K M L = LinearMap.trace K M (L - 1) + finrank K M := by
    rw [map_sub, LinearMap.trace_one]
    ring
  rw [h1, ← LinearMap.trace_restrict_eq_of_forall_mem Z (L - 1) hmem]
  have h2 : (L - 1).restrict (fun x _ => hmem x) = L.restrict hZ - 1 := by
    ext x
    simp [LinearMap.restrict_apply]
  rw [h2, map_sub, LinearMap.trace_one]
  have hw' : ∀ i, (L.restrict hZ) (⟨w i, hwZ i⟩ : Z) =
      k i • (⟨w i, hwZ i⟩ : Z) + a i • (⟨u, huZ⟩ : Z) := by
    intro i
    apply Subtype.ext
    simp only [LinearMap.restrict_apply, Submodule.coe_add, Submodule.coe_smul]
    exact hw i
  have hu' : (L.restrict hZ) (⟨u, huZ⟩ : Z) = 0 := by
    apply Subtype.ext
    simp only [LinearMap.restrict_apply, Submodule.coe_zero]
    exact hu
  have hind' : ∀ (c : Fin m → K) (b : K), ∑ i, c i • (⟨w i, hwZ i⟩ : Z) + b • (⟨u, huZ⟩ : Z) = 0 →
      c = 0 ∧ b • (⟨u, huZ⟩ : Z) = 0 := by
    intro c b' hcb
    have h := hind c b' (by
      have := congrArg Subtype.val hcb
      simpa [Submodule.coe_sum] using this)
    refine ⟨h.1, Subtype.ext ?_⟩
    simpa using h.2
  have hspan' : ∀ v : Z, ∃ (c : Fin m → K) (b : K),
      v = ∑ i, c i • (⟨w i, hwZ i⟩ : Z) + b • (⟨u, huZ⟩ : Z) := by
    intro v
    obtain ⟨c, b', hv⟩ := hspan v v.2
    refine ⟨c, b', Subtype.ext ?_⟩
    simpa [Submodule.coe_sum] using hv
  have h3 : LinearMap.trace K Z (L.restrict hZ) = ∑ i, k i :=
    trace_eq_sum_of_triangular_spanning _ (fun i => ⟨w i, hwZ i⟩) ⟨u, huZ⟩ k a hw' hu' hind' hspan'
  rw [h3]
  ring

theorem trace_matrix_of_fixed_columns {e m n : ℕ} (T : Matrix (Fin e) (Fin e) K) (y : Fin n → Fin e → K)
    (hy : ∀ t, T *ᵥ y t = y t) (w : Fin m → Fin e → K) (u : Fin e → K) (k a : Fin m → K)
    (hwY : ∀ i t, w i ⬝ᵥ y t = 0) (huY : ∀ t, u ⬝ᵥ y t = 0)
    (hw : ∀ i, w i ᵥ* T = k i • w i + a i • u) (hu : u ᵥ* T = 0)
    (hind : ∀ (c : Fin m → K) (b : K), ∑ i, c i • w i + b • u = 0 → c = 0 ∧ b • u = 0)
    (hspan : ∀ v : Fin e → K, (∀ t, v ⬝ᵥ y t = 0) →
      ∃ (c : Fin m → K) (b : K), v = ∑ i, c i • w i + b • u) :
    Matrix.trace T = ∑ i, k i + ((e : K) - ((m : K) + if u = 0 then 0 else 1)) := by
  set L : (Fin e → K) →ₗ[K] (Fin e → K) := Matrix.toLin' Tᵀ with hLdef
  have hLv : ∀ v, L v = v ᵥ* T := fun v => by rw [hLdef, Matrix.toLin'_apply, mulVec_transpose]
  have htr : Matrix.trace T = LinearMap.trace K _ L := by
    rw [← Matrix.trace_transpose, ← Matrix.trace_toLin'_eq]
  have hL : ∀ v, L v - v ∈ rowAnnihilator y := fun v t => by
    rw [sub_dotProduct, hLv, ← dotProduct_mulVec, hy t, sub_self]
  rw [htr, gt_trace_end L (rowAnnihilator y) hL w u k a (fun i => hwY i) huY (fun i => by rw [hLv, hw i])
    (by rw [hLv, hu]) hind (fun v hv => hspan v hv),
    gt_finrank_Z (rowAnnihilator y) w u (fun i => hwY i) huY hind (fun v hv => hspan v hv),
    Module.finrank_fin_fun]
  push_cast
  ring

end LA

variable (p : ℕ) [Fact p.Prime]

theorem gt_u_zero {F Ph : Type} [Group F] [TopologicalSpace F] [Group Ph] [TopologicalSpace Ph]
    (pr : Ph →* F) (hsurj : Function.Surjective pr) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ) {d : ℕ}
    (gt : Fin d → V.comap pr)
    (hA1 : ∀ c : Fin d → ℂ_[p], ∃! φ : V.comap pr → ℂ_[p],
      φ ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)) ∧ ∀ i, φ (gt i) = c i)
    (hpsi : (fun v => (ψ v : ℂ_[p]) - 1) ∘ comapProjection pr V ∈ crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V)))
    (h0 : (fun k => (ψ (comapProjection pr V (gt k)) : ℂ_[p]) - 1) = 0) : ∀ v, ψ v = 1 := by
  obtain ⟨φ, -, huniq⟩ := hA1 0
  have e1 := huniq _ ⟨hpsi, fun i => congrFun h0 i⟩
  have e0 := huniq 0 ⟨(crossedHomSubmodule p (V.comap pr) (ψ.comp (comapProjection pr V))).zero_mem, fun i => rfl⟩
  have he : (fun v => (ψ v : ℂ_[p]) - 1) ∘ comapProjection pr V = 0 := e1.trans e0.symm
  intro v
  obtain ⟨x, rfl⟩ := comapProjection_surjective pr hsurj V v
  have := congrFun he x
  simp only [Function.comp_apply, Pi.zero_apply, sub_eq_zero] at this
  exact Units.ext this

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.SenOperatorTrace
