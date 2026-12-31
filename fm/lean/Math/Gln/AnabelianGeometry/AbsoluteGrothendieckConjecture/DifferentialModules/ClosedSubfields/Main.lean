import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints.ConvergentSeries

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {μ0 : ℝ}

theorem exists_point_of_closed_stable_subfield (y : Point CC μ0 0) (F : Subfield y.Ψ) (hc : IsClosed (F : Set y.Ψ))
    (hC : ∀ c, algebraMap CC y.Ψ c ∈ F) (hD : ∀ x ∈ F, y.D x ∈ F) :
    ∃ (Φ : Point CC μ0 0) (j : Φ.Ψ →+* y.Ψ), (∀ x, ‖j x‖ = ‖x‖) ∧
      (∀ c, j (algebraMap CC _ c) = algebraMap CC _ c) ∧ (∀ x, j (Φ.D x) = y.D (j x)) ∧ Set.range j = F ∧
      ∀ τ : y.Ψ →+* y.Ψ, (∀ x ∈ F, τ x ∈ F) → ∃ τ' : Φ.Ψ →+* Φ.Ψ, ∀ x, j (τ' x) = τ (j x) := by
  letI i1 : NontriviallyNormedField F :=
    { (inferInstance : NormedField F) with
      non_trivial := by
        obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm CC
        refine ⟨⟨_, hC c⟩, ?_⟩
        change 1 < ‖algebraMap CC y.Ψ c‖
        rwa [norm_algebraMap'] }
  haveI i2 : IsUltrametricDist F := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    fun a b => IsUltrametricDist.norm_add_le_max (a : y.Ψ) (b : y.Ψ)
  haveI i3 : CompleteSpace F := hc.completeSpace_coe
  letI ia : Algebra CC F := ((algebraMap CC y.Ψ).codRestrict F hC).toAlgebra
  have hs : ∀ (c : CC) (x : F), ((c • x : F) : y.Ψ) = c • (x : y.Ψ) := fun c x => by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  letI i4 : NormedAlgebra CC F :=
    { ia with
      norm_smul_le := fun c x => by
        change ‖((c • x : F) : y.Ψ)‖ ≤ ‖c‖ * ‖(x : y.Ψ)‖
        rw [hs]; exact norm_smul_le c _ }
  let L : F →ₗ[CC] F :=
    { toFun := fun x => ⟨y.D x, hD x x.2⟩
      map_add' := fun a b => Subtype.ext (map_add y.D (a : y.Ψ) b)
      map_smul' := fun c x => Subtype.ext (by
        change y.D ((c • x : F) : y.Ψ) = ((c • (⟨y.D x, hD x x.2⟩ : F) : F) : y.Ψ)
        rw [hs, hs, Derivation.map_smul]) }
  let D : Derivation CC F F := Derivation.mk' L fun a b => Subtype.ext (y.D.leibniz (a : y.Ψ) b)
  refine ⟨{ Ψ := F, D := D, D_le := fun f => y.D_le f, A := 0 }, F.subtype, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, Subtype.range_coe, fun τ hτ => ⟨(τ.comp F.subtype).codRestrict F fun x => hτ x x.2, fun _ => rfl⟩⟩

theorem pointFamilySubfieldsExist_holds (p : ℕ) (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    (μ0 : ℝ) (m k r : ℕ) (hI : OneVariableSeriesInclusion CC m) : PointFamilySubfieldsExist p CC μ0 m k r := by
  intro S W
  have key : ∀ z : Ix m, ∃ (Φ : Point CC μ0 0) (j : Φ.Ψ →+* (W.fd z).Ψ), (∀ x, ‖j x‖ = ‖x‖) ∧
      (∀ c, j (algebraMap CC _ c) = algebraMap CC _ c) ∧ (∀ x, j (Φ.D x) = (W.fd z).D (j x)) ∧
      Set.range j = closure {y | ∃ f ∈ S.Dg, ∃ g ∈ S.Dg, y = (W.pl z).ev (ik f) / (W.pl z).ev (ik g)} ∧
      ∀ σ, ∃ τ' : Φ.Ψ →+* Φ.Ψ, ∀ x, j (τ' x) = W.τ z σ (j x) := by
    intro z
    have hlt : ∀ i, S.rad z.n z.a i < 1 := fun i => by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact S.ρ_lt _ _
      · exact S.ρ_lt _ _
    have hL : ∀ f ∈ S.Dg, ik f ∈ (W.pl z).L := fun f hf =>
      (W.pl z).ik_mem_L_of_Cv (Cv_of_isRestricted _ (S.Subring_converges f hf _ fun i => ⟨(W.pl z).pos i, hlt i⟩))
    let h : S.Dg →+* (W.fd z).Ψ :=
      (W.pl z).gaussPointEvalHom.comp (((ik : PS m CC →+* LeafSeriesFractionField m CC).comp S.Dg.subtype).codRestrict _ fun f => hL f f.2)
    have hh : ∀ (f : PS m CC) (hf : f ∈ S.Dg), h ⟨f, hf⟩ = (W.pl z).ev (ik f) := fun _ _ => rfl
    let Q : Subfield (W.fd z).Ψ := Subfield.closure (h.range : Set _)
    have hQ : (Q : Set (W.fd z).Ψ) =
        {y | ∃ f ∈ S.Dg, ∃ g ∈ S.Dg, y = (W.pl z).ev (ik f) / (W.pl z).ev (ik g)} := by
      ext y
      simp only [Q, SetLike.mem_coe, Subfield.mem_closure_iff, Subring.closure_eq, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
        exact ⟨f, f.2, g, g.2, rfl⟩
      · rintro ⟨f, hf, g, hg, rfl⟩
        exact ⟨_, ⟨⟨f, hf⟩, rfl⟩, _, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    have hm : ∀ f ∈ S.Dg, (W.pl z).ev (ik f) ∈ Q := fun f hf => Subfield.subset_closure ⟨⟨f, hf⟩, rfl⟩
    have hs0 : (W.pl z).ev (ik S.s) ≠ 0 := by
      rw [Ne, (W.pl z).gaussPoint_ev_ik_eq_zero_iff
        (Cv_of_isRestricted _ (S.Subring_converges _ S.S_mem_subring _ fun i => ⟨(W.pl z).pos i, hlt i⟩))]
      have h1 := ((hI 0 (S.l 0)).2.1 (dead z.a)).1 (by rintro ⟨i, hi, -⟩; exact (Fin.succ_ne_zero i) hi.symm)
      have h2 := (hI 0 (S.l 0)).1 (Finsupp.single 0 1)
      intro h0
      change kill _ (inV 0 (S.l 0)) = 0 at h0
      rw [h1] at h0
      rw [h0] at h2
      simp at h2
      exact S.l_one 0 h2.symm
    have hDf : ∀ f ∈ S.Dg, (W.fd z).D ((W.pl z).ev (ik f)) ∈ Q := fun f hf => by
      obtain ⟨h1, h2⟩ := W.D_ev z _ (hL f hf)
      have h3 := (W.pl z).ev_mul _ (hL _ S.S_mem_subring) _ h1
      rw [S.Derivation_embedding] at h3
      rw [h2, ← mul_div_cancel_left₀ ((W.pl z).ev (S.D (ik f))) hs0, ← h3]
      exact Q.div_mem (hm _ (S.Derivation_mem_subring₃ f hf)) (hm _ S.S_mem_subring)
    have hcl : ∀ g : (W.fd z).Ψ → (W.fd z).Ψ, Continuous g → (∀ x ∈ Q, g x ∈ Q) →
        ∀ x ∈ Q.topologicalClosure, g x ∈ Q.topologicalClosure := fun g hg hq x hx =>
      map_mem_closure (s := (Q : Set (W.fd z).Ψ)) (t := (Q : Set (W.fd z).Ψ)) hg hx fun y hy => hq y hy
    obtain ⟨Φ, j, a1, a2, a3, a4, a5⟩ := exists_point_of_closed_stable_subfield (W.fd z) Q.topologicalClosure Q.isClosed_topologicalClosure
      (fun c => Q.le_topologicalClosure (by rw [← (W.pl z).ev_C]; exact hm _ (S.Const_mem_subring c)))
      (hcl _ (AddMonoidHomClass.continuous_of_bound (W.fd z).D μ0 (W.fd z).D_le) fun x hx => by
        have hx' : x ∈ (Q : Set _) := hx
        rw [hQ] at hx'
        obtain ⟨f, hf, g, hg, rfl⟩ := hx'
        rw [Derivation.leibniz_div]
        simp only [smul_eq_mul]
        exact Q.mul_mem (Q.pow_mem (Q.inv_mem (hm g hg)) 2)
          (Q.sub_mem (Q.mul_mem (hm g hg) (hDf f hf)) (Q.mul_mem (hm f hf) (hDf g hg))))
    refine ⟨Φ, j, a1, a2, a3, by rw [a4, ← hQ]; rfl, fun σ => a5 _ (hcl _
      (AddMonoidHomClass.continuous_of_bound (W.τ z σ) 1 fun x => by rw [W.τ_norm, one_mul]) fun x hx => ?_)⟩
    have hx' : x ∈ (Q : Set _) := hx
    rw [hQ] at hx'
    obtain ⟨f, hf, g, hg, rfl⟩ := hx'
    rw [map_div₀, (W.τ_ev z σ _ (hL f hf)).2, (W.τ_ev z σ _ (hL g hg)).2, S.fieldAction_embedding, S.fieldAction_embedding]
    exact Q.div_mem (hm _ ((S.action_mem_subring_iff σ f).2 hf)) (hm _ ((S.action_mem_subring_iff σ g).2 hg))
  choose Φ j a1 a2 a3 a4 τ' a5 using key
  exact ⟨{ toTw0 := W, Φ := Φ, j := j, j_norm := a1, j_algebraMap := a2, j_D := a3, τΦ := τ', j_τ := a5, j_range := a4 },
    rfl⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
