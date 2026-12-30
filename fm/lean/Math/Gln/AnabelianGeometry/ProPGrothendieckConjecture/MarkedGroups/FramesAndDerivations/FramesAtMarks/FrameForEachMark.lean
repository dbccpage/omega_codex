import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.FramesAndDerivations.FramesAtMarks.EquivariantSurjection

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem exists_frame_for_each_mark (ca : CappedFrameExists) (M : FramedMarkedGroup X) (hg : 1 ≤ M.N.g) : ∃ (A : Fr p) (L : M1 A M.N.g) (ψ : X.E →* A.E) (r : X.Q →* A.Q)
    (h : ∀ c, Continuous ψ ∧ (Continuous fun a => r (X.κ a (M.ζ c))) ∧ ∀ a b, r (X.κ (a * b) (M.ζ c)) = A.κ (ψ a) (r (X.κ b (M.ζ c))) * r (X.κ a (M.ζ c)))
    (S : ∀ c, equivariantSurjection X (syA L.e ψ _ (h c))), (Function.Bijective ψ ∧ X.G = A.G.comap ψ ∧ (r.comp M.f).ker = CapKernel M.N.x 0 ∧ (∀ j, r (M.a j) = A.z (L.e j)) ∧ (∀ c, r (M.ζ c) = 1) ∧
      (∀ a b, r (X.κ a (M.f b)) = A.κ (ψ a) (r (M.f b))) ∧ ∃ ι : A.Q →* X.Q, Continuous ι ∧ M.q = ι.comp r ∧ ∀ y, r (ι y) = y) ∧
    (∀ c, (S c).ψ = .id _ ∧ (S c).r = r ∧ (S c).H = {y | ∃ b, y = (M.ζ c)⁻¹ * M.f b * M.ζ c}) ∧
    (∀ w m s, M.CappedLeadingTerms w m s ↔ ∀ c, HasOrderWithLeadingTerm ((S c).T w) m (s c) ∧ ∀ i, s c i ∈ GeneratorSpanPower (m + 1)) ∧ ∀ m δ, δ ∈ L.D m ↔ (∃ w, HasOrderWithLeadingTerm ((S 0).T w) m δ) ∧ ∀ i, δ i ∈ GeneratorSpanPower (m + 1) := by
  obtain ⟨A, L, ψ, k, cψ, ck, hG, kk, kz, kκ⟩ := ca p X M hg
  obtain ⟨R, cR, hR⟩ := exists_continuous_family_lift_of_isFreeProPOn (z := X.z) X.fr A.pro
  obtain ⟨J, cJ, hJ⟩ := exists_continuous_family_lift_of_isFreeProPOn (z := A.z) A.fr X.pro
  obtain ⟨r, cr, hr⟩ : ∃ r : X.Q →* A.Q, Continuous r ∧ ∀ i, r (X.z (M.e i)) = Sum.elim (k ∘ M.B.z) 1 i :=
    ⟨R (Sum.elim (k ∘ M.B.z) 1 ∘ M.e.symm), cR.comp (.prodMk_right _), fun i => by simp [hR]⟩
  obtain ⟨ι, cι, hι⟩ : ∃ ι : A.Q →* X.Q, Continuous ι ∧ ∀ i, ι (A.z (L.e i)) = M.a i := ⟨J (M.a ∘ L.e.symm), cJ.comp (.prodMk_right _), fun i => by simp [hJ]⟩
  have fz : ∀ i, M.f (M.B.z i) = X.z (M.e (.inl i)) := congrFun M.gen.1
  have rf : ∀ b, r (M.f b) = k b := continuous_hom_ext_free_generators₂ M.B.pro M.B.fr (a := r.comp M.f) (cr.comp M.con.2.1) ck fun i => (congrArg r (fz i)).trans (hr _)
  have rζ : ∀ c, r (M.ζ c) = 1 := by
    rw [M.gen.2.1]
    exact Fin.cases r.map_one fun c => hr _
  have ra : ∀ j, r (M.a j) = A.z (L.e j) := fun j => (hr _).trans (kz j)
  have rι : ∀ y, r (ι y) = y := continuous_hom_ext_free_generators₂ A.pro A.fr (a := r.comp ι) (b := .id _) (cr.comp cι) continuous_id fun i => by
    obtain ⟨i, rfl⟩ := L.e.surjective i
    exact (congrArg r (hι i)).trans (ra i)
  have hq : M.q = ι.comp r := MonoidHom.ext (continuous_hom_ext_free_generators₂ X.pro X.fr M.con.2.2.2 (cι.comp cr) fun i => by
    rw [M.gen.2.2.2, MonoidHom.comp_apply]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      rw [ra, hι]
    · obtain ⟨i | i, rfl⟩ := M.e.surjective i
      · obtain ⟨i | i, rfl⟩ := M.N.e.surjective i
        · exact absurd ⟨_, rfl⟩ h
        · have : k (M.N.x i.succ) = 1 := kk.ge (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨_, i.succ_ne_zero, rfl⟩))
          rw [hr, Sum.elim_inl, Function.comp_apply, ← M.N.gen, this, map_one]
      · rw [hr, Sum.elim_inr, Pi.one_apply, map_one])
  have ks : ∀ y, ∃ b, k b = y := mem_closed_subgroup_of_frame_generators k.range (isCompact_range ck).isClosed fun i => by
    obtain ⟨i, rfl⟩ := L.e.surjective i
    exact ⟨_, kz i⟩
  choose τ hτ using fun c a => (M.lop a c).2
  replace hτ : ∀ c a, X.κ a (M.ζ c) = M.f (τ c a) * M.ζ c := fun c a => by rw [hτ, inv_mul_cancel_right]
  have h : ∀ c, Continuous (ψ : X.E →* A.E) ∧ (Continuous fun a => r (X.κ a (M.ζ c))) ∧ ∀ a b, r (X.κ (a * b) (M.ζ c)) = A.κ ((ψ : X.E →* A.E) a) (r (X.κ b (M.ζ c))) * r (X.κ a (M.ζ c)) :=
    fun c => ⟨cψ, cr.comp (X.con.2.2.comp (.prodMk_left _)), fun a b => by
      rw [map_mul, MulAut.mul_apply, hτ c b, map_mul, map_mul, map_mul, ← M.auxiliaryFullCondition.1, rf, rf, rζ, mul_one, kκ]; rfl⟩
  let S : ∀ c, equivariantSurjection X (syA L.e ψ _ (h c)) := fun c => ⟨.id _, {y | ∃ b, y = (M.ζ c)⁻¹ * M.f b * M.ζ c}, r, cr, fun _ => id, by
    rintro a _ ⟨b, rfl⟩
    refine ⟨⟨(τ c a)⁻¹ * M.B.κ (M.φ a) b * τ c a, by simp [hτ, M.auxiliaryFullCondition.1, mul_assoc]⟩, ?_⟩
    show _ = (r _)⁻¹ * A.κ (ψ a) _ * (r _)⁻¹⁻¹
    simp [← M.auxiliaryFullCondition.1, rf, rζ, kκ], fun y => (ks y).elim fun b e => ⟨_, ⟨b, rfl⟩, by simp [rf, rζ, e]⟩⟩
  let S₁ : equivariantSurjection X A := ⟨ψ, M.f.range, r, cr, fun _ m => hG.le m, by
    rintro a _ ⟨b, rfl⟩
    exact ⟨⟨_, M.auxiliaryFullCondition.1 a b⟩, by rw [← M.auxiliaryFullCondition.1, rf, rf, kκ]; rfl⟩, fun y => let ⟨b, e⟩ := ks y; ⟨_, ⟨b, rfl⟩, (rf b).trans e⟩⟩
  have q1 : ∀ c w m (δ : HandleIndex M.N.g → HandleFreeAlgebra p M.N.g), (∀ i, ∀ F : X.F, IsKilledByIteratedDifferences ⊤ (m + 2) F → ev w (F ∘ M.q) ((M.ζ c)⁻¹ * M.a i * M.ζ c) =
      (FreeAlgebra.lift ℚ_[p] (fun j => (MonoidAlgebra.of ℚ_[p] X.Q (M.a j) - 1)) (δ i)).coeff.sum fun y r => r • F y) ↔ HasOrderWithLeadingTerm ((S c).T w) m δ := fun c w m δ => by
    refine (forall_congr' fun i => ?_).trans (forall_comm.trans (forall_congr' fun _ => forall_comm))
    have := leading_term_pairing_through_quotient (S c) ι cι rι (A.z ∘ L.e) w (m + 2) ((M.ζ c)⁻¹ * M.a i * M.ζ c) ⟨_, by rw [fz]⟩ (δ i)
    rw [show (S c).r ((M.ζ c)⁻¹ * M.a i * M.ζ c) = A.z (L.e i) from show r _ = _ by simp [rζ, ra]] at this
    simp only [Function.comp_apply, hι] at this
    rw [hq]
    exact this
  have q2 : ∀ w m (δ : HandleIndex M.N.g → HandleFreeAlgebra p M.N.g), HasOrderWithLeadingTerm ((S 0).T w) m δ ↔ HasOrderWithLeadingTerm (S₁.T w) m (FreeAlgebra.lift ℚ_[p] (FreeAlgebra.ι ℚ_[p] ∘ L.e) ∘ δ ∘ L.e.symm) := fun w m δ => by
    rw [← q1]
    refine ((forall_congr' fun i => ?_).trans L.e.forall_congr_right).trans (forall_comm.trans (forall_congr' fun _ => forall_comm))
    have := leading_term_pairing_through_quotient S₁ ι cι rι (A.z ∘ L.e) w (m + 2) (M.a i) ⟨_, fz _⟩ (δ i)
    rw [show S₁.r (M.a i) = A.z (L.e i) from ra i] at this
    simp only [Function.comp_apply, hι] at this
    rw [hq, show M.ζ 0 = 1 from congrFun M.gen.2.1 0, inv_one, one_mul, mul_one, Function.comp_apply, Function.comp_apply, L.e.symm_apply_apply, ← AlgHom.comp_apply,
      show AlgHom.comp _ _ = FreeAlgebra.lift ℚ_[p] (fun j => MonoidAlgebra.of ℚ_[p] A.Q (A.z (L.e j)) - 1) from FreeAlgebra.hom_ext (funext fun j => by simp)]
    exact this
  refine ⟨A, L, ψ, r, h, S, ⟨ψ.bijective, hG, (congrArg MonoidHom.ker (MonoidHom.ext rf)).trans kk, ra, rζ, fun a b => (S₁.eq a _ ⟨b, rfl⟩).2, ι, cι, hq, rι⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun w m s => forall_congr' fun c => ?_, fun m δ => and_congr ?_ ⟨fun a i => ?_, fun a i => freeAlgebra_lift_mem_span_pow _ (a _)⟩⟩
  · rw [← q1, forall_and, and_comm]
  · simp only [q2]
    exact (S₁.sur ψ.symm (fun e m => hG.ge (by simpa using m)) ψ.apply_symm_apply).exists
  · have := freeAlgebra_lift_mem_span_pow L.e.symm (a (L.e i))
    rwa [Function.comp_apply, Function.comp_apply, L.e.symm_apply_apply, ← AlgHom.comp_apply, show AlgHom.comp _ _ = AlgHom.id ℚ_[p] (HandleFreeAlgebra p M.N.g) from FreeAlgebra.hom_ext (funext fun j => by simp)] at this
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
