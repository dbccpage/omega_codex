import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.StableSubspace
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.PeriodVanishing.Eigenvector
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.Intertwiners
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.LatticeTransfer.MatrixMap

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {τ : Au l → ConstantPreservingAut₃ Ω F} {T : PicardTorsionBasis l Ω F}
  {k₀ k : FinitePadicSubfield l} {Λ : Lw b a ε k} {C : Cy l (Au l) Λ.E.toSv.Z} {M : GaussModel b F} (c : Lc τ T Λ M)
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem q4_pi (h : Λ.IsCompatibleCyclotomicDatum k₀ C) {W : Type} [AddCommGroup W] [Module ℚ_[l] W] [FiniteDimensional ℚ_[l] W] {g : Au l → End ℚ_[l] W} (ψ : W →ₗ[ℚ_[l]] c.S.Z) (fu : C.AttainsHomBound g)
    (e : ∀ σ ∈ C.H, ψ ∘ₗ g σ = c.S.V.g σ ∘ₗ ψ) (x : W) : c.S.V.π (ψ x) = ((ε : ℤ) * l) ^ Λ.f • ψ x := by
  obtain ⟨bj, j, hj, li⟩ := fu
  have H : ∀ σ, IsIsometryFixingField k σ → σ ∈ C.H := fun σ => (h.2.2 σ).1.2
  have d := (Pf.hD2 l Ω κ F b M k c.r c.S.D c.S.K τ c.S.C c.X).1
  refine sub_eq_zero.1 ((Pf.hC2 l Λ.f c.r k Λ.ρ Λ.R c.S.K Λ.P c.S.D c.S.C c.S.V _).2
    (fun n => (d n).imp fun δ hδ => ⟨hδ.1, fun y hy hn => (hδ.2 y hy hn).1⟩) fun p => ?_)
  have pe : Λ.P.IsPeriod₂ g ((c.S.V.lg p).comp ψ.toAddMonoidHom) := fun y => by
    obtain ⟨h1, h2, h3⟩ := (c.S.V.pe p).1 (ψ y)
    refine ⟨h1, fun r => ?_, fun σ hσ => ?_⟩
    · exact (congrArg (c.S.V.lg p) (ψ.map_smul r y)).trans (h2 r)
    · exact (congrArg (c.S.V.lg p) (LinearMap.congr_fun (e σ (H σ hσ)) y)).trans (h3 σ hσ)
  have key := period_frobenius_eigenvector Pf.hC3 Pf.hBd Pf.hG4 Λ.E Λ.Y g j (fun σ hσ => bj σ (H σ hσ))
    (fun i σ hσ => (hj i σ (H σ hσ)).trans (congrArg (· ∘ₗ j i) ((h.2.2 σ).2.2.1 (H σ hσ)))) li (Fintype.card_fin _).ge _ pe x
  rw [map_sub, map_zsmul, ((c.S.V.pe p).2 _).1]
  exact sub_eq_zero.2 key
theorem q4_eq {σ : Au l} (hσ : IsIsometryFixingField k σ) (v : c.U) : ∃ h : ms T (τ σ) v ∈ c.U, c.ι ⟨_, h⟩ = c.S.V.g σ (c.ι v) := by
  have i := (Pf.hK1 l Λ.f c.r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ c.S c.X c.ok.2.2.1).1 σ _ _ hσ (c.ok.2.1 v)
  have e : (Pic.push (τ σ) ∘ fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) = fun n : ℕ => T.b (((l : ℚ_[l]) ^ n)⁻¹ • ms T (τ σ) v) :=
    funext fun n => (torsionBasisMatrixStatement_holds l Ω F T _ _).trans (congrArg T.b (map_smul _ _ _))
  rw [e] at i
  have h : ms T (τ σ) v ∈ c.U := (c.ok.1 _).2 fun n => (i n).1
  exact ⟨h, sequence_lift_unique c.X (c.ok.2.1 ⟨_, h⟩) i⟩
theorem q4_inj (v : c.U) (h : c.ι v = 0) : v.1 = 0 := eq_zero_of_torsion_points_eq_zero T _ fun n => by
  obtain ⟨m, e⟩ := c.ok.2.1 v n
  rw [h] at e
  exact congrArg Subtype.val (c.X.cls.1 (e.symm.trans (map_zero c.X.io).symm))
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem q4_mem (h : Λ.IsCompatibleCyclotomicDatum k₀ C) {W : Type} [AddCommGroup W] [Module ℚ_[l] W] [FiniteDimensional ℚ_[l] W] {g : Au l → End ℚ_[l] W} (ψ : W →ₗ[ℚ_[l]] Fin T.w → ℚ_[l])
    (fu : C.AttainsHomBound g) (e : ∀ σ ∈ C.H, ψ ∘ₗ g σ = ms T (τ σ) ∘ₗ ψ) (x : W) : ψ x ∈ c.U := by
  have e' : ∀ σ, IsIsometryFixingField k σ → ∀ y, ψ (g σ y) = ms T (τ σ) (ψ y) := fun σ hσ y => LinearMap.congr_fun (e σ ((h.2.2 σ).1.2 hσ)) y
  obtain ⟨k', hk⟩ := Pf.hM9 l Ω κ F b M k τ c.X.pl.1.1
  obtain ⟨le, -, m9⟩ := hk k' le_rfl
  have dn : ∀ σ, IsIsometryFixingField k' σ → IsIsometryFixingField k σ := fun σ s => ⟨s.1, fun z hz => s.2 z (le hz)⟩
  replace m9 := m9 fun σ s => c.ok.2.2.1 σ (dn σ s)
  have c2 := fun y => (Pf.hC2 l Λ.f 0 k Λ.ρ Λ.R Λ.E.K Λ.P Λ.E.D Λ.E.C Λ.E.V y).1
  have tb : ∀ σ, IsIsometryFixingField k σ → ∀ (r : ℚ_[l]) y, T.b (r • ψ (g σ y - y)) = Pic.push (τ σ) (T.b (r • ψ y)) - T.b (r • ψ y) := fun σ s r y => by
    rw [map_sub, smul_sub, map_sub, e' σ s, torsionBasisMatrixStatement_holds l Ω F T, LinearMap.map_smul]
  have := q4_top C fu (c.U.comap ψ) (fun σ s y hy => ?_) fun j hj z => ?_
  · have hx : x ∈ c.U.comap ψ := this ▸ Submodule.mem_top
    exact hx
  · have s' := (h.2.2 σ).1.1 s
    show ψ (g σ y) ∈ c.U
    rw [e' σ s']
    exact (q4_eq c s' ⟨_, hy⟩).1
  · have jq : ∀ σ, IsIsometryFixingField k σ → ∀ y, j (g σ y - y) = Λ.E.V.g σ (j y) - j y := fun σ s y => by
      have H := (h.2.2 σ).1.2 s
      rw [map_sub, ← (h.2.2 σ).2.2.1 H]
      exact congrArg (· - j y) (LinearMap.congr_fun (hj σ H) y)
    refine LinearMap.ext fun y => c2 (j y) ⟨k', fun σ' s' _ => sub_eq_zero.1 ((jq σ' (dn σ' s') y).symm.trans (c2 _ ⟨k', fun σ s i => ?_⟩))⟩
    refine sub_eq_zero.1 ((jq σ i.1 _).symm.trans (z _ ((c.ok.1 _).2 fun n => ?_)))
    rw [tb σ i.1, tb σ' (dn σ' s')]
    exact (m9 σ σ' _ s').2 ⟨s, i.2⟩ (m9 σ σ' _ s').1
end
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem q4_holds : ProPGrothendieck.AbsoluteGenusZero.N.Q4 := by
  intro l _ Ω κ F _ _ _ _ b a ε k₁ τ T _ _ _ k₀ k Λ C M c h
  refine ⟨fun W _ _ _ g ψ fu e x => ⟨q4_mem c h ψ fu e x, fun z => ?_⟩, fun W _ _ _ g ψ fu e x => q4_pi c h ψ fu e x⟩
  obtain ⟨n, u, u', N, bl⟩ := c.ok.2.2.2
  obtain ⟨_, _, _, J, J', h1, h2, -⟩ := Pf.hU4 l Λ.f c.r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ c.S c.X n u u' N bl
  have N0 : (N : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (bl (c.X.w 0).1).1.1.ne'
  have pi := q4_pi c h (c.ι ∘ₗ ψ.codRestrict c.U (q4_mem c h ψ fu e)) fu (fun σ s => LinearMap.ext fun y => by
    obtain ⟨m, hm⟩ := q4_eq c ((h.2.2 σ).1.1 s) ⟨ψ y, q4_mem c h ψ fu e y⟩
    exact (congrArg c.ι (Subtype.ext (LinearMap.congr_fun (e σ s) y))).trans hm) x
  have h3 : N • c.ι ⟨ψ x, q4_mem c h ψ fu e x⟩ = 0 := (h2 _ pi).trans (Finset.sum_eq_zero fun s _ =>
    (congrArg (J' s) (z (J s ∘ₗ c.ι) (Submodule.subset_span (AddSubgroup.subset_closure
      ⟨J s, AddSubgroup.subset_closure ⟨_, _, (h1 s).2.2.1⟩, rfl⟩)))).trans (map_zero _))
  rw [← Nat.cast_smul_eq_nsmul ℚ_[l]] at h3
  exact q4_inj c _ ((smul_eq_zero.1 h3).resolve_left N0)
end ProPGrothendieck.AbsoluteGenusZero.N
