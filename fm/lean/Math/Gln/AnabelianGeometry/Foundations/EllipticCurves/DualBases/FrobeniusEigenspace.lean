import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.PolynomialAction
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem aeval_apply_eq_eval_smul_of_eigenvector₃ {A : Type} [AddCommGroup A] (g : A →+ A) (κ0 : ℤ) (x : A) (hx : g x = κ0 • x) (c : Polynomial ℤ) :
    Polynomial.aeval (g.toIntLinearMap : Module.End ℤ A) c x = c.eval κ0 • x := by
  induction c using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, Polynomial.eval_add, add_smul]
  | monomial m a ih =>
    have e : (Polynomial.C a * Polynomial.X ^ (m + 1) : Polynomial ℤ) = (Polynomial.C a * Polynomial.X ^ m) * Polynomial.X := by ring
    rw [e]
    generalize Polynomial.C a * Polynomial.X ^ m = p at ih ⊢
    rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]
    have hg : (g.toIntLinearMap : Module.End ℤ A) x = κ0 • x := hx
    rw [hg, map_zsmul, ih, Polynomial.eval_mul, Polynomial.eval_X, smul_smul, mul_comm]

theorem eq_zero_of_zsmul_eq_zero_padic_module₂ {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (m : ℤ) (hm : m ≠ 0) (v : V) (h : m • v = 0) : v = 0 := by
  have : (m : ℚ_[l]) • v = 0 := by rw [Int.cast_smul_eq_zsmul]; exact h
  exact (smul_eq_zero.1 this).resolve_left (by exact_mod_cast hm)

theorem pow_two_mul_ne_unit_mul_pow {l f : ℕ} (hl : 1 < l) (hf : 0 < f) (ε : ℤˣ) : ((l : ℤ) ^ (2 * f)) ≠ ((ε : ℤ) * l) ^ f := by
  intro h
  have := congrArg Int.natAbs h
  rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast, Int.isUnit_iff_natAbs_eq.1 ε.isUnit, one_mul] at this
  have h2 : l ^ f < l ^ (2 * f) := Nat.pow_lt_pow_right hl (by omega)
  omega

section U4F
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C} {a : κ} {ε : ℤˣ} {E : El P b a ε} {B : Type} [NormedField B] [Algebra κ B] {Y : TiltedEllipticCover E B}

theorem hasCoordsIn_fixed_of_coords_fixed (U : TiltedModelCover X Y) (i : Fin M.n) (σ : Au l) (s : ConstantPreservingAut₃ B (U.L i))
    (hs : ∀ x, s.σ (algebraMap _ _ (M.red i x)) = algebraMap _ (U.L i) (M.red i ((τ σ).σ x)))
    {uu : PtL a (M.Fb i)} {x0 x1 : F} (hco : HasAffineCoordinates₂ uu (M.red i x0) (M.red i x1)) (h0 : (τ σ).σ x0 = x0) (h1 : (τ σ).σ x1 = x1) :
    HasCoordsIn₂ {z | s.σ z = z} (U.up i uu) := by
  obtain ⟨hn, rfl⟩ := hco
  have ha := (U.xt.1 i).2.2.2.2.2.2.2.2 a
  obtain ⟨hn', e⟩ := LtL_existsEquivariantCorrespondence_im_some (algebraMap (M.Fb i) (U.L i)) ha hn
  intro x y hxy
  rw [TiltedModelCover.up, e] at hxy
  obtain ⟨rfl, rfl⟩ := coordinates_unique hxy ⟨hn', rfl⟩
  refine ⟨?_, ?_⟩
  · show s.σ _ = _
    rw [hs, h0]
  · show s.σ _ = _
    rw [hs, h1]

set_option maxHeartbeats 1000000 in
theorem smul_eq_sum_comp_of_frobenius_eigenvector (hB3 : B3) (hY1 : Y1) (hX2 : X2) (hU0 : U0) (hC3 : C3) (hG4 : G4) (σ : Au l) (hσ : IsIsometryFixingField k σ)
    (hσF : ∀ c : ℂ_[l], ‖c‖ ≤ 1 → ‖σ c - c ^ l ^ (2 * f)‖ < 1) (U : TiltedModelCover X Y) {n : Fin M.n → ℕ}
    {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ}
    (hD : ∀ i, IsDualBasisOfMaps a Set.univ Set.univ (u i) (u' i) N) (J : (Σ i, Fin (n i)) → CoverHom E S)
    (J' : (Σ i, Fin (n i)) → E.toSv.Z →ₗ[ℚ_[l]] S.Z) (hJ : ∀ s, IsInducedByPoint X E s.1 (u' s.1 s.2) (J s))
    (hJ' : ∀ s z m, U.mu (J' s z) m = Pi.single s.1 (pl _ (U.up s.1 (u s.1 s.2)) (Y.β z m)))
    (hπJ' : ∀ s w, S.V.π (J' s w) = J' s (E.V.π w))
    (hfix : ∀ i c, ∃ x : Fin 4 → F, (∀ q, (τ σ).σ (x q) = x q) ∧ HasAffineCoordinates₂ (u i c) (M.red i (x 0)) (M.red i (x 1)) ∧
      HasAffineCoordinates₂ (u' i c) (M.red i (x 2)) (M.red i (x 3))) :
    ∀ z, S.V.π z = (((ε : ℤ) * l) ^ f) • z → N • z = ∑ s, J' s (J s z) := by
  have keyZ : ∀ (Z : Type) [AddCommGroup Z] (_ : Module ℚ_[l] Z) (π : Z ≃ₗ[ℚ_[l]] Z) (y : (Σ i, Fin (n i)) → Z) (c : ℤ) (z : Z),
      (∀ s, π (y s) = c • y s) → π z = c • z → ∃ d : Z,
      (∀ i (μ : Z → Pic B (U.L i)), (∀ v w, μ (v + w) = μ v + μ w) → μ d = N • μ z - ∑ s, μ (y s)) ∧
      ∀ (C : Polynomial ℤ) (m : ℕ), C.eval c ≠ 0 → (m : ℤ) ≠ c →
        π (Polynomial.aeval (π.toLinearMap.toAddMonoidHom.toIntLinearMap : Module.End ℤ Z) C d) =
          m • Polynomial.aeval (π.toLinearMap.toAddMonoidHom.toIntLinearMap : Module.End ℤ Z) C d → N • z = ∑ s, y s := by
    intro Z _ _ π y c z hy hz
    obtain ⟨d, hd⟩ : ∃ d : Z, d = N • z - ∑ s, y s := ⟨_, rfl⟩
    have hπd : π d = c • d := by
      rw [hd, map_sub, map_nsmul, map_sum, hz, smul_sub, Finset.smul_sum, smul_comm N c z]
      congr 1
      exact Finset.sum_congr rfl fun s _ => hy s
    refine ⟨d, fun i μ hμ => ?_, fun C m hC0 hm h1 => ?_⟩
    · rw [hd]
      exact (map_sub (AddMonoidHom.mk' μ hμ) _ _).trans (congrArg₂ (fun v w : Pic B (U.L i) => v - w)
        (map_nsmul (AddMonoidHom.mk' μ hμ) N z) (map_sum (AddMonoidHom.mk' μ hμ) y Finset.univ))
    · have hev := aeval_apply_eq_eval_smul_of_eigenvector₃ π.toLinearMap.toAddMonoidHom c d hπd C
      rw [hev, map_zsmul, hπd, smul_comm (C.eval c) c d] at h1
      have h2 : ((m : ℤ) - c) • (C.eval c • d) = 0 := by
        rw [sub_smul, sub_eq_zero, natCast_zsmul]
        exact h1.symm
      have h3 := eq_zero_of_zsmul_eq_zero_padic_module₂ (l := l) _ (sub_ne_zero.2 hm) _ h2
      have h4 := eq_zero_of_zsmul_eq_zero_padic_module₂ (l := l) _ hC0 _ h3
      rw [hd, sub_eq_zero] at h4
      exact h4
  have key : ∀ (Q : Type) [AddCommGroup Q] (G : AddSubgroup Q) (_ : Module ℚ_[l] (CompatibleDivisionSequences l G)) (π : CompatibleDivisionSequences l G ≃ₗ[ℚ_[l]] CompatibleDivisionSequences l G) (y : (Σ i, Fin (n i)) → CompatibleDivisionSequences l G) (c : ℤ) (z : CompatibleDivisionSequences l G),
      (∀ s, π (y s) = c • y s) → π z = c • z → ∃ d : CompatibleDivisionSequences l G,
      (∀ i (μ : CompatibleDivisionSequences l G → Pic B (U.L i)), (∀ v w, μ (v + w) = μ v + μ w) → μ d = N • μ z - ∑ s, μ (y s)) ∧
      ∀ (C : Polynomial ℤ) (m : ℕ), C.eval c ≠ 0 → (m : ℤ) ≠ c →
        π (Polynomial.aeval (π.toLinearMap.toAddMonoidHom.toIntLinearMap : Module.End ℤ (CompatibleDivisionSequences l G)) C d) =
          m • Polynomial.aeval (π.toLinearMap.toAddMonoidHom.toIntLinearMap : Module.End ℤ (CompatibleDivisionSequences l G)) C d → N • z = ∑ s, y s :=
    fun Q _ G md => keyZ (CompatibleDivisionSequences l G) md
  have key0 : ∀ (Q Q' : Type) [AddCommGroup Q] [AddCommGroup Q'] (G : AddSubgroup Q) (G' : AddSubgroup Q')
      (_ : Module ℚ_[l] (CompatibleDivisionSequences l G)) (_ : Module ℚ_[l] (CompatibleDivisionSequences l G')) (j : CompatibleDivisionSequences l G' →ₗ[ℚ_[l]] CompatibleDivisionSequences l G) (c : ℤ) (x : CompatibleDivisionSequences l G'),
      j (c • x) = c • j x := fun Q Q' _ _ G G' _ _ j c x => map_zsmul j c x
  intro z hz
  have hl : 1 < l := (Fact.out : l.Prime).one_lt
  have hf : 0 < f := P.ul.2.1
  refine Exists.elim (hY1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U σ hσ hσF) fun s hs => ?_
  have hs1 := hs.1
  have hs2 := hs.2
  have hEπ := frobenius_eq_pow_smul hC3 hG4 E Y
  refine Exists.elim (key _ (S.C.toCe.G 1) S.md S.V.π (fun s => J' s (J s z)) (((ε : ℤ) * l) ^ f) z
    (fun s => (hπJ' s (J s z)).trans ((congrArg (fun w => J' s w) (hEπ (J s z))).trans
      (key0 _ _ (S.C.toCe.G 1) (E.toSv.C.toCe.G 1) S.md E.toSv.md (J' s) _ (J s z)))) hz) fun d hd => ?_
  have hdμ := hd.1
  have hfin := hd.2
  have hmu : ∀ m i, U.mu d m i = N • U.mu z m i - ∑ c, pl _ (U.up i (u i c)) (pu _ (U.up i (u' i c)) (U.mu z m i)) := by
    intro m i
    refine (hdμ i (fun w => U.mu w m i) (fun v w => congrFun (mu_add₃ U v w m) i)).trans ?_
    beta_reduce
    rw [Fintype.sum_sigma, Finset.sum_eq_single i]
    · congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hJ', Pi.single_eq_same,
        ((hU0 l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i (u' i c)).2.2 _ (hJ ⟨i, c⟩)).2 z m]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hJ', Pi.single_eq_of_ne (Ne.symm hi')]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hB : ∀ i, ∃ cp : Polynomial ℤ, cp.eval (((ε : ℤ) * l) ^ f) ≠ 0 ∧ ∀ x ∈ P0 B (U.L i),
      Polynomial.aeval ((Pic.push (s i)).toIntLinearMap : Module.End ℤ _) cp
        (N • x - ∑ c, pl _ (U.up i (u i c)) (pu _ (U.up i (u' i c)) x)) = 0 := by
    intro i
    have hXt := U.xt.1 i
    have hDb := hX2 l κ (M.Fb i) B (U.L i) a ε (n i) N (u i) (u' i) (U.up i) hXt E.ok.2.1 (fun w => rfl) (hD i)
    have hRt : ∀ c, HasCoordsIn₂ {z | (s i).σ z = z} ((U.up i ∘ u i) c) ∧ HasCoordsIn₂ {z | (s i).σ z = z} ((U.up i ∘ u' i) c) := by
      intro c
      obtain ⟨x, hx, h01, h23⟩ := hfix i c
      exact ⟨hasCoordsIn_fixed_of_coords_fixed U i σ (s i) (hs1 i).2 h01 (hx 0) (hx 1), hasCoordsIn_fixed_of_coords_fixed U i σ (s i) (hs1 i).2 h23 (hx 2) (hx 3)⟩
    obtain ⟨cp, h0, hcp⟩ := hB3 l κ (M.Fb i) B (U.L i) hXt a ε f (n i) N (U.up i ∘ u i) (U.up i ∘ u' i) (s i) E.ok.2.1 hf hDb
      (hs1 i).1 hRt
    exact ⟨cp, h0, hcp⟩
  refine Exists.elim (Classical.axiomOfChoice hB) fun cp hcp' => ?_
  have hcp0 := fun i => (hcp' i).1
  have hcp := fun i => (hcp' i).2
  refine Exists.elim (⟨_, rfl⟩ : ∃ C : Polynomial ℤ, C = ∏ i, cp i) fun C hC => ?_
  have hC0 : C.eval (((ε : ℤ) * l) ^ f) ≠ 0 := by
    rw [hC, Polynomial.eval_prod]; exact Finset.prod_ne_zero_iff.2 fun i _ => hcp0 i
  refine hfin C (l ^ (2 * f)) hC0 (by rw [Nat.cast_pow]; exact pow_two_mul_ne_unit_mul_pow hl hf ε) ((hs2 _).2 (funext fun m => funext fun i =>
    (mu_aeval_eq_aeval_push U i (s i) (fun w m => ((hs2 w).1 m i).2) C d m).trans ?_))
  show _ = (0 : Pic B (U.L i))
  rw [hC, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    map_mul, Module.End.mul_apply, hmu, hcp i _ ((hs2 z).1 m i).1, map_zero]
end U4F
end PadicSections.G.LocalCurveModels
