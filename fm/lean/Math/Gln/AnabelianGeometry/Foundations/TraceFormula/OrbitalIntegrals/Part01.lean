import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part04
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.CongruenceGroup
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {X : Ce ka K} {Om : Type} [Field Om] {k : ℕ}

theorem charpoly_smul_comp₂ (s : K) (M : Matrix (Fin k) (Fin k) K) : (s • M).charpoly.comp (C s * Polynomial.X) = C s ^ k * M.charpoly := by
  have h := (compRingHom (C s * Polynomial.X)).map_det (s • M).charmatrix
  rw [coe_compRingHom_apply] at h
  have e : (compRingHom (C s * Polynomial.X)).mapMatrix (s • M).charmatrix = C s • M.charmatrix := by
    ext1 i j
    by_cases hij : i = j
    · subst hij; simp [mul_sub]
    · simp [charmatrix_apply_ne _ _ _ hij]
  rw [charpoly, h, e, det_smul, Fintype.card_fin, charpoly]

theorem val_scalar_mul_eq_smul (s : Kˣ) (γ : GL (Fin k) K) : (sc k s * γ).val = (s : K) • γ.val := by
  simp [sc, smul_eq_diagonal_mul]

theorem irreducible_charpoly_scalar_mul (s : Kˣ) {γ : GL (Fin k) K} (h : Irreducible γ.val.charpoly) : Irreducible (sc k s * γ).val.charpoly := by
  have := s.invertible
  rw [← MulEquiv.irreducible_iff (algEquivCMulXAddC (s : K) 0), val_scalar_mul_eq_smul]
  have e : algEquivCMulXAddC (s : K) 0 ((s : K) • γ.val).charpoly = C (s : K) ^ k * γ.val.charpoly := by
    rw [← charpoly_smul_comp₂]; simp [comp_eq_aeval]
  rw [e]
  exact (irreducible_isUnit_mul ((isUnit_C.2 s.isUnit).pow k)).2 h

theorem commute_baseChange_scalar (s : Kˣ) (g : G X k) : Commute (io X (sc k s)) g := by
  rw [io_sc_eq_sc_map]; exact scalar_mul_comm_gl _ _

theorem sc_pow₂ (s : Kˣ) (n : ℕ) : sc k (s ^ n) = sc k s ^ n := map_pow _ _ _

theorem ox_central_mul {z : G X k} (hz : ∀ g, Commute z g) (x N δ) (Φ : G X k → Om) :
    LocalOrbitalSum X x N δ (fun δ => Φ (z * δ)) = LocalOrbitalSum X x N (z * δ) Φ := by
  have e : TwistedCentralizer₂ X (z * δ) = TwistedCentralizer₂ X δ := congrArg Subgroup.closure (Set.ext fun c => by
    simp only [Set.mem_ofPred_eq]
    rw [← mul_assoc, ← (hz c).eq, mul_assoc, mul_assoc, mul_right_inj])
  have e' : lo X x N (z * δ) Φ = lo X x N δ fun δ => Φ (z * δ) := funext fun c => by
    simp only [lo]
    rw [← mul_assoc, ← (hz _).eq]; simp only [mul_assoc]
  let F (Z : Subgroup (G X k)) (f : G X k ⧸ Kb X x N → Om) : Om :=
    os (Subgroup.closure {c : Z | ∃ g, g⁻¹ * c.1 * g ∈ Kb X x 0}) f
  exact (congrArg₂ F e e').symm

theorem isBiinvariantCompactSupport_central_mul {z : G X k} (hz : ∀ g, Commute z g) {x N} {Φ : G X k → Om} (h : IsBiinvariantCompactSupport X x N Φ) : IsBiinvariantCompactSupport X x N fun δ => Φ (z * δ) := by
  obtain ⟨h1, T, hT⟩ := h
  refine ⟨fun u c hc => ⟨?_, ?_⟩, T.image (z⁻¹ * ·), fun u hu => ?_⟩
  · show Φ _ = Φ _
    rw [← mul_assoc, (hz c).eq, mul_assoc, (h1 _ c hc).1]
  · show Φ _ = Φ _
    rw [← mul_assoc, (h1 _ c hc).2]
  · obtain ⟨t, ht, h⟩ := hT _ hu
    exact ⟨_, Finset.mem_image_of_mem _ ht, by simpa [mul_assoc] using h⟩

theorem orbitalIntegral_zeroth_lemma_of_norm : Lo.Nrm → E0 → ClosureApproximationDescent → TwistedClassNorms → OrbitalSumFiniteness → CloseNormsCloseTwistedClasses → L0 := fun _ _ _ _ _ _ ka K _ _ _ X Om _ _ k _ _ x N Φ' Φ s h => by
  have hz : ∀ g : G (one ka K) k, Commute (sc k (s ^ X.n)) g := scalar_mul_comm_gl _
  refine ⟨isBiinvariantCompactSupport_central_mul (commute_baseChange_scalar s) h.1, isBiinvariantCompactSupport_central_mul hz h.2.1, fun γ hγ => ?_⟩
  obtain ⟨h1, h2⟩ := h.2.2 _ (irreducible_charpoly_scalar_mul (s ^ X.n) hγ)
  rw [ox_central_mul hz]
  refine ⟨fun δ hδ => ?_, fun h0 => ?_⟩
  · rw [ox_central_mul (commute_baseChange_scalar s)]
    refine h1 _ ⟨irreducible_charpoly_scalar_mul _ hγ, ?_, ?_⟩
    · rw [map_mul]
      exact (commute_baseChange_scalar _ _).mul_left ((commute_baseChange_scalar _ _).symm.mul_right hδ.2.1)
    · rw [TwistedNorm₃, twistedNorm_scalar_mul, map_mul, sc_pow₂, map_pow, ← hδ.2.2, TwistedNorm₃]
  · obtain ⟨δ, g, hc, hg⟩ := h2 h0
    obtain ⟨δ, rfl⟩ : ∃ η, δ = io X (sc k s) * η := ⟨_, (mul_inv_cancel_left _ _).symm⟩
    rw [map_mul] at hc hg
    refine ⟨δ, g, ?_, ?_⟩
    · have := ((commute_baseChange_scalar (s ^ X.n) _).inv_left.mul_left hc)
      rw [inv_mul_cancel_left] at this
      have := (commute_baseChange_scalar s _).inv_left.symm.mul_right this
      rwa [inv_mul_cancel_left] at this
    · rw [TwistedNorm₃, twistedNorm_scalar_mul, ← map_pow, ← sc_pow₂, _root_.mul_inv_rev, mul_assoc (io X _), (commute_baseChange_scalar _ _).eq] at hg
      simpa [mul_assoc, TwistedNorm₃] using hg
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
