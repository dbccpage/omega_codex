import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeMultiplicity.TraceLowerBound
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.ConditionalDescent
set_option autoImplicit false
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.MultiplicityBound
open UnitaryBaseChange UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.AdelicMatching UnitaryBaseChange.InertHeckeOperators
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
  {c : Finset (Pl E)} {a : EmbeddingWeights E n} {MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {MH : Rp (FiniteAdelicUnits₃ E 𝔅)} {I : Module.End ℂ MH.Y} {a₀ : ℂ} {m : ℕ}
  {s : Matrix (Fin m) (Fin m) ℂ} {A : Arc (E := E) 𝔅 (2 * n + 1)} {W : UnitaryTraceComparison.Half E} {Pi : Cusp E (Fin (2 * n + 1))}
  {ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ} {z : NonsplitPlace E → Fin n → ℂˣ} {N₀ : Submodule ℂ MH.Y} {k : Module.End ℂ MH.Y}
  {e : Fin m → MH.Y →ₗ[ℂ] MH.Y}
  {u : Pl E} {hu : u ∉ Z.SB} {L : FrameLevel₂ Z} {S : Finset (Pl E)} {T : Finset (NonsplitPlace E)}
set_option maxHeartbeats 800000 in
theorem cl3m (C : Cx Z c a MG MH I a₀ s W Pi ρ z N₀ k e A) (U : IsotypicTraceSetup (Z := Z) a MG MH W Pi ρ z c u hu L S T)
    {r : ℕ} (N : Fin r → Submodule ℂ MG.Y) (hN : ∀ i, IsIrreducibleSubrepresentation MG (N i)) (ind : iSupIndep N)
    (hρ : ∀ i w, cP w ≠ w → IsSplitLocalComponent₂ MG (N i) w (ρ w)) (σ : Fin r → ∀ v : NonsplitPlace E, Rp (LocalOddUnitary n v.1))
    (hσ : ∀ i v, IsInertLocalComponent Z MG (N i) v.2 (σ i v) ∧ AutomorphicRepresentationsGL.Fixes (σ i v) (UnitaryLift.OddUnitaryIntegralPoints n v.1) ∧
      Module.finrank ℂ (gen (σ i v) (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v)))) = mz (z v)) :
    ‖a₀‖ * r ≤ ‖s.trace‖ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨c1, ⟨s1, s2, s3⟩, c3⟩ := C.co U
  obtain ⟨soft, am, lm, mult, -⟩ := C.inp
  have hG := (C.trace_identity_testFunctions U).hG
  have hJ : Fin' L.U := finG (L := L) isClosed_finAdelicUnitary
  have := finiteDimensional_fx_of_admissible hG.2.1 (J := L.U) ((level_isOpen_and_isCompact L).1.preimage continuous_subtype_val)
  have := Submodule.finiteDimensional_of_le (gen_le hJ : gen MG L.U (ΛT Z T) nF (χT Z T z) ≤ _)
  have F := fixedVectors_first_clauses gi soft lm mult E n 𝔅 A Z W L T z C.hE C.hn U.lv
  have ty : ∀ i, ∀ w ∈ S, IsSplitLocalComponent₂ MG (N i) w (ρ w) := fun i w h => hρ i w (W_spl (U.SW w h))
  have Q : ∀ i, ∃ q, 1 ≤ q ∧ Module.finrank ℂ (N i ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ MG.Y) =
      q * (Module.finrank ℂ (fx (ρ u) (L.Jw u)) * ∏ w ∈ S, Module.finrank ℂ (fx (ρ w) (L.Jw w))) * ∏ v ∈ T, mz (z v) := by
    intro i
    obtain ⟨q, q1, q2⟩ := gt gi soft lm mult E n 𝔅 A Z W L T z C.hE C.hn U.lv MG (N i) hG (hN i)
      (F.1 MG (N i) hG (hN i) (fun w h => ⟨_, hρ i w (W_spl h), U.ne w h⟩) fun v hv => ⟨_, (hσ i ⟨v, hv⟩).1, Up.fixedVectors_ne_bot_mono (by
        obtain ⟨t, ht⟩ := kind_ex U.lv v hv
        rw [← (mult E n v C.hE hv C.hn).2.2.2.2.1]
        exact Subgroup.comap_mono (kind_le ht)) (Up.fixes_iff.1 (hσ i ⟨v, hv⟩).2.1)⟩) (insert u S) ρ (σ i)
      (fun w h => by
        have : w ∈ W.W := by rcases Finset.mem_insert.1 h with rfl | h; exacts [U.uW, U.SW w h]
        exact ⟨this, hρ i w (W_spl this)⟩) fun v _ => (hσ i v).1
    simp only [(hσ i _).2.2, Finset.prod_insert U.uS] at q2
    exact ⟨q, q1, q2⟩
  have du := C.pos U U.uW
  have pS : 0 < ∏ w ∈ S, Module.finrank ℂ (fx (ρ w) (L.Jw w)) := Finset.prod_pos fun w h => C.pos U (U.SW w h)
  have pT : 0 < ∏ v ∈ T, mz (z v) := Finset.prod_pos fun v _ => mz_unramifiedParameter_pos _
  obtain ⟨q0, q01, q02⟩ := Q ⟨0, hr⟩
  obtain ⟨t, ht, ne⟩ := c3 (N ⟨0, hr⟩) (hN _) (fun e => by rw [e] at q02; simp at q02; omega) (ty _)
  obtain ⟨oG, oH, aG, aH, eq⟩ := c1 t ht
  have n0 := mul_ne_zero (C.trace_identity_testFunctions U).ne (ne oG aG)
  rw [eq] at n0
  have tH : ∀ w ∈ S, IsUnitsLocalComponent MH N₀ w (ρ w) := by_contra fun h => n0 ((C.htr U s1 (s3 _) aH).2 h)
  have hρ' : ∀ w, IsUnitsLocalComponent MH N₀ w (ρ w) := fun w => by
    by_cases hw : w ∈ Z.SB
    · obtain ⟨h1, h2⟩ := Z.Conj_ne_and_conj_mem w hw
      rcases (W.spec w).1 h1 with b | b
      · exact tH w (U.SB w hw b)
      · have h3 := (Z.Conj_ne_and_conj_mem _ h2).1
        exact (harmonicCochain_statement_holds E n 𝔅 Z).2.1 _ _ _ _ _ (LocT.localComponent_units_conjPlace Z MH N₀ C.irr k C.th C.k0 h3 (cPP w) _ (tH _ (U.SB _ h2 b)))
          (Up.localComponent_unitary_unique Z hG (hN ⟨0, hr⟩) h1 (LocT.localComponent_unitary_conjPlace Z MG (N ⟨0, hr⟩) h3 (cPP w) _ (hρ ⟨0, hr⟩ _ h3)) (hρ ⟨0, hr⟩ w h1))
    · rw [C.ρ1 w hw]; exact C.rel.1 w hw
  rw [(C.htr U s1 (s3 _) aH).1 tH] at eq n0
  rw [← norm_ne_zero_iff, norm_mul, C.hnorm U hρ'] at n0
  have e1 := congrArg norm eq
  rw [norm_mul, norm_mul, C.hnorm U hρ'] at e1
  have := C.fd U u
  have lo := g_lowerM (placeFactor_splitUnitary L (W_spl U.uW)) hJ (localLevel_finite_doubleCosets L u) (fun x hx => mem_trivialAtSplitPlaces_iff.1 (nF_mem_trivialAtSplitPlaces mult C.hE C.hn (ok_of_mem_semigroup U.lv hx)) u
    (W_spl U.uW)) (C.ssG U) (isSchurIrreducible_of_irred_of_admissible (C.ρ3 u).1.2 (C.ρ3 u).2) (C.hTG U) aG (fun N' a b d =>
      exists_intertwiner_of_localComponent _ (C.ρ1 u hu ▸ (U.isoG N' a b d).1.split u hu (W_spl U.uW))) (Finset.univ.image fun i => Cl MG (N i))
      (fun c hc => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
        exact ⟨N i, hN i, rfl, ty i⟩)
  have hsum : ∑ i, Module.finrank ℂ (N i ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ MG.Y) ≤
      ∑ c ∈ Finset.univ.image (fun i => Cl MG (N i)),
        Module.finrank ℂ (c ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ MG.Y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image fun i => Cl MG (N i))
      (g := fun i => Cl MG (N i)) (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_le_sum fun c _ => ?_
    have : FiniteDimensional ℂ (c ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ MG.Y) :=
      Submodule.finiteDimensional_of_le inf_le_right
    exact sum_le (fun i => N i ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z)) (ind.mono fun i => inf_le_left) _ _ fun i hi => by
      rw [← (Finset.mem_filter.1 hi).2]
      exact inf_le_inf_right _ le_cl
  have low : r * (Module.finrank ℂ (fx (ρ u) (L.Jw u)) * ((∏ w ∈ S, Module.finrank ℂ (fx (ρ w) (L.Jw w))) *
      ∏ v ∈ T, mz (z v))) ≤ ∑ i, Module.finrank ℂ (N i ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ MG.Y) := by
    have := Finset.card_nsmul_le_sum Finset.univ
      (fun i => Module.finrank ℂ (N i ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ MG.Y))
      (Module.finrank ℂ (fx (ρ u) (L.Jw u)) * ((∏ w ∈ S, Module.finrank ℂ (fx (ρ w) (L.Jw w))) * ∏ v ∈ T, mz (z v)))
      fun i _ => by
        obtain ⟨q, q1, q2⟩ := Q i
        rw [q2]
        calc _ = 1 * (Module.finrank ℂ (fx (ρ u) (L.Jw u)) * ∏ w ∈ S, Module.finrank ℂ (fx (ρ w) (L.Jw w))) *
              ∏ v ∈ T, mz (z v) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q1)
    simpa using this
  have p2 : (r : ℝ) * (Module.finrank ℂ (fx (ρ u) (L.Jw u)) * ((∏ w ∈ S, (Module.finrank ℂ (fx (ρ w) (L.Jw w)) : ℝ)) *
      ∏ v ∈ T, (mz (z v) : ℝ))) ≤ ((∑ c ∈ Finset.univ.image (fun i => Cl MG (N i)),
        Module.finrank ℂ (c ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ MG.Y) : ℕ) : ℝ) := by
    have := low.trans hsum
    exact_mod_cast this
  have b0 : 0 < ‖trOn (fx (ρ u) (L.Jw u)) (hkL (ρ u) (L.Jw u) (psH Z hu (SymplecticTransfer.tμ _ u t)))‖ :=
    (norm_nonneg _).lt_of_ne fun e => n0 (by rw [← e]; simp)
  have x1 : (0 : ℝ) < Module.finrank ℂ (fx (ρ u) (L.Jw u)) := by exact_mod_cast du
  have x2 : (0 : ℝ) < ∏ w ∈ S, (Module.finrank ℂ (fx (ρ w) (L.Jw w)) : ℝ) := by exact_mod_cast pS
  have x3 : (0 : ℝ) < ∏ v ∈ T, (mz (z v) : ℝ) := by exact_mod_cast pT
  exact arith e1 lo p2 (norm_nonneg _) b0 x1 x2 x3
end ArtinGaloisProofs.MultiplicityBound
