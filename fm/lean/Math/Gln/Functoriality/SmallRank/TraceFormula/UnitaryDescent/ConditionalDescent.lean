import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.IsotypicTrace
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.UnitaryTrace
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.TwistedTrace
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.DoubleCosetTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.Statements
section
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
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
  {c : Finset (Pl E)} {a : EmbeddingWeights E n} {MG : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)} {MH : Rp (FiniteAdelicUnits₃ E 𝔅)} {I : Module.End ℂ MH.Y} {a₀ : ℂ} {m : ℕ}
  {s : Matrix (Fin m) (Fin m) ℂ} {A : Arc (E := E) 𝔅 (2 * n + 1)} {W : UnitaryTraceComparison.Half E} {Pi : Cusp E (Fin (2 * n + 1))}
  {ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ} {z : NonsplitPlace E → Fin n → ℂˣ} {N₀ : Submodule ℂ MH.Y} {k : Module.End ℂ MH.Y}
  {e : Fin m → MH.Y →ₗ[ℂ] MH.Y}
  {u : Pl E} {hu : u ∉ Z.SB} {L : FrameLevel₂ Z} {S : Finset (Pl E)} {T : Finset (NonsplitPlace E)}
variable (C : Cx Z c a MG MH I a₀ s W Pi ρ z N₀ k e A) (U : IsotypicTraceSetup (Z := Z) a MG MH W Pi ρ z c u hu L S T)
include C U
theorem Cx.co : type_of% (C.core C.inp.1 C.inp.2.1 C.inp.2.2.1 C.inp.2.2.2.1 C.inp.2.2.2.2.2.2.2.1
    C.inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 C.proj iwahoriTraceNonvanishing_holds C.inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 C.inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    E n 𝔅 A Z C.hE C.hn C.hn W u c MG MH I a₀ (C.trace_identity_testFunctions U) U.uW hu (W_spl U.uW) L _ _ (C.sg U).1 (C.sg U).2 U.LevelEqIwahori₃ S ρ U.uS U.cS
    (fun w h => ⟨U.SW w h, C.ρ3 w⟩) fun w h => ⟨(C.ida.1 w h).2.2, _, C.sc w h, C.ρ1 w (C.ida.1 w h).2.2 ▸ ⟨.refl _ _, fun _ _ => rfl⟩⟩) :=
  C.core C.inp.1 C.inp.2.1 C.inp.2.2.1 C.inp.2.2.2.1 C.inp.2.2.2.2.2.2.2.1
    C.inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 C.proj iwahoriTraceNonvanishing_holds C.inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 C.inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    E n 𝔅 A Z C.hE C.hn C.hn W u c MG MH I a₀ (C.trace_identity_testFunctions U) U.uW hu (W_spl U.uW) L _ _ (C.sg U).1 (C.sg U).2 U.LevelEqIwahori₃ S ρ U.uS U.cS
    (fun w h => ⟨U.SW w h, C.ρ3 w⟩) fun w h => ⟨(C.ida.1 w h).2.2, _, C.sc w h, C.ρ1 w (C.ida.1 w h).2.2 ▸ ⟨.refl _ _, fun _ _ => rfl⟩⟩
theorem Cx.fd (w) : FiniteDimensional ℂ (fx (ρ w) (L.Jw w)) := finiteDimensional_fx_of_admissible (C.ρ3 w).2 (L.op w).1
theorem Cx.pos {w} (hw : w ∈ W.W) : 0 < Module.finrank ℂ (fx (ρ w) (L.Jw w)) :=
  have := C.fd U w
  Nat.pos_of_ne_zero fun e => U.ne w hw (Submodule.finrank_eq_zero.1 e)
theorem Cx.inert {w} (h : cP w = w) : Module.finrank ℂ (fx (ρ w) (Z.K w)) = 1 := by
  have e : (chosenPlaceAbove₂ (orb w)).1 = w := inert_eq (orb_inert h) (chosenPlaceAbove₂ _).2 (mem_orb w)
  exact C.sph (Z.nS (orb_inert h) w (mem_orb w)) (e ▸ (C.hz ⟨_, orb_inert h⟩).2.1)
theorem Cx.hnorm (hρ : ∀ w, IsUnitsLocalComponent MH N₀ w (ρ w)) (g) :
    ‖trOn (N₀ ⊓ gen MH L.J (ΛT Z T) id (χT Z T z)) (k * hkL MH L.J (Z.inc u g))‖ =
    ‖trOn (fx (ρ u) (L.Jw u)) (hkL (ρ u) (L.Jw u) g)‖ * (∏ w ∈ S, (Module.finrank ℂ (fx (ρ w) (L.Jw w)) : ℝ)) *
    ∏ v ∈ T, (mz (z v) : ℝ) := by
  obtain ⟨soft, am, lm, mult, kg, stringCondition_of_inertHeckeMultiplicativity, jq, trace_identity_on_genEigenspaces, upf, smoi, glob, jl, unl, -⟩ := C.inp
  have hH := (C.trace_identity_testFunctions U).hH
  have F := fixedVectors_first_clauses gi soft lm mult E n 𝔅 A Z W L T z C.hE C.hn U.lv
  have f5 := fun w => F.2.2.2.2.1 MH N₀ k hH C.irr C.th C.k0 (cP w) _ (ρ (cP (cP w))) (hρ _) (hρ _)
  have f5' : ∀ w, Module.finrank ℂ (fx (ρ w) (L.Jw w)) = Module.finrank ℂ (fx (ρ (cP w)) (L.Jw (cP w))) := fun w => by
    have := f5 w; rwa [cPP] at this
  have tri : ∀ w, w ∈ W.W ∨ cP w ∈ W.W ∨ cP w = w := fun w => by
    by_cases h : cP w = w
    exacts [.inr (.inr h), ((W.spec w).1 h).imp_right .inl]
  refine ht gi stringCondition_of_inertHeckeMultiplicativity soft lm mult E n 𝔅 A Z W L T z C.hE C.hn U.lv MH N₀ k hH C.irr C.th C.kk
    (F.2.2.1 MH N₀ hH C.irr fun w => ⟨_, hρ w, ?_⟩) S u ρ hρ U.SW U.uW U.uS (fun w h1 h2 h3 => ?_) (fun v hv => ?_) g
  · rcases tri w with h | h | h
    · exact U.ne w h
    · intro e; have := C.pos U h; rw [← f5', e] at this; simp at this
    · refine Up.fixedVectors_ne_bot_mono (L.op w).2 fun e => ?_
      have := C.inert U h; rw [e] at this; simp at this
  · rcases tri w with h | h | h
    · exact U.r1 w h h1
    · rw [f5']; exact U.r1 _ h h2
    · have : L.Jw w = Z.K w := Subgroup.ext fun x => by
        rw [← Z.inc_self w x, L.inert _ (orb_inert h) ⟨w, mem_orb w⟩, K_iff Z (orb_inert h) (mem_orb w),
          U.off ⟨_, orb_inert h⟩ fun t => h3 _ t (mem_orb w)]
      rw [this]; exact C.inert U h
  · have G := glob E _ Pi (chosenPlaceAbove₂ v.1).1 (by omega)
    exact ⟨_, G.1, (C.hz v).1, C.ρ1 _ _ ▸ ⟨.refl _ _, fun _ _ => rfl⟩, (C.hz v).2,
      unl E _ _ _ _ (by omega) G.1 ⟨_, G.2.2.1.1, G.2.2.1.2, G.2.1⟩ (C.hz v).2, finrank_fixed_integralGL_eq_one G.1 (C.hz v).2.1⟩
theorem Cx.hTG : ∀ N N', IsIrreducibleSubrepresentation MG N → IsIrreducibleSubrepresentation MG N' → Cl MG N' = Cl MG N → (∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w)) →
    ∀ w ∈ S, IsSplitLocalComponent₂ MG N' w (ρ w) := fun N N' a b e h w hw => g_cl (C.ssG U) a b e (h w hw)
theorem Cx.cl2 (hρ : ∀ w, IsUnitsLocalComponent MH N₀ w (ρ w)) (l : s.trace ≠ 0) : ∃ N, IsIrreducibleSubrepresentation MG N ∧ IsBaseChangeOfConstituent Z a MG N Pi ∧ IsSphericalAtNonsplitPlaces Z MG N ∧
    ∀ w ∈ Z.SB, ∃ ρ, IsSplitLocalComponent₂ MG N w ρ ∧ IsJacquetLanglandsSupercuspidal ρ (Pi.loc w) := by
  obtain ⟨c1, ⟨s1, s2, s3⟩, -⟩ := C.co U
  have hJ : Fin' L.U := finG (L := L) isClosed_finAdelicUnitary
  have := finiteDimensional_fx_of_admissible (C.trace_identity_testFunctions U).hG.2.1 (J := L.U) ((level_isOpen_and_isCompact L).1.preimage continuous_subtype_val)
  have := Submodule.finiteDimensional_of_le (gen_le hJ : gen MG L.U (ΛT Z T) nF (χT Z T z) ≤ _)
  have b := beta_iso (π := Pi.loc u) (J := AutomorphicRepresentationsGL.Iw u _) (frameInv_frame hu) (frame_frameInv hu) (doubleCoset_cosets_finite SimpleTraceFormula.Iw.I_open SimpleTraceFormula.Iw.I_cpt)
    (U.LevelEqIwahori₃ ▸ localLevel_finite_doubleCosets L u)
  obtain ⟨t, ht, ne⟩ := iwahoriTraceNonvanishing_holds C.inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 C.inp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 E u _ (by omega) Unit {()}
    (fun _ => Pi.loc u) (fun _ => 1) (fun _ _ => ⟨(LocalCoefficients.locF_holds E _ Pi u).1.1, zero_le_one⟩) ⟨(), by simp, one_pos, by
      have := U.ne u U.uW
      rwa [C.ρ1 u hu, U.LevelEqIwahori₃, fixed_pull_comap] at this⟩
  obtain ⟨oG, oH, aG, aH, eq⟩ := c1 t ht
  rw [(C.htr U s1 (s3 _) aH).1 fun w _ => hρ w] at eq
  have : trOn (gen MG L.U (ΛT Z T) nF (χT Z T z)) (1 * oG) ≠ 0 := fun z0 => by
    rw [one_mul] at z0
    rw [z0, mul_zero, eq_comm, mul_eq_zero, ← norm_eq_zero (a := trOn _ _), C.hnorm U hρ, C.ρ1 u hu, U.LevelEqIwahori₃, b.2, frame_frameInv] at eq
    refine eq.elim l (mul_ne_zero (mul_ne_zero (by simpa using ne) (Finset.prod_ne_zero_iff.2 fun w hw => ?_))
      (Finset.prod_ne_zero_iff.2 fun v _ => by exact_mod_cast (mz_unramifiedParameter_pos _).ne'))
    exact_mod_cast (C.pos U (U.SW w hw)).ne'
  obtain ⟨N, hN, n1⟩ := tw_ex (C.ssG U) (fn_gen hJ) hJ (C.hTG U) (s2 _) aG (θ := id) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) PreservesSubmodule.one this
  obtain ⟨ty, n2, -⟩ := tw_term (C.ssG U) (fn_gen hJ) hJ (C.hTG U) (s2 _) aG (θ := id) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => rfl) PreservesSubmodule.one hN n1
  refine ⟨N, hN, (U.isoG N hN ty n2).1, (U.isoG N hN ty n2).2, fun w hw => ⟨_, ?_, C.ρ2 w hw⟩⟩
  obtain ⟨h1, h2⟩ := Z.Conj_ne_and_conj_mem w hw
  rcases (W.spec w).1 h1 with b | b
  · exact ty w (U.SB w hw b)
  · have h3 := (Z.Conj_ne_and_conj_mem _ h2).1
    exact (harmonicCochain_statement_holds E n 𝔅 Z).1 _ _ _ _ _ (LocT.localComponent_unitary_conjPlace Z MG N h3 (cPP w) _ (ty _ (U.SB _ h2 b)))
      (Up.localComponent_units_unique Z (C.trace_identity_testFunctions U).hH C.irr (LocT.localComponent_units_conjPlace Z MH N₀ C.irr k C.th C.k0 h3 (cPP w) _ (hρ _)) (hρ w))
omit C U in
theorem arith {a g l β P Q d r F : ℝ} (e1 : a * g = l * (β * P * Q)) (lo : β * F ≤ g * d) (p2 : r * (d * (P * Q)) ≤ F)
    (a0 : 0 ≤ a) (b0 : 0 < β) (x1 : 0 < d) (x2 : 0 < P) (x3 : 0 < Q) : a * r ≤ l := by
  have k := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left p2 b0.le).trans lo) a0
  rw [← mul_assoc a _ d, e1] at k
  refine le_of_mul_le_mul_right ?_ (show 0 < β * d * P * Q by positivity)
  linarith
set_option maxHeartbeats 600000 in
theorem Cx.cl3 {N} (hN : IsIrreducibleSubrepresentation MG N) (hρ : ∀ w, cP w ≠ w → IsSplitLocalComponent₂ MG N w (ρ w)) (σ : ∀ v : NonsplitPlace E, Rp (LocalOddUnitary n v.1))
    (hσ : ∀ v, IsInertLocalComponent Z MG N v.2 (σ v) ∧ AutomorphicRepresentationsGL.Fixes (σ v) (UnitaryLift.OddUnitaryIntegralPoints n v.1) ∧
      Module.finrank ℂ (gen (σ v) (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v)))) = mz (z v))
    {r : ℕ} {f : Fin r → MG.Y →ₗ[ℂ] MG.Y} (f1 : ∀ i x, ∀ y ∈ N, f i (MG.π x y) = MG.π x (f i y))
    (f2 : ∀ y : Fin r → MG.Y, (∀ i, y i ∈ N) → ∑ i, f i (y i) = 0 → y = 0) : ‖a₀‖ * r ≤ ‖s.trace‖ := by
  obtain ⟨c1, ⟨s1, s2, s3⟩, c3⟩ := C.co U
  obtain ⟨soft, am, lm, mult, -⟩ := C.inp
  have hG := (C.trace_identity_testFunctions U).hG
  have hJ : Fin' L.U := finG (L := L) isClosed_finAdelicUnitary
  have := finiteDimensional_fx_of_admissible hG.2.1 (J := L.U) ((level_isOpen_and_isCompact L).1.preimage continuous_subtype_val)
  have := Submodule.finiteDimensional_of_le (gen_le hJ : gen MG L.U (ΛT Z T) nF (χT Z T z) ≤ _)
  have F := fixedVectors_first_clauses gi soft lm mult E n 𝔅 A Z W L T z C.hE C.hn U.lv
  have ty : ∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w) := fun w h => hρ w (W_spl (U.SW w h))
  obtain ⟨q, q1, q2⟩ := gt gi soft lm mult E n 𝔅 A Z W L T z C.hE C.hn U.lv MG N hG hN
    (F.1 MG N hG hN (fun w h => ⟨_, hρ w (W_spl h), U.ne w h⟩) fun v hv => ⟨_, (hσ ⟨v, hv⟩).1, Up.fixedVectors_ne_bot_mono (by
      obtain ⟨t, ht⟩ := kind_ex U.lv v hv
      rw [← (mult E n v C.hE hv C.hn).2.2.2.2.1]
      exact Subgroup.comap_mono (kind_le ht)) (Up.fixes_iff.1 (hσ ⟨v, hv⟩).2.1)⟩) (insert u S) ρ σ
    (fun w h => by
      have : w ∈ W.W := by rcases Finset.mem_insert.1 h with rfl | h; exacts [U.uW, U.SW w h]
      exact ⟨this, hρ w (W_spl this)⟩) fun v _ => (hσ v).1
  simp only [(hσ _).2.2, Finset.prod_insert U.uS] at q2
  have du := C.pos U U.uW
  have pS : 0 < ∏ w ∈ S, Module.finrank ℂ (fx (ρ w) (L.Jw w)) := Finset.prod_pos fun w h => C.pos U (U.SW w h)
  have pT : 0 < ∏ v ∈ T, mz (z v) := Finset.prod_pos fun v _ => mz_unramifiedParameter_pos _
  obtain ⟨t, ht, ne⟩ := c3 N hN (fun e => by rw [e] at q2; simp at q2; omega) ty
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
          (Up.localComponent_unitary_unique Z hG hN h1 (LocT.localComponent_unitary_conjPlace Z MG N h3 (cPP w) _ (hρ _ h3)) (hρ w h1))
    · rw [C.ρ1 w hw]; exact C.rel.1 w hw
  rw [(C.htr U s1 (s3 _) aH).1 tH] at eq n0
  rw [← norm_ne_zero_iff, norm_mul, C.hnorm U hρ'] at n0
  have e1 := congrArg norm eq
  rw [norm_mul, norm_mul, C.hnorm U hρ'] at e1
  have := C.fd U u
  have lo := g_lower (placeFactor_splitUnitary L (W_spl U.uW)) hJ (localLevel_finite_doubleCosets L u) (fun x hx => mem_trivialAtSplitPlaces_iff.1 (nF_mem_trivialAtSplitPlaces mult C.hE C.hn (ok_of_mem_semigroup U.lv hx)) u
    (W_spl U.uW)) (C.ssG U) (isSchurIrreducible_of_irred_of_admissible (C.ρ3 u).1.2 (C.ρ3 u).2) (C.hTG U) aG (fun N' a b d =>
      exists_intertwiner_of_localComponent _ (C.ρ1 u hu ▸ (U.isoG N' a b d).1.split u hu (W_spl U.uW))) hN ty
  have p1 := (pt _ MG N _ (C.ssG U) hN (fn_gen hJ (Λ := ΛT Z T) (t := nF) (χ := χT Z T z)) r f f1 f2).1
  rw [q2] at p1
  have p2 : (r : ℝ) * (Module.finrank ℂ (fx (ρ u) (L.Jw u)) * ((∏ w ∈ S, (Module.finrank ℂ (fx (ρ w) (L.Jw w)) : ℝ)) *
      ∏ v ∈ T, (mz (z v) : ℝ))) ≤ Module.finrank ℂ (Cl MG N ⊓ gen MG L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ MG.Y) := by
    have := le_trans (Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ q1))) p1
    rw [mul_assoc] at this
    exact_mod_cast this
  have b0 : 0 < ‖trOn (fx (ρ u) (L.Jw u)) (hkL (ρ u) (L.Jw u) (psH Z hu (SymplecticTransfer.tμ _ u t)))‖ :=
    (norm_nonneg _).lt_of_ne fun e => n0 (by rw [← e]; simp)
  have x1 : (0 : ℝ) < Module.finrank ℂ (fx (ρ u) (L.Jw u)) := by exact_mod_cast du
  have x2 : (0 : ℝ) < ∏ w ∈ S, (Module.finrank ℂ (fx (ρ w) (L.Jw w)) : ℝ) := by exact_mod_cast pS
  have x3 : (0 : ℝ) < ∏ v ∈ T, (mz (z v) : ℝ) := by exact_mod_cast pT
  exact arith e1 lo p2 (norm_nonneg _) b0 x1 x2 x3
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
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
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem down_of (core : SeparationProjectorNonvanishing) (proj : ExistsTypeProjector) (lev : ExistsIwahoriLevel) (iso : IsolationByFinitelyManyPlaces) (cl1 : DescentFirstClause) : AbstractDescentMultiplicity := by
  intro inp up E _ _ n 𝔅 _ _ _ _ _ A Z c a MG MH I a₀ m s hE hn ida hp
  have c1 := cl1 core proj lev inp E n 𝔅 A Z c a MG MH I a₀ m s hE hn ida hp
  have m0 : s.trace ≠ 0 → 0 < m := fun h => Nat.pos_of_ne_zero fun e => h (by subst e; simp [Matrix.trace])
  obtain ⟨W, cW⟩ := LocT.half_sup c fun w hw => ⟨(ida.1 w hw).1, (ida.1 w hw).2.1⟩
  obtain ⟨u, -⟩ := (LocT.W_inf W).nonempty
  have hG := (ida.2 W u cW).hG
  have hH := (ida.2 W u cW).hH
  have lo := loc inp.1 E n 𝔅 A Z hE hn
  have adm : ∀ {H : Type} [Group H] [TopologicalSpace H] {ρ ρ' : Rp H}, AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' → SymplecticTransfer.Admis ρ'.π → SymplecticTransfer.Admis ρ.π :=
    fun h a => LocalHarmonicAnalysis.RestrictedProductFlath.admissible_of_rIso h a
  refine ⟨c1, fun l Pi coh sc sp => ?_, fun N hN sc ty sp r f f1 f2 => ?_⟩
  · obtain ⟨N₀, k, e, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hp.down Pi coh (fun w h => sc w (by simp [h])) (m0 l)
    have : ∀ w, ∃ ρ, IsUnitsLocalComponent MH N₀ w ρ ∧ (∀ hw, ρ = Z.pull hw (Pi.loc w)) ∧ (w ∈ Z.SB → IsJacquetLanglandsSupercuspidal (n := n) ρ (Pi.loc w)) := fun w => by
      by_cases hw : w ∈ Z.SB
      · exact (d3 w hw).imp fun ρ h => ⟨h.1, fun h => (h hw).elim, fun _ => h.2⟩
      · exact ⟨_, d2.1 w hw, fun _ => rfl, fun h => (hw h).elim⟩
    choose ρ r1 r2 r3 using this
    choose z hz using fun v : NonsplitPlace E => inp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 E n a Pi v.1 hE v.2 coh (sp _ (conjPlace_eq_of_inert v.2 (chosenPlaceAbove₂ v.1).2))
    have C : Cx Z c a MG MH I a₀ s W Pi ρ z N₀ k e A := ⟨inp, up, core, proj, iso, hE, hn, ida, hp, cW, coh,
      fun w h => sc w (by simp [h]), r2, r3, fun w => ⟨⟨(r1 w).1, (r1 w).2.1⟩, by
        obtain ⟨⟨ρ', a, b⟩, q⟩ := lo.2 MH N₀ hH d1 w
        exact adm (q _ _ (r1 w) a) b⟩, hz, d1, d2, d4, d5, d6, d7, d8, d9, d3⟩
    obtain ⟨u, hu, L, S, T, U⟩ := C.setup
    exact C.cl2 U r1 l
  · have l := c1 ⟨N, hN, sc, ty⟩
    obtain ⟨Pi, R⟩ := up inp E n 𝔅 A Z c a MG MH I a₀ m s hE hn ida hp N hN sc
      (Z.SB.eq_empty_or_nonempty.imp_right fun ⟨w, hw⟩ => ⟨w, hw, ty w hw⟩)
    have j : ∀ w ∈ Z.SB, ∃ ρ, IsSplitLocalComponent₂ MG N w ρ ∧ IsJacquetLanglandsSupercuspidal (n := n) ρ (Pi.loc w) := fun w hw => by
      obtain ⟨ρ, σ, a, b⟩ := ty w hw
      exact ⟨ρ, a, jacquetLanglandsSupercuspidal_iso_cusp_component b (R.div w hw ρ σ a b)⟩
    obtain ⟨N₀, k, e, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hp.down Pi R.coh (fun w h => (j w h).elim fun _ h => h.2.1) (m0 l)
    have : ∀ w, ∃ ρ, (cP w ≠ w → IsSplitLocalComponent₂ MG N w ρ) ∧ (∀ hw, ρ = Z.pull hw (Pi.loc w)) ∧
        (w ∈ Z.SB → IsJacquetLanglandsSupercuspidal (n := n) ρ (Pi.loc w)) ∧ ρ.Good ∧ SymplecticTransfer.Admis ρ.π := fun w => by
      by_cases hw : w ∈ Z.SB
      · refine (j w hw).imp fun ρ h => ⟨fun _ => h.1, fun h => (h hw).elim, fun _ => h.2, ⟨h.1.1, h.1.2.1⟩, ?_⟩
        obtain ⟨⟨ρ', a, b⟩, q⟩ := (lo.1 MG N hG hN).1 w (Z.Conj_ne_and_conj_mem w hw).1
        exact adm (q _ _ h.1 a) b
      · obtain ⟨⟨ρ', a, b⟩, q⟩ := lo.2 MH N₀ hH d1 w
        exact ⟨_, R.split w hw, fun _ => rfl, fun h => (hw h).elim, ⟨(d2.1 w hw).1, (d2.1 w hw).2.1⟩, adm (q _ _ (d2.1 w hw) a) b⟩
    choose ρ r1 r2 r3 r4 using this
    have : ∀ v : NonsplitPlace E, ∃ σ z, (IsInertLocalComponent Z MG N v.2 σ ∧ AutomorphicRepresentationsGL.Fixes σ (UnitaryLift.OddUnitaryIntegralPoints n v.1) ∧
        Module.finrank ℂ (gen σ (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig z))) = mz z) ∧
        Neg z ∧ AutomorphicRepresentationsGL.HeckeM (Pi.loc (chosenPlaceAbove₂ v.1).1) (uEig z) := fun v => by
      obtain ⟨σ, a, b⟩ := sp v.1 v.2
      obtain ⟨⟨σ', a', b'⟩, q⟩ := (lo.1 MG N hG hN).2 v.1 v.2
      obtain ⟨-, z, z1, -, z3, z4⟩ := (inp.2.2.2.2.1 E n v.1 hE v.2 hn σ a.1 a.2.1 (adm (q _ _ a a') b')).1 b
      obtain ⟨z', y1, y2⟩ := R.unr v.1 v.2 σ a b
      exact ⟨σ, z, ⟨a, b, z3⟩, z1, y2 _ (z4 z' y1).symm⟩
    choose σ z h1 h2 using this
    have C : Cx Z c a MG MH I a₀ s W Pi ρ z N₀ k e A := ⟨inp, up, core, proj, iso, hE, hn, ida, hp, cW, R.coh,
      fun w h => by
        obtain ⟨hw, π, p1, p2⟩ := sc w h
        exact AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV E w) p1 (((harmonicCochain_statement_holds E n 𝔅 Z).2.2.2.2.1 w hw _ _).1
          (Up.localComponent_unitary_unique Z hG hN (ida.1 w h).1 p2 (R.split w hw (ida.1 w h).1))),
      r2, r3, r4, h2, d1, d2, d4, d5, d6, d7, d8, d9, d3⟩
    obtain ⟨u, hu, L, S, T, U⟩ := C.setup
    exact C.cl3 U hN r1 σ h1 f1 f2
end UnitaryBaseChange.UnitaryDescentAscent
end
end
