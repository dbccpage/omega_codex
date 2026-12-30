import Gln.Functoriality.AdmissibleClasses.ExactLayer.TensorProducts
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
section
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open AdmissibleField
open CharactersWithLocalConditions AutomorphyLiftingStatement
open AdmissibleField.SolubleSplittingExtension
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem galoisExtensionForPlace_holds (H : _root_.AdmissibleField.Prerequisites₂) : ExactLifts₂.In.GaloisExtensionForPlace := by
  intro K _ hK A v
  obtain ⟨F, L₀, _, _, tr, hFK, hKL, gal, mem⟩ := exists_totallyReal_galois_admissible_sup hK
  obtain ⟨P, hP, hv⟩ := exOver v
  obtain ⟨Q, -⟩ := TotallyRealFunctoriality.v4 F ∅ (Or.inl tr)
  have fd0 : PolarisedDeformation.Fd Q.k := PolarisedDeformation.flMain.2.2.2.2.2.2.1 Q.k Q.base
  have hsy := (H.ws K A A).1
  obtain ⟨N, lv, hN₀, lev⟩ := ((H.syA UnitaryConverseTheorem.SolubleBaseChangeInduction.Q0 K (UnitaryConverseTheorem.SolubleBaseChangeInduction.rationals_le K) _ 0 _ 0).1 hsy).2.2.2.1 P hP (L₀ ⊔ Q.k) inferInstance
  have nrm : ∀ g : G, ∀ y ∈ Gal N, g * y * g⁻¹ ∈ Gal N := fun g y hy => lv.2.1.2 g (galBot g) y hy
  have fkp : FiniteDimensional ℚ (PolarisedDeformation.kp Q.k) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : PolarisedDeformation.kp Q.k ≤ Q.k)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : PolarisedDeformation.kp Q.k ≤ Q.k)).injective
  obtain ⟨k, tw, fk, -, -, hk⟩ := PolarisedDeformation.flMain.1 Q.k (PolarisedDeformation.kp Q.k) {P} (fun _ => N) fd0 fkp
    ⟨le_refl _, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ ⟨by simpa using hP, by simp⟩
    (by
      intro P' _
      exact ⟨lv.1, fun g _ y hy => nrm g y hy.2⟩)
  have hk₀ := twrLe tw
  have : NumberField k := { to_finiteDimensional := fk.1.fd }
  obtain ⟨cmk, unr⟩ := PolarisedDeformation.fd_cm k fk
  have dN : ∀ g ∈ Gal (PolarisedDeformation.kp Q.k), AutomorphyLiftingStatement.loc k (g • P) ≤ Gal N := fun g hg y hy => by
    have := ((hk P (Finset.mem_singleton_self P) g hg).2 (g⁻¹ * y * g)).1 (by simpa [mul_assoc] using hy)
    simpa [mul_assoc] using nrm g _ this.2
  have hkp : Gal k ≤ Gal (PolarisedDeformation.kp Q.k) := Gal_anti (inf_le_left.trans hk₀)
  have hFk : F ≤ k := Q.le.trans hk₀
  have sst : GalOver k (L₀ ⊔ k) ∧ SO.Adm (L₀ ⊔ k) := ⟨gal_sup gal hFk, mem k cmk hFk⟩
  have nL : NumberField (L₀ ⊔ k : Fld) := (H.twF.2.2.2.2.2.2 L₀ k).choose
  have hL₀ : L₀ ≤ N := le_sup_left.trans hN₀
  have sp : ∀ g ∈ Gal (PolarisedDeformation.kp Q.k), AutomorphyLiftingStatement.loc k (g • P) ≤ Gal (L₀ ⊔ k) := fun g hg y hy =>
    galSup (Gal_anti hL₀ (dN g hg hy)) hy.2
  obtain ⟨c, hc⟩ := AutomorphicRepresentationsGL.La.exists_complexConjugation₂
  have hck : c ∈ Gal (PolarisedDeformation.kp Q.k) := conjMem hc
  have hcP : (c • P).IsMaximal := WeilDeligneTheory.max_smul c hP
  have e1 := PolarisedDeformation.ke.under_place_point_of_le k (L₀ ⊔ k) P hP le_sup_right
  have ecv : AutomorphicTensorProduct.cv (k := k) (PolarisedDeformation.pt k P hP).v = (PolarisedDeformation.pt k (c • P) hcP).v :=
    HeightOneSpectrum.ext (BaseChangeAndInduction.Q.conjPlace_asIdeal_eq_under_smul (k := k) hc (PolarisedDeformation.pt k P hP).v rfl)
  have b : AutomorphicTensorProduct.Base k := ⟨unr, by
    obtain ⟨E₀, a₁, a₂, d, δ, a₃⟩ := fk.2.1
    exact ⟨E₀, a₁, a₂, fk.2.2, d, δ, a₃⟩⟩
  refine ⟨k, L₀ ⊔ k, inferInstance, cmk, nL, hKL.trans le_sup_left, le_sup_right, (PolarisedDeformation.pt (L₀ ⊔ k) P hP).v, b, sst, ?_, ?_, ?_, ?_⟩
  · rw [PolarisedDeformation.ke.under_place_point_of_le K (L₀ ⊔ k) P hP]
    exact ptEq hP hv
  · rw [e1]
    exact (PolarisedDeformation.ke.splitIn_iff k (L₀ ⊔ k) P hP le_sup_right).2 fun g hg => sp g (hkp hg)
  · rw [e1, ecv]
    refine (PolarisedDeformation.ke.splitIn_iff k (L₀ ⊔ k) (c • P) hcP le_sup_right).2 fun g hg => ?_
    rw [← mul_smul]
    exact sp _ (mul_mem (hkp hg) hck)
  · intro P' hP' hor u hu w
    rw [PolarisedDeformation.ke.under_place_point_of_le k (L₀ ⊔ k) P' hP', e1, ecv] at hor
    have ex : ∃ g ∈ Gal (PolarisedDeformation.kp Q.k), P' = g • P := by
      have := hP; have := hP'; have := hcP
      rcases hor with e | e
      · obtain ⟨g, hg, rfl⟩ := trans_primes k P P' (congrArg (·.asIdeal) e).symm
        exact ⟨g, hkp hg, rfl⟩
      · obtain ⟨g, hg, rfl⟩ := trans_primes k (c • P) P' (congrArg (·.asIdeal) e).symm
        exact ⟨g * c, mul_mem (hkp hg) hck, (mul_smul _ _ _).symm⟩
    obtain ⟨g, hg, rfl⟩ := ex
    have hu' : u ∈ AutomorphyLiftingStatement.loc k (g • P) := ⟨Ideal.inertia_le_stabilizer _ hu.1, Gal_anti le_sup_right hu.2⟩
    exact lev g (galBot g) u ⟨hu.1, dN g hg hu'⟩ w
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
open AdmissibleField AdmissibleField.CharacterValuedParameters
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction AdmissibleField.In
open SolubleTowers.N (wS IndS CharacterSystemRestriction cS)
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
section
variable {k L : Fld} [NumberField k] [NumberField L]
theorem lift (H : _root_.AdmissibleField.Prerequisites₂) (hL : Lifts) (hE : ExRes) (ak : SO.Adm k) (aL : SO.Adm L) (sol : GalOver k L)
    {ψ : Gal L →* ℂˣ} {η : Hecke L} (fl : SolubleTowers.HasFiniteLevel₅ ψ) (ia : AutomorphicRepresentationsGL.IsArt ψ η) (uh : UH η) {X : AutomorphicTensorProduct.Isob L} (uX : AutomorphicTensorProduct.Unit X) (x : AutomorphicTensorProduct.Pl L)
    {u : Gal L} {ζ : ℂˣ} (hu : (u : G) ∈ Ine (ptV L x).P)
    (hζ : ∀ t ∈ Gal k, t ∉ Gal L → ∀ g : Gal L, (g : G) = t * u * t⁻¹ → ψ g = ζ)
    (hX : ∀ y, und sol.1 y = und sol.1 x → OnUnramifiedLines ((isobaricFamily X).fin y)) :
    ∃ (A : AutomorphicTensorProduct.Isob k) (R : AutomorphicTensorProduct.Isob L), AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.Unit R ∧ rank A = rank X * k.relfinrank L ∧
      wS (twI η X + R) = CharacterSystemRestriction L (wS A) ∧ ResFin sol.1 (isobaricFamily A) (isobaricFamily (twI η X + R)) ∧ MembersAreCharactersWithValue (ptV L x) u ζ ((isobaricFamily R).fin x) ∧
      ∀ w, (∀ y, und sol.1 y = und sol.1 w → OnUnramifiedLines ((isobaricFamily X).fin y)) → AbP ((isobaricFamily (twI η X + R)).fin w) := by
  have gal := sol
  have uX' := AutomorphicTensorProduct.Ar.unit_tw uh uX
  obtain ⟨A, uA, eA⟩ := (exact_induction_and_baseChange_of_admissible sol.1 ak aL).1 _ uX'
  obtain ⟨A', bc, -⟩ := (hL k L sol.1 ak aL).1 A
  obtain ⟨e1, e2⟩ := hE k L sol.1 ak aL A A' bc
  obtain ⟨R, rfl, uR, hR⟩ := mackey H gal uX' (eA ▸ e1)
  refine ⟨A, R, uA, uR, ?_, e1, e2, hR _ _ _ fun s hs hs' σ hσ => ?_, fun w hw => ?_⟩
  · have m := (ptV L x).max
    have a := (isWeilCharacter_iff.1 (((H.syA k L sol.1 _ 0 _ 0).1 (H.ws L (twI η X) 0).1).1.1 _ m)).one
    rw [← eA, w_one H A m] at a
    rw [Nat.cast_injective a, twI, rank, rank, Multiset.map_map]
    rfl
  · have := term H fl ia uh gal hs hσ X x hX ⟨hu, u.2⟩ ⟨_, gal.2 s hs _ u.2⟩ rfl
    rwa [hζ s hs hs' _ rfl] at this
  · rw [fin_add]
    intro a ha
    refine (Multiset.mem_add.1 ha).elim (abelianParameter_twist_of_onUnramifiedLines H fl ia uh gal X w (hw w rfl) a) fun ha => (hR w 1 1 (fun s hs _ σ hσ => ?_) a ha).1
    simpa using term H fl ia uh gal hs hσ X w hw (one_mem _) 1 (by simp)
end
theorem dominanceOverGaloisExtension_holds (H : _root_.AdmissibleField.Prerequisites₂) (hTL : In.TensorDominanceUnramifiedLines) (hTQ : In.TensorDominanceAbelianParameters) (hC : In.PrescribedCharacterExists) (hR : In.ParameterRestrictionLaws) (hL : In.Lifts) (hE : In.ExRes) (h3 : In.T3A)
    (hT : In.WeakTensorProductsExist₂) :
    ExactLifts₂.In.DominanceOverGaloisExtension := by
  intro k L _ _ _ h x X Z B bk ⟨sol, aL⟩ sp sp' uX uZ W hU
  have gal := sol
  have ak : SO.Adm k := fcm k
  have hX : ∀ y, und h y = und h x ∨ und h y = AutomorphicTensorProduct.cv (und h x) → OnUnramifiedLines ((isobaricFamily X).fin y) := fun y hy a ha =>
    hU y hy a (by rw [fin_add]; exact Multiset.mem_add.2 (.inl ha))
  have hZ : ∀ y, und h y = und h x ∨ und h y = AutomorphicTensorProduct.cv (und h x) → OnUnramifiedLines ((isobaricFamily Z).fin y) := fun y hy a ha =>
    hU y hy a (by rw [fin_add]; exact Multiset.mem_add.2 (.inr ha))
  have m := (ptV L x).max
  obtain ⟨ψ, u, ζ, fl, hu, ho, h1, hζ⟩ := hC k L h _ m (2 * (rank X * k.relfinrank L * (rank Z * k.relfinrank L)) + 2) gal
    (by rw [PolarisedDeformation.ka.place_point_of_place]; exact sp)
  have hu' : (u : G) ∈ LocalInertiaGroup (ptV L x).k (ptV L x).P := ⟨hu, u.2⟩
  have z1 : (ζ : ℂ) ≠ 1 := fun e => pow_ne_one_of_lt_orderOf (x := ζ) (n := 1) (by omega) (by omega) (Units.ext (by simpa using e))
  have z2 : (ζ : ℂ) * ζ ≠ 1 := fun e =>
    pow_ne_one_of_lt_orderOf (x := ζ) (n := 2) (by omega) (by omega) (Units.ext (by simpa [sq] using e))
  obtain ⟨η, ia, fo⟩ := (H.art L).1 ψ fl
  have uh := SolubleTowers.InductionMatching.unitary_hecke_of_artin_reciprocity H.art fl ia
  obtain ⟨A, R, uA, uR, rA, eA, fA, mR, abA⟩ := lift H hL hE ak aL sol fl ia uh uX x hu hζ fun y hy => hX y (.inl hy)
  obtain ⟨A', R', uA', uR', rA', eA', fA', mR', abA'⟩ := lift H hL hE ak aL sol fl ia uh uZ x hu hζ fun y hy => hZ y (.inl hy)
  have uX' := AutomorphicTensorProduct.Ar.unit_tw uh uX
  have uZ' := AutomorphicTensorProduct.Ar.unit_tw uh uZ
  obtain ⟨C, rC, wC⟩ := hT k ak A A' uA uA'
  obtain ⟨C', bc, rC', -⟩ := (hL k L h ak aL).1 C
  obtain ⟨eC, fC⟩ := hE k L h ak aL C C' bc
  obtain ⟨D₁, -, w₁⟩ := hT L aL _ _ uX' uR'
  obtain ⟨D₂, -, w₂⟩ := hT L aL _ _ uR uZ'
  obtain ⟨D₃, -, w₃⟩ := hT L aL _ _ uR uR'
  have e₁ := h3 L aL _ _ _ uX' uR' w₁
  have e₂ := h3 L aL _ _ _ uR uZ' w₂
  have e₃ := h3 L aL _ _ _ uR uR' w₃
  have eB := h3 L aL _ _ _ uX uZ W
  have tw : ∀ Y : AutomorphicTensorProduct.Isob L, wS (twI η Y) = wS Y * cS L ψ := fun Y => (H.ws L Y 0).2.2.2.1 ψ η fl ia
  obtain rfl : C' = twI η (twI η B) + (D₁ + D₂ + D₃) := eq_of_weilTrace_eq H fun P hP g hg => by
    have a := congrFun (congrFun eA P) g
    have a' := congrFun (congrFun eA' P) g
    rw [res_mem hg] at a a'
    rw [eC, res_mem hg, h3 k ak _ _ _ uA uA' wC, Pi.mul_apply, Pi.mul_apply, ← a, ← a']
    simp only [w_add H, e₁, e₂, e₃, tw, eB, Pi.add_apply, Pi.mul_apply]
    ring
  have ft := fin_tw H fl ia x h1
  have lX := hX x (.inl rfl)
  have lZ := hZ x (.inl rfl)
  have lB : OnUnramifiedLines ((isobaricFamily B).fin x) := onUnramifiedLines_of_inertia_trivial fun g hg => by simpa using mbr_mul_of_tensor H eB (lX.members_characters_of_onUnramifiedLines hg) (lZ.members_characters_of_onUnramifiedLines hg)
  have m₁ : MembersAreCharactersWithValue _ u ζ ((isobaricFamily D₁).fin x) := one_mul (ζ : ℂ) ▸ mbr_mul_of_tensor H e₁ (by rw [ft]; exact lX.members_characters_of_onUnramifiedLines hu') mR'
  have m₂ : MembersAreCharactersWithValue _ u ζ ((isobaricFamily D₂).fin x) := mul_one (ζ : ℂ) ▸ mbr_mul_of_tensor H e₂ mR (by rw [ft]; exact lZ.members_characters_of_onUnramifiedLines hu')
  have m₃ := mbr_mul_of_tensor H e₃ mR mR'
  have pC : (isobaricFamily (twI η (twI η B) + (D₁ + D₂ + D₃))).fin x =
      (isobaricFamily B).fin x + ((isobaricFamily D₁).fin x + (isobaricFamily D₂).fin x + (isobaricFamily D₃).fin x) := by simp only [fin_add, ft]
  have ab : ∀ w, und h w = und h x ∨ und h w = AutomorphicTensorProduct.cv (und h x) → SplitIn h (und h w) → AbP ((isobaricFamily (A + A')).fin (und h w)) :=
    fun w hw s => by
      obtain ⟨s, o, hs, r⟩ := down gal w s
      have K := fun φ => (((hR _ _ s o φ 0).2.2.2 hs).2.1).1
      rw [fin_add]
      exact abelianParameter_add (K _ (r _ _ fA ▸ abA w fun y hy => hX y (hy ▸ hw))) (K _ (r _ _ fA' ▸ abA' w fun y hy => hZ y (hy ▸ hw)))
  obtain ⟨w, hw⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ h (AutomorphicTensorProduct.cv (und h x))
  obtain ⟨s, o, hs, r⟩ := down gal x sp
  have K := fun φ ψ => hR _ _ s o φ ψ
  have M := (hTQ k bk A A' C (und h x) uA uA' wC (ab x (.inl rfl) sp) (hw ▸ ab w (.inr hw) (hw ▸ sp'))).2 hTL (by
    refine ((K _ 0).2.2.2 hs).2.2.1 ?_
    rw [← r _ _ fC, pC]
    refine ramifiedSupportIndependent_of_order lB hu' (m₁.add m₂) m₃ (le_of_eq ?_) ((Nat.le_add_right _ 2).trans_lt ho)
    refine Nat.cast_injective (R := ℂ) ?_
    rw [card_sup (abelianParameter_add (lB.members_characters_of_onUnramifiedLines hu').abP (abelianParameter_add (m₁.add m₂).abP m₃.abP)), ← pC, ← wS_finite_place_eq, w_one H _ m, rC', rC, rA, rA'])
  intro θ
  have M := M θ
  rw [← (K _ 0).1 θ, ← (K (unramifiedLinePart ((isobaricFamily C).fin _)) 0).1 θ, ← ((K _ 0).2.2.2 hs).1, ← ((K _ 0).2.2.2 hs).1, (K _ _).2.1,
    ← r _ _ fA, ← r _ _ fA', ← r _ _ fC, pC, fin_add, fin_add, ft, ft] at M
  simp only [tensorParameter_add, add_tensorParameter, unramifiedLinePart_add, lB.unramifiedLinePart_eq_self, (lX.tensor₈ lZ).unramifiedLinePart_eq_self, m₁.unramifiedLinePart_eq_zero hu' z1, m₂.unramifiedLinePart_eq_zero hu' z1, m₃.unramifiedLinePart_eq_zero hu' z2,
    (mR.tensor₇ mR').unramifiedLinePart_eq_zero hu' z2, (mR.tensor₇ (lZ.members_characters_of_onUnramifiedLines hu')).unramifiedLinePart_eq_zero hu' (by simpa using z1),
    ((lX.members_characters_of_onUnramifiedLines hu').tensor₇ mR').unramifiedLinePart_eq_zero hu' (by simpa using z1), add_zero] at M
  exact M
end AdmissibleClasses.P.ExactLifts₂
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
open AdmissibleField AdmissibleField.TrivialInertiaDescent
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealAndCMFunctoriality (Fam cuspidalLocalParameters isobaricLocalParameters IsSymPowerFinitePlace IsSymPowerRealPlace)
open TotallyRealFunctoriality (realParameterOfSum coI ofUnitaryCusp)
open AdmissibleField.In
namespace AdmissibleClasses.P.ExactLifts₂
variable [AdmissibleFieldClass] [ExactLiftClassFrame]
theorem dominanceOverAdmissible_holds (H : _root_.AdmissibleField.Prerequisites₂) (FS : GaloisExtensionForPlace) (DL : DominanceOverGaloisExtension) (LF : Lifts) (ER : ExRes) (RL : ParameterRestrictionLaws) : In.DominanceOverAdmissible := by
  intro K _ aK X Z B v uX uZ W
  obtain ⟨k, L, _, _, _, h, h', x, bk, st, ex, s1, s2, hin⟩ := FS K aK (X + Z) v
  have aL : SO.Adm L := st.2
  obtain ⟨X', wX, -, uX', -⟩ := (LF K L h aK aL).1 X
  obtain ⟨Z', wZ, -, uZ', -⟩ := (LF K L h aK aL).1 Z
  obtain ⟨B', wB, -, -, -⟩ := (LF K L h aK aL).1 B
  obtain ⟨eX, rX⟩ := ER K L h aK aL X X' wX
  obtain ⟨eZ, rZ⟩ := ER K L h aK aL Z Z' wZ
  obtain ⟨eB, rB⟩ := ER K L h aK aL B B' wB
  have eS : SolubleTowers.N.wS (X' + Z') = SolubleTowers.N.CharacterSystemRestriction L (SolubleTowers.N.wS (X + Z)) := by
    rw [(H.ws L X' Z').2.1, (H.ws K X Z).2.1, restrictSystem_add, eX, eZ]
  have M := DL k L h' x X' Z' B' bk st s1 s2 (uX' uX) (uZ' uZ) (AutomorphicTensorProduct.wten_of_weak_base_change h W wX wZ wB) fun y hy =>
    unr_lift H (X + Z) (X' + Z') eS y (hin _ _ (by rwa [point_above_place]))
  have := parameterDominates_of_baseChange RL h x rX rZ rB M
  rwa [ex] at this

theorem tenOf (H : _root_.AdmissibleField.Prerequisites₂) (TA : WeakTensorProductsExist₂) (T3 : T3A) (JP : SupportEqOfDominance) : TenOf := by
  intro K _ aK D X Z uX uZ
  obtain ⟨B, rk, W⟩ := TA K aK X Z uX uZ
  refine ⟨B, rk, fun v _ sX sZ => ?_, fun v pX pZ => AutomorphicTensorProduct.ps_sup H.I uX uZ W pX pZ⟩
  have L := LocalCoefficients.wlf.laws (ptV K v)
  have q0 : (WeilDeligneTheory.locOf (ptV K v)).q ≠ 0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.q_pos (ptV K v)).ne'
  have nX := (spherical_iff_parameter_unramified H.Z X v).1 sX
  have nZ := (spherical_iff_parameter_unramified H.Z Z v).1 sZ
  have nT := L.unramified_tensorParameter nX nZ
  have rS := (H.recS H.Z (ptV K v)).2
  have cB : chP (ptV K v) (LocalLanglandsCorrespondence.parI (ptV K v) B) =
      chP (ptV K v) (tenP (LocalLanglandsCorrespondence.parI (ptV K v) X) (LocalLanglandsCorrespondence.parI (ptV K v) Z)) := by
    rw [(rS _ _).2.1]
    have := congrFun (T3 K aK X Z B uX uZ W) (ptV K v).P
    rw [Pi.mul_apply, weilSystem_apply_place, weilSystem_apply_place, weilSystem_apply_place] at this
    exact this
  have sB : sup (LocalLanglandsCorrespondence.parI (ptV K v) B) = tenP (LocalLanglandsCorrespondence.parI (ptV K v) X) (LocalLanglandsCorrespondence.parI (ptV K v) Z) :=
    ((rS _ _).1.1 cB).trans (L.sup_unr nT)
  have M : ParameterMajorizedBy (sup (LocalLanglandsCorrespondence.parI (ptV K v) B)) (LocalLanglandsCorrespondence.parI (ptV K v) B) := by
    rw [sB]
    exact D X Z B v uX uZ W
  have eB : LocalLanglandsCorrespondence.parI (ptV K v) B = tenP (LocalLanglandsCorrespondence.parI (ptV K v) X) (LocalLanglandsCorrespondence.parI (ptV K v) Z) := (JP _ _ M).symm.trans sB
  have nB : SymmetricPowerDeduction.Loc.Unr (LocalLanglandsCorrespondence.parI (ptV K v) B) := eB ▸ nT
  have tB := (spherical_iff_parameter_unramified H.Z B v).2 nB
  refine ⟨tB, ?_⟩
  rw [satake_eq_satake_parameter₃ H B v tB, satake_eq_satake_parameter₃ H X v sX, satake_eq_satake_parameter₃ H Z v sZ, eB, L.satakeClass_tensorParameter q0 nX nZ]
  rfl
end AdmissibleClasses.P.ExactLifts₂
end
