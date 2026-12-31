import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegralInterchange.UniformNormBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Swap
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.GroupExpansionBounds

set_option maxHeartbeats 800000 in
theorem swap_of_basicEstimates (hT : MeanValueTheory.BasicEstimatesConjunction) : ArtinGalois.AuxiliaryFactorMean.Swap := by
  unfold ArtinGalois.AuxiliaryFactorMean.Swap ArtinGalois.LabelledConfigurationBounds.Ord
  intro c
  obtain ⟨C₁, hmassc⟩ := ArtinGalois.MeanValueTheory.mass_holds hT c
  obtain ⟨Kw, hwA⟩ := integrable_wA_and_integral_norm_le hT.2.2.1
  refine ⟨0, fun e₁ he₁ => ⟨0, fun e₂ he₂ => ⟨max 1 ⌈e₁⌉₊, fun B W hN ax nB => ?_⟩⟩⟩
  obtain ⟨K₁m, T₁, -, hm₁⟩ := hmassc B W ax
  have he : e₁ ≤ W.N := (Nat.le_ceil e₁).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  obtain ⟨T₀, M₀, hctx⟩ := ctx_of_legs hT ArtinGalois.FactorConvergenceClaims.fAbs_holds ArtinGalois.FactorConvergenceClaims.fLeg_holds c e₁ ax he (nB + 1)
  obtain ⟨-, Mf, hfball⟩ := ArtinGalois.FactorConvergenceClaims.fLeg_holds hT B c W ax nB
  obtain ⟨Ts, hTs⟩ := ArtinGaloisProofs.LoneResidue.exists_small_of_large_parameter W c
  refine ⟨1, max (max T₀ T₁) (max Ts 3), one_pos, fun i hi a ha r₁ r₂ k hk => ?_⟩
  simp only [max_le_iff] at hi
  obtain ⟨⟨hT0, hT1⟩, hTsi, hT3⟩ := hi
  have hs := hTs i hTsi
  have hι := hs.ι0
  have hθ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  have hyθ : c.y = c.ϑ / 20 := rfl
  have hιy : W.ι i ≤ 2 * c.y := by linarith [hs.ιy]
  have h2ι : 2 * W.ι i ≤ c.ϑ / 2 := by linarith [hs.ιy]
  have h1T : 1 < W.T i := by linarith
  have hB := ax.pl
  have h3 := ax.a3
  have hMono := hT.1.1
  have hPoly := hT.1.2.2.1
  have hMeanStatement := hT.1.2.2.2.2.1
  obtain ⟨hP, hfinP, -⟩ := hMono B.toPlaces hB
  have hn1 : ∀ p : B.P, (1 : ℝ) ≤ nm p := fun p => by
    exact_mod_cast (show 1 ≤ nm p by have := (hP p).2.2.2; omega)
  have hbar : ∀ p : B.P, nm (bar p) = nm p := fun p => (hP p).2.1
  have hplbar : ∀ p : B.P, pl (bar p) = pl p := fun p => (hP p).2.2.1
  have hrk : ∀ π, W.Pool c i π → 1 ≤ B.rank π := fun π _ => (ax.a4.rank π).1
  have hR1 : 1 ≤ c.R := by unfold Consts.R; omega
  have hX1 : 1 ≤ W.X i := one_le_pow₀ (by linarith)
  have hX2 : W.X i ^ (1 / 2 : ℝ) ≤ W.X i ^ c.A := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by have : (1 : ℝ) ≤ c.A := Nat.one_le_cast.2 ax.A1.1; linarith)
  have hTa : Tame W c i (nB + 1) a := tame_mono ha (Nat.le_succ _)
  have hlegs : LabelledConfigurationBounds.Legs W c i (nB + 1) e₁ (part 0 (W.T i ^ e₁) a)
      (List.ofFn ![part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a]) (![part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a]) := by
    refine ⟨by have := ax.A1.1; omega, by simp, ⟨tame_part hTa _ _, fun p hp => ?_⟩, fun a' ha' => ?_,
      fun j => ?_⟩
    · simp only [part]
      rw [if_neg]
      intro h
      linarith [h.2]
    · simp only [List.ofFn_succ, List.ofFn_zero, List.mem_cons, List.not_mem_nil, or_false] at ha'
      subst ha'
      exact ⟨tame_part hTa _ _, fun p hp => supp_part _ _ _ p hp⟩
    · fin_cases j
      exact ⟨tame_part hTa _ _, fun p hp => supp_part _ _ _ p hp⟩
  have X0 := hctx i hT0 hrk _ 1 1 _ _ hlegs
  have elegs : List.ofFn ![part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a] ++
      List.ofFn ![part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a] =
      [part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a, part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a] := by simp
  rw [elegs] at X0
  set A0 := part 0 (W.T i ^ e₁) a with hA0
  set Am := part (W.T i ^ e₁) (W.X i ^ (1 / 2 : ℝ)) a with hAm
  set Al := part (W.X i ^ (1 / 2 : ℝ)) (W.X i ^ c.A) a with hAl
  have hfAm : (Function.support Am).Finite := X0.fin Am (by simp)
  have hfAl : (Function.support Al).Finite := X0.fin Al (by simp)
  set nmax := (r₂ + 2) * c.R with hnmax
  set Mb := ((nmax : ℝ) + 1) * |Mf| with hMb
  have hPi := (hPoly B c W hB h3).2 i
  set Nx : ℝ := (W.N : ℝ) + 1 with hNx
  have hxb : ∀ p g, ‖W.x i p g‖ ≤ Nx := fun p g => (hPi.2.2.1 p g).2
  set Cl := ∑ p ∈ hfAm.toFinset, ‖Am p‖ * Nx + ∑ p ∈ hfAl.toFinset, ‖Al p‖ * Nx with hCl
  have hCl1 : 0 ≤ ∑ p ∈ hfAm.toFinset, ‖Am p‖ * Nx := Finset.sum_nonneg fun p _ => by positivity
  have hCl2 : 0 ≤ ∑ p ∈ hfAl.toFinset, ‖Al p‖ * Nx := Finset.sum_nonneg fun p _ => by positivity
  have Dt : Dat W c i [Am, Al] A0 (W.T i ^ 2) M₀ (W.X i ^ c.A) Mb Cl nmax := {
    X := X0
    mean := hMeanStatement
    pb := hB
    a3 := h3
    mul := fun ℓ Λ' f hf f' hf' => (hPi.2.2.2.1 ℓ f hf).2.2.2.2 Λ' f' hf'
    mono := hPi.1
    Λ1 := one_le_pow₀ hX1
    legS := by
      intro a' ha' p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl
      · exact ⟨fun hS => hp (tame_S hplbar (tame_part ha _ _) p hS), (supp_part _ _ _ p hp).2.trans hX2⟩
      · exact ⟨fun hS => hp (tame_S hplbar (tame_part ha _ _) p hS), (supp_part _ _ _ p hp).2⟩
    Cl0 := add_nonneg hCl1 hCl2
    lf := by
      intro a' ha' v hv g
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl
      · exact (norm_tsum_sh_mul_x_le hfAm hn1 hv hxb g).trans (le_add_of_nonneg_right hCl2)
      · exact (norm_tsum_sh_mul_x_le hfAl hn1 hv hxb g).trans (le_add_of_nonneg_left hCl1)
    ball := ball_of (hfball i) (tame_part ha _ _) hR1 h2ι hn1 nmax }
  obtain ⟨K₁, hK₁, hmb⟩ := mean_bd (i := i) hPoly hMono hB h3 Mb
  have hO := op_nu ax hs (K := K₁m * W.T i ^ C₁) fun Φ b hΦ => by
    have h := hm₁ i hT1 (W.ι i) le_rfl hιy Φ b 0 fun cf h1 =>
      ⟨hΦ cf h1, fun h => absurd h (Nat.not_lt_zero _)⟩
    simpa using h
  obtain ⟨hw, -⟩ := hwA B W i e₂ hs.L2 h1T
  set N := max (‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖wA W i e₂ θ‖) * (K₁m * W.T i ^ C₁)) 0 with hNdef
  have hN : ‖(2 * Real.pi : ℂ)⁻¹‖ * (∫ θ, ‖wA W i e₂ θ‖) * (K₁m * W.T i ^ C₁) ≤ N := le_max_left _ _
  have hN0 : 0 ≤ N := le_max_right _ _
  have hfAb : (Function.support (part (W.T i ^ e₁) (W.X i ^ c.A) a)).Finite :=
    (hfinP (W.X i ^ c.A)).1.subset fun p hp => (supp_part _ _ _ p hp).2
  have hwF := integrable_weight_on_line hT.2.2.1 (σ := 3 * W.ι i) (by positivity) (Y := W.X i ^ (c.A - 1)) (by positivity)
    (part (W.T i ^ e₁) (W.X i ^ c.A) a) hfAb hn1 hbar k
  let la : Finset (Fin r₂) → List (B.P → ℂ) := fun s => (s.sort).map fun _ => Al
  let lo : Finset (Fin r₂) → List (B.P → ℂ) := fun s => List.replicate r₁ Am ++ ((sᶜ).sort).map fun _ => Al
  let bd : Finset (Fin r₂) → ℝ := fun s => N ^ s.card * ((W.T i ^ 2) ^ (nmax * nmax) * Real.exp (nmax * W.T i ^ 2) *
    (K₁ * Cl ^ (lo s).length * (W.X i ^ c.A) ^ (lo s).length) * (c.R * W.T i ^ 2) ^ (la s).length)
  have hbd0 : ∀ s, 0 ≤ bd s := fun s => by
    have := add_nonneg hCl1 hCl2
    positivity
  have hla : ∀ s, ∀ a' ∈ la s, a' ∈ [Am, Al] := fun s a' ha' => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha'
    simp
  have hlo : ∀ s, ∀ a' ∈ lo s, a' ∈ [Am, Al] := fun s a' ha' => by
    rcases List.mem_append.1 ha' with h | h
    · rw [List.eq_of_mem_replicate h]; simp
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      simp
  have hnk : ∀ s : Finset (Fin r₂), (s.card + 2) * c.R ≤ nmax := fun s => by
    have : s.card ≤ r₂ := by simpa using Finset.card_le_univ s
    rw [hnmax]
    exact Nat.mul_le_mul_right _ (by omega)
  have e1 : ∀ (s : Finset (Fin r₂)) (v : ℂ), (s.sort).map (fun _ : Fin r₂ => sh Al v) = (la s).map (sh · v) := by
    intro s v; simp only [la, List.map_map]; rfl
  have e2 : ∀ (s : Finset (Fin r₂)) (v : ℂ), List.replicate r₁ (sh Am v) ++ ((sᶜ).sort).map (fun _ : Fin r₂ => sh Al v) =
      (lo s).map (sh · v) := by
    intro s v; simp only [lo, List.map_append, List.map_replicate, List.map_map]; rfl
  have hmR : ∀ (m : ℕ) (π : Fin m → B.Form), (∀ a, W.Pool c i (π a)) → ∑ a, B.rank (π a) ≤ c.R → m ≤ c.R := by
    intro m π hπ hr
    calc m = ∑ _a : Fin m, 1 := by simp
      _ ≤ ∑ a, B.rank (π a) := Finset.sum_le_sum fun a _ => hrk _ (hπ a)
      _ ≤ c.R := hr
  simp only [ArtinGalois.AuxiliaryFactorMean.term, ArtinGalois.LabelledConfigurationBounds.mainPartSum]
  have key := swap_abs ax i hι hιy (Finset.univ : Finset (Finset (Fin r₂))) (fun s => (-1 : ℂ) ^ s.card)
    (fun t : ℝ => ((W.X i ^ (c.A - 1) : ℝ) : ℂ) ^ (((3 * W.ι i : ℝ) : ℂ) + t * I) * kk (((3 * W.ι i : ℝ) : ℂ) + t * I) *
      pr (sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) (((3 * W.ι i : ℝ) : ℂ) + t * I))
        (sh (part (W.T i ^ e₁) (W.X i ^ c.A) a) (((3 * W.ι i : ℝ) : ℂ) + t * I)) ^ k)
    (fun s t cf => aux W c i e₂ s.card fun gs => integrandP W i (sh A0 (((3 * W.ι i : ℝ) : ℂ) + t * I))
      ((s.sort).map fun _ : Fin r₂ => sh Al (((3 * W.ι i : ℝ) : ℂ) + t * I))
      (List.replicate r₁ (sh Am (((3 * W.ι i : ℝ) : ℂ) + t * I)) ++
        ((sᶜ).sort).map fun _ : Fin r₂ => sh Al (((3 * W.ι i : ℝ) : ℂ) + t * I)) ((0, cf) :: gs))
    (∑ s, bd s) (Finset.sum_nonneg fun s _ => hbd0 s) hwF.2 hwF.1
    (by
      intro s _ m π hπ hr
      have H := (continuous_aux_integrandP_shift Dt hK₁ hmb (hla s) (hlo s) hO hw hN hN0 hrk s.card (hnk s) π hπ (hmR m π hπ hr)).1
      refine (H.mono (Set.subset_univ _)).congr fun x _ => ?_
      rw [e1, e2])
    (by
      intro s _ m π hπ hr t τ _
      have H := (continuous_aux_integrandP_shift Dt hK₁ hmb (hla s) (hlo s) hO hw hN hN0 hrk s.card (hnk s) π hπ (hmR m π hπ hr)).2 (t, τ)
      rw [e1, e2]
      exact H.trans (Finset.single_le_sum (fun s _ => hbd0 s) (Finset.mem_univ s)))
  convert key using 1

end ArtinGaloisProofs.A6Swap
