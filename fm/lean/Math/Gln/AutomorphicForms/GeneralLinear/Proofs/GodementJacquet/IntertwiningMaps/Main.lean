import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IntertwiningMaps.Convolution

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

theorem main : ConverseTheoremPreliminaries.St_base → St_ht → AdelicIwasawaDecomposition₃ → St_fin1 → ZetaIntegrandIntegrable → ConverseTheoremPreliminaries.SphericalHeckeGeneratorsCommute → St_rel → St_g2 → ZetaIntegralModerateGrowth → St_a0 := by
  intro hB hht hkk _ _ hhcm hrel hg2 hzmg k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hL hGl n T S' 𝒲 Θ χ 𝒬 l W' W a s₀ m
    hP hTS hSS' hTS' hSrc hW'i hW's hW hne hall
  have Cm : AdelicGLComponentProperties k n := hB.cmp k n
  have hcos := hB.cos
  have H := hht k n
  obtain ⟨hK1, hKg, -⟩ := hkk k n
  have hWadd : ∀ f f', W (f + f') = W f + W f' := by
    intro f f'; funext g
    rw [Pi.add_apply, hW, hW, hW, show (fun x => (f + f') (x * GeneralLinearGroup.map π g)) =
      (fun x => f (x * GeneralLinearGroup.map π g)) + (fun x => f' (x * GeneralLinearGroup.map π g)) from rfl, map_add, add_mul]
  have hWsmul : ∀ (c : ℂ) f, W (c • f) = c • W f := by
    intro c f; funext g
    rw [Pi.smul_apply, hW, hW, show (fun x => (c • f) (x * GeneralLinearGroup.map π g)) =
      c • (fun x => f (x * GeneralLinearGroup.map π g)) from rfl, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl 𝒬
  let P := Submodule.linearProjOfIsCompl 𝒬 C hC
  have hPf : ∀ f ∈ 𝒬, ((P f : 𝒬) : GL (Fin n) K → ℂ) = f := fun f hf =>
    congrArg Subtype.val (Submodule.linearProjOfIsCompl_apply_left hC ⟨f, hf⟩)
  have hWP : ∀ f, W (P f) ∈ 𝒲 := fun f => (hall _ (P f).2).1
  let θ : (GL (Fin n) K → ℂ) →ₗ[ℂ] (G k n → ℂ) :=
    { toFun := fun f => Θ (W (P f))
      map_add' := fun f f' => by
        simp only [map_add, Submodule.coe_add, hWadd]
        exact intertwiner_map_add hP _ _ (hWP f) (hWP f')
      map_smul' := fun c f => by
        simp only [map_smul, Submodule.coe_smul, hWsmul, RingHom.id_apply]
        exact intertwiner_map_smul hP _ _ (hWP f) }
  have hθ : ∀ f ∈ 𝒬, θ f = Θ (W f) := fun f hf => by
    show Θ (W (P f)) = _
    rw [hPf f hf]
  have hembT : ∀ (x : GL (Fin n) K), ∀ v ∈ T, gv v (emb ι x : G k n) = 1 := fun x v hv =>
    (hGl.pr.2 n x).2.1 v (fun h => Finset.disjoint_left.mp hTS hv h)
  have hπι : ∀ x : GL (Fin n) K, GeneralLinearGroup.map π (emb ι x : G k n) = x := fun x => (hGl.pr.2 n x).1
  have hWrt : ∀ f (y : GL (Fin n) K), (fun g => W f (g * emb ι y)) = W (fun x => f (x * y)) := by
    intro f y; funext g
    rw [hW, hW, hW'i, map_mul, hπι]
    congr 2
    funext x
    rw [mul_assoc]
  have hθrt : ∀ p ∈ 𝒬, ∀ y ∈ Kp n, (fun g => θ p (g * emb ι y)) = θ (fun x => p (x * y)) := by
    intro p hp y hy
    have hpy : (fun x => p (x * y)) ∈ 𝒬 := (hSrc.ind p hp).2.2.1 y hy
    rw [hθ p hp, ← (hP.rt (W p) _ (hembT y) (hall p hp).1).2, hWrt, hθ _ hpy]
  have hLG : ∀ f ∈ 𝒬, LG (emb ι) (θ f) := fun f hf => by
    obtain ⟨r, hr⟩ := (hP.aut (W f) (hall f hf).1).1
    rw [hθ f hf]
    exact (hzmg k K μ Kp Ts ι π S hL hGl n n r (emb ι) (hGl.hm n)).1 _ hr
  have hCnv : ∀ f ∈ 𝒬, ∀ f' ∈ 𝒬, ∀ β, Cpt β → Cnv μ (MonoidHom.id _) β f f' → Cnv μ (emb ι) β (θ f) (θ f') := by
    intro f hf f' hf' β hβ hc
    have hl := (hall f hf).2.2 f' β hβ hc
    have hWf' : W f' = fun g => ∫ x, ex0 (fun y => W f (g * emb ι y)) x * β x ∂muM μ n n := by
      funext g
      have h2 := hl (GeneralLinearGroup.map π g)
      simp only at h2
      rw [hW, h2, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [ex0]
      split_ifs with h
      · rw [hW, hW'i, map_mul, hπι]
        simp only [MonoidHom.id_apply]
        ring
      · simp
    intro g
    rw [hθ f' hf', hθ f hf, hWf', map_convolution_comm hL hGl hP hTS (W f) (hall f hf).1 β hβ]
  have hRel := hg2 K μ Kp Ts hL n χ 𝒬 (G k n) (emb ι) θ hSrc
    (fun f hf => ⟨hLG f hf, fun f' hf' β hβ hc => hCnv f hf f' hf' β hβ hc⟩) s₀ m
  let A0 : Set (G k n → ℂ) := {F | ∃ p ∈ 𝒬, ∃ κ : G k n, InAdelicMaximalCompact κ ∧ F = fun g => θ p (g * κ)}
  let 𝒜 : Submodule ℂ (G k n → ℂ) := Submodule.span ℂ A0
  have hθ𝒜 : ∀ p ∈ 𝒬, θ p ∈ 𝒜 := fun p hp =>
    Submodule.subset_span ⟨p, hp, 1, hK1, by funext g; rw [mul_one]⟩
  have hkk𝒜 : ∀ Φ ∈ 𝒜, ∀ κ : G k n, InAdelicMaximalCompact κ → (fun g => Φ (g * κ)) ∈ 𝒜 := by
    intro Φ hΦ κ hκ
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, κ', hκ', rfl⟩ := hx
      refine Submodule.subset_span ⟨p, hp, κ * κ', (hKg κ hκ).2.2.1 κ' hκ', ?_⟩
      funext g; show θ p (g * κ * κ') = θ p (g * (κ * κ')); rw [mul_assoc]
    | zero => exact 𝒜.zero_mem
    | add x y _ _ hx hy => exact 𝒜.add_mem hx hy
    | smul c x _ hx => exact 𝒜.smul_mem c hx
  have hsatW : ∀ f, ∀ v ∉ S', Sat v (W f) (a v) := by
    intro f v hv
    have hvS : v ∉ S := fun h => hv (hSS' h)
    have hoff : ∀ g (x : GL (Fin n) (v.adicCompletion k)), GeneralLinearGroup.map π (g * finitePlaceEmbedding v x) = GeneralLinearGroup.map π g := by
      intro g x; rw [map_mul, hGl.off n v hvS x, mul_one]
    refine ⟨(hW's v hv).1, fun x hx g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · rw [hW, hW, hoff, (hW's v hv).2.1 x hx]
    · rw [GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi]
      simp only [hW, hoff]
      rw [← Finset.mul_sum, ← GeneralLinearForms.Proofs₂.JointEigenfunctionsSpan.hecke_sum hcos v i ϖ hϖ hi, (hW's v hv).2.2 ϖ hϖ i hi]
      ring
  have hdecK : ∀ κ' : G k n, InAdelicMaximalCompact κ' → ∃ y0 ∈ Kp n, ∃ κ'' : G k n, InAdelicMaximalCompact κ'' ∧ κ' = emb ι y0 * κ'' ∧
      ∀ x, κ'' * emb ι x = emb ι x * κ'' := by
    intro κ' hκ'
    have hy0 := (hGl.kk n).2 κ' hκ'
    have hIy := (hGl.kk n).1 _ hy0
    refine ⟨GeneralLinearGroup.map π κ', hy0, (emb ι (GeneralLinearGroup.map π κ'))⁻¹ * κ',
      (hKg _ (hKg _ hIy).1).2.2.1 κ' hκ', by rw [mul_inv_cancel_left], fun x => ?_⟩
    refine (hGl.pr.2 n x).2.2.2 _ ?_
    rw [map_mul, map_inv, hπι, inv_mul_cancel]
  refine ⟨𝒜, ⟨?_, ?_, ?_, hkk𝒜, ?_, ?_⟩, ?_⟩
  · obtain ⟨f, hf, hWf⟩ := hne
    intro h
    have h1 := hθ𝒜 f hf
    rw [h, Submodule.mem_bot, hθ f hf] at h1
    exact (hP.aut (W f) (hall f hf).1).2.2 hWf h1
  · intro Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, κ, hκ, rfl⟩ := hx
      obtain ⟨r, hr⟩ := (hP.aut (W p) (hall p hp).1).1
      exact ⟨r, moderateGrowthOfOrder_right_translate H r _ (by rw [hθ p hp]; exact hr) κ⟩
    | zero => exact ⟨0, moderateGrowthOfOrder_zero⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨r', hr'⟩ := hy
      exact ⟨max r r', moderateGrowthOfOrder_add _ _ _ (moderateGrowthOfOrder_mono H (le_max_left r r') _ hr) (moderateGrowthOfOrder_mono H (le_max_right r r') _ hr')⟩
    | smul c x _ hx =>
      obtain ⟨r, hr⟩ := hx
      exact ⟨r, moderateGrowthOfOrder_smul r c x hr⟩
  · intro Φ hΦ v hv
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, κ, hκ, rfl⟩ := hx
      have hs := sat_Θ hcos Cm hP v (fun h => hv (hTS' h)) (a v) (W p) (hall p hp).1 (hsatW p v hv)
      rw [← hθ p hp] at hs
      exact satake_right_translate Cm hhcm v (a v) (θ p) hs κ (hκ.2 v)
    | zero => exact sat_zero hcos v (a v) (hW's v hv).1
    | add x y _ _ hx hy => exact sat_add hcos v _ _ _ hx hy
    | smul c x _ hx => exact sat_smul hcos v _ c _ hx
  · intro Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, κ', hκ', rfl⟩ := hx
      obtain ⟨y0, hy0, κ'', -, e, hcomm⟩ := hdecK κ' hκ'
      haveI := (hSrc.ind p hp).2.2.2
      let L : (GL (Fin n) K → ℂ) →ₗ[ℂ] (G k n → ℂ) := (LinearMap.funLeft ℂ ℂ (fun g : G k n => g * κ'')).comp θ
      refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ {f' | ∃ κ ∈ Kp n, f' = fun g => p (g * κ)}).map L) ?_
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨κ, hκ, rfl⟩
      refine ⟨fun g => p (g * (κ * y0)), Submodule.subset_span ⟨κ * y0, (Kp n).mul_mem hκ hy0, rfl⟩, ?_⟩
      funext g
      show θ (fun g => p (g * (κ * y0))) (g * κ'') = θ p (g * emb ι κ * κ')
      rw [← hθrt p hp _ ((Kp n).mul_mem hκ hy0)]
      show θ p (g * κ'' * emb ι (κ * y0)) = θ p (g * emb ι κ * κ')
      rw [mul_assoc, hcomm, map_mul, e, mul_assoc, mul_assoc]
    | zero =>
      refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.mpr ?_)
      rintro _ ⟨κ, -, rfl⟩
      exact (Submodule.mem_bot ℂ).mpr rfl
    | add x y _ _ hx hy =>
      refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {F | ∃ κ ∈ Kp n, F = fun g => x (g * emb ι κ)} ⊔
        Submodule.span ℂ {F | ∃ κ ∈ Kp n, F = fun g => y (g * emb ι κ)}) (Submodule.span_le.mpr ?_)
      rintro _ ⟨κ, hκ, rfl⟩
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨κ, hκ, rfl⟩) (Submodule.subset_span ⟨κ, hκ, rfl⟩)
    | smul c x _ hx =>
      refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {F | ∃ κ ∈ Kp n, F = fun g => x (g * emb ι κ)})
        (Submodule.span_le.mpr ?_)
      rintro _ ⟨κ, hκ, rfl⟩
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨κ, hκ, rfl⟩)
  · have hA0 : A0 ⊆ {F | Rel μ Ts (emb ι) 𝒜 s₀ m (fun _ => 1) F} := by
      rintro _ ⟨p, hp, κ', hκ', rfl⟩
      have hR0 := hRel p hp (hall p hp).2.1
      have hle : 𝒬.map θ ≤ 𝒜 := by
        rintro _ ⟨f, hf, rfl⟩
        exact hθ𝒜 f hf
      have hR1 := ((hrel K μ Kp Ts hL n (G k n) (emb ι) (𝒬.map θ) s₀ m (fun _ => 1)).2 _ hR0).1 𝒜 hle
      obtain ⟨y0, hy0, κ'', hI'', e, hcomm⟩ := hdecK κ' hκ'
      have hIy := (hGl.kk n).1 _ hy0
      have hR2 := ((hrel K μ Kp Ts hL n (G k n) (emb ι) 𝒜 s₀ m (fun _ => 1)).2 _ hR1).2 y0 hy0 κ''
        (fun x => hcomm x) (fun F hF => ⟨hkk𝒜 F hF κ'' hI'', hkk𝒜 F hF _ hIy⟩)
      rw [← e] at hR2
      exact hR2
    intro Φ hΦ
    exact (hrel K μ Kp Ts hL n (G k n) (emb ι) 𝒜 s₀ m (fun _ => 1)).1 Φ (Submodule.span_mono hA0 hΦ)
  · intro Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, hp, κ, hκ, rfl⟩ := hx
      exact invQ_right_translate n (θ p) (by rw [hθ p hp]; exact (hP.aut (W p) (hall p hp).1).2.1) κ
    | zero => exact rationalInvariant_zero n
    | add x y _ _ hx hy => exact rationalInvariant_add n _ _ hx hy
    | smul c x _ hx => exact rationalInvariant_smul n c _ hx

end GeneralLinearForms.GodementJacquet.ConvolutionCommutation
