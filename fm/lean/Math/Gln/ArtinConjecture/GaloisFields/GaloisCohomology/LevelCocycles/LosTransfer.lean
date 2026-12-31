import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.CoefficientModule

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Classical NumberField Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section

theorem ArtinGaloisProofs.TameLevelCocycles.ramifiedLevelCocyclesLos_holds : ArtinGaloisProofs.TameLevelCocycles.RamifiedLevelCocyclesLos := by
  unfold ArtinGaloisProofs.TameLevelCocycles.RamifiedLevelCocyclesLos
  intro C _ p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 _ _
  refine ⟨⊥, inferInstance, ?_⟩
  intro d10 S x₀ x₁ r₀ r₁ _ hat d11 Q _ hQ _ A _ _ _ hjet d _ ρ ρ' hρt hρt' η η0 ηm hη X hM hτ z hz ε hε
  have hF : S.F = d9.F := hat.F
  have ok : Ok S.δ S.s d9.F := hF ▸ S.mod.ok
  have hl : IsLift S.δ S.s d9.F r₀ := hF ▸ hat.l0
  have hu : UnrOff S.δ d9.F (fun P => (p : Zb) ∈ P) r₀ := hF ▸ ArtinGaloisProofs.LevelCocycleSignTwist.unr_at _ hat.pts.at0 S.unr
  have fd := S.fd
  obtain ⟨A₀, f, ρ₀, hf, hfin, hlim, hm, -⟩ := hρt.model
  obtain ⟨A₀', f', ρ₀', hf', hfin', hlim', hm', -⟩ := hρt'.model
  have := A₀.lr
  have := A₀'.lr
  have hfo : ∀ o : OE S.E, f (algebraMap (OE S.E) A₀.R o) = algebraMap S.E A (ArtinGaloisProofs.LevelCocycleSignTwist.oE S.E o) := hf
  have hfo' : ∀ o : OE S.E, f' (algebraMap (OE S.E) A₀'.R o) = algebraMap S.E A (ArtinGaloisProofs.LevelCocycleSignTwist.oE S.E o) := hf'
  obtain ⟨lam, lam1, lam2⟩ := ArtinGaloisProofs.LevelCocycleSignTwist.lam_ex hjet.res η0 hη
  have hchi : ∀ a ∈ EventuallyGaloisSequences d9.F, ∀ b ∈ EventuallyGaloisSequences d9.F, ultralimitQuadraticCharacter S.δ (a * b) = ultralimitQuadraticCharacter S.δ a * ultralimitQuadraticCharacter S.δ b :=
    fun a _ b _ => ArtinGaloisProofs.LevelCocycleSignTwist.ultralimitSign_mul ok a b
  have hρ : IsTwistedGroupHom (ultralimitQuadraticCharacter S.δ) (EventuallyGaloisSequences d9.F) ρ := fun a ha b hb => by
    rw [hm _ (mul_mem ha hb), hm a ha, hm b hb, hlim.hom a ha b hb]
    exact ((ArtinGaloisProofs.ObstructionCocycle.mp f).map_mul _ _).trans (congrArg _ (ArtinGaloisProofs.ObstructionCocycle.th_mp f _ _))
  have hρ' : IsTwistedGroupHom (ultralimitQuadraticCharacter S.δ) (EventuallyGaloisSequences d9.F) ρ' := fun a ha b hb => by
    rw [hm' _ (mul_mem ha hb), hm' a ha, hm' b hb, hlim'.hom a ha b hb]
    exact ((ArtinGaloisProofs.ObstructionCocycle.mp f').map_mul _ _).trans (congrArg _ (ArtinGaloisProofs.ObstructionCocycle.th_mp f' _ _))
  set Z := ArtinGaloisProofs.LevelCocycleSignTwist.etaPartMatrix lam S.δ X ρ ρ' with hZ
  obtain ⟨B, hB, hunif⟩ := ArtinGaloisProofs.LevelCocycleSignTwist.z_unif fd lam S.δ X hfo hfo' hfin hfin' (EventuallyGaloisSequences d9.F) hm hm'
  have p1 := ArtinGaloisProofs.LevelCocycleSignTwist.norm_p_lt (p := p)
  have p0 := ArtinGaloisProofs.LevelCocycleSignTwist.norm_p_pos (p := p)
  obtain ⟨M, hMB⟩ : ∃ M : ℕ, ‖(p : Ql p)‖ ^ M * B ≤ 1 := by
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (|B| + 1)⁻¹ by positivity) p1
    refine ⟨M, (mul_le_mul hM.le (le_abs_self B |>.trans (le_add_of_nonneg_right zero_le_one))
      ?_ (by positivity)).trans (inv_mul_cancel₀ (by positivity)).le⟩
    have h1 : (fun _ => (1 : G)) ∈ EventuallyGaloisSequences d9.F := Filter.Eventually.of_forall fun _ => one_mem _
    exact (norm_nonneg _).trans (hB _ h1 ⟨0, (Fact.out : p.Prime).pos⟩ ⟨0, (Fact.out : p.Prime).pos⟩)
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε * ‖(p : Ql p)‖ ^ M by positivity) p1
  obtain ⟨j, hj⟩ := hunif K
  obtain ⟨σ, hσ, hσk⟩ := hlim.lev (j + 1)
  obtain ⟨σ', hσ', hσk'⟩ := hlim'.lev (j + 1)
  let V : (ℕ → G) → ArtinGaloisProofs.LevelCocycleSignTwist.CoefficientMatrixModule S.E K := fun g => ArtinGaloisProofs.LevelCocycleSignTwist.pk S.E K M (Z g)
  let key : (ℕ → G) → GL (Fin p) (A₀.R ⧸ Ring.jacobson A₀.R ^ (j + 1)) ×
      GL (Fin p) (A₀'.R ⧸ Ring.jacobson A₀'.R ^ (j + 1)) × ℤˣ := fun g =>
    (ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk _) (ρ₀ g), ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk _) (ρ₀' g), ultralimitQuadraticCharacter S.δ g)
  let keyN : ℕ → G → GL (Fin p) (A₀.R ⧸ Ring.jacobson A₀.R ^ (j + 1)) ×
      GL (Fin p) (A₀'.R ⧸ Ring.jacobson A₀'.R ^ (j + 1)) × ℤˣ := fun n c => (σ n c, σ' n c, chi S.δ c)
  have hkey : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), keyN n (g n) = key g := fun g hg => by
    filter_upwards [hσk g hg, hσk' g hg, ArtinGaloisProofs.LevelCocycleSignTwist.eventually_chi_eq_ultralimitSign S.δ g] with n a b c
    exact Prod.ext a.symm (Prod.ext b.symm c)
  have hV : ∀ g ∈ EventuallyGaloisSequences d9.F, ∀ h ∈ EventuallyGaloisSequences d9.F, key g = key h → V g = V h := fun g hg h hh e => by
    obtain ⟨e1, e2, e3⟩ : _ ∧ _ ∧ _ := ⟨congrArg Prod.fst e, congrArg (fun t => t.2.1) e, congrArg (fun t => t.2.2) e⟩
    exact ArtinGaloisProofs.LevelCocycleSignTwist.reductionClass_eq_of_norm_sub_le hMB (hB g hg) (hB h hh) le_rfl (hj g hg h hh e1 e2 e3)
  have hcst : ∀ c ∈ Gal d9.F, (fun _ => c) ∈ EventuallyGaloisSequences d9.F ∧ Z (fun _ => c) = z c := fun c hc =>
    ⟨Filter.Eventually.of_forall fun _ => hc, ArtinGaloisProofs.LevelCocycleSignTwist.z_eq lam1 (hz c hc)⟩
  let w := ArtinGaloisProofs.LevelCocycleSignTwist.lev key V d9.F keyN
  have := ArtinGaloisProofs.LevelCocycleSignTwist.finiteO S.E fd K
  refine ⟨ArtinGaloisProofs.LevelCocycleSignTwist.CoefficientMatrixModule S.E K, inferInstance, inferInstanceAs (Finite (Fin p → Fin p → _)),
    ArtinGaloisProofs.LevelCocycleSignTwist.act S.δ d9.F r₀ K, ArtinGaloisProofs.LevelCocycleSignTwist.pk S.E K M, ⟨K, fun x => ?_⟩,
    ArtinGaloisProofs.LevelCocycleSignTwist.act_add, ArtinGaloisProofs.LevelCocycleSignTwist.act_one hl.hom,
    fun g hg h hh x => ArtinGaloisProofs.LevelCocycleSignTwist.act_mul ok hl.hom hg hh x,
    ArtinGaloisProofs.LevelCocycleSignTwist.act_c1s fd ok hl hu, fun c hc c' hc' e i k => ?_, w, ?_, fun c hc => ?_⟩
  · ext a b
    rw [Matrix.smul_apply]
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (x a b)
    rw [← ht, ← map_nsmul, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul, Nat.cast_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · obtain ⟨g1, e1⟩ := hcst c hc
    obtain ⟨g2, e2⟩ := hcst c' hc'
    have := ArtinGaloisProofs.LevelCocycleSignTwist.norm_sub_le_of_pk_eq hMB (fun a b => e1 ▸ hB _ g1 a b) (fun a b => e2 ▸ hB _ g2 a b) e i k
    exact lt_of_mul_lt_mul_left ((this.trans_lt hK).trans_eq (mul_comm _ _)) (by positivity)
  · have hz1 : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        Z1 (Gal d9.F) (ArtinGaloisProofs.LevelCocycleSignTwist.act S.δ d9.F r₀ K) (w n) := by
      refine ArtinGaloisProofs.LevelCocycleSignTwist.lev_z1 hkey hV _ fun g hg h hh => ?_
      filter_upwards [hρt'.red g hg K, ArtinGaloisProofs.LevelCocycleSignTwist.mem_ultraGal_iff.1 hg, ArtinGaloisProofs.LevelCocycleSignTwist.eventually_chi_eq_ultralimitSign S.δ g] with n hn hgn hc
      choose o ho ho' using hn
      refine ArtinGaloisProofs.LevelCocycleSignTwist.pk_cocycle hgn hMB (hB _ (mul_mem hg hh)) (hB g hg) (hB h hh) (o := Matrix.of o) ho ?_
      rw [hc]
      exact ArtinGaloisProofs.LevelCocycleSignTwist.zfun_mul_cocycle lam1 lam2 hη ηm hρ hρ' hchi hM hg hh ho'
    have hτ0 : ∀ i, ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), w n ((Q n).τ i) = 0 := fun i => by
      have ht : (fun n => (Q n).τ i) ∈ EventuallyGaloisSequences d9.F := Filter.Eventually.of_forall fun n => ((hQ n).tame i).1.2
      filter_upwards [ArtinGaloisProofs.LevelCocycleSignTwist.lev_ev hkey hV ht] with n hn
      refine hn.trans ?_
      have e : Z (fun n => (Q n).τ i) = 0 := ArtinGaloisProofs.LevelCocycleSignTwist.z_eq lam1 (by
        rw [hτ i]; simp [ArtinGaloisProofs.LevelCocycleSignTwist.em, ArtinGaloisProofs.LevelCocycleSignTwist.Phi])
      show ArtinGaloisProofs.LevelCocycleSignTwist.pk S.E K M (Z _) = 0
      rw [e]
      ext a b
      have e0 := ArtinGaloisProofs.LevelCocycleSignTwist.qp_oE_eq_quotient_mk (E := S.E) (K := K) 0
      simpa [ArtinGaloisProofs.LevelCocycleSignTwist.pk] using e0
    filter_upwards [hz1, hσ, hσ', Filter.eventually_all.2 hτ0] with n h1 h2 h3 h4
    refine ⟨h1, ?_, h4, fun g hg => if_neg hg⟩
    obtain ⟨N₁, hN₁, hN₁'⟩ := ArtinGaloisProofs.LevelCocycleSignTwist.lift_level j ok h2.1 h2.2
    obtain ⟨N₂, hN₂, hN₂'⟩ := ArtinGaloisProofs.LevelCocycleSignTwist.lift_level j ok h3.1 h3.2
    refine ⟨N₁ ⊔ N₂, ArtinGaloisProofs.LevelCocycleSignTwist.lev_sup' hN₁ hN₂, fun g hg u hu' => ?_⟩
    obtain ⟨-, uδ, u1⟩ := hN₁' u (ArtinGaloisProofs.ObstructionCocycle.gal_anti le_sup_left hu'.2)
    obtain ⟨-, -, u2⟩ := hN₂' u (ArtinGaloisProofs.ObstructionCocycle.gal_anti le_sup_right hu'.2)
    have e : keyN n (g * u) = keyN n g := by
      show (σ n (g * u), σ' n (g * u), chi S.δ (g * u)) = _
      rw [ArtinGaloisProofs.LevelCocycleSignTwist.twistedHom_mul_of_map_eq_one h2.1.hom hg hu'.1 u1, ArtinGaloisProofs.LevelCocycleSignTwist.twistedHom_mul_of_map_eq_one h3.1.hom hg hu'.1 u2,
        ArtinGaloisProofs.ObstructionCocycle.chi_stab uδ]
    show ArtinGaloisProofs.LevelCocycleSignTwist.lev key V d9.F keyN n (g * u) = ArtinGaloisProofs.LevelCocycleSignTwist.lev key V d9.F keyN n g
    simp only [ArtinGaloisProofs.LevelCocycleSignTwist.lev, e, if_pos hg, if_pos (mul_mem hg hu'.1)]
  · filter_upwards [ArtinGaloisProofs.LevelCocycleSignTwist.lev_ev hkey hV (hcst c hc).1] with n hn
    exact hn.trans (congrArg (ArtinGaloisProofs.LevelCocycleSignTwist.pk S.E K M) (hcst c hc).2)
