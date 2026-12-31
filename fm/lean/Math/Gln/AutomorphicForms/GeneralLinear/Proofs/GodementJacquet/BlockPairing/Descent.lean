import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.ZetaRelation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DescentByCuspPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

variable [IsTotallyReal k] [AdeleTopologyProperties k] {i l : ℕ}
variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {μ : Measure K}
  {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {ι : K →ₙ+* Ad k} {π : Ad k →+* K} {S : Finset (Pl k)}

theorem blk_mem (hbl : AllBlockMatrixIdentities) (hkk : AdelicIwasawaDecomposition₃) (hG : Gl Kp Ts ι π S) (i : ℕ) (κ : GL (Fin l) K) (hκ : κ ∈ Kp l) :
    (bl 1 κ : GL (Fin (i + l)) K) ∈ Kp (i + l) ∧ (bl 1 (emb ι κ) : G k (i + l)) = emb ι (bl 1 κ) ∧
      lnd (emb ι κ : G k l) = 0 := by
  have h1 : InAdelicMaximalCompact (emb ι κ : G k l) := (hG.kk l).1 κ hκ
  have h2 := (hkk k l).2.1 _ h1
  have h3 : InAdelicMaximalCompact (bl (1 : G k i) (emb ι κ)) := h2.2.2.2 i
  have e : (bl 1 (emb ι κ) : G k (i + l)) = emb ι (bl 1 κ) := by
    rw [(((hbl K i l).map (Ad k) 1 κ).2 ι).1, map_one]
  have h4 := (hG.kk (i + l)).2 _ h3
  rw [e, (hG.pr.2 (i + l) (bl 1 κ)).1] at h4
  exact ⟨h4, e, h2.2.1⟩

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → St_ht → AllBlockMatrixIdentities → AdelicIwasawaDecomposition₃ → St_fin1 → St_rel → ZetaIntegralModerateGrowth → NonzeroCuspidalEigenfunction → GodementJacquetNonzeroVectorCuspForm → ConstantTermPairingProperties → ConstantTermSatakeParameters →
    PoleClearingRankInduction → St_down := by
  intro hb _ ht hbl hkk _ hrel zmg nv gjv dn1 dn2 dz3 k _ _ _ _ K _ _ _ _ μ Kp Ts ι π S hL hG L i l S' a s₀ m h ℬ z c w hGJ hSS
    hi hF hw hz hP
  obtain ⟨y, S₁, b, ω, e, Θ₁, hΘ₁, hC, hV, hne⟩ := step1 ht hbl hkk nv hF.ne hF.mg hF.kk hi hw hz hP
  let S'' := S' ∪ S₁
  have hV' : ModerateHeckeVector S'' b ω e := moderateHeckeVector_mono Finset.subset_union_right hV
  have he0 : e ≠ 0 := by
    rintro rfl; apply hne; funext d; simp [dn, dnI]
  obtain ⟨h₀, hPar, hgj⟩ := gjv k K μ Kp Ts ι π S hL hG L i hi S'' b ω e hGJ (hSS.trans Finset.subset_union_left)
    hC.2.2.2.1 hV' he0
  let 𝒜 : Submodule ℂ (G k l → ℂ) := Submodule.span ℂ {Φ | ∃ e' Θ, ModerateHeckeVector S'' b ω e' ∧ Θ ∈ ℬ ∧ Φ = dn w y e' Θ}
  have h𝒜 : ∀ e' Θ, ModerateHeckeVector S'' b ω e' → Θ ∈ ℬ → dn w y e' Θ ∈ 𝒜 := fun e' Θ h1 h2 => Submodule.subset_span ⟨e', Θ, h1, h2, rfl⟩
  let bb : Sys k := fun v => (b v).map (· * ((q v ^ (-y) : ℝ) : ℂ))
  have hS' : ∀ v, v ∉ S'' → v ∉ S' := fun v hv h => hv (Finset.mem_union_left _ h)
  have hle : ∀ v ∉ S'', bb v ≤ a v := fun v hv => by
    obtain ⟨r, hr⟩ := hF.mg Θ₁ hΘ₁
    exact (dn2 k i l r z c w y ω Θ₁ e S'' b v (a v) hC hr (hP _ hΘ₁).1 hV' hv (hF.sat _ hΘ₁ v (hS' v hv))).1 hne
  have hsat : ∀ e' Θ, ModerateHeckeVector S'' b ω e' → Θ ∈ ℬ → ∀ v ∉ S'', Sat v (dn w y e' Θ) (a v - bb v) := fun e' Θ h1 h2 v hv => by
    obtain ⟨r, hr⟩ := hF.mg Θ h2
    exact (dn2 k i l r z c w y ω Θ e' S'' b v (a v) hC hr (hP _ h2).1 h1 hv (hF.sat _ h2 v (hS' v hv))).2 (hle v hv)
  have hall := fun e' Θ (h1 : ModerateHeckeVector S'' b ω e') (h2 : Θ ∈ ℬ) => dn_all dn1 hC (rapidlyDecreasingCentral_of_moderateHeckeVector h1) ⟨hF.mg Θ h2, (hP Θ h2).1⟩
  refine ⟨S'', Finset.subset_union_left, -y, ⟨i, hi, e, h₀⟩, b, fun v => a v - bb v, 𝒜, hPar,
    fun v hv => (add_tsub_cancel_of_le (hle v hv)).symm, ?_, ?_⟩
  · have hh' : (fun s : ℂ => h s * L ⟨i, hi, e, h₀⟩ (s - ((-y : ℝ) : ℂ))) = fun s => h s * L ⟨i, hi, e, h₀⟩ (s + y) := by
      funext s; congr 2; push_cast; ring
    rw [hh']
    refine ⟨fun hbot => hne ?_, ?_, fun Φ hΦ v hv => ?_, fun Φ hΦ κ hκ => ?_, ?_, fun Φ hΦ => ?_⟩
    · have := h𝒜 e Θ₁ hV' hΘ₁
      rw [hbot] at this
      exact (Submodule.mem_bot ℂ).1 this
    · exact span_ind (P := MGs) (by rintro _ ⟨e', Θ, h1, h2, rfl⟩; exact (hall e' Θ h1 h2).2.1) moderateGrowth_zero
        (fun c x y => moderateGrowth_smul_add ht c)
    · exact span_ind (P := fun Φ => Sat v Φ (a v - bb v)) (by rintro _ ⟨e', Θ, h1, h2, rfl⟩; exact hsat e' Θ h1 h2 v hv)
        (sat_zero (hsat e Θ₁ hV' hΘ₁ v hv).1) (fun c x y => sat_lin hb.cos c) Φ hΦ
    · refine span_ind (P := fun Φ => (fun g => Φ (g * κ)) ∈ 𝒜) ?_ 𝒜.zero_mem
        (fun c x y hx hy => 𝒜.add_mem (𝒜.smul_mem c hx) hy) Φ hΦ
      rintro _ ⟨e', Θ, h1, h2, rfl⟩
      have hk := (hkk k l).2.1 κ hκ
      rw [dn_tr (hbl _ i l) hb.om Θ κ hk.2.1]
      exact h𝒜 _ _ h1 (hF.kk Θ h2 _ (hk.2.2.2 i))
    · intro Φ hΦ
      refine span_ind (P := fun Φ : G k l → ℂ => FiniteDimensional ℂ
        (Submodule.span ℂ {F : G k l → ℂ | ∃ κ ∈ Kp l, F = fun g => Φ (g * emb ι κ)})) ?_ ?_ ?_ Φ hΦ
      · rintro _ ⟨e', Θ, h1, h2, rfl⟩
        obtain ⟨Dn, hDn⟩ := dn_ext ht dn1 hC (rapidlyDecreasingCentral_of_moderateHeckeVector h1)
        have := hF.fin Θ h2
        refine Submodule.finiteDimensional_of_le
          (S₂ := (Submodule.span ℂ {F | ∃ κ ∈ Kp (i + l), F = fun g => Θ (g * emb ι κ)}).map Dn) (Submodule.span_le.2 ?_)
        rintro _ ⟨κ, hκ, rfl⟩
        obtain ⟨m1, m2, m3⟩ := blk_mem hbl hkk hG i κ hκ
        rw [dn_tr (hbl _ i l) hb.om Θ _ m3, m2]
        have hmem : (fun g => Θ (g * emb ι (bl 1 κ))) ∈ ℬ := hF.kk Θ h2 _ ((hG.kk _).1 _ m1)
        exact ⟨_, Submodule.subset_span ⟨bl 1 κ, m1, rfl⟩, hDn _ ⟨hF.mg _ hmem, (hP _ hmem).1⟩⟩
      · refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
        rintro _ ⟨κ, -, rfl⟩
        exact (Submodule.mem_bot ℂ).2 rfl
      · intro c x y hx hy
        refine Submodule.finiteDimensional_of_le
          (S₂ := Submodule.span ℂ {F | ∃ κ ∈ Kp l, F = fun g => x (g * emb ι κ)} ⊔
            Submodule.span ℂ {F | ∃ κ ∈ Kp l, F = fun g => y (g * emb ι κ)}) (Submodule.span_le.2 ?_)
        rintro _ ⟨κ, hκ, rfl⟩
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ c (Submodule.subset_span ⟨κ, hκ, rfl⟩)))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨κ, hκ, rfl⟩))
    · refine (hrel K μ Kp Ts hL l (G k l) (emb ι) 𝒜 s₀ m _).1 Φ (Submodule.span_mono ?_ hΦ)
      rintro _ ⟨e', Θ, h1, h2, rfl⟩
      exact rel_gen ht dn1 zmg dz3 hL hG hC hF (fun Θ hΘ => (hP Θ hΘ).1) _ hgj 𝒜 h𝒜 e' h1 Θ h2
  · exact span_ind (P := IsInvariantRationalUnipotentFromRow l) (by rintro _ ⟨e', Θ, h1, h2, rfl⟩; exact (hall e' Θ h1 h2).2.2) (fun _ _ _ => rfl)
      (fun c x y => invQ_smul_add c)

end GeneralLinearForms.GodementJacquet.DescentByCuspPairing
