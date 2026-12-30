import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Occurrence

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

namespace AutomorphyLifting
open _root_.TameTaylorWilesSystems hiding Aut
open MinimalSystemOccurrence

theorem systemSmallAuxiliaryLevel_of_weightZero (hU : AutomorphyLifting.UnitaryFormsExistOddRank) (hA : AutomorphyLifting.T.AutOf0) (hS : AutomorphyLifting.LR.T.TaylorWilesSystemExists) (hO : AutomorphyLifting.T.Out0) (hC : AutomorphyLifting.CrystallineWeightZeroOddRank)
    (hF : _root_.TameTaylorWilesSystems.T.FinIdx) (hAt : PolarisedDeformation.K.At) (hLo : PolarisedDeformation.K.Lo) (hG : BaseChangeAndInduction.Glob) : AutomorphyLifting.SystemSmallAuxiliaryLevel := by
  intro l a _ K _ ι π' R' P₃ T hk hbf hmax₃ hs₃ hl₃ hCov
  have ha : 0 < a := lt_trans zero_lt_one hk.one
  have hfk : FiniteDimensional ℚ K := inferInstance
  have hu : π'.Unitary := hk.w0.1.1
  obtain ⟨w₃, hw₃⟩ : ∃ w : Pl K, (PolarisedDeformation.pt K P₃ hmax₃).v = w := ⟨_, rfl⟩
  have hov₃ : Ov w₃ P₃ := hw₃ ▸ UnitaryFormTowers.liesOver_place₂ hmax₃
  have same₃ : ∀ P'', Ov w₃ P'' → Same K P₃ P'' := fun P'' h => UnitaryFormTowers.same_place_of_liesOver hov₃ h
  have inU₃ : ∀ P'', Ov w₃ P'' → Same (PolarisedDeformation.kp K) P₃ P'' := fun P'' h => UnitaryFormTowers.same_mono (UnitaryFormTowers.subfield_le_self K) (same₃ P'' h)
  have gd₃ : Gd (PolarisedDeformation.kp K) ∅ w₃ := fun P'' h => by
    obtain ⟨g, hg, rfl⟩ := same₃ P'' h
    exact ⟨fun P' hP' => absurd hP' (Finset.notMem_empty _), UnitaryFormTowers.spl_conj hs₃ hg⟩
  have l₃ : (l : 𝓞 K) ∉ w₃.asIdeal := fun h => hl₃ ((UnitaryFormTowers.natCast_mem_iff_of_liesOver hov₃ l).2 h)
  obtain ⟨𝒢, -, -, h𝒢⟩ := hU l a K ι hk.odd hk.one hbf
  obtain ⟨𝒟⟩ := h𝒢 0 UnitaryFormTowers.isDominantConjSelfDualWeight_zero
  obtain ⟨mf, hmf⟩ := UnitaryFormTowers.iso_deep (v := w₃) (hG K a π' w₃ ha).1
  set M := 1 + mf
  have hM1 : 1 ≤ M := Nat.le_add_right 1 _
  set Q : Finset (Pl K) := {w₃}
  set J : ∀ w : Pl K, Subgroup (Gv w a) := fun w => SymplecticTransfer.PrincipalCongruenceSubgroupGL w (Fin a) M
  have hQgd : ∀ w ∈ Q, Gd (PolarisedDeformation.kp K) ∅ w := fun w hw => by
    rw [Finset.mem_singleton.1 hw]; exact gd₃
  obtain ⟨E₁, hE₁, hρ₁⟩ := 𝒢.int
  obtain ⟨E₀, hE₁₀, hE₀, -, hE₀'⟩ := HeckeEigensystems.exists_field K hfk hk.att.1 E₁ hE₁ ∅ (2 ^ a)
  refine ⟨E₀, hE₀, fun E hE hRes => ?_⟩
  have hfE := hRes.fd
  have hρE : ∀ g i j, 𝒢.ρ g i j ∈ OE E := fun g i j => by
    have := LocalLiftingRing.mem_coefficientRing_iff.1 (hρ₁ g i j)
    exact LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hE (hE₁₀ this.1), this.2⟩
  have hsm := UnitaryFormTowers.small 𝒢 E Q hQgd hM1 (Finset.mem_singleton_self w₃) l₃
  have hTm : ∀ P ∈ T, P.IsMaximal := hRes.reps.1
  have hHT : S1.ExcludedPrimesHypothesis l (PolarisedDeformation.kp K) ∅ T Q := fun P hP ho => by
    obtain ⟨h1, h2⟩ := (hCov P hP).1 ho
    refine ⟨fun P' hP' => absurd hP' (Finset.notMem_empty _), h2, fun w hw hov => h1 ?_⟩
    rw [Finset.mem_singleton.1 hw] at hov
    exact inU₃ P hov
  obtain ⟨D', -, hDp, hη⟩ := hA l a K ι T 𝒢 𝒟 Q J E hk.odd hk.one hk.fd (fun P hP ho => (hHT P hP ho).2) hTm hfE
    hρE hsm hQgd
  set η : ∀ w : Pl K, Gv w a → OE E := fun _ _ => 1
  have hAdm : IsAdmissibleOpenLevel (PolarisedDeformation.kp K) ∅ Q J (fun w g => (η w g : Ql l)) :=
    ⟨fun w hw => ⟨hQgd w hw, UnitaryFormTowers.principalCongruenceSubgroupGL_le_Kx M, by simp [η], fun _ _ _ _ => by simp [η], M, UnitaryFormTowers.principalCongruence_le_principalCongruenceGL M,
      fun _ _ => by simp [η]⟩, fun w hw w' hw' hne => absurd
        ((Finset.mem_singleton.1 hw).trans (Finset.mem_singleton.1 hw').symm) hne⟩
  obtain ⟨τ, 𝒜, e, hτ, hx⟩ := hη η hAdm
  let A : AutomorphicModuleData 𝒢 𝒟 Q J D' η := ⟨τ, 𝒜, e, hτ, fun x => (hx x).1, fun x => (hx x).2⟩
  have hQl : ∀ w ∈ Q, ∀ P', Ov w P' → (l : Zb) ∉ P' := fun w hw P' h => by
    rw [Finset.mem_singleton.1 hw] at h
    exact fun hP' => hl₃ ((UnitaryFormTowers.same_nat (inU₃ P' h) l).2 hP')
  obtain ⟨y₀, hgy, hy₀⟩ := 𝒟.desc π' ⟨hk.w0.1, hk.w0.2, fun P hP _ => hk.sph P hP (Set.notMem_empty P)⟩
  have hglob := 𝒟.glob y₀ Q J (fun w g => (η w g : Ql l)) hgy hAdm (fun w hw => ?_) (fun w hgd hap => ?_)
  rotate_left
  · rw [Finset.mem_singleton.1 hw, hy₀]
    exact hmf M (Nat.le_add_left _ _) _ fun _ => by simp [η]
  · rw [hy₀]
    obtain ⟨P, hP⟩ := S1.exists_liesOver₂ w
    obtain ⟨h1, h2⟩ := hk.sph P hP.1 (Set.notMem_empty P)
    rwa [S1.place_eq_of_over hP h1] at h2
  set x₀ := A.e.symm y₀
  have hex : A.e x₀ = y₀ := A.e.apply_symm_apply y₀
  have hocc : A.𝒜.OccursAtLevel ∅ 0 1 x₀ := (occurs_empty_iff_inf_levelForms_ne_bot hDp A x₀).2 (by rw [hex]; exact hglob)
  have hIrrK : Irr (Gal K) (red R') := hk.irr.mono inf_le_left
  have hAx : PolarisedDeformation.IsAttachedIntegerExponent π' ι (PolarisedDeformation.hf a) (A.𝒜.r x₀) := by
    have := 𝒟.att y₀ hgy
    rwa [hy₀, ← hex, ← A.hr] at this
  obtain ⟨-, hgi, hri⟩ := (hAt l a K ι π' (PolarisedDeformation.hf a) R' ha hu hk.att).2.2.2.1 _ hAx
  have hIso₀ := hgi (TensorProductLifting.irr_gen hIrrK)
  obtain ⟨X, hX⟩ := hri hIrrK
  have hCg : HasSameResidualTraces K (red R') (A.𝒜.r x₀) := HeckeEigensystems.cg_conj X hX fun _ _ => rfl
  obtain ⟨hE₀a, hE₀b⟩ := hE₀' E hE hfE
  obtain ⟨d, M₀, hSys, hM⟩ := hS l a E (PolarisedDeformation.kp K) K T (red R') 𝒢.Γ (𝒢.D.levelAtPlaces Q J) 𝒢.Δ D' _ Unit
    (fun _ => A.τ) (fun _ => A.𝒜) (fun _ P σ => (l : Zb) ∈ P → TameTaylorWilesSystems.Box a (a - 1) K P σ) hRes hE₀a hE₀b
    (fun _ _ u _ i j => by simp)
    (fun _ x Q' b χ hB hocc' σ hσ hi P hPT hl =>
      box_of_occurs hF hO hC hbf hk.odd hk.one hHT hDp hAdm hQl A hB hocc' hσ.1 (irr_lift hIrrK hσ) hi (hTm P hPT) hl)
    ⟨(), x₀, hocc, hCg⟩
  obtain ⟨h1, h2⟩ := hM ()
  refine ⟨d, M₀, hSys, ?_, fun z => ?_⟩
  · obtain ⟨z, hz⟩ := h2 x₀ hocc hCg
    exact ⟨z, HeckeEigensystems.iso_trans hIso₀ (HeckeEigensystems.iso_symm hz)⟩
  · obtain ⟨x, hxo, hxi⟩ := h1 z
    have hb := hSys.base () z
    refine ⟨𝒟.π (A.e x), out_mk hF hO hHT hDp hAdm A (good_constituent_of_irreducible_reduction A (irr_lift hIrrK hb.lift) hxi) hxo hb.lift.1 hxi
      fun P hP hU w hw P' hov s => hU ?_⟩
    rw [Finset.mem_singleton.1 hw] at hov
    exact UnitaryFormTowers.same_trans (inU₃ P' hov) (UnitaryFormTowers.same_symm s)
end AutomorphyLifting
