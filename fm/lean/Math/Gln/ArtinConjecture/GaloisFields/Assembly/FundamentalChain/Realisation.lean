import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FundamentalChainLabels
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem translate_chain_one (f : ArtinSoluble.L.Op.Chain K N) : translateChain₂ 1 f = f := by
  unfold translateChain₂
  simp only [mul_one]
  exact Finsupp.mapDomain_id

theorem labelSimplexChain_len (X : Setup K N) (L : X.Z → GL (Fin N) K) {d : ℕ} (ch : (Fin d → X.Z) →₀ ℤ) :
    ∀ x ∈ (labelSimplexChain X L ch).support, x.1.length = d := by
  intro x hx
  unfold labelSimplexChain at hx
  have h2 := Finsupp.support_sum hx
  simp only [Finset.mem_biUnion] at h2
  obtain ⟨σ, -, hσ⟩ := h2
  have h3 := Finsupp.support_single_subset hσ
  rw [Finset.mem_singleton] at h3
  subst h3
  simp

theorem translate_chain_support_length (h : FiniteAdelicGeneralLinear₂ K N) (f : ArtinSoluble.L.Op.Chain K N) (d : ℕ) (hf : ∀ x ∈ f.support, x.1.length = d) :
    ∀ x ∈ (translateChain₂ h f).support, x.1.length = d := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx)
  exact hf y hy

def withNeatLevel (X₀ : Setup K N) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hU : ArtinSoluble.L.Op.IsNeat U) : Setup K N :=
  { X₀ with U := U, opn := hU.isOpen, cptU := hU.compact, neat := hU.free }

end ArtinGaloisProofs.FundamentalChainLabels

open ArtinGaloisProofs.FundamentalChainLabels in
theorem ArtinGalois.FundamentalChainRealization.fundRealJ_holds : ArtinGalois.FundamentalChainRealization.FundRealJ := by
  open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinSoluble in
  (unfold ArtinGalois.FundamentalChainRealization.FundRealJ
   intro hTC hCN hLE hSF hPS hST hFB
   unfold ArtinGalois.FundamentalChainEigenclass.FundReal
   intro K _ _ N _
   by_cases hne : Nonempty (Setup K N)
   swap
   · refine ⟨fun _ => 0, ⟨?_, ?_, ?_⟩, ?_⟩
     · intro U x hx; simp at hx
     · intro U _ A _ cc _ _; simp [ArtinSoluble.L.Op.integ]
     · intro U U' _ _ A _ cc _ _ _ _; simp [ArtinSoluble.L.Op.integ]
     · intro X₀; exact absurd ⟨X₀⟩ hne
   obtain ⟨X₀⟩ := hne
   let o : Fin (Fintype.card X₀.ι) ≃ X₀.ι := (Fintype.equivFin X₀.ι).symm
   have hNr : (0 : ℝ) < N := by exact_mod_cast X₀.pos
   have pk : ∀ (V : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (hV : ArtinSoluble.L.Op.IsNeat V), (∀ v ∈ V, ∀ w : RamanujanSelberg.Pl K, cpt w v ∈ RamanujanSelberg.KO w N) →
       ∃ (c : ℝ) (ch : (Fin (Fintype.card (withNeatLevel X₀ V hV).ι) → (withNeatLevel X₀ V hV).Z) →₀ ℤ)
         (L : (withNeatLevel X₀ V hV).Z → GL (Fin N) K), (withNeatLevel X₀ V hV).Std ∧ Pkg (withNeatLevel X₀ V hV) o c ch L := by
     intro V hV hs
     have hstd : (withNeatLevel X₀ V hV).Std := hs
     obtain ⟨L, hL⟩ := hLE K N (withNeatLevel X₀ V hV) hstd
     obtain ⟨c₀, hc₀, hf⟩ := hSF K N (withNeatLevel X₀ V hV) o hstd
     have hcpos : 0 < min (c₀ / 2) (1 / (4 * (N : ℝ))) := lt_min (by linarith) (by positivity)
     obtain ⟨ch, hch, hsm⟩ := hf (min (c₀ / 2) (1 / (4 * (N : ℝ)))) hcpos
       (lt_of_le_of_lt (min_le_left _ _) (by linarith))
     refine ⟨_, ch, L, hstd, hcpos, ?_, hch, hsm, hL⟩
     exact lt_of_le_of_lt (min_le_right _ _) (one_div_lt_one_div_of_lt (by positivity) (by linarith))
   have key : ∀ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)), ArtinSoluble.L.Op.IsNeat U → ∃ (h : FiniteAdelicGeneralLinear₂ K N) (V : Subgroup (FiniteAdelicGeneralLinear₂ K N))
       (hV : ArtinSoluble.L.Op.IsNeat V) (c : ℝ) (ch : (Fin (Fintype.card (withNeatLevel X₀ V hV).ι) → (withNeatLevel X₀ V hV).Z) →₀ ℤ)
       (L : (withNeatLevel X₀ V hV).Z → GL (Fin N) K), (withNeatLevel X₀ V hV).Std ∧ Pkg (withNeatLevel X₀ V hV) o c ch L ∧
       (∀ u, u ∈ U ↔ h * u * h⁻¹ ∈ V) ∧ ((∀ u ∈ U, ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N) → h = 1 ∧ V = U) := by
     intro U hU
     by_cases hs : ∀ u ∈ U, ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N
     · obtain ⟨c, ch, L, h1, h2⟩ := pk U hU hs
       exact ⟨1, U, hU, c, ch, L, h1, h2, by simp, fun _ => ⟨rfl, rfl⟩⟩
     · obtain ⟨h, V, hV, hVs, hm⟩ := hCN K N U hU
       obtain ⟨c, ch, L, h1, h2⟩ := pk V hV hVs
       exact ⟨h, V, hV, c, ch, L, h1, h2, hm, fun h' => absurd h' hs⟩
   choose hf Vf hVf cf chf Lf hstdf hpkf hmemf hstdU using key
   refine ⟨fun U => if hU : ArtinSoluble.L.Op.IsNeat U then
       translateChain₂ (hf U hU) (labelSimplexChain (withNeatLevel X₀ (Vf U hU) (hVf U hU)) (Lf U hU) (chf U hU)) else 0, ⟨?_, ?_, ?_⟩, ?_⟩
   · intro U x hx
     try dsimp only at hx
     by_cases hU : ArtinSoluble.L.Op.IsNeat U
     · rw [dif_pos hU] at hx
       rw [← hTC K N (withNeatLevel X₀ (Vf U hU) (hVf U hU))]
       exact translate_chain_support_length _ _ _ (labelSimplexChain_len _ _ _) x hx
     · rw [dif_neg hU] at hx; simp at hx
   · intro U hU A _ cc hns hinv
     try dsimp only
     rw [dif_pos hU]
     exact hST K N (withNeatLevel X₀ (Vf U hU) (hVf U hU)) o (cf U hU) (chf U hU) (Lf U hU) (hstdf U hU) (hpkf U hU) (hf U hU) U (hmemf U hU) A cc hns hinv
   · intro U U' hU hU' A _ cc hcob hns hinv hC
     try dsimp only
     rw [dif_pos hU, dif_pos hU']
     exact hFB K N (withNeatLevel X₀ (Vf U hU) (hVf U hU)) (withNeatLevel X₀ (Vf U' hU') (hVf U' hU')) o o (cf U hU) (cf U' hU') (chf U hU) (chf U' hU') (Lf U hU) (Lf U' hU') rfl HEq.rfl
       (hstdf U hU) (hstdf U' hU') (hpkf U hU) (hpkf U' hU') (hf U hU) (hf U' hU') U U' (hmemf U hU) (hmemf U' hU')
       A cc hcob hns hinv hC
   · intro X₁ o₁
     obtain ⟨ε, hε⟩ := hPS K N X₀ X₁ o o₁
     refine ⟨ε⁻¹, ?_⟩
     intro X p hΦ hp hstd
     have hU : ArtinSoluble.L.Op.IsNeat X.U := ⟨X.opn, X.cptU, X.neat⟩
     obtain ⟨h1, hV⟩ := hstdU X.U hU hstd
     obtain ⟨c', ch', L', hpk', heq⟩ := hε (withNeatLevel X₀ (Vf X.U hU) (hVf X.U hU)) X o p rfl HEq.rfl hΦ hp hV
       (hstdf X.U hU) (cf X.U hU) (chf X.U hU) (Lf X.U hU) (hpkf X.U hU)
     refine ⟨c', ch', L', hpk'.1, hpk'.2.1, hpk'.2.2.1, hpk'.2.2.2.1, hpk'.2.2.2.2, ?_⟩
     try dsimp only
     rw [dif_pos hU, h1, translate_chain_one, heq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])
