import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.StableSubspaceStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.UniversalUnramifiedNorms.PeriodHomomorphism

namespace AbsoluteGrothendieck.TransportRankOne.S0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem two_le_prime_of_context_atEveryPrime₂ (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h1 := (Fact.out : p.Prime).two_le
  have h2 : 2 ≤ p := X.hyp.1.1
  omega

def sz_id_atEveryPrime {X : CtxAtEveryPrime p} (M : L0.ModAtEveryPrime X) : SymAtEveryPrime M M where
  φ := id
  bij := Set.bijOn_id _
  mul := fun _ _ _ _ => rfl
  cont := continuousOn_id
  σ := 1
  u := fun _ => 1
  tw := ⟨X.H0, X.hyp.1.2.1, le_rfl, continuousOn_const, fun τ _ => ⟨one_mem _, τ, by simp, fun v _ => by simp⟩⟩
  q := LinearEquiv.refl _ _
  hq := fun _ _ => rfl

theorem sz_S0_atEveryPrime : StableSubspaceFromPartsAtEveryPrime p := by
  intro h1 h2 hEx hFun hOn hCL hHy hEta hSh hTRA hDIV hGEN hFIX hFL hDER X M z _ hlev y hy
  obtain ⟨hyV, hab, hd0, hw0⟩ := (hFIX X M y).1 hy
  refine (hFIX X M y).2 hyV hab ?_
  by_contra hne
  have hp3 := two_le_prime_of_context_atEveryPrime₂ X
  have hε := hEx.1
  obtain ⟨act, c, up, U, hP, hFox, hB, hc, -⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  have hβ : z.β = beta p z.G.io z.G.θ c := by
    funext a
    simp only [PtAtEveryPrime.β, beta, hc]
  obtain ⟨⟨xs, ws, i0, hEB, -⟩, -, hlin, -, -, hdd, hK, -, hcl⟩ := hCL X M z
  obtain ⟨hHT, H0, H1, n1, c1, hG, hSA⟩ := id hB
  obtain ⟨t, u, hL⟩ := hSA.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, H, -, -, -, -, -, hHo, hact, -⟩ :=
    hTRA X X M M (sz_id_atEveryPrime M) act c up U act c up U ⟨hP, hFox, hB⟩ ⟨hP, hFox, hB⟩
  obtain ⟨m, E, La, g, a, a', C, hEd, hF⟩ := hFL hp3 M.d M.e M.R act c up U M.T hB H (delAtEveryPrime p M) hHo
    hact (M.D y) hne hd0 hw0 t u hL
  obtain ⟨⟨j, hj, hjC⟩, -, -, hO⟩ := hOn M.d M.e c up z.G.CC z.G.io z.G.θ
  obtain ⟨ht, hu, hE⟩ := hO act t u hHT hL
  rw [← hβ] at hj ht hu hE
  have hjf : (onS z.G.io z.β : _ → PowerSeries z.G.CC) = j := funext fun f => (hj f).symm
  rw [hjf] at ht hu hE
  obtain ⟨hF1, hF2, -, -, -, -, -, -, hth, hF9⟩ := hFun z.G.CC z.G.io M.h z.β z.G.io_norm hlin
  have hHol : ∀ f, ConvergesOnOpenPolydisc₂ p f → Hol z.β (j f) := fun f hf => hj f ▸ (hF9 f hf).1
  have hZ := (hSh M.h).1
  have hb0 : z.β 0 = 0 := by simp [PtAtEveryPrime.β, form]
  have hadd : ∀ f g, Hol z.β f → Hol z.β g → Hol z.β (f + g) := fun f g a b r hr => (hF1 r hr f g (a r hr) (b r hr)).1
  have hmul : ∀ f g, Hol z.β f → Hol z.β g → Hol z.β (f * g) :=
    fun f g a b r hr => (hF1 r hr f g (a r hr) (b r hr)).2.1
  have hCd : ∀ l r r', ConvergesOnOpenPolydisc₂ p (C l r r') := fun l r r' => ((hDIV hp3 M.h).1 _ (hF.2.2.2.1 l r r')).1
  have hCk : ∀ l r r', Hol z.β (((PowerSeries.C (z.G.θ l) : PowerSeries z.G.CC) • (C l).map j) r r') :=
    fun l r r' => hmul _ _ (sz_hol_C _ hb0 _) (hHol _ (hCd l r r'))
  obtain ⟨ζ, hζ, hgen⟩ := hGEN M.h g hF.2.1
  obtain ⟨n0, l, hl⟩ := sz_chr_ex hε ζ hζ
  have he : ∀ n, z.G.io (eps p n) ^ p ^ n = 1 := fun n => by rw [← map_pow, isCompatibleRootsOfUnity_pow_eq_one hε, map_one]
  have hT : ∀ n l', Tors z.β (sz_chr n _ (he n) l') ∧ ∀ a, sz_chr (p := p) n _ (he n) l' a ^ p ^ n = 1 := by
    intro n l'
    have : ∀ a, sz_chr (p := p) n _ (he n) l' a ^ p ^ n = 1 := fun a => by
      rw [sz_chr_apply, ← pow_mul, mul_comm, pow_mul, he, one_pow]
    refine ⟨⟨⟨n, this⟩, fun a ha => ?_⟩, this⟩
    rw [sz_beta_inj_atEveryPrime hCL z (ha.trans hb0.symm), AddChar.map_zero_eq_one]
  have hval : ∀ i, ∀ᶠ n in atTop, val z.β (sz_chr n _ (he n) (sz_l p l n0 i n)) (j (iA p g)) ≠ 0 := by
    intro i
    filter_upwards [hgen i, eventually_ge_atTop n0] with n hn hn0
    have htor : IsPrimePowerTorsionPoint p (Function.update ζ i (ζ i * eps p n)) := ⟨n, fun i' => by
      rw [hl i n hn0, ← pow_mul, mul_comm, pow_mul, isCompatibleRootsOfUnity_pow_eq_one hε, one_pow]⟩
    rw [hj, (hF9 _ (hZ g)).2 _ (Function.update ζ i (ζ i * eps p n)) (hT n _).1 (fun i' => by
      rw [sz_chr_single, hl i n hn0, map_pow]), (((hSh M.h).2.2.2.2.2 _ htor).1 _ (hZ g)).2]
    exact (map_ne_zero _).2 hn
  have hg : j (iA p g) ≠ 0 := fun h0 => by
    obtain ⟨n, hn⟩ := (hval ⟨0, by show 0 < M.d + 1 + M.e; omega⟩).exists
    apply hn
    rw [h0, ← map_zero (PowerSeries.C (R := z.G.CC)), (hF2 _ (hT n _).1).2.2.2.1]
  have hΓ : ∀ r r', Hol z.β ((∑ l, (PowerSeries.C (z.G.θ l) : PowerSeries z.G.CC) • (C l).map j) r r') := by
    intro r r'
    rw [Matrix.sum_apply]
    exact Finset.sum_induction _ (Hol z.β) hadd (by simpa using sz_hol_C z.β hb0 0) fun l _ => hCk l r r'
  have hSub := sz_sub hF z.β z.G.θ j ht hu hE hg (fun f => hHol _ (hZ f)) hΓ
  have hT' : z.T = M.T.map j := by rw [PtAtEveryPrime.T, hjf]
  rw [hT'] at hEB
  obtain ⟨x, v, hv0, hv⟩ := h1 _ _ _ _ z.G z.β _ xs ws _ _ _ _ hlin hEB hF.1 hSub
  have hx : z.Cl x := by
    have hes : ∀ a, es (z.β a) = j (iA p (th p a)) := fun a => by rw [← hth, hj]; rfl
    have hcol : ∀ k, ∑ r, j (iA p (E r k)) * (es (z.β (delAtEveryPrime p M r)) - 1) = 0 := by
      intro k
      have := congrArg (fun f => j (iA p f)) (hEd k)
      simpa only [dZ, iA, map_sum, map_mul, map_sub, map_one, map_zero, hes] using this
    have hdv : dd z.β (fun r => M.ab (M.b r)) v = 0 := by
      apply mul_left_cancel₀ hg
      have e : ∀ r, j (iA p g) * v r = ∑ k, j (iA p (E r k)) * ((La.map (iA p)).map j).mulVec v k :=
        fun r => congrFun hv.2 r
      rw [mul_zero, dd, Finset.mul_sum]
      simp only [← mul_assoc, e, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have := congrArg (· * ((La.map (iA p)).map j).mulVec v k) (hcol k)
      simp only [Finset.sum_mul, zero_mul] at this
      rw [← this]
      exact Finset.sum_congr rfl fun r _ => by rw [mul_right_comm]; rfl
    have hmem : v ∈ z.K x := ((hK x).2.1 v).2 ⟨hT' ▸ hv.1, hdv⟩
    haveI := (hK x).1
    refine Nat.pos_of_ne_zero fun h0 => hv0 ?_
    have := Submodule.finrank_eq_zero.1 h0
    rw [this] at hmem
    exact hmem
  obtain ⟨-, -, -, -, L, x0, F, hLF, -, hLx, -⟩ := hcl x hx
  have hle := gaussField_le_of_genOver z.G hLF
  have hEq : ∀ σ : isometricAutFixing L, Eqv z.β x (σ.1 x) := fun σ => (hLx (sz_j z.G hle σ)).1 σ.2.2
  obtain ⟨⟨D, hD⟩, hη⟩ := (hHy _ M.h z.G).2.2 L x0 F hLF
  have hH := sz_P_hom_atEveryPrime hCL z x hx hle hEq
  have hDE := (hDER _ _ z.G z.β L x0 F hLF D hD hlin (sz_beta_mem_atEveryPrime z)).1
  have hco : ∀ f n, PowerSeries.coeff n (j f) ∈ z.G.FF := fun f n => hj f ▸ (hDE f c hHT.2.2.1 hβ).1 n
  obtain ⟨μ, hμ, h3⟩ := h2 _ _ _ _ z.G z.β _ xs ws _ _ _ _ hlin (sz_beta_mem_atEveryPrime z) hEB hSub (fun _ _ _ => hco _ _)
    (fun _ _ _ => hco _ _) (fun _ _ _ => hco _ _) (fun r r' n => by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, PowerSeries.coeff_C_mul]
      exact sum_mem fun l _ => mul_mem (sz_theta_mem _ _) (hco _ _)) (hco _) L x0 F hLF D x hD hEq ⟨v, hv0, hv⟩
  apply hlev x hx
  funext i k
  have hDk : ∀ f, CoefficientwiseDerivation₂ (D k) (j f) = PowerSeries.C (z.G.θ k) * PowerSeries.X * j (auxiliaryDerivationDatum p (c k) f) := fun f => by
    rw [hj, hj]; exact (hDE f c hHT.2.2.1 hβ).2 k
  obtain ⟨γ, hγ⟩ := h3 k _ (hCk k) ⟨PowerSeries.C (z.G.θ k) * j (auxiliaryDerivationDatum p (c k) (iA p g)), hmul _ _ (sz_hol_C _ hb0 _)
      (hHol _ (Hd_dth hSh _ _ (hZ g))), by rw [hDk]; ring⟩
    (sz_cm hF z.G.θ j ht hE (D k) k hDk (fun f => coefficientwiseDerivation_sum_C_mul (z.G.ext hLF) hD k (fun l => j (f l))
      (fun l n => hle (hco _ n)) fun l => hle (sz_theta_mem _ l)) _ _ rfl rfl)
  have hε' : isCompatibleRootsOfUnity p fun n => z.G.io (eps p n) := GaussFieldAbelConverse.HiggsFieldBound.et_eps_map z.G.io hε
  have h0 := sz_fin hEta (z.G.ext hLF) hε' hD _ hH μ hμ k i l n0 γ (by
    filter_upwards [hval i] with n hn
    obtain ⟨a, ha, haL, hσ, hda⟩ := hγ _ n (hT n _).1 (hT n _).2 hn
    refine ⟨a, ha, haL, fun σ => ?_, hda⟩
    rw [hσ σ _ (sz_P_spec_atEveryPrime z x (sz_j z.G hle σ) (hEq σ)), sz_chr_pow])
  have h4 := (hη (sz_j z.G hle) (z.P x) (fun _ => rfl) hH).2 D hD i k
  exact (mul_eq_zero.1 (h4.trans h0)).resolve_right (gaussField_variable_ne_zero (z.G.ext hLF) k)

end

end AbsoluteGrothendieck.TransportRankOne.S0
