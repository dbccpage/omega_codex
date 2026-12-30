import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.ProductSplitting
import Gln.ArtinConjecture.GaloisFields.Statements.GammaFactors.GammaIdentity
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation
open ArtinGalois.AsaiFamilyMasses DworkFamily.St ArtinGalois.FieldTowers

theorem halfplane_preconnected (δ : ℝ) : IsPreconnected {u : ℂ | u.re < δ} :=
  ((convex_Iio δ).linear_preimage Complex.reLm).isPreconnected

theorem differentiable_prod_Linv {k : Type} [Field k] [NumberField k] (η : ArtinGalois.Par.Fam k) (Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W)
    (S : Finset (RamanujanSelberg.Pl k)) : Differentiable ℂ (fun s => ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) := by
  have := Differentiable.finset_prod (u := S) (fun v _ => differentiable_inverseLFactor (η.fin v) (Φ v))
  have e : (fun s => ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) = ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) := by
    funext s; simp [Finset.prod_apply]
  rw [e]; exact this

theorem exists_Linv_ne_zero_of_lt_re {k : Type} [Field k] [NumberField k] (η : ArtinGalois.Par.Fam k) (Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W)
    (S : Finset (RamanujanSelberg.Pl k)) : ∃ c : ℝ, ∀ s : ℂ, c < s.re → ∀ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0 := by
  have h := fun v => exists_inverseLFactor_ne_zero_of_lt_re (η.fin v) (Φ v)
  choose c hc using h
  refine ⟨∑ v ∈ S, max (c v) 0, fun s hs v hv => hc v s ?_⟩
  have : c v ≤ ∑ v ∈ S, max (c v) 0 :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun v => max (c v) 0) (fun _ _ => le_max_right _ _) hv)
  linarith

theorem lam_eq {k : Type} [Field k] [NumberField k] (η : ArtinGalois.Par.Fam k) (Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W)
    (S : Finset (RamanujanSelberg.Pl k)) {Λ G : ℂ → ℂ} (hΛm : MeromorphicOn Λ Set.univ) (hLS : ArtinGalois.Par.IsPartialLFunction₃ Φ S η Λ)
    (hG : Differentiable ℂ G)
    (hmatch : ∀ s : ℂ, 1 < s.re → HasProd (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) (G (s - 1 / 2))) :
    Λ =ᶠ[codiscrete ℂ] fun s => G (s - 1 / 2) * ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s := by
  obtain ⟨x₀, hx₀⟩ := hLS
  obtain ⟨c, hc⟩ := exists_Linv_ne_zero_of_lt_re η Φ S
  set c' : ℝ := max (max x₀ c) 1
  have hA : Differentiable ℂ (fun s => G (s - 1 / 2) * ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) :=
    (hG.comp (differentiable_id.sub_const _)).mul (differentiable_prod_Linv η Φ S)
  have hm : MeromorphicOn (fun s => Λ s - G (s - 1 / 2) * ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s) Set.univ :=
    hΛm.sub fun x _ => (hA.analyticAt x).meromorphicAt
  have hU : IsOpen {s : ℂ | c' < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hne : ({s : ℂ | c' < s.re} : Set ℂ).Nonempty := ⟨(c' + 1 : ℝ), by simp⟩
  have h0 := zero_of_open hm hU hne (fun s hs => by
    have hs' : c' < s.re := hs
    have h1 : x₀ < s.re := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs'
    have h2 : c < s.re := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs'
    have h3 : 1 < s.re := lt_of_le_of_lt (le_max_right _ _) hs'
    obtain ⟨hp, -⟩ := hx₀ s h1
    have hsplit := hasProd_split (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) S (hmatch s h3) hp
    have hnz := hc s h2
    show Λ s - G (s - 1 / 2) * ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s = 0
    rw [hsplit, mul_assoc, mul_comm (Λ s), ← mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl (fun v hv => inv_mul_cancel₀ (hnz v hv)), Finset.prod_const_one, one_mul, sub_self])
  filter_upwards [h0] with s hs
  exact sub_eq_zero.1 hs

theorem functionalEquation_exists_of_pieces (hM : ArtinGalois.AutomorphicHeckeAnalysis.Tf.Match) (hMD : ArtinGalois.AutomorphicHeckeAnalysis.Tf.MatchD) (hEF : ArtinGalois.AutomorphicHeckeAnalysis.Tf.EpsFam)
    (hGI : ArtinGalois.AutomorphicHeckeAnalysis.Tf.GamId2) (hGH : ArtinGalois.AutomorphicHeckeAnalysis.Tf.GamHol) : ArtinGaloisProofs.TensorFunctionalEquation.FEx := by
  intro hP
  unfold ArtinGalois.AsaiFamilyMasses.ForallTwistData
  intro k _ _ k' L K _ _ hS T gc hk Tw n π hN hr i τ
  have hst := (hP.2.2.1 k k' L K hS T gc hk).2 π
  have hr' : (ArtinGalois.PW.base T).rank (ArtinGalois.PW.conjugateDualForm π) < Tw.N := by
    have := hst.2.1; simp only [ArtinGalois.PW.base] at this ⊢; rw [this]; exact hr
  obtain ⟨G, hG, -, hGa⟩ := cont_of hM hP k k' L K hS T gc hk Tw n π hN hr i τ
  obtain ⟨G', hG', -, hGa'⟩ := cont_of hM hP k k' L K hS T gc hk Tw n (ArtinGalois.PW.conjugateDualForm π) hN hr' i τ
  refine ⟨G, G', hG, hG', fun u hu => ⟨hGa u hu, hGa' u hu⟩, ?_⟩
  obtain ⟨a, ε, r, f, g, η, hDat, hnt, hmatch⟩ := hM hP k k' L K hS T gc hk Tw n π hN hr i τ
  obtain ⟨hL, hm, hg, hAE, hRS⟩ := id hDat
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  have hllc : LocalCorrespondence.LLC := hP.1.llc
  obtain ⟨D, hD⟩ := (hP.2.2.2.2.2.2.2.1.2.2 k).1
  let Φ : ∀ v : RamanujanSelberg.Pl k, (LocalCorrespondence.lf v).W := fun v => ((hllc.2.1.1 (LocalCorrespondence.lf v)).2.2).choose
  have hΦ : ArtinGalois.Par.IsGeometricFrobeniusFamily Φ := fun v => ((hllc.2.1.1 (LocalCorrespondence.lf v)).2.2).choose_spec
  have hops := ArtinGalois.EN.nOpsEx_holds hllc a ε r hL k k
  obtain ⟨φ', hdual⟩ := (hops.1 η η).2.1
  have hFE := hP.1.rankinSelbergFunctionalEquation₂ a ε r hL k f g η hf hg hRS D Φ φ' hD hΦ hdual
  obtain ⟨hcof, -⟩ := hP.1.epsAbs a ε r hL k f g η D Φ hf hg (Or.inl hRS) hD hΦ
  have hSf := Filter.eventually_cofinite.1 hcof
  obtain ⟨S, ⟨Λ, Λ', hΛm, hΛ'm, hLS, hLS', hcod⟩, hSε⟩ := (hFE.and (Filter.eventually_ge_atTop hSf.toFinset)).exists
  have hmatch' : ∀ s : ℂ, 1 < s.re → HasProd (fun v => ((η.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) (G (s - 1 / 2)) := by
    intro s hs
    have h1 : 1 / 2 < (s - 1 / 2).re := by simp; linarith
    have := hmatch Φ hΦ (s - 1 / 2) h1
    rw [hGa (s - 1 / 2) h1]
    simpa using this
  have hmatchD : ∀ s : ℂ, 1 < s.re → HasProd (fun v => ((φ'.fin v).WeilDeligneLFactorInv (Φ v) s)⁻¹) (G' (s - 1 / 2)) := by
    intro s hs
    have h1 : 1 / 2 < (s - 1 / 2).re := by simp; linarith
    have := hMD hP k k' L K hS T gc hk Tw n π hN hr i τ a ε r f g η hDat Φ φ' hΦ hdual (s - 1 / 2) h1
    rw [hGa' (s - 1 / 2) h1]
    simpa using this
  have hA := lam_eq η Φ S hΛm hLS hG hmatch'
  have hA' := lam_eq φ' Φ S hΛ'm hLS' hG' hmatchD
  have hA'r := eventually_codiscrete_comp_homeomorph (Homeomorph.subLeft (1 : ℂ)) hA'
  obtain ⟨c1, hc1⟩ := exists_Linv_ne_zero_of_lt_re η Φ S
  obtain ⟨c2, hc2⟩ := exists_Linv_ne_zero_of_lt_re φ' Φ S
  obtain ⟨c3, hc3⟩ := invLFactorInfinite_far φ'
  have hn1 : ∀ᶠ s in codiscrete ℂ, ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0 :=
    eventually_codiscrete_ne_zero_of_entire (differentiable_prod_Linv η Φ S) (z := ((c1 + 1 : ℝ) : ℂ))
      (Finset.prod_ne_zero_iff.2 fun v hv => hc1 _ (by simp) v hv)
  have hn2' : ∀ᶠ s in codiscrete ℂ, ∏ v ∈ S, (φ'.fin v).WeilDeligneLFactorInv (Φ v) s ≠ 0 :=
    eventually_codiscrete_ne_zero_of_entire (differentiable_prod_Linv φ' Φ S) (z := ((c2 + 1 : ℝ) : ℂ))
      (Finset.prod_ne_zero_iff.2 fun v hv => hc2 _ (by simp) v hv)
  have hn2 := eventually_codiscrete_comp_homeomorph (Homeomorph.subLeft (1 : ℂ)) hn2'
  have hn3' : ∀ᶠ s in codiscrete ℂ, ArtinGalois.Par.invLFactorInfinite φ' s ≠ 0 :=
    eventually_codiscrete_ne_zero_of_entire (invLFactorInfinite_diff φ') (z := ((c3 + 1 : ℝ) : ℂ)) (hc3 _ (by simp))
  have hn3 := eventually_codiscrete_comp_homeomorph (Homeomorph.subLeft (1 : ℂ)) hn3'
  have hmain : ∀ᶠ s in codiscrete ℂ, G (s - 1 / 2) =
      eps Tw i π (s - 1 / 2) * gam Tw π (s - 1 / 2) * G' (-(s - 1 / 2)) := by
    filter_upwards [hcod, hA, hA'r, hn1, hn2, hn3] with s h1 h2 h3 h4 h5 h6
    simp only [Homeomorph.subLeft_apply] at h3 h5 h6
    rw [h2, h3] at h1
    unfold ArtinGalois.Par.den ArtinGalois.Par.num at h1
    have hgi := hGI hP k k' L K hS T gc hk Tw n π hN hr i τ a ε r f g η hDat φ' hdual (s - 1 / 2)
      (by rw [show (1 : ℂ) / 2 - (s - 1 / 2) = 1 - s by ring]; exact h6)
    rw [show (1 : ℂ) / 2 - (s - 1 / 2) = 1 - s by ring, show (1 : ℂ) / 2 + (s - 1 / 2) = s by ring] at hgi
    have hef := hEF hP k k' L K hS T gc hk Tw n π hN hr i τ a ε r f g η hDat D Φ hD hΦ (s - 1 / 2)
    rw [show (1 : ℂ) / 2 + (s - 1 / 2) = s by ring] at hef
    have hPε : ∏ᶠ v, (η.fin v).eps ε (Φ v) (D v).ψ s = ∏ v ∈ S, (η.fin v).eps ε (Φ v) (D v).ψ s := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hvS
      apply hv
      have : ¬ ¬ (ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (η.fin v) = 0 ∧ ∀ s, (η.fin v).eps ε (Φ v) (D v).ψ s = 1) := by
        intro h; exact hvS (hSε (hSf.mem_toFinset.2 h))
      exact (not_not.1 this).2 s
    rw [hef, hPε, show -(s - 1 / 2) = 1 - s - 1 / 2 by ring]
    rw [Finset.prod_mul_distrib] at h1
    set PL := ∏ v ∈ S, (η.fin v).WeilDeligneLFactorInv (Φ v) s
    set PL' := ∏ v ∈ S, (φ'.fin v).WeilDeligneLFactorInv (Φ v) (1 - s)
    set L' := ArtinGalois.Par.invLFactorInfinite φ' (1 - s)
    set Pε := ∏ v ∈ S, (η.fin v).eps ε (Φ v) (D v).ψ s
    have key : (G (s - 1 / 2) - Pε * gam Tw π (s - 1 / 2) * G' (1 - s - 1 / 2)) * (PL * PL' * L') = 0 := by
      linear_combination h1 - Pε * G' (1 - s - 1 / 2) * PL * PL' * hgi
    rcases mul_eq_zero.1 key with h | h
    · linear_combination h
    · exact absurd h (mul_ne_zero (mul_ne_zero h4 h5) h6)
  have hU : ∀ᶠ u in codiscrete ℂ, G u = eps Tw i π u * gam Tw π u * G' (-u) := by
    have := eventually_codiscrete_comp_homeomorph (Homeomorph.addLeft ((1 : ℂ) / 2)) hmain
    filter_upwards [this] with u hu
    simpa using hu
  obtain ⟨δ, hδ, hgd⟩ := hGH hP k k' L K hS T gc hk Tw n π hN hr
  have heps : Differentiable ℂ (eps Tw i π) := by
    obtain ⟨Kc, -, hKi⟩ := epsSz_done hP k k' L K hS T gc hk Tw n π hN hr
    obtain ⟨M, b, hMp, -, -, -, heq⟩ := hKi i
    rw [show eps Tw i π = fun u => b * (M : ℂ) ^ (-u) from funext heq]
    exact (differentiable_neg.const_cpow (Or.inl (by exact_mod_cast hMp.ne'))).const_mul b
  have hVo : IsOpen {u : ℂ | u.re < δ} := isOpen_lt Complex.continuous_re continuous_const
  have hF : DifferentiableOn ℂ (fun u => G u - eps Tw i π u * gam Tw π u * G' (-u)) {u : ℂ | u.re < δ} :=
    hG.differentiableOn.sub ((heps.differentiableOn.mul hgd).mul (hG'.comp differentiable_neg).differentiableOn)
  have hFa := hF.analyticOnNhd hVo
  have hfreq : ∃ᶠ u in 𝓝[≠] (-1 : ℂ), (fun u => G u - eps Tw i π u * gam Tw π u * G' (-u)) u = 0 := by
    have h0 : ∀ᶠ u in codiscreteWithin Set.univ, G u = eps Tw i π u * gam Tw π u * G' (-u) := hU
    rw [Filter.Eventually, mem_codiscreteWithin_iff_forall_mem_nhdsNE] at h0
    have h2 : ∀ᶠ u in 𝓝[≠] (-1 : ℂ), G u = eps Tw i π u * gam Tw π u * G' (-u) := by
      have := h0 (-1) (Set.mem_univ _)
      rw [Set.compl_univ, Set.union_empty] at this
      exact this
    exact (h2.mono fun u hu => sub_eq_zero.2 hu).frequently
  have hm1 : (-1 : ℂ) ∈ {u : ℂ | u.re < δ} := by show (-1 : ℂ).re < δ; simp; linarith
  have hzero := hFa.eqOn_zero_of_preconnected_of_frequently_eq_zero (halfplane_preconnected δ) hm1 hfreq
  intro u hu
  have hu' : u ∈ {u : ℂ | u.re < δ} := by show u.re < δ; linarith
  exact sub_eq_zero.1 (hzero hu')

end ArtinGaloisProofs.TensorFunctionalEquation
