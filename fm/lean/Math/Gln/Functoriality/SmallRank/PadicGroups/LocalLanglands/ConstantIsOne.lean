import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.DeRhamCharacters
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.CorrespondenceFromIsometry
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConjugateSelfDualCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SplitQuadraticField
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.PrescribedCompletion
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LFactorPolynomial
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Globalisation
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.UnramifiedEulerFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FamilyCharactersRank
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.TowerDescent
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.IsometricTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.DescentStep
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
section
set_option autoImplicit false
open scoped NumberField Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A ClassFieldsTheory ClassFieldsTheory.D ClassFieldsTheory.X Filter
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.cst
open AutomorphicRepresentationsGL BaseChangeAndInduction LocalCoefficients.Stab
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass cl_out)
variable {x : Pt} {ψ : AddChar x.K Circle} {𝓑 : Set (SupportCharacterPair x)}
theorem cl2 (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (I : Iso) (P : Pre ψ 𝓑) {a b : Cl x} {θ θ' : G → ℂ} (h : Sp 𝓑 ({a}, θ))
    (h' : Sp 𝓑 ({b}, θ')) : MeromorphicEq (gam a b ψ) (gD x ψ (θ * θ')) := by
  have g := P.good
  obtain ⟨⟨cu, ic⟩, -, H⟩ := I x ψ 𝓑 P _ h
  obtain ⟨⟨cu', ic'⟩, -, -⟩ := I x ψ 𝓑 P _ h'
  have ha : Cu a := cu a (Multiset.mem_singleton_self a)
  have hb : Cu b := cu' b (Multiset.mem_singleton_self b)
  have n0 := ha.pos
  have m0 := hb.pos
  obtain ⟨σ, hs, e⟩ : IC x (dm a) θ := by simpa [rk] using ic
  obtain ⟨σ', hs', e'⟩ : IC x (dm b) θ' := by simpa [rk] using ic'
  subst e e'
  have dσ := cl1 A B I P h σ hs rfl
  have dσ' := cl1 A B I P h' σ' hs' rfl
  obtain ⟨c, -, hc⟩ := (H _ h').1
  have s0s := smooth_dg A (cc_cont n0) (dm a)
  have k1 := smooth_reindexedKronecker hs hs'
  have k2 := smooth_reindexedKronecker s0s hs'
  obtain ⟨Nb, hNb⟩ := gs g hb σ' hs' dσ'
  obtain ⟨N1, hN1⟩ := BaseChangeAndInduction.stab x ψ {a} (s0 a) (dm b) (multisetGammaFactor {b} {BaseChangeAndInduction.ch 1} ψ) g (by simpa [AllCuspidal] using ha)
    (cus_s0 n0) (s0_rk n0) (s0_cc n0)
  obtain ⟨N, ⟨⟨⟨⟨e1, e2⟩, f1⟩, f2⟩, f3⟩, l1⟩ := ((((((eps_det g k1).and (eps_det g k2)).and
    (eventually_gD_eq_epsPsi (ψ := ψ) A k1)).and (eventually_gD_eq_epsPsi (ψ := ψ) A k2)).and (eventually_gD_eq_epsPsi (ψ := ψ) A hs')).and
    (eventually_ge_atTop (Nb + N1 + 2 * cond x (BaseChangeAndInduction.cc a) + 2))).exists
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨μ, cμ, cm, gm⟩ := ex_gm g (m := 2 * N + 2) (γ := π ^ (((2 * N + 2 : ℕ) : ℤ) + nPsi x ψ)) (by omega)
    (by rw [completion_ord_zpow, hπ, mul_one])
  obtain ⟨w, ew⟩ := rec_surj classFieldTheory_of_reciprocity x (π ^ (((2 * N + 2 : ℕ) : ℤ) + nPsi x ψ))
  rw [← ew] at gm
  have l : N ≤ cond x μ := by omega
  have cc2 : cond x (BaseChangeAndInduction.cc a * μ) = cond x μ := (((ClassFieldsTheory.stab x ψ (sd x ψ) μ g (psi'.sd x ψ g).1 cμ (by omega)).2 _
    gm).2 (BaseChangeAndInduction.cc a) (cc_cont n0) (by omega)).1
  have c3 : Continuous (μ * BaseChangeAndInduction.cc a) := cμ.mul (cc_cont n0)
  have l3 : N ≤ cond x (μ * BaseChangeAndInduction.cc a) := by rw [show μ * BaseChangeAndInduction.cc a = BaseChangeAndInduction.cc a * μ from MonoidHom.ext fun u => by simp only [MonoidHom.mul_apply]; exact mul_comm _ _, cc2]; exact l
  have st := (hN1 μ cμ ⟨N + 1, by omega⟩ (by omega) {b} (by simpa [AllCuspidal] using hb) (by simp [rk])
    ⟨1, 0, .of_eq fun s => by simp⟩).1
  have ich : IC x (dm b) (WeilDeligneTheory.ch σ' * chQ x μ) := isCharacter_twist hs' cμ
  have iq : IC x 1 (chQ x (BaseChangeAndInduction.cc a)) := ((A x 1 0 _ 0).2.1 ((A x 0 0 0 0).2.2.2.2.1 _ 1 (cc_cont n0)).1).2.1
  have i1 := (((A x 1 (dm b) _ _).1 iq).2.2.2.2.1 ich).2.1
  have tv : WeilDeligneTheory.triv x.W * (WeilDeligneTheory.ch σ' * chQ x μ) = WeilDeligneTheory.ch σ' * chQ x μ := by
    rw [← (A x 0 0 0 0).2.2.2.2.2.1, mul_comm]; exact ((A x _ 0 _ 0).1 ich).2.2.2.2.2.2.2
  have mq := ((A x 0 0 0 0).2.2.2.2.1 μ (BaseChangeAndInduction.cc a) cμ).2.1
  have side : ∀ s, multisetGammaFactor ((s0 a).map (tw μ)) {b} ψ s = epsPsi x ψ (parameterOfCharacter x (WeilDeligneTheory.ch (reindexedKronecker (dg (BaseChangeAndInduction.cc a) (dm a)) σ') * chQ x μ)) s := by
    intro s
    rw [s0_gam, BaseChangeAndInduction.gam_comm g (cuspidal_charClass c3).pos m0 ((cuspidal_charClass c3).gp g) (hb.gp g),
      BaseChangeAndInduction.gam_comm g (cuspidal_charClass cμ).pos m0 ((cuspidal_charClass cμ).gp g) (hb.gp g), hNb _ c3 (by omega), hNb _ cμ (by omega),
      ← f3 _ c3 l3, ← f3 _ cμ l, ← f2 _ cμ l, ch_reindexedKronecker, ch_dg_eq_add_smul_triv _ n0, mq]
    have a1 : (chQ x (BaseChangeAndInduction.cc a) + ((dm a - 1 : ℕ) : ℂ) • WeilDeligneTheory.triv x.W) * WeilDeligneTheory.ch σ' * chQ x μ =
        chQ x (BaseChangeAndInduction.cc a) * (WeilDeligneTheory.ch σ' * chQ x μ) + ((dm a - 1 : ℕ) : ℂ) • (WeilDeligneTheory.ch σ' * chQ x μ) := by
      rw [mul_assoc, add_mul, smul_mul_assoc, tv]
    rw [a1, (deligneGamma_add_nsmul A B g i1 ich (dm a - 1)).2]
    ring_nf
  have q := (hc μ cμ).symm.trans (st.trans (.of_eq side))
  rw [← ch_reindexedKronecker (σ := σ) (σ' := σ'), f1 μ cμ l] at q
  have d1 := (B x ψ _ _ g (isCharacter_twist k1 cμ)).2.2.2.2.2.2.2
  have d2 := (B x ψ _ _ g (isCharacter_twist k2 cμ)).2.2.2.2.2.2.2
  have q0 := congrFun (q.eq_of_cont (continuous_const.mul d1.continuous) d2.continuous) 0
  rw [e1 μ cμ l w gm 0, e2 μ cμ l w gm 0, det_reindexedKronecker, det_reindexedKronecker, dσ w, det_diagCharRep _ n0] at q0
  have ne : ((BaseChangeAndInduction.cc a (weilReciprocityMap x w) : ℂ) ^ dm b * (σ' w).det ^ dm a) *
      tate x (μ * E.om x 0) ψ (sd x ψ) ^ (dm a * dm b) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (pow_ne_zero _ (by rw [dσ' w]; exact Units.ne_zero _)))
      (pow_ne_zero _ (ClassFieldsTheory.tateNe x ψ _ _ g (psi'.sd x ψ g).1 (cμ.mul (E.continuous_normQuasicharacter 0))))
  have c1' : c = 1 := by
    have : (c - 1) * (((BaseChangeAndInduction.cc a (weilReciprocityMap x w) : ℂ) ^ dm b * (σ' w).det ^ dm a) *
        tate x (μ * E.om x 0) ψ (sd x ψ) ^ (dm a * dm b)) = 0 := by
      linear_combination q0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right ne)
  subst c1'
  have t1 : WeilDeligneTheory.ch σ * WeilDeligneTheory.ch σ' * chQ x 1 = WeilDeligneTheory.ch σ * WeilDeligneTheory.ch σ' := by
    rw [← ch_reindexedKronecker]; exact ((A x _ 0 _ 0).1 ⟨_, k1, rfl⟩).2.2.2.2.2.2.2
  have q1 := hc 1 (c1 x)
  simp only [t1, one_mul] at q1
  refine (MeromorphicEq.of_eq fun s => ?_).trans q1
  simp [multisetGammaFactor, tw_one]
end LocalLanglandsCorrespondence.cst
namespace LocalLanglandsCorrespondence
theorem cst (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (I : Iso) : Cst := fun _ _ _ P _ _ h =>
  ⟨fun σ hs e w => cst.cl1 A B I P h σ hs e w, fun _ _ h' => cst.cl2 A B I P h h'⟩
end LocalLanglandsCorrespondence
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl IsGaloisCharacterOfHecke)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open PolarisedDeformation PolarisedDeformation.da
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.nonNormalInduction_of_inputs
variable {l c : ℕ} [Fact l.Prime] {K M : Fld} {σ : Fin c → G} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}
theorem spl_two (h : Fd K) {P : Ideal Zb} (hP : P.IsMaximal) (h2 : ((2 : ℕ) : Zb) ∈ P) : Spl K P := fun g hg => by
  obtain ⟨cm, ⟨E, -, le, d, δ, h7, hδ, sq⟩, -⟩ := h
  obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
  by_contra gn
  obtain ⟨c, hc⟩ := ke.conj_ex
  have m := cm.two c (hu.conj_mem hc) g g2 (cm.cx c hc) gn
  have e1 : c (g δ) = δ := mem_Gal.1 m _ (le hδ)
  have e2 : c δ = -δ := by
    obtain ⟨φ, hφ⟩ := hc
    have s : φ δ ^ 2 = -(d : ℂ) := by rw [← map_pow, sq]; simp
    have d0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have a1 := congrArg Complex.re s
    have a2 := congrArg Complex.im s
    simp [pow_two] at a1 a2
    have : (φ δ).re = 0 := by
      by_contra ne
      have : (φ δ).im = 0 := (mul_eq_zero.1 (by linarith : (φ δ).re * (φ δ).im = 0)).resolve_left ne
      rw [this] at a1; nlinarith [mul_self_nonneg (φ δ).re]
    exact φ.injective (by rw [hφ, map_neg]; exact Complex.ext (by simp [this]) (by simp))
  have e3 : g δ = -δ := c.injective (by rw [e1, map_neg, e2, neg_neg])
  obtain ⟨n, rfl⟩ : ∃ n, d = 8 * n + 7 := ⟨d / 8, by omega⟩
  have q : ((1 + δ) / 2) * ((1 + δ) / 2 - 1) = -(2 * (n + 1)) := by
    push_cast at sq; linear_combination (1 / 4) * sq
  have i : IsIntegral ℤ ((1 + δ) / 2) := ⟨X ^ 2 - X + C (2 * (n + 1) : ℤ), by monicity!, by
    simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]; simp; linear_combination q⟩
  let w : Zb := ⟨_, i⟩
  have gw : g • w = 1 - w := Subtype.ext (by
    show g ((1 + δ) / 2) = 1 - (1 + δ) / 2
    rw [map_div₀, map_add, map_one, e3, map_ofNat]; ring)
  have st : ∀ x ∈ P, g • x ∈ P := fun x hx => by
    have : g • x ∈ g • P := Ideal.smul_mem_pointwise_smul_iff.2 hx
    rwa [show g • P = P from g1] at this
  have : w * (w - 1) ∈ P := by
    rw [show w * (w - 1) = ((2 : ℕ) : Zb) * -(n + 1) from FaithfulSMul.algebraMap_injective Zb Qb (by
      simp only [map_mul, map_sub, map_neg, map_add, map_one, map_natCast]; exact q.trans (by push_cast; ring))]
    exact P.mul_mem_right _ h2
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rcases hP.isPrime.mem_or_mem this with a | a
  · simpa [gw] using add_mem (st _ a) a
  · have := st _ a
    rw [smul_sub, gw, smul_one] at this
    simpa using neg_mem (add_mem this a)
def ez (M : Fld) (θ : G → (Ol l)ˣ) (g : G) : Ql l := if g ∈ Gal M then ((θ g : Ol l) : Ql l) else 0
lemma ez_conj_eq (hθ : IsHom (Gal M) θ) {u : G} (hu : u ∈ Gal M) (x : G) : ez M θ (u * x * u⁻¹) = ez M θ x := by
  unfold ez
  rw [mul_mem_cancel_right (inv_mem hu), mul_mem_cancel_left hu]
  split_ifs with h
  · rw [hθ _ (mul_mem hu h) _ (inv_mem hu), hθ _ hu _ h, hθ.inv hu, mul_right_comm, mul_inv_cancel, one_mul]
  · rfl
lemma ind_val (I : TensorProductLifting.IsInd K M σ θ W) {g : G} (hg : g ∈ Gal K) (i j) : (gen W g).val i j = ez M θ ((σ i)⁻¹ * g * σ j) := by
  refine (congrArg Subtype.val (I g hg i j)).trans ?_
  unfold ez; split_ifs <;> rfl
variable [NumberField K] [NumberField M] (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (I : TensorProductLifting.IsInd K M σ θ W)
  (hθ : IsHom (Gal M) θ)
include h1 h2 I hθ
lemma tr_ind {ι : Type} [Fintype ι] {t : ι → G} (R : Reps K M t) {g : G} (hg : g ∈ Gal K) :
    (gen W g).val.trace = ∑ i, ez M θ (t i * g * (t i)⁻¹) := by
  rw [R.sum (reps_inv h1 h2) (fun x => ez M θ (x * g * x⁻¹)) fun x _ y e => by
    rw [← ez_conj_eq hθ e (x * g * x⁻¹)]; congr 1; group]
  simp only [Matrix.trace, Matrix.diag, ind_val I hg, inv_inv]
theorem pol_ind (fK : Fd K) (fM : Fd M)
    (hp : ∀ c, GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal M, θ (c * g * c⁻¹) = θ g⁻¹) : IsPolarisedOnTraces₂ (2 * 0) (kp K) K (eps l) (gen W) := by
  intro s hs sn g hg
  obtain ⟨c, hc⟩ := ke.conj_ex
  have nK := fun x hx => hf.conj_mem_gal_of_cm₃ fK.1 (hu.conj_mem (K := K) hc) (x := x) hx
  have nM : ∀ x, c * x * c⁻¹ ∈ Gal M ↔ x ∈ Gal M := fun x => ⟨fun hx => by
    simpa [mul_assoc] using hf.conj_mem_gal_of_cm₃ fM.1 (inv_mem (hu.conj_mem (K := M) hc)) hx, hf.conj_mem_gal_of_cm₃ fM.1 (hu.conj_mem hc)⟩
  have cK := hu.conj_mem (K := K) hc
  have cn := fK.1.cx c hc
  have R : Reps K M fun j => c * (σ j)⁻¹ * s := ⟨fun j => by
    simpa [mul_assoc] using mul_mem (nK _ (inv_mem (h1 j))) (fK.1.two _ cK s hs cn sn), fun x hx => by
    have := (reps_inv h1 h2).2 (c⁻¹ * x * s⁻¹) (by
      simpa [mul_assoc] using mul_mem (hf.conj_mem_gal_of_cm₃ fK.1 (inv_mem cK) hx)
        (fK.1.two _ (inv_mem cK) _ (inv_mem hs) (by simpa) (by simpa)))
    refine (existsUnique_congr fun j => ?_).1 this
    rw [← nM]; simp [mul_assoc]⟩
  rw [mul_zero, pow_zero, one_mul, tr_ind h1 h2 I hθ R (inv_mem hg),
    tr_ind h1 h2 I hθ (reps_inv h1 h2) (hf.conj_mem_gal_of_cm₃ fK.1 hs hg)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show c * (σ j)⁻¹ * s * g⁻¹ * (c * (σ j)⁻¹ * s)⁻¹ = c * ((σ j)⁻¹ * (s * g * s⁻¹) * (σ j)⁻¹⁻¹)⁻¹ * c⁻¹ by group]
  unfold ez
  rw [nM, inv_mem_iff]
  split_ifs with h
  · rw [hp c hc _ (inv_mem h)]; simp only [inv_inv]
  · rfl
theorem irr_ind (le : K ≤ M) (N : Nor K M)
    (sep : ∀ s ∈ Gal K, s ∉ Gal M → ∃ a ∈ Gal M, θ (s⁻¹ * a * s) ≠ θ a) : Irr (Gal K) (gen W) := by
  have cos : ∀ i j, (σ i)⁻¹ * σ j ∈ Gal M → i = j := fun i j h => (h2 _ (h1 j)).unique h (by simp)
  refine hf.irr_sep (Gal M : Set G) (Gal_anti le) (fun x hx i j ne => ?_) (fun i j ne => ?_) fun i j => ?_
  · rw [ind_diag N le h1 h2 I hx, Matrix.diagonal_apply_ne _ ne]
  · obtain ⟨a, ha, e⟩ := sep _ (mul_mem (inv_mem (h1 i)) (h1 j)) fun m => ne (cos i j m)
    refine ⟨_, N _ (h1 i) _ ha, fun q => e ?_⟩
    rw [ind_diag N le h1 h2 I (N _ (h1 i) _ ha), Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at q
    simpa [mul_assoc] using (Units.ext (Subtype.ext q)).symm
  · have m := mul_mem (h1 j) (inv_mem (h1 i))
    refine ⟨_, m, ?_, fun j' ne => ?_⟩
    · rw [ind_val I m]; simp [ez]
    · rw [ind_val I m, ez, if_neg fun q => ne (cos _ _ (by simpa [mul_assoc] using q))]
end LocalLanglandsCorrespondence.nonNormalInduction_of_inputs
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl IsGaloisCharacterOfHecke)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open PolarisedDeformation PolarisedDeformation.da
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.nonNormalInduction_of_inputs
variable {l c n : ℕ} [Fact l.Prime] {K M : Fld} [NumberField K] [NumberField M] {ι : Ql l ≃+* ℂ}
lemma isRC_heckeCharCompNorm (h : K ≤ M) {χ : Hecke K} {ν : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ ν) : IsGaloisCharacterOfHecke ι (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) ν :=
  ⟨⟨fun a ha b hb => hc.1.1 a (Gal_anti h ha) b (Gal_anti h hb), hc.1.2.1, hc.1.2.2.mono (Gal_anti h)⟩, fun P hP hl w => by
    have m : w.1 ∈ (AutomorphicRepresentationsGL.ptk K P hP).W := ((WeilDeligneTheory.weil.sub _ _ (LocalCoefficients.BaseChangeRankOne.lePt h P hP)).1.le w.2).1
    rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc, hc.2 P hP hl ⟨w, m⟩]
    refine congrArg (fun z => ((χ.loc _ z : ℂˣ) : ℂ)) (Units.ext ?_)
    exact ((LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm (LocalCoefficients.BaseChangeRankOne.lePt h P hP) _).trans
      (LocalCoefficients.Loc.WeilGroupRankOne.rc.norm _ _ (LocalCoefficients.BaseChangeRankOne.lePt h P hP) ⟨w, m⟩ w rfl).symm).symm⟩
lemma inf_heckeCharCompNorm (h : K ≤ M) (χ : Hecke K) (φ) : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.inf φ = χ.cusp.inf (φ.comp (incl h)) := by
  rw [LocalCoefficients.Lift.inf_eq_pz_parE, LocalCoefficients.Lift.inf_eq_pz_parE]
  exact congrArg AutomorphicRepresentationsGL.pz (letI := (incl h).toAlgebra; χ.hecke_norm_embeddingParam LocalCoefficients.locInf φ)
lemma regularAlgebraic_of_exists_injective (π : Cusp K (Fin n)) (ho : Odd n) (h : ∀ τ, ∃ f : Fin n → ℤ, Function.Injective f ∧
    π.inf τ = ∑ j, {(f j : ℂ)}) : π.IsRegularAlgebraic := by
  obtain ⟨k, rfl⟩ := ho
  choose f f1 f2 using h
  refine ⟨fun τ i => i - k - f τ (Tuple.sort (f τ) i), fun τ => ⟨Fin.antitone_iff_succ_le.2 fun i => ?_, ?_⟩⟩
  · have := (Tuple.monotone_sort (f τ)).strictMono_of_injective ((f1 τ).comp (Equiv.injective _)) i.castSucc_lt_succ
    simp only [Function.comp, Fin.val_succ, Fin.val_castSucc] at this ⊢
    push_cast; omega
  · rw [f2, ← Equiv.sum_comp (Tuple.sort (f τ))]
    refine (show _ = Finset.univ.val.map fun i => (f τ (Tuple.sort (f τ) i) : ℂ) from Multiset.bind_singleton _ _).trans (Multiset.map_congr rfl fun i _ => ?_)
    simp only [AutomorphicRepresentationsGL.rhoB]; push_cast; ring
lemma conjSelfDual_of_isWeakInduction (S : da.Sp) {h : K ≤ M} (fK : Fd K) {hn : 0 < n} {A : Cusp M (Fin n)} {N : ℕ} {hN : 0 < N}
    {B : Cusp K (Fin N)} (u : B.Unitary) (ai : IsWeakAutomorphicInduction h {cf A hn} {cf B hN}) (hA : IsUnitaryConjSelfDual A) : IsUnitaryConjSelfDual B := by
  obtain ⟨_, -⟩ := fd_cm K fK
  obtain ⟨-, _, hA⟩ := hA
  obtain ⟨c, hc⟩ := ke.conj_ex
  obtain ⟨-, -, d, -, cj⟩ := (S.wops K M h _ 0 _ 0).1 ai
  have := cj (IsCMField.complexConj K).toRingEquiv (IsCMField.complexConj M).toRingEquiv fun x => Subtype.ext
    ((AutomorphicRepresentationsGL.La.cc_eq hc _).trans (AutomorphicRepresentationsGL.La.cc_eq hc x).symm)
  have e : BaseChangeAndInduction.cjI (IsCMField.complexConj M).toRingEquiv {cf A hn} = AutomorphicTensorProduct.dualI {cf A hn} :=
    congrArg (fun x => ({cf x hn} : Isob M)) hA
  exact ⟨u, inferInstance, cusp_eq_of_isobaric_singleton_eq (hn := hN) (isWeakInduction_unique₂ S (unitary_isobaricConj _ (unit_one (hn := hN) u))
    (BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual (unit_one (hn := hN) u)) (e ▸ this) d)⟩
lemma pol_of {χ : Hecke K} {ν : G → Ql l} (hc : IsGaloisCharacterOfHecke ι χ ν) (cs : IsUnitaryConjSelfDual χ.cusp) {c : G} (cx : GreenbergWilesCohomology.Conj c) {g : G}
    (hg : g ∈ Gal K) : ν (c * g * c⁻¹) = (ν g)⁻¹ := by
  obtain ⟨-, _, e⟩ := cs
  rw [LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp, LocalCoefficients.Lift.cusp_dual] at e
  have := LocalCoefficients.Lift.isRC_conj hc (σ := (IsCMField.complexConj K).toRingEquiv) (AutomorphicRepresentationsGL.La.cc_eq cx) fun g hg => quotientKrullDim.conj_mem_gal_of_isCx cx hg
  rw [Hecke.hecke_cusp_injective e] at this
  exact LocalCoefficients.Gal.rc_uniq this (LocalCoefficients.Lift.rc_inv hc) g hg
lemma hq_eq_ez_of_isRC (h : K ≤ M) {χ : Hecke M} {θ : G → (Ol l)ˣ} (hc : IsGaloisCharacterOfHecke ι χ fun g => ((θ g : Ol l) : Ql l)) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ (pt K P hP).W) : hq χ P g = ι (ez M θ g) := by
  have e := (WeilDeligneTheory.weil.sub (pt K P hP) (pt M P hP) ⟨h, rfl⟩).1
  rw [hq, dif_pos hP, ez]
  split_ifs with m
  · have m' : g ∈ (pt M P hP).W := e ▸ Subgroup.mem_inf.2 ⟨hg, m⟩
    exact (DefiniteUnitaryGroup.weilCharacter_apply (x := pt M P hP) _ ⟨g, m'⟩).trans (hc.2 P hP hl ⟨g, m'⟩).symm
  · rw [map_zero, WeilDeligneTheory.chQ, WeilDeligneTheory.subgroupExtendByZero₃, dif_neg fun q => m (e.le q).2]
variable {σ : Fin c → G} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}
  (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (I : TensorProductLifting.IsInd K M σ θ W)
  (hθ : IsHom (Gal M) θ) {χ : Hecke M} (hc : IsGaloisCharacterOfHecke ι χ fun g => ((θ g : Ol l) : Ql l))
include h1 h2 I hθ hc
lemma R_tr (h : K ≤ M) (u : BaseChangeAndInduction.UH χ) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G}
    (hg : g ∈ (pt K P hP).W) : UnitaryHeckeCharacterOver.R ⟨M, h, χ, u⟩ P g = ι (gen W g).val.trace := by
  have : Finite (Gal K ⧸ (Gal M).subgroupOf (Gal K)) := Finite.of_surjective (fun j => QuotientGroup.mk ⟨σ j, h1 j⟩) fun q => by
    obtain ⟨j, hj, -⟩ := h2 _ q.out.2
    exact ⟨j, by rw [← q.out_eq]; exact QuotientGroup.eq.2 hj⟩
  have := Fintype.ofFinite (Gal K ⧸ (Gal M).subgroupOf (Gal K))
  have R : Reps K M fun q : Gal K ⧸ (Gal M).subgroupOf (Gal K) => (q.out : G)⁻¹ := ⟨fun q => inv_mem q.out.2, fun x hx => by
    have k : ∀ q : Gal K ⧸ (Gal M).subgroupOf (Gal K), x * (q.out : G)⁻¹⁻¹ ∈ Gal M ↔ q = QuotientGroup.mk ⟨x, hx⟩⁻¹ := fun q => by
      rw [eq_comm]; conv_rhs => rw [← q.out_eq]
      exact (QuotientGroup.eq.trans (by simp [Subgroup.mem_subgroupOf])).symm
    simp only [k]; exact existsUnique_eq⟩
  rw [tr_ind h1 h2 I hθ R ((WeilDeligneTheory.weil.le (pt K P hP)).2 hg).2, map_sum, UnitaryHeckeCharacterOver.R, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [inv_inv]
  refine hq_eq_ez_of_isRC h hc (WeilDeligneTheory.smul_max hP _) (fun m => hl ?_) ?_
  · have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 m
    rwa [← MulSemiringAction.toRingHom_apply, map_natCast] at this
  · exact (WeilDeligneTheory.weil.conj (pt K P hP) _ _ (inv_mem q.out.2)).1.2 (by simpa [mul_assoc] using hg)
theorem isWeakInduction_of_attached (hM : InducedEulerFactors) (h : K ≤ M) (u : BaseChangeAndInduction.UH χ) (hn : 0 < c) {π : Cusp K (Fin c)} (a : IsAttachedIntegerExponent π ι (0 : ℕ) W) :
    IsWeakAutomorphicInduction h {cf χ.cusp one_pos} {cf π hn} := by
  obtain ⟨r, -, f⟩ := ka.isAttachedIntegerExponent_iff.1 a
  have E := hM K ⟨M, h, χ, u⟩
  obtain ⟨B, E⟩ := E
  rw [isWeakInduction_iff]
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := K) ((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and f (AutomorphicRepresentationsGL.ae_off l Fact.out)).and (p := _)
    (q := fun P => Off B P) ⟨B, fun _ _ o => o⟩)] with v ⟨⟨⟨_, f⟩, hl⟩, o⟩
  have hP := (WeilDeligneTheory.ptV K v).max
  obtain ⟨t, -, -, e, e'⟩ := E _ hP o
  rw [ka.place_point_of_place] at e
  simp only [ka.satake_isobaric_singleton]
  refine Eq.trans (congrArg eulerPolynomial₂ (AutomorphicRepresentationsGL.psum_inj fun k => ?_)) e
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob K (WeilDeligneTheory.ptV K v).P
  have m : φ ∈ (pt K _ hP).W := Subgroup.subset_closure hφ
  have := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (f φ hφ) k
  rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre r).1.pow (inv_mem hφ.1), ka.tF, dif_pos hP, ka.place_point_of_place] at this
  have d : -WeilDeligneTheory.deg K (WeilDeligneTheory.ptV K v).P (φ⁻¹ ^ k) = k := by
    rw [← zpow_natCast, WeilDeligneTheory.deg_zpow (inv_mem (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ)), WeilDeligneTheory.deg_inv (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ]; simp
  have e3 := e' _ (pow_mem (inv_mem m) k)
  rw [R_tr h1 h2 I hθ hc h u hP hl (pow_mem (inv_mem m) k), d] at e3
  simpa using this.symm.trans e3
end LocalLanglandsCorrespondence.nonNormalInduction_of_inputs
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl IsGaloisCharacterOfHecke)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open PolarisedDeformation PolarisedDeformation.da
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence.nonNormalInduction_of_inputs
variable {l c : ℕ} [Fact l.Prime] {K M : Fld} [NumberField K] [NumberField M] {ι : Ql l ≃+* ℂ}
lemma ex_reps (h : K ≤ M) : ∃ σ : Fin (K.relfinrank M) → G, (∀ j, σ j ∈ Gal K) ∧ ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M := by
  obtain ⟨e, ne⟩ := relfinrank_eq h
  have : Finite (Gal K ⧸ (Gal M).subgroupOf (Gal K)) := Nat.finite_of_card_ne_zero fun z => ne (e.trans z)
  let ε := Finite.equivFinOfCardEq (α := Gal K ⧸ (Gal M).subgroupOf (Gal K)) e.symm
  refine ⟨fun j => (ε.symm j).out, fun j => (ε.symm j).out.2, fun g hg => ?_⟩
  have k : ∀ j, ((ε.symm j).out : G)⁻¹ * g ∈ Gal M ↔ j = ε (QuotientGroup.mk ⟨g, hg⟩) := fun j => by
    rw [← ε.symm_apply_eq]; conv_rhs => rw [← (ε.symm j).out_eq]
    exact (QuotientGroup.eq.trans (by simp [Subgroup.mem_subgroupOf])).symm
  simp [k]
variable {σ : Fin c → G} {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}
theorem top (S : da.Sp) (fK : Fd K) (t : FieldTower₃ K M) (N : Nor K M)
    (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (I : TensorProductLifting.IsInd K M σ θ W) (r : IsRep (Gal K) W)
    {χ : Hecke M} (hc : IsGaloisCharacterOfHecke ι χ fun g => ((θ g : Ol l) : Ql l)) (rθ : IsRep (Gal M) (c1 θ)) (cs : IsUnitaryConjSelfDual χ.cusp)
    (hr : c = K.relfinrank M) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (ns : Nsp K M P)
    (sep : ∀ g ∈ loc K P, g ∉ Gal M → ∃ a ∈ Ine P ⊓ Gal M, θ (g⁻¹ * a * g) ≠ θ a) :
    ∃ π : Cusp K (Fin c), IsUnitaryConjSelfDual π ∧ IsAttachedIntegerExponent π ι (0 : ℕ) W ∧ IsSupercuspidalAt₂ π P ∧
      (∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = ∑ j, χ.cusp.inf (rsC M (φ.comp (σ j : Qb →+* Qb)))) ∧
      ∀ Q : Ideal Zb, Q.IsMaximal → Ine Q ⊓ Gal K ≤ Gal M → (∀ g ∈ Gal K, Sph χ.cusp (g • Q)) → Sph π Q := by
  have h := hu.le_of_fieldTower₂ t
  obtain ⟨B, J⟩ := exists_isAI_of_tower S t h N _ (unit_one (hn := one_pos) cs.1)
  have sup : ∀ κ : Hecke M, isobaricSupport {cf κ.cusp one_pos} (pt M P hP).v = {BaseChangeAndInduction.ch (BaseChangeAndInduction.lch κ _)} := fun κ => by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅, show (cf κ.cusp one_pos).f = κ.cusp from rfl, BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂, (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.continuous_heckeChar_localChar _ _)).supp]
  obtain ⟨β, hβ⟩ := J.sc P hP ns _ (sup χ) fun g hg gn m => by
    have g2 := (Subgroup.mem_inf.1 hg).2
    rw [show BaseChangeAndInduction.cjI (rs M g) {cf χ.cusp one_pos} = {cf (χ.cusp.cj _) one_pos} from rfl, LocalCoefficients.Lift.cusp_conj_eq_hcj_cusp, sup,
      Multiset.mem_singleton] at m
    obtain ⟨a, ha, ne⟩ := sep g⁻¹ (inv_mem hg) (by simpa using gn)
    have e1 := quotientKrullDim.galoisChar_eq_reciprocityChar_on_inertia (LocalCoefficients.Lift.isRC_conj hc (coe_rs_apply N g2) (N g g2)) hP hl ha
    rw [show (AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj χ (rs M g)).loc _ = χ.loc _ from (BaseChangeAndInduction.charClass_injective m).symm, quotientKrullDim.galoisChar_eq_reciprocityChar_on_inertia hc hP hl ha] at e1
    exact ne (by rw [inv_inv]; exact Units.ext (Subtype.ext (ι.injective e1.symm)))
  obtain ⟨hB, π, rfl⟩ := single_of hβ (N := c) (by
    rw [((S.wops K M h B B _ 0).1 J.ai).2.1, hr]; simp [AutomorphicTensorProduct.rank]; exact one_mul _)
  have u : π.Unitary := J.u _ (Multiset.mem_singleton_self _)
  have f := fr_ind S N h1 h2 I r (quotientKrullDim.attached_of_heckeCharacter ι (0 : ℕ) θ rθ hc fun g _ => by simp) J.ai (J.wbc N (reps_inv h1 h2))
  refine ⟨π, conjSelfDual_of_isWeakInduction S fK u J.ai cs, ka.isAttachedIntegerExponent_iff.2 ⟨r, ka.sph_AE π, ?_⟩, ⟨hP, supercuspidal_of_support_eq_singleton S hB hβ⟩, fun φ => ?_,
    fun Q hQ i H => ⟨hQ, J.sph Q hQ i (fun g hg Q' hQ' e ρ m => ?_) _ (Multiset.mem_singleton_self _)⟩⟩
  · rwa [show tI {cf π hB} (0 : ℕ) = ka.tF π (0 : ℕ) from funext fun Q => by simp only [tI, ka.tF, ka.satake_isobaric_singleton]] at f
  · have := J.inf (rsC K φ)
    rw [sum_emb h h1 h2] at this
    exact ((Multiset.singleton_bind _ _).symm.trans this).trans
      (Finset.sum_congr rfl fun j _ => Multiset.singleton_bind _ _)
  · subst e
    rw [Multiset.mem_singleton.1 m]
    exact (H g hg).2
theorem desc (S : da.Sp) (hDe : PolarisedDeformation.K.DescentAlongOneStep) (hUp : PolarisedDeformation.K.Up) (fK : Fd K) (t : FieldTower₃ K M) {W : Rep c (Ol 2)} {ι : Ql 2 ≃+* ℂ}
    (r : IsRep (Gal K) W) (pol : IsPolarisedOnTraces₂ (2 * 0) (kp K) K (eps 2) (gen W)) (irr : Irr (Gal M) (gen W)) {P : Ideal Zb}
    (sp : Spl K P) (hl : ((2 : ℕ) : Zb) ∉ P) (un : ∀ Q : Ideal Zb, Q.IsMaximal → Spl K Q ∨ Ine Q ⊓ Gal K ≤ Gal M)
    (H : ∃ π : Cusp M (Fin c), Rg π ∧ IsAttachedIntegerExponent π ι (0 : ℕ) W ∧ IsSupercuspidalAt₂ π P ∧ ∀ Q : Ideal Zb, Q.IsMaximal → Spl K Q ∨ Sph π Q) :
    ∃ π : Cusp K (Fin c), Rg π ∧ IsAttachedIntegerExponent π ι (0 : ℕ) W ∧ IsSupercuspidalAt₂ π P ∧ ∀ Q : Ideal Zb, Q.IsMaximal → Spl K Q ∨ Sph π Q := by
  refine fieldTower_induction_bottom (Q := fun a _ _ => K ≤ a → ∃ π : Cusp a (Fin c), Rg π ∧ IsAttachedIntegerExponent π ι (0 : ℕ) W ∧ IsSupercuspidalAt₂ π P ∧
    ∀ Q : Ideal Zb, Q.IsMaximal → Spl K Q ∨ Sph π Q) (fun _ => H)
    (fun a a' _ _ _ _ d s σ η C h st u u' _ ih le => ?_) t (hu.le_of_fieldTower₂ t) le_rfl
  obtain ⟨π', rg', at', sc', gd'⟩ := ih (le.trans C.le)
  have mo := fun Q => hu.spl_mono fK st.1 le (P := Q)
  obtain ⟨π, rg, bc, att⟩ := hDe 2 c d 0 a a' ι π' W P st rg' (.inr fun Q hQ m => spl_two st.1 hQ m)
    (hu.isRep_mono (Gal_anti le) r) (hu.isPolarisedOnTraces_mono fK st.1 le pol) (hu.irr_mono (Gal_anti h) irr) at' (mo _ sp) sc' hl
    fun Q hQ => (gd' Q hQ).imp_left (mo Q)
  refine ⟨π, rg, att, ((hUp c a a' π π' st.1 (.single ⟨d, st⟩) rg.conjSelfDual₂.1 rg'.conjSelfDual₂.1 bc).2.2.2.2.2.2 P).2.2.2.2.2.1 sc',
    fun Q hQ => or_iff_not_imp_left.2 fun ns => ?_⟩
  obtain ⟨_, hn, b⟩ := bc
  have := (((S.locS a a' d s σ η C st.2.2.1 u u' _ _ (unit_one rg.conjSelfDual₂.1) (unit_one rg'.conjSelfDual₂.1)).2 b).2 (pt a' Q hQ).v).2.1
  rw [ka.under_place_point] at this
  exact ⟨hQ, this (eta_unr C st.2.2.1 (nor_of_step st) hQ ((inf_le_inf_left _ (Gal_anti le)).trans
    (((un Q hQ).resolve_left ns).trans (Gal_anti h)))) (fun ρ m => Multiset.mem_singleton.1 m ▸ ((gd' Q hQ).resolve_left ns).2)
    _ (Multiset.mem_singleton_self _)⟩
theorem exists_isWeakInduction (S : da.Sp) (t : FieldTower₃ K M) (h : K ≤ M) : ∀ X : Isob M, AutomorphicTensorProduct.Unit X → ∃ A, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h X A := fun X uX => by
  refine fieldTower_induction_bottom (Q := fun a _ h => ∃ A : Isob a, AutomorphicTensorProduct.Unit A ∧ IsWeakAutomorphicInduction h X A) ⟨X, uX, isWeakInduction_refl X⟩
    (fun a a' _ _ _ _ d s σ η C h st u u' _ ⟨A', uA', b'⟩ => ?_) t h
  obtain ⟨A, uA, b, -⟩ := S.ai a a' d s σ η C st.2.2.1 u u' A' uA'
  exact ⟨A, uA, isWeakInduction_trans₂ b b'⟩
end LocalLanglandsCorrespondence.nonNormalInduction_of_inputs
namespace LocalLanglandsCorrespondence
open nonNormalInduction_of_inputs
theorem nonNormalInduction_of_inputs (I : GlobalFamilyInputs) (hDe : PolarisedDeformation.K.DescentAlongOneStep) (hUp : PolarisedDeformation.K.Up) (hM : InducedEulerFactors) : HarrisTaylorNonNormalInduction := by
  intro k k₁ L₁ L K' _ _ P h χ m p u cs mi inf sph reg
  have S : da.Sp := ⟨I.gl.smo, I.gl.glob, I.gl.exp, I.gl.wops, I.gl.p1, I.gl.locN, I.gl.bc, I.gl.ai, I.gl.locS, I.gl.locBC, I.inf⟩
  obtain ⟨f1, l1⟩ := ke.fieldTower_isUnramifiedCMField_and_le p.t1 p.fd
  obtain ⟨f2, l2⟩ := ke.fieldTower_isUnramifiedCMField_and_le p.t2 f1
  obtain ⟨f3, l3⟩ := ke.fieldTower_isUnramifiedCMField_and_le p.t3 f2
  have := nf f1; have := nf f2; have := nf f3
  obtain ⟨ι⟩ : Nonempty (Ql 2 ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota 2
  have hl : ((2 : ℕ) : Zb) ∉ P := by simpa using p.two
  obtain ⟨θ, hθ⟩ := LocalCoefficients.rChar χ _ (LocalCoefficients.alg_of_wt (a := fun φ _ => -m φ) fun φ => ⟨antitone_const, by
    rw [inf]; simp [AutomorphicRepresentationsGL.rhoB]⟩) ι
  have rθ : IsRep (Gal K') (c1 θ) := hf.c1_rep hθ.ch.1 hθ.ch.2
  obtain ⟨σ, h1, h2⟩ := ex_reps l3
  have g3 := Gal_anti p.le'
  have h1' := fun j => Gal_anti l2 (h1 j)
  have cos : ∀ i j, (σ i)⁻¹ * σ j ∈ Gal K' → i = j := fun i j e =>
    (h2 _ (h1 j)).unique (p.inf (Subgroup.mem_inf.2 ⟨e, mul_mem (inv_mem (h1 i)) (h1 j)⟩)) (by simp)
  have h2' : ∀ g ∈ Gal k₁, ∃! j, (σ j)⁻¹ * g ∈ Gal K' := fun g hg => by
    obtain ⟨x, hx, e⟩ := p.sur g hg
    obtain ⟨j, hj, -⟩ := h2 x hx
    have q : (σ j)⁻¹ * g ∈ Gal K' := by simpa [mul_assoc] using mul_mem (g3 hj) e
    exact ⟨j, q, fun i hi => cos _ _ (by simpa [mul_assoc] using mul_mem hi (inv_mem q))⟩
  obtain ⟨W, J, r⟩ := hi.ind_ex h1' h2' rθ
  have J' : TensorProductLifting.IsInd L₁ L σ θ W := fun g hg i j => by
    rw [J g (Gal_anti l2 hg)]
    exact if_congr ⟨fun e => p.inf (Subgroup.mem_inf.2 ⟨e, mul_mem (mul_mem (inv_mem (h1 i)) hg) (h1 j)⟩), fun e => g3 e⟩ rfl rfl
  have ne : ∀ g, ((θ g : Ol 2) : Ql 2) ≠ 0 := fun g => by simp
  have pl := fun c cx g hg => pol_of hθ.rc cs (c := c) cx (g := g) hg
  have pol := pol_ind h1' h2' J hθ.ch.1 f1 p.fd' fun c cx g hg => Units.ext (Subtype.ext (by
    rw [hθ.ch.1.inv hg, pl c cx g hg]
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← MulMemClass.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl))
  have sep : ∀ g ∈ loc L₁ P, g ∉ Gal L → ∃ a ∈ Ine P ⊓ Gal L, θ (g⁻¹ * a * g) ≠ θ a := fun g hg gn => by
    obtain ⟨a, ha, e⟩ := reg g hg gn
    have m2 : g⁻¹ * a * g ∈ Ine P ⊓ Gal L := Subgroup.mem_inf.2 ⟨AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff.1 (by
      rw [show g • P = P from hg.1]; exact ha.1), by simpa using p.nor _ (inv_mem hg.2) _ ha.2⟩
    refine ⟨a, ha, fun q => e ?_⟩
    have k := fun x (hx : x ∈ Ine P ⊓ Gal L) => hq_eq_ez_of_isRC le_rfl hθ.rc p.max hl (inertia_mem_weilGroup P p.max ⟨hx.1, g3 hx.2⟩)
    rw [k _ m2, k _ ha, ez, ez, if_pos (g3 m2.2), if_pos (g3 ha.2), q]
  have rc := isRC_heckeCharCompNorm p.le' hθ.rc
  obtain ⟨B, cB, aB, sB, iB, gB⟩ := top S f2 p.t3 p.nor h1 h2 J' (hu.isRep_mono (Gal_anti l2) r) rc
    (hu.isRep_mono g3 rθ) (quotientKrullDim.conjSelfDual₂ f3 rc fun c cx g hg => by rw [pl c cx g (g3 hg), mul_inv_cancel₀ (ne g)]) rfl p.max hl
    p.nsp sep
  have gd : ∀ Q : Ideal Zb, Q.IsMaximal → Spl k₁ Q ∨ Sph B Q := fun Q hQ => or_iff_not_imp_left.2 fun ns =>
    gB Q hQ ((inf_le_inf_left _ (Gal_anti l2)).trans ((p.unr Q hQ).resolve_left ns)) fun g hg => by
      have hQ' := WeilDeligneTheory.smul_max hQ g
      have ns' : ¬ Spl k₁ (g • Q) := fun s => ns (by
        simpa using kb.split_smul_of_mem_gal_maximalReal f1 (inv_mem (Gal_anti f1.1.le (Gal_anti l2 hg))) s)
      have l2' : ((2 : ℕ) : Zb) ∉ g • Q := fun x => ns' (spl_two f1 hQ' x)
      exact ⟨hQ', (LocalCoefficients.BaseChangeRankOne.one_loc _ _).sph.2 (LocalCoefficients.Lift.rc_unr rc l2' fun x hx => quotientKrullDim.reciprocityChar_eq_one_on_inertia hθ.rc hQ' l2'
        ((LocalCoefficients.BaseChangeRankOne.one_loc _ _).sph.1 ((sph _ hQ').resolve_left ns').2) ⟨hx.1, g3 hx.2⟩)⟩
  have ra : B.IsRegularAlgebraic := regularAlgebraic_of_exists_injective B p.odd fun τ => by
    obtain ⟨φ, hφ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
    obtain rfl : rsC L₁ φ = τ := RingHom.ext hφ
    refine ⟨fun j => m (rsC K' (φ.comp (σ j : Qb →+* Qb))), fun i j e => cos i j (mem_Gal.2 fun x hx => ?_), ?_⟩
    · have : σ i x = σ j x := φ.injective (DFunLike.congr_fun (mi e) ⟨x, hx⟩)
      show (σ i)⁻¹ (σ j x) = x
      rw [← this]; exact (σ i).symm_apply_apply x
    · rw [iB]
      exact Finset.sum_congr rfl fun j _ => (inf_heckeCharCompNorm _ _ _).trans (inf _)
  have irr : Irr (Gal L₁) (gen W) := irr_ind h1 h2 J' (fun a ha b hb => hθ.ch.1 a (g3 ha) b (g3 hb)) l3 p.nor fun s hs sn => by
    obtain ⟨x, hx, e⟩ := p.nsp s hs
    obtain ⟨a, ha, q⟩ := sep x hx fun z => sn (by simpa using inv_mem (mul_mem e (inv_mem z)))
    have y : x⁻¹ * a * x ∈ Gal K' := g3 (by simpa using p.nor _ (inv_mem hx.2) _ ha.2)
    refine ⟨a, ha.2, fun z => q ?_⟩
    rw [← z, show s⁻¹ * a * s = (s⁻¹ * x) * (x⁻¹ * a * x) * (s⁻¹ * x)⁻¹ by group,
      hθ.ch.1 _ (mul_mem (g3 e) y) _ (inv_mem (g3 e)), hθ.ch.1 _ (g3 e) _ y, hθ.ch.1.inv (g3 e), mul_right_comm,
      mul_inv_cancel, one_mul]
  obtain ⟨π, rg, att, -⟩ := desc S hDe hUp f1 p.t2 r pol irr p.spl hl
    (fun Q hQ => (p.unr Q hQ).imp_right fun i => i.trans (Gal_anti l3))
    ⟨B, ⟨p.odd, p.one, f2, cB, ra, fun Q hQ => (gd Q hQ).imp_left (hu.spl_mono f1 f2 l2)⟩, aB, sB, gd⟩
  have hn := zero_lt_one.trans p.one
  obtain ⟨A, uA, b⟩ := exists_isWeakInduction S p.t1 l1 _ (unit_one (hn := hn) rg.conjSelfDual₂.1)
  exact ⟨A, uA, isWeakInduction_trans₂ b (isWeakInduction_of_attached h1' h2' J hθ.ch.1 hθ.rc hM p.le u hn att)⟩
end LocalLanglandsCorrespondence
end
end
section
namespace LocalLanglandsCorrespondence.M
open AutomorphicRepresentationsGL
theorem gb : GaloisDeligneFactorProperties := galB galA
theorem is : Iso := iso galA gb
theorem ce : IrreducibleCharSingleClass := corE galA is
theorem ol : TowerStepSurjectivity := towerStepSurjectivity_holds galA is ce
theorem ml : InducedLocalCharSum := mLoc galA
theorem me : InducedEulerFactors := mEul galA
theorem mg : TateDeligneGammaComparison := mGam galA gb
theorem mr : MackeyRestriction := mRes galA
theorem mm : InducedCharClosure := mMul galA
theorem pg (I : AutomorphicTensorProduct.In) : GlobalFamilyGammaProperty := preG I galA gb ml mg me mm
theorem inS (I : GlobalFamilyInputs) : PolarisedDeformation.IsobaricInputs := PolarisedDeformation.inS I.gl.smo I.gl.glob I.gl.exp I.gl.wops I.gl.p1 I.gl.locN I.gl.bc I.gl.ai I.gl.locS
  I.gl.locBC I.inf I.gl.desc I.gl.locBC2 BaseChangeAndInduction.Main.supercuspidalGlobalisation_holds₃
theorem na (I : GlobalFamilyInputs) : HarrisTaylorNonNormalInduction := nonNormalInduction_of_inputs I ((inS I).de I.gal) (inS I).up me
theorem gg (I : GlobalFamilyInputs) : GlobalFamilyGenerates := genG_of_nonNormalInduction I.gl galA ml me fldG_holds (chars chevalleyDegreeOnePlaces_holds) (regCh galA) (na I)
theorem sg (I : GlobalFamilyInputs) : GlobalFamilySpans := spanG_of_genG (gg I) (pg I.gl) (spanL galA is)
theorem tg (I : GlobalFamilyInputs) : GlobalFamilyTotal := globalFamilyTotal_holds I galA is ol (pg I.gl) (sg I) mr PolarisedDeformation.flMain
theorem fd (K : CharactersWithLocalConditions.Fld) [NumberField K] [NumberField.IsCMField K] (b : AutomorphicTensorProduct.Base K) : PolarisedDeformation.Fd K := PolarisedDeformation.flMain.2.2.2.2.2.2.1 K b
theorem good (I : GlobalFamilyInputs) (x : WeilDeligneTheory.Pt) : Good x := good_all (pg I.gl) (sg I) (tg I) (fldX_of_fl PolarisedDeformation.flMain) (trG galA) fd x
theorem as (Q : AddCharChange) : Asm := asm galA gb is ce (cst galA gb is) Q
theorem supercuspidalCorrespondence_of_addCharChange (Q : AddCharChange) (I : GlobalFamilyInputs) : SupercuspidalCorrespondenceExists := supercuspidalCorrespondenceExists_of_good (as Q) (good I)
end LocalLanglandsCorrespondence.M
end
