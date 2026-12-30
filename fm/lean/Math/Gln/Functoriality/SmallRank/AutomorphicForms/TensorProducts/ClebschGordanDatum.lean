import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.PoleCount
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalGammaFactor
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.LocalDataStatements
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ConverseTheoremConclusion
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
section loc
variable {x : Pt} {M N : Multiset (Cl x × ℕ)}
theorem cg_tw {χ : Chr x} (k : Continuous χ) (h : ∀ p ∈ M, dm p.1 = 1) :
    cgM (M.map fun p => (tw χ p.1, p.2)) N = (cgM M N).map fun r => (tw χ r.1, r.2) := by
  rw [cgM, cgM, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun p m => ?_
  rw [Multiset.map_bind]
  refine Multiset.bind_congr fun q _ => ?_
  simp only [cg1, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun i _ => ?_
  have e1 : χ ^ 1 = χ := MonoidHom.ext fun u => by simp
  rw [cc_tw k (by rw [h p m]; exact one_pos), h p m, e1, tw_tw]
end loc
variable {k : Fld} [NumberField k]
theorem localComponentClass_twist (I : In) (μ : Hecke k) (π : CF k) (v : AutomorphicTensorProduct.Pl k) : localComponentClass (π.f.tw μ) v = tw (lch μ v) (localComponentClass π.f v) :=
  ((I.glob k π.rk π.f v π.2).2.2.2.2.2.2.2.1 μ).1
theorem isobaricSegments_twist (I : In) (μ : Hecke k) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) :
    isobaricSegments (twI μ A) v = (isobaricSegments A v).map fun p => (tw (lch μ v) p.1, p.2) := by
  rw [isobaricSegments, isobaricSegments, isobaricLocalClasses, isobaricLocalClasses, twI, Multiset.map_map, Multiset.bind_map, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun π _ => ?_
  have h1 := isUnlinkedSegmentProduct_sg_clv I (cf (π.f.tw μ) π.2) v
  have h2 := (isUnlinkedSegmentProduct_sg_clv I π v).tw (dim_localComponentClass_pos I π v) (TensorLocalData.continuous_localHeckeChar μ v)
  have e : localComponentClass (cf (π.f.tw μ) π.2).f v = tw (lch μ v) (localComponentClass π.f v) := localComponentClass_twist I μ π v
  rw [e] at h1
  show sg (localComponentClass (cf (π.f.tw μ) π.2).f v) = _
  rw [e]
  exact h2.uniq h1
theorem principalSeries_twist (I : In) (μ : Hecke k) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport A v)) : PS (isobaricSupport (twI μ A) v) := fun c m => by
  rw [isobaricSupport_twist I] at m
  obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 m
  rw [rank_class_twist (TensorLocalData.continuous_localHeckeChar μ v)]; exact h c' hc'
def TwistedClebschGordanDatum (X Z : Isob k) (μ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : Multiset (Cl (ptV k v)) := (cgM (isobaricSegments (twI μ X) v) (isobaricSegments Z v)).map qs
theorem tenL_bind_supp (I : In) (X Z : Isob k) (v : AutomorphicTensorProduct.Pl k) :
    (localTensorMultiset X Z v).bind supp = (isobaricSupport X v).bind fun c => (isobaricSupport Z v).map (tw (cc c)) := by
  rw [localTensorMultiset, Multiset.bind_assoc]
  refine Multiset.bind_congr fun c m => ?_
  rw [bind_tw (cc_cont (cuspidal_of_mem_isobaric_support I m).pos) fun a m => (gn_locI_isobaric I Z v a m).1, ← isobaric_support_eq_bind]
theorem cg_supp (I : In) (hb : Comb) {X Z : Isob k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport X v)) :
    ((cgM (isobaricSegments X v) (isobaricSegments Z v)).map qs).bind supp = (localTensorMultiset X Z v).bind supp := by
  have c := cuspidalMultisegment_cgM (cuspidalMultisegment_isobaricSegments I X v) (cuspidalMultisegment_isobaricSegments I Z v)
  rw [Multiset.bind_map, Multiset.bind_congr fun r m => supp_qs_eq_str (c r m), tenL_bind_supp I,
    (hb _ _ _ (cuspidalMultisegment_isobaricSegments I X v) (cuspidalMultisegment_isobaricSegments I Z v)).1 (isobaricSegments_dim_eq_one I h), isobaricSegments_bind_string I, isobaricSegments_bind_string I]
theorem gn_Dv2 (I : In) (X Z : Isob k) (μ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : AllClassesGenericPosDim (ψv v) (TwistedClebschGordanDatum X Z μ v) :=
  Multiset.forall_mem_map_iff.2 fun r m =>
    have c := cuspidalMultisegment_cgM (cuspidalMultisegment_isobaricSegments I (twI μ X) v) (cuspidalMultisegment_isobaricSegments I Z v) r m
    ⟨dm_qs_pos c, gp_qs_of_goodPsi (standardAddChar_good v) c⟩
theorem sph_seg (I : In) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (hs : SphI A v) {p} (m : p ∈ isobaricSegments A v) : p.2 = 0 ∧ p.1 ∈ isobaricSupport A v := by
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨gd, ge, G, dζ, -⟩ := I.glob k π.rk π.f v π.2
  obtain ⟨M, hM, h0⟩ := spherical_segments_are_points G π.2 gd ge (hs π hπ)
  have e : sg (localComponentClass π.f v) = M := hM.uniq (isUnlinkedSegmentProduct_sg_clv I π v)
  rw [e] at m
  have z := h0 p m
  refine ⟨z, ?_⟩
  refine Multiset.mem_of_le (support_le_isobaric_support hπ v) ?_
  rw [hM.supp]
  refine Multiset.mem_bind.2 ⟨p, m, ?_⟩
  rw [str_zero _ z]
  exact Multiset.mem_singleton_self _
theorem exists_eq_tw_of_mem_cgM_of_sphI {X Z : Isob k} {v : AutomorphicTensorProduct.Pl k} {a : Cl (ptV k v)} (I : In) (hZ : SphI Z v) (hX : SphI X v) (m : a ∈ (cgM (isobaricSegments X v) (isobaricSegments Z v)).map qs) :
    ∃ c ∈ isobaricSupport X v, ∃ e ∈ isobaricSupport Z v, a = tw (cc c) e := by
  obtain ⟨r, mr, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨p, hp, q, hq, i, hi, rfl⟩ := mem_cgM.1 mr
  obtain ⟨z1, c1⟩ := sph_seg I hX hp
  obtain ⟨z2, c2⟩ := sph_seg I hZ hq
  have e : p.2 + q.2 - 2 * i = 0 := by omega
  refine ⟨p.1, c1, q.1, c2, ?_⟩
  rw [e, segmentClass_zero ((cuspidalMultisegment_isobaricSegments I Z v q hq).tw (cc_cont (cuspidalMultisegment_isobaricSegments I X v p hp).pos))]
theorem exists_twistedClebschGordanDatum (I : In) (hb : Comb) {S : Finset (AutomorphicTensorProduct.Pl k)} {X Z : Isob k} {μ : Hecke k} (hμ : Fin0 μ) (hX : Unit X) (hZ : Unit Z)
    (hsX : ∀ v ∉ S, PS (isobaricSupport X v)) : ∃ φ : CD S (rank X * rank Z), φ.D = TwistedClebschGordanDatum X Z μ := by
  refine ⟨⟨TwistedClebschGordanDatum X Z μ, fun v hv => ⟨gn_Dv2 I X Z μ v, ?_⟩, ⟨1, ?_⟩⟩, rfl⟩
  · have h' := principalSeries_twist I μ (hsX v hv)
    have g := gn_Dv2 I X Z μ v
    have gT := gn_tenL_isobaric I (twI μ X) Z v
    rw [← rk_bind_supp fun a m => (g a m).1, TwistedClebschGordanDatum, cg_supp I hb h', rk_bind_supp fun a m => (gT a m).1, rk_tenL_eq_card_mul_rank I h',
      card_eq_rk h', rk_isobaricSupport_eq_rank I, BaseChangeAndInduction.CuspFormLocalComponents₂.rank_isobaricTwist]
  · filter_upwards [sph_ev' I Z, sph_ev' I (twI μ X)] with v hZv hXv
    intro a ha
    obtain ⟨c, hc, e, he, rfl⟩ := exists_eq_tw_of_mem_cgM_of_sphI I hZv hXv ha
    obtain ⟨x, rfl, hx⟩ := isobaricSupport_exponent_lt_half_of_spherical I hXv (unit_tw I hμ hX) c hc
    obtain ⟨z, rfl, hz⟩ := isobaricSupport_exponent_lt_half_of_spherical I hZv hZ e he
    refine ⟨x + z, ?_, tw_cc_ch_nu_eq_ch_nu_add x z⟩
    rw [Complex.add_re, abs_le]; rw [abs_lt] at hx hz; constructor <;> linarith
theorem dat_bd2 (I : In) (hb : Comb) {S : Finset (AutomorphicTensorProduct.Pl k)} {X Z : Isob k} {μ : Hecke k} (hμ : Fin0 μ)
    (hX : Unit X) (hZ : Unit Z) (hX0 : X ≠ 0) (hZ0 : Z ≠ 0) (hsX : ∀ v ∉ S, PS (isobaricSupport X v)) {n : ℕ} (hr : rank X * rank Z ≤ n)
    (φ : CD S (rank X * rank Z)) (hφ : φ.D = TwistedClebschGordanDatum X Z μ) : φ.Bd (n + 1) := by
  intro v hv a ha c hc
  have hA := AutomorphicTensorProduct.genericClassSegments_holds
  have hG := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_inputs I
  have h' := principalSeries_twist I μ (hsX v hv)
  rw [hφ] at ha
  have mc : c ∈ (TwistedClebschGordanDatum X Z μ v).bind supp := Multiset.mem_bind.2 ⟨a, ha, hc⟩
  rw [TwistedClebschGordanDatum, cg_supp I hb h', tenL_bind_supp I] at mc
  obtain ⟨c1, hc1, mc⟩ := Multiset.mem_bind.1 mc
  obtain ⟨c2, hc2, rfl⟩ := Multiset.mem_map.1 mc
  rw [isobaricSupport_twist I] at hc1
  obtain ⟨c0, hc0, rfl⟩ := Multiset.mem_map.1 hc1
  obtain ⟨π, hπ, m0⟩ := Multiset.mem_bind.1 hc0
  obtain ⟨ζ, hζ, m2⟩ := Multiset.mem_bind.1 hc2
  have kμ := TensorLocalData.continuous_localHeckeChar μ v
  obtain ⟨t, ht, e⟩ := bd_supp I hA hG π (hX π hπ) v kμ (r := 0) (fun u => by
    rw [norm_localHeckeChar_eq_one hμ, Real.rpow_zero]) _ (Multiset.mem_map_of_mem _ m0)
  have d1 : dm (tw (lch μ v) c0) = 1 := h' _ (by rw [isobaricSupport_twist I]; exact Multiset.mem_map_of_mem _ hc0)
  have kc : Continuous (cc (tw (lch μ v) c0)) := cc_cont (by rw [d1]; exact one_pos)
  obtain ⟨t', ht', e'⟩ := bd_supp I hA hG ζ (hZ ζ hζ) v kc (r := t) (fun u => by
    rw [e u, d1]; simp) _ (Multiset.mem_map_of_mem _ m2)
  refine ⟨t', ?_, e'⟩
  have r1 := rk_le_rank hπ
  have r2 := rk_le_rank hζ
  have p1 := rank_ge_one hX0
  have p2 := rank_ge_one hZ0
  have hs : rank X + rank Z ≤ n + 1 := by
    obtain ⟨a, ea⟩ := Nat.exists_eq_add_of_le p1
    obtain ⟨b, eb⟩ := Nat.exists_eq_add_of_le p2
    rw [ea, eb] at hr ⊢
    nlinarith
  have hn : 1 ≤ n := le_trans (Nat.mul_le_mul p1 p2) hr
  have r1' : (π.rk : ℝ) ≤ rank X := by exact_mod_cast r1
  have r2' : (ζ.rk : ℝ) ≤ rank Z := by exact_mod_cast r2
  have hs' : (rank X : ℝ) + rank Z ≤ n + 1 := by exact_mod_cast hs
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [abs_zero, add_zero] at ht
  linarith
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
variable {k : Fld} [NumberField k]
theorem twistedClebschGordanDatum_lPolynomial (I : In) (hL : LocLp) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (hps : PS (isobaricSupport X v))
    (hE : Exact2 A Z {τ} v) :
    ((TwistedClebschGordanDatum X Z μ v).map fun a => InverseLocalLPolynomial (ψv v) (localComponentClass τ.f v) a).prod =
      ((twI μ X).map fun π => (A.map fun ρ => InverseLocalLPolynomial (ψv v) (localComponentClass π.f v) (localComponentClass ρ.f v)).prod).prod := by
  have := hL k A (twI μ X) Z τ v (principalSeries_twist I μ hps) hE qs fun p h => isUnlinkedSegmentProduct_qs_singleton h
  simpa [LpM, isobaricLocalClasses, TwistedClebschGordanDatum, Multiset.map_map] using this
theorem twist_support_eq_character (I : In) {X : Isob k} {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport X v)) {c} (m : c ∈ isobaricSupport X v) :
    tw (lch μ v) c = ch (xc μ v c) ∧ cc (tw (lch μ v) c) = xc μ v c := by
  obtain ⟨χ, kχ, rfl⟩ := exists_charClass_of_dim_eq_one (h c m)
  have e : xc μ v (ch χ) = lch μ v * χ := by rw [xc, centralChar_charClass kχ]
  rw [e, twist_charClass]
  exact ⟨rfl, centralChar_charClass (cont_mul (TensorLocalData.continuous_localHeckeChar μ v) kχ)⟩
theorem card_support_eq_rank (I : In) {X : Isob k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport X v)) : Multiset.card (isobaricSupport X v) = rank X := by
  rw [card_eq_rk h, rk_isobaricSupport_eq_rank I]
theorem Dv2_bind_supp (I : In) (hb : Comb) {X Z : Isob k} {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport X v)) :
    (TwistedClebschGordanDatum X Z μ v).bind supp = (isobaricSupport X v).bind fun c => (isobaricSupport Z v).map (tw (xc μ v c)) := by
  rw [TwistedClebschGordanDatum, cg_supp I hb (principalSeries_twist I μ h), tenL_bind_supp I, isobaricSupport_twist I, Multiset.bind_map]
  exact Multiset.bind_congr fun c m => by rw [(twist_support_eq_character I h m).2]
theorem gamma_prod_eq_prod_gamM (I : In) (hb : Comb) {X Z : Isob k} {τ : CF k} {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport X v)) :
    MeromorphicEq (fun s => ((TwistedClebschGordanDatum X Z μ v).map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod)
      fun s => ((isobaricSupport X v).map fun c => multisetGammaFactor ((isobaricSupport Z v).map (tw (xc μ v c))) (supp (localComponentClass τ.f v)) (ψv v) s).prod := by
  have G := standardAddChar_good v
  refine (gam_dat I (τ := τ) (gn_Dv2 I X Z μ v)).trans (MeromorphicEq.of_eq fun s => ?_)
  rw [Dv2_bind_supp I hb h, gamma_multiset_bind_right]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c m => ?_)
  have kχ := continuous_support_character (μ := μ) I m
  rw [multisetGamma_comm G (allCuspidal_support (dim_localComponentClass_pos I τ v)) ((cuspidal_isobaric_support I Z v).tw kχ)]
theorem twistedClebschGordanDatum_gamma [Fact CharCusp] (I : In) (hb : Comb) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (hps : PS (isobaricSupport X v))
    {c : ℂ} (hG : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) v χ) fun s => c * isobaricTwistedLocalGamma Z {τ} v χ s) :
    MeromorphicEq (isobaricPairGammaFactor (twI μ X) A v) fun s => c ^ rank X * ((TwistedClebschGordanDatum X Z μ v).map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod := by
  have G := standardAddChar_good v
  have one : isobaricSupport (oneI k) v = {ch 1} := by
    simp only [isobaricSupport, oneI, Multiset.singleton_bind]
    rw [BaseChangeAndInduction.Ar.localClass_one₂]; exact (cuspidal_charClass continuous_const).supp
  have sτ : isobaricSupport {τ} v = supp (localComponentClass τ.f v) := by simp [isobaricSupport]
  refine (isobaricPairGammaFactor_eq_gamma_support I _ A v).trans ?_
  refine MeromorphicEq.trans ?_ ((MeromorphicEq.rfl (f := fun _ => c ^ rank X)).mul (gamma_prod_eq_prod_gamM I hb hps).symm)
  have e1 : multisetGammaFactor (isobaricSupport (twI μ X) v) (isobaricSupport A v) (ψv v) =
      fun s => ((isobaricSupport X v).map fun e => multisetGammaFactor {ch (xc μ v e)} (isobaricSupport A v) (ψv v) s).prod := by
    rw [isobaricSupport_twist I]; funext s
    simp only [multisetGammaFactor, Multiset.map_map, Function.comp_apply]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun e m => ?_)
    rw [(twist_support_eq_character I hps m).1]; simp
  rw [e1]
  refine (MeromorphicEq.mprod (isobaricSupport X v) (G := fun e s => c * multisetGammaFactor ((isobaricSupport Z v).map (tw (xc μ v e))) (supp (localComponentClass τ.f v)) (ψv v) s)
    fun e m => ?_).trans (MeromorphicEq.of_eq fun s => ?_)
  · have kχ := continuous_support_character (μ := μ) I m
    have := hG _ kχ
    simp only [isobaricTwistedLocalGamma, one, sτ] at this
    rwa [gamma_character_eq_gamma_twist G kχ (cuspidal_isobaric_support I A v)]
  · rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, card_support_eq_rank I hps]
theorem twistedClebschGordanDatum_local_factors [Fact CharCusp] (I : In) (hb : Comb) (hL : LocLp) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : AutomorphicTensorProduct.Pl k}
    (hps : PS (isobaricSupport X v)) (hE : Exact2 A Z {τ} v) {c : ℂ} (hc : c ≠ 0)
    (hG : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A (oneI k) v χ) fun s => c * isobaricTwistedLocalGamma Z {τ} v χ s)
    (JP JPd : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → ℂ[X]) (Jε : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → ℂ → ℂ)
    (hJ : ∀ p ∈ twI μ X ×ˢ A, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass p.1.f v) (localComponentClass p.2.f v) (JP p) (JPd p) (Jε p))
    (P Pd : Cl (ptV k v) → ℂ[X]) (ε : Cl (ptV k v) → ℂ → ℂ)
    (hD : ∀ a ∈ TwistedClebschGordanDatum X Z μ v, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass τ.f v) a (P a) (Pd a) (ε a)) :
    ((TwistedClebschGordanDatum X Z μ v).map P).prod = ((twI μ X ×ˢ A).map JP).prod ∧
      ((TwistedClebschGordanDatum X Z μ v).map Pd).prod = ((twI μ X ×ˢ A).map JPd).prod ∧
      ∀ u, ((twI μ X ×ˢ A).map fun p => Jε p u).prod = c ^ rank X * ((TwistedClebschGordanDatum X Z μ v).map fun a => ε a u).prod := by
  have G := standardAddChar_good v
  have e1 : ((TwistedClebschGordanDatum X Z μ v).map P).prod = ((twI μ X ×ˢ A).map JP).prod := by
    rw [Multiset.map_congr rfl fun a m => (AutomorphicTensorProduct.lp_eq G (hD a m)).symm, twistedClebschGordanDatum_lPolynomial I hL hps hE, prod_product]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun π hπ => congrArg Multiset.prod
      (Multiset.map_congr rfl fun ρ hρ => AutomorphicTensorProduct.lp_eq G (hJ (π, ρ) (Multiset.mem_product.2 ⟨hπ, hρ⟩))))
  have hg : MeromorphicEq (fun s => ((twI μ X ×ˢ A).map fun p => gam (localComponentClass p.1.f v) (localComponentClass p.2.f v) (ψv v) s).prod)
      fun s => c ^ rank X * ((TwistedClebschGordanDatum X Z μ v).map fun a => gam (localComponentClass τ.f v) a (ψv v) s).prod := by
    refine (MeromorphicEq.of_eq fun s => ?_).trans (twistedClebschGordanDatum_gamma I hb hps hG)
    rw [prod_product]; rfl
  have key : ((twI μ X ×ˢ A).map JPd).prod = ((TwistedClebschGordanDatum X Z μ v).map Pd).prod ∧
      ∀ u, ((twI μ X ×ˢ A).map fun p => Jε p u).prod = c ^ rank X * ((TwistedClebschGordanDatum X Z μ v).map fun a => ε a u).prod := by
    refine dual_polynomial_prod_eq_of_gamma_eq (x := ptV k v) (ψ := ψv v) G (twI μ X ×ˢ A) (TwistedClebschGordanDatum X Z μ v) (fun p => localComponentClass p.1.f v)
      (fun p => localComponentClass p.2.f v) (fun _ => localComponentClass τ.f v) (fun a => a) JP JPd Jε P Pd ε ?_ ?_ ?_ ?_ ?_
    · exact hJ
    · exact hD
    · exact e1.symm
    · exact pow_ne_zero _ hc
    · exact hg
  exact ⟨e1, key.1.symm, key.2⟩
end CMBaseChange
end
end
section
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
def IsWeakTensorFamily (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) (Z : Isob k) (A : Cusp k (Fin (2 * n + 1)) → Isob k) : Prop :=
  ∀ τ, Tw T l τ → Unit (A τ) ∧ rank (A τ) = rank Z * (2 * n + 1) ∧ IsWeakTensorProduct₂ Z {cfT τ} (A τ)
theorem clebschGordan_datum_gamma_identity [Fact CharCusp] (I : In) (hb : Comb) (hL : LocLp) {T : Types k (2 * n + 1)} {l : ArithProgressionWeights k} {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hX : Unit X) (hsX : ∀ v ∉ T.S, PS (isobaricSupport X v)) (hF : IsWeakTensorFamily T l Z A)
    (hEx : ∀ τ, Tw T l τ → ∀ v ∉ T.S, Exact2 (A τ) Z {cfT τ} v)
    {μ : Hecke k} (hμ : Fin0 μ) (hst : IsStableForAllTwists T l X A μ) (φ : CD T.S (rank X * rank Z)) (hφ : φ.D = TwistedClebschGordanDatum X Z μ)
    {τ : Cusp k (Fin (2 * n + 1))} (hτ : Tw T l τ) (c : AutomorphicTensorProduct.Pl k → ℂ) (S'' : Finset (AutomorphicTensorProduct.Pl k)) (hc0 : ∀ v, c v ≠ 0)
    (hc1 : ∀ v ∉ S'', c v = 1)
    (hcg : ∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma (A τ) (oneI k) v χ) fun s => c v * isobaricTwistedLocalGamma Z {cfT τ} v χ s)
    (Q : ℂ → ℂ) (hS : MeromorphicEq (fun u => ∏ w ∈ T.S, multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) (ψv w) u)
      fun u => (∏ w ∈ T.S, c w) ^ rank X * Q u)
    (aa bb : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → ℂ → ℂ) (hab : ∀ p ∈ twI μ X ×ˢ A τ, RankinSelbergTheory.Gam p.1.f p.2.f (aa p) (bb p)) :
    ∃ E, Differentiable ℂ E ∧ RankinSelbergTheory.Poly E ∧ ∀ P Pd ε, φ.LE τ P Pd ε → ∃ D Ep : ℂ → ℂ,
      ContinuousOn D {s | 2 ≤ s.re} ∧ ContinuousOn Ep {s | 2 ≤ s.re} ∧
      (∀ s : ℂ, 2 ≤ s.re → D s ≠ 0 ∧ Ep s ≠ 0 ∧ Ep s = Ai.PartialEpsilonFactor φ ε (1 - s) ∧ HasProd (Ai.TwistedLocalLFactor φ P s) (E s) ∧
        HasProd (Ai.TwistedLocalLFactor φ Pd s) (D s)) ∧
      ∀ᶠ s in codiscrete ℂ, 2 ≤ s.re → E (1 - s) * ((twI μ X ×ˢ A τ).map fun p => bb p (1 - s)).prod =
        ((twI μ X ×ˢ A τ).map fun p => aa p (1 - s)).prod * ((∏ v ∈ S'', c v) ^ rank X * Q (1 - s)) * Ep s * D s := by
  set ps := twI μ X ×ˢ A τ with hps
  obtain ⟨uA, -, -⟩ := hF τ hτ
  have uX := unit_tw I hμ hX
  have hu : ∀ p ∈ ps, p.1.f.Unitary ∧ p.2.f.Unitary := fun p m =>
    ⟨uX _ (Multiset.mem_product.1 m).1, uA _ (Multiset.mem_product.1 m).2⟩
  have hFF : ∀ w ∈ T.S, ∀ p ∈ ps, ∀ s, FF (supp (localComponentClass p.1.f w)) (supp (localComponentClass p.2.f w)) s = 0 := by
    intro w hw p m s
    have e := (hst w hw τ hτ).2 s
    rw [← isobaricSupport_twist I] at e
    exact poleCount_eq_zero_of_le (support_le_isobaric_support (Multiset.mem_product.1 m).1 w) (support_le_isobaric_support (Multiset.mem_product.1 m).2 w) e
  obtain ⟨w1, hw1⟩ := T.ne
  have hw : w1 ∈ T.S := Finset.mem_union_left _ hw1
  have nd : ∀ p ∈ ps, ∀ t, ¬ RankinSelbergTheory.Du p.1.f p.2.f t ∧ ¬ RankinSelbergTheory.Du p.1.f.dual p.2.f.dual t := fun p m t =>
    not_dual_of_no_local_pole I (hFF w1 hw p m) t
  choose JP JPd Jε hJ using fun p : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k => Ar.exists_jpss_factors I p.1.f p.2.f p.1.2 p.2.2
  obtain ⟨E, Dd, dE, pE, dD, hs, fe⟩ := family_functional_equation I ps hu nd JP JPd Jε (fun p _ => hJ p) aa bb hab
  refine ⟨E, dE, pE, fun P Pd ε hLE => ?_⟩
  have hgd := gammaData_of_datum I φ τ (by omega) hLE
  have hgp : ∀ v, ∀ p ∈ ps, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass p.1.f v) (localComponentClass p.2.f v) (JP p v) (JPd p v) (Jε p v) :=
    fun v p _ => gammaData_of_local_lEpsilon I p.1.f p.2.f p.1.2 p.2.2 v (hJ p v)
  have hloc : ∀ v ∉ T.S, ((φ.D v).map (P v)).prod = (ps.map fun p => JP p v).prod ∧
      ((φ.D v).map (Pd v)).prod = (ps.map fun p => JPd p v).prod ∧
      ∀ u, (ps.map fun p => Jε p v u).prod = c v ^ rank X * ((φ.D v).map fun a => ε v a u).prod := by
    intro v hv
    have h := hgd v hv
    rw [hφ] at h ⊢
    exact twistedClebschGordanDatum_local_factors I hb hL (hsX v hv) (hEx τ hτ v hv) (hc0 v) (hcg v) (fun p => JP p v) (fun p => JPd p v)
      (fun p => Jε p v) (hgp v) (P v) (Pd v) (ε v) h
  have hone : ∀ w ∈ T.S, ∀ p ∈ ps, JP p w = 1 ∧ JPd p w = 1 := fun w hw p m =>
    lPolynomial_and_dual_eq_one (standardAddChar_good w) (hgp w p m) (hFF w hw p m)
  have hprod : ∀ (R : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k → AutomorphicTensorProduct.Pl k → ℂ[X]) (R' : ∀ v, Cl (ptV k v) → ℂ[X]) (F : ℂ → ℂ) (s : ℂ),
      (∀ w ∈ T.S, ∀ p ∈ ps, R p w = 1) → (∀ v ∉ T.S, ((φ.D v).map (R' v)).prod = (ps.map fun p => R p v).prod) →
      HasProd (fun v => ((ps.map fun p => evq v (R p v) s).prod)⁻¹) (F s) → HasProd (Ai.TwistedLocalLFactor φ R' s) (F s) := by
    intro R R' F s h1 h2 h3
    have sub : Function.mulSupport (fun v => ((ps.map fun p => evq v (R p v) s).prod)⁻¹) ⊆ {v | v ∉ T.S} := by
      intro v hv
      by_contra h
      simp only [Set.mem_ofPred_eq, not_not] at h
      apply hv
      show ((ps.map fun p => evq v (R p v) s).prod)⁻¹ = 1
      rw [Multiset.map_congr rfl fun p m => by rw [h1 v h p m]]
      simp [evq]
    refine ((hasProd_subtype_iff_of_mulSupport_subset sub).2 h3).congr_fun fun v => ?_
    simp only [Ai.TwistedLocalLFactor, Function.comp_apply]
    rw [← evq_multiset_prod, h2 v.1 v.2, evq_multiset_prod]
  have hfin : ∀ p ∈ ps, {v | Jε p v ≠ 1}.Finite := fun p _ => fin_ne_one (eps_ae I p.1.f p.2.f p.1.2 p.2.2 (hJ p))
  have hFe : {v | ∃ p ∈ ps, Jε p v ≠ 1}.Finite := by
    refine (ps.toFinset.finite_toSet.biUnion fun p hp => hfin p (Multiset.mem_toFinset.1 hp)).subset ?_
    rintro v ⟨p, m, h⟩; exact Set.mem_biUnion (Multiset.mem_toFinset.2 m) h
  set G0 : Finset (AutomorphicTensorProduct.Pl k) := S'' ∪ hFe.toFinset with hG0
  have hout : ∀ v ∉ G0, c v = 1 ∧ ∀ p ∈ ps, Jε p v = 1 := fun v hv =>
    ⟨hc1 v fun h => hv (Finset.mem_union_left _ h), fun p m => by
      by_contra h; exact hv (Finset.mem_union_right _ (hFe.mem_toFinset.2 ⟨p, m, h⟩))⟩
  have he1 : ∀ v ∉ G0, ∀ u, (ps.map fun p => Jε p v u).prod = 1 := fun v hv u =>
    Multiset.prod_eq_one fun x hx => by
      obtain ⟨p, m, rfl⟩ := Multiset.mem_map.1 hx; rw [(hout v hv).2 p m]; rfl
  have hd1 : ∀ v : {v // v ∉ T.S}, v.1 ∉ G0 → ∀ u, ((φ.D v).map fun a => ε v a u).prod = 1 := by
    intro v hv u
    have := (hloc v.1 v.2).2.2 u
    rw [he1 v.1 hv u, (hout v.1 hv).1, one_pow, one_mul] at this
    exact this.symm
  have hsub : ∀ {g : {v // v ∉ T.S} → ℂ}, (∀ v : {v // v ∉ T.S}, v.1 ∉ G0 → g v = 1) →
      Function.mulSupport g ⊆ ↑(G0.subtype fun v => v ∉ T.S) := fun {g} h v hv => by
    rw [Finset.mem_coe, Finset.mem_subtype]; by_contra h'; exact hv (h v h')
  have hEf : ∀ u, Ai.PartialEpsilonFactor φ ε u = ∏ v ∈ G0.subtype (fun v => v ∉ T.S), ((φ.D v).map fun a => ε v a u).prod :=
    fun u => finprod_eq_prod_of_mulSupport_subset _ (hsub fun v hv => hd1 v hv u)
  have hcd : ∀ v : {v // v ∉ T.S}, Continuous (fun u => ((φ.D v).map fun a => ε v a u).prod) ∧
      ∀ u, ((φ.D v).map fun a => ε v a u).prod ≠ 0 := fun v =>
    ⟨continuous_multiset_prod _ fun a m => (BaseChangeAndInduction.G.mono_diff ((hgd v.1 v.2 a m).mono (standardAddChar_good v.1))).continuous,
      fun u => Multiset.prod_ne_zero fun h => by
        obtain ⟨a, m, e⟩ := Multiset.mem_map.1 h
        exact ((hgd v.1 v.2 a m).mono (standardAddChar_good v.1)).ne u e⟩
  have hE' : MeromorphicEq (fun u => ∏ w ∈ T.S, (ps.map fun p => Jε p w u).prod)
      fun u => (∏ w ∈ T.S, c w) ^ rank X * Q u := by
    refine MeromorphicEq.trans ?_ hS
    have h : ∀ w ∈ T.S.val, MeromorphicEq (fun u => (ps.map fun p => Jε p w u).prod)
        (multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) (ψv w)) := by
      intro w hw
      have e1 : (fun u => (ps.map fun p => Jε p w u).prod) = isobaricPairGammaFactor (twI μ X) (A τ) w := by
        funext u
        rw [isobaricPairGammaFactor]
        refine Eq.trans ?_ (prod_product (twI μ X) (A τ) fun p => gam (localComponentClass p.1.f w) (localComponentClass p.2.f w) (ψv w) u)
        refine congrArg Multiset.prod (Multiset.map_congr rfl fun p m => ?_)
        rw [(hgp w p m).gam (standardAddChar_good w), (hone w hw p m).1, (hone w hw p m).2]
        simp [evq]
      rw [e1, ← isobaricSupport_twist I]; exact isobaricPairGammaFactor_eq_gamma_support I _ _ w
    exact MeromorphicEq.mprod T.S.val h
  have hsc : (Function.mulSupport fun v => c v ^ rank X).Finite :=
    S''.finite_toSet.subset fun v hv => by by_contra h; exact hv (by simp [hc1 v h])
  have hc2 : (∏ w ∈ T.S, c w) ^ rank X * ∏ᶠ v : {v // v ∉ T.S}, c v ^ rank X = (∏ v ∈ S'', c v) ^ rank X := by
    rw [← Finset.prod_pow, ← finprod_split T.S hsc,
      finprod_eq_prod_of_mulSupport_subset _ (s := S'') fun v hv => by by_contra h; exact hv (by simp [hc1 v h]),
      Finset.prod_pow]
  refine ⟨Dd, fun s => Ai.PartialEpsilonFactor φ ε (1 - s), dD.continuous.continuousOn, ?_, fun s hs2 => ?_, ?_⟩
  · refine Continuous.continuousOn ?_
    simp only [hEf]
    exact continuous_finsetProd _ fun v _ => (hcd v).1.comp (continuous_const.sub continuous_id)
  · obtain ⟨a1, a2, a3⟩ := hs s (by linarith)
    refine ⟨a1, ?_, rfl, hprod JP P E s (fun w hw p m => (hone w hw p m).1) (fun v hv => (hloc v hv).1) a2,
      hprod JPd Pd Dd s (fun w hw p m => (hone w hw p m).2) (fun v hv => (hloc v hv).2.1) a3⟩
    show Ai.PartialEpsilonFactor φ ε (1 - s) ≠ 0
    rw [hEf]; exact Finset.prod_ne_zero_iff.2 fun v _ => (hcd v).2 _
  · filter_upwards [fe, ev_refl hE'] with s h1 h2 _
    rw [h1]
    have hsupE : (Function.mulSupport fun v => (ps.map fun p => Jε p v (1 - s)).prod).Finite :=
      G0.finite_toSet.subset fun v hv => by by_contra h; exact hv (he1 v h _)
    have A1 := (finprod_mprod ps (fun p v => Jε p v (1 - s)) fun p m =>
      (hfin p m).subset fun v hv => by intro h; apply hv; simp only [h, Pi.one_apply]).1
    have A2 := finprod_split T.S hsupE
    have hs1 : (Function.mulSupport fun v : {v // v ∉ T.S} => c v ^ rank X).Finite :=
      (Finset.finite_toSet (S''.subtype fun v => v ∉ T.S)).subset fun v hv => by
        rw [Finset.mem_coe, Finset.mem_subtype]; by_contra h; exact hv (by simp [hc1 v h])
    have hs2' : (Function.mulSupport fun v : {v // v ∉ T.S} => ((φ.D v).map fun a => ε v a (1 - s)).prod).Finite :=
      (Finset.finite_toSet _).subset (hsub fun v hv => hd1 v hv _)
    have A3 : ∏ᶠ v : {v // v ∉ T.S}, (ps.map fun p => Jε p v (1 - s)).prod =
        (∏ᶠ v : {v // v ∉ T.S}, c v ^ rank X) * Ai.PartialEpsilonFactor φ ε (1 - s) := by
      rw [Ai.PartialEpsilonFactor, ← finprod_mul_distrib hs1 hs2']
      exact finprod_congr fun v => (hloc v.1 v.2).2.2 (1 - s)
    rw [A1, A2, A3, h2, ← hc2]
    ring
end CMBaseChange
end
end
section
open NumberField Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
theorem twistedClebschGordanDatum_nice [Fact CharCusp] (I : In) (hcb : Comb) (hLl : LocLp) (T : Types k (2 * n + 1)) (l : ArithProgressionWeights k) {X Z : Isob k}
    {A : Cusp k (Fin (2 * n + 1)) → Isob k} (hX : Unit X) (hZ : Unit Z) (hX0 : X ≠ 0) (hr : rank X * rank Z ≤ n)
    (hsX : ∀ v ∉ T.S, PS (isobaricSupport X v)) (hF : IsWeakTensorFamily T l Z A)
    (hEx : ∀ τ, Tw T l τ → ∀ v ∉ T.S, Exact2 (A τ) Z {cfT τ} v) (hAr : ArchimedeanGammaIndependent T l X Z A) {μ : Hecke k} (hμ : Fin0 μ)
    (hst : IsStableForAllTwists T l X A μ) (φ : CD T.S (rank X * rank Z)) (hφ : φ.D = TwistedClebschGordanDatum X Z μ) : IsNiceConverseDatum T l φ 2 := by
  by_cases hne : ∃ τ₀ z₀, TwZ T l τ₀ z₀
  swap
  · exact ⟨fun _ => 0, 0, fun τ z h => absurd ⟨τ, z, h⟩ hne⟩
  obtain ⟨τ₀, z₀, h₀⟩ := hne
  have hrZ : rank Z < 2 * n + 1 := by
    have := Nat.mul_le_mul_right (rank Z) (rank_ge_one hX0); rw [one_mul] at this; omega
  let b : ∀ w : AutomorphicTensorProduct.Pl k, Cl (ptV k w) := fun w => if w ∈ T.S1 then T.τ0 w else localComponentClass τ₀ w
  have hb : ∀ w ∈ T.S, Cu (b w) ∧ dm (b w) = 2 * n + 1 ∧
      ∀ τ z, TwZ T l τ z → localComponentClass τ w = tw (nu _ (twistUnramifiedExponent T z₀ z w)) (b w) := by
    intro w hw
    by_cases h1 : w ∈ T.S1
    · simp only [b, if_pos h1, twistUnramifiedExponent]
      exact ⟨(T.cu w h1).1, (T.cu w h1).2, fun τ z hz => hz.2.2.2 w h1⟩
    · simp only [b, if_neg h1, twistUnramifiedExponent]
      obtain ⟨hp, hcv⟩ := pre_spec T hw h1
      obtain ⟨-, -, -, d, -⟩ := I.glob k _ τ₀ w (Nat.succ_pos _)
      refine ⟨?_, d, fun τ z hz => ?_⟩
      · have := ((I.twC k n T l τ₀ z₀ τ₀ z₀ h₀ h₀).2 _ hp).2.1; rwa [hcv] at this
      · have := ((I.twC k n T l τ₀ z₀ τ z h₀ hz).2 _ hp).2.2; rwa [hcv] at this
  have hq : ∀ w ∈ T.S, w ∉ T.S1 → SymplecticTransfer.qv w = SymplecticTransfer.qv (pre T w) := fun w hw h1 => by
    obtain ⟨hp, hcv⟩ := pre_spec T hw h1
    have := ((I.twC k n T l τ₀ z₀ τ₀ z₀ h₀ h₀).2 _ hp).1; rwa [hcv] at this
  have hmono : ∀ w, ∃ (C : ℂ) (F : ℤ), w ∈ T.S → C ≠ 0 ∧ ∀ (A' : Isob k) (τ : AutomorphicTensorProduct.CF k) (y c : ℂ),
      localComponentClass τ.f w = tw (nu _ y) (b w) →
      (∀ χ : Chr (ptV k w), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A' (oneI k) w χ) fun s => c * isobaricTwistedLocalGamma Z {τ} w χ s) →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport A' w) (ψv w)) (multisetGammaFactor ((S0 X w).map (tw (lch μ w))) (isobaricSupport A' w) (ψv w)) →
      MeromorphicEq (multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport A' w) (ψv w))
        fun s => c ^ rank X * (C * (SymplecticTransfer.qv w : ℂ) ^ (-(F * (s + y)))) := fun w => by
    by_cases hw : w ∈ T.S
    · obtain ⟨C, F, h1, h2⟩ := s_mono I hX0 hrZ (TensorLocalData.continuous_localHeckeChar μ w) (hb w hw).1 (hb w hw).2.1
      exact ⟨C, F, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨1, 0, fun h => absurd h hw⟩
  choose C F hCF using hmono
  have hGam : ∀ p : AutomorphicTensorProduct.CF k × AutomorphicTensorProduct.CF k, ∃ a b : ℂ → ℂ, p.1.f.Unitary → p.2.f.Unitary → RankinSelbergTheory.Gam p.1.f p.2.f a b := by
    intro p
    by_cases h : p.1.f.Unitary ∧ p.2.f.Unitary
    · obtain ⟨a, b, hab⟩ := I.fe k _ _ p.1.f p.2.f p.1.2 p.2.2 h.1 h.2
      exact ⟨a, b, fun u u' => hab _ _ u u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun u u' => absurd ⟨u, u'⟩ h⟩
  choose aa bb hab using hGam
  have uX := unit_tw I hμ hX
  have habm : ∀ τ, Tw T l τ → ∀ p ∈ twI μ X ×ˢ A τ, RankinSelbergTheory.Gam p.1.f p.2.f (aa p) (bb p) := fun τ hτ p m =>
    hab p (uX _ (Multiset.mem_product.1 m).1) ((hF τ hτ).1 _ (Multiset.mem_product.1 m).2)
  obtain ⟨g, hg⟩ := hAr μ hμ
  have hL : ∀ τ, Tw T l τ → ∃ (c : AutomorphicTensorProduct.Pl k → ℂ) (S'' : Finset (AutomorphicTensorProduct.Pl k)), (∀ v, c v ≠ 0) ∧ (∀ v ∉ S'', c v = 1) ∧
      (∀ v (χ : Chr (ptV k v)), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma (A τ) (oneI k) v χ) fun s => c v * isobaricTwistedLocalGamma Z {cfT τ} v χ s) ∧
      MeromorphicEq (fun s => PP X μ (A τ) aa s / PP X μ (A τ) bb s) fun s => ((∏ v ∈ S'', c v)⁻¹) ^ rank X * g s := by
    intro τ hτ
    obtain ⟨uA, -, hW⟩ := hF τ hτ
    have uτ : Unit {cfT τ} := Ar.unit_one' hτ.choose_spec.1
    obtain ⟨c, S'', hc0, hc1, hcg, harch⟩ := I.lemG k (A τ) (oneI k) Z {cfT τ} uA Ar.unit_one hZ uτ (by
      filter_upwards [hW] with v hv
      rw [Ar.isobaricSatake_one I, AutomorphicTensorProduct.Ar.tens_one, hv])
    refine ⟨c, S'', hc0, hc1, hcg, ?_⟩
    obtain ⟨gA, hgA⟩ := Ar.exists_isobaricGammaFactor I (A τ) (oneI k) uA Ar.unit_one
    obtain ⟨gZ, hgZ⟩ := Ar.exists_isobaricGammaFactor I Z {cfT τ} hZ uτ
    have h1 := harch (Hecke.one k) gA gZ (fun x => by simp [Hecke.one]) (by rwa [isobaric_twist_trivial]) (by rwa [isobaric_twist_trivial])
    have hP : (∏ v ∈ S'', c v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hc0 v
    have h2 : MeromorphicEq gA fun s => (∏ v ∈ S'', c v)⁻¹ * gZ s := by
      filter_upwards [h1] with s hs
      rw [← hs]; field_simp
    have hgX : IsIsobaricArchimedeanGamma (twI μ X) (A τ) fun s => PP X μ (A τ) aa s / PP X μ (A τ) bb s := by
      refine ⟨fun π ρ => aa (π, ρ), fun π ρ => bb (π, ρ), fun π hπ ρ hρ =>
        habm τ hτ (π, ρ) (Multiset.mem_product.2 ⟨hπ, hρ⟩), ?_⟩
      funext s
      rw [PP, PP, ← Multiset.prod_map_div, prod_product]
    exact hg τ hτ gA gZ _ _ hgA hgZ hgX h2
  have dB : ∀ τ, Tw T l τ → Differentiable ℂ (PP X μ (A τ) bb) := fun τ hτ =>
    diff_mprod _ _ fun p m => (habm τ hτ p m).2.1
  have nB : ∀ τ, Tw T l τ → PP X μ (A τ) bb ≠ 0 := fun τ hτ =>
    ne_mprod _ _ (fun p m => (habm τ hτ p m).2.1) fun p m => (habm τ hτ p m).2.2.2.1
  have evB : ∀ τ, Tw T l τ → ∀ᶠ s in codiscrete ℂ, PP X μ (A τ) bb (1 - s) ≠ 0 := fun τ hτ => by
    obtain ⟨z, hz⟩ := Function.ne_iff.1 (nB τ hτ)
    exact ev_refl (BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire (dB τ hτ) hz).ne
  obtain ⟨c₀, S₀', hc₀, -, -, harch₀⟩ := hL τ₀ ⟨z₀, h₀⟩
  set K₀ : ℂ := ((∏ v ∈ S₀', c₀ v)⁻¹) ^ rank X with hK₀
  have hK0 : K₀ ≠ 0 := pow_ne_zero _ (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => hc₀ v))
  refine Ai.isNiceConverseDatum_of_functionalEquationOffDiscrete T l φ 2 (PP X μ (A τ₀) aa) (PP X μ (A τ₀) bb)
    (fun s => K₀⁻¹ * (∏ w ∈ T.S, (C w * (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * (1 - s))))) * TypeReferenceConstant T F z₀) (kap T F)
    (dB τ₀ ⟨z₀, h₀⟩) (nB τ₀ ⟨z₀, h₀⟩) fun τ z hz => ?_
  have hτ : Tw T l τ := ⟨z, hz⟩
  obtain ⟨c, S'', hc0, hc1, hcg, harch⟩ := hL τ hτ
  set Q : ℂ → ℂ := fun u => ∏ w ∈ T.S, (C w * (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * (u + twistUnramifiedExponent T z₀ z w)))) with hQdef
  have hS : MeromorphicEq (fun u => ∏ w ∈ T.S, multisetGammaFactor ((isobaricSupport X w).map (tw (lch μ w))) (isobaricSupport (A τ) w) (ψv w) u)
      fun u => (∏ w ∈ T.S, c w) ^ rank X * Q u := by
    refine (MeromorphicEq.mprod T.S.val fun w hw => (hCF w hw).2 (A τ) (cfT τ) (twistUnramifiedExponent T z₀ z w) (c w)
      ((hb w hw).2.2 τ z hz) (hcg w) (hst w hw τ hτ).1).trans (MeromorphicEq.of_eq fun u => ?_)
    show ∏ w ∈ T.S, (c w ^ rank X * (C w * (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * (u + twistUnramifiedExponent T z₀ z w))))) = _
    rw [Finset.prod_mul_distrib, Finset.prod_pow]
  obtain ⟨E, dE, pE, hfe⟩ := clebschGordan_datum_gamma_identity I hcb hLl hX hsX hF hEx hμ hst φ hφ hτ c S'' hc0 hc1 hcg Q hS aa bb (habm τ hτ)
  refine ⟨E, dE, pE, fun P Pd ε hLE => ?_⟩
  obtain ⟨D, Ep, cD, cEp, hpt, hid⟩ := hfe P Pd ε hLE
  refine ⟨D, Ep, cD, cEp, hpt, ?_⟩
  filter_upwards [hid, ev_refl harch, ev_refl harch₀, evB τ hτ, evB τ₀ ⟨z₀, h₀⟩] with s h1 h2 h3 h4 h5 hs
  specialize h1 hs
  have h1' : E (1 - s) * PP X μ (A τ) bb (1 - s) =
      PP X μ (A τ) aa (1 - s) * ((∏ v ∈ S'', c v) ^ rank X * Q (1 - s)) * Ep s * D s := h1
  have hQ : Q (1 - s) = (∏ w ∈ T.S, (C w * (SymplecticTransfer.qv w : ℂ) ^ (-((F w : ℂ) * (1 - s))))) *
      (TypeReferenceConstant T F z₀ * ∏ w ∈ T.S1, (SymplecticTransfer.qv w : ℂ) ^ (-((kap T F w : ℂ) * z w))) := by
    rw [← prod_residueCard_cpow_eq_typeReferenceConstant_mul T F z₀ z hq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [mul_assoc, ← Complex.cpow_add _ _ (residue_card_cast_ne_zero w)]; congr 2; ring
  have hPc : (∏ v ∈ S'', c v) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hc0 v
  have ea : PP X μ (A τ) aa (1 - s) = ((∏ v ∈ S'', c v)⁻¹) ^ rank X * g (1 - s) * PP X μ (A τ) bb (1 - s) := by
    rw [← h2]; field_simp
  have ea0 : PP X μ (A τ₀) aa (1 - s) = K₀ * g (1 - s) * PP X μ (A τ₀) bb (1 - s) := by
    rw [← h3]; field_simp
  have hKc : ((∏ v ∈ S'', c v)⁻¹) ^ rank X * (∏ v ∈ S'', c v) ^ rank X = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hPc)]
  have eE : E (1 - s) = g (1 - s) * Q (1 - s) * Ep s * D s := by
    apply mul_right_cancel₀ h4
    rw [h1', ea]
    calc ((∏ v ∈ S'', c v)⁻¹) ^ rank X * g (1 - s) * PP X μ (A τ) bb (1 - s) * ((∏ v ∈ S'', c v) ^ rank X * Q (1 - s)) *
          Ep s * D s = (((∏ v ∈ S'', c v)⁻¹) ^ rank X * (∏ v ∈ S'', c v) ^ rank X) *
          (g (1 - s) * Q (1 - s) * Ep s * D s) * PP X μ (A τ) bb (1 - s) := by ring
      _ = _ := by rw [hKc, one_mul]
  rw [eE, ea0, hQ]
  field_simp
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
section loc
variable {x : Pt} {M N : Multiset (Cl x × ℕ)}
theorem map_twist_bind_string (χ : Chr x) (M : Multiset (Cl x × ℕ)) :
    (M.map fun r => (tw χ r.1, r.2)).bind str = (M.bind str).map (tw χ) := by
  rw [Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun r _ => str_tw χ r
theorem smallPair_of_small_clebschGordan (h : ∀ p ∈ M, dm p.1 = 1) (hs : Sm (cgM M N)) : SmT M N := by
  intro p hp q hq χ' kχ e
  obtain ⟨η, kη, eη⟩ := exists_charClass_of_dim_eq_one (h p hp)
  have m : (tw (cc p.1) q.1, p.2 + q.2 - 2 * 0) ∈ cgM M N := mem_cgM.2 ⟨p, hp, q, hq, 0, Nat.zero_le _, rfl⟩
  obtain ⟨-, t, ht, ht'⟩ := hs _ m
  have e1 : q.1 = ch (χ'⁻¹ * η)⁻¹ := by
    rw [← classDual_character, ← twist_charClass, eη, e, mirrorClass_mirrorClass]
  have e2 : tw (cc p.1) q.1 = ch χ' := by
    rw [e1, ← eη, centralChar_charClass kη, twist_charClass]
    congr 1
    ext u
    simp [mul_comm]
  rw [e2] at ht
  exact ⟨t, ht, ht'⟩
end loc
variable {k : Fld} [NumberField k]
theorem sm_segI_of_unitary (I : In) {B : Isob k} (u : Unit B) (v : AutomorphicTensorProduct.Pl k) : Sm (isobaricSegments B v) := fun p m => by
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨M, hM, hs⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_inputs I k π v (u π hπ)
  rw [hM.uniq (isUnlinkedSegmentProduct_sg_clv I π v)] at m
  exact hs p m
theorem cgM_bind_str_eq_tenL_bind_supp (I : In) (hb : Comb) {X Z : Isob k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport X v)) :
    (cgM (isobaricSegments X v) (isobaricSegments Z v)).bind str = (localTensorMultiset X Z v).bind supp := by
  rw [tenL_bind_supp I, (hb _ _ _ (cuspidalMultisegment_isobaricSegments I X v) (cuspidalMultisegment_isobaricSegments I Z v)).1 (isobaricSegments_dim_eq_one I h), isobaricSegments_bind_string I, isobaricSegments_bind_string I]
theorem isClebschGordanTensor_of_datum (I : In) (hb : Comb) {S : Finset (AutomorphicTensorProduct.Pl k)} {X Z : Isob k}
    {μ : Hecke k} (hμ : Fin0 μ) (hX : Unit X) (hZ : Unit Z) (hsX : ∀ v ∉ S, PS (isobaricSupport X v)) (φ : CD S (rank X * rank Z))
    (hφ : φ.D = TwistedClebschGordanDatum X Z μ) {B' : Isob k} (hc : φ.Concl B') (hr : rank B' = rank X * rank Z) :
    IsClebschGordanTensor S X Z (twI (μ.pow (-1)) B') := by
  have main : ∀ v ∉ S, isobaricSupport (twI (μ.pow (-1)) B') v = (cgM (isobaricSegments X v) (isobaricSegments Z v)).bind str ∧
      (Unit (twI (μ.pow (-1)) B') → isobaricSegments (twI (μ.pow (-1)) B') v = cgM (isobaricSegments X v) (isobaricSegments Z v) ∧ IsSmallPairAt X Z v) := by
    intro v hv
    obtain ⟨e1, -, e3⟩ := hc v hv
    have G := standardAddChar_good v
    have kχ := TensorLocalData.continuous_localHeckeChar μ v
    have el : lch (μ.pow (-1)) v = (lch μ v)⁻¹ := (localCharacter_zpow μ (-1) v).trans (zpow_neg_one (lch μ v))
    have hps := isobaricSegments_dim_eq_one I (hsX v hv)
    have cC := cuspidalMultisegment_cgM (cuspidalMultisegment_isobaricSegments I X v) (cuspidalMultisegment_isobaricSegments I Z v)
    have eC : cgM (isobaricSegments (twI μ X) v) (isobaricSegments Z v) = (cgM (isobaricSegments X v) (isobaricSegments Z v)).map fun r => (tw (lch μ v) r.1, r.2) := by
      rw [isobaricSegments_twist I, cg_tw kχ hps]
    have cC' := cuspidalMultisegment_cgM (cuspidalMultisegment_isobaricSegments I (twI μ X) v) (cuspidalMultisegment_isobaricSegments I Z v)
    rw [hφ] at e1 e3
    have s1 : isobaricSupport (twI (μ.pow (-1)) B') v = (cgM (isobaricSegments X v) (isobaricSegments Z v)).bind str := by
      rw [isobaricSupport_twist I, e1, TwistedClebschGordanDatum, Multiset.bind_map, Multiset.bind_congr fun r m => supp_qs_eq_str (cC' r m), eC, map_twist_bind_string, el,
        Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id ((cgM (isobaricSegments X v) (isobaricSegments Z v)).bind str)]
      exact Multiset.map_congr rfl fun a _ => tw_inv _ _
    refine ⟨s1, fun u => ?_⟩
    have u' : Unit B' := by rw [← isobaric_twist_twist_inv μ B']; exact unit_tw I hμ u
    have i0 := (irrM_map_qs_iff_unlinked G cC').1 (e3 u')
    have uC : IsUnlinked (cgM (isobaricSegments X v) (isobaricSegments Z v)) := by
      have i1 := (irrM_map_qs_iff_unlinked G cC').2 i0
      have i2 := irreducible_multiset_twist G (cC'.gn G) i1 (χ := (lch μ v)⁻¹) kχ.inv
      rw [eC, Multiset.map_map, Multiset.map_map] at i2
      have e4 : (cgM (isobaricSegments X v) (isobaricSegments Z v)).map ((tw (lch μ v)⁻¹ ∘ qs) ∘ fun r => (tw (lch μ v) r.1, r.2)) =
          (cgM (isobaricSegments X v) (isobaricSegments Z v)).map qs := Multiset.map_congr rfl fun r m => by
        simp only [Function.comp_apply]
        rw [segmentClass_twist kχ (cC r m), tw_inv]
      rw [e4] at i2
      exact (irrM_map_qs_iff_unlinked G cC).1 i2
    have sB := sm_segI_of_unitary I u v
    have eB : isobaricSegments (twI (μ.pow (-1)) B') v = cgM (isobaricSegments X v) (isobaricSegments Z v) :=
      unlinked_multisegment_ext G sB.cu sB.unl cC uC ((isobaricSegments_bind_string I _ v).trans s1)
    exact ⟨eB, smallPair_of_small_clebschGordan hps (eB ▸ sB)⟩
  refine ⟨by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.rank_isobaricTwist, hr], ?_, main⟩
  filter_upwards [sph_ev' I X, sph_ev' I Z, sph_ev' I (twI (μ.pow (-1)) B'), S.finite_toSet.compl_mem_cofinite]
    with v a b c d
  exact satake_eq_tens_of_support_eq I a b c ((main v d).1.trans (cgM_bind_str_eq_tenL_bind_supp I hb (hsX v d)))
end CMBaseChange
end
end
