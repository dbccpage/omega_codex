import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.Restriction
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmoothPeriodConvolution
open ArtinGaloisProofs.HeckeCharacterRestriction

section gen
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem infMap_norm (u : InfinitePlace K) (x : (u.comap (algebraMap F K)).Completion) :
    ‖infMap (F := F) u x‖ = ‖x‖ :=
  congrFun ((infDense _).equalizer ((infMap_cont u).norm) continuous_norm (funext fun y => by
    simp only [Function.comp_apply, infMap_alg]
    show ‖algebraMap K u.Completion (algebraMap F K y)‖ = ‖algebraMap F (u.comap (algebraMap F K)).Completion y‖
    rw [show ‖algebraMap K u.Completion (algebraMap F K y)‖ = u (algebraMap F K y) from
      InfinitePlace.Completion.norm_coe u _]
    exact (InfinitePlace.Completion.norm_coe (u.comap (algebraMap F K)) _).symm)) x

theorem infAd_iso : Isometry (fun x : ((v : InfinitePlace F) → v.Completion) =>
    ((fun u => infMap (F := F) u (x (u.comap (algebraMap F K)))) : (u : InfinitePlace K) → u.Completion)) := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [dist_eq_norm, dist_eq_norm]
  obtain ⟨x, rfl⟩ : ∃ x, a = x + b := ⟨a - b, (sub_add_cancel a b).symm⟩
  simp only [add_sub_cancel_right]
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => ?_
    simp only [Pi.sub_apply, Pi.add_apply, map_add, add_sub_cancel_right]
    rw [infMap_norm]
    exact norm_le_pi_norm x _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun v => ?_
    obtain ⟨u, rfl⟩ := InfinitePlace.comap_surjective (K := K) (k := F) v
    rw [← infMap_norm u (x (u.comap (algebraMap F K)))]
    refine le_of_eq_of_le ?_ (norm_le_pi_norm _ u)
    simp only [Pi.sub_apply, Pi.add_apply, map_add, add_sub_cancel_right]

theorem infAd_emb : IsClosedEmbedding (infAd (F := F) (K := K)) := by
  have h := (infAd_iso (F := F) (K := K)).isClosedEmbedding
  exact h

theorem ex_over (v : HeightOneSpectrum (𝓞 F)) : ∃ u : HeightOneSpectrum (𝓞 K), u.under (𝓞 F) = v := by
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) v.asIdeal
  exact ⟨⟨P, hP.isPrime, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, HeightOneSpectrum.ext hl.over.symm⟩

theorem finMap_lt (u : HeightOneSpectrum (𝓞 K)) {a : (u.under (𝓞 F)).adicCompletion F} (h : ‖a‖ < 1) :
    ‖finMap (F := F) u a‖ < 1 := by
  have t : Tendsto (fun n : ℕ => ‖finMap (F := F) u a‖ ^ n) atTop (𝓝 0) := by
    have := (((finMap_cont (F := F) u).tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)).norm
    simpa [Function.comp_def] using this
  simpa using tendsto_pow_atTop_nhds_zero_iff.1 t

theorem finAd_inj : Function.Injective (finAd (F := F) (K := K)) := fun a b h => by
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  obtain ⟨u, rfl⟩ := ex_over (K := K) v
  exact (finMap (F := F) u).injective (congrArg (fun y : FiniteAdeleRing (𝓞 K) K => y u) h)

theorem mem_ohat_of_finAd {a : FiniteAdeleRing (𝓞 F) F} (h : finAd (K := K) a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K) : a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  refine AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => ?_
  obtain ⟨u, rfl⟩ := ex_over (K := K) v
  have h1 : ‖finMap (F := F) u (a (u.under (𝓞 F)))‖ ≤ 1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 h u
  by_contra hc
  have hgt : 1 < ‖a (u.under (𝓞 F))‖ := not_le.1 hc
  have h0 : a (u.under (𝓞 F)) ≠ 0 := fun e => by simp [e] at hgt; linarith
  have := finMap_lt u (a := (a (u.under (𝓞 F)))⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt)
  rw [map_inv₀, norm_inv] at this
  have hp : 0 < ‖finMap (F := F) u (a (u.under (𝓞 F)))‖ := norm_pos_iff.2 ((map_ne_zero _).2 h0)
  have := mul_lt_mul_of_pos_left this hp
  rw [mul_inv_cancel₀ hp.ne', mul_one] at this
  linarith

theorem finAd_closed : IsClosed (range (finAd (F := F) (K := K))) := by
  set R : AddSubgroup (FiniteAdeleRing (𝓞 K) K) := (finAd (F := F) (K := K)).toAddMonoidHom.range
  show IsClosed (R : Set (FiniteAdeleRing (𝓞 K) K))
  have e : (R : Set (FiniteAdeleRing (𝓞 K) K)) ∩ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K =
      finAd '' ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) ∩ finAd ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (FiniteAdeleRing (𝓞 K) K))) := by
    ext y
    constructor
    · rintro ⟨⟨a, rfl⟩, hy⟩; exact ⟨a, ⟨mem_ohat_of_finAd hy, hy⟩, rfl⟩
    · rintro ⟨a, ⟨-, ha⟩, rfl⟩; exact ⟨⟨a, rfl⟩, ha⟩
  have hK : IsClosed (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (FiniteAdeleRing (𝓞 K) K)) := AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.isClosed
  have hc : IsClosed ((R : Set (FiniteAdeleRing (𝓞 K) K)) ∩ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K) :=
    e ▸ ((AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.inter_right (hK.preimage finAd_cont)).image finAd_cont).isClosed
  refine isClosed_of_closure_subset fun x hx => ?_
  have ho : (fun y => y - x) ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (FiniteAdeleRing (𝓞 K) K)) ∈ 𝓝 x :=
    (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_id.sub continuous_const)).mem_nhds (by simp [zero_mem])
  obtain ⟨r, hr, hrR⟩ := mem_closure_iff_nhds.1 hx _ ho
  have hd : x - r ∈ closure ((R : Set (FiniteAdeleRing (𝓞 K) K)) ∩ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K) := by
    rw [mem_closure_iff_nhds]
    intro V hV
    have hO : x - r ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K := neg_sub r x ▸ neg_mem hr
    obtain ⟨s, hs, hsR⟩ := mem_closure_iff_nhds.1 hx _
      ((continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds
        (t := V ∩ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (FiniteAdeleRing (𝓞 K) K))) (inter_mem hV (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.mem_nhds hO)))
    exact ⟨s - r, hs.1, R.sub_mem hsR hrR, hs.2⟩
  rw [hc.closure_eq] at hd
  exact sub_add_cancel x r ▸ R.add_mem hd.1 hrR

theorem adMap_inj : Function.Injective (adMap (F := F) (K := K)) := fun _ _ h =>
  Prod.ext (infAd_emb.injective (congrArg Prod.fst h)) (finAd_inj (congrArg Prod.snd h))

end gen

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)

abbrev TotallyRealSubfield₂ (k : DworkFamily.St.Fld) [NumberField k] := maximalRealSubfield k

include hc in
theorem tau_infAd (x : InfiniteAdeleRing (TotallyRealSubfield₂ k)) : ArtinGaloisProofs.a12_conj.tau c (infAd x) = infAd x :=
  congrFun ((InfiniteAdeleRing.denseRange_algebraMap (TotallyRealSubfield₂ k)).equalizer
    ((ArtinGaloisProofs.a12_conj.tau_cont c hc).comp infAd_cont) infAd_cont (funext fun y => by
    simp only [Function.comp_apply]
    rw [show infAd (algebraMap (TotallyRealSubfield₂ k) (InfiniteAdeleRing (TotallyRealSubfield₂ k)) y) = algebraMap k _ (y : k) from
      congrArg Prod.fst (adMap_alg (F := TotallyRealSubfield₂ k) (K := k) y), ArtinGaloisProofs.a12_conj.tau_alg c hc,
      (IsCMField.complexConj_eq_self_iff k _).2 y.2])) x

include hc in
theorem sig_finAd (x : FiniteAdeleRing (𝓞 (TotallyRealSubfield₂ k)) (TotallyRealSubfield₂ k)) : ArtinGaloisProofs.a12_conj.sig c (finAd x) = finAd x :=
  congrFun ((AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := TotallyRealSubfield₂ k)).equalizer
    ((ArtinGaloisProofs.a12_conj.sig_cont c hc).comp finAd_cont) finAd_cont (funext fun y => by
    simp only [Function.comp_apply]
    rw [show finAd (algebraMap (TotallyRealSubfield₂ k) (FiniteAdeleRing (𝓞 (TotallyRealSubfield₂ k)) (TotallyRealSubfield₂ k)) y) = algebraMap k _ (y : k) from
      congrArg Prod.snd (adMap_alg (F := TotallyRealSubfield₂ k) (K := k) y), ArtinGaloisProofs.a12_conj.sig_alg c hc,
      (IsCMField.complexConj_eq_self_iff k _).2 y.2])) x

include hc in
theorem c_adMap (x : RamanujanSelberg.Ad (TotallyRealSubfield₂ k)) : c (adMap x) = adMap x := by
  rw [ArtinGaloisProofs.a12_conj.c_eq c hc]
  show ArtinGaloisProofs.a12_conj.inI (ArtinGaloisProofs.a12_conj.tau c (infAd x.1)) + ArtinGaloisProofs.a12_conj.inF (ArtinGaloisProofs.a12_conj.sig c (finAd x.2)) = _
  rw [tau_infAd c hc, sig_finAd c hc]
  exact (ArtinGaloisProofs.a12_conj.split_eq (adMap x)).symm

include hc in
theorem fix_range {z : RamanujanSelberg.Ad k} (hz : c z = z) : z ∈ range (adMap (F := TotallyRealSubfield₂ k)) := by
  have hsum : ∀ y : k, y + IsCMField.complexConj k y ∈ (TotallyRealSubfield₂ k) := fun y =>
    (IsCMField.complexConj_eq_self_iff k _).1 (by rw [map_add, IsCMField.complexConj_apply_apply, add_comm])
  have h1 : ∀ x : InfiniteAdeleRing k, x + ArtinGaloisProofs.a12_conj.tau c x ∈ range (infAd (F := TotallyRealSubfield₂ k) (K := k)) :=
    fun x => (InfiniteAdeleRing.denseRange_algebraMap k).induction_on x
      ((infAd_emb.isClosed_range).preimage (continuous_id.add (ArtinGaloisProofs.a12_conj.tau_cont c hc)))
      fun y => ⟨algebraMap (TotallyRealSubfield₂ k) _ ⟨_, hsum y⟩, by
        rw [ArtinGaloisProofs.a12_conj.tau_alg c hc, ← map_add]
        exact congrArg Prod.fst (adMap_alg (F := TotallyRealSubfield₂ k) (K := k) _)⟩
  have h2 : ∀ x : FiniteAdeleRing (𝓞 k) k, x + ArtinGaloisProofs.a12_conj.sig c x ∈ range (finAd (F := TotallyRealSubfield₂ k) (K := k)) :=
    fun x => (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := k)).induction_on x
      (finAd_closed.preimage (continuous_id.add (ArtinGaloisProofs.a12_conj.sig_cont c hc)))
      fun y => ⟨algebraMap (TotallyRealSubfield₂ k) _ ⟨_, hsum y⟩, by
        rw [ArtinGaloisProofs.a12_conj.sig_alg c hc, ← map_add]
        exact congrArg Prod.snd (adMap_alg (F := TotallyRealSubfield₂ k) (K := k) _)⟩
  obtain ⟨a, ha⟩ := h1 z.1
  obtain ⟨b, hb⟩ := h2 z.2
  have e : adMap (F := TotallyRealSubfield₂ k) (K := k) (a, b) = z + z := by
    have hz' : c z = z := hz
    rw [ArtinGaloisProofs.a12_conj.c_eq c hc] at hz'
    have t1 : ArtinGaloisProofs.a12_conj.tau c z.1 + 0 = z.1 := congrArg Prod.fst hz'
    have t2 : 0 + ArtinGaloisProofs.a12_conj.sig c z.2 = z.2 := congrArg Prod.snd hz'
    rw [add_zero] at t1
    rw [zero_add] at t2
    refine Prod.ext ?_ ?_
    · show infAd a = z.1 + z.1
      rw [ha, t1]
    · show finAd b = z.2 + z.2
      rw [hb, t2]
  obtain ⟨q, hq⟩ : ∃ q : RamanujanSelberg.Ad (TotallyRealSubfield₂ k), adMap (K := k) q = z + z := ⟨_, e⟩
  refine ⟨algebraMap (TotallyRealSubfield₂ k) (RamanujanSelberg.Ad (TotallyRealSubfield₂ k)) 2⁻¹ * q, ?_⟩
  rw [map_mul, hq, adMap_alg, map_inv₀, map_ofNat, ← two_mul, ← mul_assoc, ← map_ofNat (algebraMap k (RamanujanSelberg.Ad k)) 2,
    ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul]

end ArtinGaloisProofs.SmoothPeriodConvolution
