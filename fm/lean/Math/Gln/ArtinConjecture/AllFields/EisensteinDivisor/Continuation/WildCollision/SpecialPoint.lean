import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.HigherMoments
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.LiftingLinks
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Sheet.SpecialPoint
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}
  (P : Th.ComplexesTheorems) (σ : Spot Th S j)

abbrev meas : Iwasawa σ.B S.LevelClassGroup := σ.θ.L (σ.δ.pull (head S (j + 1 + 1) _))
include P

theorem der_der (a : S.U₀) {f : F.G → ZMod p} (hf : f ∈ Submonoid.closure (S.homs (ZMod p) : Set (F.G → ZMod p))) :
    (p : σ.Λ) ∣ σ.eis.der a (σ.π (S.der (meas σ) f)) - σ.π (S.der (meas σ) (S.kummerClass a * f)) := by
  have := ((Sh.spot_near σ).map_finite (.of_surjective σ.π σ.onto)).pComplete
  obtain ⟨R, _, _, _, q, _, su, k⟩ := AdicCompletionLimits.exists_quot ((Ideal.span_singleton_le_iff_mem _).2 (PComplete.mem_maximalIdeal p σ.Λ))
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((map_natCast q p).symm.trans (k.ge (Ideal.mem_span_singleton_self _)))
  obtain ⟨c, hc⟩ := Sh.exists_hom (P.hypU σ.large) a
  rw [← Ideal.mem_span_singleton, ← k, RingHom.sub_mem_ker_iff, hc]
  exact HigherMoments.der_L (Sh.spot_tw σ q hc) (P.hypU σ.large) (by omega) (Sh.spot_near σ)
    ((Sh.spot_near σ).map_finite (.of_surjective (q.comp σ.π) (su.comp σ.onto))) σ.θ hf

theorem jet_meas {v : S.primes} (zeta : ∀ i < j.castSucc, S.zeta ∉ S.ratios σ.δ.centre i j.succ)
    (h : IsJet v fun f => Ideal.Quotient.mk (S.ratios σ.δ.centre j.castSucc j.succ) (S.zetaDifferential f)) :
    IsJet v fun f => residue σ.Λ (σ.π (S.der (meas σ) f)) := by
  have l : j.1 + 1 + 1 ≤ n + 2 := by omega
  refine HigherMoments.jet_L (P.hypU σ.large) (x := σ.δ.pull (head S (j + 1 + 1) _)) σ.katz (by rw [Sh.head_trunc]; exact Sh.spot_near σ)
    (by rw [Sh.head_trunc]) (Fin.last _) (fun i ne => ?_) ((residue σ.Λ).comp σ.π) (ker_eq_maximalIdeal _ (residue_surjective.comp σ.onto)) h
    (Sh.ratios_head σ.δ l _ _)
  rw [Sh.ratios_head _ l]
  exact zeta _ (Fin.val_lt_last ne)

theorem exists_gamma (e : σ.Seed) {a₀ : S.U₀} (h : IsUnit (e.ψ (σ.eis.dL a₀))) {a : S.H} (ha : a ∈ S.U) :
    ∃ γ, e.φ (σ.u j.succ a) - e.φ (σ.u j.succ a₀) * γ ∈ σ.subsequentParameterIdeal.map e.φ ∧
      (p : e.D) ∣ e.ρ γ * e.ψ (σ.eis.dL a₀) - e.ψ (σ.π (S.der (meas σ) (S.kummerClass a))) := by
  have l : j.1 + 1 + 1 ≤ n + 2 := by omega
  have := isSheet_noetherian P σ.large e.sheet
  have le : σ.subsequentParameterIdeal.map e.φ ≤ RingHom.ker e.ρ := (Ideal.map_mono le_sup_right).trans e.ker.ge
  obtain ⟨R, _, _, q, _, su, k⟩ := Sheet.LevelChange₄.exists_quot (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le)
  obtain ⟨r, hr⟩ := Sheet.LevelChange₄.exists_factor su (k.trans_le le)
  have o := P.on_map σ.large e.sheet.on (e.sheet.on.near.map_finite (.of_surjective q su))
  have nr := Sh.near_head o.near l
  have s := Sh.sheet_head_le P σ.large o.near o.eq_bot.le (k := j + 1) (by omega) fun i hi => by
    rw [Sheet.map_pt, Sheet.map_pt, le_bot_iff, Ideal.map_eq_bot_iff_le_ker, k]
    exact Ideal.map_mono (Ideal.map_mono (le_iSup₂ (f := fun i (_ : i > j.succ) => S.GlobalCharacterIdeal O i) i hi))
  obtain ⟨γ, h1, h2⟩ := P.exists_gamma σ.large (a := a₀) ⟨nr, le_bot_iff.1 s⟩ σ.katz
    (by rw [Sh.head_trunc, Pt.map_map, Pt.map_pull]; exact Pt.centre_map_le ..)
    ((Sh.isT_head l).2 (by rw [Pt.centre_map _ q]; exact (e.isUnit_iff P a₀).1 h)) ha
  obtain ⟨γ, rfl⟩ := su γ
  have u (a) : ((σ.δ.map e.φ).map q).pull (head S (j + 1 + 1) _) (S.u O _ a) = q (e.φ (σ.u j.succ a)) := by
    rw [Sheet.apply_u, Pt.chr_pull, Sh.head_emb l, Spot.u, map_sub, map_sub, map_one, map_one]; rfl
  have d {a} (ha : a ∈ S.U) : S.der (σ.θ.L (((σ.δ.map e.φ).map q).pull (head S (j + 1 + 1) _))) (S.kummerClass a) = q (e.φ (S.der (meas σ) (S.kummerClass a))) := by
    have := nr.pComplete
    have := (Sh.spot_near σ).pComplete
    rw [Pt.map_map, Sh.L_head σ.θ (g := q.comp e.φ) (Sh.spot_near σ) (Sh.near_head o.near (by omega)) le_rfl]
    exact (Fld.Lev.map_int _ (Fld.Lev.isFn_val (BaseChange₃.isKummer_kummerClass_of_hypU (P.hypU σ.large) ha).1) _).symm
  rw [u, u] at h1
  rw [u, d ha, d a₀.2.1] at h2
  obtain ⟨x, y, h2⟩ := Ideal.mem_span_pair.1 h2
  have z : e.ρ (e.φ (σ.u j.succ a₀)) = 0 := e.ker.ge (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Sheet.map_globalCharacterIdeal_le_iff.1 le_rfl _ a₀.2.1)))
  have rq (x) : r (q x) = e.ρ x := RingHom.congr_fun hr x
  refine ⟨γ, by rwa [← k, RingHom.sub_mem_ker_iff, map_mul], ?_⟩
  obtain ⟨w, hw⟩ := map_dvd e.ψ (σ.p_dvd_dL_sub_der_kummerClass P a₀)
  replace h2 := congrArg r h2
  simp only [r.map_add, r.map_sub, r.map_mul, map_natCast, rq, z] at h2
  rw [e.comm, e.comm] at h2
  rw [map_natCast, map_sub] at hw
  exact ⟨r x + e.ρ γ * w, by linear_combination e.ρ γ * hw - h2⟩

theorem HigherMoments.section_head {C : Type} [CommRing C] [IsLocalRing C] {c : σ.B →+* C} (su : Function.Surjective c) (k : RingHom.ker c = lowIdeal Th j σ.δ) :
    ∃ ς : σ.Λ →+* C, (∀ x y, ς x = c y → σ.π y = x) ∧
      (σ.δ.map (ς.comp σ.π)).pull (head S (j + 1 + 1) _) = (σ.δ.map c).pull (head S (j + 1 + 1) _) := by
  have cC := Sheet.complete_of_surjective (I := maximalIdeal σ.B) inferInstance su
  rw [map_maximalIdeal_of_surjective c su] at cC
  have := isNoetherianRing_of_surjective _ _ c su
  have : IsCNL C := {}
  have nr := (Sh.spot_near σ).map_finite (.of_surjective _ su)
  have := nr.pComplete
  have := ((Sh.spot_near σ).map_finite (.of_surjective _ σ.onto)).pComplete
  have := IsLocalHom.of_surjective _ σ.onto
  have hp := PComplete.mem_maximalIdeal p σ.Λ
  have := Sheet.IsCoord.charP_residue hp
  obtain ⟨q, hq⟩ := Sheet.LevelChange₄.exists_factor su (k.trans_le (le_sup_left.trans σ.ker.ge))
  have sq : Function.Surjective q := .of_comp (g := c) (by rw [← RingHom.coe_comp, hq]; exact σ.onto)
  have eq : (σ.δ.map c).map q = σ.δ.map σ.π := by rw [Pt.map_map, hq]
  have m {I : Ideal (S.𝔸 O (n + 2))} {s : σ.B →+* C} : I.map (σ.δ.map s) = ⊥ ↔ I.map σ.δ ≤ RingHom.ker s := by
    rw [Sheet.map_pt, Ideal.map_eq_bot_iff_le_ker]
  replace k := k.ge
  simp only [lowIdeal, Ideal.map_sup, Ideal.map_iSup, sup_le_iff, iSup_le_iff] at k
  obtain ⟨z, zq, hd, ht, hI, hz⟩ := HigherMoments.lift_links (j := j) sq (P.hypU σ.large) (σ.δ.map c) (m.2 k.2.1) (by rw [eq, Pt.centre_map]; exact σ.sp1)
    (by rw [eq]; exact (Sh.low_le.1 σ.ker.ge).2.2.2)
  rw [eq] at zq
  have sr : Function.Surjective ((residue σ.Λ).comp q) := residue_surjective.comp sq
  have : IsAdicComplete (RingHom.ker ((residue σ.Λ).comp q)) C := by rwa [ker_eq_maximalIdeal _ sr]
  obtain ⟨s, ⟨(rfl : σ.δ.map s = z), hs⟩, -⟩ := σ.stalk.etale.lift _ sr (by simp) z ((residue σ.Λ).comp σ.π) (congrArg (residue σ.Λ).comp zq).symm
  have qs : q.comp s = σ.π := σ.stalk.etale.ext (maximalIdeal σ.Λ) (Ideal.le_radical hp) zq fun b => Ideal.Quotient.eq.1 (RingHom.congr_fun hs b)
  have hd' : (σ.δ.pull (head S (j + 1) _)).map s = (σ.δ.pull (head S (j + 1) _)).map c := by
    rw [← Pt.map_pull, ← Sh.head_trunc, hd, Sh.head_trunc]; rfl
  obtain ⟨ς, rfl⟩ := Sheet.LevelChange₄.exists_factor σ.onto (g := s) <| σ.ker.trans_le <| Sh.low_le.2 ⟨by
    rw [← Ideal.map_eq_bot_iff_le_ker, ← (P.atLevel σ.large j).sheet_map _ s (Sh.spot_near σ) (by rwa [hd']), hd',
      (P.atLevel σ.large j).sheet_map _ c (Sh.spot_near σ) nr, Ideal.map_eq_bot_iff_le_ker]
    exact k.1, m.1 ht, fun i hi => m.1 ((hI i).trans (m.2 (k.2.2 i hi))), hz⟩
  exact ⟨ς, σ.onto.forall.2 fun x y e => (RingHom.congr_fun hq y).symm.trans ((congrArg q e.symm).trans (RingHom.congr_fun qs x)), hd⟩

theorem exists_section : ∃ ς : σ.Λ →+* σ.B ⧸ lowIdeal Th j σ.δ, (∀ x y, ς x = Ideal.Quotient.mk _ y → σ.π y = x) ∧
    (∀ i ≤ j.succ, ∀ a, ς (σ.π (σ.u i a)) = Ideal.Quotient.mk _ (σ.u i a)) ∧
    ς σ.eis.L = Ideal.Quotient.mk _ (aug σ.B _ (meas σ)) ∧ ς σ.eis.L' = Ideal.Quotient.mk _ (S.int (meas σ) F.dε) := by
  have le : lowIdeal Th j σ.δ ≤ RingHom.ker σ.π := le_sup_left.trans σ.ker.ge
  have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le)
  have su := Ideal.Quotient.mk_surjective (I := lowIdeal Th j σ.δ)
  have := IsLocalRing.of_surjective' _ su
  have nr := (Sh.spot_near σ).map_finite (.of_surjective _ su)
  have := nr.pComplete
  have := (Sh.spot_near σ).pComplete
  obtain ⟨ς, h1, h2⟩ := HigherMoments.section_head P σ su Ideal.mk_ker
  have L : mapCoeff _ (ς.comp σ.π) (meas σ) = mapCoeff _ (Ideal.Quotient.mk _) (meas σ) := by
    rw [← Sh.L_head σ.θ (Sh.spot_near σ) (by rw [← Sh.head_trunc, h2, Sh.head_trunc]; exact nr) le_rfl, h2]
    exact Sh.L_head σ.θ (Sh.spot_near σ) nr le_rfl
  refine ⟨ς, h1, fun i hi a => ?_, ?_, ?_⟩
  · have := congrArg (fun x => (Pt.chr x (S.emb ⟨i, Nat.lt_succ_of_le hi⟩ a : S.Tor (j + 1 + 1))).1 - 1) h2
    simp only [Pt.chr_pull, Sh.head_emb (show j.1 + 1 + 1 ≤ n + 2 by omega)] at this
    simp only [Spot.u, RingHom.map_sub, RingHom.map_one]
    exact this
  · rw [σ.L_eq]; simpa only [aug_mapCoeff, RingHom.comp_apply] using congrArg (aug _ _) L
  · rw [σ.L'_eq, ← RingHom.comp_apply, Fld.Lev.map_int _ Fld.Lev.isFn_dε, Fld.Lev.map_int _ Fld.Lev.isFn_dε, L]

end ArtinAllFields.EisensteinContinuation₃.WildCollision
