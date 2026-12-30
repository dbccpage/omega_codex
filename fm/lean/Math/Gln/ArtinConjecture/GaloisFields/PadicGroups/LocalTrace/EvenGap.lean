import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.TraceConstant
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalTrace.Main
set_option autoImplicit false
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section
set_option linter.style.haveILetI false
namespace ArtinGaloisProofs.loctrinen
open ArtinGaloisProofs.loctrin
open LocalCorrespondence (lf)

theorem gap_even {n : ℕ} (hn : Odd n) (m : Fin n → ℤ) : ∃ k : ℤ, gap m / 2 = (k : ℂ) := by
  let G : ℤ := ∑ a, ∑ b, if a < b then m a - m b else 0
  have hG : gap m = (G : ℂ) := by simp [gap, G, apply_ite Int.cast]
  have h2 : ((G : ℤ) : ZMod 2) = 0 := by
    let y : Fin n → ZMod 2 := fun a => m a
    have hs : ((G : ℤ) : ZMod 2) = (∑ a, ∑ b, if a < b then y a else 0) + ∑ a, ∑ b, if a < b then y b else 0 := by
      simp [G, y, apply_ite Int.cast, ← Finset.sum_add_distrib, ite_add_ite, CharTwo.sub_eq_add]
    rw [hs, Finset.sum_comm (f := fun a b => if a < b then y b else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    have e : ∀ b, ((if a < b then y a else 0) + if b < a then y a else 0) = if b = a then 0 else y a := fun b => by
      rcases lt_trichotomy a b with h | rfl | h
      · simp [h, not_lt.2 h.le, h.ne']
      · simp
      · simp [h, not_lt.2 h.le, h.ne]
    rw [Finset.sum_congr rfl fun b _ => e b, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have hc : (Finset.univ.filter fun b : Fin n => ¬ b = a).card = n - 1 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    obtain ⟨k, rfl⟩ := hn
    rw [hc, nsmul_eq_mul, show 2 * k + 1 - 1 = 2 * k by omega, Nat.cast_mul]
    exact mul_eq_zero.2 (Or.inl (mul_eq_zero.2 (Or.inl (by decide))))
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd G 2).1 h2
  exact ⟨k, by rw [hG, hk]; push_cast; ring⟩

theorem residueCardPow_intCast (x : LocalCorrespondence.LF) (k : ℤ) : qp x (k : ℂ) = (x.q : ℂ) ^ k := by
  have hq : (1 : ℝ) < x.q := ArtinGaloisProofs.l4.q_gt x
  rw [qp, mul_comm, Complex.exp_int_mul, Complex.exp_log (by exact_mod_cast (by linarith : (x.q : ℝ) ≠ 0))]

end ArtinGaloisProofs.loctrinen

namespace ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.loctrin ArtinGaloisProofs.loctrinen

set_option maxHeartbeats 800000 in
theorem localTraceOfPrincipalSeries_holds : ArtinGalois.Fam.LocalTraceOfPrincipalSeries := by
  unfold LocalTraceOfPrincipalSeries LocTrInE
  intro hF B D c hOK w hwS hwp hov ar ε r hL θ Φ m hθ hΦ hm
  obtain ⟨M, hM, hU⟩ := exists_level w hov
  let x : LocalCorrespondence.LF := lf w
  let ϖ : x.Kˣ := ar x Φ
  have hu : RamanujanSelberg.Unif x.v ϖ := unif_a hL.1 hΦ
  have hps : ∀ (σ : LocalCorrespondence.Irr x D.N), σ.Generic → ∀ V (U : Fin D.N → LocalCorrespondence.WD x 1), LocalCorrespondence.WD.Iso (r _ D.N σ) V →
      LocalCorrespondence.WD.IsSum U 0 V → ∀ C : Fin D.N → (x.Kˣ →* ℂˣ), (∀ k, ArtinGalois.PrincipalSeriesJacquet.ChU ar (U k) (C k)) →
      ArtinGalois.PrincipalSeriesJacquet.Comp C 1 fun _ => σ := fun σ hσ V U hi hsum C hC => by
    obtain ⟨hN, hS⟩ := N_zero hi hsum
    exact hF ar ε r hL x D.N σ hσ hN C ⟨U, hS, hC⟩
  by_cases hgood : ∃ C0 : Fin D.N → (x.Kˣ →* ℂˣ), Triv C0 M ∧
      ∀ j u, LocalCorrespondence.LF.deg u = 0 → (C0 j (ar x u) : ℂ) = θ j u
  · obtain ⟨C0, hC0, hC0θ⟩ := hgood
    haveI := finite_Td (n := D.N) hu M hM
    haveI := finite_Ud (n := D.N) hu M hm
    haveI := Fintype.ofFinite (TorusClasses x D.N M hM)
    haveI := Fintype.ofFinite (UnipotentClasses x D.N M m)
    have hmem : ∀ g, B.iC.symm (cx ϖ C0 M m g) ∈ Oof B c.Ep := fun g => by
      by_cases he : ∃ d, InDoubleCosetSupport ϖ M m g d
      · obtain ⟨d, hd⟩ := he
        rw [coeff_eq_prod_inv_of_inDoubleCosetSupport hu hC0 hM hd, map_prod]
        refine Subring.prod_mem _ fun i _ => ?_
        obtain ⟨u, hu'⟩ := (hL.1 x).1 (d i)⁻¹
        have hdeg : LocalCorrespondence.LF.deg u = 0 := (ArtinGaloisProofs.f43.deg_zero hL.1 u).2 (by
          rw [hu', Units.val_inv_eq_inv_val, map_inv₀, hd.1 i, inv_one])
        rw [← map_inv, ← hu', hC0θ i u hdeg]
        exact hθ i u hdeg
      · rw [cx, dif_neg he, map_zero]; exact Subring.zero_mem _
    let h0 : GL (Fin D.N) (w.adicCompletion D.K) → c.O := fun g => ⟨B.iC.symm (cx ϖ C0 M m g), hmem g⟩
    have hne : ∀ g, h0 g ≠ 0 ↔ cx ϖ C0 M m g ≠ 0 := fun g => by
      rw [Ne, Ne, Subtype.ext_iff]
      show ¬ B.iC.symm (cx ϖ C0 M m g) = 0 ↔ _
      rw [map_eq_zero]
    let κ : ℂ := (Nat.card (TorusClasses x D.N M hM) : ℂ) * qp x (gap m / 2) / (Nat.card (FixedVectorBasisIndex x D.N M) : ℂ)
    refine ⟨h0, B.iC.symm κ, ⟨fun g u u' hu1 hu2 => Subtype.ext ?_, CosetRepresentativeSet hM ϖ m, fun g hg => ?_⟩, ?_, ?_, ?_⟩
    · show B.iC.symm (cx ϖ C0 M m (u * g * u')) = B.iC.symm (cx ϖ C0 M m g)
      rw [cx_biinvariant hu hC0 hM hm ((hU u).1 hu1) ((hU u').1 hu2)]
    · obtain ⟨y, ⟨hy, hy'⟩, -⟩ := existsUnique_mem_Rset_of_cx_ne_zero (hM := hM) hu ((hne g).1 hg)
      exact ⟨y, hy, 1, (hU 1).2 (one_mem _), y⁻¹ * g, (hU _).2 hy', by rw [one_mul, mul_inv_cancel_left]⟩
    · rw [Ne, map_eq_zero]
      haveI := finite_Om (x := x) (n := D.N) M hu
      haveI : Nonempty (FixedVectorBasisIndex x D.N M) := ⟨Quotient.mk (omS x D.N M) ⟨1, one_mem _⟩⟩
      exact div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Complex.exp_ne_zero _))
        (Nat.cast_ne_zero.2 Nat.card_pos.ne')
    · obtain ⟨k, hk⟩ := gap_even (⟨B.b, B.hp⟩ : Odd D.N) m
      show B.iC.symm ((Nat.card (TorusClasses x D.N M hM) : ℂ) * qp x (gap m / 2) / (Nat.card (FixedVectorBasisIndex x D.N M) : ℂ)) ∈ c.Ep
      rw [hk, residueCardPow_intCast, map_div₀, map_mul, map_zpow₀, map_natCast, map_natCast, map_natCast]
      exact div_mem (mul_mem (natCast_mem _ _) (zpow_mem (natCast_mem _ _) _)) (natCast_mem _ _)
    intro σ hσ V U hi hsum hUθ T hT
    obtain ⟨C, hC⟩ := exists_chars hL U
    have hA := hT (CosetRepresentativeSet hM ϖ m) (fun g hg => (hne g).2 (cx_ne_zero_of_mem_Rset hu hC0 hg)) (fun g hg => by
      obtain ⟨y, ⟨hy, hy'⟩, huniq⟩ := existsUnique_mem_Rset_of_cx_ne_zero (hM := hM) hu ((hne g).1 hg)
      exact ⟨y, ⟨hy, (hU _).2 hy'⟩, fun z hz => huniq z ⟨hz.1, (hU _).1 hz.2⟩⟩)
    have htr := local_trace hu hM hU hm hC0 (hps σ hσ V U hi hsum C hC) T (fun v => by
      rw [hA v]
      refine Finset.sum_congr rfl fun g _ => ?_
      show B.iC (B.iC.symm (cx ϖ C0 M m g)) • _ = _
      rw [RingEquiv.apply_symm_apply])
    rw [htr, map_mul, map_mul, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr ?_ fun s _ => ?_
    · refine Finset.filter_congr fun s _ => ⟨fun h j u hdeg => ?_, fun h i z hz => ?_⟩
      · rw [← hUθ (s j) u hdeg, hC (s j) u, h j _ ((ArtinGaloisProofs.f43.deg_zero hL.1 u).1 hdeg), hC0θ j u hdeg]
      · obtain ⟨u, rfl⟩ := (hL.1 x).1 z
        have hdeg := (ArtinGaloisProofs.f43.deg_zero hL.1 u).2 hz
        refine Units.ext ?_
        rw [← hC (s i) u, hUθ _ u hdeg, h i u hdeg, hC0θ i u hdeg]
    · rw [map_prod]
      exact Finset.prod_congr rfl fun j _ => by rw [map_zpow₀, hC (s j) Φ]
  · refine ⟨0, 1, ⟨fun g u u' _ _ => rfl, ∅, fun g hg => absurd rfl hg⟩, one_ne_zero, one_mem _, ?_⟩
    intro σ hσ V U hi hsum hUθ T hT
    obtain ⟨C, hC⟩ := exists_chars hL U
    have hnt : ¬ Triv C M := fun h => hgood ⟨C, h, fun j u hdeg => by rw [← hC j u, hUθ j u hdeg]⟩
    have hA : ∀ v, (T v : σ.V) = 0 := fun v => by
      rw [hT ∅ (by simp) (fun g hg => absurd rfl hg) v, Finset.sum_empty]
    have hT0 : T = 0 := LinearMap.ext fun v => Subtype.ext (hA v)
    obtain ⟨hd, -⟩ := fix_equiv hu hU (hps σ hσ V U hi hsum C hC) ∅ (fun _ => 0) T (fun v => by simpa using hA v)
    have hb := Wf_bot (x := x) hu hM hnt
    haveI : Subsingleton (PrincipalSeriesFixedVectors C M) := by rw [hb]; infer_instance
    rw [hT0, map_zero, map_zero, hd, Module.finrank_zero_of_subsingleton]
    rw [Nat.cast_zero, mul_zero, zero_mul]

end ArtinGalois.Fam
