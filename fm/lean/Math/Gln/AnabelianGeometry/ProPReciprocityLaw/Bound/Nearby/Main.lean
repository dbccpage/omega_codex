import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Reduction
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Specialize
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Nearby.Values
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.NearModulesEnv

set_option autoImplicit false

open Filter NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound

open TranscendenceDegreeOne.E MumfordTateTateForms.LG Nearby Approximate

theorem nearbyConjugatesAgree (hP : ExistsPresentation) (hW : SameImagesOfPresentation) :
    NearbyConjugatesAgree := by
  intro n
  obtain ⟨a, ha, hP⟩ := exists_presentation_val hP n
  refine ⟨a, ?_⟩
  rintro K₀ g Φ K _ A l k δ Ax _ _ c p _ s io z x P C ⟨hz, -, ⟨hg, hx, -⟩, hι, hφ⟩ hw hU hnum
    ι κ F t t' D hF
  have : Fact l.Prime := ⟨c.std.1⟩
  have h : Std Φ K l := ⟨c.std.2.1, c.std.2.2.1, inferInstance⟩
  have hUU : (c.b.U : Filter ℕ) = P.filter := congrArg _ hU
  have hQ : ∀ᶠ j in P.filter, P.scale j ≤ c.Q₀ j ^ C := (hnum.filter_mono hUU.ge).mono fun j h =>
    (Nat.le_self_pow (by omega) _).trans (h.2.1.trans h.2.2)
  obtain ⟨_, _, _, -, hfre⟩ := s.fre.1.2.2
  refine hW A _ c.b K _ c.g.m c.g.hK p s.π.io s.π.r s.π.o s.π.w hw ι κ (fun i => cond i t' t) _
    (D + 1) (c.heightBound_admissible _) (tendsto_atTop_mono (fun j => le_max_right _ _)
      (tendsto_natCast_atTop_atTop.comp ((tendsto_pow_atTop four_ne_zero).comp
        ((tendsto_of_scale_le hQ).mono_left hUU.le)))) ?_
  filter_upwards [hF, hφ, hnum, hfre, s.π.ok, c.eventually_logScale_le₂, c.H₀_ge, c.bd_eq (c.Q₀ ^ 4),
    c.τ_top.eventually_ge_atTop 2, (P.norm_sub_le C).filter_mono hUU.le,
    (hP P D h hz hg hx hι hQ).filter_mono hUU.le]
  rintro j ⟨hικ, hκι, hsz, hD, ht, γ, hγ, ht'⟩ hφ ⟨hQs, hsr, hrQ₀⟩ ⟨-, -, -, hrQ, hτQ⟩
    ⟨-, hok, -, hdeg, -⟩ hlg hH₀ hb hτ hε hP
  obtain ⟨hfin, hr, -⟩ := s.π.o.fin j
  have hτ' : (2 : ℝ) ≤ c.τ j := by exact_mod_cast hτ
  have hH : 2 * (c.τ j : ℝ) ≤ c.b.H₀ j := by nlinarith only [hτ', hH₀]
  have hlog : Real.log (c.Q j) ≤ c.b.H₀ j := hlg.trans hH
  have hH0 : 0 ≤ c.b.H₀ j := zero_le_one.trans (c.b.ge j)
  have hxV (f : (c.X j).S) : Φ.val io z x (MumfordTateTateForms.LG.ext Φ f) ∈ PadicFieldIntegerSubring (s.π.o.k j) := hφ f ▸ hok f
  have hnear (f : (c.X j).S) : ∃ hf : Φ.val io z (P.point j) (MumfordTateTateForms.LG.ext Φ f) ∈ PadicFieldIntegerSubring (s.π.o.k j),
      s.π.o.π j ⟨_, hok f⟩ = s.π.o.π j ⟨_, hf⟩ := by
    have : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule (s.π.o.k j).toSubalgebra) := hfin
    obtain ⟨hf, e⟩ := Pw.residue_eq_of_norm_sub_le (hxV f)
      (val_point_mem h c.std.2.2.2.1 hz hg hx (k := (s.π.o.k j).toSubfield)
        (Subalgebra.toSubmodule (s.π.o.k j).toSubalgebra).closed_of_finiteDimensional
        (fun f => (mem_admissible_iff.1 (hxV f)).1) P j f)
      ((norm_val_sub_le h hz hg hx (near_point P hx j) inv_prime_pow_pos.le hε f).trans
        (inv_prime_pow_le (hrQ₀.trans
          (Nat.pow_le_pow_left ((Nat.le_self_pow ha.ne' _).trans hQs) C))))
    exact ⟨hf, by rw [← Pw.placeReduction_eq_projection, ← Pw.placeReduction_eq_projection, e, hφ]⟩
  choose hV hred using hnear
  obtain ⟨H, N, ρ, hQH, hρ, hpres⟩ := hP hQs _ (c.X j) _ _ (F j) _
    (decomposition (c.X j) io z (P.point j)) (fun _ => Iff.rfl) hxV hV hsz hD γ hγ
  refine ⟨hικ.trans (Nat.mul_le_mul_right _ D.le_succ), hκι.trans (Nat.mul_le_mul_right _ D.le_succ),
    ?_, ?_, H, N, ρ, fun i u => ⟨_, hV (cond i (γ.1 (F j u.1 u.2)) (F j u.1 u.2))⟩, ?_,
    hρ.trans hsr, fun i u v => ?_, hpres⟩
  · exact (Real.log_le_log (Nat.cast_pos.2 hr) (Nat.cast_le.2 hrQ)).trans
      (hlog.trans (le_mul_of_one_le_left hH0 (Nat.one_le_cast.2 D.succ_pos)))
  · refine le_max_of_le_left
      ((Real.log_le_log (Nat.cast_pos.2 Module.finrank_pos) (Nat.cast_le.2 hdeg)).trans ?_)
    rw [Nat.cast_pow, Real.log_pow, sq]
    exact mul_le_mul (by linarith only [hH, hτ']) hlog (Real.log_natCast_nonneg _) hH0
  · exact hb.trans_le (Nat.cast_le.2 (le_trans
      (max_le ((Nat.pow_le_pow_right (by omega) s.s2.2).trans hτQ) le_rfl) hQH))
  · cases i
    exacts [(ht u v).snd.trans (hred _), (ht' u v).snd.trans (hred _)]

end MainClauses.AnabelianReciprocity.ProP.Bound
