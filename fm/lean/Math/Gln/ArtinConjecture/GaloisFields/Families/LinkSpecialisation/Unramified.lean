import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.PointExistence
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.Main

set_option autoImplicit false

open scoped Classical NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes Filter IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.TamePointReduction
open ArtinGaloisProofs.TameLinkPieces

theorem ev_not_S {p : ℕ} [Fact p.Prime] {F : DworkFamily.St.Fld} (gs : Finset DworkFamily.St.AbsGaloisRat) (q : DworkFamily.St.AbsGaloisRat → ℕ → Ideal Zb)
    (dist : ∀ g ∈ gs, ∀ g' ∈ gs, ∀ n n', LieOverSamePlace F (q g n) (q g' n') → g = g' ∧ n = n')
    (Q : ℕ → FrobeniusTameData gs) (hQP : ∀ m (g : gs), (Q m).P g = q g m) {P : Ideal Zb} (hp : (p : Zb) ∉ P) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ¬ (Q n).S p F P := by
  have hsub : {n : ℕ | ∃ i : gs, Same F ((Q n).P i) P} ⊆ ⋃ i : gs, {n | LieOverSamePlace F (q i n) P} := by
    rintro n ⟨i, g, hg, hPe⟩
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    have h := ArtinGaloisProofs.PolarizedExtensionReduction.samePl_smul hg ((Q n).P i)
    rw [← hPe, hQP] at h
    exact h.symm
  have hfin : {n : ℕ | ∃ i : gs, Same F ((Q n).P i) P}.Finite := by
    refine Set.Finite.subset (Set.finite_iUnion fun i => ?_) hsub
    refine Set.Subsingleton.finite fun n hn n' hn' => (dist i i.2 i i.2 n n' ?_).2
    exact (show (q i n).under _ = P.under _ from hn).trans (show (q i n').under _ = P.under _ from hn').symm
  filter_upwards [hyperfilter_le_cofinite hfin.compl_mem_cofinite] with n hn
  rintro (h | h)
  · exact hp h
  · exact hn h

theorem eq_zero_of_forall_mem_span_pow {p : ℕ} [Fact p.Prime] {E : Cf p} (d : OE E) (h : ∀ j : ℕ, d ∈ Ideal.span {(p : OE E) ^ j}) :
    d = 0 := by
  have hp1 : ‖((p : ℕ) : Ql p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]
    exact (PadicAlgCl.norm_extends (p := p) (p : ℚ_[p])).trans Padic.norm_p
  have hle : ∀ j : ℕ, ‖((d : OE E) : Ql p)‖ ≤ (p : ℝ)⁻¹ ^ j := by
    intro j
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h j)
    have hc1 : ‖((c : OE E) : Ql p)‖ ≤ 1 := by
      have := c.2.2
      exact (Valuation.mem_valuationSubring_iff _ _).1 this
    rw [← hc]
    rw [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    have hpc : (((p : OE E) : OE E) : Ql p) = ((p : ℕ) : Ql p) := by simp
    rw [hpc, hp1]
    calc ‖((c : OE E) : Ql p)‖ * ((p : ℝ)⁻¹) ^ j ≤ 1 * ((p : ℝ)⁻¹) ^ j := by gcongr
      _ = _ := one_mul _
  have h0 : ‖((d : OE E) : Ql p)‖ = 0 := by
    refine le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_) hle)
      (norm_nonneg _)
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  exact Subtype.ext (by simpa using h0)


theorem ringJac_eq {R : Type} [CommRing R] [IsLocalRing R] : Ring.jacobson R = maximalIdeal R := by
  rw [← Ideal.jacobson_bot]; exact jacobson_eq_maximalIdeal _ bot_ne_top

theorem specialisation_unramified : SpecializationUnramifiedAwayFromP := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt d11 Q hQP auxDataAdmissible ρ hρ K' hK' P hPm hp g hg
  have hg' := Subgroup.mem_inf.1 hg
  have hgF : g ∈ Gal S.F := by
    rw [hAt.F]; exact IntermediateField.fixingSubgroup_antitone hK' hg'.2
  have hgU : (fun _ : ℕ => g) ∈ EventuallyGaloisSequences S.F := Eventually.of_forall fun _ => hgF
  have hbad := ev_not_S (F := S.F) d11.gs d11.q (by rw [hAt.F]; exact d11.dist) Q hQP hp
  have hA : ∀ j : ℕ, ∀ a b, ((ρ fun _ => g).val - 1) a b ∈ (maximalIdeal S.B.R) ^ j := by
    intro j a b
    obtain ⟨σ, hσ1, hσ2⟩ := hρ.lim.lev j
    obtain ⟨n, ⟨-, hun⟩, heq, hgood⟩ := (hσ1.and ((hσ2 _ hgU).and hbad)).exists
    have h1 : σ n g = 1 := (hun P hPm hgood g (Subgroup.mem_inf.2 ⟨hg'.1, hgF⟩)).1
    have h2 := congrArg (fun M : GL (Fin p) _ => M.val a b) heq
    simp only [h1] at h2
    rw [← ringJac_eq, ← Ideal.Quotient.eq_zero_iff_mem, Matrix.sub_apply, map_sub]
    rw [sub_eq_zero]
    simpa [Matrix.one_apply, apply_ite] using h2
  have hρ1 : (ρ fun _ => g) = 1 := by
    ext a b
    have hmem : ((ρ fun _ => g).val - 1) a b ∈ ⨅ j : ℕ, (maximalIdeal S.B.R) ^ j :=
      Submodule.mem_iInf _ |>.2 fun j => hA j a b
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top, Ideal.mem_bot,
      Matrix.sub_apply, sub_eq_zero] at hmem
    simpa using hmem
  have hr : r₁ g = 1 := by
    ext a b
    have := eq_zero_of_forall_mem_span_pow ((1 : Matrix (Fin p) (Fin p) (OE S.E)) a b - (r₁ g).val a b) fun j => by
      obtain ⟨n, hn⟩ := (hρ.at1 _ hgU j).exists
      have h := hn a b
      rw [hρ1] at h
      convert h using 2
      rw [Matrix.map_apply, Units.val_one, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    rw [sub_eq_zero] at this
    simpa using this.symm
  show Matrix.GeneralLinearGroup.map (toPadicAlgClosure S.E) (r₁ g) = 1
  rw [hr, map_one]

end ArtinGaloisProofs.TamePointReduction
