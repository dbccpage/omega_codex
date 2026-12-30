import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.exists_cmTypeCharacter_power_values
open SymplecticTransfer AdelicSymplecticBasics
open LocalHarmonicAnalysis.WeilRepresentationPresentation (int_of eT eT_int exists_den)
variable {F : Type} [Field F] [NumberField F]
theorem ex_f (a : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ q : F, ∀ v, ‖toV v q - AutomorphicRepresentationsGL.ev v a‖ ≤ 1 := by
  obtain ⟨q, h⟩ := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.exists_mem_open (s := {y | y - a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F}) (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (by fun_prop))
    ⟨a, by simp⟩
  exact ⟨q, fun v => by simpa [AutomorphicRepresentationsGL.ev_alg] using AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 h v⟩
theorem f_eq {a : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {q q' : F} (h : ∀ v, ‖toV v q - AutomorphicRepresentationsGL.ev v a‖ ≤ 1) (h' : ∀ v, ‖toV v q' - AutomorphicRepresentationsGL.ev v a‖ ≤ 1) :
    eT (-q) = eT (-q') := by
  obtain ⟨a, ha⟩ := int_of (q := q - q') fun w => by simpa using norm_sub_le_of_le_local (h w) (h' w)
  have : -q' = -q + a := by rw [ha]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
def finiteStandardCharacter : AddChar (AutomorphicRepresentationsGL.FiniteAdeles₄ F) Circle where
  toFun x := eT (-(ex_f x).choose)
  map_zero_eq_one' := by rw [f_eq (ex_f 0).choose_spec (q' := 0) (by simp)]; simp
  map_add_eq_mul' x y := by
    rw [f_eq (ex_f (x + y)).choose_spec (q' := (ex_f x).choose + (ex_f y).choose) fun v => by
      convert norm_add_le_of_le_local ((ex_f x).choose_spec v) ((ex_f y).choose_spec v) using 2; rw [map_add, map_add]; ring,
      neg_add, AddChar.map_add_eq_mul]
theorem finiteTraceChar_eq_of_norm_sub_le {a : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {q : F} (h : ∀ v, ‖toV v q - AutomorphicRepresentationsGL.ev v a‖ ≤ 1) : finiteStandardCharacter a = eT (-q) := by
  have := f_eq (ex_f a).choose_spec h
  unfold finiteStandardCharacter
  rw [AddChar.coe_mk]; exact this
theorem continuous_finiteTraceChar : Continuous (finiteStandardCharacter (F := F)) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [(AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_sub_right x)).mem_nhds (by simp)] with y hy
  have : y = x + (y - x) := by ring
  rw [this, AddChar.map_add_eq_mul, finiteTraceChar_eq_of_norm_sub_le (a := y - x) (q := 0) fun v => by
    rw [map_zero, zero_sub, norm_neg]; exact AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 hy v]
  simp
theorem finiteTraceChar_single_eq_one_of_norm_le (v : Pl F) (x : Fv F v) (hx : ‖x‖ ≤ 1) : finiteStandardCharacter (AutomorphicRepresentationsGL.upd v 0 x) = 1 := by
  rw [finiteTraceChar_eq_of_norm_sub_le (q := 0) fun w => ?_]
  · simp
  · by_cases e : w = v
    · subst e; simpa [AutomorphicRepresentationsGL.ev_update_self] using hx
    · simp [AutomorphicRepresentationsGL.ev_update_ne e]
theorem exists_finiteTraceChar_single_ne_one (v : Pl F) : ∃ x : Fv F v, finiteStandardCharacter (AutomorphicRepresentationsGL.upd v 0 x) ≠ 1 := by
  by_contra! hP
  obtain ⟨N, h0, hN⟩ := exists_den (F := F)
  have p : 0 < ‖toV v (N : F)‖ := norm_pos_iff.2 (by simpa using h0)
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm (Fv F v) (max 1 ‖toV v (N : F)‖⁻¹)
  obtain ⟨q, hq⟩ := ex_f (AutomorphicRepresentationsGL.upd v 0 x)
  have h1 : ‖toV v q - x‖ ≤ 1 := by simpa [AutomorphicRepresentationsGL.ev_update_self] using hq v
  have h2 : ∀ w, w ≠ v → ‖toV w q‖ ≤ 1 := fun w hw => by simpa [AutomorphicRepresentationsGL.ev_update_ne hw] using hq w
  have hx1 : 1 < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  have e : ‖toV v q‖ = ‖x‖ := by
    have : toV v q = x + (toV v q - x) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h1.trans_lt hx1).ne', max_eq_left (h1.trans hx1.le)]
  obtain ⟨b, hb⟩ := hN q fun a => by
    rw [← neg_neg (q * a), ← finiteTraceChar_eq_of_norm_sub_le (a := AutomorphicRepresentationsGL.upd v 0 (toV v (-(q * a)))) fun w => by
      by_cases hw : w = v
      · subst hw; simp [AutomorphicRepresentationsGL.ev_update_self]
      · simpa [AutomorphicRepresentationsGL.ev_update_ne hw] using mul_le_one₀ (h2 w hw) (norm_nonneg _) (norm_toCompletion_integer_le_one a)]
    exact hP _
  have h3 : ‖toV v (N : F)‖ * ‖x‖ ≤ 1 := by rw [← e, ← norm_mul, ← map_mul, ← hb]; exact norm_toCompletion_integer_le_one b
  have h4 := (inv_lt_iff_one_lt_mul₀' p).1 (lt_of_le_of_lt (le_max_right _ _) hx)
  linarith
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct φK)
def trI (x : ArchimedeanCompletionProduct F) : ℝ := ∑ w, x.1 w + ∑ w, 2 * (x.2 w).re
theorem infiniteTrace_add (x y : ArchimedeanCompletionProduct F) : trI (x + y) = trI x + trI y := by
  simp [trI, Finset.sum_add_distrib, mul_add]; ring
theorem infiniteTrace_eq_algebraTrace (q : F) : trI (φK F q).1 = ((Algebra.trace ℚ F q : ℚ) : ℝ) := by
  classical
  have h := congrArg Complex.re (trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := q))
  have e : ∀ φ : F →+* ℂ, (φ q).re = ((InfinitePlace.mk φ).embedding q).re := fun φ => by
    rcases InfinitePlace.embedding_mk_eq φ with h | h <;> simp [h]
  rw [Complex.re_sum, ← (RingHom.equivRatAlgHom (R := F) (S := ℂ)).sum_comp] at h
  refine Eq.trans ?_ (show _ = _ from h.symm)
  refine Eq.trans ?_ (Finset.sum_congr rfl fun φ _ => (e φ).symm)
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := InfinitePlace.mk) (by simp)]
  rw [Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl (g := fun _ => (w.embedding q).re) fun φ hφ => by
    rw [(Finset.mem_filter.1 hφ).2]]
  simp only [Finset.sum_const, InfinitePlace.card_filter_mk_eq, nsmul_eq_mul]
  rw [InfinitePlace.sum_eq_sum_add_sum, trI]
  congr 1
  · refine (Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun w _ => ?_)
    rw [InfinitePlace.mult_isReal, ← InfinitePlace.embedding_of_isReal_apply w.2]; simp; rfl
  · refine (Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun w _ => ?_)
    rw [InfinitePlace.mult_isComplex]; rfl
end ArtinGaloisProofs.exists_cmTypeCharacter_power_values
