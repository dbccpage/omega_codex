import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.EmbeddingOrbits
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness

open NumberField RamanujanSelberg Polynomial
open QuaternionForms QuaternionForms.Local QuaternionForms.Local.Fields
open scoped Classical

namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Local.Uniq

namespace Cut
variable {p : Nat.Primes} {y d a : PadicAlgCl p}

theorem norm_root {n : ℕ} (hn : 1 < n) (h : y ^ n - y = a) (ha : ‖a‖ ≤ 1) : ‖y‖ ≤ 1 := by
  by_contra! c
  have := IsUltrametricDist.norm_add_le_max y a
  rw [← h, add_sub_cancel, h, norm_pow, max_eq_left (ha.trans c.le)] at this
  exact (lt_self_pow₀ c hn).not_ge this

theorem taylor (hy : ‖y‖ ≤ 1) (hd : ‖d‖ ≤ 1) (n : ℕ) : ∃ c, ‖c‖ ≤ 1 ∧ (y + d) ^ (n + 1) = y ^ (n + 1) + ((n + 1 : ℕ) * y ^ n + c * d) * d := by
  induction n with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    refine ⟨(n + 1 : ℕ) * y ^ n + c * (y + d), (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_), by rw [pow_succ, e]; push_cast; ring⟩ <;> rw [norm_mul]
    · exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (norm_pow y n ▸ pow_le_one₀ (norm_nonneg _) hy)
    · exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy hd))

theorem eq_zero {n : ℕ} (n0 : 0 < n) (hn : ‖(n : PadicAlgCl p)‖ < 1) (hy : ‖y‖ ≤ 1) (hd : ‖d‖ < 1) (h : (y + d) ^ n - (y + d) = y ^ n - y) : d = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  obtain ⟨c, hc, e⟩ := taylor hy hd.le n
  by_contra d0
  have o : (n + 1 : ℕ) * y ^ n + c * d = 1 := mul_right_cancel₀ d0 (by linear_combination h - e)
  have := IsUltrametricDist.norm_add_le_max ((n + 1 : ℕ) * y ^ n) (c * d)
  rw [o, norm_one, norm_mul, norm_mul, norm_pow] at this
  exact this.not_gt (max_lt ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans_lt hn) ((mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hd))

theorem field {E : Type} [Field E] [NumberField E] (t : E →+* PadicAlgCl p) (x : E) {n : ℕ} (hn : 1 < n) :
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (i : E →+* E') (Y : E') (t' : E' →+* PadicAlgCl p), t'.comp i = t ∧ Y ^ n - Y = i x ∧
      ∀ g ∈ CompletionLanglandsSubgroup t, g.1 • t' Y = t' Y → g ∈ CompletionLanglandsSubgroup t' := by
  let := t.toAlgebra
  have dg : (X + C x : E[X]).degree < n := by rw [degree_X_add_C]; exact_mod_cast hn
  have mo : (X ^ n - (X + C x) : E[X]).Monic := monic_X_pow_sub dg
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl p) (X ^ n - (X + C x) : E[X]) (by
    rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]; exact_mod_cast (by omega))
  have := IntermediateField.adjoin.finiteDimensional (show IsIntegral E y from ⟨_, mo, hy⟩)
  have : NumberField (IntermediateField.adjoin E {y}) := .of_module_finite E _
  refine ⟨IntermediateField.adjoin E {y}, inferInstance, this, algebraMap _ _, IntermediateField.AdjoinSimple.gen E y, algebraMap _ _, rfl,
    Subtype.ext (show y ^ n - y = algebraMap E _ x by simp only [map_sub, map_add, map_pow, aeval_X, aeval_C] at hy; linear_combination hy), fun g hg e => mem_embeddingStabilizer_iff_apply.2 fun ⟨z, hz⟩ => ?_⟩
  show g.1 • z = z
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz => exact hz ▸ e
  | algebraMap z => exact mem_embeddingStabilizer_iff_apply.1 hg z
  | add _ _ _ _ a b => rw [smul_add, a, b]
  | inv _ _ a => rw [smul_inv'', a]
  | mul _ _ _ _ a b => rw [smul_mul', a, b]

end Cut

theorem s_cut : St_cut := fun M F K _ _ E _ _ _ p t₁ g hg dg => by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le dg.le
  have k0 : k ≠ 0 := by omega
  have n1 := Nat.one_lt_pow k0 p.2.one_lt
  obtain ⟨V, hV, -⟩ := EpsilonFactors₂.CondK.above E p
  obtain ⟨ν, pl, -, orb⟩ := CondK.orbits F.rules F.named hV
  have νV : ∀ t, ν t ∈ V := fun t => (hV _).2 (EpsilonFactors₂.CondK.mem_place ((pl t _).2 rfl))
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := V) (fun v => v.asIdeal) 1 (fun v _ => v.prime)
    (fun _ _ _ _ n => mt IsDedekindDomain.HeightOneSpectrum.ext n) fun v => if v = ν t₁ then 0 else 1
  have x0 : ‖t₁ x‖ < 1 := ((pl t₁ _).2 rfl x).1 (by simpa using hx _ (νV t₁))
  have x1 : ∀ t, ‖t x‖ < 1 → ν t = ν t₁ := fun t h => by_contra fun n =>
    (ν t).isPrime.one_notMem ((Submodule.sub_mem_iff_right _ (((pl t _).2 rfl x).2 h)).1 (by simpa [n] using hx _ (νV t)))
  obtain ⟨E', _, _, i, Y, t', ht, hY, fix⟩ := Cut.field t₁ x n1
  have rt : ∀ s : E' →+* PadicAlgCl p, s Y ^ (p : ℕ) ^ k - s Y = s.comp i x := fun s => by simpa using congrArg s hY
  have le : ∀ s : E' →+* PadicAlgCl p, ‖s Y‖ ≤ 1 := fun s => Cut.norm_root n1 (rt s) (PlaceOfEmbedding₆.norm_le _ x)
  refine ⟨E', inferInstance, inferInstance, (i.comp (algebraMap K E)).toAlgebra, ⟨t', ht ▸ rfl, fix g hg ?_⟩, fun s hs h hh dh => ?_⟩
  · have r := rt t'
    rw [ht] at r
    refine sub_eq_zero.1 (Cut.eq_zero (n := (p : ℕ) ^ k) (by omega) ?_ (le t') ?_ ?_)
    · rw [Nat.cast_pow, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (by simpa [← PadicAlgCl.norm_extends] using Padic.norm_p_lt_one (p := p)) k0
    · rw [show g.1 • t' Y - t' Y = (g.1 • t' Y - t' Y ^ (p : ℕ) ^ k) + t₁ x by linear_combination r]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (frobenius_near hk (le t')) x0)
    · rw [add_sub_cancel, ← smul_pow', ← smul_sub, r, mem_embeddingStabilizer_iff_apply.1 hg]
  · have := frobenius_near (dh.trans hk) (le s)
    rw [mem_embeddingStabilizer_iff_apply.1 hh, norm_sub_rev, rt] at this
    obtain ⟨u, hu⟩ := (orb _ _ (x1 _ this)).2
    have hu : ∀ a, u • t₁ a = s (i a) := RingHom.ext_iff.1 hu
    refine ⟨u, mem_embeddingStabilizer_iff_apply.2 fun a => (hu _).trans (RingHom.ext_iff.1 hs a), mem_embeddingStabilizer_iff_apply.2 fun a => ?_⟩
    show (u⁻¹ * h.1 * u) • t₁ a = t₁ a
    rw [mul_smul, mul_smul, hu, mem_embeddingStabilizer_iff_apply.1 hh, ← hu, inv_smul_smul]

end GeneralLinearForms.GoodFieldModel
