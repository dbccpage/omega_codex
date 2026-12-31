import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.ChevalleyUnits
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CharacterExtension.CircleDivisible
import Gln.GaussianModel.Foundations.Ideles.Main

open NumberField mixedEmbedding GaussianFoundations.Ideles Filter Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.CritP
variable {K : Type} [Field K] [NumberField K]

def aU : Idele K →* (mixedSpace K)ˣ := Units.map (arch (K := K)).toMonoidHom

theorem archUnit_val (x : Idele K) : (aU x).1 = arch x.1 := rfl
theorem continuous_archUnit : Continuous (aU (K := K)) := Units.continuous_map continuous_arch
theorem aU_archIdele (x) : aU (archIdele (K := K) x) = x := Units.ext (arch_archIdele x)

variable (K) in
def B (N : ℕ) : Subgroup (Idele K) := (level K N).comap (MonoidHom.id _ / archIdele.comp aU)

theorem mem_B' {N : ℕ} {x : Idele K} : x ∈ B K N ↔ x * archIdele (aU x)⁻¹ ∈ level K N := by
  rw [map_inv, ← div_eq_mul_inv]; rfl

theorem mem_B {N : ℕ} {x : Idele K} : x ∈ B K N ↔ ∀ v, ‖ev v x.1‖ = 1 ∧ ‖ev v x.1 - 1‖ ≤ ‖(N : v.adicCompletion K)‖ := by
  rw [mem_B', mem_level]
  simp only [Units.val_mul, map_mul, ev_archIdele, mul_one, ← archUnit_val, aU_archIdele, Units.mul_inv, true_and]

theorem B_nhds {N : ℕ} (h : N ≠ 0) : ∀ᶠ x in 𝓝 1, x ∈ B K N := by
  have : ∀ᶠ x : Idele K in 𝓝 1, x.1 - 1 ∈ multiples K N :=
    ((isOpen_multiples h).preimage (Units.continuous_val.sub continuous_const)).mem_nhds (by simp)
  filter_upwards [this, units_nhds] with x a b
  exact mem_B.2 fun v => ⟨b v, by simpa using mem_multiples.1 a v⟩

theorem on_B (χ : HCh K) : ∃ N ≠ 0, ∀ x ∈ B K N, χ (x : Class K) = χ (archIdele (aU x) : Class K) := by
  obtain ⟨N, n, h⟩ := exists_U_le_ker χ
  refine ⟨N, n, fun x m => ?_⟩
  have := h _ ⟨_, mem_B'.1 m, rfl⟩
  rwa [map_inv, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at this

def du : (𝓞 K)ˣ →* Idele K := diag.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)

theorem unitIdele_val (u : (𝓞 K)ˣ) : (du u).1 = algebraMap K _ (u.1 : K) := rfl
theorem aU_du_eq_mixedEmbedding (u : (𝓞 K)ˣ) : (aU (du u)).1 = mixedEmbedding K (u.1 : K) := by rw [archUnit_val, unitIdele_val, arch_algebraMap]
theorem mk_unitIdele_eq_one (u : (𝓞 K)ˣ) : (du u : Class K) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩

theorem unitIdele_mem_of_dvd_sub_one {N : ℕ} {u : (𝓞 K)ˣ} (h : (N : 𝓞 K) ∣ u.1 - 1) : du u ∈ B K N := by
  refine mem_B.2 fun v => ⟨?_, ?_⟩
  · rw [unitIdele_val, ev_algebraMap]
    refine (norm_int_le v _).antisymm (not_lt.1 fun l => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((norm_int_lt_iff v _).1 l) u.isUnit))
  · obtain ⟨c, hc⟩ := h
    have : (u.1 : K) = N * c + 1 := by rw [sub_eq_iff_eq_add.1 hc]; simp
    rw [unitIdele_val, ev_algebraMap, this, map_add, map_one, add_sub_cancel_right, map_mul, map_natCast, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_le v c)

theorem of_mem {N : ℕ} (n : N ≠ 0) {a : Kˣ} (h : diag a ∈ B K N) : ∃ u : (𝓞 K)ˣ, du u = diag a ∧ (N : 𝓞 K) ∣ u.1 - 1 := by
  have h := mem_B.1 h
  simp only [diag_val, ev_algebraMap] at h
  obtain ⟨b, hb⟩ := exists_int_eq (a := a.1) fun v => (h v).1.le
  obtain ⟨c, hc⟩ := exists_int_eq (a := a.1⁻¹) fun v => by rw [map_inv₀, norm_inv, (h v).1, inv_one]
  obtain ⟨d, hd⟩ := exists_int_eq (a := (a.1 - 1) / N) fun v => by
    rw [map_div₀, norm_div, map_sub, map_one, map_natCast]
    exact div_le_one_of_le₀ (h v).2 (norm_nonneg _)
  have : (N : K) ≠ 0 := by exact_mod_cast n
  refine ⟨Units.mkOfMulEqOne b c (RingOfIntegers.ext (by simp [hb, hc])), congrArg diag (Units.ext hb), d, RingOfIntegers.ext ?_⟩
  simp only [Units.val_mkOfMulEqOne, map_sub, map_mul, hb, hd, map_one, map_natCast]
  field_simp

theorem hpow (χ : HCh K) (n : ℕ) (c) : (χ ^ n) c = χ c ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl

theorem first (χ : HCh K) (h : ∀ x : (mixedSpace K)ˣ, χ (archIdele x : Class K) = 1) : IsOfFinOrder χ := by
  obtain ⟨N, n, hN⟩ := on_B χ
  let H : Subgroup (Class K) := χ.toMonoidHom.ker
  have o : IsOpen (H : Set (Class K)) := by
    refine H.isOpen_of_mem_nhds (g := ((1 : Idele K) : Class K)) ?_
    rw [QuotientGroup.nhds_eq, mem_map]
    exact (B_nhds n).mono fun x m => (hN x m).trans (h _)
  have := QuotientGroup.discreteTopology o
  have c := ((instFacts (K := K)).isCompact_preimage_pos (isCompact_singleton (x := (0 : ℝ)))).image (QuotientGroup.continuous_mk (N := H))
  have : Finite (Class K ⧸ H) := by
    refine Set.finite_univ_iff.1 (c.finite_of_discrete.subset fun y _ => ?_)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    refine ⟨y * real K (-pos y), by simp, QuotientGroup.mk_mul_of_mem _ (h _)⟩
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨H.index, Nat.card_pos, ContinuousMonoidHom.ext fun c => ?_⟩
  rw [hpow, ← map_pow]; exact H.pow_index_mem c

end GeneralLinearForms.Unique.CritP

open GeneralLinearForms.Unique GeneralLinearForms.Unique.CritP in
theorem GeneralLinearForms.Unique.s_crit (h64 : ChevalleySUnitCongruence) : St_crit := by
  refine fun K _ _ => ⟨first, fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨χ, h⟩
    obtain ⟨N, n, hN⟩ := on_B χ
    obtain ⟨e, he, h2⟩ := ChevalleyUnitsSchinzel.exponent (k := K) (Nat.pos_of_ne_zero n)
    refine ⟨e, he, fun u x hx => ?_⟩
    obtain rfl : x = aU (du u) := Units.ext (hx.trans (aU_du_eq_mixedEmbedding u).symm)
    rw [← map_pow, ← map_pow, ← map_pow, ← h, ← hN _ (unitIdele_mem_of_dvd_sub_one (h2 u)), mk_unitIdele_eq_one, map_one]
  · rintro ⟨n, hn, h⟩
    obtain ⟨N, hN, hc⟩ := h64 K n hn
    obtain ⟨g, g1, g2⟩ := GeneralLinearForms.Proofs₂.CircleDivisible.main (Idele K) (B K N) (IdeleGroup.principalSubgroup (𝓞 K) K)
      ((f.toMonoidHom.comp aU).comp (B K N).subtype) (by
        rintro ⟨x, m⟩ ⟨a, rfl : diag a = x⟩
        obtain ⟨u, e, d⟩ := of_mem hN.ne' m
        obtain ⟨v, rfl⟩ := hc u d
        show f (aU (diag a)) = 1
        rw [← e, map_pow, map_pow, map_pow]; exact h v _ (aU_du_eq_mixedEmbedding v))
    have cg : Continuous g := continuous_of_continuousAt_one g
      ((f.continuous.comp continuous_archUnit).continuousAt.congr ((B_nhds hN.ne').mono fun x m => (g1 ⟨x, m⟩).symm))
    refine ⟨⟨QuotientGroup.lift _ g g2, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 cg⟩, fun x => ?_⟩
    exact (g1 ⟨archIdele x, mem_B.2 (by simp)⟩).trans (congrArg f (aU_archIdele x))
