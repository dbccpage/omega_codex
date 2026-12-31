import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Coefficients
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
namespace ArtinAllFields.EF.RankInduction₂.HeckeTwists
open IsLocalRing Ideal.Quotient
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [CommRing T] [IsLocalRing T]

variable (p) in
structure Flow (σ : T →+* T) (d : T → T) : Prop where
  mem : (p : T) ∈ maximalIdeal T
  small : ∀ r, (p : T) ^ 2 ∣ σ r - r
  lin : ∀ k, ∃ t : ℕ, t ≠ 0 ∧ p ^ k ∣ t ∧ ∀ (I : Ideal T) [IsNoetherianRing (T ⧸ I)], (t * t : T) ∈ I → ∀ r, σ^[p ^ k] r - (r + t * d r) ∈ I

theorem dvd_choose (k i : ℕ) : p ^ (k + 3) ∣ (p ^ k).choose (i + 2) * (p ^ 2) ^ (i + 2) := by
  obtain l | l := Nat.lt_or_ge (p ^ k) (i + 2)
  · simp [Nat.choose_eq_zero_of_lt l]
  have a := Nat.factorization_choose_prime_pow hp.out l (by omega)
  have b := Nat.factorization_lt p (show i + 2 ≠ 0 by omega)
  refine .trans ?_ (mul_dvd_mul_right (Nat.ordProj_dvd _ p) _)
  rw [← pow_mul, ← pow_add]
  exact pow_dvd_pow _ (by omega)

namespace Flow
variable {σ : T →+* T} {d : T → T} (h : Flow p σ d) (I : Ideal T) [IsNoetherianRing (T ⧸ I)] {r : T}
include h

theorem sep (k : ∀ e : ℕ, (p : T ⧸ I) ^ e ∣ Ideal.Quotient.mk I r) : r ∈ I := by
  rw [← eq_zero_iff_mem]
  nontriviality T ⧸ I
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) mk_surjective
  exact (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal (T ⧸ I)).ne_top).le
    (Ideal.mem_iInf.2 fun e => Ideal.mem_of_dvd _ (k e) (Ideal.pow_mem_pow (map_nonunit (Ideal.Quotient.mk I) _ h.mem) e))

theorem expand (k r) : ∃ (t : ℕ) (c : T), t ≠ 0 ∧ (p : T ⧸ I) ^ k ∣ t ∧ Ideal.Quotient.mk I (σ^[p ^ k] r) = Ideal.Quotient.mk I (r + t * (d r + t * c)) := by
  obtain ⟨t, n, v, l⟩ := h.lin k
  have := isNoetherianRing_of_surjective _ _ _ (factor_surjective (le_sup_right : I ≤ .span {(t * t : T)} ⊔ I))
  obtain ⟨c, b, m, e⟩ := Ideal.mem_span_singleton_sup.1 (l (.span {(t * t : T)} ⊔ I) (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) r)
  exact ⟨t, c, n, by simpa using Nat.cast_dvd_cast (α := T ⧸ I) v, Ideal.Quotient.eq.2 (by convert m; linear_combination -e)⟩

variable (sat : ∀ t : ℕ, t ≠ 0 → ∀ r : T, t * r ∈ I → r ∈ I)
include sat

theorem der_mem (m : ∀ k, σ^[k] r ∈ I) : d r ∈ I := h.sep I fun k => by
  obtain ⟨t, c, n, v, e⟩ := h.expand I k r
  have := eq_zero_iff_mem.2 (sat t n _ ((I.add_mem_iff_right (m 0)).1 (eq_zero_iff_mem.1 (e.symm.trans (eq_zero_iff_mem.2 (m _))))))
  rw [map_add, map_mul, map_natCast] at this
  exact v.trans ⟨-Ideal.Quotient.mk I c, by linear_combination this⟩

theorem map_mem (m : ∀ r ∈ I, d r ∈ I) (hr : r ∈ I) : σ r ∈ I := by
  suffices ∀ e : ℕ, ∀ r, Ideal.Quotient.mk I r = 0 → (p : T ⧸ I) ^ (e + 2) ∣ Ideal.Quotient.mk I (σ r) from
    h.sep I fun e => (pow_dvd_pow _ (by omega)).trans (this e r (eq_zero_iff_mem.2 hr))
  have ex := h.expand I
  simp only [← eq_zero_iff_mem] at sat m
  have sj := mk_surjective (I := I)
  generalize Ideal.Quotient.mk I = π at *
  have can {e k : ℕ} {r} : (p : T ⧸ I) ^ (e + k) ∣ p ^ k * π r → (p : T ⧸ I) ^ e ∣ π r := fun ⟨c, q⟩ => by
    obtain ⟨c, rfl⟩ := sj c
    exact ⟨π c, by simpa [sub_eq_zero] using sat (p ^ k) (NeZero.ne _) (r - p ^ e * c) (by simp; linear_combination q)⟩
  intro e
  induction e with
  | zero => exact fun r z => by simpa [z] using map_dvd π (h.small r)
  | succ e ih => ?_
  intro r z
  let Δ : Module.End ℤ T := σ.toAddMonoidHom.toIntLinearMap - 1
  have hΔ (r) : Δ r = σ r - r := rfl
  have pw (i : ℕ) : ∃ s, (Δ ^ i) r = (p ^ 2) ^ i * s ∧ (p : T ⧸ I) ^ e ∣ π s := by
    induction i with
    | zero => exact ⟨r, by simp [z]⟩
    | succ i k =>
      obtain ⟨s, q, c, k⟩ := k
      obtain ⟨c, rfl⟩ := sj c
      obtain ⟨s', a⟩ := h.small s
      obtain ⟨c', b⟩ := map_dvd π (h.small c)
      obtain ⟨j, l⟩ := ih (s - p ^ e * c) (by simp [k])
      refine ⟨s', by rw [pow_succ', Module.End.mul_apply, q, hΔ]; simp; linear_combination (p ^ 2 : T) ^ i * a, can (k := 2) ⟨j + c', ?_⟩⟩
      apply_fun π at a
      simp only [map_sub, map_mul, map_pow, map_natCast] at a b l
      linear_combination l - a + (p : T ⧸ I) ^ e * b - k
  obtain ⟨t, c, -, v, q⟩ := ex (e + 3) r
  have big : (p : T ⧸ I) ^ (e + 3 + (e + 3)) ∣ π (σ^[p ^ (e + 3)] r) := by
    rw [q, pow_add]; simpa [z, m r z] using mul_dvd_mul v (v.mul_right (π c))
  obtain ⟨l, hl⟩ : ∃ l, p ^ (e + 3) + 1 = l + 1 + 1 := (Nat.exists_eq_succ_of_ne_zero (NeZero.ne (p ^ (e + 3)))).imp fun _ => congrArg (· + 1)
  rw [show ⇑σ = ⇑(Δ + 1) by simp [Δ], ← Module.End.pow_apply, (Commute.one_right Δ).add_pow, LinearMap.sum_apply, map_sum, hl, Finset.sum_range_succ',
    Finset.sum_range_succ', add_assoc (Finset.sum _ _), dvd_add_right (Finset.dvd_sum fun i _ => ?_)] at big
  · exact can (k := e + 3) (by simp only [Module.End.mul_apply, Module.End.natCast_apply, map_nsmul] at big; simpa [hΔ, z] using big)
  obtain ⟨s, q, k⟩ := pw (i + 2)
  rw [one_pow, mul_one, Module.End.mul_apply, Module.End.natCast_apply, map_nsmul, q]
  convert mul_dvd_mul (Nat.cast_dvd_cast (dvd_choose (p := p) (e + 3) i)) k using 1 <;> simp <;> ring

theorem comap_eq (m : ∀ r ∈ I, d r ∈ I) : I.comap σ = I := le_antisymm (fun r hr => h.sep I fun k => by
  obtain ⟨t, c, -, v, e⟩ := h.expand I k r
  obtain ⟨l, q⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (p ^ k))
  have : σ^[p ^ k] r ∈ I := q ▸ Set.MapsTo.iterate (s := I) (f := σ) (fun _ => h.map_mem I sat m) l hr
  rw [eq_zero_iff_mem.2 this, map_add, map_mul, map_natCast] at e
  exact v.trans ⟨-Ideal.Quotient.mk I (d r + t * c), by linear_combination -e⟩) fun _ => h.map_mem I sat m
end Flow

theorem exists_exp : ∃ κ : Multiplicative ℤ_[p] →* ℤ_[p]ˣ, (∀ x, (p : ℤ_[p]) ^ 2 ∣ κ x - 1) ∧
    ∀ k, ∃ t : ℕ, t ≠ 0 ∧ p ^ k ∣ t ∧ ∀ x, (t * t : ℤ_[p]) ∣ κ x ^ p ^ k - (1 + t * x.toAdd) := by
  have l := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd ((p : ℤ_[p]) ^ 2)).2 (dvd_pow_self _ two_ne_zero))
  have c := PadicInt.continuous_addChar_of_value_at_one (p := p) l
  have o := PadicInt.addChar_of_value_at_one_def (p := p) l
  generalize PadicInt.addChar_of_value_at_one (p := p) _ l = κ at c o
  have key (m : ℕ) (t : ℤ_[p]) (e : (1 + p ^ 2) ^ m = 1 + t) (x) : t * t ∣ κ x ^ m - (1 + t * x) := by
    refine PadicInt.denseRange_natCast.induction_on x ?_ fun k => ?_
    · simp only [← Ideal.mem_span_singleton]
      exact (IsNoetherianRing.isClosed_ideal (.span {t * t})).preimage (f := fun x => κ x ^ m - (1 + t * x)) (by fun_prop)
    rw [← nsmul_one, κ.map_nsmul_eq_pow, o, pow_right_comm, e]
    convert sq_dvd_add_pow_sub_sub t 1 k using 1 <;> ring
  refine ⟨κ.toMonoidHom.toHomUnits, fun x => ?_, fun k => ?_⟩
  · obtain ⟨c, e⟩ := key 1 _ (pow_one _) x.toAdd
    exact ⟨p ^ 2 * c + x.toAdd, show κ x.toAdd - 1 = _ by linear_combination e⟩
  obtain ⟨t, pos, e⟩ := exists_pos_add_of_lt' (Nat.one_lt_pow (NeZero.ne (p ^ k)) (Nat.lt_add_of_pos_right (NeZero.pos (p ^ 2))))
  refine ⟨t, pos.ne', ?_, fun x => key (p ^ k) t (by exact_mod_cast e.symm) x.toAdd⟩
  replace e : (1 + t : ℤ) = (1 + p ^ 2) ^ p ^ k := by exact_mod_cast e
  zify
  have := dvd_sub_pow_of_dvd_sub (p := p) (a := (1 + p ^ 2 : ℤ)) (b := 1) (by simp) k
  rw [← e, one_pow, add_sub_cancel_left] at this
  exact (pow_dvd_pow _ k.le_succ).trans this

open ArtinSoluble in
theorem exists_sum {O : Type} [CommRing O] [IsScal p O] (s : ℤ_[p] →+* O) {E : ImagQuad p} {F : Fld E} {S : F.Lev} {ψ} (h : ψ ∈ S.homs O) :
    ∃ (k : ℕ) (b : Fin k → O) (ξ : Fin k → F.G → ℤ_[p]), (∀ i, ξ i ∈ S.homs ℤ_[p]) ∧ (∀ i g, ψ g = 0 → ξ i g = 0) ∧ ∀ g, ψ g = ∑ i, s (ξ i g) * b i := by
  let _ := s.toAlgebra
  have : FaithfulSMul ℤ_[p] O := (faithfulSMul_iff_algebraMap_injective _ _).2 <| (injective_iff_map_eq_zero s).2 fun a z => by_contra fun n => by
    rw [PadicInt.unitCoeff_spec n, map_mul, ((Units.isUnit _).map s).mul_right_eq_zero] at z
    simp [hp.out.ne_zero] at z
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 h
  obtain ⟨ι, _, π, sj⟩ := IsFiniteZpModule.exists_surjective (p := p) (G := S.LevelClassGroup)
  have lin (l : (ι → ℤ_[p]) →+ O) (c x) : l (c • x) = s c * l x := sub_eq_zero.1 <|
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal O).ne_top).le <| Ideal.mem_iInf.2 fun k => by
      obtain ⟨y, q⟩ := Ideal.mem_span_singleton.1 (c.appr_spec k)
      refine Ideal.mem_of_dvd _ ⟨l (y • x) - s y * l x, ?_⟩ (Ideal.pow_mem_pow (IsScal.p_mem (O := O)) k)
      rw [sub_eq_iff_eq_add.1 q, add_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul, map_nsmul]
      simp; ring
  let l : (ι → ℤ_[p]) →+ O := AddMonoidHom.toMultiplicative.symm (f.comp π.toMonoidHom)
  let L : (ι → ℤ_[p]) →ₗ[ℤ_[p]] O := ⟨l, lin l⟩
  let u (g) : L.range := ⟨ψ g, (sj (S.toCl g)).elim fun x q => ⟨x.toAdd, by rw [e, ← q]; rfl⟩⟩
  have b := Module.finBasis ℤ_[p] L.range
  have z (i g) (z : ψ g = 0) : b.coord i (u g) = 0 := by rw [show u g = 0 from Subtype.ext z, map_zero]
  exact ⟨_, fun i => b i, fun i g => b.coord i (u g), fun i => ⟨fun g k => (congrArg (b.coord i) (Subtype.ext (h.1 g k))).trans (map_add _ (u g) (u k)), fun g m => z i g (h.2 g m)⟩, z,
    fun g => (congrArg Subtype.val (b.sum_repr (u g))).symm.trans (Submodule.coe_sum ..)⟩

end ArtinAllFields.EF.RankInduction₂.HeckeTwists
