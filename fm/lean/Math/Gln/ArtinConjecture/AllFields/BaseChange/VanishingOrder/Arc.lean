import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionLemmas
noncomputable section
namespace ArtinAllFields.BaseChange₃.Probe
open ArtinSoluble Iwasawa Fld PowerSeries Expansion
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {φ : F.G → ℤ_[p]}

def iwasawaModPEquivPowerSeries : Iwasawa (ZMod p) (Multiplicative (Unit → ℤ_[p])) ≃ₐ[ZMod p] (ZMod p)⟦X⟧ := coords (p := p) (ZMod p) (.refl _)

def pw : AddChar ℤ_[p] (ZMod p)⟦X⟧ where
  toFun a := iwasawaModPEquivPowerSeries (of _ (.ofAdd fun _ => a))
  map_zero_eq_one' := (congrArg iwasawaModPEquivPowerSeries (map_one (of (ZMod p)))).trans (map_one _)
  map_add_eq_mul' a b := by rw [← map_mul, ← map_mul]; rfl

theorem padicPower_one : pw (1 : ℤ_[p]) = 1 + X := coords_of_basis (p := p) (A := ZMod p) (.refl _) ()
@[simp] theorem constantCoeff_padicPower (a : ℤ_[p]) : constantCoeff (pw a) = 1 := (constantCoeff_coords ..).trans (by simp)
theorem charP : CharP (ZMod p)⟦X⟧ p := charP_of_injective_algebraMap' (ZMod p) p
theorem p_eq : (p : (ZMod p)⟦X⟧) = 0 := charP.cast_eq_zero
theorem pw_natCast_mul₂ (n : ℕ) (a : ℤ_[p]) : pw ((n : ℤ_[p]) * a) = pw a ^ n := by rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
theorem frobenius_pw_pow_mul_sub_one (n : ℕ) (a : ℤ_[p]) : pw ((p : ℤ_[p]) ^ n * a) - 1 = (pw a - 1) ^ p ^ n := by
  have := charP (p := p)
  rw [sub_pow_char_pow, ← pw_natCast_mul₂]; simp

theorem toZMod_eq_zero {a : ℤ_[p]} : PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem lead_pw_sub_one (a : ℤ_[p]) : Lead 1 (pw a - 1) (PadicInt.toZMod a) := by
  obtain ⟨n, hn⟩ := ZMod.natCast_zmod_surjective (PadicInt.toZMod a)
  obtain ⟨b, hb⟩ := (toZMod_eq_zero (p := p) (a := a - n * 1)).1 (by simp [hn])
  convert Lead.one (a := pw a - 1) (by simp) using 1
  rw [← hn, sub_eq_iff_eq_add.1 hb, AddChar.map_add_eq_mul, pw_natCast_mul₂, pw_natCast_mul₂]
  simp [coeff_one_mul, coeff_one_pow, padicPower_one]

theorem lead_pw_pow_mul_sub_one (n : ℕ) (a : ℤ_[p]) : Lead (p ^ n) (pw ((p : ℤ_[p]) ^ n * a) - 1) (PadicInt.toZMod a) := by
  simpa [frobenius_pw_pow_mul_sub_one] using (lead_pw_sub_one a).pow (p ^ n)

theorem dvd_of_lead {n c} {f : (ZMod p)⟦X⟧} (h : Lead n f c) : X ^ n ∣ f := h.imp fun _ h => h.1
theorem lead_dvd {n c} {f : (ZMod p)⟦X⟧} (h : Lead n f c) (hc : c ≠ 0) : f ∣ X ^ n := by
  obtain ⟨b, rfl, rfl⟩ := h
  exact (isUnit_iff_constantCoeff.2 hc.isUnit).mul_right_dvd.2 dvd_rfl
theorem X_dvd_pw_sub_one (a : ℤ_[p]) : X ∣ pw a - 1 := by simpa using dvd_of_lead (lead_pw_sub_one a)
theorem X_pow_dvd {a b : ℕ} : (X : (ZMod p)⟦X⟧) ^ a ∣ X ^ b ↔ a ≤ b := pow_dvd_pow_iff X_ne_zero X_irreducible.1

theorem hom_pow (h : φ ∈ S.homs ℤ_[p]) (g) (n : ℕ) : φ (g ^ n) = n * φ g := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h; simp [hf]
theorem hom_inv (h : φ ∈ S.homs ℤ_[p]) (g) : φ g⁻¹ = - φ g := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h; simp [hf]
theorem hom_tors (h : φ ∈ S.homs ℤ_[p]) {g} (hg : IsOfFinOrder (S.toCl g)) : φ g = 0 := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
  obtain ⟨n, a, b⟩ := hg.exists_pow_eq_one
  simpa [hf, a.ne'] using congrArg (fun c => (f c).toAdd) b
theorem bar_mem (h : φ ∈ S.homs ℤ_[p]) : bar φ ∈ S.homs (ZMod p) := ⟨by simp [bar, h.1], fun g hg => by simp [bar, h.2 g hg]⟩

section
variable {A : Type} [CommRing A] (y : S.Λ →+* A)

theorem J_le {t : A} {e : F.Prime → ℕ} (h : ∀ v ∈ S.primes, ∀ g : F.G, ↑g ∈ v.place.D → t ^ e v ∣ y (of _ (S.toCl g)) - 1) :
    S.J ℤ_[p] ≤ (Ideal.span {t ^ ∑ v ∈ S.primes, e v}).comap y := by
  rw [← Ideal.map_le_iff_le_comap, ← Finset.prod_pow_eq_pow_sum, ← Ideal.prod_span_singleton]
  refine (map_prod (Ideal.mapHom y) _ _).le.trans (Finset.prod_le_prod' fun v hv => Ideal.map_le_iff_le_comap.2 (augIdeal_le.2 ?_))
  rintro _ ⟨a, rfl⟩
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ a
  beta_reduce
  rw [← cl_coe, ← S.loc_place, S.artin_loc (S.mem_primes.1 hv) ⟨g, g.2.2⟩ g.2.1, Ideal.mem_comap, Ideal.mem_span_singleton, map_sub, map_one]
  exact h v hv _ g.2.1

theorem aug_le {t : A} (h : ∀ g, t ∣ y (of _ (S.toCl g)) - 1) : (augIdeal ℤ_[p] Set.univ).map y ≤ Ideal.span {t} :=
  Ideal.map_le_iff_le_comap.2 (augIdeal_le.2 ((toCl_surjective _ _).forall.2 fun g _ => by
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, map_sub, map_one]; exact h g))

theorem tors_le (h0 : (p : A) = 0) (h : ∀ g, IsOfFinOrder (S.toCl g) → y (of _ (S.toCl g)) = 1) (I : Ideal A) :
    Ideal.span {(p : S.Λ)} ⊔ tors ℤ_[p] S.LevelClassGroup ≤ I.comap y :=
  sup_le (by simp [h0]) (augIdeal_le.2 ((toCl_surjective _ _).forall.2 fun g hg => by simp [h g hg]))

theorem l2_of_not_dvd {t : A} (h0 : (p : A) = 0) (h1 : ∀ g, IsOfFinOrder (S.toCl g) → y (of _ (S.toCl g)) = 1)
    (h2 : ∀ g, t ∣ y (of _ (S.toCl g)) - 1) (h : ¬ t ^ (S.primes.card - 1) ∣ y S.zeta) : S.L2 := fun c => by
  refine h (Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 (sup_le (tors_le y h0 h1 _) ?_ c)))
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow, ← Ideal.span_singleton_pow]
  exact Ideal.pow_right_mono (aug_le y h2) _
end

structure IsArc (φ : F.G → ℤ_[p]) (x : S.Λ →+* (ZMod p)⟦X⟧) : Prop where
  hom : φ ∈ S.homs ℤ_[p]
  onto : bar φ ≠ 0
  eq : ∀ g, x (of _ (S.toCl g)) = pw (φ g)
  surj : Function.Surjective x
  ker : RingHom.ker x = arcIdeal S φ

theorem surjective (h : φ ∈ S.homs ℤ_[p]) (h0 : bar φ ≠ 0) : Function.Surjective φ := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  have u : IsUnit (φ g) := by_contra fun c => hg (PadicInt.ker_toZMod.ge c)
  intro a
  obtain ⟨b, rfl⟩ := u.dvd (a := a)
  exact PadicInt.denseRange_natCast.induction_on (p := fun b => φ g * b ∈ Set.range φ) b
    ((isCompact_range (S.mem_homs_padic.1 h).2.1).isClosed.preimage (by fun_prop)) fun n => ⟨g ^ n, by rw [hom_pow h, mul_comm]⟩

theorem exists_arc (h : φ ∈ S.homs ℤ_[p]) (h0 : bar φ ≠ 0) : ∃ x : S.Λ →+* _, IsArc φ x := by
  obtain ⟨π, e⟩ : ∃ π : S.LevelClassGroup →ₜ* Multiplicative (Unit → ℤ_[p]), ∀ g, π (S.toCl g) = .ofAdd fun _ => φ g := by
    obtain ⟨f, hf⟩ := S.mem_homs_iff.1 h
    let f' := (Pi.constAddMonoidHom Unit ℤ_[p]).toMultiplicative.comp f
    exact ⟨⟨f', IsFiniteZpModule.continuous f'⟩, fun g => by rw [hf]; rfl⟩
  have s : Function.Surjective (push ℤ_[p] π) := push_surjective fun a =>
    let ⟨g, hg⟩ := surjective h h0 (a.toAdd ()); ⟨S.toCl g, by rw [e, hg]; rfl⟩
  have k : {c | π c = 1} = S.toCl '' {g | φ g = 0} := by
    rw [← Set.image_preimage_eq {c | π c = 1} (toCl_surjective F.G S.set)]
    congr 1; ext g; simp [e, funext_iff]
  refine ⟨iwasawaModPEquivPowerSeries.toAlgHom.toRingHom.comp ((mapCoeff _ PadicInt.toZMod).comp (push ℤ_[p] π).toRingHom), h, h0, fun g => by simp [e, pw],
    iwasawaModPEquivPowerSeries.surjective.comp ((mapCoeff_surjective (ZMod.ringHom_surjective _)).comp s), ?_⟩
  rw [RingHom.ker_comp_of_injective _ (by exact iwasawaModPEquivPowerSeries.injective), ← RingHom.comap_ker, ker_mapCoeff _ (IsNoetherian.noetherian _), arcIdeal, ← k, ← ker_push]
  refine .trans (congrArg (Ideal.comap (push ℤ_[p] π)) ?_) (Ideal.comap_map_of_surjective' _ s _)
  simp [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.map_span]

namespace IsArc
variable {x : S.Λ →+* (ZMod p)⟦X⟧} (a : IsArc φ x)
include a

theorem sup_eq : arcIdeal S φ ⊔ augIdeal ℤ_[p] Set.univ ^ 2 * Ideal.span {S.zeta} = (Ideal.span {X ^ 2 * x S.zeta}).comap x := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 a.onto
  have : (augIdeal ℤ_[p] Set.univ).map x = Ideal.span {X} := (aug_le x fun g => a.eq g ▸ X_dvd_pw_sub_one _).antisymm <|
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_of_dvd _ (by simpa [a.eq] using lead_dvd (lead_pw_sub_one (φ g)) hg)
      (Ideal.mem_map_of_mem x (of_sub_one_mem_augIdeal (Set.mem_univ (S.toCl g)))))
  rw [← a.ker, sup_comm, ← Ideal.comap_map_of_surjective' _ a.surj, Ideal.map_mul, Ideal.map_pow, this, Ideal.map_span, Set.image_singleton,
    Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]

theorem hasBoundedZetaOrder_of_not_dvd (k : F.Prime → ℕ) (hk : ∀ v ∈ S.primes, ∀ g : F.G, ↑g ∈ v.place.D → (p : ℤ_[p]) ^ k v ∣ φ g)
    (h : ¬ X ^ (∑ v ∈ S.primes, p ^ k v - 1) ∣ x S.zeta) : HasBoundedZetaOrder S φ := by
  have z : x S.zeta ≠ 0 := fun e => h (e ▸ dvd_zero _)
  refine ⟨a.hom, a.onto, a.ker ▸ z, (J_le x (t := X) (e := fun v => p ^ k v) fun v hv g hg => ?_).trans ?_⟩
  · obtain ⟨b, hb⟩ := hk v hv g hg
    rw [a.eq, hb]; exact dvd_of_lead (lead_pw_pow_mul_sub_one _ _)
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.associated_pow_irreducible z X_irreducible
  rw [hr.dvd_iff_dvd_right, X_pow_dvd] at h
  rw [a.sup_eq]
  refine Ideal.comap_mono (Ideal.span_singleton_le_span_singleton.2 ((mul_dvd_mul_left _ hr.dvd).trans ?_))
  rw [← pow_add, X_pow_dvd]; omega

theorem exists_orders (h : HasBoundedZetaOrder S φ) : ∃ k : F.Prime → ℕ, (∀ (w : Place p) (g : F.G), ↑g ∈ w.D → (p : ℤ_[p]) ^ k (F.prime w) ∣ φ g) ∧
    ¬ X ^ (∑ v ∈ S.primes, p ^ k v - 1) ∣ x S.zeta := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := x S.zeta) (fun e => h.notMem (a.ker.le e)) X_irreducible
  have key (N : ℕ) (v : F.Prime) : ∃ k, (∀ w, F.prime w = v → ∀ g : F.G, ↑g ∈ w.D → (p : ℤ_[p]) ^ k ∣ φ g) ∧
      (k < N → v ∈ S.primes → X ^ p ^ k ∈ (augIdeal ℤ_[p] (Set.range fun h => S.art (S.incl v h))).map x) := by
    by_contra! c
    have all (k : ℕ) : ∀ w, F.prime w = v → ∀ g : F.G, ↑g ∈ w.D → (p : ℤ_[p]) ^ k ∣ φ g := by
      induction k with
      | zero => simp
      | succ k ih =>
        rintro w rfl g hg
        obtain ⟨b, hb⟩ := ih w rfl g hg
        obtain ⟨-, hv, c⟩ := c k ih
        rw [hb, pow_succ]
        refine mul_dvd_mul_left _ (toZMod_eq_zero.1 (by_contra fun e => c (Ideal.mem_of_dvd _ (lead_dvd (lead_pw_pow_mul_sub_one k b) e) ?_)))
        rw [← hb, ← a.eq, ← map_one x, ← map_sub]
        exact Ideal.mem_map_of_mem x (of_sub_one_mem_augIdeal ⟨_, S.artin_loc (S.prime_mem_primes.1 hv) g hg⟩)
    exact (c N (all N)).1.false
  choose k h1 h2 using key (r + 2)
  refine ⟨k, fun w => h1 _ w rfl, fun c => ?_⟩
  rw [hr.dvd_iff_dvd_right, X_pow_dvd] at c
  have m : ∏ v ∈ S.primes, X ^ p ^ k v ∈ (S.J ℤ_[p]).map x := (map_prod (Ideal.mapHom x) _ _).ge (Ideal.prod_mem_prod fun v hv => h2 v (by
    have := (Nat.lt_pow_self hp.1.one_lt).trans_le (Finset.single_le_sum (f := fun v => p ^ k v) (by simp) hv); omega) hv)
  have := (mul_dvd_mul_left _ hr.symm.dvd).trans (Ideal.mem_span_singleton.1 (Ideal.map_le_iff_le_comap.2 (h.le.trans a.sup_eq.le) m))
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add, X_pow_dvd] at this
  omega
end IsArc
end ArtinAllFields.BaseChange₃.Probe
