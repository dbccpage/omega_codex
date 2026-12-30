import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Lemmas
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.GroupRing
noncomputable section
namespace ArtinSoluble.G.Descent
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}
open PlaceDescent
variable [Fintype ι] [DecidableEq ι] {Δ : Type} [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]

structure Quo (L L' : LimitField p) (Δ : Type) [CommGroup Δ] where
  γ : L.toSubgroup →* Δ
  s : Δ → L.toSubgroup
  le : L' ≤ L
  ker : ∀ g, γ g = 1 ↔ (g : 𝔾 p) ∈ L'
  sec : ∀ d, γ (s d) = d
  pGroup : IsPGroup p Δ

namespace Quo
variable (Q : Quo L L' Δ)

include Q in
theorem card : L'.toSubgroup.relIndex L = Fintype.card Δ := by
  rw [Subgroup.relIndex, show L'.toSubgroup.subgroupOf L = Q.γ.ker from Subgroup.ext fun g => (Q.ker g).symm, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfRightInverse Q.γ Q.s Q.sec).toEquiv

include Q in
theorem pPow : ∃ k, L'.toSubgroup.relIndex L = p ^ k := by simpa [Q.card] using IsPGroup.iff_card.1 Q.pGroup

include Q in
theorem galois : IsGaloisExt L.toSubgroup L' := ⟨Q.le, fun g hg x hx =>
  (Q.ker (⟨g, hg⟩ * ⟨x, Q.le hx⟩ * ⟨g, hg⟩⁻¹)).1 (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact (Q.ker _).2 hx)⟩

theorem smul_mem {a b : L.toSubgroup} (h : Q.γ a = Q.γ b) (v : Place p) : (a : 𝔾 p) • v ∈ ((b : 𝔾 p) • v).prime L' :=
  ⟨_, (Q.ker (a * b⁻¹)).1 (by simp [h]), by simp [mul_smul]⟩

def places (w : ι → Place p) (a : ι × Δ) : Place p := (Q.s a.2 : 𝔾 p) • w a.1

theorem above (d : Distinct L w) (sp : ∀ i, (w i).Split L L') : Over L L' w (Q.places w) Prod.fst where
  lower := d
  upper := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain rfl := d i j (mem_prime_trans (mem_prime_symm (smul_mem_prime (Q.s b).2 _)) (mem_prime_trans (mem_prime_of_le Q.le h) (smul_mem_prime (Q.s a).2 _)))
    obtain ⟨x, hx, e⟩ := h
    lift x to L.toSubgroup using Q.le hx
    have := (Q.ker ((Q.s b)⁻¹ * x * Q.s a)).2 (sp i ⟨Place.mem_D.2 (by
      simpa only [places, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff] using e), Subtype.property _⟩)
    simp only [map_mul, map_inv, Q.sec, (Q.ker x).2 hx, mul_one, inv_mul_eq_one] at this
    rw [this]
  mem a := smul_mem_prime (Q.s a.2).2 _
  surj := by rintro i _ ⟨g, hg, rfl⟩; exact ⟨(i, Q.γ ⟨g, hg⟩), Q.smul_mem (Q.sec _).symm _⟩

theorem isInv {N : Matrix (ι × Δ) (ι × Δ) B} (h : Invariant L L' (Q.places w) N) : IsInv N := fun i j d a b => by
  have this (i a) : (Q.s d : 𝔾 p) • Q.places w (i, a) ∈ (Q.places w (i, d * a)).prime L' := by
    rw [places, places, ← mul_smul]; exact Q.smul_mem (a := Q.s d * Q.s a) (by simp [Q.sec]) _
  exact h _ (Q.s d).2 _ _ _ _ (this i a) (this j b)

theorem push_invariant (r : RealExt D L'' L') (le : L ≤ L'') {N : Matrix (ι × Δ) (ι × Δ) B} (h : Invariant L'' L' (Q.places w) N) :
    Invariant L'' L w (push N) := fun g hg a b a' b' h1 h2 => by
  have key {a a'} (m : g • w a ∈ (w a').prime L) : ∃ x, ∀ d, g • Q.places w (a, d) ∈ (Q.places w (a', x * d)).prime L' := by
    obtain ⟨x, hx, e⟩ := m
    lift x to L.toSubgroup using hx
    exact ⟨Q.γ x, fun d => mem_prime_trans ⟨_, r.comm g hg _ (le (Q.s d).2), by simp [mul_smul, e, places]⟩
      (Q.smul_mem (a := Q.s d * x) (by simp [Q.sec, mul_comm]) (w a'))⟩
  obtain ⟨x, hx⟩ := key h1
  obtain ⟨y, hy⟩ := key h2
  exact (Fintype.sum_equiv (Equiv.mulLeft (x⁻¹ * y)) _ _ fun d => by
    rw [← h g hg _ _ _ _ (hx 1) (hy d), (Q.isInv fun g hg => h g (le hg)).eq]; simp [mul_assoc]).symm

open Classical in
def chr (ν : Δ →* C.Oˣ) : C.UnitValuedFunctions := fun g => if h : g ∈ L.toSubgroup then ν (Q.γ ⟨g, h⟩) else 1

theorem chr_coe (ν : Δ →* C.Oˣ) (g : L.toSubgroup) : Q.chr ν g = ν (Q.γ g) := dif_pos g.2

instance : Fintype (Δ →* C.Oˣ) := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos.ne'))

theorem dual (h : Reached D L) (h' : Reached D L') : C.Dual L L' Q.chr where
  lower := h
  upper := h'
  le := Q.le
  degree := .inr Q.pPow
  card := by simpa [Q.card] using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Δ C.O
  mul ν g hg k hk := by
    lift g to L.toSubgroup using hg
    lift k to L.toSubgroup using hk
    simp only [← Subgroup.coe_mul, chr_coe, map_mul]
  triv ν g hg := by rw [Q.chr_coe ν ⟨g, Q.le hg⟩, (Q.ker _).2 hg, map_one]
  inj ν μ e := MonoidHom.ext fun d => by simpa only [chr_coe, Q.sec] using e _ (Q.s d).2

theorem sum_at (a : MonoidAlgebra C.O Δ) : ∑ ν, at' ν a = Fintype.card (Δ →* C.Oˣ) * a.coeff 1 := by
  simp only [at_apply]
  rw [Finset.sum_comm, Fintype.sum_eq_single 1]; · simp
  intro d hd
  obtain ⟨ν, h⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Δ C.O hd
  rw [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (sum_hom_units_eq_zero ((Units.coeHom C.O).comp (MonoidHom.eval d)) fun e => h (Units.ext congr($e ν)))

theorem isArtinSituation (h : C.Passes L χ w) (hL : Reached D L') (d : Distinct L w) (sp : ∀ i, (w i).Split L L') (m : C.MovesOn L L' χ) :
    C.IsArtinFormalismSituation L L' Q.chr χ w (Q.places w) Prod.fst :=
  ⟨Q.dual h.reg.reached hL, Q.above d sp, h.twist.isChar, m,
    (Q.dual h.reg.reached hL).reg h.twist.isChar m h.reg fun a b => (not_Kω Q.pPow a b).elim,
    fun a => through_up h.reg Q.le ((Q.above d sp).mem a) (h.through _)
      (I_le_prime Q.galois ((Q.above d sp).mem a) (I_le_of_split (sp _) (h.through _).unram))⟩

theorem tower [IsCyclic Δ] (h : C.Passes L χ w) (hL : Reached D L') (d : Distinct L w) (sp : ∀ i, (w i).Split L L') (m : C.MovesOn L L' χ) (e)
    (z : ∀ i, C.A L χ w e {i} = 0) {ν : Δ →* C.Oˣ} (hν : ∀ d, ν d ^ p = 1) (hη : ∀ g : L.toSubgroup, η g = ν (Q.γ g))
    (st : ∀ i, C.A L (χ * η) w e {i} ∣ C.ζ - 1) : ∃ a, Tower a (C.A L' χ (Q.places w) e) ∧ ∀ J, at' 1 (a J) = C.A L χ w e J := by
  have H := Q.isArtinSituation h hL d sp m
  have rg := (H.dual.reg_iff H.isChar m).1 H.reg
  have this (J) : ∃ a : MonoidAlgebra C.O Δ, (J = ∅ → a = 1) ∧ ∀ μ, at' μ a = C.A L (χ * Q.chr μ) w e J := by
    obtain rfl | n := eq_or_ne J ∅
    · exact ⟨1, fun _ => rfl, fun μ => by rw [(rg μ).A_empty, map_one]⟩
    obtain ⟨a, ha⟩ := h.reg.exists_groupRing Q.pGroup Q.γ (fun g => (Q.ker g).2) m (fun i => ⟨h.through i, sp i⟩) e J
    exact ⟨ofFun a, fun e => (n e).elim, fun μ => (at_apply _ _).trans (ha μ _ (Q.chr_coe μ)).symm⟩
  choose a a1 ha using this
  have val (μ : Δ →* C.Oˣ) (ψ : C.UnitValuedFunctions) (hψ : ∀ g : L.toSubgroup, ψ g = χ g * μ (Q.γ g)) (J) : at' μ (a J) = C.A L ψ w e J := by
    rw [ha, Ctx.A, Ctx.A, Ctx.coef_congr (χ' := ψ) fun g hg => by rw [hψ ⟨g, hg⟩, ← chr_coe]; rfl]
  have v1 := val 1 χ (by simp)
  refine ⟨a, ⟨a1 _ rfl, H.reg.A_empty _ _, fun i n => ?_, fun q => ?_⟩, v1⟩
  · have := H.deriv (MvPowerSeries.C (σ := ι)) e MvPowerSeries.X (isUnit_ev Prod.fst (H.reg.A_empty _ _)) (a := (i, 1)) (sp i)
    have dn (μ) (t : ι → MvPowerSeries ι C.O) : C.down L L' (χ * Q.chr μ) w t = t := funext fun i => by
      rw [Ctx.down, if_pos, deg_eq_one.2 (sp i), Nat.cast_one, one_mul]
      exact ((h.through i).mul_iff h.reg.reached.le_K (H.dual.isFin μ).1).2 fun g a b => H.dual.triv μ g (sp i ⟨a, b⟩)
    replace := congrArg (MvPowerSeries.coeff n) this
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, map_sum] at this
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Eq.trans ?_ this.symm)
    rw [← sum_at]
    refine Finset.sum_congr rfl fun μ _ => (map_coeff_logDeriv (at' μ).toRingHom id (a1 _ rfl) i n).trans ?_
    simp only [dn, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ha]; rfl
  obtain ⟨δ, hδ⟩ := IsCyclic.exists_monoid_generator (α := Δ)
  obtain ⟨u, hu⟩ := dvd_sub_aug hδ (a {q})
  rw [v1, z, map_zero, sub_zero] at hu
  refine ⟨δ, u, hδ, ?_, hu⟩
  have s := st q
  rw [← val ν _ (by simp [hη]), hu, map_mul] at s
  have : IsUnit (at' ν u) := isUnit_of_dvd_one ((mul_dvd_mul_iff_left (ζ_ne C)).1 (by
    rw [mul_one]; exact (mul_dvd_mul_right (by simpa [at'] using ζ_dvd (hν δ)) _).trans s))
  simpa [C.isUnit_iff, at_apply, red_root' (hν _)] using this

theorem factors (mul : ∀ g ∈ L, ∀ x ∈ L, η (g * x) = η g * η x) (triv : ∀ g ∈ L', η g = 1) :
    ∃ ν : Δ →* C.Oˣ, ∀ g : L.toSubgroup, η g = ν (Q.γ g) :=
  ⟨_, fun g => (Q.γ.liftOfRightInverse_comp_apply Q.s Q.sec ⟨.mk' (fun g => η g) fun a b => mul _ a.2 _ b.2,
    fun g hg => triv _ ((Q.ker g).1 hg)⟩ g).symm⟩

end Quo

theorem exists_quo {A : Type} [CommGroup A] [Finite A] [IsCyclic A] (γ : L.toSubgroup →* A) (le : L' ≤ L) (ker : ∀ g, γ g = 1 ↔ (g : 𝔾 p) ∈ L')
    {k : ℕ} (hk : ∀ g, γ g ^ p ^ k = 1) : ∃ (Δ : Type) (_ : CommGroup Δ) (_ : Fintype Δ) (_ : DecidableEq Δ) (_ : Quo L L' Δ), IsCyclic Δ := by
  choose s hs using γ.rangeRestrict_surjective
  exact ⟨γ.range, inferInstance, .ofFinite _, Classical.decEq _, ⟨γ.rangeRestrict, s, le, fun g => Subtype.ext_iff.trans (ker g), hs,
    fun d => ⟨k, hs d ▸ Subtype.ext (hk _)⟩⟩, inferInstance⟩

theorem exists_cyclo (hL : L ≤ D.K) (k : ℕ) : ∃ L' : LimitField p, (∀ g, g ∈ L' ↔ g ∈ L ∧ (p : ℤ_[p]) ^ k ∣ eps p g - 1) ∧
    ∃ (Δ : Type) (_ : CommGroup Δ) (_ : Fintype Δ) (_ : DecidableEq Δ) (_ : Quo L L' Δ), IsCyclic Δ := by
  let ε : 𝔾 p →* (ZMod (p ^ k))ˣ := (Units.map (PadicInt.toZModPow k).toMonoidHom).comp (eps p).toMonoidHom
  have hε (g) : ε g = 1 ↔ (p : ℤ_[p]) ^ k ∣ eps p g - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_one]; exact Units.ext_iff
  have op : IsOpen (ε.ker : Set (𝔾 p)) := by
    rw [show (ε.ker : Set (𝔾 p)) = {g | (p : ℤ_[p]) ^ k ∣ eps p g - 1} from Set.ext hε]
    exact (Cheb.isOpen_dvd k).preimage ((Units.continuous_val.comp (eps p).continuous).sub continuous_const)
  have := ZMod.isCyclic_units_of_prime_pow p hp.out D.p_ne_two k
  refine ⟨L ⊓ ⟨ε.ker, op⟩, fun g => and_congr_right' (hε g), exists_quo (ε.comp L.toSubgroup.subtype) inf_le_left
    (fun g => (and_iff_right g.2).symm) (k := k) fun g => ?_⟩
  have h : (p : ℤ_[p]) ∣ (eps p g : ℤ_[p]) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]
    simp [D.eps_K g (hL g.2)]
  rw [MonoidHom.comp_apply, ← map_pow, hε]
  simpa using (pow_dvd_pow _ k.le_succ).trans (dvd_sub_pow_of_dvd_sub h k)

end ArtinSoluble.G.Descent
