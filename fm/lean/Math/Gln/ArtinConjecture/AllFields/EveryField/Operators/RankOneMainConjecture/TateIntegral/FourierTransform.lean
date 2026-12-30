import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.RiemannSums
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Fourier
import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.WittCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
open NumberField ArtinAllFields.Cx ArtinAllFields.Cx.Lc Filter Topology
open WithZero (exp log)
open ArtinSoluble.Z.K.Ad (val val_alg val_eq ev_idem)
open EF.Op (Stage dom move Dir)
open ArtinSoluble.L.Loc (Curve Model)
open ArtinSoluble.L.Op (Quad Witt)
variable {p : ℕ} [hp : Fact p.Prime]

def sc {R : Type} [CommRing R] : R →+* Matrix (Fin 1) (Fin 1) R := Matrix.scalar _
theorem sc_ext {R : Type} {a b : Matrix (Fin 1) (Fin 1) R} (h : a 0 0 = b 0 0) : a = b := by ext i k; rwa [i.eq_zero, k.eq_zero]
@[simp] theorem sc_apply {R : Type} [CommRing R] (x : R) : sc x 0 0 = x := rfl

section
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {v : Pl K} {l ξ : K}

theorem wild_mul {a b : ℕ} : v ∈ wild (a * b) K ↔ v ∈ wild a K ∨ v ∈ wild b K := by simp [wild, v.isPrime.mul_mem_iff_mem_or_mem]
theorem wild_cop {a b : ℕ} (h : a.Coprime b) (m : v ∈ wild a K) : v ∉ wild b K := fun n => by
  obtain ⟨x, y, c⟩ := h.cast (R := 𝓞 K)
  exact v.isPrime.one_notMem (c ▸ add_mem (Ideal.mul_mem_left _ _ m) (Ideal.mul_mem_left _ _ n))

variable (p j) in
def pt (l ξ : K) : Mat K 1 1 := idem (wild p K) • 1 + idem (wild j K) • (sc ξ)⁻¹.map (algebraMap K (Af K)) + idem (wild (p * j) K)ᶜ • (sc l).map (algebraMap K (Af K))

variable [hj : Fact j.Prime] (cop : ¬ p ∣ j)
include cop

theorem ev_pt : ev v (pt p j l ξ 0 0) = algebraMap K _ (if v ∈ wild j K then ξ⁻¹ else if v ∈ wild p K then 1 else l) := by
  have := wild_cop (v := v) (hp.out.coprime_iff_not_dvd.2 cop)
  by_cases a : v ∈ wild j K <;> by_cases b : v ∈ wild p K <;> first | exact (this b a).elim | simp [pt, ev_idem, wild_mul, a, b, ev_alg]

theorem move_pt (u : Kˣ) : move (wild p K)ᶜ (1, Units.map sc.toMonoidHom u) (pt p j l (u * ξ)) = pt p j (u * l) ξ := mat_ext fun v => sc_ext <| by
  have := wild_cop (v := v) (hp.out.coprime_iff_not_dvd.2 cop)
  simp only [move, inv_one, map_one, Units.val_one, mul_one, Matrix.map_mul, map_part, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, ev_pt cop]
  have e : ev v ((part (wild p K)ᶜ (rat (Units.map sc.toMonoidHom u))).1 0 0) = algebraMap K _ (if v ∈ wild p K then 1 else u.1) :=
    (congrFun₂ (map_part _ v _) 0 0).trans (by by_cases b : v ∈ wild p K; exacts [by simp [b], by rw [if_pos (Set.mem_compl b), if_neg b]; rfl])
  rw [map_mul, e, ev_pt cop, ← map_mul]; congr 1
  split_ifs <;> first | tauto | simp [mul_comm u.1]

theorem exists_test (l0 : l ≠ 0) (ξ0 : ξ ≠ 0) : ∃ Y, ArtinAllFields.Kron.IsTest (dom p j K 1) Y ∧ ∀ z, pt p j l (ξ * z) ∈ Y ↔ IsWildMultiple j (z - 1) := by
  let x : (Af K)ˣ := .mkOfMulEqOne (pt p j l⁻¹ ξ⁻¹ 0 0) (pt p j l ξ 0 0) (ArtinSoluble.Z.K.Ad.ev_ext fun v => by
    rw [map_mul, ev_pt cop, ev_pt cop]; split_ifs <;> simp [l0, ξ0])
  let φ : Mat K 1 1 ≃ₜ (Fin 1 → Af K) := (Homeomorph.funUnique (Fin 1) (Fin 1 → Af K)).trans (.smul x)
  let m := p * j * (p * j + 1)
  have mem {y} : φ y ∈ ArtinSoluble.Z.K.box .univ 1 (m : K) ↔ ∀ v, val v (x.1 * y 0 0 - 1) ≤ v.valuation K m :=
    ArtinSoluble.Z.K.Ad.mem_box.trans ⟨fun h v => h 0 v trivial, fun h i v _ => by rw [i.eq_zero]; exact h v⟩
  have sp {v : Pl K} := wild_cop (v := v) (a := p * j) (b := p * j + 1) (by simp)
  refine ⟨φ ⁻¹' ArtinSoluble.Z.K.box .univ 1 (m : K), ⟨φ.isCompact_preimage.2 (ArtinSoluble.Z.K.Ad.isCompact_box _ _),
    (ArtinSoluble.Z.K.Ad.isClopen_box _ _ (NeZero.ne _)).2.preimage φ.continuous, fun y h => ?_⟩, fun z => mem.trans ?_⟩
  · have k v (w : v ∈ wild m K) : ev v y.det ≠ 0 := fun z => by
      rw [Matrix.det_fin_one] at z
      simpa [val_eq, z] using (mem.1 h v).trans_lt (mem_wild.1 w)
    obtain ⟨q, pr, c, e⟩ := Nat.exists_prime_and_dvd (n := p * j + 1) (by simp [hp.out.ne_zero, hj.out.ne_zero])
    have := Fact.mk pr
    obtain ⟨v, w⟩ := EpsilonCharacter.wild_nonempty q K
    have w : v ∈ wild (p * j + 1) K := e ▸ wild_mul.2 (.inl w)
    exact ⟨fun v w => k v (wild_mul.2 (.inl w)), v, (sp · w), k v (wild_mul.2 (.inr w))⟩
  have inv {z : K} (h : IsWildMultiple j (z - 1)) : IsWildMultiple j (z⁻¹ - 1) := fun v m => by
    have u := h.un fun _ _ => map_one _
    rw [← one_div, div_sub_one u.ne, map_div₀, u v m, div_one]; exact h.symm v m
  refine .trans (b := IsWildMultiple j (z⁻¹ - 1)) (forall_congr' fun v => ?_) ⟨fun h => by simpa using inv h, inv⟩
  rw [val_of_ev (a := if v ∈ wild j K then z⁻¹ - 1 else 0) (by
    rw [map_sub, map_mul, Units.val_mkOfMulEqOne, ev_pt cop, ev_pt cop, mul_inv]; split_ifs <;> simp [l0, ξ0])]
  split_ifs with w
  · simp only [m, Nat.cast_mul, map_mul, valuation_tame (sp (wild_mul.2 (.inr w))), valuation_tame (wild_cop (hp.out.coprime_iff_not_dvd.2 cop).symm w), one_mul, mul_one, w, true_implies]
  simp [w]

omit hj in
theorem isUnit_j (R : Type) [CommRing R] [IsLocalRing R] [ArtinSoluble.PComplete p R] : IsUnit (j : R) := by
  obtain ⟨x, y, c⟩ := (hp.out.coprime_iff_not_dvd.2 cop).cast (R := R)
  exact isUnit_of_mul_isUnit_right ((IsLocalRing.isUnit_or_isUnit_of_add_one c).resolve_left fun u => ArtinSoluble.PComplete.mem_maximalIdeal p R (isUnit_of_mul_isUnit_right u))

variable (j) in
def four (e : AddChar ℚ (Witt p)) (Y : Set (Mat K 1 1)) (l : K) : Witt p := Classical.epsilon fun w => ∀ᶠ m : ℕ in atTop, (w : ℂ_[p]) =
  ∑ c : Dir K 1 1 → Fin (j ^ (2 * m)),
    let ξ : Matrix (Fin 1) (Fin 1) K := ∑ d, ((c d : ℕ) / (j : ℚ) ^ m) • Matrix.single d.1 d.2.1 (integralBasis K d.2.2)
    if idem (wild p K) • 1 + idem (wild j K) • ξ⁻¹.map (algebraMap K (Af K)) + idem (wild (p * j) K)ᶜ • (sc l).map (algebraMap K (Af K)) ∈ Y then
      (j : ℂ_[p]) ^ ((1 : ℕ) * padicValRat j (Algebra.norm ℚ ξ.det) - m * Fintype.card (Dir K 1 1)) * e (Algebra.trace ℚ K (ξ * sc l).trace) else 0

variable {e : AddChar ℚ (Witt p)} {Y : Set (Mat K 1 1)}
def dirs : Dir K 1 1 ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K) := (Equiv.uniqueProd _ _).trans (Equiv.uniqueProd _ _)

omit cop in
theorem four_eq : four j e Y l = Classical.epsilon fun w : Witt p => ∀ᶠ m : ℕ in atTop, (w : ℂ_[p]) = ∑ c : Dir K 1 1 → Fin (j ^ (2 * m)),
    if pt p j l (node dirs c) ∈ Y then (j : ℂ_[p]) ^ (padicValRat j (Algebra.norm ℚ (node dirs c)) - m * Fintype.card (Dir K 1 1)) * tr e (node dirs c * l) else 0 := by
  have (m : ℕ) (c : Dir K 1 1 → Fin (j ^ (2 * m))) : ∑ d, ((c d : ℕ) / (j : ℚ) ^ m) • Matrix.single d.1 d.2.1 (integralBasis K d.2.2) = sc (node dirs c) := sc_ext <| by
    rw [Matrix.sum_apply, sc_apply]
    exact Finset.sum_congr rfl fun d _ => by rw [d.1.eq_zero, d.2.1.eq_zero]; rfl
  simp only [four, this, ← map_mul sc, Matrix.det_fin_one, Matrix.trace_fin_one, sc_apply, Nat.cast_one, one_mul]; rfl

theorem four_one (he : ∀ x, e x = 1 ↔ ¬ j ∣ x.den) (h : ∀ z, pt p j l z ∈ Y ↔ IsWildMultiple j (z - 1)) :
    j ^ Module.finrank ℤ (𝓞 K) * four j e Y l = if Perp e (j * l) then tr e l else 0 := by
  obtain ⟨w, hw⟩ := ((isUnit_j cop (Witt p)).pow (Fintype.card (Dir K 1 1))).dvd (a := if Perp e (j * l) then tr e l else 0)
  have un {s : ℕ → ℂ_[p]} (k : ∀ᶠ m in atTop, (w : ℂ_[p]) = s m) : (Classical.epsilon fun w : Witt p => ∀ᶠ m in atTop, (w : ℂ_[p]) = s m) = w := by
    obtain ⟨m, a, b⟩ := ((Classical.epsilon_spec (p := fun w : Witt p => ∀ᶠ m in atTop, (w : ℂ_[p]) = s m) ⟨w, k⟩).and k).exists
    exact Subtype.ext (a.trans b.symm)
  rw [four_eq, un, hw, Module.finrank_eq_card_chooseBasisIndex, Fintype.card_congr dirs]
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  filter_upwards [sum_nodes dirs he l] with m k
  have k := congrArg (Witt p).subtype k.symm
  rw [hw, ← mul_assoc, ← mul_pow, ← pow_succ, ← pow_mul, map_mul, map_pow, map_natCast, ← eq_inv_mul_iff_mul_eq₀ (NeZero.ne _), map_sum, Finset.mul_sum] at k
  refine k.trans (Finset.sum_congr rfl fun c _ => ?_)
  rw [h]; split_ifs with d
  · rw [norm_node _ d, zero_sub, ← Nat.cast_mul, zpow_neg, zpow_natCast]; rfl
  rw [map_zero, mul_zero]

theorem integ_four (he : ∀ x, e x = 1 ↔ ¬ j ∣ x.den) (dist : ArtinAllFields.Kron.IsDist (dom p j K 1) fun Y => (four j e Y l : ℂ_[p]))
    (mv : ∀ Y, ArtinAllFields.Kron.IsTest (dom p j K 1) Y → ∀ u : Kˣ, four j e (move (wild p K)ᶜ (1, Units.map sc.toMonoidHom u) '' Y) (u * l) = four j e Y l)
    {b : K} (l0 : l ≠ 0) (b0 : b ≠ 0) {χ : K → ℂ_[p]} (tame : ∀ u ≠ 0, ∀ z, IsWildMultiple j (z - 1) → χ (u * z) = χ u) {F : _ → ℂ_[p]} {C}
    (h : ∀ z, F (pt p j l (b / l * z)) = if IsWildUnit j z then C * χ (b * z) else 0) :
    j ^ Module.finrank ℤ (𝓞 K) * integ (fun Y => (four j e Y l : ℂ_[p])) F = C * gs j e (Witt p).subtype χ b := by
  have n0 {u : K} (k : IsWildUnit j u) := mul_ne_zero (div_ne_zero b0 l0) k.ne
  choose! Y t hY using fun (u : K) (k : IsWildUnit j u) => exists_test cop l0 (n0 k)
  have dv {u z : K} (k : IsWildUnit j u) : IsWildMultiple j (z / u - 1) ↔ IsWildMultiple j (z - u) := forall₂_congr fun v m => by rw [div_sub_one k.ne, map_div₀, k v m, div_one]
  have key ξ : F (pt p j l ξ) = ∑ u : Res K j with IsWildUnit j (rep u), if pt p j l ξ ∈ Y (rep u) then C * χ (b * rep u) else 0 := by
    obtain ⟨z, rfl⟩ := (div_ne_zero b0 l0).isUnit.dvd (a := ξ)
    have mem {u : K} (k : IsWildUnit j u) : pt p j l (b / l * z) ∈ Y u ↔ IsWildMultiple j (z - u) := by rw [← dv k, ← hY u k, mul_assoc, mul_div_cancel₀ _ k.ne]
    rw [h, Finset.sum_filter]; split_ifs with c
    · obtain ⟨u, k⟩ := exists_rep c
      have d := (k u).2 rfl
      have n := d.symm.un c
      rw [Fintype.sum_eq_single u fun u' ne => ite_eq_right_iff.2 fun a => if_neg (by rwa [mem a, k]), if_pos n, if_pos ((mem n).2 d),
        ← tame _ (mul_ne_zero b0 n.ne) _ ((dv n).2 d), mul_assoc, mul_div_cancel₀ _ n.ne]
    exact (Finset.sum_eq_zero fun u _ => ite_eq_right_iff.2 fun a => if_neg fun m => c (((mem a).1 m).un a)).symm
  have : integ (fun Y => (four j e Y l : ℂ_[p])) F = integ (fun Y => (four j e Y l : ℂ_[p])) fun y => ∑ u : Res K j with IsWildUnit j (rep u), if y ∈ Y (rep u) then C * χ (b * rep u) else 0 :=
    finsum_congr fun w => by simp only [four_eq, Set.mem_preimage, key]
  rw [this, integ_sum dist fun u m => .ite (t _ (Finset.mem_filter.1 m).2) _, gs, Finset.ite_sum_zero, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u m => ?_
  have k := (Finset.mem_filter.1 m).2
  generalize rep u = u at k
  have one := four_one cop he (Y := move (wild p K)ᶜ (1, Units.map sc.toMonoidHom (.mk0 _ (n0 k))) '' Y u) (l := (Units.mk0 _ (n0 k)).1 * l) fun z => by
    rw [← move_pt cop, Function.Injective.mem_set_image (f := move _ _) fun a b e => (Units.mul_right_inj _).1 ((Units.mul_left_inj _).1 e)]; exact hY u k z
  obtain ⟨D⟩ := nonempty_dat K he
  have pp : Perp e (j * (b * u)) ↔ Perp e (j * b) := by rw [D.perp, D.perp]; exact forall_congr' fun v => by rw [← mul_assoc, map_mul, k v v.2, mul_one]
  rw [mv _ (t u k), Units.val_mk0, show b / l * u * l = b * u by field_simp, pp] at one
  have one := congrArg (Witt p).subtype one
  rw [map_mul, map_pow, map_natCast] at one
  rw [integ_ite (μ := fun Y => (four j e Y l : ℂ_[p])) dist.empty, smul_eq_mul, ← mul_assoc, ← Subring.subtype_apply, one]
  split_ifs; exacts [by ring, by simp]
end

variable {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} (𝔰 : Stage Q K F)

scoped instance primeJ : Fact 𝔰.j.Prime := ⟨𝔰.prime⟩

theorem fourier_sc (Y) (l : K) : 𝔰.fourier Y (sc l) = four 𝔰.j 𝔰.e Y l := rfl

theorem integ_fourier {l b : K} (l0 : l ≠ 0) (b0 : b ≠ 0) {χ : K → ℂ_[p]} (tame : ∀ u ≠ 0, ∀ z, IsWildMultiple 𝔰.j (z - 1) → χ (u * z) = χ u) {f : _ → ℂ_[p]} {C}
    (h : ∀ z, f (pt p 𝔰.j l (b / l * z)) = if IsWildUnit 𝔰.j z then C * χ (b * z) else 0) :
    𝔰.j ^ Module.finrank ℤ (𝓞 K) * integ (fun Y => (𝔰.fourier Y (sc l) : ℂ_[p])) f = C * gs 𝔰.j 𝔰.e (Witt p).subtype χ b := by
  simp only [fourier_sc]
  refine integ_four 𝔰.coprime 𝔰.ker_e (fun U V a b c => ?_) (fun Y t u => ?_) l0 b0 tame h
  · simp only [← fourier_sc, 𝔰.isDist_fourier 1 U V a b c, Pi.add_apply, Subring.coe_add]
  rw [← fourier_sc, ← fourier_sc, ← 𝔰.fourier_move t (1, Units.map sc.toMonoidHom u)]
  exact congrArg _ ((sc.map_mul _ _).trans (mul_one _).symm)

end ArtinAllFields.EF.MC.RankOneMainConjecture.RankOneTateIntegral
