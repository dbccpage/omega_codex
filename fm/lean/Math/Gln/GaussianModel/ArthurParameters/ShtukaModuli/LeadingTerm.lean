import Gln.GaussianModel.ArthurParameters.ShtukaModuli.IdentityTheorem

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety Monomials
open MvPowerSeries (monomial)

def Path.Along (x : Path R 𝔖) (j : Fin w.length) : Prop := x.h = 1 ∧ ∀ i ≠ j, x.μ (i : Fin _) = 1

theorem Path.Along.moves {x : Path R 𝔖} {i j} (h : x.Along j) (ne : i ≠ j) : x.moves i = 0 ∧ x.deform.moves i = .X i := by
  simp [Shtuka.moves, Path.deform, h.2 i ne, Path.coordinate]

theorem Path.Along.divisor {x : Path R 𝔖} {j} (h : x.Along j) (i) : divisor 𝔖 i x.deform = x.deform.moves i ^ (𝔊.q - 1) := by
  rw [Carrier.divisor, x.deform.hasTorus.unique Δ.res_t (hasTorus_one (by simp [Path.deform, h.1]))]; simp

@[simp] theorem Path.constantCoeff_moves (x : Path R 𝔖) (i) : (x.deform.moves i).constantCoeff = x.moves i := by rw [← x.deform_origin]; simp

variable {E : Embedding 𝔖} {g : E.P.G} {f : Path 𝔊.k 𝔖 → MvPowerSeries (Fin w.length) 𝔊.k}

variable (𝔊 w) in
def excess (e : Fin w.length → ℤ) (j : Fin w.length) (β : Fin w.length →₀ ℕ) : ℤ := ∑ i, meet 𝔊 w i j * β.erase j i + e j * ((𝔊.q - 1) * 𝔊.q : ℕ)

theorem Embedding.Takes.lead [IsDomain R] [IsLocalRing R] (formal : Germs.IsFormal E.germ g f) {x : Path R 𝔖} {v z j β} (takes : E.Takes f x v) (inner : x.Inner)
    (a : R →ₐ[𝔊.k] 𝔊.k) (moves : (x.map a).Moves 1 z) (hx : x.Along j) (hz : z.Along j) (leads : Leads j β (f z ^ 𝔊.q)) (N : ℕ) :
    ∃ (y c : MvPowerSeries (Fin w.length) R) (U t : 𝔊.kˣ),
      (∀ α : Fin w.length →₀ ℕ, (∀ i ≠ j, α i ≤ β i) → (v ^ 𝔊.q - monomial (β.erase j) 1 * (y ^ β j * c)).coeff α ∈ RingHom.ker a ^ (N - α.degree)) ∧
      a y.constantCoeff = 0 ∧ a c.constantCoeff = U * (f z ^ 𝔊.q).coeff β ∧ (z.moves j = 0 → y.constantCoeff ^ 𝔊.q ∣ x.moves j ^ 𝔊.q) ∧
      U ^ ((𝔊.q - 1) * 𝔊.q) = t ^ (-excess 𝔊 w (E.weight g) j β) ∧
      t.1 ^ (𝔊.q + 1) * z.moves j ^ ((𝔊.q - 1) * 𝔊.q) = a (x.moves j) ^ ((𝔊.q - 1) * 𝔊.q) := by
  obtain ⟨y, u, φ, p, h⟩ := x.deform.exists_classify (a.comp origin) z (one_mem _) inner.deform (by simpa only [Path.deform_chamber]) (N + 1 + (𝔊.q - 1) * 𝔊.q)
  choose zero eφ still using p
  have main := takes.classify formal zero eφ h
  have div (i) := h _ _ (isSection_divisor i)
  simp only [hx.divisor, hz.divisor, map_pow φ, ← pow_mul] at div
  clear h
  obtain ⟨π, eπ⟩ : ∃ π : (MvPowerSeries (Fin w.length) R)ˣ →* 𝔊.kˣ, ∀ u, a u.1.constantCoeff = π u := ⟨Units.map (a.toRingHom.comp MvPowerSeries.constantCoeff).toMonoidHom, fun _ => rfl⟩
  have low {s c} (e : φ s = Ideal.Quotient.mk _ c) : a c.constantCoeff = s.constantCoeff := by
    let l := Ideal.Quotient.liftₐ (RingHom.ker (a.comp (origin (σ := Fin w.length))) ^ (N + 1 + (𝔊.q - 1) * 𝔊.q)) (a.comp origin) fun _ m => Ideal.pow_le_self (by omega) m
    refine by_contra fun ne => (((MvPowerSeries.isUnit_iff_constantCoeff (φ := s - algebraMap _ _ (a c.constantCoeff))).2 ?_).map (l.comp φ)).ne_zero ?_
    · simpa [MvPowerSeries.algebraMap_apply, sub_eq_zero] using Ne.symm ne
    · rw [map_sub, AlgHom.commutes, AlgHom.comp_apply, e]; exact sub_self (a c.constantCoeff)
  have unit (i) : ∃ W : (MvPowerSeries (Fin w.length) R)ˣ, i ≠ j → .X i * W.1 = y i := (eq_or_ne i j).elim (by simp +contextual) fun ne =>
    (associated_X q_pos ((hx.moves ne).2 ▸ (still i (hz.moves ne).1).1)).imp fun _ e _ => e
  choose W eW using unit
  have char (e : Fin w.length → ℤ) : π (∏ i, u i ^ e i) = π (u j) ^ e j := by
    rw [map_prod, Fintype.prod_eq_single j, map_zpow]
    intro i ne
    have : 1 = (π (u i)).1 := by simpa [Path.deform, hz.2 i ne, hx.2 i ne, eπ] using (still i (hz.moves ne).1).2
    rw [map_zpow, Units.val_eq_one.1 this.symm, _root_.one_zpow]
  have normal (i) (ne : i ≠ j) : π (W i) ^ ((𝔊.q - 1) * 𝔊.q) = π (u j) ^ (-meet 𝔊 w i j) := by
    have := div i
    rw [(hz.moves ne).2, (hx.moves ne).2, eφ, ← eW i ne, ← map_pow, Ideal.Quotient.eq, mul_pow, mul_comm (Units.val _), ← mul_sub, MvPowerSeries.X_pow_eq] at this
    have := Ideal.pow_le_self (by rw [Finsupp.degree_single]; omega) (coeff_mem_pow (I := RingHom.ker a) this (.single i ((𝔊.q - 1) * 𝔊.q)))
    simp only [MvPowerSeries.coeff_monomial_mul, le_rfl, ite_true, tsub_self, one_mul, MvPowerSeries.coeff_zero_eq_constantCoeff, RingHom.mem_ker, map_sub,
      map_pow, eπ, char, sub_eq_zero] at this
    exact Units.ext this
  obtain ⟨s, es, th⟩ := leads.exists
  obtain ⟨c, ec⟩ := Ideal.Quotient.mk_surjective (φ s)
  refine ⟨y j, ((∏ i, W i ^ β.erase j i) / ∏ i, u i ^ E.weight g i).1 * c, π ((∏ i, W i ^ β.erase j i) / ∏ i, u i ^ E.weight g i), π (u j), fun α l => ?_, zero j,
    by rw [map_mul, map_mul, eπ, low ec.symm, es], fun p => ?_, ?_, ?_⟩
  · obtain ⟨b, mb, eb⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (thick_le (I := ((thick R j β).map (Ideal.Quotient.mk _)).comap φ) (fun i ne => by
      rw [Ideal.mem_comap, map_pow, eφ, ← eW i ne, ← map_pow, mul_pow]
      exact Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ fun α l => MvPowerSeries.X_pow_dvd_iff.1 dvd_rfl _ (Nat.lt_succ_of_le (l i ne)))) th)
    have mono : φ (monomial β 1) = Ideal.Quotient.mk _ (monomial (β.erase j) 1 * (∏ i, W i ^ β.erase j i).1 * y j ^ β j) := by
      rw [monomial_eq_prod, monomial_eq_prod, ← Fintype.prod_ite_eq' j fun i => y i ^ β i, Units.coe_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, eφ, ← map_pow]; congr 1
      obtain rfl | ne := eq_or_ne i j
      exacts [by simp, by simp [ne, ← eW i ne, mul_pow]]
    generalize (∏ i, W i ^ β.erase j i) = A at mono ⊢
    generalize (∏ i, u i ^ E.weight g i) = B at main ⊢
    rw [map_sub, map_pow, map_mul, mono, main, ← ec, ← map_mul, ← map_sub, eq_comm, Ideal.Quotient.eq] at eb
    rw [← sub_zero (MvPowerSeries.coeff α _), ← Ideal.mul_mem_left _ B⁻¹.1 mb α l, ← map_sub]
    refine coeff_mem_pow (Set.mem_of_eq_of_mem ?_ (Ideal.mul_mem_left _ B⁻¹.1 (Ideal.pow_le_pow_right (m := N) (by omega) eb))) α
    rw [div_eq_mul_inv, Units.val_mul]; linear_combination -v ^ 𝔊.q * B.mul_inv
  · simpa only [map_pow, Path.constantCoeff_moves] using map_dvd MvPowerSeries.constantCoeff (still j p).1.symm.dvd
  · rw [map_div, char, map_prod, div_pow, ← Finset.prod_pow, Finset.prod_congr rfl (g := fun i => π (u j) ^ (-(meet 𝔊 w i j * β.erase j i))) fun i _ => ?_]
    · rw [excess, neg_add, _root_.zpow_add, ← Finset.sum_neg_distrib, _root_.zpow_neg, _root_.zpow_mul, zpow_natCast, div_eq_mul_inv, mul_left_inj]
      exact (map_sum (zmultiplesHom _ (Additive.ofMul (π (u j)))) _ _).symm
    · obtain rfl | ne := eq_or_ne i j
      exacts [by simp, by rw [map_pow, pow_right_comm, normal i ne, ← neg_mul, _root_.zpow_mul, zpow_natCast]]
  · have := low ((map_pow ..).trans (div j))
    simp only [map_mul, map_pow, eπ, char, Path.constantCoeff_moves] at this
    rw [← this, ← mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← _root_.zpow_add]; simp [meet, -neg_add_rev]

end ArthurParameters.Carrier
