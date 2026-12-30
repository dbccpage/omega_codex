import Gln.GaussianModel.ArthurParameters.ShtukaModuli.LeadingTerm

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety Monomials

structure Still (_ : Setup G 𝔊 w) where
  g : GL n (𝔊.L 𝔊.k)
  mem : g ∈ G.scheme _
  fix : 𝔊.σ g = g

theorem chain_single {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] (D : Disc Δ L) (j : Fin w.length) (m i) :
    G.chain D w (Pi.mulSingle j.1 m) i = if j < i then G.affineRootSL2 D w[j].aff m else 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain h | rfl | h := lt_trichotomy j.1 i
    exacts [by simp [chain, ih, h, h.le, h.ne], by simp [chain, ih, link], by simp [chain, ih, h.ne, h.not_gt, h.not_ge]]

theorem chain_one {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] (D : Disc Δ L) (i) : G.chain D w 1 i = 1 := by induction i <;> simp [chain, *]

theorem sigma_affineRootSL2 (a m) : 𝔊.σ (G.affineRootSL2 (𝔊.disc R) a m) = G.affineRootSL2 (𝔊.disc R) a (m.map Δ.σ) := hom_σ.generalLinearGroup_map_affineRootSL2 ..
theorem map_affineRootSL2 (f : R →ₐ[𝔊.k] S) (a m) : 𝔊.map f (G.affineRootSL2 (𝔊.disc R) a m) = G.affineRootSL2 (𝔊.disc S) a (m.map (Δ.map f)) := (Ground.hom f).generalLinearGroup_map_affineRootSL2 ..

namespace Still
variable (o : Still 𝔖) (j : Fin w.length) (c : R)

theorem near {h} (b : (𝔊.disc R).Within G.stride h) :
    ∃ γ ∈ G.points 𝔊.F.K, (𝔊.disc R).Within (3 * (G.stride * 𝔖.radius)) ((𝔊.const R γ)⁻¹ * (𝔊.map (Algebra.ofId _ R) o.g * h)) := by
  obtain ⟨γ, m, u, μ, l, i⟩ := 𝔖.joined _ o.mem ((within_of_mem (G := G) (by simp [o.fix])).mono (Nat.zero_le _))
  refine ⟨γ, m, ?_⟩
  convert ((within_map (Algebra.ofId _ R) ((G.within_chain _ u μ u.length).mul (within_of_mem i))).mul b).mono
    (c' := 3 * (G.stride * 𝔖.radius)) (by have := 𝔖.roomy; nlinarith) using 1
  simp [mul_assoc]

def path : Path 𝔊.k 𝔖 := ⟨⟨1, by simp, 1, o.g, o.mem, (o.near (R := 𝔊.k) ((within_of_mem (one_mem (G.I _))).mono (Nat.zero_le _))).imp
  fun _ p => ⟨p.1, Disc.Within.mono (by simpa using p.2) (by omega)⟩⟩, by simp [Shtuka.ch, Shtuka.rel, chain_one, o.fix]⟩

@[simp] theorem σ_map : 𝔊.σ (𝔊.map (Algebra.ofId _ R) o.g) = 𝔊.map (Algebra.ofId _ R) o.g := by rw [← Ground.map_σ, o.fix]

def line : Path R 𝔖 where
  h := 1
  mem := by simp
  μ := Pi.mulSingle j.1 (SL2.lower (Δ.teich 𝔊 c - Δ.teich 𝔊 c ^ 𝔊.q))
  frame := 𝔊.map (Algebra.ofId _ R) o.g * G.affineRootSL2 (𝔊.disc R) w[j].aff (SL2.lower (Δ.teich 𝔊 c))
  scheme := mul_mem (G.map_mem_scheme _ o.mem) (G.affineRootSL2_mem_scheme _ _ _)
  near := (o.near (G.within_affineRootSL2 ..)).imp fun _ p => ⟨p.1, p.2.mono (by omega)⟩
  frob := by simp [Shtuka.ch, Shtuka.rel, chain_single, o.fix, sigma_affineRootSL2, mul_assoc]; rw [← map_mul, ← SL2.lower_add, add_sub_cancel]

theorem along : (o.line j c).Along j := ⟨rfl, fun _ ne => Pi.mulSingle_eq_of_ne (Fin.val_ne_of_ne ne) _⟩
theorem inner : (o.line j c).Inner := o.near (G.within_affineRootSL2 ..)
theorem moves : (o.line j c).moves j = c - c ^ 𝔊.q := by simp [line, Shtuka.moves]

theorem ch (i) : (o.line j c).ch i = 𝔊.map (Algebra.ofId _ R) o.g * G.affineRootSL2 (𝔊.disc R) w[j].aff (SL2.lower (Δ.teich 𝔊 (if j < i then c else c ^ 𝔊.q))) := by
  by_cases l : j < i <;> simp [line, Shtuka.ch, Shtuka.rel, chain_single, o.fix, sigma_affineRootSL2, mul_assoc, l]
  rw [← map_mul, ← SL2.lower_add, add_sub_cancel]

theorem map_line (a : R →ₐ[𝔊.k] S) : (o.line j c).map a = o.line j (a c) :=
  Path.ext (funext fun i => by by_cases e : i = j <;> simp [line, Gal.map, e]) (by simp [line, map_affineRootSL2])

def turn (m : SL(2, 𝔊.Δ 𝔊.k)) (e : m.map Δ.σ = m) : Still 𝔖 :=
  ⟨o.g * G.affineRootSL2 (𝔊.disc _) w[j].aff m, mul_mem o.mem (G.affineRootSL2_mem_scheme _ _ _), by simp [o.fix, sigma_affineRootSL2, e]⟩

theorem line_zero : o.line j 0 = o.path := Path.ext (by simp [line, path, q_pos.ne']) (by simp [line, path])

theorem exists_path {c : 𝔊.k} (e : c ^ 𝔊.q = c) : ∃ o' : Still 𝔖, o.line j c = o'.path :=
  ⟨o.turn j (SL2.lower (Δ.teich 𝔊 c)) (by simp [e]), Path.ext (by simp [line, path, ← map_pow, e]) (by simp [line, path, turn])⟩

theorem flip {c : 𝔊.k} (ne : c ≠ 0) : (o.line j c).Moves 1 ((o.turn j _ (SL2.map_weyl _)).line j (-c⁻¹)) := fun i _ => by
  simp only [ch, turn, map_one, one_mul, Algebra.ofId_self, Ground.map_id, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [← map_inv, ← map_mul, ← map_mul, affineRootSL2_mem_iwahori_iff, ← frob_apply, ← frob_apply, map_neg, map_inv₀]
  refine (Δ.dvd_iff _).2 ?_
  simp only [SL2.mul_apply]; split <;> simp [adjugate_fin_two, ne]

end Still

theorem Path.Moves.of_eq {y z : Path 𝔊.k 𝔖} (e : y = z) : y.Moves 1 z := by simp [Moves, e]

namespace Embedding
open Polynomial
variable {E : Embedding 𝔖} {g : E.P.G} {f : Path 𝔊.k 𝔖 → MvPowerSeries (Fin w.length) 𝔊.k} (formal : Germs.IsFormal E.germ g f) {j : Fin w.length}
  {β : Fin w.length →₀ ℕ} {o : Still 𝔖} {v : MvPowerSeries (Fin w.length) 𝔊.k[X]}
include formal

theorem Takes.expand (takes : E.Takes f (o.line j X) v) {c} (leads : Leads j β (f (o.line j c) ^ 𝔊.q)) (N : ℕ) : ∃ y u : MvPowerSeries (Fin w.length) 𝔊.k⟦X⟧,
    (∀ α : Fin w.length →₀ ℕ, (∀ i ≠ j, α i ≤ β i) →
      .X ^ (N - α.degree) ∣ (taylor c ((v ^ 𝔊.q).coeff α) : 𝔊.k⟦X⟧) - (.monomial (β.erase j) 1 * (y ^ β j * u)).coeff α) ∧
    .X ∣ y.constantCoeff ∧ (.X ∣ u.constantCoeff → (f (o.line j c) ^ 𝔊.q).coeff β = 0) ∧ (c ^ 𝔊.q = c → y.constantCoeff ^ 𝔊.q ∣ .X ^ 𝔊.q) := by
  let l : 𝔊.k[X] →ₐ[𝔊.k] 𝔊.k⟦X⟧ := (coeToPowerSeries.algHom 𝔊.k).comp (taylorAlgHom c)
  have el (P) : l P = taylor c P := by simp [l]
  have eo (s : 𝔊.k⟦X⟧) : origin (k := 𝔊.k) (σ := Unit) (A := 𝔊.k) s = s.constantCoeff := rfl
  obtain ⟨y, u, U, _, p, q, r, s, -⟩ := (o.map_line j X l ▸ takes.map l).lead (R := 𝔊.k⟦X⟧) formal (o.inner ..) origin
    (.of_eq (by rw [o.map_line, eo, el]; simp)) (o.along ..) (o.along ..) leads N
  refine ⟨y, u, fun α low => ?_, PowerSeries.X_dvd_iff.2 q, fun h => by simpa using r.symm.trans (PowerSeries.X_dvd_iff.1 h), fun e => ?_⟩
  · have := Ideal.pow_right_mono (J := .span {(.X : 𝔊.k⟦X⟧)}) (fun _ h => Ideal.mem_span_singleton.2 (PowerSeries.X_dvd_iff.2 h)) _ (p α low)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_pow, map_sub] at this
    rwa [← el]
  · refine (s (by simp [o.moves, e])).trans (pow_dvd_pow_of_dvd ?_ _)
    rw [o.moves, el, ← frob_apply, show ((taylor c X : 𝔊.k[X]) : 𝔊.k⟦X⟧) = .X + .C c by simp, map_add, frob_apply, frob_apply, ← map_pow, e,
      add_sub_add_right_eq_sub, ← pow_sub_one_mul q_pos.ne', ← one_sub_mul]
    exact (PowerSeries.isUnit_iff_constantCoeff.2 (by simp [(Nat.sub_pos_of_lt 𝔊.F₀.one_lt_q).ne'])).mul_left_dvd.2 dvd_rfl

theorem Takes.coeff_eq_zero (takes : E.Takes f (o.line j X) v) (h : f o.path ^ 𝔊.q ∈ thick _ j β) : (v ^ 𝔊.q).coeff β = 0 := by
  ext N
  obtain ⟨y, u, p, q, -⟩ := takes.expand (c := 0) (β := β.update j (N + 1 + β.degree)) formal
    (o.line_zero j ▸ fun α ne l => (ne (h α fun i e => by simpa [e] using l i e)).elim) (N + 1 + β.degree)
  have := coeff_mem_pow (I := .span {.X}) (Ideal.mul_mem_left _ (.monomial (β.erase j) 1) (Ideal.mul_mem_right u _
    (Ideal.pow_mem_pow (x := y) (Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 q)) (N + 1 + β.degree)))) β
  specialize p β (by simp +contextual)
  simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, Nat.add_sub_cancel, Finsupp.erase_update_eq_erase, Finsupp.update_apply, ite_true] at this p
  simpa using PowerSeries.X_pow_dvd_iff.1 ((dvd_sub_left this).1 p) N (lt_add_one _)

theorem Takes.multiplicity (takes : E.Takes f (o.line j X) v) {c} (e : c ^ 𝔊.q = c) (leads : Leads j β (f (o.line j c) ^ 𝔊.q)) :
    (X - .C c) ^ β j ∣ (v ^ 𝔊.q).coeff (β.erase j) ∧ ((v ^ 𝔊.q).coeff (β.erase j) = 0 → (f (o.line j c) ^ 𝔊.q).coeff β = 0) := by
  obtain ⟨y, u, p, q, r, s⟩ := takes.expand formal leads (𝔊.q * β j + 1 + (β.erase j).degree)
  specialize p (β.erase j) (by simp +contextual)
  simp only [Nat.add_sub_cancel, MvPowerSeries.coeff_monomial_mul, le_rfl, ite_true, tsub_self, one_mul, MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow] at p
  refine ⟨X_sub_C_pow_dvd_iff.2 (X_pow_dvd_iff.2 ?_), fun z => r ?_⟩
  · simpa [taylor_apply] using PowerSeries.X_pow_dvd_iff.1 ((dvd_sub_left ((pow_dvd_pow_of_dvd q _).mul_right _)).1
      ((pow_dvd_pow _ (by have := @q_pos 𝔊; nlinarith)).trans p))
  · rw [z, map_zero, coe_zero, zero_sub, dvd_neg, pow_succ] at p
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ PowerSeries.X_ne_zero)).1 (p.trans (mul_dvd_mul_right
      ((pow_dvd_pow_of_dvd ((dvd_pow_self _ q_pos.ne').trans (s e)) _).trans (pow_mul ..).symm.dvd) _))

theorem zeros_le (leads : ∀ o : Still 𝔖, Leads j β (f o.path ^ 𝔊.q)) (ne : (f o.path ^ 𝔊.q).coeff β ≠ 0) : 𝔊.q * β j + excess 𝔊 w (E.weight g) j β ≤ 0 := by
  classical
  have := Fintype.ofFinite 𝔊.F₀.𝔽
  choose v takes ev using fun o : Still 𝔖 => exists_takes formal (o.line j (X : 𝔊.k[X]))
  replace ev (o : Still 𝔖) (c α) : (f (o.line j c) ^ 𝔊.q).coeff α = ((v o ^ 𝔊.q).coeff α).eval c := by
    have := ev o (aeval c)
    rw [o.map_line, aeval_X] at this
    rw [← this, ← map_pow]; rfl
  replace ne := mt ((takes o).multiplicity formal (zero_pow q_pos.ne') (o.line_zero j ▸ leads o)).2 (o.line_zero j ▸ ne)
  have lower := natDegree_le_of_dvd (Fintype.prod_dvd_of_coprime (fun _ _ h => (pairwise_coprime_X_sub_C (algebraMap 𝔊.F₀.𝔽 𝔊.k).injective h).pow) fun c =>
    have e : algebraMap 𝔊.F₀.𝔽 𝔊.k c ^ 𝔊.q = algebraMap _ _ c := by rw [← map_pow, 𝔊.F₀.pow_q]
    ((takes o).multiplicity formal e ((o.exists_path j e).elim fun o' e => e ▸ leads o')).1) ne
  rw [natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _] at lower
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card] at lower
  change 𝔊.q * _ ≤ _ at lower
  let o' := o.turn j _ (SL2.map_weyl _)
  have pos : 0 < (𝔊.q - 1) * 𝔊.q := Nat.mul_pos (Nat.sub_pos_of_lt 𝔊.F₀.one_lt_q) q_pos
  have upper := degree_le (Q := (v o' ^ 𝔊.q).coeff (β.erase j) ^ ((𝔊.q - 1) * 𝔊.q * (𝔊.q + 1)))
    (D := ((𝔊.q - 1) * 𝔊.q * (𝔊.q + 1) : ℕ) * excess 𝔊 w (E.weight g) j β) (pow_ne_zero ((𝔊.q - 1) * 𝔊.q * (𝔊.q + 1)) ne) <| by
    filter_upwards [(finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero 𝔊.k 𝔊.F₀.one_lt_q)).eventually_cofinite_notMem, Filter.eventually_cofinite_ne 0] with c irr z
    replace irr : c - c ^ 𝔊.q ≠ 0 := by simpa [sub_eq_zero, eq_comm (a := c)] using irr
    obtain ⟨y, u, U, t, p, -, q, -, r, s⟩ := (takes_self (o.line j c)).lead (β := β.erase j) formal (o.inner ..) (.id ..) (by simpa using o.flip j z) (o.along ..) (o'.along j (-c⁻¹))
      (fun α ne l => by_contra fun no => ne (by
        rw [ev, (takes o').coeff_eq_zero formal fun γ k => by_contra fun ne => no fun i => ?_, eval_zero]
        obtain rfl | e := eq_or_ne i j
        exacts [by simp, by simpa [e] using (leads o' γ ne (fun i e => (k i e).trans (by simpa [e] using l i e)) i).trans (k i e)])) (1 + (β.erase j).degree)
    replace p : ((v o ^ 𝔊.q).coeff (β.erase j)).eval c = U * ((v o' ^ 𝔊.q).coeff (β.erase j)).eval (-c⁻¹) := by
      rw [← ev, ← ev, ← q]; simpa [MvPowerSeries.coeff_monomial_mul, sub_eq_zero] using p _ fun _ _ => le_rfl
    rw [show excess 𝔊 w _ j (β.erase j) = excess 𝔊 w (E.weight g) j β by simp [excess]] at r
    rw [o.moves, o'.moves, show -c⁻¹ - (-c⁻¹) ^ 𝔊.q = (c - c ^ 𝔊.q) / c ^ (𝔊.q + 1) by rw [← frob_apply, map_neg]; simp; field_simp; ring, div_pow] at s
    generalize (𝔊.q - 1) * 𝔊.q = K at r s ⊢
    generalize excess 𝔊 w _ j β = D at r ⊢
    replace s : c ^ (K * (𝔊.q + 1)) = t.1 ^ (𝔊.q + 1) := by
      rw [AlgHom.id_apply, ← mul_div_assoc, div_eq_iff (by simp [z]), mul_comm, mul_right_inj' (pow_ne_zero _ irr)] at s; rw [s]; ring
    replace r : U.1 ^ K = (t.1 ^ D)⁻¹ := by simpa using congr(($r).1)
    rw [eval_pow, eval_pow, p, _root_.zpow_mul, zpow_natCast, s, mul_pow, pow_mul U.1, r, ← zpow_natCast t.1, zpow_comm, zpow_natCast, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ (zpow_ne_zero _ t.ne_zero), one_pow, one_mul]
  rw [natDegree_pow, Nat.cast_mul, ← mul_add] at upper
  have := nonpos_of_mul_nonpos_right upper (by positivity)
  omega

end Embedding
end ArthurParameters.Carrier
