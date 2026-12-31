import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Models

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Nodal
open Rigidity WithZero Series Point MulAction Polynomial

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}
  {P Q : Point k E} {η : E} {Δ : k[X]} {j : Coordinate k G n E} {W : Cover G n k}

theorem exists_presents_of_selfDual (hj : j.expand.range = W.fractions) (N : Finset (Point k E)) (r : Point k E → k)
    (hN : ∀ P ∈ N, j.x ∈ P.stalk 0) (hr : ∀ P ∈ N, r P ≠ 0)
    (H : ∀ f, (∀ P : Point k E, j.x ∈ P.stalk 0 → f ∈ P.stalk 0) →
      (j.expand f ∈ W.ring ↔ ∀ w, j.expand w ∈ W.ring → ∑ P ∈ N, r P * P.eval w * P.eval f = 0)) :
    ∃ X : Gluing k E, X.Presents j W := by
  classical
  have other (P : Point k E) (hP : P ∈ N) : ∃ Q ∈ N, Q ≠ P ∧ ∀ w, j.expand w ∈ W.ring → Q.eval w = P.eval w := by
    by_contra! h
    choose w a b using fun Q : N.erase P => h Q (Finset.mem_of_mem_erase Q.2) (Finset.ne_of_mem_erase Q.2)
    have mem (Q : N.erase P) : j.expand (w Q - algebraMap k E (Q.1.eval (w Q))) ∈ W.ring := by
      simpa using sub_mem (a Q) (W.ring.algebraMap_mem _)
    have := (H 1 (by simp)).1 (by simp) _ ((W.ring.comap j.expand).prod_mem (t := .univ) fun Q _ => mem Q)
    rw [Finset.sum_eq_single_of_mem P hP fun Q hQ e => ?_,
      Point.eval_prod fun R => j.mem_stalk_of_mem_ring (mem R) (hN P hP)] at this
    · exact mul_ne_zero (mul_ne_zero (hr P hP) (Finset.prod_ne_zero_iff.2 fun Q _ => by
        simpa [sub_eq_zero] using (b Q).symm)) (by simp) this
    rw [Point.eval_prod fun R => j.mem_stalk_of_mem_ring (mem R) (hN Q hQ),
      Finset.prod_eq_zero (Finset.mem_univ (⟨Q, Finset.mem_erase.2 ⟨e, hQ⟩⟩ : N.erase P)) (by simp), mul_zero, zero_mul]
  choose! σ h₁ h₂ h₃ using other
  have pair (P : Point k E) (hP : P ∈ N) : r (σ P) = -r P ∧ σ (σ P) = P := by
    obtain ⟨f, hf⟩ := j.isNonconstant.exists_values N fun Q => (if Q = P then r (σ P) else 0) - if Q = σ P then r P else 0
    have val (Q : Point k E) (hQ) := (hf Q (hN Q hQ)).2 hQ
    have hP' := h₁ P hP
    have : j.expand f ∈ W.ring := (H f fun Q e => (hf Q e).1).2 fun w hw => by
      rw [Finset.sum_congr rfl fun Q hQ => by rw [val Q hQ]]
      simp [mul_sub, hP, hP', h₃ P hP w hw]; ring
    refine ⟨by simpa [val P hP, val _ hP', h₂ P hP, (h₂ P hP).symm] using (h₃ P hP f this).symm, by_contra fun e => ?_⟩
    simpa [val _ (h₁ _ hP'), val _ hP', h₂ P hP, h₂ _ hP', e, hr P hP] using h₃ _ hP' f this
  let X : Gluing k E := ⟨fun P => if P ∈ N then σ P else P, by grind, N, by grind⟩
  refine ⟨X, hj, hN, fun f => ?_⟩
  rw [Gluing.forall_mem_regular (X := X) hN]
  have e (P : Point k E) (hP : P ∈ N) : X.partner P = σ P := by simp [X, hP]
  refine ⟨fun h => ⟨fun _ => j.mem_stalk_of_mem_ring h, fun P hP => e P hP ▸ h₃ P hP f h⟩, fun h => (H f h.1).2 fun w hw => ?_⟩
  refine Finset.sum_involution (fun P _ => σ P) (fun P hP => ?_) (fun P hP _ => h₂ P hP) h₁ fun P hP => (pair P hP).2
  rw [(pair P hP).1, h₃ P hP w hw, ← e P hP, h.2 P hP]; ring

variable (j W Δ η) in
structure Generates : Prop where
  range_eq : j.expand.range = W.fractions
  admissible : W.IsAdmissible Δ
  rootMultiplicity_le : ∀ a, Δ.rootMultiplicity a ≤ 2
  mem : j.expand η ∈ W.dualizing
  smul_eq : ∀ γ : G, γ • η = η
  dvd : ∀ p, j.expand (aeval j.x p * η) ∈ W.ring → Δ ∣ p
  invariant : ∀ w, j.expand w ∈ W.ring → (∀ γ : G, γ • w = w) → ∃ p : k[X], j.expand ((w - aeval j.x p) * η) ∈ W.ring
  generates : ∀ f ∈ W.dualizing, ∃ w, j.expand w ∈ W.ring ∧ f - j.expand (η * w) ∈ W.ring

namespace Generates

theorem of_isGenerator (H : Covers.IsGenerator W Δ (j.expand η)) (hm : Δ.Monic)
    (hΔ : Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤) (hj : j.expand.range = W.fractions) :
    Generates η Δ j W := by
  refine ⟨hj, H.isAdmissible hm, (span_derivatives_eq_top hm.ne_zero).1 hΔ, H.mem, j.expand_mem_invariants.1 H.invariant,
    by simp [j.expand_aeval, H.dvd_iff],
    fun w hw hG => by simpa [j.expand_aeval] using H.exists_sub_mul_mem hw (j.expand_mem_invariants.2 hG), fun f hf => ?_⟩
  obtain ⟨w, hw, e⟩ := H.generates f hf
  obtain ⟨w, rfl⟩ : ∃ f, j.expand f = w := hj.ge (Nodal.ring_le_fractions W hw)
  exact ⟨w, hw, by rwa [map_mul, mul_comm]⟩

variable (h : Generates η Δ j W)
include h

theorem two_mul_le (hP : j.x ∈ P.stalk 0) {l : ℤ} (hl : P.valuation η = exp l) :
    2 * l ≤ Δ.rootMultiplicity (P.eval j.x) * (P.ordDiff j.x + 1) := by
  have := h.admissible.poly_mul_mem (Submodule.pow_mem_pow _ h.mem 2)
  rw [← j.expand_aeval, ← map_pow, ← map_mul] at this
  simpa using (mem_iff_le (valuation_mul (valuation_aeval j.isNonconstant hP h.admissible.monic.ne_zero)
    (valuation_pow hl 2) rfl)).1 (j.mem_stalk_of_mem_ring this hP)

theorem mem_stalk (hP : j.x ∈ P.stalk 0) : η ∈ P.stalk (P.ordDiff j.x + 1) := by
  by_contra e
  obtain ⟨l, hl, e⟩ := exists_valuation_eq e
  nlinarith [h.two_mul_le hP e, h.rootMultiplicity_le (P.eval j.x), ordDiff_nonneg j.isNonconstant hP]

theorem exists_presents : ∃ X : Gluing k E, X.Presents j W := by
  classical
  have hx := j.isNonconstant
  obtain ⟨s, hs⟩ := exists_finset_of_eventually (eventually_residue k j.x η)
  obtain ⟨N, hN⟩ : ∃ N : Finset (Point k E), ∀ P, P ∈ N ↔ j.x ∈ P.stalk 0 ∧ P.residue j.x η ≠ 0 :=
    ⟨{P ∈ s | j.x ∈ P.stalk 0 ∧ P.residue j.x η ≠ 0}, by grind⟩
  have fin (P : Point k E) (e) := ((hN P).1 e).1
  refine exists_presents_of_selfDual h.range_eq N (·.residue j.x η) fin (fun P e => ((hN P).1 e).2) fun f hf => ?_
  have key (w : E) (hw : j.expand w ∈ W.ring) :
      Series.residue (j.expand (η * w) * j.expand f) = ∑ P ∈ N, P.residue j.x η * P.eval w * P.eval f := by
    have (P : Point k E) (hP : j.x ∈ P.stalk 0) : P.residue j.x (η * w * f) = P.residue j.x η * P.eval w * P.eval f := by
      have := j.mem_stalk_of_mem_ring hw hP
      rw [residue_mul hx (Point.mul_mem (h.mem_stalk hP) this) (hf P hP), residue_mul hx (h.mem_stalk hP) this]
    rw [← map_mul, j.residue_expand _ N fin fun P e hP => ?_, Finset.sum_congr rfl fun P e => this P (fin P e)]
    simp [this P hP, show P.residue j.x η = 0 by simpa [hN, hP] using e]
  refine ⟨fun H w hw => ?_, fun H => W.mem_ring_iff.2 fun a ha => ?_⟩
  · rw [← key w hw, map_mul j.expand]; exact Covers.dualizing_mul h.mem hw _ H
  obtain ⟨w, hw, e⟩ := h.generates a ha
  have := j.mem_dualizing_of_mem_stalk h.range_eq (fun P hP => mem_of_le (hf P hP) (ordDiff_nonneg hx hP)) _ e
  rwa [mul_comm, sub_mul, map_sub, key w hw, H w hw, sub_zero] at this

open Gluing
variable {X : Gluing k E} (H : X.Presents j W)
include H

theorem valuation_eq (hP : 0 < X.canonical j.x P) : P.valuation η = exp (X.canonical j.x P) := by
  have fin := finite_of_critical hP
  obtain ⟨f, a, b, -⟩ := H.exists_generator_at fin
  obtain ⟨w, hw, e⟩ := h.generates _ a
  rw [← map_sub] at e
  have bound := (H.mem_dualizing.1 h.mem P fin).1
  refine Point.valuation_eq bound fun h₀ => coeff_ne_zero b ?_
  rw [coeff_congr (j.mem_stalk_of_mem_ring e fin), Point.coeff_mul bound (j.mem_stalk_of_mem_ring hw fin), h₀, zero_mul]

theorem exists_sub_mem {w : E} (hw : j.expand w ∈ W.ring) (hG : ∀ γ : G, γ • w = w) : ∃ p : k[X],
    ∀ P, 0 < X.canonical j.x P → w - aeval j.x p ∈ P.stalk (-X.canonical j.x P) ∧ P.eval w = p.eval (P.eval j.x) :=
  (h.invariant w hw hG).imp fun p hp _ hP =>
    have := (mul_mem_iff (h.valuation_eq H hP)).1 (j.mem_stalk_of_mem_ring hp (finite_of_critical hP))
    ⟨mem_of_le this, (coeff_congr this).trans (eval_aeval (finite_of_critical hP) p)⟩

theorem conjugate (hP : 0 < X.canonical j.x P) (hQ : 0 < X.canonical j.x Q) (e : P.eval j.x = Q.eval j.x) :
    ∃ γ : G, γ • P = Q ∨ γ • X.partner P = Q := by
  classical
  obtain ⟨w, a, b⟩ := H.exists_separating P (insert P (Finset.univ.image fun γ : G => γ • Q))
  have mem (γ : G) : j.expand (γ • w) ∈ W.ring := j.expand_smul γ w ▸ W.smul_mem γ _ a
  obtain ⟨p, hp⟩ := h.exists_sub_mem H ((W.ring.comap j.expand).prod_mem (t := .univ) fun γ _ => mem γ)
    (Finset.smul_prod_perm w)
  have := (hp Q hQ).2
  rw [← e, ← (hp P hP).2] at this
  replace hP := finite_of_critical hP
  replace hQ := finite_of_critical hQ
  rw [Point.eval_prod fun γ => j.mem_stalk_of_mem_ring (mem γ) hP,
    Point.eval_prod fun γ => j.mem_stalk_of_mem_ring (mem γ) hQ] at this
  obtain ⟨γ, -, hγ⟩ := Finset.prod_eq_zero_iff.1 <| this.trans <|
    Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa using b P (by simp) hP)
  rw [← Point.smul_eval γ⁻¹ (j.mem_stalk_of_mem_ring (mem γ) hQ), inv_smul_smul, b _ (by simp) (by simpa)] at hγ
  exact ⟨γ, hγ.imp (fun e => by simp [← e]) fun e => by simp [← e]⟩

theorem exists_critical {a : k} (ha : Δ.IsRoot a) : ∃ P, 0 < X.canonical j.x P ∧ P.eval j.x = a ∧
    2 * X.canonical j.x P = Δ.rootMultiplicity a * (P.ordDiff j.x + 1) := by
  classical
  have hΔ := h.admissible.monic.ne_zero
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.2 ha
  have hq := right_ne_zero_of_mul hΔ
  by_contra! hn
  refine not_isUnit_X_sub_C a (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hq).1 (h.dvd _ (H.mem_ring_of_stalk fun P fin => ?_))))
  rw [one_mul]
  refine Point.mul_mem (valuation_aeval j.isNonconstant fin hq).le (H.mem_dualizing.1 h.mem P fin).1 ?_
  have := ordDiff_nonneg j.isNonconstant fin
  by_cases! hP : X.canonical j.x P ≤ 0
  · nlinarith
  have le := h.two_mul_le fin (h.valuation_eq H hP)
  have ne := hn P hP
  simp only [rootMultiplicity_mul hΔ, rootMultiplicity_X_sub_C] at le ne
  grind

theorem card_dvd (hP : j.x ∈ P.stalk 0) : (Nat.card (stabilizer G P) : ℤ) ∣ P.ordDiff j.x + 1 :=
  dvd_neg.1 <| card_stabilizer_dvd (j.exists_free _) (by simp [smul_sub]) (valuation_sub_eval j.isNonconstant hP)

theorem smooth (e : P ∉ X.branches) (hP : 0 < P.ordDiff j.x) :
    P.ordDiff j.x = 1 ∧ Δ.rootMultiplicity (P.eval j.x) = 1 := by
  have hK := canonical_of_notMem (x := j.x) e
  rw [← hK] at hP
  obtain ⟨Q, hQ, a, b⟩ := h.exists_critical H (a := P.eval j.x) <| by_contra fun hn => by
    have := h.two_mul_le (finite_of_critical hP) (h.valuation_eq H hP)
    rw [rootMultiplicity_eq_zero hn] at this; omega
  obtain ⟨γ, rfl⟩ : ∃ γ : G, γ • P = Q := by simpa [partner_eq e] using h.conjugate H hP hQ a.symm
  rw [smul_canonical H.partner_smul, j.smul_ordDiff] at b
  have := h.rootMultiplicity_le (P.eval j.x)
  interval_cases Δ.rootMultiplicity (P.eval j.x) <;> omega

theorem node (e : P ∈ X.branches) : P.ordDiff j.x + 1 = Nat.card (stabilizer G P) := by
  classical
  have fin := H.finite P e
  have := ordDiff_nonneg j.isNonconstant fin
  refine le_antisymm ?_ (Int.le_of_dvd (by omega) (h.card_dvd H fin))
  have : 0 < Nat.card (stabilizer G P) := Nat.card_pos
  obtain ⟨w, a, b, c⟩ := H.exists_single fin (mem_of_le (P.power_mem (-Nat.card (stabilizer G P))))
    (Finset.univ.image fun γ : G => γ • P) (-Nat.card (stabilizer G P) - 1)
  have hv := valuation_mean (G := G) (valuation_eq_of_sub_mem (P.valuation_power _) b) (by simp)
    fun γ e => c _ (by simp) e (by simpa)
  obtain ⟨p, hp⟩ := h.exists_sub_mem H (mean_mem (N := (W.ring.comap j.expand).toSubmodule) (f := w)
    fun γ : G => by simpa [j.expand_smul] using W.smul_mem γ _ a) fun γ => smul_mean γ w
  obtain ⟨h₁, h₂⟩ := hp P (H.canonical_pos e)
  rwa [canonical_of_mem e, Submodule.sub_mem_iff_left _
    (aeval_mem_of_isRoot j.isNonconstant fin (h₂.symm.trans (coeff_eq_zero hv.le))), mem_iff_le hv, neg_le_neg_iff] at h₁

theorem models : X.Models j W Δ := by
  have hx := j.isNonconstant
  have hv (P : Point k E) (e : P ∈ X.branches) := canonical_of_mem (x := j.x) e ▸ h.valuation_eq H (H.canonical_pos e)
  refine ⟨H, ⟨H.partner_smul, fun P e => ?_, fun P e γ hγ => residue_ne_zero hx (hv P e) ?_⟩,
    ⟨fun P e => (H.mem_ring _).1 (j.expand_x ▸ W.coord_mem) P (H.finite P e), fun _ => h.node H,
      fun P e => by have := h.smooth H e; omega, fun _ _ => h.conjugate H⟩,
    h.admissible.monic, fun a ha => (h.exists_critical H ha).imp fun _ e => ⟨e.1, e.2.1⟩, fun P e => ?_,
    fun P e hP => (h.smooth H e hP).2⟩
  · obtain ⟨i, rfl⟩ | fin := (j.finite_or_pole P).symm
    · exact fun _ => j.free_pole
    refine (stabilizer G P).eq_bot_iff_forall.1 (Subgroup.card_eq_one.1 (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 ?_)))
    refine (dvd_add_right ?_).1 (h.card_dvd H fin)
    rw [← canonical_of_notMem e]
    exact (X.canonical_nonneg fin).eq_or_lt.elim (· ▸ dvd_zero _) fun hP =>
      card_stabilizer_dvd (j.exists_free _) h.smul_eq (h.valuation_eq H hP)
  · simpa [← hγ, smul_residue, h.smul_eq, self_eq_neg] using (H.mem_dualizing.1 h.mem P (H.finite P e)).2
  · refine le_antisymm (h.rootMultiplicity_le _) ?_
    nlinarith [h.two_mul_le (H.finite P e) (hv P e), ordDiff_nonneg hx (H.finite P e)]

end Generates

end Nodal

open Nodal Polynomial

variable {k E : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing E] [Algebra k E] [IsFunctionRing k E]
  {G : Type} [Group G] [Fintype G] [MulSemiringAction G E] [SMulCommClass G k E] {n g : ℕ}
  {Δ : k[X]} {W : Cover G n k}

theorem Cover.IsAdmissible.exists_models (h : W.IsAdmissible Δ)
    (hΔ : Ideal.span {Δ, Δ.derivative, Δ.derivative.derivative} = ⊤) (j : Coordinate k G n E)
    (hj : j.expand.range = W.fractions) : ∃ X : Gluing k E, X.Models j W Δ := by
  obtain ⟨η, H⟩ := Covers.exists_isGenerator h
  obtain ⟨η, rfl⟩ : ∃ f, j.expand f = η := hj.ge (W.dualizing_le_fractions H.mem)
  have := Generates.of_isGenerator H h.monic hΔ hj
  exact this.exists_presents.imp fun _ => this.models

theorem Cover.IsStable.exists_models (h : W.IsStable g Δ) (j : Coordinate k G n E) (hj : j.expand.range = W.fractions) :
    ∃ X : Gluing k E, X.Models j W Δ ∧ X.IsStable G g :=
  (h.toIsAdmissible.exists_models h.nodal j hj).imp fun _ H =>
    ⟨H, H.isConnected_iff.2 ⟨h.pos, by simpa using h.connected k (.id k)⟩,
      H.degree_pos_iff.2 (by simpa using h.vectorField k (.id k)), H.sum_degree_iff.2 h.natDegree⟩

theorem Nodal.exists_functionRing (W : Cover G n k) : ∃ (E : Type) (_ : CommRing E) (_ : Algebra k E)
    (_ : IsFunctionRing k E) (_ : MulSemiringAction G E) (_ : SMulCommClass G k E) (j : Coordinate k G n E),
    j.expand.range = W.fractions :=
  let ⟨j, hj⟩ := W.exists_coordinate W.fractions.val Subtype.val_injective (fun _ _ => rfl) W.fractions.range_val
  ⟨W.fractions, _, _, _, _, inferInstance, j, hj ▸ W.fractions.range_val⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli
