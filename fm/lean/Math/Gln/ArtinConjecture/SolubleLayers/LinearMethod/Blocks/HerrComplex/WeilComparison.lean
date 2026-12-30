import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HerrComplex.InertiaGenerator
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.HerrComplex
open Tate Ann FrobeniusEquationRadii
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} {I J I' J' E : Ivl} {R S n : Type} [NormedCommRing R] [Algebra (Unr p) R] [hR : Coef p R]
  [NormedCommRing S] [Algebra (Unr p) S] [hS : Coef p S] [Fintype n] [DecidableEq n] {ρ : ContinuousWeilRep K R n} {Φ v w : weil K} {γ : inertia K}
  [FiniteDimensional ℚ_[p] K] (h : Fund Φ I J)

variable (ρ) in
def dif : (n → Ann p R J) →L[R] n → Ann p R I := op ρ Φ J I (fits h) - op ρ 1 J I (fits_one h.le)
theorem dif_eq (y) : dif ρ h y = h.diff ρ y := (diff_eq h y).symm
attribute [irreducible] dif

theorem rs_coboundary_eq_dif_rs (x) : rs I (cob ρ x Φ) = dif ρ h (rs J x) := by simp [dif_eq, diff_eq, cob_apply]
theorem inertiaRestrict_coboundary (x) : inertiaRestrict₂ J (cob ρ x) = inertiaCoboundary₃ J ρ (rs J x) := funext fun g => by simp [inertiaRestrict_eq, cob_apply, inertiaCoboundary_apply, inertiaTwist_eq_op]

variable (ρ γ) in
def rel : Submodule R ((D J ρ × D I ρ) × Coh ρ) where
  carrier := {t | ∃ z ∈ Z1 ρ, ∃ c ∈ CyclotomicQuotientCocycles J ρ, ∃ y, cls ρ z = t.2 ∧ inertiaRestrict₂ J z = c + inertiaCoboundary₃ J ρ y ∧ c γ = t.1.1.1 ∧ rs I (z Φ) = t.1.2.1 + dif ρ h y}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, 0, by simp⟩
  add_mem' := fun ⟨z, a, c, b, y, e⟩ ⟨z', a', c', b', y', e'⟩ => ⟨_, add_mem a a', _, add_mem b b', y + y', by simp [cls_add a a', e, e', add_add_add_comm]⟩
  smul_mem' := fun r _ ⟨z, a, c, b, y, e⟩ => ⟨_, Submodule.smul_mem _ r a, _, Submodule.smul_mem _ r b, r • y, by
    have : rs I (r • z Φ) = r • rs I (z Φ) := funext fun i => map_smul (Per.res I) r (z Φ i)
    simp [cls_smul r a, e, this]⟩

theorem isPair_iff {c b} : h.IsPair ρ c b ↔ c ∈ InertiaCocycles J ρ ∧ ∀ g g' : inertia K, ofI g * Φ = Φ * ofI g' →
    inertiaCoboundary₃ I ρ b g = op ρ Φ J I (fits h) (c g') - op ρ 1 J I (fits_one h.le) (c g) := by
  simp only [op_one, Subtype.ext_iff]; rfl

theorem isPair_iff_inertiaCoboundary_eq {c b} (hc : c ∈ CyclotomicQuotientCocycles J ρ) : h.IsPair ρ c b ↔ ∀ g, inertiaCoboundary₃ I ρ b g = dif ρ h (c g) := by
  have k {g g' : inertia K} (e : ofI g * Φ = Φ * ofI g') : c g = c g' := CyclotomicQuotientCocycles.congr hc (by simpa [mul_comm] using congrArg (cyc ·.1) e)
  simp only [isPair_iff, dif_eq, diff_eq]
  refine ⟨fun a g => ?_, fun a => ⟨hc.1, fun g g' e => by rw [a, k e]⟩⟩
  have e : ofI g * Φ = Φ * ofI (cj Φ⁻¹ g) := by simp [ofInertia_conj, mul_assoc]
  rw [a.2 _ _ e, k e]

theorem pair_of {z c y b} (hz : z ∈ Z1 ρ) (hc : c ∈ CyclotomicQuotientCocycles J ρ) (e : inertiaRestrict₂ J z = c + inertiaCoboundary₃ J ρ y) (e' : rs I (z Φ) = b + dif ρ h y) :
    ∀ g, inertiaCoboundary₃ I ρ b g = dif ρ h (c g) := by
  have k : h.IsPair ρ (inertiaRestrict₂ J z) (rs I (z Φ)) := h.isPair hz
  rw [e, e', isPair_iff] at k
  refine (isPair_iff_inertiaCoboundary_eq h hc).1 ((isPair_iff h).2 ⟨hc.1, fun g g' q => ?_⟩)
  have := k.2 g g' q
  simp only [Pi.add_apply, inertiaCoboundary_apply, inertiaTwist_eq_op, dif_eq, diff_eq, map_add, map_sub, op_op, q, mul_one, one_mul] at this ⊢
  linear_combination this

theorem d₁_eq_zero (x) : (sq ρ γ h).d₁ x = 0 ↔ inertiaCoboundary₃ I ρ x.2.1 γ = dif ρ h x.1.1 := by
  rw [Sq.d₁_apply, sub_eq_zero, Subtype.ext_iff, coe_φ, sq_β, coe_del, dif_eq, inertiaCoboundary_apply]

theorem d₀_eq (y x) : (sq ρ γ h).d₀ y = x ↔ inertiaCoboundary₃ J ρ y.1 γ = x.1.1 ∧ dif ρ h y.1 = x.2.1 := by
  simp only [Sq.d₀_apply, Prod.ext_iff, Subtype.ext_iff, coe_φ, sq_α, coe_del, dif_eq, inertiaCoboundary_apply]

variable (γ) in
theorem rel_surj (c : Coh ρ) : ∃ x, (sq ρ γ h).d₁ x = 0 ∧ (x, c) ∈ rel ρ γ h := by
  obtain ⟨z, hz, rfl⟩ := c.exists_cls
  obtain ⟨y, hy⟩ := exists_eq_inertiaCoboundary J ρ Tate.isClosed_inertia le_rfl (h.isPair hz).1
  obtain ⟨c, hc, e⟩ : ∃ c ∈ CyclotomicQuotientCocycles J ρ, inertiaRestrict₂ J z = c + inertiaCoboundary₃ J ρ y :=
    ⟨_, ⟨sub_mem (h.isPair hz).1 (Tate.inertiaCoboundary_mem_cocycles ρ y), fun g e => sub_eq_zero.2 (hy g ⟨⟨g.2.2, e⟩, g.2⟩)⟩, (sub_add_cancel ..).symm⟩
  obtain ⟨b, e'⟩ : ∃ b, rs I (z Φ) = b + dif ρ h y := ⟨_, (sub_add_cancel ..).symm⟩
  have k := pair_of h hz hc e e'
  exact ⟨(⟨_, CyclotomicQuotientCocycles.mem hc γ⟩, ⟨b, fun g q => by rw [← sub_eq_zero, ← inertiaCoboundary_apply, k, CyclotomicQuotientCocycles.zero hc g q, map_zero]⟩),
    (d₁_eq_zero h _).2 (k γ), z, hz, c, hc, y, rfl, e, rfl, e'⟩

variable (G : Gen γ)
include G

theorem rel_dom {x} (e : (sq ρ γ h).d₁ x = 0) : ∃ c, (x, c) ∈ rel ρ γ h := by
  obtain ⟨c, hc, k⟩ := G.exists_cocycle x.1.2
  have : inertiaCoboundary₃ I ρ x.2.1 = fun g => dif ρ h (c g) := G.ext (Tate.inertiaCoboundary_mem_cocycles ρ _)
    ⟨(dif ρ h).continuous.comp hc.1.1, fun a b => by
      simp only [hc.1.2, map_add]; simp only [dif_eq, diff_eq, map_sub, inertiaTwist_op_comm _ _ (CyclotomicQuotientCocycles.mem hc b)]⟩
    (fun g q => by rw [inertiaCoboundary_apply, x.2.2 g q, CyclotomicQuotientCocycles.zero hc g q, map_zero, sub_self]) (by rwa [k, ← d₁_eq_zero])
  obtain ⟨z, hz, y, a, b⟩ := h.exists_cocycle ((isPair_iff_inertiaCoboundary_eq h hc).2 (congrFun this))
  rw [← dif_eq] at b
  exact ⟨_, z, hz, c, hc, y, rfl, a, k, b⟩

theorem inertiaCoboundary_eq_of_eq_at_generator {c y} (hc : c ∈ CyclotomicQuotientCocycles J ρ) (hy : y ∈ D J ρ) (e : inertiaCoboundary₃ J ρ y γ = c γ) : inertiaCoboundary₃ J ρ y = c :=
  G.ext (Tate.inertiaCoboundary_mem_cocycles ρ _) hc.1 (fun g q => by rw [inertiaCoboundary_apply, hy g q, CyclotomicQuotientCocycles.zero hc g q, sub_self]) e

theorem rel_zero {x c} (r : (x, c) ∈ rel ρ γ h) : c = 0 ↔ ∃ y, (sq ρ γ h).d₀ y = x := by
  obtain ⟨z, hz, d, hd, y, rfl : _ = c, e1, e2, e3⟩ := r
  simp only [cls_eq_zero hz, d₀_eq]
  constructor
  · rintro ⟨u, rfl⟩
    rw [inertiaRestrict_coboundary, ← sub_eq_iff_eq_add, ← map_sub] at e1
    rw [rs_coboundary_eq_dif_rs h, ← sub_eq_iff_eq_add, ← map_sub] at e3
    subst e1
    exact ⟨⟨rs J u - y, fun g q => sub_eq_zero.1 (CyclotomicQuotientCocycles.zero hd g q)⟩, e2, e3⟩
  · rintro ⟨u, a, b⟩
    rw [← inertiaCoboundary_eq_of_eq_at_generator G hd u.2 (a.trans e2.symm), ← map_add] at e1
    rw [← b, ← map_add, dif_eq] at e3
    exact (h.exists_cob hz e1 e3).imp fun _ k => k.1

theorem h0_dom {y} (e : (sq ρ γ h).d₀ y = 0) : ∃ x, cob ρ x = 0 ∧ rs J x = y.1 := by
  rw [d₀_eq] at e
  exact (h.exists_cob (ρ := ρ) (y := y.1) (zero_mem _) (by rw [inertiaCoboundary_eq_of_eq_at_generator G (zero_mem _) y.2 e.1, map_zero])
    (by rw [← dif_eq, e.2]; ext; simp)).imp fun _ k => ⟨k.1, funext k.2⟩

omit G in
variable (γ) in
theorem h0_surj {x} (e : cob ρ x = 0) : ∃ y, (sq ρ γ h).d₀ y = 0 ∧ rs J x = y.1 := by
  have k : inertiaCoboundary₃ J ρ (rs J x) = 0 := by rw [← inertiaRestrict_coboundary, e, map_zero]
  exact ⟨⟨rs J x, fun g _ => sub_eq_zero.1 (congrFun k g)⟩, (d₀_eq h _ _).2 ⟨congrFun k γ, by simp [← rs_coboundary_eq_dif_rs, e]⟩, rfl⟩

omit G in
theorem rel_map {f : R →+* S} {ρ'} (o : Over f ρ ρ') {F : Ann p R J →+* Ann p S J} {F' : Ann p R I →+* Ann p S I} (m : IsMap o.hom F) (m' : IsMap o.hom F')
    {x c} (r : (x, c) ∈ rel ρ γ h) : (semilinearProdMap (m.onD o) (m'.onD o) x, o.map c) ∈ rel ρ' γ h := by
  obtain ⟨z, hz, d, hd, y, rfl : _ = c, e1, e2, e3⟩ := r
  refine ⟨_, o.mem hz, fun g => m.vec (d g), ⟨⟨m.vec.continuous.comp hd.1.1, by simp [hd.1.2, m.twI o]⟩, fun g q => by simp [CyclotomicQuotientCocycles.zero hd g q]⟩,
    m.vec y, (o.map_cls hz).symm, funext fun g => ?_, by simp [e2, m.coe_invariantsMap], ?_⟩
  · rw [inertiaRestrict_eq, ← m.vec_periodRestrict, ← inertiaRestrict_eq, e1]; simp [inertiaCoboundary_apply, m.twI o]
  · rw [← m'.vec_periodRestrict, e3]; simp [m'.coe_invariantsMap, dif_eq, m.diff m' o h h]

end ArtinSoluble.L.Blk.HerrComplex
