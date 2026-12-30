import Gln.AnabelianGeometry.Foundations.Combinatorics.IncidenceCohomology.Statements

namespace PadicSections
namespace G

private lemma smul_left_cancel_of_free {G X : Type} [Group G] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) {a b : G} {x : X}
    (h : a • x = b • x) : a = b := by
  have h1 : (b⁻¹ * a) • x = x := by rw [mul_smul, h, ← mul_smul, inv_mul_cancel, one_smul]
  exact (inv_mul_eq_one.mp (hfree _ _ h1)).symm

private lemma orbitCoordinate_smul {G X Y : Type} [Group G] [MulAction G X]
    (hfree : ∀ (g : G) (x : X), g • x = x → g = 1) (q : X → Y) (s : Y → X)
    (horb : ∀ x y, q x = q y ↔ ∃ g : G, g • x = y) (gX : X → G)
    (hg : ∀ x, gX x • s (q x) = x) (g : G) (x : X) : gX (g • x) = g * gX x := by
  have hq : q (g • x) = q x := ((horb x (g • x)).2 ⟨g, rfl⟩).symm
  have h1 := hg (g • x)
  rw [hq] at h1
  apply smul_left_cancel_of_free hfree (x := s (q x))
  rw [h1, mul_smul, hg x]

theorem freeQuotientCharacterBound_of_incidenceKerCoker (h : IncidenceKerCoker) : FreeQuotientCharacterBound := by
  intro l _ G _ _ V' Cl' E' V Cl E _ _ _ pi' pi qV qC qE hpi hfV hfC hqV hqC hqE hV hC hE hpiq
    hconn hinc
  classical
  choose sV hsV using hqV
  choose sC hsC using hqC
  choose sE hsE using hqE
  choose gV hgV using fun x => (hV (sV (qV x)) x).1 (hsV (qV x))
  choose gC hgC using fun x => (hC (sC (qC x)) x).1 (hsC (qC x))
  have hgVm := orbitCoordinate_smul hfV qV sV hV gV hgV
  have hgCm := orbitCoordinate_smul hfC qC sC hC gC hgC
  let Fm : (G → ZMod l) → E → ZMod l := fun δ e =>
    δ (gV (pi' (sE e)).1) - δ (gC (pi' (sE e)).2)
  obtain ⟨v⟩ := hinc.2.1
  have key : ∀ δ : G → ZMod l, (∀ g k, δ (g * k) = δ g + δ k) →
      Fm δ ∈ LinearMap.range (incidenceDifferenceMap l pi) → ∀ g, δ g = 0 := by
    intro δ hδ hr g
    obtain ⟨⟨a, b⟩, hab⟩ := hr
    have hinv : ∀ (g : G) e', δ (gV (pi' (g • e')).1) - δ (gC (pi' (g • e')).2) =
        δ (gV (pi' e').1) - δ (gC (pi' e').2) := by
      intro g e'
      rw [hpi g e', hgVm, hgCm, hδ, hδ]
      ring
    have hdesc : ∀ e', δ (gV (pi' e').1) - δ (gC (pi' e').2) = Fm δ (qE e') := by
      intro e'
      obtain ⟨k, hk⟩ := (hE (sE (qE e')) e').1 (hsE _)
      have h3 := hinv k (sE (qE e'))
      rw [hk] at h3
      exact h3
    let x : (V' → ZMod l) × (Cl' → ZMod l) :=
      (fun w => δ (gV w) - a (qV w), fun c => δ (gC c) - b (qC c))
    have hx : ∀ e', x.1 (pi' e').1 = x.2 (pi' e').2 := by
      intro e'
      have h1 := hdesc e'
      have h2 := congrFun hab (qE e')
      simp only [incidenceDifferenceMap, LinearMap.coe_mk, AddHom.coe_mk, hpiq e'] at h2
      simp only [x]
      linear_combination h1 - h2
    have hc := hconn {w | x.1 w = x.1 (sV v)} (by
      intro e e' hee
      simp only [Set.mem_ofPred_eq]
      rw [hx e, hx e', hee])
    have hmem : g • sV v ∈ {w | x.1 w = x.1 (sV v)} := by
      rcases hc with hc | hc
      · have : sV v ∈ {w | x.1 w = x.1 (sV v)} := rfl
        rw [hc] at this
        exact absurd this (Set.notMem_empty _)
      · rw [hc]; trivial
    have hq : qV (g • sV v) = qV (sV v) := ((hV (sV v) (g • sV v)).2 ⟨g, rfl⟩).symm
    simp only [Set.mem_ofPred_eq, x, hgVm, hδ, hq] at hmem
    linear_combination hmem
  let Q := (E → ZMod l) ⧸ LinearMap.range (incidenceDifferenceMap l pi)
  let Φ : (G →* Multiplicative (ZMod l)) → Q := fun χ =>
    Submodule.Quotient.mk (Fm (fun g => Multiplicative.toAdd (χ g)))
  have hΦ : Function.Injective Φ := by
    intro χ1 χ2 h12
    have hm := (Submodule.Quotient.eq _).1 h12
    have hF : Fm (fun g => Multiplicative.toAdd (χ1 g)) - Fm (fun g => Multiplicative.toAdd (χ2 g))
        = Fm (fun g => Multiplicative.toAdd (χ1 g) - Multiplicative.toAdd (χ2 g)) := by
      funext e
      simp only [Fm, Pi.sub_apply]
      ring
    rw [hF] at hm
    have hk := key (fun g => Multiplicative.toAdd (χ1 g) - Multiplicative.toAdd (χ2 g)) (by intro g k; show Multiplicative.toAdd (χ1 (g * k)) - Multiplicative.toAdd (χ2 (g * k)) = _; rw [MonoidHom.map_mul χ1, MonoidHom.map_mul χ2, toAdd_mul, toAdd_mul]; ring) hm
    exact MonoidHom.ext fun g => Multiplicative.toAdd.injective (sub_eq_zero.mp (hk g))
  have : Finite V := hinc.1
  have : Nonempty V := hinc.2.1
  obtain ⟨_, hfd, hrk⟩ := h l V Cl E pi hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2
  have : Finite Q := Module.finite_of_finite (ZMod l)
  have : Finite (G →* Multiplicative (ZMod l)) := Finite.of_injective Φ hΦ
  have hp : IsPGroup l (G →* Multiplicative (ZMod l)) := by
    intro χ
    refine ⟨1, MonoidHom.ext fun g => ?_⟩
    rw [pow_one, MonoidHom.pow_apply, MonoidHom.one_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hp
  refine ⟨m, hm, ?_⟩
  have hle := Nat.card_le_card_of_injective Φ hΦ
  rw [hm, Module.natCard_eq_pow_finrank (K := ZMod l), Nat.card_zmod] at hle
  have hml := (Nat.pow_le_pow_iff_right (Fact.out : l.Prime).one_lt).1 hle
  unfold incidenceExcess
  rw [← hrk]
  exact_mod_cast hml

end G
end PadicSections
