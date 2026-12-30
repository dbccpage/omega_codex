import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.Specialisation

namespace AbsoluteGrothendieck.W83.TransferAndWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem multiset_sum_mul_sum_eq_bind {K CC : Type} [CommRing K] [CommRing CC] (ioC : ℂ_[p] →+* CC) (f : K →+* CC)
    (l1 l2 : Multiset (ℂ_[p] × K)) :
    (l1.map fun x => ioC x.1 * f x.2).sum * (l2.map fun x => ioC x.1 * f x.2).sum =
      ((l1.bind fun u => l2.map fun v => (u.1 * v.1, u.2 * v.2)).map fun x => ioC x.1 * f x.2).sum := by
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun u _ => ?_)
  rw [← Multiset.sum_map_mul_left, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun v _ => ?_)
  simp only [Function.comp, map_mul]; ring

theorem ratioMap_apply_eq {K : Type} [Field K] [Algebra (Qb p) K] {n : ℕ} (G : GaussField₂ p n) (io io' : K →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) K s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hio' : ∀ s : Qb p, io' (algebraMap (Qb p) K s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hind : ∀ (m : ℕ) (a : Fin m → ℂ_[p]) (g : Fin m → K), LinearIndependent (Qb p) g →
      ∑ i, G.io (a i) * io (g i) = 0 → a = 0) {m : ℕ} (g : Fin m → K)
    (φ : L0.Rat p (fun j => io (g j)) →ₐ[ℂ_[p]] G.CC)
    (hφ : ∀ (j k : Fin m) (r : L0.Rat p (fun j => io (g j))), (r : G.CC) = io (g j) / io (g k) →
      φ r = io' (g j) / io' (g k))
    (r : L0.Rat p (fun j => io (g j))) (h : K) (hr : (r : G.CC) = io h) : φ r = io' h := by
  classical
  have hP : ∀ a (ha : a ∈ Algebra.adjoin ℂ_[p] {r : G.CC | ∃ j k, r = io (g j) / io (g k)}),
      ∀ hR : a ∈ L0.Rat p (fun j => io (g j)), ∃ l : Multiset (ℂ_[p] × K),
        a = (l.map fun x => G.io x.1 * io x.2).sum ∧
        φ ⟨a, hR⟩ = (l.map fun x => G.io x.1 * io' x.2).sum := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      intro hR
      obtain ⟨j, k, rfl⟩ := hx
      refine ⟨{(1, g j / g k)}, by simp [map_div₀], ?_⟩
      rw [hφ j k _ rfl]; simp [map_div₀]
    | algebraMap c =>
      intro hR
      refine ⟨{(c, 1)}, by simp; rfl, ?_⟩
      have e : (⟨algebraMap ℂ_[p] G.CC c, hR⟩ : L0.Rat p (fun j => io (g j))) =
          algebraMap ℂ_[p] (L0.Rat p (fun j => io (g j))) c := rfl
      rw [e, AlgHom.commutes]; simp; rfl
    | add x y hx hy ihx ihy =>
      intro hR
      obtain ⟨l1, e1, f1⟩ := ihx (IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hx)
      obtain ⟨l2, e2, f2⟩ := ihy (IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hy)
      refine ⟨l1 + l2, by rw [Multiset.map_add, Multiset.sum_add, ← e1, ← e2], ?_⟩
      have e : (⟨x + y, hR⟩ : L0.Rat p (fun j => io (g j))) =
          ⟨x, IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hx⟩ +
            ⟨y, IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hy⟩ := rfl
      rw [e, map_add, f1, f2, Multiset.map_add, Multiset.sum_add]
    | mul x y hx hy ihx ihy =>
      intro hR
      obtain ⟨l1, e1, f1⟩ := ihx (IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hx)
      obtain ⟨l2, e2, f2⟩ := ihy (IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hy)
      refine ⟨l1.bind fun u => l2.map fun v => (u.1 * v.1, u.2 * v.2), by rw [← multiset_sum_mul_sum_eq_bind G.io io, ← e1, ← e2], ?_⟩
      have e : (⟨x * y, hR⟩ : L0.Rat p (fun j => io (g j))) =
          ⟨x, IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hx⟩ *
            ⟨y, IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hy⟩ := rfl
      rw [e, map_mul, f1, f2, multiset_sum_mul_sum_eq_bind G.io io']
  obtain ⟨a, ha, b, hb, hab⟩ := IntermediateField.mem_adjoin_iff_div.mp r.2
  have ha' := IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ ha
  have hb' := IntermediateField.algebra_adjoin_le_adjoin ℂ_[p] _ hb
  obtain ⟨la, ea, fa⟩ := hP a ha ha'
  obtain ⟨lb, eb, fb⟩ := hP b hb hb'
  by_cases hb0 : b = 0
  · have hr0 : (r : G.CC) = 0 := by rw [hab, hb0, div_zero]
    have hh : h = 0 := by rw [hr] at hr0; exact (map_eq_zero io).mp hr0
    have e : r = 0 := Subtype.ext hr0
    rw [e, map_zero, hh, map_zero]
  · have hsum (f : K →+* G.CC) : (((lb.map fun x => (x.1, h * x.2)) + la.map fun x => (-x.1, x.2)).map
        (fun x => G.io x.1 * f x.2)).sum =
          f h * (lb.map fun x => G.io x.1 * f x.2).sum - (la.map fun x => G.io x.1 * f x.2).sum := by
      rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map, sub_eq_add_neg,
        ← Multiset.sum_map_mul_left, ← Multiset.sum_map_neg]
      congr 1
      · refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
        simp only [Function.comp, map_mul]; ring
      · refine congrArg Multiset.sum (Multiset.map_congr rfl fun x _ => ?_)
        simp only [Function.comp, map_neg]; ring
    have hrel := hsum io
    rw [← ea, ← eb, ← hr, hab, div_mul_cancel₀ a hb0, sub_self] at hrel
    have h2 := multiset_sum_eq_zero_transfer G.io io io' hio hio' hind _ hrel
    rw [hsum io', ← fa, ← fb, sub_eq_zero] at h2
    have hbr : (⟨b, hb'⟩ : L0.Rat p (fun j => io (g j))) ≠ 0 := fun e => hb0 (congrArg Subtype.val e)
    have hφb : φ ⟨b, hb'⟩ ≠ 0 := (map_ne_zero_iff φ φ.toRingHom.injective).mpr hbr
    have e : r * ⟨b, hb'⟩ = ⟨a, ha'⟩ := Subtype.ext (by simp [hab, div_mul_cancel₀ a hb0])
    have h3 : φ r * φ ⟨b, hb'⟩ = φ ⟨a, ha'⟩ := by rw [← map_mul, e]
    exact mul_right_cancel₀ hφb (h3.trans h2.symm)

end
end AbsoluteGrothendieck.W83.TransferAndWeights
