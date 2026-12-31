import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G

open B

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem finite_effectiveDivisors_deg_eq [Finite ka] (hF : IsFunField ka K) (n : ℤ) :
    {E : HDiv ka K | 0 ≤ E ∧ E.deg = n}.Finite :=
  (finite_effective_divisors_deg_le hF n.toNat).subset fun E hE => ⟨hE.1, by rw [hE.2]; omega⟩

theorem deg_eq_zero_of_principal (hF : IsFunField ka K) {p : HDiv ka K} (hp : p ∈ Prin ka K) :
    p.deg = 0 := by
  have hn : -p ∈ Prin ka K := neg_mem hp
  obtain ⟨f, hf, hD⟩ := hp
  obtain ⟨f', hf', hD'⟩ := hn
  have h1 := deg_nonpos_of_isDivOf hF hf hD
  have h2 := deg_nonpos_of_isDivOf hF hf' hD'
  have h3 : (-p).deg = -p.deg := (degHom ka K).map_neg p
  omega

theorem exists_finset_divisorClasses_deg_eq [Finite ka] (hF : IsFunField ka K) (n : ℤ) :
    ∃ S : Finset (HDiv ka K), ∀ D : HDiv ka K, D.deg = n → ∃ D' ∈ S, D - D' ∈ Prin ka K := by
  classical
  rcases isEmpty_or_nonempty (HPlace ka K) with hE | hN
  · refine ⟨{0}, fun D _ => ⟨0, Finset.mem_singleton_self _, ?_⟩⟩
    have : D - 0 = 0 := Finsupp.ext fun V => (hE.false V).elim
    rw [this]; exact zero_mem _
  · obtain ⟨P0⟩ := hN
    let H := Prin ka K ⊔ DivisorsSupportedOn (ka := ka) ({P0.1} : Set (ValuationSubring K))
    haveI : Finite (HDiv ka K ⧸ H) := finite_sClassGroup hF {P0.1} P0 (Set.mem_singleton _)
    haveI : Fintype (HDiv ka K ⧸ H) := Fintype.ofFinite _
    have hd : 1 ≤ P0.deg := (PadicSections.H.placesDiscreteFiniteDegree_holds ka K hF P0).2
    let rep : HDiv ka K ⧸ H → HDiv ka K := fun c => Classical.choose (QuotientAddGroup.mk_surjective c)
    refine ⟨Finset.univ.image (fun c => rep c + Finsupp.single P0 ((n - (rep c).deg) / P0.deg)), ?_⟩
    intro D hD
    obtain ⟨c, hcD⟩ : ∃ c : HDiv ka K ⧸ H, c = QuotientAddGroup.mk D := ⟨_, rfl⟩
    have hc : (QuotientAddGroup.mk (rep c) : HDiv ka K ⧸ H) = QuotientAddGroup.mk D := by
      rw [← hcD]; exact Classical.choose_spec (QuotientAddGroup.mk_surjective c)
    obtain ⟨r, hr⟩ : ∃ r, r = rep c := ⟨_, rfl⟩
    rw [← hr, QuotientAddGroup.eq] at hc
    obtain ⟨p, hp, s, hs, hps⟩ := AddSubgroup.mem_sup.1 hc
    have hsP : s = Finsupp.single P0 (s P0) := by
      ext V
      by_cases hV : V = P0
      · subst hV; simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm hV)]
        apply hs
        intro h
        exact hV (Subtype.ext (Set.mem_singleton_iff.1 h))
    have e2 : D - (r + s) = p := by
      have : D - (r + s) = (-r + D) - s := by abel
      rw [this, ← hps]; abel
    have hp0 := deg_eq_zero_of_principal hF hp
    have hdeg : D.deg = r.deg + p.deg + s P0 * P0.deg := by
      have : D = r + p + Finsupp.single P0 (s P0) := by
        rw [← hsP, ← e2]; abel
      rw [this, divisor_deg_add₁₅, divisor_deg_add₁₅, divisor_deg_single₈]
    have hq : (n - r.deg) / P0.deg = s P0 := by
      rw [show n - r.deg = s P0 * P0.deg by rw [← hD, hdeg, hp0]; ring]
      exact Int.mul_ediv_cancel _ (by omega)
    refine ⟨r + s, Finset.mem_image.2 ⟨c, Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [← hr, hq, ← hsP]
    · rw [e2]; exact hp

end G
end PadicSections
