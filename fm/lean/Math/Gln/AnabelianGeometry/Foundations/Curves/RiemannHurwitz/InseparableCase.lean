import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RiemannHurwitz.PowerSubfieldFinite
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.GenusInvariance
import Gln.AnabelianGeometry.Foundations.Curves.EmbeddingCount.FunctionFieldMapFinite

namespace PadicSections.G.Mv.SeparableClosureGenus

open PadicSections.B PadicSections.G.Mv.FrobeniusRangeRank

variable {k F E : Type} [Field k] [IsAlgClosed k] [Field F] [Field E] [Algebra k F] [Algebra k E]
  [Algebra F E] [IsScalarTower k F E]

theorem pow_mem (p : ℕ) [ExpChar F p] [FiniteDimensional F E] (m : ℕ)
    (hm : Module.finrank (separableClosure F E) E = p ^ m) (x : E) :
    x ^ p ^ m ∈ separableClosure F E := by
  have : ExpChar (separableClosure F E) p := expChar_of_injective_algebraMap (algebraMap F _).injective p
  set S := separableClosure F E
  have hdeg := IsPurelyInseparable.minpoly_natDegree_eq' (K := S) p x
  have hle : (minpoly S x).natDegree ≤ Module.finrank S E := minpoly.natDegree_le x
  rw [hdeg, hm] at hle
  have hp1 : 1 < p ∨ p = 1 := by
    rcases expChar_is_prime_or_one F p with h | h
    · exact Or.inl h.one_lt
    · exact Or.inr h
  have hx := IsPurelyInseparable.algebraMap_elemReduct_eq' (K := S) p x
  rcases hp1 with h1 | h1
  · have hel : IsPurelyInseparable.elemExponent S x ≤ m := (Nat.pow_le_pow_iff_right h1).1 hle
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hel
    rw [hd, pow_add, pow_mul, ← hx]
    exact (S.toSubfield.pow_mem (by exact (IsPurelyInseparable.elemReduct S x).2) _)
  · subst h1
    simp only [one_pow, pow_one]
    have hx' : x ^ 1 ^ IsPurelyInseparable.elemExponent S x = x := by simp
    rw [← hx', ← hx]
    exact (IsPurelyInseparable.elemReduct S x).2


theorem isGenus_separableClosure (p : ℕ) [hp : Fact p.Prime] [CharP k p] (hF : IsFunField k F) (hE : IsFunField k E)
    (g' : ℕ) (hg' : IsGenus k E g') :
    IsFunField k (separableClosure F E) ∧ IsGenus k (separableClosure F E) g' := by
  have : FiniteDimensional F E := PadicSections.G.FunctionFieldMapFinite.fin_of hF hE
  set S := separableClosure F E with hSdef
  have : CharP E p := charP_of_injective_algebraMap (algebraMap k E).injective p
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  have hSF : IsFunField k S :=
    (PadicSections.G.fundamentalIdentityRamification_holds k F S hF inferInstance inferInstance).1
  have : FiniteDimensional S E := Module.Finite.right F S E
  obtain ⟨m, hm⟩ := IsPurelyInseparable.finrank_eq_pow (F := S) E p
  have hpow := pow_mem (F := F) (E := E) p m hm
  have hTS : R E p m ≤ S.toSubfield := by
    intro y hy
    obtain ⟨x, rfl⟩ := mem_R.1 hy
    exact hpow x
  let _ : Algebra (R E p m) S := (Subfield.inclusion hTS).toAlgebra
  have _ : IsScalarTower (R E p m) S E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfT : FiniteDimensional (R E p m) E := FrobeniusRangeFinite.finiteDimensional_over_power_subfield k hp.out hE m
  have hfTS : FiniteDimensional (R E p m) S := Module.Finite.left (R E p m) S E
  have htow := Module.finrank_mul_finrank (R E p m) S E
  have hle := FrobeniusRangeRank.finrank_frobeniusRange_le_pow k hp.out hE m
  have hpos : 0 < p ^ m := pow_pos hp.out.pos m
  have h1 : Module.finrank (R E p m) S = 1 := by
    have h0 : 0 < Module.finrank (R E p m) S := Module.finrank_pos
    rw [← htow, hm] at hle
    have : Module.finrank (R E p m) S * p ^ m ≤ 1 * p ^ m := by rw [one_mul]; exact hle
    have := Nat.le_of_mul_le_mul_right this hpos
    omega
  have hST : ∀ s : S, ∃ x : E, x ^ p ^ m = s := by
    intro s
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : S) one_ne_zero).1 h1 s
    obtain ⟨x, hx⟩ := mem_R.1 c.2
    refine ⟨x, ?_⟩
    rw [hx, ← hc]
    simp [Algebra.smul_def]
    rfl
  let f : E →+* S := (iterateFrobenius E p m).codRestrict S.toSubfield (fun x => by
    rw [iterateFrobenius_def]; exact hpow x)
  have hfb : Function.Bijective f := by
    refine ⟨fun a b h => (iterateFrobenius E p m).injective (congrArg Subtype.val h), fun s => ?_⟩
    obtain ⟨x, hx⟩ := hST s
    exact ⟨x, Subtype.ext (by simp [f, iterateFrobenius_def, hx])⟩
  let e : E ≃+* S := RingEquiv.ofBijective f hfb
  let σ : k ≃+* k := iterateFrobeniusEquiv k p m
  have he : ∀ c, e (algebraMap k E c) = algebraMap k S (σ c) := by
    intro c
    apply Subtype.ext
    simp [e, f, σ, iterateFrobenius_def]
    rfl
  exact ⟨hSF, (PadicSections.G.GenusTransportEquiv.genus_iff e σ he g').1 hg'⟩

end PadicSections.G.Mv.SeparableClosureGenus
