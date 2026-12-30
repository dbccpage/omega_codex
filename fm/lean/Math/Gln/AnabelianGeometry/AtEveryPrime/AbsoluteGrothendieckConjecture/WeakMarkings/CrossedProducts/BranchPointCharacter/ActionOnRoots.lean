import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.ActionOnRoots
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspConjugation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.KummerSubgroup

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers.GA Topology
open AbsoluteGrothendieck.WeakMarkings.U.W77.Tw (semidirectConjHomAtEveryPrime inl_semidirectConjHom₅_atEveryPrime)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK)

theorem act_pow_root_div_congruent_pow_atEveryPrime {ν : X.F} (hν : T.Gen ⊤ O ν) (f : Multiplicative ℤ_[p] →* X.F) (hf : Continuous f)
    (hf1 : f (Multiplicative.ofAdd 1) = ν) {s : T.KK} (hs : s ≠ 0) (k : ℕ) {ε : Qb p} (hε : ε ^ p ^ k = 1)
    (h : congruentToConstant O.1 (T.a ν s / s) ε) (b : ℤ_[p]) :
    congruentToConstant O.1 (T.a (f (Multiplicative.ofAdd b)) s / s) (ε ^ (PadicInt.toZModPow k b).val) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI := finiteDimensional_ratFunc_fixedField_top₂_atEveryPrime T
  haveI := isGalois_tower_over_fixedField₂_atEveryPrime T ⊤
  obtain ⟨hνD, hνK⟩ := generator_mem_inf_and_stabilises_atEveryPrime T ⊤ hν
  have hD : ∀ z : ℤ_[p], f (Multiplicative.ofAdd z) ∈ T.D ⊓ ⊤ := fun z =>
    ⟨((hν.1 _).1 (AbsoluteGrothendieck.CrossedProductTowers.GM.padicHom_apply_mem_procyclic f hf _ hf1 z)).2.1, trivial⟩
  let σν := infToTowerGaloisGroupAtEveryPrime T ⊤ ⟨ν, hνD⟩
  have hσν : stabilisesValuationRing O.1 σν := fun z => by rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact hνK z
  have hεa : actsByConstant O.1 σν s ε := by unfold actsByConstant; rw [infToTowerGaloisGroup_apply_atEveryPrime]; exact h
  set r := (PadicInt.toZModPow k b).val with hr
  have hb : b - (r : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, hr, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton'.1 hb
  let g : ℤ_[p] → ↥(T.D ⊓ ⊤) := fun z => ⟨f (Multiplicative.ofAdd (r + z * (p : ℤ_[p]) ^ k)), hD _⟩
  have hg : Continuous g := (hf.comp (continuous_ofAdd.comp
    (continuous_const.add (continuous_id.mul continuous_const)))).subtype_mk _
  have key : actsByConstant O.1 (infToTowerGaloisGroupAtEveryPrime T ⊤ (g b')) s (ε ^ r) := by
    refine PadicInt.denseRange_natCast.induction_on (p := fun z => actsByConstant O.1 (infToTowerGaloisGroupAtEveryPrime T ⊤ (g z)) s (ε ^ r)) b'
      ((closed_acts O.1 s (ε ^ r)).preimage ((continuous_infToTowerGaloisGroup_atEveryPrime T ⊤).comp hg)) fun n => ?_
    have e1 : g n = ⟨ν, hνD⟩ ^ (r + p ^ k * n) := by
      apply Subtype.ext
      show f (Multiplicative.ofAdd (r + n * (p : ℤ_[p]) ^ k)) = ν ^ (r + p ^ k * n)
      rw [← hf1, ← map_pow, ← ofAdd_nsmul, nsmul_one]
      congr 2
      push_cast
      ring
    have e2 := acts_npow O.2.1 hσν hs hεa (r + p ^ k * n)
    rw [pow_add ε, pow_mul, hε, one_pow, mul_one] at e2
    rw [e1, map_pow]
    exact e2
  unfold actsByConstant at key
  rw [infToTowerGaloisGroup_apply_atEveryPrime] at key
  have e3 : (r : ℤ_[p]) + b' * (p : ℤ_[p]) ^ k = b := by rw [hb']; ring
  simp only [g, e3] at key
  exact key

theorem act_conj_root_div_congruent_galois_atEveryPrime {s : ℕ → T.KK} (hs : ∀ k, s k ≠ 0) {ν : X.F} (hν : T.GaussTowerMapsPlace ν O O) {e : T.E} (he : spPAtEveryPrime T O s e)
    (k : ℕ) {ε : Qb p} (h : congruentToConstant O.1 (T.a ν (s k) / s k) ε) :
    congruentToConstant O.1 (T.a (semidirectConjHomAtEveryPrime (e : CrossedProductGroupAtEveryPrime A) ν) (s k) / s k) ((((e : CrossedProductGroupAtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) ε) := by
  have hE : CrossedProductGroupAtEveryPrime.inl ν ∈ T.E := hν.1
  have hD : CrossedProductGroupAtEveryPrime.inl (semidirectConjHomAtEveryPrime (e : CrossedProductGroupAtEveryPrime A) ν) ∈ T.E := (AbsoluteGrothendieck.WeakMarkings.U.W77.Tw.stabilises_place_semidirectConjHom_atEveryPrime T O e he.1 hν).1
  have h1 : (⟨_, hD⟩ : T.E) = e * ⟨_, hE⟩ * e⁻¹ := Subtype.ext (inl_semidirectConjHom₅_atEveryPrime _ _)
  have hK : spKAtEveryPrime T O ⟨_, hE⟩ := fun z => by rw [← decomposition_act_eq_act_atEveryPrime T hE]; exact hν.2 z
  rw [decomposition_act_eq_act_atEveryPrime T hE] at h
  rw [decomposition_act_eq_act_atEveryPrime T hD, h1, tower_act_mul_atEveryPrime, tower_act_mul_atEveryPrime]
  generalize (⟨_, hE⟩ : T.E) = n at h hK
  have a1 := congruentToConstant_mul O.2.1 (congruentToConstant_act_one_atEveryPrime T O hK ((fixesRoots_inv_atEveryPrime T O hs he).2 k)) h
  have hn : T.act n (s k) ≠ 0 := (map_ne_zero_iff _ (T.act n).injective).2 (hs k)
  rw [map_div₀, div_mul_div_cancel₀ hn, one_mul] at a1
  have a2 := congruentToConstant_mul O.2.1 (congruentToConstant_act_atEveryPrime T O he.1 a1) (he.2 k)
  have he0 : T.act e (s k) ≠ 0 := (map_ne_zero_iff _ (T.act e).injective).2 (hs k)
  rwa [map_div₀, div_mul_div_cancel₀ he0, mul_one] at a2

end

end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
