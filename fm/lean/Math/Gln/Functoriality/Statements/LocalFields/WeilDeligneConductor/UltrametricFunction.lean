import Gln.Functoriality.Statements.LocalFields.ArtinConductor.RamificationNumberField
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Models
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
section
noncomputable section
namespace WeilDeligneDictionary.UltrametricDedekind

variable {A : Type*} [CommRing A] [IsDedekindDomain A]

structure Abv (p : Ideal A) (a : A → ℝ) : Prop where
  mul : ∀ x y, a (x * y) = a x * a y
  add : ∀ x y, a (x + y) ≤ max (a x) (a y)
  le : ∀ x, a x ≤ 1
  lt : ∀ x, a x < 1 ↔ x ∈ p
  pos : ∀ x, x ≠ 0 → 0 < a x
  nn : ∀ x, 0 ≤ a x

theorem mem_of_mul {p : Ideal A} [hp : p.IsMaximal] {s z : A} (hs : s ∉ p) (n : ℕ) (h : s * z ∈ p ^ n) : z ∈ p ^ n := by
  have h1 : p ⊔ Ideal.span {s} = ⊤ := by
    by_contra hne
    have e := hp.eq_of_le hne le_sup_left
    apply hs
    rw [e]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self s)
  have h2 : IsCoprime (p ^ n) (Ideal.span {s}) := (Ideal.isCoprime_iff_sup_eq.2 h1).pow_left
  have h3 : (1 : A) ∈ p ^ n ⊔ Ideal.span {s} := by
    rw [Ideal.isCoprime_iff_sup_eq.1 h2]
    exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 h3
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hv
  have ez : z = z * u + r * (s * z) := by
    calc z = z * (u + r * s) := by rw [e, mul_one]
      _ = z * u + r * (s * z) := by ring
  rw [ez]
  exact add_mem (Ideal.mul_mem_left _ _ hu) (Ideal.mul_mem_left _ _ h)

theorem exists_notMem_mul_eq_uniformizer_mul {p : Ideal A} {π : A} (h1 : π ∈ p) (h2 : π ∉ p ^ 2) :
    ∃ s, s ∉ p ∧ ∀ y ∈ p, ∃ b, s * y = π * b := by
  have hd : p ∣ Ideal.span {π} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h1)
  obtain ⟨I, hI⟩ := hd
  have hI' : ¬ I ≤ p := fun hle => h2 (by
    have hm : π ∈ Ideal.span {π} := Ideal.mem_span_singleton_self π
    rw [hI] at hm
    rw [pow_two]
    exact Ideal.mul_mono_right hle hm)
  obtain ⟨s, hsI, hsp⟩ := SetLike.not_le_iff_exists.1 hI'
  refine ⟨s, hsp, fun y hy => ?_⟩
  have hm : s * y ∈ Ideal.span {π} := by
    rw [hI, mul_comm s y]
    exact Ideal.mul_mem_mul hy hsI
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hm
  exact ⟨b, by rw [← hb]; ring⟩

variable {p : Ideal A} {a : A → ℝ}

theorem one_of (h : Abv p a) {s : A} (hs : s ∉ p) : a s = 1 :=
  le_antisymm (h.le s) (not_lt.1 (mt (h.lt s).1 hs))

theorem le_pi (h : Abv p a) {π : A} (h1 : π ∈ p) (h2 : π ∉ p ^ 2) {y : A} (hy : y ∈ p) : a y ≤ a π := by
  obtain ⟨s, hs, hb⟩ := exists_notMem_mul_eq_uniformizer_mul h1 h2
  obtain ⟨b, e⟩ := hb y hy
  have := congrArg a e
  rw [h.mul, h.mul, one_of h hs, one_mul] at this
  rw [this]
  exact mul_le_of_le_one_right (h.nn π) (h.le b)

theorem pi_ne {π : A} (h2 : π ∉ p ^ 2) : π ≠ 0 := fun e => h2 (by rw [e]; exact zero_mem _)

theorem pi_pos (h : Abv p a) {π : A} (h2 : π ∉ p ^ 2) : 0 < a π := h.pos π (pi_ne h2)

theorem pi_lt (h : Abv p a) {π : A} (h1 : π ∈ p) : a π < 1 := (h.lt π).2 h1

theorem le_of_mem (h : Abv p a) {π : A} (h1 : π ∈ p) (h2 : π ∉ p ^ 2) (j : ℕ) {z : A} (hz : z ∈ p ^ j) :
    a z ≤ a π ^ j := by
  induction j generalizing z with
  | zero => rw [pow_zero]; exact h.le z
  | succ j ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on (C := fun r => a r ≤ a π ^ (j + 1)) hz (fun m hm n hn => ?_) (fun x y hx hy => ?_)
    · rw [h.mul, pow_succ]
      exact mul_le_mul (ih hm) (le_pi h h1 h2 hn) (h.nn n) (pow_nonneg (h.nn π) j)
    · exact (h.add x y).trans (max_le hx hy)

theorem mem_of_le [p.IsMaximal] (h : Abv p a) {π : A} (h1 : π ∈ p) (h2 : π ∉ p ^ 2) (j : ℕ) {z : A}
    (hz : a z ≤ a π ^ j) : z ∈ p ^ j := by
  induction j generalizing z with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ j ih =>
    obtain ⟨s, hs, hb⟩ := exists_notMem_mul_eq_uniformizer_mul h1 h2
    have hzp : z ∈ p := by
      refine (h.lt z).1 (lt_of_le_of_lt hz ?_)
      exact pow_lt_one₀ (h.nn π) (pi_lt h h1) (by omega)
    obtain ⟨b, e⟩ := hb z hzp
    have e' := congrArg a e
    rw [h.mul, h.mul, one_of h hs, one_mul] at e'
    have hb' : a b ≤ a π ^ j := by
      have : a π * a b ≤ a π * a π ^ j := by rw [← e', ← pow_succ']; exact hz
      exact le_of_mul_le_mul_left this (pi_pos h h2)
    refine mem_of_mul hs (j + 1) ?_
    rw [e, pow_succ']
    exact Ideal.mul_mem_mul h1 (ih hb')

theorem mem_pow_iff [p.IsMaximal] (h : Abv p a) {π : A} (h1 : π ∈ p) (h2 : π ∉ p ^ 2) (j : ℕ) (z : A) :
    z ∈ p ^ j ↔ a z ≤ a π ^ j :=
  ⟨le_of_mem h h1 h2 j, mem_of_le h h1 h2 j⟩

theorem exists_pi (hp : p ≠ ⊥) [p.IsPrime] : ∃ π, π ∈ p ∧ π ∉ p ^ 2 := by
  have := Ideal.pow_succ_lt_pow hp 1
  rw [pow_one] at this
  obtain ⟨π, h1, h2⟩ := SetLike.exists_of_lt this
  exact ⟨π, h1, h2⟩

end WeilDeligneDictionary.UltrametricDedekind

open Polynomial
namespace WeilDeligneDictionary.FixedPeriodDivisibility

theorem per {F : Type*} [Field F] [Fintype F] {q f : ℕ} (hc : Fintype.card F = q ^ f) (t : ℕ) (x : F) :
    x ^ q ^ (f * t) = x := by
  rw [pow_mul, ← hc]
  exact FiniteField.pow_card_pow t x

theorem dvd_of_fix {F : Type*} [Field F] [Fintype F] {q f : ℕ} (hq : 1 < q) (hf : 0 < f)
    (hc : Fintype.card F = q ^ f) {e : ℕ} (he : ∀ y : F, y ^ q ^ e = y) : f ∣ e := by
  by_contra hnd
  have hr : e % f ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hr' : ∀ y : F, y ^ q ^ (e % f) = y := fun y => by
    have := he y
    rw [← Nat.mod_add_div e f, pow_add, pow_mul, per hc] at this
    exact this
  have hne := FiniteField.X_pow_card_pow_sub_X_ne_zero F hr hq
  have hdeg := FiniteField.X_pow_card_pow_sub_X_natDegree_eq F hr hq
  have hsub : (Finset.univ : Finset F).val ⊆ (X ^ q ^ (e % f) - X : F[X]).roots := by
    intro y _
    rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, hr' y, sub_self]
  have h1 := card_le_degree_of_subset_roots hsub
  rw [hdeg, Finset.card_univ, hc] at h1
  have h2 : q ^ (e % f) < q ^ f := Nat.pow_lt_pow_right hq (Nat.mod_lt e hf)
  omega

theorem dvd_sub {F : Type*} [Field F] [Fintype F] {q f : ℕ} (hq : 1 < q) (hf : 0 < f)
    (hc : Fintype.card F = q ^ f) {a b : ℕ} (h : ∀ x : F, x ^ q ^ a = x ^ q ^ b) : (f : ℤ) ∣ (a : ℤ) - b := by
  have hb : b ≤ f * b := Nat.le_mul_of_pos_left b hf
  have step : ∀ y : F, y ^ q ^ (f * b - b + a) = y := by
    intro y
    have e1 : (y ^ q ^ (f * b - b)) ^ q ^ b = y := by
      rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hb, per hc]
    have e2 : (y ^ q ^ (f * b - b)) ^ q ^ a = y ^ q ^ (f * b - b + a) := by
      rw [← pow_mul, ← pow_add]
    rw [← e2, h, e1]
  have hd := dvd_of_fix hq hf hc step
  have hz : ((f * b - b + a : ℕ) : ℤ) = f * b - b + a := by
    rw [Nat.cast_add, Nat.cast_sub hb, Nat.cast_mul]
  have : (a : ℤ) - b = ((f * b - b + a : ℕ) : ℤ) - f * b := by rw [hz]; ring
  rw [this]
  exact _root_.dvd_sub (Int.natCast_dvd_natCast.2 hd) (dvd_mul_right _ _)

end WeilDeligneDictionary.FixedPeriodDivisibility
end
end
section
open NumberField LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
noncomputable section
namespace WeilDeligneDictionary.AlgebraicClosureAbsoluteValue

variable {x : LF}

theorem nn (u : x.Kb) : 0 ≤ closureAbs x u := spectralNorm_nonneg u

theorem nmul (u v : x.Kb) : closureAbs x (u * v) = closureAbs x u * closureAbs x v := LocalFieldPointExistence.nmul u v

theorem absK_add_le_max (u v : x.Kb) : closureAbs x (u + v) ≤ max (closureAbs x u) (closureAbs x v) := LocalFieldPointExistence.spectralNorm_add_le_max_norm u v

theorem nneg (u : x.Kb) : closureAbs x (-u) = closureAbs x u :=
  spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic u)

theorem absK_sub_le_max (u v : x.Kb) : closureAbs x (u - v) ≤ max (closureAbs x u) (closureAbs x v) := by
  rw [sub_eq_add_neg]
  exact (absK_add_le_max u (-v)).trans (by rw [nneg])

theorem absK_sub_comm (u v : x.Kb) : closureAbs x (u - v) = closureAbs x (v - u) := by
  rw [← neg_sub, nneg]

theorem npos {u : x.Kb} (hu : u ≠ 0) : 0 < closureAbs x u :=
  spectralNorm_zero_lt hu (Algebra.IsAlgebraic.isAlgebraic u)

theorem abs_algEquiv_eq (g : x.Kb ≃ₐ[x.K] x.Kb) (u : x.Kb) : closureAbs x (g u) = closureAbs x u :=
  (spectralNorm_eq_of_equiv g u).symm

def av (M : LocalFieldModel x) (N : Fld) (z : 𝓞 N) : ℝ := closureAbs x (M.ι ((z : N) : Qb))

theorem coe_algebraMap_algebraicIntegers (N : Fld) (z : 𝓞 N) : ((algebraMap (𝓞 N) Zb z : Zb) : Qb) = ((z : N) : Qb) := rfl

theorem av_lt_one_iff_mem_under (M : LocalFieldModel x) (N : Fld) (z : 𝓞 N) : av M N z < 1 ↔ z ∈ M.pt.P.under (𝓞 N) := by
  rw [Ideal.under, Ideal.mem_comap, M.ind]
  rfl

theorem abv (M : LocalFieldModel x) (N : Fld) [NumberField N] : UltrametricDedekind.Abv (M.pt.P.under (𝓞 N)) (av M N) where
  mul a b := by
    unfold av
    rw [← nmul, ← map_mul]
    rfl
  add a b := by
    unfold av
    have e : M.ι (((a + b : 𝓞 N) : N) : Qb) = M.ι ((a : N) : Qb) + M.ι ((b : N) : Qb) := by
      rw [← map_add]
      rfl
    rw [e]
    exact absK_add_le_max _ _
  le a := LocalFieldPointExistence.nzb M.ι (algebraMap (𝓞 N) Zb a)
  lt a := av_lt_one_iff_mem_under M N a
  pos a ha := by
    refine npos ?_
    rw [map_ne_zero]
    intro e
    apply ha
    exact RingOfIntegers.ext (Subtype.ext (by rw [e]; rfl))
  nn a := nn _

end WeilDeligneDictionary.AlgebraicClosureAbsoluteValue

open NumberField LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions
open WeilDeligneDictionary.AlgebraicClosureAbsoluteValue
namespace WeilDeligneDictionary.RamificationLocalGlobal

variable {x : LF} {M : LocalFieldModel x} {N : Fld} {L : IntermediateField x.K x.Kb}

theorem ext1 (G : Glue M N L) (w : x.W) : ∃ σ : L ≃ₐ[x.K] L, Rst σ w := by
  have := G.gal
  exact ⟨w.1.1.restrictNormal L, fun z => AlgEquiv.restrictNormal_commutes w.1.1 L z⟩

theorem mono (i : ℕ) : ramGroup L i ⊆ ramGroup L 0 := by
  intro σ hσ z ϖ hz hϖ hmax
  have := hσ z ϖ hz hϖ hmax
  rw [zero_add, pow_one]
  exact this.trans (pow_le_of_le_one (nn _) hϖ.le (by omega))

def inL (G : Glue M N L) (z : 𝓞 N) : L := ⟨M.ι ((z : N) : Qb), G.mem z⟩

theorem absK_le_uniformizer_of_lt_one (G : Glue M N L) [NumberField N] {π : 𝓞 N} (h1 : π ∈ M.pt.P.under (𝓞 N))
    (h2 : π ∉ (M.pt.P.under (𝓞 N)) ^ 2) (y : L) (hy : closureAbs x y < 1) : closureAbs x y ≤ av M N π := by
  by_cases y0 : closureAbs x (y : x.Kb) = 0
  · rw [y0]; exact nn _
  have ypos : 0 < closureAbs x y := lt_of_le_of_ne (nn _) (Ne.symm y0)
  obtain ⟨z, hz⟩ := G.dense (y : x.Kb) y.2 hy.le _ ypos
  have hv : closureAbs x (M.ι ((z : N) : Qb)) < 1 := by
    have e : M.ι ((z : N) : Qb) = (y : x.Kb) - ((y : x.Kb) - M.ι ((z : N) : Qb)) := by ring
    rw [e]
    exact lt_of_le_of_lt (absK_sub_le_max _ _) (max_lt hy (hz.trans hy))
  have hz' : z ∈ M.pt.P.under (𝓞 N) := (av_lt_one_iff_mem_under M N z).1 hv
  have hle := UltrametricDedekind.le_pi (abv M N) h1 h2 hz'
  have hyv : closureAbs x y ≤ max (closureAbs x (M.ι ((z : N) : Qb))) (closureAbs x ((y : x.Kb) - M.ι ((z : N) : Qb))) := by
    have e : (y : x.Kb) = M.ι ((z : N) : Qb) + ((y : x.Kb) - M.ι ((z : N) : Qb)) := by ring
    conv_lhs => rw [e]
    exact absK_add_le_max _ _
  rcases le_max_iff.1 hyv with h | h
  · exact h.trans hle
  · exact absurd (lt_of_le_of_lt h hz) (lt_irrefl _)

theorem closureAbs_uniformizer_eq (G : Glue M N L) [NumberField N] {π : 𝓞 N} (h1 : π ∈ M.pt.P.under (𝓞 N))
    (h2 : π ∉ (M.pt.P.under (𝓞 N)) ^ 2) (ϖ : L) (hϖ : closureAbs x ϖ < 1)
    (hmax : ∀ y : L, closureAbs x y < 1 → closureAbs x y ≤ closureAbs x ϖ) : closureAbs x ϖ = av M N π :=
  le_antisymm (absK_le_uniformizer_of_lt_one G h1 h2 ϖ hϖ) (hmax (inL G π) (UltrametricDedekind.pi_lt (abv M N) h1))

theorem exists_pi (M : LocalFieldModel x) (N : Fld) [NumberField N] :
    ∃ π : 𝓞 N, π ∈ M.pt.P.under (𝓞 N) ∧ π ∉ (M.pt.P.under (𝓞 N)) ^ 2 := by
  have hm := EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.under_max N M.pt.max
  have hb : M.pt.P.under (𝓞 N) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField N)
  have := hm.isPrime
  exact UltrametricDedekind.exists_pi hb

theorem mem_II_of_deg_eq_zero (M : LocalFieldModel x) {w : x.W} (hw : deg w = 0) : ((M.θ w : M.pt.W) : G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P :=
  ((WeilDeligneTheory.weil.ker M.pt _ (M.θ w).2).1).1 (by rw [M.deg, hw])

theorem key (M : LocalFieldModel x) (N : Fld) (w : x.W) (st : ((M.θ w : M.pt.W) : G) ∈ EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.FieldStabilizer₂ N) (z : 𝓞 N) :
    av M N (EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.rho N ⟨_, st⟩ z - z) = closureAbs x (w.1.1 (M.ι ((z : N) : Qb)) - M.ι ((z : N) : Qb)) := by
  unfold av
  have e : M.ι (((EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.rho N ⟨_, st⟩ z - z : 𝓞 N) : N) : Qb) =
      M.ι (((M.θ w : M.pt.W) : G) ((z : N) : Qb)) - M.ι ((z : N) : Qb) := by
    rw [← map_sub]
    rfl
  rw [e, M.eq]

theorem ram_iff (G : Glue M N L) (i : ℕ) (w : x.W) (σ : L ≃ₐ[x.K] L) (hw : deg w = 0) (hr : Rst σ w) :
    σ ∈ ramGroup L i ↔ EpsilonArtinConductor.InRam N M.pt.P i (M.θ w) := by
  have : NumberField N := { to_finiteDimensional := G.lev.1 }
  have := EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.under_max N M.pt.max
  obtain ⟨π, h1, h2⟩ := exists_pi M N
  have st := EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.mem_stabilizer_of_mem_inertia₂ G.lev (mem_II_of_deg_eq_zero M hw)
  have cz : ∀ z : L, ((σ z - z : L) : x.Kb) = w.1.1 z - z := fun z => by
    rw [← hr z]
    rfl
  constructor
  · intro hσ
    rw [EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.inRam_iff st]
    intro z
    rw [UltrametricDedekind.mem_pow_iff (abv M N) h1 h2, key M N w st]
    have := hσ (inL G z) (inL G π) ((abv M N).le z) (UltrametricDedekind.pi_lt (abv M N) h1) (absK_le_uniformizer_of_lt_one G h1 h2)
    rw [cz] at this
    exact this
  · intro hin z ϖ hz hϖ hmax
    rw [closureAbs_uniformizer_eq G h1 h2 ϖ hϖ hmax, cz]
    have hA := (EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.inRam_iff st).1 hin
    have δpos : 0 < av M N π ^ (i + 1) := pow_pos (UltrametricDedekind.pi_pos (abv M N) h2) _
    obtain ⟨z0, hz0⟩ := G.dense (z : x.Kb) z.2 hz _ δpos
    set u : x.Kb := (z : x.Kb)
    set v : x.Kb := M.ι ((z0 : N) : Qb)
    have e : w.1.1 u - u = (w.1.1 (u - v) - (u - v)) + (w.1.1 v - v) := by rw [map_sub]; ring
    have b1 : closureAbs x (w.1.1 (u - v) - (u - v)) ≤ av M N π ^ (i + 1) := by
      refine (absK_sub_le_max _ _).trans ?_
      rw [abs_algEquiv_eq, max_self]
      exact hz0.le
    have b2 : closureAbs x (w.1.1 v - v) ≤ av M N π ^ (i + 1) := by
      rw [← key M N w st]
      exact UltrametricDedekind.le_of_mem (abv M N) h1 h2 (i + 1) (hA z0)
    rw [e]
    exact (absK_add_le_max _ _).trans (max_le b1 b2)

end WeilDeligneDictionary.RamificationLocalGlobal
end
end
section
open NumberField LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions AutomorphyLiftingStatement
open WeilDeligneDictionary.AlgebraicClosureAbsoluteValue WeilDeligneDictionary.RamificationLocalGlobal
noncomputable section
namespace WeilDeligneDictionary.RamificationGroupsAgree

variable {x : LF} {M : LocalFieldModel x} {N : Fld} {L : IntermediateField x.K x.Kb}

theorem one_abs : closureAbs x (1 : x.Kb) = 1 := spectralNorm_one

theorem agree (G : Glue M N L) (w g : x.Kb ≃ₐ[x.K] x.Kb)
    (h : ∀ t : 𝓞 N, w (M.ι ((t : N) : Qb)) = g (M.ι ((t : N) : Qb))) (u : x.Kb) (hu : u ∈ L) : w u = g u := by
  have small : ∀ u ∈ L, closureAbs x u ≤ 1 → w u = g u := by
    intro u hu h1
    by_contra hne
    have hpos : 0 < closureAbs x (w u - g u) := npos (sub_ne_zero.2 hne)
    obtain ⟨t, ht⟩ := G.dense u hu h1 _ hpos
    have e : w u - g u = w (u - M.ι ((t : N) : Qb)) - g (u - M.ι ((t : N) : Qb)) := by
      rw [map_sub, map_sub, h t]
      ring
    have hle : closureAbs x (w u - g u) ≤ closureAbs x (u - M.ι ((t : N) : Qb)) := by
      rw [e]
      refine (absK_sub_le_max _ _).trans ?_
      rw [abs_algEquiv_eq, abs_algEquiv_eq, max_self]
    linarith
  by_cases h1 : closureAbs x u ≤ 1
  · exact small u hu h1
  · have u0 : u ≠ 0 := by
      rintro rfl
      apply h1
      rw [show closureAbs x (0 : x.Kb) = 0 from spectralNorm_zero]
      exact zero_le_one
    have hinv : closureAbs x u⁻¹ ≤ 1 := by
      have e := nmul u u⁻¹
      rw [mul_inv_cancel₀ u0, one_abs] at e
      by_contra hc
      have h1' := lt_of_not_ge h1
      have hc' := lt_of_not_ge hc
      nlinarith [nn u⁻¹, nn u]
    have := small u⁻¹ (inv_mem hu) hinv
    rw [map_inv₀, map_inv₀] at this
    exact inv_injective this

theorem surj (Gl : Glue M N L) (σ : L ≃ₐ[x.K] L) (hσ : σ ∈ ramGroup L 0) : ∃ w, deg w = 0 ∧ Rst σ w := by
  have : NumberField N := { to_finiteDimensional := Gl.lev.1 }
  have := EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.under_max N M.pt.max
  obtain ⟨π, h1, h2⟩ := exists_pi M N
  have := Gl.gal
  let g : x.Kb ≃ₐ[x.K] x.Kb := σ.liftNormal x.Kb
  have hg : ∀ z : L, g z = σ z := fun z => AlgEquiv.liftNormal_commutes σ x.Kb z
  obtain ⟨res, hres, -, -⟩ := LocalCorrespondence.Fin0.dw1 x M.pt M.c M.ι M.pre
  set d : G := ((res g : M.pt.D) : G) with hdd
  have hdD : d ∈ M.pt.D := (res g).2
  have hdk : d ∈ Gal M.pt.k := hdD.2
  have hdst : d ∈ EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.FieldStabilizer₂ N := EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.mem_st Gl.lev hdk
  have hres0 : ∀ z : 𝓞 N, EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.rho N ⟨d, hdst⟩ z - z ∈ M.pt.P.under (𝓞 N) := by
    intro z
    rw [← av_lt_one_iff_mem_under]
    have e : av M N (EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.rho N ⟨d, hdst⟩ z - z) = closureAbs x ((σ (inL Gl z) - inL Gl z : L) : x.Kb) := by
      unfold av
      have e1 : M.ι (((EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.rho N ⟨d, hdst⟩ z - z : 𝓞 N) : N) : Qb) =
          M.ι (d ((z : N) : Qb)) - M.ι ((z : N) : Qb) := by
        rw [← map_sub]
        rfl
      rw [e1, hdd, hres]
      rw [show ((σ (inL Gl z) - inL Gl z : L) : x.Kb) = (σ (inL Gl z) : x.Kb) - M.ι ((z : N) : Qb) from rfl, ← hg]
      rfl
    rw [e]
    have := hσ (inL Gl z) (inL Gl π) ((abv M N).le z) (UltrametricDedekind.pi_lt (abv M N) h1) (absK_le_uniformizer_of_lt_one Gl h1 h2)
    rw [zero_add, pow_one] at this
    exact lt_of_le_of_lt this (UltrametricDedekind.pi_lt (abv M N) h1)
  obtain ⟨w0, hw0W, hw0⟩ := WeilDeligneTheory.weil.dense M.pt N Gl.lev.1 d hdD
  have fixN : ∀ t : Qb, t ∈ N → d t = w0 t := by
    intro t ht
    have h3 := (IntermediateField.mem_fixingSubgroup_iff N _).1 hw0 t ht
    have e : w0 ((w0⁻¹ * d) t) = d t := by
      change (w0 * (w0⁻¹ * d)) t = d t
      rw [mul_inv_cancel_left]
    rw [← e, h3]
  obtain ⟨n, hn⟩ := (WeilDeligneTheory.weil.mem M.pt w0).1 hw0W
  have hdeg := WeilDeligneTheory.weil.uniq M.pt w0 n hn
  obtain ⟨-, a, b, hab, hP⟩ := hn
  let y := WeilDeligneTheory.ptP N Gl.lev.1 M.pt.P M.pt.max
  have hle : M.pt.IsLocalExtension y := ⟨Gl.lev.2.1, rfl⟩
  obtain ⟨hyW, f, hf, hq, hdegf, -, -⟩ := WeilDeligneTheory.weil.sub M.pt y hle
  have := EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.finite_quot N M.pt.max
  let : Fintype (𝓞 N ⧸ M.pt.P.under (𝓞 N)) := Fintype.ofFinite _
  let : Field (𝓞 N ⧸ M.pt.P.under (𝓞 N)) := Ideal.Quotient.field _
  have hcard : Fintype.card (𝓞 N ⧸ M.pt.P.under (𝓞 N)) = M.pt.q ^ f := by
    rw [← hq, ← Nat.card_eq_fintype_card]
    rfl
  have hq1 : 1 < M.pt.q := (WeilDeligneTheory.weil.phi M.pt).2.2.1
  have hpow : ∀ t : 𝓞 N ⧸ M.pt.P.under (𝓞 N), t ^ M.pt.q ^ a = t ^ M.pt.q ^ b := by
    intro t
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective t
    rw [← map_pow, ← map_pow, Ideal.Quotient.eq]
    change algebraMap (𝓞 N) Zb (z ^ M.pt.q ^ a - z ^ M.pt.q ^ b) ∈ M.pt.P
    have hz := hP (algebraMap (𝓞 N) Zb z)
    have hw : w0 • algebraMap (𝓞 N) Zb z - algebraMap (𝓞 N) Zb z ∈ M.pt.P := by
      have e : w0 • algebraMap (𝓞 N) Zb z = algebraMap (𝓞 N) Zb (EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.rho N ⟨d, hdst⟩ z) := by
        rw [EpsilonArtinConductor.AutomorphismRamificationGroups₂.RingOfIntegersRamification.am_rho]
        apply RingOfIntegers.ext
        exact (fixN _ (z : N).2).symm
      rw [e, ← map_sub]
      exact hres0 z
    have hd2 : (w0 • algebraMap (𝓞 N) Zb z) ^ M.pt.q ^ b - (algebraMap (𝓞 N) Zb z) ^ M.pt.q ^ b ∈ M.pt.P := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (w0 • algebraMap (𝓞 N) Zb z) (algebraMap (𝓞 N) Zb z) (M.pt.q ^ b)
      rw [hc]
      exact Ideal.mul_mem_right _ _ hw
    have e2 : algebraMap (𝓞 N) Zb (z ^ M.pt.q ^ a - z ^ M.pt.q ^ b) =
        ((w0 • algebraMap (𝓞 N) Zb z) ^ M.pt.q ^ b - (algebraMap (𝓞 N) Zb z) ^ M.pt.q ^ b) -
        ((w0 • algebraMap (𝓞 N) Zb z) ^ M.pt.q ^ b - (algebraMap (𝓞 N) Zb z) ^ M.pt.q ^ a) := by
      rw [map_sub, map_pow, map_pow]
      ring
    rw [e2]
    exact sub_mem hd2 hz
  obtain ⟨m, hm⟩ := FixedPeriodDivisibility.dvd_sub hq1 hf hcard hpow
  have hphi := WeilDeligneTheory.weil.phi y
  have hΦy : WeilDeligneTheory.Phi y.k y.P ∈ y.W := hphi.1
  have hΦ : WeilDeligneTheory.Phi y.k y.P ∈ M.pt.W ⊓ Gal N := hyW ▸ hΦy
  have hΦW : WeilDeligneTheory.Phi y.k y.P ∈ M.pt.W := (Subgroup.mem_inf.1 hΦ).1
  have hΦN : WeilDeligneTheory.Phi y.k y.P ∈ Gal N := (Subgroup.mem_inf.1 hΦ).2
  have hΦdeg : WeilDeligneTheory.deg M.pt.k M.pt.P (WeilDeligneTheory.Phi y.k y.P) = -f := by
    rw [hdegf _ hΦy, hphi.2.1]
    ring
  have hW : w0 * WeilDeligneTheory.Phi y.k y.P ^ m ∈ M.pt.W := mul_mem hw0W (zpow_mem hΦW m)
  have hdeg0 : WeilDeligneTheory.deg M.pt.k M.pt.P (w0 * WeilDeligneTheory.Phi y.k y.P ^ m) = 0 := by
    rw [WeilDeligneTheory.weil.mul M.pt _ hw0W _ (zpow_mem hΦW m), WeilDeligneTheory.weil_deg_zpow₃ WeilDeligneTheory.weil M.pt hΦW, hΦdeg, hdeg, hab, hm]
    ring
  have hfix : ∀ t : Qb, t ∈ N → (w0 * WeilDeligneTheory.Phi y.k y.P ^ m) t = d t := by
    intro t ht
    have e1 : (WeilDeligneTheory.Phi y.k y.P ^ m) t = t := (IntermediateField.mem_fixingSubgroup_iff N _).1 (zpow_mem hΦN m) t ht
    change w0 ((WeilDeligneTheory.Phi y.k y.P ^ m) t) = d t
    rw [e1, fixN t ht]
  refine ⟨M.θ.symm ⟨_, hW⟩, ?_, ?_⟩
  · have := M.deg (M.θ.symm ⟨_, hW⟩)
    rw [MulEquiv.apply_symm_apply] at this
    rw [← this]
    exact hdeg0
  · intro z
    rw [← hg z]
    refine agree Gl g (M.θ.symm ⟨_, hW⟩).1.1 (fun t => ?_) z z.2
    rw [← hres, ← M.eq, MulEquiv.apply_symm_apply]
    exact congrArg M.ι (hfix _ (t : N).2).symm

end WeilDeligneDictionary.RamificationGroupsAgree
end
end
section
noncomputable section
namespace WeilDeligneDictionary

theorem kRam : RamificationGroupCompatibility := fun _ _ _ _ G =>
  ⟨fun w => RamificationLocalGlobal.ext1 G w, fun σ hσ => RamificationGroupsAgree.surj G σ hσ, fun i => RamificationLocalGlobal.mono i,
    fun i w σ hw hr => RamificationLocalGlobal.ram_iff G i w σ hw hr⟩

end WeilDeligneDictionary

end
end
