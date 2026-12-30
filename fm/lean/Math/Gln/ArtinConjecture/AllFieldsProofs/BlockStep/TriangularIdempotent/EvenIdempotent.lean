import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.TriangularIdempotent.InvariantFlagStep
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LetterPolynomialDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Matrix
namespace ArtinAllFieldsProofs.IdempotentCompression

variable {p h : ℕ} [Fact p.Prime] {ι k : Type} [Field k]
  (v : ι → Matrix (Fin h) (Fin h) k) (θ : ι → k) (𝒯 : Set ι)

def pr (w : List ι) : Matrix (Fin h) (Fin h) k × k := ((w.map v).prod, (w.map θ).prod)

theorem wordProd_append₂ (w₁ w₂ : List ι) : pr v θ (w₁ ++ w₂) = pr v θ w₁ * pr v θ w₂ := by
  simp [pr]

def evenWords (p : ℕ) : Set (List ι) := {w | p - 1 ∣ w.length ∧ ∀ ν ∈ w, ν ∈ 𝒯}

def evenMon (p : ℕ) : Submonoid (Matrix (Fin h) (Fin h) k × k) where
  carrier := pr v θ '' evenWords 𝒯 p
  one_mem' := ⟨[], ⟨by simp, by simp⟩, by simp [pr, Prod.one_eq_mk]⟩
  mul_mem' := by
    rintro _ _ ⟨w₁, h₁, rfl⟩ ⟨w₂, h₂, rfl⟩
    refine ⟨w₁ ++ w₂, ⟨by simpa using dvd_add h₁.1 h₂.1, fun ν hν => ?_⟩, wordProd_append₂ v θ w₁ w₂⟩
    rcases List.mem_append.1 hν with hν | hν
    · exact h₁.2 ν hν
    · exact h₂.2 ν hν

def evenAlg (p : ℕ) : Subalgebra k (Matrix (Fin h) (Fin h) k × k) := Algebra.adjoin k (evenMon v θ 𝒯 p)

theorem evenAlg_eq_span : (evenAlg v θ 𝒯 p).toSubmodule = Submodule.span k (pr v θ '' evenWords 𝒯 p) := by
  rw [evenAlg, Algebra.adjoin_eq_span, Submonoid.closure_eq]
  rfl

def Inv (W : Submodule k (Fin h → k)) : Prop := ∀ ν ∈ 𝒯, ∀ x ∈ W, v ν *ᵥ x ∈ W

variable {v θ 𝒯}

theorem Inv.word {W : Submodule k (Fin h → k)} (hW : Inv v 𝒯 W) {w : List ι} (hw : ∀ ν ∈ w, ν ∈ 𝒯)
    {x : Fin h → k} (hx : x ∈ W) : (w.map v).prod *ᵥ x ∈ W := by
  induction w with
  | nil => simpa
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    exact hW a (hw a (by simp)) _ (ih fun ν hν => hw ν (List.mem_cons_of_mem _ hν))

theorem Inv.even {W : Submodule k (Fin h → k)} (hW : Inv v 𝒯 W) {P : Matrix (Fin h) (Fin h) k × k}
    (hP : P ∈ evenAlg v θ 𝒯 p) {x : Fin h → k} (hx : x ∈ W) : P.1 *ᵥ x ∈ W := by
  rw [← Subalgebra.mem_toSubmodule, evenAlg_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem y hy => obtain ⟨w, hw, rfl⟩ := hy; exact hW.word hw.2 hx
  | zero => simp
  | add a b _ _ ha hb => rw [Prod.fst_add, Matrix.add_mulVec]; exact W.add_mem ha hb
  | smul r a _ ha => rw [Prod.smul_fst, Matrix.smul_mulVec]; exact W.smul_mem r ha

theorem scalar_word {W W' : Submodule k (Fin h → k)} (hW : Inv v 𝒯 W) {ζ : k}
    (hs : ∀ ν ∈ 𝒯, ∀ x ∈ W', v ν *ᵥ x - (ζ * θ ν) • x ∈ W) {w : List ι} (hw : ∀ ν ∈ w, ν ∈ 𝒯)
    {x : Fin h → k} (hx : x ∈ W') :
    (w.map v).prod *ᵥ x - (ζ ^ w.length * (w.map θ).prod) • x ∈ W := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    have h1 := hW a ha _ (ih fun ν hν => hw ν (List.mem_cons_of_mem _ hν))
    have h2 := W.smul_mem (ζ ^ w.length * (w.map θ).prod) (hs a ha x hx)
    have := W.add_mem h1 h2
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_sub, sub_add_sub_cancel, smul_smul] at this
    rw [List.map_cons, List.prod_cons, List.length_cons, List.map_cons, List.prod_cons, pow_succ]
    convert this using 3
    ring

theorem scalar_even {W W' : Submodule k (Fin h → k)} (hW : Inv v 𝒯 W) {ζ : k} (hζ : ζ ^ (p - 1) = 1)
    (hs : ∀ ν ∈ 𝒯, ∀ x ∈ W', v ν *ᵥ x - (ζ * θ ν) • x ∈ W)
    {P : Matrix (Fin h) (Fin h) k × k} (hP : P ∈ evenAlg v θ 𝒯 p)
    {x : Fin h → k} (hx : x ∈ W') : P.1 *ᵥ x - P.2 • x ∈ W := by
  rw [← Subalgebra.mem_toSubmodule, evenAlg_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    obtain ⟨n, hn⟩ := hw.1
    have := scalar_word hW hs hw.2 hx
    rwa [hn, pow_mul, hζ, one_pow, one_mul] at this
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Prod.fst_add, Prod.snd_add, Matrix.add_mulVec, add_smul, add_sub_add_comm]; exact W.add_mem ha hb
  | smul r a _ ha =>
    rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mulVec, smul_assoc, ← smul_sub]; exact W.smul_mem r ha

noncomputable section
variable (ch : (p : k) = 0) (v θ 𝒯)
include ch

def pf : ZMod p →+* k :=
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ch
  ZMod.castHom dvd_rfl k

def zc (u : (ZMod p)ˣ) : k := pf ch (u : ZMod p)

theorem zc_pow_card_sub_one_eq_one (u : (ZMod p)ˣ) : zc ch u ^ (p - 1) = 1 := by
  rw [zc, ← map_pow, ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one, map_one]

theorem sum_character_pow_eq_ite (n : ℕ) : ∑ u, zc ch u ^ n = if p - 1 ∣ n then -1 else 0 := by
  simp only [zc, ← map_pow, ← map_sum]
  have := FiniteField.sum_pow_units (ZMod p) n
  rw [ZMod.card] at this
  rw [this]
  split <;> simp

def tw (u : (ZMod p)ˣ) : MonoidAlgebra k (FreeMonoid 𝒯) →ₐ[k] Matrix (Fin h) (Fin h) k × k :=
  MonoidAlgebra.lift k (Matrix (Fin h) (Fin h) k × k) (FreeMonoid 𝒯)
    (FreeMonoid.lift fun ν : 𝒯 => zc ch u • ((v ν.1, θ ν.1) : Matrix (Fin h) (Fin h) k × k))

theorem tw_single (u : (ZMod p)ˣ) (w : FreeMonoid 𝒯) (c : k) :
    tw v θ 𝒯 ch u (MonoidAlgebra.single w c) =
      (c * zc ch u ^ w.toList.length) • pr v θ (w.toList.map Subtype.val) := by
  rw [tw, MonoidAlgebra.lift_single, mul_smul, FreeMonoid.lift_apply]
  congr 1
  induction w.toList with
  | nil => simp [pr, Prod.one_eq_mk]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ', List.map_cons, smul_mul_smul_comm]
    simp [pr]

theorem tw_of (u : (ZMod p)ˣ) (ν : 𝒯) :
    tw v θ 𝒯 ch u (MonoidAlgebra.single (FreeMonoid.of ν) 1) = zc ch u • ((v ν.1, θ ν.1) : Matrix (Fin h) (Fin h) k × k) := by
  rw [tw_single]
  simp [pr]

theorem tw_avg (Q : MonoidAlgebra k (FreeMonoid 𝒯)) : - ∑ u, tw v θ 𝒯 ch u Q ∈ evenAlg v θ 𝒯 p := by
  induction Q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Finset.sum_add_distrib, neg_add]
    exact add_mem ha hb
  | single w c =>
    simp only [tw_single, ← Finset.sum_smul, ← Finset.mul_sum, sum_character_pow_eq_ite]
    split
    · rename_i hd
      simp only [mul_neg, mul_one, neg_smul, neg_neg]
      refine Subalgebra.smul_mem _ (Algebra.subset_adjoin (s := (evenMon v θ 𝒯 p : Set (Matrix (Fin h) (Fin h) k × k))) ⟨_, ⟨?_, ?_⟩, rfl⟩) c
      · simpa using hd
      · intro ν hν
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hν
        exact a.2
    · simp

theorem tw_inv {W : Submodule k (Fin h → k)} (hW : Inv v 𝒯 W) (u : (ZMod p)ˣ)
    (Q : MonoidAlgebra k (FreeMonoid 𝒯)) {x : Fin h → k} (hx : x ∈ W) : (tw v θ 𝒯 ch u Q).1 *ᵥ x ∈ W := by
  induction Q using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Prod.fst_add, Matrix.add_mulVec]; exact W.add_mem ha hb
  | single w c =>
    rw [tw_single, Prod.smul_fst, Matrix.smul_mulVec]
    exact W.smul_mem _ (hW.word (fun ν hν => by obtain ⟨a, _, rfl⟩ := List.mem_map.1 hν; exact a.2) hx)

theorem step_dichotomy {W W' : Submodule k (Fin h → k)} (hW : Inv v 𝒯 W) (hW' : Inv v 𝒯 W') (le : W ≤ W')
    (simple : ∀ N : Submodule k (Fin h → k), W ≤ N → N ≤ W' → Inv v 𝒯 N → N = W ∨ N = W') :
    (∃ ζ : k, ζ ^ (p - 1) = 1 ∧ ∀ ν ∈ 𝒯, ∀ x ∈ W', v ν *ᵥ x - (ζ * θ ν) • x ∈ W) ∨
    ∃ P ∈ evenAlg v θ 𝒯 p, P.2 = 1 ∧ ∀ x ∈ W', P.1 *ᵥ x ∈ W := by
  let ρ := fun u => (AlgHom.fst k (Matrix (Fin h) (Fin h) k) k).comp (tw v θ 𝒯 ch u)
  let χ := fun u => (AlgHom.snd k (Matrix (Fin h) (Fin h) k) k).comp (tw v θ 𝒯 ch u)
  have st : ∀ u, IsStep (ρ u) W W' := fun u =>
    ⟨le, fun Q x hx => tw_inv v θ 𝒯 ch hW u Q hx, fun Q x hx => tw_inv v θ 𝒯 ch hW' u Q hx,
      fun N h1 h2 h3 => simple N h1 h2 fun ν hν x hx => by
        have := N.smul_mem (zc ch u)⁻¹ (h3 (MonoidAlgebra.single (FreeMonoid.of ⟨ν, hν⟩) 1) x hx)
        have hz : zc ch u ≠ 0 := (u.isUnit.map (pf ch)).ne_zero
        simpa [ρ, tw_of, Matrix.smul_mulVec, smul_smul, hz] using this⟩
  by_cases H : ∀ u c, ¬ ∀ x, ∀ a ∈ W', ρ u x *ᵥ a - χ c x • a ∈ W
  · obtain ⟨Q, h1, h2⟩ := exists_kill ρ χ st H
    refine Or.inr ⟨_, tw_avg v θ 𝒯 ch Q, ?_, fun x hx => ?_⟩
    · have hs := sum_character_pow_eq_ite (k := k) ch 0
      simp only [pow_zero, dvd_zero, if_true] at hs
      have e : ∀ c, (tw v θ 𝒯 ch c Q).2 = 1 := h1
      simp only [Prod.snd_neg, Prod.snd_sum, e]
      rw [hs, neg_neg]
    · rw [Prod.fst_neg, Matrix.neg_mulVec, Prod.fst_sum, Matrix.sum_mulVec]
      exact W.neg_mem (W.sum_mem fun u _ => h2 u x hx)
  · push Not at H
    obtain ⟨u, c, hsc⟩ := H
    have hz : zc ch u ≠ 0 := (u.isUnit.map (pf ch)).ne_zero
    refine Or.inl ⟨zc ch c / zc ch u, by rw [div_pow, zc_pow_card_sub_one_eq_one, zc_pow_card_sub_one_eq_one, div_one], fun ν hν x hx => ?_⟩
    have := W.smul_mem (zc ch u)⁻¹ (hsc (MonoidAlgebra.single (FreeMonoid.of ⟨ν, hν⟩) 1) x hx)
    simp only [ρ, χ, AlgHom.comp_apply, AlgHom.fst_apply, AlgHom.snd_apply, tw_of, Prod.smul_fst, Prod.smul_snd,
      Matrix.smul_mulVec, smul_sub, smul_smul, smul_eq_mul] at this
    rw [inv_mul_cancel₀ hz, one_smul] at this
    convert this using 3
    ring

end
end ArtinAllFieldsProofs.IdempotentCompression
