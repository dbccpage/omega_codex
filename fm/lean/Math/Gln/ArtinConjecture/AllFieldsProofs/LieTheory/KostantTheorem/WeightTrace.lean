import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WeightTraceStatement
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.KostantWeightTrace
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM

variable {V : Type} [AddCommGroup V] [Module ℂ V]

lemma tr_central {r n : ℕ} (E : Fin r → Fin n → Fin n → Module.End ℂ V) (hg : ∀ t, GlRel (E t))
    (hc : BlocksCommute E) (t t' : Fin r) (m p : Fin n) :
    (∑ k, E t k k) * E t' m p = E t' m p * ∑ k, E t k k := by
  by_cases h : t = t'
  · subst h
    rw [← sub_eq_zero, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun k _ => hg t k k m p), Finset.sum_sub_distrib]
    simp
  · rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => hc t t' h k k m p)

lemma tr_scalar {r n : ℕ} (E : Fin r → Fin n → Fin n → Module.End ℂ V) (lam : Fin r → Fin n → ℤ)
    (hg : ∀ t, GlRel (E t)) (hc : BlocksCommute E) (hi : IsJointIrreducibleHighestWeight E lam) (t : Fin r) (u : V) :
    (∑ k, E t k k) u = ((∑ k, lam t k : ℤ) : ℂ) • u := by
  obtain ⟨⟨v, hv0, hv, -⟩, hirr⟩ := hi
  let U : Submodule ℂ V := LinearMap.ker ((∑ k, E t k k) - ((∑ k, lam t k : ℤ) : ℂ) • (1 : Module.End ℂ V))
  have hmem : ∀ w, w ∈ U ↔ (∑ k, E t k k) w = ((∑ k, lam t k : ℤ) : ℂ) • w := by
    intro w
    simp only [U, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
  have hvU : v ∈ U := by
    rw [hmem, LinearMap.sum_apply, Int.cast_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl (fun k _ => hv t k)
  rcases hirr U (by
    intro t' m p w hw
    rw [hmem] at hw ⊢
    have h := LinearMap.congr_fun (tr_central E hg hc t t' m p) w
    simp only [Module.End.mul_apply] at h
    rw [h, hw, map_smul]) with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ hvU)) hv0
  · exact (hmem u).1 (h ▸ Submodule.mem_top)

lemma main {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V)
    (lam μ : Fin r → Fin (a + b) → ℤ) (φ : Finset (Fin (r * (a * b))) → V)
    (hg : ∀ t, GlRel (E t)) (hc : BlocksCommute E) (hi : IsJointIrreducibleHighestWeight E lam) (hφ : φ ≠ 0)
    (hx : ∀ t x, GxM E t x x φ = (μ t (Fin.castAdd b x) : ℂ) • φ)
    (hy : ∀ t y, GyM E t y y φ = (μ t (Fin.natAdd a y) : ℂ) • φ) (t : Fin r) :
    ∑ k, μ t k = ∑ k, lam t k := by
  obtain ⟨S, hS⟩ := Function.ne_iff.1 hφ
  have key : ((∑ k, μ t k : ℤ) : ℂ) • φ S = (∑ k, E t k k) (φ S) := by
    have hX : ∑ x : Fin a, GxM E t x x φ S = ∑ x : Fin a, (μ t (Fin.castAdd b x) : ℂ) • φ S :=
      Finset.sum_congr rfl (fun x _ => congrFun (hx t x) S)
    have hY : ∑ y : Fin b, GyM E t y y φ S = ∑ y : Fin b, (μ t (Fin.natAdd a y) : ℂ) • φ S :=
      Finset.sum_congr rfl (fun y _ => congrFun (hy t y) S)
    rw [Int.cast_sum, Finset.sum_smul, Fin.sum_univ_add, ← hX, ← hY, LinearMap.sum_apply, Fin.sum_univ_add]
    simp only [GxM, GyM, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b)))]
    abel
  rw [tr_scalar E lam hg hc hi t, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at key
  rcases key with h | h
  · exact_mod_cast sub_eq_zero.1 h
  · exact absurd h hS

end ArtinAllFieldsLemmas.KostantWeightTrace

theorem ArtinAllFieldsProofs.P3_11.kosTrJ_holds : ArtinAllFieldsProofs.P3_11.KosTrJ := by
  unfold ArtinAllFieldsProofs.P3_11.KosTrJ
  intro V _ _ _ r a b E lam μ φ hg hc hi hφ hx hy t
  exact ArtinAllFieldsLemmas.KostantWeightTrace.main E lam μ φ hg hc hi hφ hx hy t
