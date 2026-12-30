import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.AllFields.Monodromy.LocalFiniteGeneration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CharacterLiftTorsionFree
open ArtinSoluble

variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [CommGroup Q] [TopologicalSpace Q] [IsFiniteZpModule p Q]

theorem padicInt_eq_one_of_isOfFinOrder {x : Multiplicative ℤ_[p]} (h : IsOfFinOrder x) : x = 1 := by
  obtain ⟨n, hn, e⟩ := (isOfFinOrder_iff_pow_eq_one).1 h
  have e' : (n : ℤ_[p]) * x.toAdd = 0 := by
    have := congrArg Multiplicative.toAdd e
    simpa [toAdd_pow, nsmul_eq_mul] using this
  rcases mul_eq_zero.1 e' with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hn.ne')
  · exact congrArg Multiplicative.ofAdd h0

theorem isPGroup_torsion : IsPGroup p (CommGroup.torsion Q) := by
  intro t
  obtain ⟨m, hm, e⟩ := (isOfFinOrder_iff_pow_eq_one).1 t.2
  obtain ⟨a, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.out.one_lt.ne'
  refine ⟨a, Subtype.ext ?_⟩
  set s : Q := (t : Q) ^ p ^ a
  have hs : s ^ r = 1 := by rw [← pow_mul]; exact e
  have hcop : ∀ n : ℕ, (p ^ n).Coprime (orderOf s) := fun n =>
    Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hs)
      (Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hr))
  have : s = 1 := IsFiniteZpModule.eq_one fun U => by
    obtain ⟨n, hn⟩ := IsFiniteZpModule.pow_mem U s
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (hcop n)
    rw [← hk]; exact U.pow_mem hn k
  simpa using this

theorem torsionFree_of_lift
    (h : ∀ χ : Q →* Multiplicative (ZMod p), ∃ ψ : Q →* Multiplicative ℤ_[p],
      ∀ x, PadicInt.toZMod (ψ x).toAdd = (χ x).toAdd) : IsMulTorsionFree Q := by
  classical
  have key : CommGroup.torsion Q = ⊥ := by
    by_contra hne
    obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) Q
    have : Nontrivial (CommGroup.torsion Q) := (Subgroup.nontrivial_iff_ne_bot _).2 hne
    obtain ⟨f, hf⟩ := ArtinAllFields.LocalFinite.exists_char (isPGroup_torsion (p := p) (Q := Q))
    let χ : Q →* Multiplicative (ZMod p) := f.comp ((MonoidHom.fst _ _).comp e.toMonoidHom)
    obtain ⟨ψ, hψ⟩ := h χ
    obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
    have het : e t = (t, 1) := by rw [← he t]; simp
    have h1 : ψ t = 1 := padicInt_eq_one_of_isOfFinOrder (ψ.isOfFinOrder (show IsOfFinOrder (t : Q) from t.2))
    have h2 := hψ t
    have h3 : χ t = f t := by
      simp only [χ]
      exact congrArg (fun z => f z.1) het
    rw [h1, h3, ht] at h2
    simp at h2
  refine ⟨fun n hn a b hab => ?_⟩
  have hab' : a ^ n = b ^ n := hab
  have : (a * b⁻¹) ^ n = 1 := by rw [mul_pow, hab', inv_pow, mul_inv_cancel]
  have m : a * b⁻¹ ∈ CommGroup.torsion Q :=
    (isOfFinOrder_iff_pow_eq_one).2 ⟨n, Nat.pos_of_ne_zero hn, this⟩
  rw [key] at m
  exact mul_inv_eq_one.1 m

end ArtinAllFieldsProofs.CharacterLiftTorsionFree
