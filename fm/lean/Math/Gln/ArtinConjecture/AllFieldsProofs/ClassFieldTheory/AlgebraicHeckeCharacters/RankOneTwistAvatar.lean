import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Dual
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Polynomial Filter

namespace ArtinAllFieldsLemmas.TrivialTwistPadicAvatar
open ArtinSoluble ArtinSoluble.Z

theorem natDegree_ofRoots' (s : Multiset ℂ) (h : 0 ∉ s) : (ofRoots s).natDegree = s.card := by
  rw [ofRoots, natDegree_multiset_prod _ (by
    intro z
    obtain ⟨x, -, e⟩ := Multiset.mem_map.1 z
    simpa using congrArg (coeff · 0) e)]
  rw [Multiset.map_map, Multiset.map_congr rfl (g := fun _ => 1)]
  · simp
  · intro x hx
    have : x ≠ 0 := fun e => h (e ▸ hx)
    rw [Function.comp_apply, natDegree_sub, ← C_1, natDegree_sub_C, natDegree_C_mul_X x this]

theorem natDegree_euler_ae (π : Form) : ∀ᶠ v in almostAll, (π.euler (π.pl v)).natDegree = π.N := by
  obtain ⟨P, h⟩ := π.exists_isCusp
  refine (PadicHeckeCharacter.tendsto_place_cofinite₃.eventually (ArtinSoluble.X.D10.euler_eq_ofRoots_satake h)).mono fun v ⟨z, c, e⟩ => ?_
  rw [show π.pl v = ArtinSoluble.C.Zeta.pl π.K v from rfl, e, natDegree_ofRoots', Multiset.card_map, c]
  intro m
  obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 m
  exact (mul_ne_zero (fun e' => z (by rwa [e'] at hx))
    (Complex.cpow_ne_zero_iff.2 (.inl (Form.FC.q_ne _)))) e

theorem main {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {π π' : Form} {χ : GQ → ℂ_[p]} (t : ArtinAllFieldsProofs.Z.G.IsTriv π)
    (h : π.IsTwist ι χ π') : π'.IsPadicAvatar ι χ := by
  obtain ⟨α, g, a⟩ := h.alg
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := PartialLFunctionIdentity.ae_iff.1 ((PartialLFunctionIdentity.ae_val h).and ((PartialLFunctionIdentity.ae_euler h).and (natDegree_euler_ae π')))
    obtain ⟨_, le, pr⟩ := N.exists_infinite_primes
    obtain ⟨v, rfl⟩ := QPlace.exists_char_eq pr
    obtain ⟨⟨φ, z, f, e⟩, x, d⟩ := hN v le
    have z0 : z ≠ 0 := by
      rintro rfl
      exact PadicHeckeCharacter.char_ne (PartialLFunctionIdentity.isChar h) f.1 (by simpa using e)
    rw [x φ z f e, t.2 v, natDegree_comp, natDegree_C_mul_X z z0, natDegree_sub, natDegree_sub_eq_left_of_natDegree_lt
      (by simp)] at d
    simpa using d.symm
  · rw [h.field, ← g]
    exact a.char
  · filter_upwards [h.frob] with v f φ hφ
    rw [h.field] at hφ
    rw [f φ hφ, Form.H, t.2 v]
    simp

end ArtinAllFieldsLemmas.TrivialTwistPadicAvatar

theorem ArtinAllFieldsProofs.Z.G.criticalTwistAvatarAllPrimes_holds : ArtinAllFieldsProofs.Z.G.CriticalTwistAvatarAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.CriticalTwistAvatarAllPrimes
  intro p hp B π π' S χ' rec χ h
  exact ArtinAllFieldsLemmas.TrivialTwistPadicAvatar.main h.triv h.twist
