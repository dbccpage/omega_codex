import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.JointDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrix
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Pencil.TripleProduct
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

namespace Pencil
variable {Λ D : Type} [CommRing Λ] [CommRing D] [IsLocalRing D] {𝓔 : Eis Λ S.U₀} {m : ℕ} (Pn : Pencil 𝓔 m) {y y' : Point Λ}
  {ψ : Λ →+* D} {γ γ' : S.U₀ → D} {Z : Set F.G}

theorem corank_mono (hp : (p : Λ) ∈ y.ker) (le : y.ker ≤ y'.ker) : Pn.corank y ≤ Pn.corank y' := by
  obtain ⟨k, B, u, h⟩ := Pn.exists_matrix
  have e := Pn.rank_add_corank h y
  have e' := Pn.rank_add_corank h y'
  obtain ⟨a, b, ne⟩ := (ArtinSoluble.G.le_rank_iff ((B.map Pn.f).map y'.f) _).1 le_rfl
  have := (ArtinSoluble.G.le_rank_iff ((B.map Pn.f).map y.f) _).2 ⟨a, b, fun h => ne
    ((y'.f.map_det ((B.map Pn.f).submatrix a b)).symm.trans (le ((y.f.map_det _).trans h)))⟩
  omega

include Pn in
theorem der_sigma {a : S.U₀} (h : S.kummerClass a = F.σ) : ∃ c : Λˣ, 𝓔.dL a - c * 𝓔.L' ∈ Ideal.span {(p : Λ), 𝓔.L} ∨ (p : Λ) ∣ 𝓔.L := by
  by_cases nd : (p : Λ) ∣ 𝓔.L
  · exact ⟨1, .inr nd⟩
  have := Pn.isDomain
  obtain ⟨k, B, _, hB⟩ := Pn.exists_matrix
  obtain ⟨u, hu⟩ := (Pn.det₂ hB).symm
  obtain ⟨v, hv⟩ := (Pn.det₁ (Pn.presents₁ hB)).symm
  rw [← Pn.map_tw] at hv
  simp only [← RingHom.mapMatrix_apply, ← RingHom.map_det] at hu hv
  obtain ⟨e, -, he⟩ := F.q_spec
  rw [tw_apply, map_add, map_mul, map_natCast, Eis.L₁, Pn.q_eq, he, Nat.cast_pow, ← hu] at hv
  obtain ⟨r, hr⟩ : (p : Λ) ^ e ∣ u - v :=
    Pn.prime_p.pow_dvd_of_dvd_mul_left e nd ⟨𝓔.L' * v - Pn.f (Pn.Δ B.det), by linear_combination -hv⟩
  have key : Pn.f (Pn.Δ B.det) = 𝓔.L' * v - 𝓔.L * r :=
    mul_left_cancel₀ (pow_ne_zero e Pn.prime_p.ne_zero) (by linear_combination -hv - 𝓔.L * hr)
  obtain ⟨t, ht⟩ : (p : Λ) ∣ 𝓔.der a (Pn.f B.det) - Pn.f (Pn.Δ B.det) :=
    SelmerMatrixPencil.dvd_iff.2 fun R _ z hp => (Pn.der_f z hp a _).trans (Pn.der_eq_Δ (z.comp Pn.f) hp h _)
  rw [← hu, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at ht
  refine ⟨u⁻¹ * v, .inl (Ideal.mem_span_pair.2 ⟨u⁻¹ * t, -(u⁻¹ * (r + 𝓔.der a u)), ?_⟩)⟩
  rw [Units.val_mul, Eis.dL]
  linear_combination 𝓔.der a 𝓔.L * u.inv_mul - u⁻¹.1 * ht

theorem exists_triple (plus : 𝓔.plus ≤ RingHom.ker ψ) (good : 𝓔.Good ((maximalIdeal D).comap ψ)) : ∃ γ, Pn.IsTriple ψ γ := by
  obtain ⟨k, B, B', P, M⟩ := Pn.exists_some_model
  obtain ⟨a, ha⟩ := SelmerMatrixPencil.exists_dL_notMem_of_good_ideal good
  have hL : 𝓔.L ∈ 𝓔.plus := Ideal.subset_span (.inl rfl)
  exact M.exists_triple (Pn.J_le.1 good.le).1 ha (plus hL) (plus (add_mem hL (Ideal.subset_span (.inr rfl))))

theorem nodal (le : 𝓔.J ≤ y.ker) (versal : Pn.VersalAt S y Z) (corank : Pn.corank y ≤ 2) : 𝓔.Nodal y.ker := by
  obtain ⟨k, B, u, h⟩ := Pn.exists_matrix
  exact ⟨k, _, _, Pn.presents h le versal corank⟩

variable {Pn} (h : Pn.IsTriple ψ γ)
include h

theorem IsTriple.map {D' : Type} [CommRing D'] (g : D →+* D') : Pn.IsTriple (g.comp ψ) (g ∘ γ) := by
  obtain ⟨k, B, B', P, M⟩ := Pn.exists_some_model
  exact M.map h g

variable (good : 𝓔.Good ((maximalIdeal D).comap ψ))
include good

theorem IsTriple.unique (h' : Pn.IsTriple ψ γ') : ∃ c : Dˣ, ∀ a, γ' a = c * γ a := by
  obtain ⟨k, B, B', P, M⟩ := Pn.exists_some_model
  obtain ⟨a, ha⟩ := SelmerMatrixPencil.exists_dL_notMem_of_good_ideal good
  exact M.unique (Pn.J_le.1 good.le).1 ha h h'

theorem IsTriple.mod_p : ∃ c : Dˣ, ∀ a, (p : D) ∣ γ a - c * ψ (𝓔.dL a) := by
  obtain ⟨k, B, B', P, M⟩ := Pn.exists_some_model
  obtain ⟨a, ha⟩ := SelmerMatrixPencil.exists_dL_notMem_of_good_ideal good
  exact M.mod_p (Pn.J_le.1 good.le).1 ha h

theorem IsTriple.positiveFor {𝔶 : Ideal Λ} {k : ℕ} {B B' : Matrix (Fin k) (Fin k) (Iwasawa Pn.A S.LevelClassGroup)} {u u'}
    (h₂ : ArtinSoluble.Presents (Pn.M.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) B u)
    (h₁ : ArtinSoluble.Presents (Pn.M₁.H1 (Iwasawa Pn.A S.LevelClassGroup) S.set (S.set \ E.P)) (B + F.q • B') u')
    (presents : 𝓔.Presents 𝔶 (B.map Pn.f) (B'.map Pn.f)) : 𝓔.PositiveFor 𝔶 ψ (B.map Pn.f) (B'.map Pn.f) γ := by
  obtain ⟨P, M⟩ := Pn.exists_model h₂ h₁
  obtain ⟨c, hc⟩ := h.mod_p good
  choose r hr using hc
  obtain ⟨⟨a, ha⟩, x, y, hx, hy, e⟩ := M.triple.1 h
  refine ⟨⟨fun a b => ⟨r a * ψ (𝓔.dL b) - r b * ψ (𝓔.dL a), ?_⟩, a, fun d => ?_⟩, presents, x, y, P, hx, hy,
    fun a => ⟨1, presents.smooth.1.one_notMem, by rw [map_one, one_mul, e]⟩, fun 𝔤 _ g => ?_⟩
  · rw [Pn.p_eq]; linear_combination ψ (𝓔.dL b) * hr a - ψ (𝓔.dL a) * hr b
  · rw [Pn.p_eq, ← map_natCast ψ] at d; exact (Pn.J_le.1 good.le).1 (isUnit_of_dvd_unit d ha)
  · have := g.prime
    exact (SelmerMatrixPencil.exists_dL_notMem_of_good_ideal g).imp fun a ha => (M.at_prime (Pn.J_le.1 g.le).1 (Pn.J_le.1 g.le).2.1 ha).1

theorem IsTriple.positive (le : 𝓔.J ≤ y.ker) (versal : Pn.VersalAt S y Z) (corank : Pn.corank y ≤ 2) :
    𝓔.Positive y.ker ψ γ := by
  obtain ⟨k, B, u, hB⟩ := Pn.exists_matrix
  exact ⟨k, _, _, h.positiveFor good hB (Pn.presents₁ hB) (Pn.presents hB le versal corank)⟩

end Pencil

end ArtinAllFields.EisensteinContinuation₃
