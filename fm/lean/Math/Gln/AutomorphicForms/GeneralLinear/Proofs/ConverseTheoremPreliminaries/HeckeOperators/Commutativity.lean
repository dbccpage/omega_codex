import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.HeckeOperators.DoubleCosets
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.CentralRestriction

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem fin_orb (hcos : St_cos) (v : Pl k) (i : ℕ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hi : i ≤ n) :
    (O (KO v n) (blockScalarDiagonal i ϖ)).Finite := by
  obtain ⟨U, -, hb⟩ := hcos k v n i ϖ hϖ hi
  have hf : {x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) | x.1.card = i ∧ x.2 ∈ U x.1}.Finite := by
    apply Set.Finite.subset ((Set.finite_univ (α := Finset (Fin n))).prod
      ((Finset.univ.biUnion U).finite_toSet))
    rintro ⟨I, u⟩ ⟨-, h⟩
    exact ⟨Set.mem_univ _, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ _, h⟩)⟩
  have := hf.image (fun x : Finset (Fin n) × GL (Fin n) (v.adicCompletion k) =>
      ((x.2 * dg fun j => if j ∈ x.1 then ϖ else 1 : GL (Fin n) _) : _ ⧸ KO v n))
  rwa [hb.image_eq] at this

theorem invTranspose_diagonal₂ {R : Type} [CommRing R] (t : Fin n → Rˣ) : transposeInverse₃ (dg t) = (dg t)⁻¹ := by
  apply Units.ext
  show (diagonal fun i => ((t i)⁻¹ : Rˣ).val)ᵀ = diagonal fun i => ((t i)⁻¹ : Rˣ).val
  exact diagonal_transpose _

theorem partialScalar_unit_mem_maximalCompact (v : Pl k) (i : ℕ) (u : (v.adicCompletion k)ˣ) (hu : Valued.v u.val = 1) :
    (blockScalarDiagonal i u : GL (Fin n) _) ∈ KO v n := by
  have h1 : u.val ∈ v.adicCompletionIntegers k := (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu.le
  have h2 : (u⁻¹).val ∈ v.adicCompletionIntegers k := by
    refine (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 ?_
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  let u' : (v.adicCompletionIntegers k)ˣ := ⟨⟨u.val, h1⟩, ⟨(u⁻¹).val, h2⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
  have e : u = Units.map ((v.adicCompletionIntegers k).subtype : _ →* _) u' := Units.ext rfl
  rw [e, GeneralLinearForms.Proofs₂.TwistCentralCharacter.partialScalar_map]
  exact ⟨_, rfl⟩

theorem partialScalar_mul₄ {R : Type} [CommRing R] (i : ℕ) (a b : Rˣ) : (blockScalarDiagonal i (a * b) : GL (Fin n) R) = blockScalarDiagonal i a * blockScalarDiagonal i b := by
  apply Units.ext
  simp only [blockScalarDiagonal, Units.val_mul, diagonal_mul_diagonal]
  congr 1; funext x
  split_ifs <;> simp

theorem main : St_base → LocalCartanDecomposition → InverseTransposeLongWeylRules → SphericalHeckeGeneratorsCommute := by
  intro hb hcar hwl k _ _ n v ϖ i φ hϖ hi hφ
  have hw := hwl (v.adicCompletion k) n
  let τ : GL (Fin n) (v.adicCompletion k) →* GL (Fin n) (v.adicCompletion k) :=
    MonoidHom.mk' transposeInverse₃ fun a b => (hw.1 a b).1
  have hτ : ∀ x, τ x = transposeInverse₃ x := fun _ => rfl
  have hK : ∀ x ∈ KO v n, τ x ∈ KO v n := by
    rintro _ ⟨y, rfl⟩
    exact ⟨transposeInverse₃ y, ((hwl _ n).2.2.2.2.2 _ (v.adicCompletionIntegers k).subtype).2 y⟩
  have hc : ∀ z, ∃ a ∈ KO v n, ∃ b ∈ KO v n, τ z = a * z⁻¹ * b := by
    intro z
    obtain ⟨x, hx, x', hx', t, rfl⟩ := hcar k v n z
    refine ⟨τ x * x', (KO v n).mul_mem (hK x hx) hx', x * τ x', (KO v n).mul_mem hx (hK x' hx'), ?_⟩
    rw [map_mul, map_mul, hτ (dg t), invTranspose_diagonal₂]; group
  have hψ : ∀ g, ∀ y, ∀ x ∈ KO v n, (fun y => φ (g * finitePlaceEmbedding v y)) (y * x) = (fun y => φ (g * finitePlaceEmbedding v y)) y := by
    intro g y x hx
    show φ (g * finitePlaceEmbedding v (y * x)) = φ (g * finitePlaceEmbedding v y)
    rw [map_mul, ← mul_assoc, hφ x hx]
  refine ⟨fun x hx g => ?_, fun ϖ' hϖ' => ?_, fun j hj => ?_⟩
  · have := inv_pure (KO v n) (blockScalarDiagonal i ϖ) (fun y => φ (g * finitePlaceEmbedding v y)) (hψ g) x hx
    simp only [hecke]
    simpa only [map_mul, mul_assoc] using this
  · have : ((blockScalarDiagonal i ϖ' : GL (Fin n) _) : _ ⧸ KO v n) = ((blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ KO v n) := by
      have e : ϖ' = ϖ * (ϖ⁻¹ * ϖ') := by group
      rw [e, partialScalar_mul₄]
      refine QuotientGroup.mk_mul_of_mem _ (partialScalar_unit_mem_maximalCompact v i _ ?_)
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ, hϖ']
      exact inv_mul_cancel₀ (by simp)
    funext g
    simp only [hecke, this]
  · funext g
    have := comm_pure (KO v n) τ (fun x => (hw.1 x x).2.1) hK hc (blockScalarDiagonal i ϖ) (blockScalarDiagonal j ϖ) (fin_orb hb.cos v i ϖ hϖ hi)
      (fin_orb hb.cos v j ϖ hϖ hj) (fun y => φ (g * finitePlaceEmbedding v y)) (hψ g)
    simp only [hecke]
    simpa only [map_mul, mul_assoc] using this

end GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation
