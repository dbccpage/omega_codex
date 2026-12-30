import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.ClassFunctions.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CompactGroups.SchurLemmaCoverings

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.X
open AbsoluteGrothendieck.VirtualCharacterLemmas
open scoped ComplexConjugate

noncomputable def emb {G : Type} [Fintype G] (f : G → ℂ) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 fun g => ((Real.sqrt (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * f g

theorem inner_emb {G : Type} [Fintype G] (f e : G → ℂ) : inner ℂ (emb e) (emb f) = ip f e := by
  have h : ((Real.sqrt (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * (Real.sqrt (Fintype.card G : ℝ)⁻¹ : ℝ)
      = (Fintype.card G : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; simp
  rw [PiLp.inner_apply, ip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [emb, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  rw [← h]; ring

theorem groupInnerProduct_self_eq {G : Type} [Fintype G] (f : G → ℂ) :
    ip f f = (((Fintype.card G : ℝ)⁻¹ * ∑ g, ‖f g‖ ^ 2 : ℝ) : ℂ) := by
  simp [ip, Complex.mul_conj']

theorem besselInequalityFinite_holds : BesselInequalityFinite := by
  classical
  intro G _ _ ι s e f h1 h0
  have ho : Orthonormal ℂ fun i : s => emb (e i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_emb]
    split_ifs with h
    · rw [h]; exact h1 _ j.2
    · exact h0 _ j.2 _ i.2 fun e => h (Subtype.ext e.symm)
  have := ho.sum_inner_products_le (emb f) (s := Finset.univ)
  simp only [inner_emb] at this
  rw [Finset.sum_coe_sort s fun i => ‖ip f (e i)‖ ^ 2] at this
  refine this.trans (le_of_eq ?_)
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (emb f)
  rw [inner_emb, groupInnerProduct_self_eq] at h
  apply Complex.ofReal_injective
  rw [h]
  simp

variable {G : Type} [Group G]

theorem isMatrixRepCharacter_trace {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ) :
    IsMatrixRepCharacter fun g => (ρ g).trace := by
  refine ⟨Fintype.card ι,
    (Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)).toRingEquiv.toMonoidHom.comp ρ, fun g => ?_⟩
  change (ρ g).trace = (Matrix.reindex (Fintype.equivFin ι) (Fintype.equivFin ι) (ρ g)).trace
  simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact (Equiv.sum_comp (Fintype.equivFin ι).symm fun i => ρ g i i).symm

theorem isMatrixRepCharacter_zero : IsMatrixRepCharacter (0 : G → ℂ) := ⟨0, 1, fun g => by simp⟩

theorem isMatrixRepCharacter_add {θ η : G → ℂ} (h : IsMatrixRepCharacter θ) (h' : IsMatrixRepCharacter η) : IsMatrixRepCharacter (θ + η) := by
  obtain ⟨d, ρ, e⟩ := h
  obtain ⟨d', ρ', e'⟩ := h'
  let σ : G →* Matrix (Fin d ⊕ Fin d') (Fin d ⊕ Fin d') ℂ :=
    { toFun := fun g => Matrix.fromBlocks (ρ g) 0 0 (ρ' g)
      map_one' := by simp
      map_mul' := by intro g h; simp [Matrix.fromBlocks_multiply] }
  convert isMatrixRepCharacter_trace σ using 1
  funext g
  simp [σ, e, e', Matrix.trace, Fintype.sum_sum_type]

theorem vc_add {θ η : G → ℂ} (h : IsVirtualCharacter θ) (h' : IsVirtualCharacter η) : IsVirtualCharacter (θ + η) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  obtain ⟨c, d, hc, hd, rfl⟩ := h'
  exact ⟨a + c, b + d, isMatrixRepCharacter_add ha hc, isMatrixRepCharacter_add hb hd, by abel⟩

theorem vc_neg {θ : G → ℂ} (h : IsVirtualCharacter θ) : IsVirtualCharacter (-θ) := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨b, a, hb, ha, by abel⟩

theorem virtualCharacter_of_isMatrixRepCharacter {θ : G → ℂ} (h : IsMatrixRepCharacter θ) : IsVirtualCharacter θ := ⟨θ, 0, h, isMatrixRepCharacter_zero, by simp⟩

def vcGroup (G : Type) [Group G] : AddSubgroup (G → ℂ) where
  carrier := {θ | IsVirtualCharacter θ}
  zero_mem' := virtualCharacter_of_isMatrixRepCharacter isMatrixRepCharacter_zero
  add_mem' := vc_add
  neg_mem' := vc_neg

theorem isMatrixRepCharacter_of_irreducible {ξ : G → ℂ} (h : Irr ξ) : IsMatrixRepCharacter ξ :=
  let ⟨d, ρ, _, e⟩ := h; ⟨d, ρ, e⟩

theorem isMatrixRepCharacter_conj {ξ : G → ℂ} (h : IsMatrixRepCharacter ξ) (g k : G) : ξ (g * k * g⁻¹) = ξ k := by
  obtain ⟨d, ρ, e⟩ := h
  rw [e, e, map_mul, Matrix.trace_mul_comm, ← map_mul]
  simp

open Classical in
theorem isMatrixRepCharacter_regular [Fintype G] : IsMatrixRepCharacter fun g : G => if g = 1 then (Fintype.card G : ℂ) else 0 := by
  let σ : G →* Matrix G G ℂ :=
    { toFun := fun g => Matrix.of fun i j => if i = g * j then 1 else 0
      map_one' := by ext i j; simp [Matrix.one_apply]
      map_mul' := by intro g h; ext i j; simp [Matrix.mul_apply, mul_assoc] }
  convert isMatrixRepCharacter_trace σ using 1
  funext g
  by_cases h : g = 1 <;> simp [σ, Matrix.trace, h]

end AbsoluteGrothendieck.VirtualCharacterLemmas.X
