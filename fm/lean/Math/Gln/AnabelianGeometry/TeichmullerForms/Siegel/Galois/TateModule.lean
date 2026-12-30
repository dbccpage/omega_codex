import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Products
import Gln.AbelianVarieties.UniformBounds.LatticeBounds.NumericalBounds
import Gln.AbelianVarieties.UniformBounds.GaloisAction.ComplexConjugation

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
open Matrix Filter Topology

open AbelianUniformBounds (ProfiniteIntegerRing FixingAutomorphisms)

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {k : IntermediateField ℚ ℂ}
  {τ : Matrix n n ℂ} {τ' : Matrix n' n' ℂ}

theorem exists_representation {q : ℕ} (hq : 3 ≤ q) (h : ∀ σ : FixingAutomorphisms k, ∃ u, IsConjugate σ.1 τ τ u ∧ Congr q u 1) :
    ∃ ρ : FixingAutomorphisms k →* Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing, (∀ σ, IsConjugate σ.1 τ τ (ρ σ)) ∧ ∀ σ, Congr q (ρ σ) 1 := by
  choose ρ h c using h
  exact ⟨⟨⟨ρ, (IsConjugate.one (h 1).source).unique (h 1) hq (c 1)⟩, fun σ σ' =>
    ((h σ).mul (h σ')).unique (h (σ * σ')) hq ((c _).trans (by simpa using ((c σ).mul (c σ')).symm))⟩, h, c⟩

def tateModule (τ : Matrix n n ℂ) (ρ : FixingAutomorphisms k →* Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing) : AbelianUniformBounds.Sys (FixingAutomorphisms k) (n ⊕ n) :=
  ⟨-complexStructure τ, ρ⟩

variable {ρ : FixingAutomorphisms k →* Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing} {ρ' : FixingAutomorphisms k →* Matrix (n' ⊕ n') (n' ⊕ n') ProfiniteIntegerRing}

theorem isHom_iff {A} : AbelianUniformBounds.zc ℝ A * (tateModule τ ρ).j = (tateModule τ' ρ').j * AbelianUniformBounds.zc ℝ A ↔ IsHom τ τ' A := by
  simp [tateModule, IsHom, ofInt]

variable (h : ∀ σ, IsConjugate σ.1 τ τ (ρ σ)) (h' : ∀ σ, IsConjugate σ.1 τ' τ' (ρ' σ))

include h h' in
theorem tateModule_hom_conj_stable : AbelianUniformBounds.Nor (tateModule τ ρ) (tateModule τ' ρ') := fun σ _ hA =>
  ((h σ).exists_hom (h' σ) (isHom_iff.1 hA.1)).imp fun A' H =>
    ⟨⟨isHom_iff.2 H.1, fun s hs => by rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]⟩,
      H.2⟩

theorem exists_projections {μ : Type} [Fintype μ] [DecidableEq μ] (s : n × μ ≃ n') :
    ∃ φ : μ → Matrix n n' ℤ, ∀ (R : Type) [CommRing R] (X : Matrix n n R),
      (∀ i, ofInt R (φ i) * reindex s s (blockDiagonal fun _ => X) = X * ofInt R (φ i)) ∧
        ∑ i, (ofInt R (φ i))ᵀ * X * ofInt R (φ i) = reindex s s (blockDiagonal fun _ => X) := by
  refine ⟨fun i => of fun a x => if s (a, i) = x then 1 else 0, fun R _ X => ⟨fun i => ?_, ?_⟩⟩
  · ext a x
    obtain ⟨⟨b, j⟩, rfl⟩ := s.surjective x
    rw [mul_apply, Fintype.sum_eq_single (s (a, i)) fun x hx => by simp [hx.symm]]
    simp [mul_apply, blockDiagonal_apply, ite_and]
  · ext x y
    obtain ⟨⟨a, i⟩, rfl⟩ := s.surjective x
    obtain ⟨⟨b, j⟩, rfl⟩ := s.surjective y
    simp [mul_apply, Matrix.sum_apply, blockDiagonal_apply, ite_and, eq_comm (a := j)]

include h in
theorem tateModule_mk : AbelianUniformBounds.IsMarkedOver k (tateModule τ ρ) := by
  have f : n × Fin 8 ≃ Fin (4 * Fintype.card (n ⊕ n)) := Fintype.equivFinOfCardEq (by simp; ring)
  have H σ := ((h σ).pow 7).reindex f
  obtain ⟨φ, hφ⟩ := exists_projections ((Equiv.sumProdDistrib n n (Fin 8)).trans (f.sumCongr f))
  refine ⟨_, _, J n ℚ, φ, rfl, (H 1).source, J_transpose .., (hφ ℚ _).2.trans ?_, fun i => ?_, fun σ => ?_⟩
  · have : J (n × Fin 8) ℚ = powMatrix _ (J n ℚ) := by
      ext (i | i) (j | j) <;> by_cases hij : i.2 = j.2 <;>
        simp [J, powMatrix, blockDiagonal_apply, one_apply, Prod.ext_iff, hij]
    rw [J_reindex f, this]
    rfl
  · change ofInt ℝ (φ i) * -complexStructure _ = -complexStructure τ * ofInt ℝ (φ i)
    rw [complexStructure_reindex, complexStructure_blockDiagonal (h 1).source, Matrix.mul_neg, Matrix.neg_mul,
      ← (hφ ℝ _).1 i]
    rfl
  · obtain ⟨U, hU⟩ := exists_represents (reindex (f.sumCongr f) (f.sumCongr f) (powMatrix (Fin 8) (ρ σ)))
    exact ⟨_, ⟨U, (mark_iff hU).2 (H σ), fun N => Matrix.ext fun i j => (dvd_sub_iff N).1 (hU N N.pos i j)⟩,
      (hφ ProfiniteIntegerRing (ρ σ)).1⟩

include h in
theorem tateModule_good : AbelianUniformBounds.Good k (.id _) (fun σ => cyclotomic σ.1) (tateModule τ ρ) := by
  obtain ⟨h₁, h₂⟩ := complexStructure_spec (h 1).source
  have hJ (R : Type) [CommRing R] : (-J n ℤ).map Int.cast = -J n R := by
    rw [Matrix.map_neg _ Int.cast_neg, ← ofInt, ofInt_J]
  refine ⟨⟨-J n ℤ, (neg_mul_neg ..).trans h₁, ⟨by simp, by simpa [hJ, tateModule] using h₂⟩, fun σ => ?_⟩,
    tateModule_hom_conj_stable h h, tateModule_mk h⟩
  rw [AbelianUniformBounds.zc, hJ ProfiniteIntegerRing, Matrix.mul_neg, Matrix.neg_mul, smul_neg, ← scales_iff.1 (h σ).scales]
  rfl

include h h' in
theorem exists_hom_congr (lat : AbelianUniformBounds.LatticeUniformBounds) (hk : FiniteDimensional ℚ k) {c : FixingAutomorphisms k →* FixingAutomorphisms k} (hc : AbelianUniformBounds.IsBar c) :
    ∃ N : ℕ, 0 < N ∧ ∀ m, 0 < m → ∀ φ, (∀ σ, Congr m (ofInt ProfiniteIntegerRing φ * ρ σ) (ρ' σ * ofInt ProfiniteIntegerRing φ)) →
      ∃ A, IsHom τ τ' A ∧ Congr m A (N • φ) := by
  obtain ⟨R, hR, -⟩ := AbelianUniformBounds.P.num.2.2 (Fintype.card n + Fintype.card n')
  obtain ⟨N, hN, -, H⟩ := (lat _ _ _ (tateModule τ ρ) (tateModule τ' ρ') _ R k _ c _ (by simp; omega)
    (by simp; omega) hR hk hc (tateModule_good h) (tateModule_good h') (tateModule_hom_conj_stable h h')
    (tateModule_hom_conj_stable h' h)).tat
  refine ⟨N, hN, fun m hm φ hφ => ?_⟩
  lift m to ℕ+ using hm
  obtain ⟨A, hA, he⟩ := H m (ofInt _ φ) fun σ => by
    have : (ofInt ProfiniteIntegerRing φ * ρ σ).map (residue m) = (ρ' σ * ofInt ProfiniteIntegerRing φ).map (residue m) :=
      Matrix.ext fun i j => (dvd_sub_iff m).1 (hφ σ i j)
    rwa [Matrix.map_mul, Matrix.map_mul, ofInt_map] at this
  exact ⟨A, isHom_iff.1 hA.1, fun i j =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (by simpa using (congrFun₂ he i j).symm)⟩

end MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
