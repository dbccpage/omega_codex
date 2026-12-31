import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Defs
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]
open Matrix Module
variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (β : Basis d k F)

def bs (v : Bool) : Basis d k F := bif v then β.traceDual else β

theorem exists_eps (ι : ℂ →+* ℂ_[p]) (τ : Bool → k →+* ℂ) {S : Type} (sd : S → Bool) (φ : S → F →+* ℂ) (inj : Injective φ)
    (onto : ∀ σ u, σ.comp (algebraMap k F) = τ u ↔ ∃ s, sd s = u ∧ φ s = σ) (c : Bool → Bool → ℂ_[p]) (hc : ∀ u, c u u * c (!u) u = 1) :
    ∃ ε : d × Bool ≃ S, (∀ a, sd (ε a) = a.2) ∧
      let J (v : Bool → Bool) (x a : d × Bool) := if x.2 = a.2 then c (v x.2) x.2 * ι (φ (ε x) (bs β (v x.2) a.1)) else 0
      (∀ x y, ∑ a, J id x a * J not y a = if x = y then 1 else 0) ∧
      let D u := ι (τ u (Algebra.discr k β)) * c false u ^ (2 * Fintype.card d)
      (of (J id)).det ^ 2 * D true = D false := by
  have H u : ∃ e : d ≃ {s // sd s = u}, ∀ y, ∑ x, φ (e x) y = τ u (Algebra.trace k F y) := by
    let _ := (τ u).toAlgebra
    let a : {s // sd s = u} ≃ (F →ₐ[k] ℂ) := .ofBijective (fun s => ⟨φ s, RingHom.congr_fun ((onto _ u).2 ⟨s, s.2, rfl⟩)⟩)
      ⟨fun s t e => Subtype.ext (inj (congrArg AlgHom.toRingHom e)), fun σ =>
        let ⟨s, h, e⟩ := (onto σ u).1 σ.comp_algebraMap; ⟨⟨s, h⟩, AlgHom.ext (RingHom.congr_fun e)⟩⟩
    have e := (Fintype.equivOfCardEq ((finrank_eq_card_basis β).symm.trans (AlgHom.card k F ℂ).symm)).trans a.symm
    exact ⟨e, fun y => ((e.trans a).sum_comp (· y)).trans (trace_eq_sum_embeddings ℂ).symm⟩
  choose e he using H
  let M v u : Matrix d d ℂ_[p] := c v u • of fun x q => ι (φ (e u x) (bs β v q))
  have tr v w u q r : ((M v u)ᵀ * M w u) q r = c w u * c v u * ι (τ u (Algebra.trace k F (bs β v q * bs β w r))) := by
    rw [← he, map_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp [M]; ring
  have one u : M u u * (M (!u) u)ᵀ = 1 := mul_eq_one_comm.1 (by ext q r; rw [tr, hc]; cases u <;> simp [bs, one_apply, eq_comm])
  have dis u : ι (τ u (Algebra.discr k β)) * c false u ^ (2 * Fintype.card d) = (M false u).det ^ 2 := by
    rw [Algebra.discr_def, RingHom.map_det, RingHom.map_det, pow_mul, mul_comm, ← det_smul, sq, sq]
    trans ((M false u)ᵀ * M false u).det
    · exact congrArg _ (funext₂ fun q r => (tr false false u q r).symm)
    · rw [det_mul, det_transpose]
  refine ⟨(Equiv.prodComm ..).trans ((Equiv.sigmaEquivProd ..).symm.trans ((Equiv.sigmaCongrRight e).trans (.sigmaFiberEquiv sd))),
    fun a => (e a.2 a.1).2, ?_, ?_⟩
  · have : blockDiagonal (fun u => M u u) * (blockDiagonal fun u => M (!u) u)ᵀ = 1 := by
      simp only [blockDiagonal_transpose, ← blockDiagonal_mul, one]; exact blockDiagonal_one
    exact congrFun₂ this
  · change (blockDiagonal fun u => M u u).det ^ 2 * _ = _
    have : (M true true).det * (M false true).det = 1 := by simpa using congrArg det (one true)
    simp only [dis]
    rw [det_blockDiagonal, Fintype.prod_bool, ← mul_pow, mul_right_comm, this, one_mul]

theorem dense_coords (j : Bool → k →+* K₀) (h : DenseRange fun x u => j u x) (c : Bool → K₀) (c0 : ∀ u, c u ≠ 0) (b : Bool → Basis d k F) :
    DenseRange fun (y : F) (a : d × Bool) => c a.2 * j a.2 ((b a.2).repr y a.1) := fun z => by
  let φ : F →+ d × Bool → K₀ := .mk' (fun y a => c a.2 * j a.2 ((b a.2).repr y a.1)) fun _ _ => by ext; simp [mul_add]
  rw [← Finset.univ_sum_single z]
  refine φ.range.topologicalClosure.sum_mem fun a _ => ?_
  refine Set.mem_of_eq_of_mem (s := closure (.range φ)) ?_ (map_mem_closure (f := fun (t : Bool → K₀) x => t x.2 * φ (b a.2 a.1) x) (by fun_prop)
    (h (Pi.single a.2 (z a / c a.2))) (Set.forall_mem_range.2 fun t => ⟨t • b a.2 a.1, by ext; simp [φ]; ring⟩))
  ext x
  by_cases e : x.2 = a.2 <;> by_cases o : x.1 = a.1 <;> simp [φ, Pi.single_apply, Prod.ext_iff, e, o, c0]

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
