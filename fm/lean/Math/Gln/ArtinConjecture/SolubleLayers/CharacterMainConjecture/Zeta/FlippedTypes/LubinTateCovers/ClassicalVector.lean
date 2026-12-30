import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Residues
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.Field
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ChangeOfBasis
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
open Rec Filter Topology Function
set_option linter.unusedSectionVars false
variable {p f : ℕ} [Fact p.Prime] {K₀ κ : Type} [NormedField K₀] [NormedAlgebra ℚ_[p] K₀] [FiniteDimensional ℚ_[p] K₀]
  [Field κ] [Fintype κ] [CharP κ p] {B : P.Boundary p ℂ_[p]} {d : Type} [Fintype d] [DecidableEq d]
open Z.K Metric MvPolynomial
variable {k : Type} [Field k] [NumberField k] {Y : CMTypeData k p} {T : FlipDat Y B f} {U : Unr p f K₀} (V : Comps T U) {L : P.Cover B f κ}
  {G : Rec.Cover p K₀ Unit} (D : Bridge U G L 0) (hD : D.c = .id _) (cs : FlipCst k p ℂ_[p] f)

variable (U) in
def eta (u : Bool) (τ : Emb p K₀) : ℂ_[p] := if τ = U.e 0 then (cs.h u 0)⁻¹ else 1

theorem τ_eq (U : Unr p f K₀) {u v r s} : T.τ u r = T.τ v s ↔ u = v ∧ U.e r = U.e s := by
  rw [U.e_eq, ← Fld.τ_eq_iff T u]
  refine ⟨fun e => ?_, fun ⟨a, b⟩ => a ▸ b⟩
  obtain rfl : u = v := Bool.eq_iff_iff.2 (by rw [← Fld.τ_mem T u r, e, Fld.τ_mem])
  exact ⟨rfl, e⟩

theorem exists_ext (α : M p d) : ∃ R : (d → P.Phase.IntAwayPrime p) → ℂ_[p], Tendsto R cofinite (𝓝 0) ∧ (∀ S : Subring ℂ_[p], (∀ a, α a ∈ S) → ∀ a, R a ∈ S) ∧
    ∀ ν : _ → ℂ_[p], ∑' a, R a * ν a = ∑' a, α a * ν (toEx a) := by
  have inj : Injective (toEx (p := p) (d := d)) := Subtype.val_injective.comp idx.injective
  refine ⟨extend toEx α 0, ((summable_extend_zero inj).2
    (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero α.tendsto)).tendsto_cofinite_zero, fun S h a => ?_, fun ν => ?_⟩
  · unfold extend; split_ifs; exacts [h _, zero_mem _]
  · rw [← inj.tsum_eq (support_subset_iff'.2 fun a o => by simp [extend_apply' _ _ _ o])]; simp [inj.extend_apply]

include V hD in
theorem value_eq {t m : ℕ} (m0 : m ≠ 0) {x : d → Af k} (hx : T.IsDen t x) (e ν) :
    T.value L cs ν 0 t x m e = cs.u 0 ^ Fintype.card d * (∏ a : d × Bool, (cs.h a.2 0)⁻¹) *
      ∑' β, vec G (U.e 0) D.ξ ((closedBall (fun a : d × Bool => V.j a.2 (x a.1)) ‖(m : K₀)‖).indicator 1)
        (∏ s : (d × Bool) × Emb p K₀, (eta U cs s.1.2 s.2 • X s) ^ e s.1.1 (T.τ s.1.2 (U.r s.2))) β * ν (toEx β) ((T.cm cs 0).test x m e) := by
  have Tc : ∀ a, T.c a = a := UniformSpace.Completion.ext' (AddMonoidHomClass.isometry_of_norm T.c T.norm_c).continuous continuous_id T.c_coe
  have τr u r : T.τ u (U.r (U.e r)) = T.τ u r := (τ_eq U).2 ⟨rfl, U.e_r _⟩
  have E := D.testVector_eq (s := t) m0 (fun a : d × Bool => V.j a.2 (x a.1))
    (fun a => by rw [← norm_emb (U.e 0), map_mul, map_pow, map_natCast, V.e_j]; exact hx ..) fun a τ => e a.1 (T.τ a.2 (U.r τ))
  have nm y u a : ‖D.o y / p ^ t - V.j u a‖ ≤ ‖(m : K₀)‖ ↔ ‖B.type L.τ₀ 0 y / p ^ t - padicEmb Y.ι (T.τ u 0) a‖ ≤ ‖(m : ℂ_[p])‖ := by
    simp only [← norm_emb (U.e 0), ← D.e_o, hD, map_sub, map_div₀, map_pow, map_natCast, V.e_j]; rfl
  simp only [hD, RingHom.id_apply, τr, nm] at E
  have vm Ψ (w : (d × Bool) × Emb p K₀ → ℕ) : vec G (U.e 0) D.ξ Ψ (∏ s, X s ^ w s) = (∏ a, ((w (a, U.e 0)).factorial : ℂ_[p])) •
      PowerCoverFraction G (U.e 0) D.ξ (fun a => w (a, U.e 0)) Ψ fun x => ∏ a, ∏ τ ∈ {U.e 0}ᶜ, (G.q τ (x a) / G.q τ D.ξ) ^ w (a, τ) := by
    rw [show ∏ s, X s ^ w s = basisMonomials _ ℂ_[p] (Finsupp.equivFunOnFinite.symm w) by simp [monomial_eq], vec, Module.Basis.constr_basis]; rfl
  let sc (l : ℤ) (α : P.Phase.Idx p (d × Bool)) : P.Phase.Idx p (d × Bool) :=
    ⟨fun a => P.Phase.ppow p l * α.1 a, fun a => mul_pos (P.Phase.ppow_pos l) (α.2 a)⟩
  let σ (l : ℕ) : Equiv.Perm _ := ⟨sc l, sc (-l), fun _ => by ext; simp [sc, P.Phase.pQ (p := p)], fun _ => by ext; simp [sc, P.Phase.pQ (p := p)]⟩
  rw [← idx.symm.tsum_eq, ← (σ (f * t)).tsum_eq]
  simp only [smul_pow, Finset.prod_smul, map_smul, vm, τr, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, FlipDat.value, ← tsum_mul_left]
  refine tsum_congr fun α => ?_
  have q a : ((idx.symm (σ (f * t) α)).e a : ℚ) = p ^ (f * t) * α.1 a := congrArg (· * (α.1 a : ℚ)) (zpow_natCast (p : ℚ) (f * t))
  rw [E α _ q, show toEx (idx.symm (σ (f * t) α)) = p ^ (f * t) • α.1 from funext fun a => Subtype.ext ((q a).trans (by simp)),
    Fintype.prod_prod_type (α₂ := Emb p K₀)]
  unfold FlipDat.locFn
  simp only [Tc, ← mul_assoc]
  refine congrArg (· * _ * _) ?_
  simp only [eta, ite_pow, one_pow, Fintype.prod_ite_eq', τr, mul_assoc, ← Finset.prod_mul_distrib, Nat.zero_div]
  exact congrArg _ (Finset.prod_congr rfl fun _ _ => by ring)

include V in
open Classical in
theorem exists_vars (z : (d × Bool) × Emb p K₀ → ℂ_[p]) : ∃ Z : d → (k →+* ℂ) → ℂ_[p], (∀ i u r, Z i (T.τ u r) = z ((i, u), U.e r)) ∧
    ∀ e : d → (k →+* ℂ) → ℕ, ∏ i, ∏ σ with ∃ w ∈ (T.cm cs 0).mixed, Induces Y.ι σ w, Z i σ ^ e i σ = ∏ s, z s ^ e s.1.1 (T.τ s.1.2 (U.r s.2)) := by
  let φ : Bool × Emb p K₀ ↪ k →+* ℂ := ⟨fun s => T.τ s.1 (U.r s.2), fun a b => by simp [τ_eq U, U.e_r, Prod.ext_iff]⟩
  have τr u r : φ (u, U.e r) = T.τ u r := (τ_eq U).2 ⟨rfl, U.e_r _⟩
  refine ⟨fun i => extend φ (fun s => z ((i, s.1), s.2)) 0, fun i u r => by simp only [← τr, φ.injective.extend_apply], fun e => ?_⟩
  rw [show ({σ | ∃ w ∈ (T.cm cs 0).mixed, Induces Y.ι σ w} : Finset _) = .map φ .univ from Finset.ext fun σ => by
    simp only [V.mixed, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨u, r, e⟩ => ⟨_, (τr u r).trans e⟩, fun ⟨s, e⟩ => ⟨_, _, e⟩⟩]
  simp only [Finset.prod_map, φ.injective.extend_apply, Fintype.prod_prod_type]; rfl

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison
