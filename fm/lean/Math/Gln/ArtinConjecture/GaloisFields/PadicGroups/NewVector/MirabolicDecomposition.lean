import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.GeneralLinearCount
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.LocalFunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.ConvolutionOperators
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.NewVectorDecomposition

section gen
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem pi_mul' (π : Representation ℂ G V) (a b : G) (z : V) : π a (π b z) = π (a * b) z := by
  rw [map_mul, Module.End.mul_apply]

theorem sum_orbit_fixed_by_subgroup (π : Representation ℂ G V) (H : Subgroup G) (y : V) (S : Finset V)
    (hS : ∀ z, z ∈ S ↔ ∃ p ∈ H, z = π p y) (h : G) (hh : h ∈ H) :
    π h (∑ z ∈ S, z) = ∑ z ∈ S, z := by
  rw [map_sum]
  refine Finset.sum_nbij' (fun z => π h z) (fun z => π h⁻¹ z) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := (hS z).1 hz
    exact (hS _).2 ⟨h * p, H.mul_mem hh hp, pi_mul' π _ _ _⟩
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := (hS z).1 hz
    exact (hS _).2 ⟨h⁻¹ * p, H.mul_mem (H.inv_mem hh) hp, pi_mul' π _ _ _⟩
  · intro z _
    simp only [pi_mul', inv_mul_cancel, map_one, Module.End.one_apply]
  · intro z _
    simp only [pi_mul', mul_inv_cancel, map_one, Module.End.one_apply]
  · intro z _; rfl

theorem sum_orbit_fixed_by_normalized_subgroup (π : Representation ℂ G V) (H N : Subgroup G) (y : V) (S : Finset V)
    (hS : ∀ z, z ∈ S ↔ ∃ p ∈ H, z = π p y) (hN : ∀ n ∈ N, π n y = y)
    (hc : ∀ p ∈ H, ∀ n ∈ N, p⁻¹ * n * p ∈ N) (n : G) (hn : n ∈ N) :
    π n (∑ z ∈ S, z) = ∑ z ∈ S, z := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨p, hp, rfl⟩ := (hS z).1 hz
  have e : n * p = p * (p⁻¹ * n * p) := by group
  rw [pi_mul', e, ← pi_mul', hN _ (hc p hp n hn)]

theorem avg_ne (π : Representation ℂ G V) (H : Subgroup G) (y : V) (S : Finset V)
    (hS : ∀ z, z ∈ S ↔ ∃ p ∈ H, z = π p y) (Λ : V →ₗ[ℂ] ℂ)
    (hv : ∀ p ∈ H, Λ (π p y) = 0 ∨ Λ (π p y) = 1) (h1 : Λ y = 1) :
    Λ (∑ z ∈ S, z) ≠ 0 := by
  intro h0
  have hy : y ∈ S := (hS y).2 ⟨1, H.one_mem, by simp⟩
  have nn : ∀ z ∈ S, 0 ≤ (Λ z).re := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (hS z).1 hz
    rcases hv p hp with e | e <;> rw [e] <;> simp
  have := Finset.single_le_sum (f := fun z => (Λ z).re) nn hy
  rw [map_sum] at h0
  have h0' : (∑ z ∈ S, (Λ z).re) = 0 := by
    have := congrArg Complex.re h0
    rwa [Complex.re_sum, Complex.zero_re] at this
  simp only [h1, Complex.one_re] at this
  linarith
end gen


section loc
open SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F}

theorem psi_int (v : AdelicSymplecticBasics.Pl F) : ∃ ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle, Continuous ψ ∧ ψ ≠ 1 ∧
    ∀ x : AdelicSymplecticBasics.Fv F v, ‖x‖ ≤ 1 → ψ x = 1 := by
  obtain ⟨ψ0, hc, h1⟩ := QuaternionJacquetLanglands.HolomorphicFormsSubspace.exists_psi v
  obtain ⟨c, hc1, x0, -, hx0⟩ := SymplecticTransfer.exists_conductor ψ0 hc h1
  set t : AdelicSymplecticBasics.Fv F v := ((SymplecticTransfer.unif v ^ (-c) : (AdelicSymplecticBasics.Fv F v)ˣ)).val with ht
  have tn : ‖t‖ = SymplecticTransfer.qv v ^ c := by rw [ht, SymplecticTransfer.norm_unif_zpow, neg_neg]
  have t0 : t ≠ 0 := Units.ne_zero _
  have ef : ⇑(ψ0.mulShift t) = fun x => ψ0 (t * x) := funext fun x => AddChar.mulShift_apply
  refine ⟨ψ0.mulShift t, ?_, ?_, ?_⟩
  · rw [ef]; exact hc.comp (continuous_const.mul continuous_id)
  · intro e
    have := congrArg (fun χ : AddChar (AdelicSymplecticBasics.Fv F v) Circle => χ (t⁻¹ * x0)) e
    simp only [AddChar.mulShift_apply, AddChar.one_apply, ← mul_assoc, mul_inv_cancel₀ t0, one_mul] at this
    exact hx0 this
  · intro x hx
    rw [AddChar.mulShift_apply]
    refine hc1 _ ?_
    rw [norm_mul, tn]
    calc SymplecticTransfer.qv v ^ c * ‖x‖ ≤ SymplecticTransfer.qv v ^ c * 1 := mul_le_mul_of_nonneg_left hx (zpow_pos (SymplecticTransfer.residueCard_pos₃ v) c).le
      _ = _ := mul_one _

theorem norm_superdiagonal_le_one {n : ℕ} {u : GL (Fin n) (AdelicSymplecticBasics.Fv F v)} (hu : u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) :
    ‖SymplecticTransfer.supA u.val‖ ≤ 1 := by
  unfold SymplecticTransfer.supA
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  split_ifs
  · exact (SymplecticTransfer.mem_integralGLSubgroup.1 hu).1 i j
  · simp

def MirabolicSubgroup₂ (n : ℕ) (v : AdelicSymplecticBasics.Pl F) : Subgroup (GL (Fin n) (AdelicSymplecticBasics.Fv F v)) where
  carrier := {p | SymplecticTransfer.eA n _ ᵥ* p.val = SymplecticTransfer.eA n _}
  one_mem' := vecMul_one _
  mul_mem' := fun {a b} (ha : _ = _) (hb : _ = _) => show _ = _ by
    rw [Units.val_mul, ← vecMul_vecMul, ha, hb]
  inv_mem' := fun {a} (ha : _ = _) => show _ = _ by
    conv_lhs => rw [← ha, vecMul_vecMul, Units.mul_inv, vecMul_one]

theorem fin_orbit {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) (AdelicSymplecticBasics.Fv F v)) V) (H : Subgroup (GL (Fin n) (AdelicSymplecticBasics.Fv F v)))
    (hH : H ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (y : V) (m : ℕ) (hy : ∀ k ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m, π k y = y) :
    Set.Finite {z | ∃ p ∈ H, z = π p y} := by
  have := RamanujanSelberg.FiniteVectorLocalAveraging.fin_quot (K := F) (n := n) (v := v) (SymplecticTransfer.principalCongruenceSubgroupGL_open (v := v) (ι := Fin n) m)
  refine (Set.finite_range fun q : (SymplecticTransfer.IntegralGLSubgroup v (Fin n) ⧸ (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin n))) =>
    π (q.out : SymplecticTransfer.IntegralGLSubgroup v (Fin n)).1 y).subset ?_
  rintro z ⟨p, hp, rfl⟩
  refine ⟨QuotientGroup.mk (⟨p, hH hp⟩ : SymplecticTransfer.IntegralGLSubgroup v (Fin n)), ?_⟩
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul ((SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m).subgroupOf (SymplecticTransfer.IntegralGLSubgroup v (Fin n)))
    (⟨p, hH hp⟩ : SymplecticTransfer.IntegralGLSubgroup v (Fin n))
  simp only [hh, Subgroup.coe_mul]
  rw [← pi_mul', hy _ (Subgroup.mem_subgroupOf.1 h.2)]

theorem decomp {n e : ℕ} (he : 0 < e) {g : GL (Fin n) (AdelicSymplecticBasics.Fv F v)} (hg : g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (hl : ∀ i j : Fin n, i.val + 1 = n →
      ‖g.val i j - if j = i then 1 else 0‖ ≤ ‖((SymplecticTransfer.unif v : (AdelicSymplecticBasics.Fv F v)ˣ) : AdelicSymplecticBasics.Fv F v)‖ ^ e) :
    ∃ p ∈ MirabolicSubgroup₂ n v ⊓ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ∃ κ ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) e, g = p * κ := by
  classical
  set M : Matrix (Fin n) (Fin n) (AdelicSymplecticBasics.Fv F v) :=
    Matrix.of fun i j => if i.val + 1 = n then g.val i j else (1 : Matrix (Fin n) (Fin n) _) i j with hM
  have cM : SymplecticTransfer.Cong v e M := by
    intro i j
    rw [Matrix.sub_apply, hM, Matrix.of_apply]
    split_ifs with h
    · have := hl i j h
      rw [SymplecticTransfer.norm_unif] at this
      have e2 : (if i = j then (1 : AdelicSymplecticBasics.Fv F v) else 0) = if j = i then 1 else 0 := by
        rcases eq_or_ne i j with rfl | h'
        · simp
        · simp [h', h'.symm]
      rwa [Matrix.one_apply, e2]
    · rw [sub_self, norm_zero]; exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le) e
  obtain ⟨κ, hκ, eκ⟩ := SymplecticTransfer.Cong.exists_gl he cM
  have row : SymplecticTransfer.eA n _ ᵥ* g.val = SymplecticTransfer.eA n _ ᵥ* κ.val := by
    funext j
    simp only [vecMul, dotProduct, eκ, hM, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.val + 1 = n
    · rw [if_pos h]
    · simp [SymplecticTransfer.eA, h]
  refine ⟨g * κ⁻¹, Subgroup.mem_inf.2 ⟨?_, Subgroup.mul_mem _ hg (Subgroup.inv_mem _ (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ e hκ))⟩, κ, hκ, by group⟩
  show SymplecticTransfer.eA n _ ᵥ* (g * κ⁻¹).val = SymplecticTransfer.eA n _
  rw [Units.val_mul, ← vecMul_vecMul, row, vecMul_vecMul, Units.mul_inv, vecMul_one]
end loc

end ArtinGaloisProofs.NewVectorDecomposition
