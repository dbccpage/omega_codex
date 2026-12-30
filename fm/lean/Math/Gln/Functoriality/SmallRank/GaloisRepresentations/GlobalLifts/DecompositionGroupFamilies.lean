import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.LiftingAtRepresentatives
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularity
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open PolarisedDeformation (Lim Pt van V One)
open PolarisedDeformation.mk1 (cs hom_cs cont_cs cont_conj₂ lift_iff aM)
open LocalLiftingRing.A (rr residueMap_algebraMap₃)
open Matrix.GeneralLinearGroup (map)
noncomputable section
namespace TotallyRealModularity.DecompositionGroupFamilies
open TotallyRealModularity.KhareWintenbergerLifts
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

section tr
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] [Nontrivial O]
def cp (d : O) : ℕ → O[X]
  | 0 => C 2
  | 1 => X
  | (n + 2) => cp d (n + 1) * X - C d * cp d n

lemma tracePowPoly_monic_degree (d : O) (n : ℕ) : (cp d (n + 1)).Monic ∧ (cp d (n + 1)).degree = (n + 1 : ℕ) ∧ (cp d n).degree ≤ (n : ℕ) := by
  induction n with
  | zero => exact ⟨monic_X, degree_X, by simpa [cp] using degree_C_le⟩
  | succ n ih =>
    obtain ⟨m, e, h⟩ := ih
    have lt : (C d * cp d n).degree < (cp d (n + 1) * X).degree := by
      rw [degree_mul_X, e]
      rw [← smul_eq_C_mul]
      refine (degree_smul_le _ _).trans_lt (h.trans_lt ?_)
      exact_mod_cast (by omega : n < n + 1 + 1)
    have e2 : cp d (n + 1 + 1) = cp d (n + 1) * X - C d * cp d n := rfl
    refine ⟨e2 ▸ (m.mul monic_X).sub_of_left lt, ?_, e.le⟩
    rw [e2, degree_sub_eq_left_of_degree_lt lt, degree_mul_X, e]
    norm_cast

lemma cay (M : Matrix (Fin 2) (Fin 2) A) : M * M = M.trace • M - M.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

lemma aeval_trace_tracePowPoly (M : Matrix (Fin 2) (Fin 2) A) (d : O) (hd : M.det = algebraMap O A d) (n : ℕ) :
    aeval M.trace (cp d n) = (M ^ n).trace ∧ aeval M.trace (cp d (n + 1)) = (M ^ (n + 1)).trace := by
  induction n with
  | zero => simp [cp, Matrix.trace_fin_two, map_ofNat]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : M ^ (n + 1 + 1) = M.trace • M ^ (n + 1) - M.det • M ^ n := by
      rw [pow_succ, pow_succ, mul_assoc, cay, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
    have e2 : cp d (n + 1 + 1) = cp d (n + 1) * X - C d * cp d n := rfl
    rw [e2, e]
    simp only [map_sub, map_mul, aeval_X, aeval_C, ih.1, ih.2, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hd]
    ring

lemma tr_int (M : Matrix (Fin 2) (Fin 2) A) (d : O) (hd : M.det = algebraMap O A d) {m : ℕ} (hm : 0 < m)
    (h : IsIntegral O (M ^ m).trace) : IsIntegral O M.trace := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  obtain ⟨mo, de, -⟩ := tracePowPoly_monic_degree d n
  refine IsIntegral.of_aeval_monic mo (fun e => ?_) ((aeval_trace_tracePowPoly M d hd n).2 ▸ h)
  rw [degree_eq_natDegree mo.ne_zero, e] at de
  norm_cast at de
end tr


lemma power_mem_aux {L : Fld} (fL : FiniteDimensional ℚ L) (g : G) : ∃ m : ℕ, 0 < m ∧ g ^ m ∈ Gal L := by
  let f : ℕ → (L →ₐ[ℚ] Qb) := fun n => ((g ^ n : G) : Qb →ₐ[ℚ] Qb).comp L.val
  obtain ⟨a, b, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  wlog h : a < b generalizing a b
  · exact this b a ne.symm e.symm (by omega)
  refine ⟨b - a, by omega, mem_Gal.2 fun x hx => ?_⟩
  have : (g ^ a) ((g ^ (b - a)) x) = (g ^ a) x := by
    rw [← AlgEquiv.mul_apply, ← pow_add, show a + (b - a) = b by omega]
    exact (DFunLike.congr_fun e ⟨x, hx⟩).symm
  exact (g ^ a).injective this

lemma hom_pow {H : Subgroup G} {Q : Type} [Monoid Q] {f : G → Q} (h : IsHom H f) (h1 : f 1 = 1) {g : G} (hg : g ∈ H) (m : ℕ) :
    f (g ^ m) = f g ^ m := by
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [pow_succ, pow_succ, h _ (Subgroup.pow_mem H hg m) _ hg, ih]

lemma conj_mem {F K : Fld} (hFK : F ≤ K) {P : Ideal Zb} {g : G} (hg : g ∈ Gal F) {x : G} (hx : x ∈ loc K (g • P)) :
    g⁻¹ * x * g ∈ loc F P := by
  refine ⟨?_, (Gal F).mul_mem ((Gal F).mul_mem ((Gal F).inv_mem hg) (Gal_anti hFK hx.2)) hg⟩
  have : x • g • P = g • P := hx.1
  change (g⁻¹ * x * g) • P = P
  rw [mul_smul, mul_smul, this, inv_smul_smul]

lemma map_residue_map_algebraMap (A : CompleteNoetherianLocalAlgebra E) (X : GL (Fin 2) (OE E)) : map (rr A) (map (aM A.R) X) = map (rs E) X := by
  ext i j
  exact residueMap_algebraMap₃ A _

lemma lim_tr {F K : Fld} (hFK : F ≤ K) {P : Ideal Zb} {g : G} (hg : g ∈ Gal F) {ρb : Rep 2 (kl l)} (hb : IsHom (Gal F) ρb)
    {R A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 R.R} {r : Rep 2 A.R} {X : GL (Fin 2) (OE E)} (hX : map (rs E) X = ρb g)
    (hρ : IsLift E (loc F P) ρb (maximalIdeal R.R) ρ) (hr : IsLift E (Gal F) ρb (maximalIdeal A.R) r)
    (f : R.R →ₐ[OE E] A.R) (γ : GL (Fin 2) A.R) (hγ : One A γ)
    (hf : ∀ x ∈ loc F P, push (f : R.R →+* A.R) ρ x = cj γ r x)
    {Z : Set (Pt R)} (hZ : van R Z ≤ RingHom.ker f) {S : Rep 2 (Ol l) → Prop}
    (hS : ∀ y ∈ Z, ∀ σ', IsPt (loc K (g • P)) (cj (map (aM R.R) X) (cs g ρ)) (y : R.R →+* Ql l) σ' → S σ') :
    Lim (loc K (g • P)) ρb A r S := by
  have hc : ∀ x ∈ loc K (g • P), g⁻¹ * x * g ∈ loc F P := fun x hx => conj_mem hFK hg hx
  obtain ⟨a1, a2, a3⟩ := (lift_iff R).1 hρ
  obtain ⟨b1, b2, b3⟩ := (lift_iff A).1 hr
  have hxF : ∀ x ∈ loc K (g • P), x ∈ Gal F := fun x hx => Gal_anti hFK hx.2
  have rc : ∀ x ∈ loc K (g • P), r (g⁻¹ * x * g) = (r g)⁻¹ * r x * r g := fun x hx => by
    rw [b1 _ (mul_mem (inv_mem hg) (hxF x hx)) _ hg, b1 _ (inv_mem hg) _ (hxF x hx), AutomorphyLiftingStatement.IsHom.inv b1 hg]
  have bc : ∀ x ∈ loc K (g • P), ρb (g⁻¹ * x * g) = (ρb g)⁻¹ * ρb x * ρb g := fun x hx => by
    rw [hb _ (mul_mem (inv_mem hg) (hxF x hx)) _ hg, hb _ (inv_mem hg) _ (hxF x hx), AutomorphyLiftingStatement.IsHom.inv hb hg]
  refine ⟨R, cj (map (aM R.R) X) (cs g ρ), f, map (aM A.R) X * γ * (r g)⁻¹, Z, (lift_iff R).2 ⟨?_, cont_conj₂ _ (cont_cs hc a2), ?_⟩,
    ?_, ?_, hZ, hS⟩
  · intro x hx y hy
    have := hom_cs hc a1 x hx y hy
    simp only [cj, this]; group
  · intro x hx
    simp only [cj, cs, map_mul, map_inv, map_residue_map_algebraMap, hX, a3 _ (hc x hx), bc x hx]
    group
  · refine TameTaylorWilesSystems.TameRingComponents.map_residue_eq_one_iff.1 ?_
    simp only [map_mul, map_inv, map_residue_map_algebraMap, hX]
    rw [TameTaylorWilesSystems.TameRingComponents.map_residue_eq_one_iff.2 hγ, (lift_iff A).1 hr |>.2.2 g hg]
    group
  · intro x hx
    have e : map (f : R.R →+* A.R) (map (aM R.R) X) = map (aM A.R) X := by
      ext i j
      exact f.commutes _
    have := hf _ (hc x hx)
    simp only [push, cj, cs, map_mul, map_inv, e] at this ⊢
    rw [this, rc x hx]
    group

end TotallyRealModularity.DecompositionGroupFamilies
