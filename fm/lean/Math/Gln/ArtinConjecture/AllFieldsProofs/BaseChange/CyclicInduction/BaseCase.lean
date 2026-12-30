import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Site
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Restriction
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.InitialPoints.Main
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.CyclicInduction.PowerSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclicColumnMatrices
open ArtinAllFields ArtinAllFields.EisensteinLadder ArtinSoluble ArtinAllFields.Gal IsLocalRing ArtinAllFields.EisensteinContinuation₃

theorem coeff_one_prod_linear {R : Type} [CommRing R] {ι : Type} (s : Finset ι) (a : ι → R) :
    (∏ k ∈ s, (1 - Polynomial.C (a k) * Polynomial.X)).coeff 0 = 1 ∧
      (∏ k ∈ s, (1 - Polynomial.C (a k) * Polynomial.X)).coeff 1 = -∑ k ∈ s, a k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk]
    constructor
    · simp [Polynomial.mul_coeff_zero, ih.1]
    · rw [sub_mul, one_mul, mul_assoc, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih.1, ih.2]
      ring

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O]
  {Th : Theory E O} {n : ℕ} {A : Set (Place p)} {S : F.Lev}

theorem trace_toMat {N : ℕ} {R : Type} [CommRing R] (t : Fin N → R) (y : Mat N R) :
    (toMat t y).trace = ∑ i, y i i := by
  simp [Matrix.trace, toMat_apply]

theorem trace_uconj {N : ℕ} {R : Type} [CommRing R] (t : Fin N → R) {up : Bool} {k : Mat N R} (hk : IsUni up k)
    (g : El N R) : (toMat t (unipotentConj t k g).y).trace = (toMat t g.y).trace := by
  have h := congrArg (fun z : El N R => toMat t z.y) (IsUni.uinv t hk).2.2
  simp only [groupMul_y_eq_algebraMul, toMat_orderMul, El.one_y, toMat_one] at h
  rw [unipotentConj, groupMul_y_eq_algebraMul, groupMul_y_eq_algebraMul, toMat_orderMul, toMat_orderMul, Matrix.trace_mul_comm, ← mul_assoc, h, one_mul]

section
variable (σ : Site Th n A S) (H : Hyp Th n)

theorem mat_one : σ.𝒜.P.mat 1 = 1 := by
  simp [GPt.mat, σ.isLocPt.one]

theorem mat_mul (g h : F.G) : σ.𝒜.P.mat (g * h) = σ.𝒜.P.mat g * σ.𝒜.P.mat h := by
  simp [GPt.mat, σ.isLocPt.mul, toMat_orderMul]

theorem mat_pow (g : F.G) (k : ℕ) : σ.𝒜.P.mat (g ^ k) = σ.𝒜.P.mat g ^ k := by
  induction k with
  | zero => simp [mat_one]
  | succ k ih => rw [pow_succ, mat_mul, ih, pow_succ]

theorem mat_of_pKer {h : F.G} (hh : ↑h ∈ pKer S) : σ.𝒜.P.mat h = 1 := by
  simp [GPt.mat, y_of_pKer σ.isLocPt hh]

theorem mat_eq {g φ : F.G} (hh : (g : 𝔾 p)⁻¹ * φ ∈ pKer S) : σ.𝒜.P.mat φ = σ.𝒜.P.mat g := by
  have e : φ = g * (g⁻¹ * φ) := by group
  rw [e, mat_mul, mat_of_pKer σ (h := g⁻¹ * φ) (by simpa using hh), mul_one]

include H

theorem hecke_eq {w : Place p} {g : 𝔾 p} (hw : FrobIs S w g) (hg : g ∈ F.G) :
    (Th.hecke σ.Γ.x (F.prime w)).map σ.Γ.j = ((σ.𝒜.P.mat ⟨g, hg⟩).map σ.Γ.c).charpolyRev := by
  obtain ⟨hS, φ, hφ, hk⟩ := hw
  rw [σ.map_hecke H hS (φ := ⟨φ, hφ.1⟩) hφ, GPt.mat_map]
  exact congrArg (fun M => (M.map σ.Γ.c).charpolyRev) (mat_eq σ (g := ⟨g, hg⟩) (φ := ⟨φ, hφ.1⟩) hk)

theorem j_coeff_one {w : Place p} {g : 𝔾 p} (hw : FrobIs S w g) (hg : g ∈ F.G) :
    σ.Γ.j ((Th.hecke σ.Γ.x (F.prime w)).coeff 1) = -((σ.𝒜.P.mat ⟨g, hg⟩).map σ.Γ.c).trace := by
  rw [← Polynomial.coeff_map, hecke_eq σ H hw hg, Matrix.coeff_charpolyRev_eq_neg_trace]

theorem above : (σ.𝒜.P.map σ.Γ.c).Above (σ.Γ.x.map σ.Γ.j) :=
  (GenericLocalData.above σ.Γ H.one (H.ih σ.Γ.ready.base.f1 σ.Γ.ready.deep σ.Γ.ready.large n le_rfl)).1

theorem trace_chr {v : F.Prime} (hv : v ∈ S.primes) {g : F.G} (hg : g ∈ Dec v) :
    ((σ.𝒜.P.map σ.Γ.c).mat g).trace = ∑ i, σ.Γ.j (σ.Γ.x.chr (S.emb i (S.loc v.place g))) := by
  by_cases hw : Wild v
  · have h := (above σ H).wild v hw g hg
    rw [GPt.mat, ← trace_uconj _ (show IsUni (!up v) ((σ.𝒜.P.map σ.Γ.c).k v) from
      ⟨fun i l hl => (congrArg σ.Γ.c ((σ.isLocPt.uni v).1 i l hl)).trans (map_zero _),
        fun i => (congrArg σ.Γ.c ((σ.isLocPt.uni v).2 i)).trans (map_one _)⟩), trace_toMat]
    exact Finset.sum_congr rfl fun i _ => h i
  · obtain ⟨k, hk, h⟩ := (above σ H).tame v hv hw
    rw [GPt.mat, ← trace_uconj _ hk, trace_toMat]
    exact Finset.sum_congr rfl fun i _ => (h g hg).2 i

theorem cycAt_one : CycAt Th σ.Γ.x (σ.t ^ 1) := by
  rw [pow_one]
  constructor
  · intro v w g k hv hw
    have hg : g ∈ F.G := hv.mem
    rw [← σ.j_eq_zero H, map_add, map_newton' σ.Γ.j, j_coeff_one σ H hw (pow_mem hg k)]
    have e : (fun i => σ.Γ.j ((Th.hecke σ.Γ.x (F.prime v)).coeff i)) =
        ((σ.𝒜.P.mat ⟨g, hg⟩).map σ.Γ.c).charpolyRev.coeff := by
      funext i; rw [← Polynomial.coeff_map, hecke_eq σ H hv hg]
    rw [e, newton_eq_trace]
    have e2 : (σ.𝒜.P.mat ⟨g ^ k, pow_mem hg k⟩).map σ.Γ.c = ((σ.𝒜.P.mat ⟨g, hg⟩).map σ.Γ.c) ^ k := by
      rw [show (⟨g ^ k, pow_mem hg k⟩ : F.G) = ⟨g, hg⟩ ^ k from rfl, mat_pow]
      exact Matrix.map_pow _ σ.Γ.c k
    rw [e2, neg_add_cancel]
  · intro v hv w g hgD hw
    have hg : g ∈ F.G := hw.mem
    rw [← σ.j_eq_zero H, map_sub, j_coeff_one σ H hw hg, sub_eq_zero]
    have hm := F.mover_mem v
    let g' : F.G := ⟨F.mover v * g * (F.mover v)⁻¹, mul_mem (mul_mem hm hg) (inv_mem hm)⟩
    have hD : g' ∈ Dec (F.prime v) := by
      change F.mover v * g * (F.mover v)⁻¹ ∈ (F.prime v).place.D
      rw [← F.mover_smul]
      exact Place.conj_mem_D_smul.2 hgD
    have hl : S.loc (F.prime v).place g' = S.loc v g := by
      rw [← F.mover_smul]; exact S.loc_smul hm
    have ht : ((σ.𝒜.P.mat ⟨g, hg⟩).map σ.Γ.c).trace = ((σ.𝒜.P.map σ.Γ.c).mat g').trace := by
      rw [show g' = ⟨F.mover v, hm⟩ * ⟨g, hg⟩ * ⟨F.mover v, hm⟩⁻¹ from rfl, GPt.mat_map, mat_mul, mat_mul,
        Matrix.map_mul, Matrix.map_mul, Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.map_mul, ← mat_mul,
        inv_mul_cancel, mat_one, Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    rw [ht, trace_chr σ H (S.prime_mem_primes.2 hv) hD, Fld.Lev.locPoly, (coeff_one_prod_linear _ _).2, map_neg, map_sum, hl]

end
end ArtinAllFieldsProofs.CyclicColumnMatrices
