import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

theorem chartLin_add (A : Mat n R) (ηv δη δη' : Fin (n + 1) → R) (δA δA' : Mat n R) :
    chartLin A ηv (δη + δη') (δA + δA') = chartLin A ηv δη δA + chartLin A ηv δη' δA' := by
  simp only [chartLin, Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add, add_mul, smul_add]
  abel

theorem chartLin_smul (A : Mat n R) (ηv δη : Fin (n + 1) → R) (δA : Mat n R) (r : R) :
    chartLin A ηv (r • δη) (r • δA) = r • chartLin A ηv δη δA := by
  simp only [chartLin, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, smul_add, mul_smul_comm, smul_mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => smul_comm _ _ _

variable {S : F.Lev} {b : Base F n R} {f f' : F.G → F.G → Mat n R} {w w' : WildPrime F → F.G → Mat n R} {e e' : TamePrime F → Mat n R}

theorem Killed.add {a : R} (h : Killed S b a f w e) (h' : Killed S b a f' w' e') :
    Killed S b a (f + f') (w + w') (e + e') := by
  obtain ⟨k, kc, ku, k1, k2, k3⟩ := h
  obtain ⟨k', kc', ku', k1', k2', k3'⟩ := h'
  refine ⟨k + k', kc.add kc', fun x u hu => by simp only [Pi.add_apply, ku x u hu, ku' x u hu], fun g h => ?_,
    fun v => ?_, fun v hv => ?_⟩
  · simp only [Pi.add_apply, smul_add, k1, k1', mul_add, add_mul]; abel
  · obtain ⟨m, hm⟩ := k2 v; obtain ⟨m', hm'⟩ := k2' v
    exact ⟨m + m', fun g => by simp only [Pi.add_apply, smul_add, hm g, hm' g, mul_add, add_mul]; abel⟩
  · obtain ⟨δη, hη⟩ := k3 v hv; obtain ⟨δη', hη'⟩ := k3' v hv
    refine ⟨δη + δη', ?_⟩
    have := chartLin_add (b.ρ (frob v.1)) (b.ηb v) δη δη' (k (frob v.1)) (k' (frob v.1))
    simp only [Pi.add_apply, smul_add, this]
    calc _ = (a • e v + k (tau v.1) - chartLin (b.ρ (frob v.1)) (b.ηb v) δη (k (frob v.1))) +
          (a • e' v + k' (tau v.1) - chartLin (b.ρ (frob v.1)) (b.ηb v) δη' (k' (frob v.1))) := by abel
      _ = 0 := by rw [hη, hη', add_zero]

theorem Killed.smul {a : R} (h : Killed S b a f w e) (r : R) : Killed S b (r * a) f w e := by
  obtain ⟨k, kc, ku, k1, k2, k3⟩ := h
  refine ⟨r • k, kc.const_smul r, fun x u hu => by simp only [Pi.smul_apply, ku x u hu], fun g h => ?_,
    fun v => ?_, fun v hv => ?_⟩
  · simp only [Pi.smul_apply, mul_smul, k1, smul_sub, mul_smul_comm, smul_mul_assoc]
  · obtain ⟨m, hm⟩ := k2 v
    exact ⟨r • m, fun g => by simp only [Pi.smul_apply, mul_smul, hm g, smul_neg, smul_sub, smul_add, mul_smul_comm,
      smul_mul_assoc]⟩
  · obtain ⟨δη, hη⟩ := k3 v hv
    refine ⟨r • δη, ?_⟩
    have := chartLin_smul (b.ρ (frob v.1)) (b.ηb v) δη (k (frob v.1)) r
    simp only [Pi.smul_apply, this, mul_smul]
    rw [← smul_add, ← smul_sub, hη, smul_zero]

end ArtinAllFieldsProofs.SquareZeroLiftDefects
