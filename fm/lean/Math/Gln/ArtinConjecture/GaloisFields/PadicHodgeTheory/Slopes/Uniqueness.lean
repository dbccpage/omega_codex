import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.PowersInOpenSubgroup
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix
open Polynomial

noncomputable section
namespace ArtinGaloisProofs.SlopeUniqueness

def sl {p n : ℕ} [Fact p.Prime] (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (f : ℕ) : Multiset ℝ :=
  A.charpoly.roots.map fun α => Real.logb p ‖α‖ / f

theorem sl_pow {p n : ℕ} [Fact p.Prime] (A : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (f K D : ℕ) (hD : D = f * K)
    (hK : 0 < K) : (A ^ K).charpoly.roots.map (fun α => Real.logb p ‖α‖ / (D : ℝ)) = sl A f := by
  rw [sl, roots_pow, Multiset.map_map]
  congr 1
  funext α
  simp only [Function.comp_apply, norm_pow, Real.logb_pow, hD, Nat.cast_mul]
  rw [mul_comm (f : ℝ) (K : ℝ), mul_div_mul_left _ _ (by exact_mod_cast hK.ne')]

theorem r_pow {p n : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {U : PadicHodge.LRep p n}
    {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (h : PadicHodge.IsWeilDeligneRepOf H U r N)
    {γ : PadicHodge.Γ p} (hγ : γ ∈ H) {f : ℕ} (hd : PadicHodge.Deg γ 0 f) : ∀ k : ℕ, r (γ ^ k) = r γ ^ k := by
  obtain ⟨-, -, hm, -, U0, -, htriv⟩ := SemistableCompatibility.wd_str n H U r N h
  intro k
  induction k with
  | zero => simpa using htriv 1 (one_mem U0) (one_mem H) SemistableCompatibility.WeilGroupFrobeniusDegree.deg_one
  | succ k ih =>
    rw [pow_succ, hm _ (pow_mem hγ k) _ hγ ⟨0, f * k, by simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd k⟩ ⟨0, f, hd⟩, ih,
      pow_succ]

theorem indep {p n : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {U : PadicHodge.LRep p n}
    {r : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {N : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} (h : PadicHodge.IsWeilDeligneRepOf H U r N)
    {γ γ' : PadicHodge.Γ p} (hγ : γ ∈ H) (hγ' : γ' ∈ H) {f f' : ℕ} (hf : 0 < f) (hf' : 0 < f')
    (hd : PadicHodge.Deg γ 0 f) (hd' : PadicHodge.Deg γ' 0 f') : sl (r γ) f = sl (r γ') f' := by
  obtain ⟨-, -, hm, -, U0, hU0, htriv⟩ := SemistableCompatibility.wd_str n H U r N h
  have hG : IsOpen ((H ⊓ U0 : Subgroup (PadicHodge.Γ p)) : Set (PadicHodge.Γ p)) := h.1.1.inter hU0
  obtain ⟨m, hm0, hmG⟩ := pow_mem_open hG γ
  obtain ⟨m', hm0', hmG'⟩ := pow_mem_open hG γ'
  have hmul : ∀ g ∈ H ⊓ U0, ∀ g' ∈ H ⊓ U0, SemistableCompatibility.InWeilGroup g → SemistableCompatibility.InWeilGroup g' → r (g * g') = r g * r g' :=
    fun g hg g' hg' a b => hm g hg.1 g' hg'.1 a b
  have htr : ∀ g ∈ H ⊓ U0, PadicHodge.Deg g 0 0 → r g = 1 := fun g hg hd0 => htriv g hg.2 hg.1 hd0
  have dc : PadicHodge.Deg ((γ ^ m) ^ (m' * f')) 0 (f * m * (m' * f')) := by
    simpa using PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow (PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd m) (m' * f')
  have dg : PadicHodge.Deg ((γ' ^ m') ^ (m * f)) 0 (f * m * (m' * f')) := by
    have := PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow (PhiModuleTheory.G.DegreeDeterminantNorm.deg_pow hd' m') (m * f)
    rw [show f * m * (m' * f') = f' * m' * (m * f) by ring]
    simpa using this
  have e := SemistableCompatibility.SemistableEigenlines.r_same hmul htr (pow_mem hmG _) (pow_mem hmG' _) dc dg
  rw [← pow_mul, ← pow_mul, r_pow h hγ hd, r_pow h hγ' hd'] at e
  have hK : 0 < m * (m' * f') := Nat.mul_pos hm0 (Nat.mul_pos hm0' hf')
  have hK' : 0 < m' * (m * f) := Nat.mul_pos hm0' (Nat.mul_pos hm0 hf)
  rw [← sl_pow (r γ) f _ _ rfl hK, e, sl_pow (r γ') f' _ _ (by ring) hK']

theorem charpoly_eq {p n : ℕ} [Fact p.Prime] {H : Subgroup (PadicHodge.Γ p)} {U : PadicHodge.LRep p n}
    {r r' : PadicHodge.Γ p → Matrix (Fin n) (Fin n) (PadicHodge.Qp p)} {N N' : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)}
    (h : PadicHodge.IsWeilDeligneRepOf H U r N) (h' : PadicHodge.IsWeilDeligneRepOf H U r' N') {γ : PadicHodge.Γ p} (hγ : γ ∈ H) {a b : ℕ} (hd : PadicHodge.Deg γ a b) :
    (r γ).charpoly = (r' γ).charpoly := by
  obtain ⟨Y, -, hY⟩ := SemistableCompatibility.weilDeligne_unique_up_to_conjugacy n H U r N r' N' h h'
  have e := hY γ hγ ⟨a, b, hd⟩
  have e2 : r' γ = TameTaylorWilesSystems.PowerSumTriangular.conjugation₂ Y (r γ) := by
    rw [TameTaylorWilesSystems.PowerSumTriangular.conjugation₂, ← e, Matrix.mul_assoc, TameTaylorWilesSystems.PowerSumTriangular.coe_mul_coe_inv_GL, Matrix.mul_one]
  rw [e2, charpoly_conjugate]

end ArtinGaloisProofs.SlopeUniqueness

namespace ArtinGalois.AutomorphyLiftingGlobalData

theorem slopesUniq_holds : SlopesUniq := by
  intro p n _ H U
  refine ⟨fun r N r' N' h h' γ hγ a b hd => ArtinGaloisProofs.SlopeUniqueness.charpoly_eq h h' hγ hd, fun r N h => ?_, ?_, ?_⟩
  · obtain ⟨γ, hγ, f, hf, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open h.1.1
    exact ⟨ArtinGaloisProofs.SlopeUniqueness.sl (r γ) f, r, N, h, fun γ' hγ' f' hf' hd' =>
      ArtinGaloisProofs.SlopeUniqueness.indep h hγ hγ' hf hf' hd hd'⟩
  · rintro s s' ⟨r, N, h, hs⟩ ⟨r', N', h', hs'⟩
    obtain ⟨γ, hγ, f, hf, hd⟩ := PhiModuleTheory.G.FrobeniusDegreeOpen.ex_deg_open h.1.1
    rw [hs γ hγ f hf hd, hs' γ hγ f hf hd, ArtinGaloisProofs.SlopeUniqueness.charpoly_eq h h' hγ hd]
  · rintro U' X s hc ⟨r, N, h, hs⟩
    have := ((PadicHodge.local_admissibility_laws p).res n H H U U' X 1 h.1.1 (fun g hg => by simpa using hg)
      (fun g hg => by simpa using hc g hg)).2.2.2.2 r N h
    exact ⟨r, N, by simpa using this, hs⟩

end ArtinGalois.AutomorphyLiftingGlobalData
