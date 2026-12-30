import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Genericity
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary.GenericRepresentationComparison
variable {x : LF} {n : ℕ}
theorem sph_iff (M : LocalFieldModel x) (σ : Irr x n) :
    (∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k y = y) ↔ (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).Sph := by
  have hk := (RamanujanSelberg.hkL x.F n x.v).1
  constructor
  · rintro ⟨y, y0, h⟩
    exact ⟨y, y0, fun k hk' => h _ (hk ▸ M.tp.map_mem_integralGL_iff₃.2 hk')⟩
  · rintro ⟨y, y0, h⟩
    refine ⟨y, y0, fun k hk' => ?_⟩
    obtain ⟨k, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) k
    exact h k (M.tp.map_mem_integralGL_iff₃.1 (hk ▸ hk'))
theorem heckeEigenvalues_of_pullback (M : LocalFieldModel x) (σ : Irr x n) {α : Fin n → ℂ} (h : AutomorphicRepresentationsGL.HeckeM (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) α) :
    AutomorphicRepresentationsGL.HeckeM σ.rp α :=
  RamanujanSelberg.CompletionIsometryTransport.heckeEigenvalues_of_iso (ρ := AutomorphicRepresentationsGL.Ld.pull M.c.symm (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp)) ⟨LinearEquiv.refl ℂ _, fun g y => by
    show σ.π (AutomorphicRepresentationsGL.Ld.gm M.c (AutomorphicRepresentationsGL.Ld.gm M.c.symm g)) y = σ.π g y
    rw [AutomorphicRepresentationsGL.Ld.gm_gm]⟩ (RamanujanSelberg.CompletionIsometryTransport.heckeEigenvalues_pullback M.tp.symm h)
theorem sph_of (σ : Irr x n) {α : Fin n → ℂ} (h : AutomorphicRepresentationsGL.HeckeM σ.rp α) {y : σ.V} (y0 : y ≠ 0)
    (hy : ∀ k ∈ RamanujanSelberg.KO x.v n, σ.π k y = y) : Spherical σ (AutomorphicRepresentationsGL.ms α) :=
  ⟨by simp [AutomorphicRepresentationsGL.ms], y, y0, hy, fun ϖ u i hi =>
    ((RamanujanSelberg.hkL x.F n x.v).2.2.2 ϖ u i hi).2 σ.rp α y h hy⟩
theorem multiset_eq_of_esymm_eq₅ {a b : Multiset ℂ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ i ≤ n, a.esymm i = b.esymm i) : a = b := by
  have e : (a.map fun t => Polynomial.X - Polynomial.C t).prod = (b.map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, hb]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j (by simpa [Nat.lt_succ_iff] using hj)]
  have := congrArg Polynomial.roots e
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
theorem q_ne (x : LF) : ((√(RamanujanSelberg.q x.v) : ℝ) : ℂ) ≠ 0 := by
  have h : (Ideal.absNorm x.v.asIdeal : ℝ) ≠ 0 := by
    exact_mod_cast fun e => x.v.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have p : 0 < RamanujanSelberg.q x.v := lt_of_le_of_ne (Nat.cast_nonneg _) h.symm
  exact_mod_cast (Real.sqrt_pos.2 p).ne'
theorem sph_uniq (σ : Irr x n) {a : Multiset ℂ} {α : Fin n → ℂ} (s : Spherical σ a) (h : AutomorphicRepresentationsGL.HeckeM σ.rp α) :
    a = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨c, y, y0, hy, e⟩ := s
  obtain ⟨ϖ, u⟩ := (RamanujanSelberg.hkL x.F n x.v).2.2.1
  refine multiset_eq_of_esymm_eq₅ c (by simp [AutomorphicRepresentationsGL.ms]) fun i hi => ?_
  have k := (e ϖ u i hi).symm.trans (((RamanujanSelberg.hkL x.F n x.v).2.2.2 ϖ u i hi).2 σ.rp α y h hy)
  have l := smul_left_injective ℂ y0 k
  exact mul_left_cancel₀ (pow_ne_zero _ (q_ne x)) l
end WeilDeligneDictionary.GenericRepresentationComparison
end
end
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary
open GenericRepresentationComparison
theorem genericity_on_models : GenM := fun _ M _ σ =>
  ⟨good σ, AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso.good M.tp (good σ), fun S _ g => gen_iff S M σ g⟩
theorem genIff : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → LocalCorrespondence.ModelNonempty → LocalCorrespondence.MOD → ParameterRegularIffUnlinked → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → GenIff r := by
  intro S D Md Pr a ε r h x n σ
  obtain ⟨M⟩ := D x
  obtain ⟨ψ, g⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi M.pt
  rw [gen_iff S M σ g, LocalHarmonicAnalysis.zelevinskyGenericUnlinked_of_localLanglandsGL LocalCoefficients.wlf (LocalCoefficients.ht S) M.pt n _ ψ (AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso.good M.tp (good σ)) g,
    Pr x M n, (Md a ε r h x M).2.2 n σ]
theorem satake : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → LocalCorrespondence.ModelNonempty → LocalCorrespondence.MOD → ParameterUnramifiedCompat → ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → Satake r := by
  intro S D Md Pu a ε r h x n σ
  obtain ⟨M⟩ := D x
  have P := LocalLanglandsCorrespondence.recs.locP S
  have gd := AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso.good M.tp (good σ)
  have e := (Md a ε r h x M).2.2 n σ
  obtain ⟨u1, u2⟩ := Pu x M n (r x n σ)
  rw [e] at u1 u2
  have c := P.cas M.pt _ _ gd
  have i1 := (sph_iff M σ).trans (c.trans u1.symm)
  refine ⟨i1, fun u => ?_, fun b s Φ d => ?_⟩
  · obtain ⟨y, y0, hy⟩ := i1.2 u
    obtain ⟨z, hz, -, -⟩ := AutomorphicRepresentationsGL.Lt.hecke_ex LocalCoefficients.wlf P gd ((sph_iff M σ).1 ⟨y, y0, hy⟩)
    exact ⟨_, sph_of σ (heckeEigenvalues_of_pullback M σ hz) y0 hy⟩
  · obtain ⟨-, y, y0, hy, -⟩ := id s
    have sp := (sph_iff M σ).1 ⟨y, y0, hy⟩
    obtain ⟨z, hz, -, t⟩ := AutomorphicRepresentationsGL.Lt.hecke_ex LocalCoefficients.wlf P gd sp
    rw [u2 (i1.1 ⟨y, y0, hy⟩) Φ d, t, sph_uniq σ s (heckeEigenvalues_of_pullback M σ hz)]
end WeilDeligneDictionary
end
end
