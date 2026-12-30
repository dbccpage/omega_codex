import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BasicWeight.CentralCharacterAtInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.HeckeRoots
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.RankOneIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.Evaluation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.CuspForms
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CuspForms
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.F8c_frob
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)
open ArtinGalois.Fam
variable {B : Base} {D : Datum B}

theorem sum_snd (P : Multiset (ℤ × ℂ)) (h : ∀ x ∈ P, x.2 = 0) : P.sum = ((P.map Prod.fst).sum, 0) := by
  induction P using Multiset.induction with
  | empty => simp; rfl
  | cons a P ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih fun x hx => h x (Multiset.mem_cons_of_mem hx)]
    refine Prod.ext rfl ?_
    show a.2 + 0 = 0
    rw [h a (Multiset.mem_cons_self _ _), add_zero]

theorem sum_flip (P : Multiset (ℤ × ℂ)) (h : ∀ x ∈ P, x.2 = 0) (h1 : (P.map Prod.fst).sum = 0) :
    (P.map fun x => (-x.1, x.2)).sum = 0 := by
  rw [sum_snd _ fun x hx => by obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx; exact h y hy, Multiset.map_map,
    show (Prod.fst ∘ fun x : ℤ × ℂ => (-x.1, x.2)) = fun x : ℤ × ℂ => -x.1 from rfl, Multiset.sum_map_neg, h1, neg_zero]
  rfl

theorem m_zero (aS : WeightRingProperties) (c : Coef B) (χ : Arith D) (h : IsOfFinOrder χ.μ) : ∀ τ, χ.m τ = 0 := by
  obtain ⟨-, -, -, hex, hun, -⟩ := aS B D c
  obtain ⟨χ', h1, h2, h3, -⟩ := hex χ.μ χ.δ h χ.fδ
  rw [hun χ χ' h1.symm h2.symm]
  exact h3

theorem centralCharacter_parameter_eq_zero {φ : RamanujanSelberg.G D.K D.N → ℂ} {χ : RamanujanSelberg.G D.K 1 → ℂ} (hw : HasWt (basic D) φ)
    (hp : ∀ e P, HasEmbeddingParameter e φ P → HasEmbeddingParameter e χ {P.sum}) (e : D.K →+* ℂ) : HasEmbeddingParameter e χ {((0 : ℤ), (0 : ℂ))} := by
  have := ArtinGaloisProofs.CentralCharacterValuation.tcK D
  set w := InfinitePlace.mk e with hwd
  have hc : w.IsComplex := IsTotallyComplex.isComplex w
  obtain ⟨P, hP, hP2, hP1⟩ := ArtinGaloisProofs.CentralCharacterValuation.exists_archimedeanParameter_sum_eq_zero hw w hc
  have hne : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun h =>
    InfinitePlace.isComplex_iff.1 hc (ComplexEmbedding.isReal_iff.2 h)
  have hflip : ∀ Q : Multiset (ℤ × ℂ), (Q.map fun x => (-x.1, x.2)).map (fun x => (-x.1, x.2)) = Q := fun Q => by
    simp [Multiset.map_map]
  have hz : ((0 : ℤ), (0 : ℂ)) = 0 := rfl
  by_cases hs : e = w.embedding
  · have he : HasEmbeddingParameter e φ P := fun w' hw' =>
      ⟨fun h => by
        have : w' = w := by rw [← InfinitePlace.mk_embedding w', ← h]
        subst this
        exact hP,
      fun h => by
        have : w' = w := by rw [← InfinitePlace.mk_embedding w', ← InfinitePlace.mk_conjugate_eq, ← h]
        subst this
        exact absurd (h.symm.trans hs) hne⟩
    have := hp e P he
    rwa [sum_snd P hP2, hP1] at this
  · have he : HasEmbeddingParameter e φ (P.map fun x => (-x.1, x.2)) := fun w' hw' =>
      ⟨fun h => by
        have : w' = w := by rw [← InfinitePlace.mk_embedding w', ← h]
        subst this
        exact absurd h hs,
      fun h => by
        have : w' = w := by rw [← InfinitePlace.mk_embedding w', ← InfinitePlace.mk_conjugate_eq, ← h]
        subst this
        rw [hflip]
        exact hP⟩
    have := hp e _ he
    rwa [sum_flip P hP2 hP1, ← hz] at this

theorem ex_cen (hI : AutomorphicInputs) (aS : WeightRingProperties) (c : Coef B) {χ : Arith D} (hμ : IsOfFinOrder χ.μ) {n : ℕ}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hf : IsForm n χ φ) : ∃ ρ : Rep B.p 1, IsCentralCharacterAvatar B φ ρ := by
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hf.1, ArtinGaloisProofs.F8F_rec.sph_of_form hf⟩
  obtain ⟨-, -, h3, h4⟩ := hI.hecke
  have := ArtinGaloisProofs.CentralCharacterValuation.tcK D
  obtain ⟨χ1, hχ1, hd, hp, -⟩ := h4 D.K D.N φ B.fp.out.pos hCu
  have hw := hf.2.2.1
  rw [ArtinGaloisProofs.GenEigenspaceTensorSums.lamOf_basic (m_zero aS c χ hμ)] at hw
  obtain ⟨ρ, -, hB⟩ := (h3 B D.K).2 χ1 hχ1.1 hχ1.2 (centralCharacter_parameter_eq_zero hw hp)
  exact ⟨ρ, χ1, hχ1.1, hd, hB⟩

theorem cen_val (hI : AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hCu : IsAlmostSphericalCuspForm φ) {ρ : Rep B.p 1} (hρ : IsCentralCharacterAvatar B φ ρ)
    {w : RamanujanSelberg.Pl D.K} (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal) {a : Multiset ℂ} (ha : SatAt w φ a)
    {P : Ideal Zb} {f : AbsGaloisRat} (hP : Lies P w) (hf : IsFrob D.K P f) :
    B.iC ((ρ f⁻¹).val 0 0) = a.prod := by
  obtain ⟨φ1, h1, hd1, hB⟩ := hρ
  obtain ⟨-, -, -, h4⟩ := hI.hecke
  have := ArtinGaloisProofs.CentralCharacterValuation.tcK D
  obtain ⟨χ1, hχ1, hd, -, hsa, -⟩ := h4 D.K D.N φ B.fp.out.pos hCu
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hCu.1.ne
  have e : φ1 = χ1 := funext fun g => by
    have := (hd1 (Matrix.GeneralLinearGroup.det g) g0).symm.trans (hd _ g0)
    rw [ArtinGaloisProofs.e_tw.diagonal_det_fin_one] at this
    exact mul_right_cancel₀ hg0 this
  subst e
  obtain ⟨ar, ε, r, hr⟩ := hI.llc.2.2.1
  obtain ⟨⟨V, hV⟩, -, hsat⟩ := (hI.smo D.K 1 φ1 one_pos ⟨h1, hB.1⟩).1 ar ε r hr w
  obtain ⟨σ, hLoc, hIso⟩ := hV
  obtain ⟨i, w0, hi, himg, hd0⟩ := ArtinGaloisProofs.UnramifiedParameterAlgebra.frob_lift hP hf
  have hW := (hB.2.2.2 ar ε r hr w σ i hLoc hi).1 hw
  have e1 := ArtinGaloisProofs.RankOneHeckeRestriction.entry_eq_of_isWeilDeligneAwayFromP hW w0 f⁻¹ himg
  have e2 := ArtinGaloisProofs.RankOneHeckeRestriction.iso1 hIso w0
  have e3 := ((hsat V {a.prod} ⟨σ, hLoc, hIso⟩).1 (hsa w a ha)).2 w0 hd0
  have hroots : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, M.charpoly.roots = {M 0 0} := fun M => by
    rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq, Polynomial.roots_X_sub_C]
  rw [hroots, Multiset.singleton_inj] at e3
  rw [← e3]
  exact e1.symm.trans e2.symm

end ArtinGaloisProofs.F8c_frob
