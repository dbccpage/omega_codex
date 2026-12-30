import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacterAvatars.FiniteOrderStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BasicWeight.CentralCharacterAtInfinity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.Families.BasePointForm.HeckeRoots
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.RankOneIsomorphism
import Gln.ArtinConjecture.GaloisFields.Families.AxisMap.Evaluation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.CuspForms
import Gln.ArtinConjecture.GaloisFields.Families.EigenspaceCount.CuspForms
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.Families.CentralCharacter.ChebotarevSequences
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField IsDedekindDomain Filter
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.AvatarFiniteOrder
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep IsRep)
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

theorem embeddingParameter_centralCharacter_zero {φ : RamanujanSelberg.G D.K D.N → ℂ} {χ : RamanujanSelberg.G D.K 1 → ℂ} (hw : HasWt (basic D) φ)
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

theorem ex_fin (hI : AutomorphicInputs) (aS : WeightRingProperties) (c : Coef B) {χ : Arith D} (hμ : IsOfFinOrder χ.μ) {n : ℕ}
    {φ : RamanujanSelberg.G D.K D.N → ℂ} (hf : IsForm n χ φ) :
    ∃ ρ : Rep B.p 1, IsCentralCharacterAvatar B φ ρ ∧ ∃ m, 0 < m ∧ ∀ g ∈ Gal D.K, ρ g ^ m = 1 := by
  have hCu : IsAlmostSphericalCuspForm φ := ⟨hf.1, ArtinGaloisProofs.F8F_rec.sph_of_form hf⟩
  obtain ⟨-, -, h3, h4⟩ := hI.hecke
  have := ArtinGaloisProofs.CentralCharacterValuation.tcK D
  obtain ⟨χ1, hχ1, hd, hp, -⟩ := h4 D.K D.N φ B.fp.out.pos hCu
  have hw := hf.2.2.1
  rw [ArtinGaloisProofs.GenEigenspaceTensorSums.lamOf_basic (m_zero aS c χ hμ)] at hw
  obtain ⟨ρ, hm, hB⟩ := (h3 B D.K).2 χ1 hχ1.1 hχ1.2 (embeddingParameter_centralCharacter_zero hw hp)
  exact ⟨ρ, ⟨χ1, hχ1.1, hd, hB⟩, hm⟩

theorem frob_eq (hI : AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hCu : IsAlmostSphericalCuspForm φ) {ρ ρ' : Rep B.p 1} (hρ : IsCentralCharacterAvatar B φ ρ)
    (hρ' : IsCentralCharacterAvatar B φ ρ') {w : RamanujanSelberg.Pl D.K} (hw : (B.p : 𝓞 D.K) ∉ w.asIdeal)
    {P : Ideal Zb} {f : AbsGaloisRat} (hP : Lies P w) (hf : IsFrob D.K P f) : ρ f⁻¹ = ρ' f⁻¹ := by
  obtain ⟨φ1, h1, hd1, hB⟩ := hρ
  obtain ⟨φ2, h2, hd2, hB'⟩ := hρ'
  obtain ⟨g0, hg0⟩ := Function.ne_iff.1 hCu.1.ne
  have e : φ1 = φ2 := funext fun g => by
    have := (hd1 (Matrix.GeneralLinearGroup.det g) g0).symm.trans (hd2 _ g0)
    rw [ArtinGaloisProofs.e_tw.diagonal_det_fin_one] at this
    exact mul_right_cancel₀ hg0 this
  subst e
  obtain ⟨ar, ε, r, hr⟩ := hI.llc.2.2.1
  obtain ⟨⟨V, hV⟩, -, -⟩ := (hI.smo D.K 1 φ1 one_pos ⟨h1, hB.1⟩).1 ar ε r hr w
  obtain ⟨σ, hLoc, -⟩ := hV
  obtain ⟨i, w0, hi, himg, -⟩ := ArtinGaloisProofs.UnramifiedParameterAlgebra.frob_lift hP hf
  have e1 := ArtinGaloisProofs.RankOneHeckeRestriction.entry_eq_of_isWeilDeligneAwayFromP ((hB.2.2.2 ar ε r hr w σ i hLoc hi).1 hw) w0 f⁻¹ himg
  have e2 := ArtinGaloisProofs.RankOneHeckeRestriction.entry_eq_of_isWeilDeligneAwayFromP ((hB'.2.2.2 ar ε r hr w σ i hLoc hi).1 hw) w0 f⁻¹ himg
  refine Units.ext (Matrix.ext fun a b => ?_)
  rw [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
  exact B.iC.injective (e1.symm.trans e2)

theorem nhds_normal {k L : Type} [Field k] [Field L] [Algebra k L] [IsGalois k L] {s : Set (L ≃ₐ[k] L)}
    (h : s ∈ 𝓝 1) : ∃ E : IntermediateField k L, FiniteDimensional k E ∧ E.fixingSubgroup.Normal ∧
      (E.fixingSubgroup : Set (L ≃ₐ[k] L)) ⊆ s := by
  obtain ⟨E, hE, hEn, hEs⟩ := (krullTopology_mem_nhds_one_iff_of_normal k L _).1 h
  have : IsGalois k E := ⟨⟩
  exact ⟨E, hE, (InfiniteGalois.normal_iff_isGalois E).2 this, hEs⟩

theorem cen_uniq (hI : AutomorphicInputs) {φ : RamanujanSelberg.G D.K D.N → ℂ} (hCu : IsAlmostSphericalCuspForm φ) {ρ ρ' : Rep B.p 1} (hρ : IsCentralCharacterAvatar B φ ρ)
    (hρ' : IsCentralCharacterAvatar B φ ρ') {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : ρ g = ρ' g := by
  obtain ⟨φ1, h1, hd1, hB⟩ := id hρ
  obtain ⟨φ2, h2, hd2, hB'⟩ := id hρ'
  have hc1 := hB.2.1.2 g hg
  have hc2 := hB'.2.1.2 g hg
  refine Units.ext ?_
  by_contra hne
  obtain ⟨U, V, hU, hV, hgU, hgV, hdis⟩ := t2_separation hne
  have hnh : {x | (ρ x).val ∈ U ∧ (ρ' x).val ∈ V} ∈ 𝓝[(Gal D.K : Set AbsGaloisRat)] g :=
    inter_mem (Filter.mem_map.1 (hc1 (hU.mem_nhds hgU))) (Filter.mem_map.1 (hc2 (hV.mem_nhds hgV)))
  obtain ⟨s, hs, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnh
  have h1' : (fun x : AbsGaloisRat => g * x) ⁻¹' s ∈ 𝓝 (1 : AbsGaloisRat) :=
    (continuous_const_mul g).continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨E, hE, hEn, hEs⟩ := nhds_normal h1'
  have := hE
  have hgal : ∀ x, x ∈ Gal (D.K ⊔ E) ↔ x ∈ Gal D.K ∧ x ∈ Gal E := fun x => by
    show x ∈ IntermediateField.fixingSubgroup _ ↔ _
    rw [IntermediateField.fixingSubgroup_sup]
    exact Iff.rfl
  have hnE : (Gal E).Normal := hEn
  have hN : CharactersWithLocalConditions.GalOver D.K (D.K ⊔ E) := ⟨le_sup_left, fun a ha h hh => by
    obtain ⟨hhK, hhE⟩ := (hgal h).1 hh
    exact (hgal _).2 ⟨mul_mem (mul_mem ha hhK) (inv_mem ha), hnE.conj_mem h hhE a⟩⟩
  obtain ⟨P, hP, hoff, -, f, hf, hd⟩ := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂ D.K (D.K ⊔ E) inferInstance hN g⁻¹ (inv_mem hg)
    {B.p} (fun q hq => by rw [Finset.mem_singleton.1 hq]; exact B.fp.out)
  have hp : (B.p : 𝓞 D.K) ∉ (TotallyRealModularity.pl D.K P hP).asIdeal := fun h => hoff B.p (Finset.mem_singleton_self _) (by
    have h' : algebraMap (𝓞 D.K) Zb (B.p : 𝓞 D.K) ∈ P := h
    rwa [map_natCast] at h')
  have hfK : f ∈ Gal D.K := hf.1
  have hd' : g⁻¹ * f⁻¹ ∈ Gal E := by
    have h3 := hnE.conj_mem _ (((hgal _).1 hd).2) f
    simpa [mul_assoc] using h3
  have hm : f⁻¹ ∈ s ∩ ↑(Gal D.K) := ⟨by simpa [mul_assoc] using hEs hd', inv_mem hfK⟩
  obtain ⟨hu, hv⟩ := hsub hm
  have e := frob_eq hI hCu hρ hρ' hp (P := P) (f := f) ⟨hP, rfl⟩ hf
  exact Set.disjoint_left.1 hdis hu (show (ρ f⁻¹).val ∈ V by rw [e]; exact hv)

end ArtinGaloisProofs.AvatarFiniteOrder
