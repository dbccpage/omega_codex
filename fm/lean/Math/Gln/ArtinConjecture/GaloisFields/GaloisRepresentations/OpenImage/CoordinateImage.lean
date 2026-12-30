import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OpenImage.EmbeddingsAndInertia
import Gln.Functoriality.SmallRank.NumberFields.Towers.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.KrasnerCrystalline
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.F10_two
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal DecompositionGroupAt Ine)
open ArtinGalois.Fam ArtinGalois.Data

theorem mem_sup {k l : Fld} {g : AbsGaloisRat} : g ∈ Gal (k ⊔ l) ↔ g ∈ Gal k ∧ g ∈ Gal l := by
  show g ∈ (k ⊔ l).fixingSubgroup ↔ _
  rw [IntermediateField.fixingSubgroup_sup]; exact Iff.rfl

theorem gal_anti {k l : Fld} (h : k ≤ l) {g : AbsGaloisRat} (hg : g ∈ Gal l) : g ∈ Gal k :=
  IntermediateField.fixingSubgroup_antitone h hg

theorem under_mono {k l : Fld} (h : k ≤ l) {P Q : Ideal Zb} (e : LieOverSamePlace l P Q) : LieOverSamePlace k P Q := by
  unfold LieOverSamePlace at e ⊢
  ext a
  have := SetLike.ext_iff.1 e (⟨⟨(a : Qb), h (a : k).2⟩, (IsIntegral.map (IntermediateField.inclusion h).toRingHom.toIntAlgHom a.2)⟩ : 𝓞 l)
  exact this

theorem smul_same {k : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal k) (P : Ideal Zb) : LieOverSamePlace k (g • P) P := by
  unfold LieOverSamePlace
  ext a
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • algebraMap (𝓞 k) Zb a = algebraMap (𝓞 k) Zb a := by
    apply Subtype.ext
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (inv_mem hg) _ (a : k).2
  rw [this]

theorem conj_mem_inertia_smul₁₅ {P : Ideal Zb} {g h : AbsGaloisRat} (hh : h ∈ Ine P) : g * h * g⁻¹ ∈ Ine (g • P) := by
  show ∀ x : Zb, (g * h * g⁻¹) • x - x ∈ g • P
  intro x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_smul, show g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ by group, mul_smul]
  exact hh _

variable {B : Base} {D : Datum B}

theorem kF_le_K_datum : D.kF ≤ D.K := sup_le D.hEK D.hFK

theorem complexConj_notMem_gal {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∉ Gal B.E := by
  intro h
  obtain ⟨e, he⟩ := hc
  have hr : InfinitePlace.IsReal (InfinitePlace.mk (e.comp (algebraMap B.E Qb))) := by
    rw [InfinitePlace.isReal_mk_iff]
    refine RingHom.ext fun x => ?_
    have h1 := he (x : Qb)
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ x.2] at h1
    exact h1.symm
  exact InfinitePlace.not_isComplex_iff_isReal.2 hr (IsTotallyComplex.isComplex _)

theorem E_two {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) (g : AbsGaloisRat) : g ∈ Gal B.E ∨ c⁻¹ * g ∈ Gal B.E := by
  haveI : Algebra.IsQuadraticExtension ℚ B.E := ⟨B.dE⟩
  haveI : IsGalois ℚ B.E := inferInstance
  haveI : Normal ℚ B.E := IsGalois.to_normal
  let r := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := Qb) B.E
  have hr : ∀ s : AbsGaloisRat, r s = 1 ↔ s ∈ Gal B.E := by
    intro s
    have hap : ∀ x : B.E, ((r s x : B.E) : Qb) = s (x : Qb) := fun x => AlgEquiv.restrictNormal_commutes s B.E x
    refine ⟨fun h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_, fun h => AlgEquiv.ext fun x => Subtype.ext ?_⟩
    · have := hap ⟨x, hx⟩
      rw [h] at this
      exact this.symm
    · rw [hap, (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ x.2]
      rfl
  have hcard : Nat.card (B.E ≃ₐ[ℚ] B.E) = 2 := by rw [IsGalois.card_aut_eq_finrank, B.dE]
  haveI : Finite (B.E ≃ₐ[ℚ] B.E) := Nat.finite_of_card_ne_zero (by omega)
  have hc1 : r c ≠ 1 := fun h => complexConj_notMem_gal hc ((hr c).1 h)
  by_cases hg : r g = 1
  · exact Or.inl ((hr g).1 hg)
  · right
    obtain ⟨a, b, hab, hu⟩ := Nat.card_eq_two_iff.1 hcard
    have m : ∀ x : B.E ≃ₐ[ℚ] B.E, x = a ∨ x = b := fun x => by
      have := hu.symm ▸ Set.mem_univ x
      simpa using this
    have : r c = r g := by
      rcases m 1 with h1 | h1 <;> rcases m (r c) with h2 | h2 <;> rcases m (r g) with h3 | h3 <;>
        first | exact h2.trans h3.symm | exact absurd (h2.trans h1.symm) hc1 | exact absurd (h3.trans h1.symm) hg
    exact (hr _).1 (by rw [map_mul, map_inv, this, inv_mul_cancel])

theorem cc_moves {c : AbsGaloisRat} (hc : RegularReciprocity.St.IsComplexConjugationElement c) {P : Ideal Zb} (hP : P.IsMaximal) (hp : (B.p : Zb) ∈ P) :
    ¬ LieOverSamePlace B.E P (c • P) := by
  intro h
  haveI := hP.isPrime
  have all : ∀ v : RamanujanSelberg.Pl B.E, (B.p : 𝓞 B.E) ∈ v.asIdeal → v.asIdeal = P.under (𝓞 B.E) := by
    intro v hv
    obtain ⟨Q, hQ, hvQ⟩ := RegularReciprocity.WeilDeligneComparison₂.exists_over' v
    haveI := hQ.isPrime
    have hQp : (B.p : Zb) ∈ Q := by
      have : (B.p : 𝓞 B.E) ∈ Q.under (𝓞 B.E) := hvQ ▸ hv
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at this; exact this
    obtain ⟨g, hg⟩ := AutomorphyLifting.SplitPrimesAndLiftingRestatement.trans_G P Q ((AutomorphyLifting.SplitPrimesAndLiftingRestatement.span_under B.fp.out hP.ne_top hp).symm.trans
      (AutomorphyLifting.SplitPrimesAndLiftingRestatement.span_under B.fp.out hQ.ne_top hQp))
    rcases E_two hc g with hE | hE
    · rw [hvQ, hg]; exact smul_same hE P
    · rw [hvQ, hg, show g • P = c • (c⁻¹ * g) • P by rw [← mul_smul, mul_inv_cancel_left]]
      have hn : LieOverSamePlace B.E (c • (c⁻¹ * g) • P) (c • P) := by
        have e : c • (c⁻¹ * g) • P = (c * (c⁻¹ * g) * c⁻¹) • c • P := by
          simp only [← mul_smul]; congr 1; group
        rw [e]
        refine smul_same ?_ _
        rcases E_two hc (c * (c⁻¹ * g) * c⁻¹) with h' | h'
        · exact h'
        · refine absurd ?_ (complexConj_notMem_gal (B := B) hc)
          have := (Gal B.E).mul_mem ((Gal B.E).inv_mem h') hE
          have h2 : (c⁻¹ * (c * (c⁻¹ * g) * c⁻¹))⁻¹ * (c⁻¹ * g) = c := by group
          rwa [h2] at this
      exact hn.trans h.symm
  obtain ⟨v, v', hne, hv, hv'⟩ := B.spl
  exact hne (HeightOneSpectrum.ext ((all v hv).trans (all v' hv').symm))

section F0
variable (A : F0 D)
set_option maxHeartbeats 400000

theorem omega_one : A.ω 1 = 1 := by
  have h := A.ωmul 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  rcases A.ωpm 1 with e | e <;> rw [e] at h ⊢
  · simp at h

theorem cc_one : A.cc 1 = 0 := by
  have h := A.cocyc 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, omega_one A, Int.cast_one, one_mul] at h
  linear_combination -h

theorem mem_gal_F_of_mem_gal_K {g : AbsGaloisRat} (hg : g ∈ Gal D.K) : g ∈ Gal D.F := gal_anti D.hFK hg

theorem mem_gal_Kt_iff {g : AbsGaloisRat} : g ∈ Gal A.TildeCompositumField ↔ g ∈ Gal D.K ∧ g ∈ Gal A.Mt := mem_sup

theorem conj_mem_gal_Mt₂ {g s : AbsGaloisRat} (hg : g ∈ Gal A.Mt) (hs : s ∈ Gal D.F) : s⁻¹ * g * s ∈ Gal A.Mt := by
  obtain ⟨hF, hc, ho⟩ := (A.hMt g).1 hg
  have hs' := inv_mem hs
  refine (A.hMt _).2 ⟨mul_mem (mul_mem hs' hF) hs, ?_, ?_⟩
  · rw [mul_assoc, A.cocyc _ hs' _ (mul_mem hF hs), A.cocyc _ hF _ hs, hc, ho, Int.cast_one, one_mul, zero_add,
      ← A.cocyc _ hs' _ hs, inv_mul_cancel, cc_one A]
  · rw [A.ωmul _ (mul_mem hs' hF) _ hs, A.ωmul _ hs' _ hF, ho, mul_one, ← A.ωmul _ hs' _ hs, inv_mul_cancel, omega_one A]

theorem conj_G {g s : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) (hs : s ∈ Gal D.K) : s⁻¹ * g * s ∈ Gal (D.kF ⊔ A.M) := by
  obtain ⟨hK, hM⟩ := (mem_gal_Kt_iff A).1 hg
  refine mem_sup.2 ⟨gal_anti kF_le_K_datum (mul_mem (mul_mem (inv_mem hs) hK) hs), ?_⟩
  obtain ⟨h1, h2, -⟩ := (A.hMt _).1 (conj_mem_gal_Mt₂ A hM (mem_gal_F_of_mem_gal_K hs))
  exact (A.hM _).2 ⟨h1, h2⟩

theorem t_mem (k : Fin B.p) : A.t k ∈ Gal D.K := A.cos.1 k

theorem coordinate_mul₃ (k : Fin B.p) {g h : AbsGaloisRat} (hg : g ∈ Gal A.TildeCompositumField) (hh : h ∈ Gal A.TildeCompositumField) :
    A.xj k (g * h) = A.xj k g + A.xj k h := by
  show A.a ((A.t k)⁻¹ * (g * h) * A.t k) = _
  rw [show (A.t k)⁻¹ * (g * h) * A.t k = ((A.t k)⁻¹ * g * A.t k) * ((A.t k)⁻¹ * h * A.t k) by group]
  exact A.isW.hom _ (conj_G A hg (t_mem A k)) _ (conj_G A hh (t_mem A k))

theorem over_p_of_lies_vv {P : Ideal Zb} (h : Lies P D.vv) : Over B.p P := by
  refine ⟨h.1, ?_⟩
  have : (B.p : 𝓞 D.kk) ∈ P.under (𝓞 D.kk) := h.2.symm ▸ D.hvv
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast] at this; exact this

theorem coord {j : WeightGroup D →* A.Wax} (hj : A.IsWeightToAxisArtinMap j) (hL : ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r) (v : D.P)
    (x : (v.1.adicCompletionIntegers D.F)ˣ) (k : Fin B.p) :
    ∃ g ∈ Gal A.TildeCompositumField, ∀ l, A.xj l g = if l = k then (j (QuotientGroup.mk (atv v x))).toAdd else 0 := by
  have key : ∀ v0 ∈ D.P, ∃ w : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w v0 ∧
      (∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ Ind (B.jp.comp (algebraMap B.E Qb)) e) ∧ PlaceLiesAbove w D.vv := by
    intro v0 h
    unfold Datum.P at h
    rw [if_pos A.usesPlaceSet] at h
    exact h
  obtain ⟨w, ⟨Pa, hPa, hPa1, hPa2⟩, -, ⟨Pb, hPb, hPb1, hPb2⟩⟩ := key v.1 v.2
  have hkk : D.kk ≤ D.kF := D.hkk
  obtain ⟨P, hP, hPk, hPv, huniq⟩ := A.small Pb ⟨hPb, hPb2⟩
  have hPF : P.under (𝓞 D.F) = v.1.asIdeal := by
    have e : LieOverSamePlace D.kF Pa P := by
      unfold LieOverSamePlace at hPk ⊢
      rw [← hPk, hPa1, hPb1]
    exact (under_mono (le_sup_right) e).symm.trans hPa2
  have hPvv : Lies P D.vv := ⟨hP, (under_mono hkk hPk).symm.trans hPb2⟩
  have hPp := over_p_of_lies_vv hPvv
  obtain ⟨i, hi, hiP⟩ := exists_emb (v := v.1) hP hPF
  obtain ⟨σ, hσ⟩ := AutomorphyLifting.KrasnerCrystalline.exInd (l := B.p) hP hPp.2
  obtain ⟨ar, ε, r, hl⟩ := hL
  obtain ⟨u, hu, hu0⟩ := exists_artin_eq_unit_deg_zero hl.1 x
  obtain ⟨g, ⟨hg, hgF⟩, -⟩ := RegularReciprocity.WeilDeligneComparison₂.img_ex i hi u
  have hI : g ∈ Ine P := mem_inertia_of_weil_deg_zero hi hP hiP hu0 hg
  have hval : j (QuotientGroup.mk (atv v x)) = A.xi g :=
    hj.2 ar ε r hl v i σ P hi ⟨hσ, hiP⟩ hPv x u g hg hu
  rw [hval]
  have hs := mem_gal_F_of_mem_gal_K (t_mem A k)
  have hIk : A.t k * g * (A.t k)⁻¹ ∈ Ine (A.t k • P) := conj_mem_inertia_smul₁₅ hI
  have hPk' : (A.t k • P).IsMaximal := by
    haveI := hP
    rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _
  have hG : A.t k * g * (A.t k)⁻¹ ∈ Gal A.TildeCompositumField :=
    A.unr _ hPk' (Subgroup.mem_inf.2 ⟨hIk, mul_mem (mul_mem hs hgF) (inv_mem hs)⟩)
  refine ⟨_, hG, fun l => ?_⟩
  show A.a ((A.t l)⁻¹ * (A.t k * g * (A.t k)⁻¹) * A.t l) = _
  rcases eq_or_ne l k with rfl | hlk
  · rw [if_pos rfl]
    show A.a _ = A.a g
    congr 1; group
  rw [if_neg hlk]
  set s := (A.t l)⁻¹ * A.t k with hs'
  have hsK : s ∈ Gal D.K := mul_mem (inv_mem (t_mem A l)) (t_mem A k)
  have e : (A.t l)⁻¹ * (A.t k * g * (A.t k)⁻¹) * A.t l = s * g * s⁻¹ := by rw [hs']; group
  rw [e]
  have hQm : (s • P).IsMaximal := by
    haveI := hP
    rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isMaximal_of_equiv _
  have hQk : LieOverSamePlace D.kF (s • P) P := smul_same (gal_anti kF_le_K_datum hsK) P
  refine A.isW.ram (s • P) hQm ?_ ?_ _ (Subgroup.mem_inf.2 ⟨conj_mem_inertia_smul₁₅ hI, ?_⟩)
  · intro hQ
    have h1 : LieOverSamePlace (D.kF ⊔ A.M) P (s • P) :=
      huniq (s • P) hQm (hPk.trans hQk.symm) hQ
    haveI := hP.isPrime
    haveI := hQm.isPrime
    obtain ⟨h, hh, hhQ⟩ := CharactersWithLocalConditions.trans_primes (D.kF ⊔ A.M) P (s • P) h1
    have hF : D.F ≤ D.kF ⊔ A.M := le_sup_of_le_left le_sup_right
    have hD : h⁻¹ * s ∈ Gal A.TildeCompositumField := A.spl P hPp (Subgroup.mem_inf.2
      ⟨(show (h⁻¹ * s) • P = P by rw [mul_smul, hhQ, inv_smul_smul]),
        mul_mem (inv_mem (gal_anti hF hh)) (mem_gal_F_of_mem_gal_K hsK)⟩)
    have h3 := conj_G A hD (one_mem _)
    rw [inv_one, one_mul, mul_one] at h3
    have h4 : s ∈ Gal (D.kF ⊔ A.M) := by
      have h5 : h * (h⁻¹ * s) ∈ Gal (D.kF ⊔ A.M) := mul_mem hh h3
      rwa [mul_inv_cancel_left] at h5
    exact hlk (A.cos.2.1 l k (mem_sup.2 ⟨hsK, (mem_sup.1 h4).2⟩))
  · intro hQ
    have hEk : B.E ≤ D.kk := A.hE
    have h1 : LieOverSamePlace B.E (s • P) P := under_mono (hEk.trans hkk) hQk
    have h2 : LieOverSamePlace B.E (s • P) (A.c0 • A.Pv) := under_mono (hEk.trans A.hGv.1) hQ
    have h3 : LieOverSamePlace B.E P A.Pv := under_mono (hEk.trans A.hGv.1) hPv
    exact cc_moves A.hc0 A.hPv.1 (over_p_of_lies_vv A.hPv).2 ((h3.symm.trans h1.symm).trans h2)
  · have := conj_G A hG (t_mem A l)
    rwa [e] at this

end F0
end ArtinGaloisProofs.F10_two
