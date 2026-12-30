import Gln.ArtinConjecture.GaloisFields.Families.ModelHeckeData.StabilizerConjugation
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.DiagonalElement
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DihedralInduction.ConjugateCharacterWeight
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePointWeights.PlacesOfEmbeddings
set_option autoImplicit false
open ArtinSoluble
open DworkFamily.St (AbsGaloisRat Gal Ql DecompositionGroupAt)
open scoped Pointwise

namespace ArtinGaloisProofs.StabilizerConjugation₂

lemma gl_one_ext₄ {R : Type} [CommRing R] {U V : GL (Fin 1) R} (h : U.val 0 0 = V.val 0 0) : U = V := by
  ext i j
  fin_cases i; fin_cases j
  exact h

lemma ht_uniq {p : ℕ} [Fact p.Prime] {H : Subgroup (DworkFamily.St.Γ p)} {ρ ρ' : DworkFamily.St.LocalGaloisMatrixFunction p 1} {γ : DworkFamily.St.Γ p} {a b : ℤ}
    (heq : ∀ g ∈ H, ρ g = ρ' g) (h1 : DworkFamily.St.HasHodgeTateWeightMultiset H ρ γ {a}) (h2 : DworkFamily.St.HasHodgeTateWeightMultiset H ρ' γ {b}) : a = b := by
  have e : DworkFamily.St.HodgeTateSpace H ρ γ a = DworkFamily.St.HodgeTateSpace H ρ' γ a := by
    ext x
    show (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_left' (forall₂_congr fun g hg => by rw [heq g hg])
  have c1 := h1 a
  have c2 := h2 a
  rw [e, ← c2, Multiset.count_singleton_self] at c1
  by_contra hne
  rw [Multiset.count_singleton, if_neg hne] at c1
  exact one_ne_zero c1

section M
variable {B : ArtinGalois.Fam.Base} {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B} {G : ArtinSoluble.Main.Ground Δ c}
  {Bz : ArtinSoluble.Z.Base B.p} (M : G.Model Bz)

lemma mem_gal_sup_iff_of_mem_decomposition {P : Ideal DworkFamily.St.Zb} (hP : ArtinGalois.Data.Over B.p P) {σ : AbsGaloisRat} (hσ : σ ∈ DecompositionGroupAt P) :
    σ ∈ Gal (G.D.kF ⊔ G.A.M) ↔ σ ∈ Gal G.D.F := by
  refine ⟨fun h => ArtinGaloisProofs.F8E_8b.kF_F ((ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff G.A).1 h).1, fun h => ?_⟩
  have hK : σ ∈ Gal G.A.TildeCompositumField := G.A.spl P hP ⟨hσ, h⟩
  obtain ⟨h1, h2, -⟩ := (ArtinGaloisProofs.F8E_8b.mem_galoisGroup_iff_cosetClass_omega G.A).1 hK
  exact (ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff G.A).2 ⟨ArtinGaloisProofs.F8E_8b.K_kF h1, h2⟩

lemma K1_of {P : Ideal DworkFamily.St.Zb} (hP : ArtinGalois.Data.Over B.p P) {x : AbsGaloisRat} (hx : x ∈ DecompositionGroupAt P)
    (hX : x ∈ Gal (G.D.kF ⊔ G.A.M)) : ofAbsGaloisRat B.p x ∈ M.S.K1 := by
  have hK : x ∈ Gal G.A.TildeCompositumField := G.A.spl P hP ⟨hx, (mem_gal_sup_iff_of_mem_decomposition hP hx).1 hX⟩
  obtain ⟨h1, h2, h3⟩ := (ArtinGaloisProofs.F8E_8b.mem_galoisGroup_iff_cosetClass_omega G.A).1 hK
  have hk : ofAbsGaloisRat B.p x ∈ M.S.K := (M.fits.K _).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat])
  refine M.S.mem_K1.2 ⟨M.S.mem_Kω.2 ⟨hk, ?_⟩, ?_⟩
  · have := M.fits.ω (ofAbsGaloisRat B.p x)
    rw [toAbsGaloisRat_ofAbsGaloisRat, h3] at this
    exact Units.val_eq_one.mp this
  · rw [M.fits.rot _ (M.S.K_le_F hk), toAbsGaloisRat_ofAbsGaloisRat, h2]


lemma dec_conj {P : Ideal DworkFamily.St.Zb} {t σ : AbsGaloisRat} : t⁻¹ * σ * t ∈ DecompositionGroupAt (t⁻¹ • P) ↔ σ ∈ DecompositionGroupAt P := by
  simp only [DworkFamily.St.DecompositionGroupAt, MulAction.mem_stabilizer_iff, mul_smul, smul_inv_smul, smul_left_cancel_iff]

lemma keyEq {P : Ideal DworkFamily.St.Zb} (hP : ArtinGalois.Data.Over B.p P) {a b : Fin B.p} {i j : ZMod B.p}
    (ha : G.A.cc (G.A.t a) = i) (hb : G.A.cc (G.A.t b) = j) (hne : ∀ g ∈ M.S.K1, M.Y.ψ i g = M.Y.ψ j g)
    {x : AbsGaloisRat} (hx : x ∈ DecompositionGroupAt P) (hX : x ∈ Gal (G.D.kF ⊔ G.A.M)) :
    G.A.ψ ((G.A.t a)⁻¹ * x * G.A.t a) = G.A.ψ ((G.A.t b)⁻¹ * x * G.A.t b) := by
  have hg := K1_of M hP hx hX
  have hgk : ofAbsGaloisRat B.p x ∈ M.S.kF := M.S.K_le_kF (M.S.K1_le_K hg)
  have elem : ∀ a, ofAbsGaloisRat B.p (G.A.t a) ∈ M.S.K := fun a => (M.fits.K _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact G.A.cos.1 a)
  have rotE : ∀ a, M.S.rot (ofAbsGaloisRat B.p (G.A.t a)) = G.A.cc (G.A.t a) := fun a => by
    rw [M.fits.rot _ (M.S.K_le_F (elem a)), toAbsGaloisRat_ofAbsGaloisRat]
  obtain ⟨e1, r1, m1⟩ := psi_conj M.Y hgk (M.S.K_le_kF (elem a)) ((rotE a).trans ha) (M.S.act_K1 hg i)
  obtain ⟨e2, r2, m2⟩ := psi_conj M.Y hgk (M.S.K_le_kF (elem b)) ((rotE b).trans hb) (M.S.act_K1 hg j)
  have e := congrArg (fun u : (M.Y.O)ˣ => ((M.eO (u : M.Y.O) : c.O) : Ql B.p)) ((e1.symm.trans (hne _ hg)).trans e2)
  rw [eO_psi_zero_eq_entry M m1 r1, eO_psi_zero_eq_entry M m2 r2] at e
  simp only [map_mul, map_inv, toAbsGaloisRat_ofAbsGaloisRat] at e
  exact gl_one_ext₄ e

set_option maxHeartbeats 800000 in
theorem part3 : ∀ i j, i ≠ j → ∃ g ∈ M.S.K1, M.Y.ψ i g ≠ M.Y.ψ j g := by
  intro i j hij
  by_contra hne
  push Not at hne
  obtain ⟨a, ha⟩ := (ArtinGaloisProofs.F8E_8b.cc_bij G.A).2 i
  obtain ⟨b, hb⟩ := (ArtinGaloisProofs.F8E_8b.cc_bij G.A).2 j
  simp only at ha hb
  have hab : a ≠ b := fun h => hij (by rw [← ha, ← hb, h])
  have hP0 := ArtinGaloisProofs.VertexLabelsAndWeights.over_inducedPrime B.jp
  have wt : ∀ a : Fin B.p, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup B.jp (G.D.kF ⊔ G.A.M) (ArtinGaloisProofs.VertexLabelsAndWeights.prI B.jp))
      (fun γ => G.A.ψ ((G.A.t a)⁻¹ * DworkFamily.St.res B.jp γ * G.A.t a)) 1
      {-G.A.w (((1 : DworkFamily.St.Γ B.p) : Ql B.p →+* Ql B.p).comp (B.jp.comp (G.A.t a : DworkFamily.St.Qb →+* DworkFamily.St.Qb)))} := by
    intro a
    have tF := ArtinGaloisProofs.F8E_8b.t_F G.A a
    have tE : G.A.t a ∈ Gal B.E :=
      (ArtinGaloisProofs.F8E_8b.gal_sup.1 (show G.A.t a ∈ Gal (B.E ⊔ G.D.F) from ArtinGaloisProofs.F8E_8b.K_kF (G.A.cos.1 a))).1
    have hE : ∀ x ∈ B.E, (B.jp.comp (G.A.t a : DworkFamily.St.Qb →+* DworkFamily.St.Qb)) x = B.jp x := fun x hx => by
      have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 tE x hx
      show B.jp (G.A.t a x) = B.jp x
      rw [this]
    have hPJ : ArtinGalois.Data.Over B.p ((G.A.t a)⁻¹ • ArtinGaloisProofs.VertexLabelsAndWeights.prI B.jp) := by
      rw [← ArtinGaloisProofs.VertexLabelsAndWeights.inducedPrime_comp]; exact ArtinGaloisProofs.VertexLabelsAndWeights.over_inducedPrime _
    have h := G.A.ht _ (ArtinGaloisProofs.VertexLabelsAndWeights.over_inducedPrime _) _ (ArtinGaloisProofs.VertexLabelsAndWeights.inducedPrime_spec _) hE 1
    have hL : DworkFamily.St.localGaloisSubgroup (B.jp.comp (G.A.t a : DworkFamily.St.Qb →+* DworkFamily.St.Qb)) (G.D.kF ⊔ G.A.M)
        (ArtinGaloisProofs.VertexLabelsAndWeights.prI (B.jp.comp (G.A.t a : DworkFamily.St.Qb →+* DworkFamily.St.Qb))) =
        DworkFamily.St.localGaloisSubgroup B.jp (G.D.kF ⊔ G.A.M) (ArtinGaloisProofs.VertexLabelsAndWeights.prI B.jp) := by
      ext γ
      simp only [DworkFamily.St.localGaloisSubgroup, Subgroup.mem_comap, Subgroup.mem_inf, ArtinGaloisProofs.F8E_8a.res_comp, ArtinGaloisProofs.VertexLabelsAndWeights.inducedPrime_comp]
      constructor
      · rintro ⟨h1, h2⟩
        have hσ := dec_conj.1 h1
        refine ⟨hσ, (mem_gal_sup_iff_of_mem_decomposition hP0 hσ).2 ?_⟩
        have h3 := (mem_gal_sup_iff_of_mem_decomposition hPJ h1).1 h2
        have e : DworkFamily.St.res B.jp γ = G.A.t a * ((G.A.t a)⁻¹ * DworkFamily.St.res B.jp γ * G.A.t a) * (G.A.t a)⁻¹ := by group
        rw [e]
        exact mul_mem (mul_mem tF h3) (inv_mem tF)
      · rintro ⟨h1, h2⟩
        have h1' := (dec_conj (t := G.A.t a)).2 h1
        exact ⟨h1', (mem_gal_sup_iff_of_mem_decomposition hPJ h1').2 (mul_mem (mul_mem (inv_mem tF) ((mem_gal_sup_iff_of_mem_decomposition hP0 h1).1 h2)) tF)⟩
    have hR : DworkFamily.St.pullbackToLocalGalois (B.jp.comp (G.A.t a : DworkFamily.St.Qb →+* DworkFamily.St.Qb)) G.A.ψ =
        fun γ => G.A.ψ ((G.A.t a)⁻¹ * DworkFamily.St.res B.jp γ * G.A.t a) :=
      funext fun γ => by simp only [DworkFamily.St.pullbackToLocalGalois, ArtinGaloisProofs.F8E_8a.res_comp]
    rw [hL, hR] at h
    exact h
  have stableHomologyEquivalences := ht_uniq ?_ (wt a) (wt b)
  swap
  · intro γ hγ
    have hγ' := Subgroup.mem_inf.1 (Subgroup.mem_comap.1 hγ)
    exact keyEq M hP0 ha hb hne hγ'.1 hγ'.2
  have hτ : ∀ x ∈ B.E, (((1 : DworkFamily.St.Γ B.p) : Ql B.p →+* Ql B.p).comp B.jp) x = B.jp x := fun x _ => by simp
  have hd := G.A.dist _ hτ
  have nd : (ArtinGalois.Data.stepWeights B.b B.κ).Nodup := by
    unfold ArtinGalois.Data.stepWeights
    refine (Finset.nodup _).map fun x y h => ?_
    have hk : (B.κ : ℤ) ≠ 0 := by have := B.hκ; omega
    exact mul_right_cancel₀ hk h
  rw [← hd] at nd
  apply hab
  refine Multiset.inj_on_of_nodup_map nd a (Finset.mem_univ a) b (Finset.mem_univ b) ?_
  have := neg_inj.1 stableHomologyEquivalences
  simpa only [RingHom.comp_assoc] using this

end M
end ArtinGaloisProofs.StabilizerConjugation₂
