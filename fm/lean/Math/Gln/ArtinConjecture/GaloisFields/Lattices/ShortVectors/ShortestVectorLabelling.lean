import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
import Gln.ArtinConjecture.GaloisFields.Lattices.ShortVectors.ShortLatticeVectorsFreeness
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.LabellingExistence
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem complete (i : Fin N) {v : Fin N → K} (hv : v ≠ 0) : ∃ M : GL (Fin N) K, ArtinGalois.FundamentalChainEigenclass.col M i = v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have hd : ((1 : Matrix (Fin N) (Fin N) K).updateCol j v).det ≠ 0 := by
    rw [← Matrix.cramer_apply, Matrix.cramer_one]
    simpa using hj
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
    (((1 : Matrix (Fin N) (Fin N) K).updateCol j v).submatrix id (Equiv.swap i j)) ?_, ?_⟩
  · rw [Matrix.det_permute']
    exact mul_ne_zero (by simp) hd
  · funext a
    show (((1 : Matrix (Fin N) (Fin N) K).updateCol j v).submatrix id (Equiv.swap i j)) a i = v a
    simp

theorem m_nonneg (X : Setup K N) {z : X.Z} (hz : z.1 ∈ X.cone) : 0 ≤ X.m z := by
  refine mul_nonneg (Finset.prod_nonneg fun σ _ => ?_) (finprod_nonneg fun w => norm_nonneg _)
  have h := ((show ∀ σ, (hm (z.1 σ)).PosDef from hz) σ).det_pos
  exact (Complex.pos_iff.1 h).1.le

theorem scaleFreeLength_mono (X : Setup K N) {z : X.Z} (hz : z.1 ∈ X.cone) {v w : Fin N → K}
    (h : X.columnLength z.1 v ≤ X.columnLength z.1 w) : X.scaleFreeLength z v ≤ X.scaleFreeLength z w :=
  mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (m_nonneg X hz) _)

theorem shortest (X : Setup K N) {z : X.Z} (hz : z.1 ∈ X.cone) :
    ∃ M : GL (Fin N) K, Setup.InLat z.2.out (ArtinGalois.FundamentalChainEigenclass.col M ⟨0, X.pos⟩) ∧
      ∀ v : Fin N → K, v ≠ 0 → Setup.InLat z.2.out v → X.columnLength z.1 (ArtinGalois.FundamentalChainEigenclass.col M ⟨0, X.pos⟩) ≤ X.columnLength z.1 v := by
  obtain ⟨n, hn0, hn⟩ := ArtinGaloisProofs.z4trunc.denom z.2.out
  have he : Setup.InLat z.2.out (fun i => (n : K) * (Pi.single (⟨0, X.pos⟩ : Fin N) (1 : K) : Fin N → K) i) :=
    hn _ fun i => by
      rcases eq_or_ne i ⟨0, X.pos⟩ with rfl | h
      · simpa using isIntegral_one
      · simpa [Pi.single_apply, h] using isIntegral_zero
  set e : Fin N → K := fun i => (n : K) * (Pi.single (⟨0, X.pos⟩ : Fin N) (1 : K) : Fin N → K) i with he_def
  have hne : e ≠ 0 := fun h => hn0 (by simpa [he_def] using congrFun h ⟨0, X.pos⟩)
  obtain ⟨v, ⟨⟨hv, hvB⟩, hv0⟩, hmin⟩ :=
    Set.exists_min_image ({v | Setup.InLat z.2.out v ∧ X.columnLength z.1 v ≤ X.columnLength z.1 e} ∩ {v | v ≠ 0})
      (X.columnLength z.1) ((short_finite X hz _ _).subset Set.inter_subset_left) ⟨e, ⟨he, le_rfl⟩, hne⟩
  obtain ⟨M, hM⟩ := complete ⟨0, X.pos⟩ hv0
  refine ⟨M, hM ▸ hv, fun w hw0 hw => ?_⟩
  rw [hM]
  rcases le_total (X.columnLength z.1 w) (X.columnLength z.1 e) with h | h
  · exact hmin w ⟨⟨hw, h⟩, hw0⟩
  · exact hvB.trans h

theorem col_ne (M : GL (Fin N) K) (i : Fin N) : ArtinGalois.FundamentalChainEigenclass.col M i ≠ 0 := fun h =>
  Matrix.GeneralLinearGroup.det_ne_zero M (Matrix.det_eq_zero_of_column_eq_zero i fun j => congrFun h j)

theorem col_mul (g M : GL (Fin N) K) (i : Fin N) : ArtinGalois.FundamentalChainEigenclass.col (g * M) i = g.val *ᵥ ArtinGalois.FundamentalChainEigenclass.col M i := by
  funext a
  simp [ArtinGalois.FundamentalChainEigenclass.col, Matrix.mul_apply, Matrix.mulVec, dotProduct]

def orb (X : Setup K N) : Setoid X.Z where
  r z z' := ∃ g, X.vertexAction₂ g z = z'
  iseqv := ⟨fun z => ⟨1, ArtinGaloisProofs.z6quo.T_one X z⟩, fun ⟨g, h⟩ => ⟨g⁻¹, h ▸ ArtinGaloisProofs.z6quo.T_inv X g _⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [← h', ← h]; exact ArtinGaloisProofs.z6quo.T_mul X g' g _⟩⟩

def rep (X : Setup K N) (z : X.Z) : X.Z := (Quotient.mk (orb X) z).out

theorem rep_rel (X : Setup K N) (z : X.Z) : ∃ g, X.vertexAction₂ g (rep X z) = z :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (orb X) z))

theorem rep_vact_invariant (X : Setup K N) (g : GL (Fin N) K) (z : X.Z) : rep X (X.vertexAction₂ g z) = rep X z :=
  congrArg Quotient.out (Quotient.sound (s := orb X) ⟨g⁻¹, ArtinGaloisProofs.z6quo.T_inv X g z⟩)

theorem uniq (X : Setup K N) (hS : X.Std) {a b : GL (Fin N) K} {r : X.Z} (hr : r.1 ∈ X.cone)
    (h : X.vertexAction₂ a r = X.vertexAction₂ b r) : a = b := by
  refine (inv_mul_eq_one.1 (stab X hS (g := b⁻¹ * a) hr ?_)).symm
  show ArtinGaloisProofs.z6quo.T X (b⁻¹ * a) r = r
  rw [ArtinGaloisProofs.z6quo.T_mul]
  exact (congrArg (ArtinGaloisProofs.z6quo.T X b⁻¹) h).trans (ArtinGaloisProofs.z6quo.T_inv X b r)

def lab (X : Setup K N) (z : X.Z) : GL (Fin N) K :=
  if h : (rep X z).1 ∈ X.cone then (rep_rel X z).choose * (shortest X h).choose else 1

theorem rep_cone (X : Setup K N) {z : X.Z} (hz : z.1 ∈ X.cone) : (rep X z).1 ∈ X.cone := by
  obtain ⟨g, hg⟩ := rep_rel X z
  rw [← hg] at hz
  exact (ArtinGaloisProofs.z6quo.act_cone_iff X g).1 hz

theorem label_eq_mul_shortest_choose (X : Setup K N) (hS : X.Std) {z r : X.Z} {g : GL (Fin N) K} (hr : r.1 ∈ X.cone)
    (e : rep X z = r) (hg : X.vertexAction₂ g r = z) : lab X z = g * (shortest X hr).choose := by
  subst e
  rw [lab, dif_pos hr, uniq X hS hr ((rep_rel X z).choose_spec.trans hg.symm)]

theorem lab_isLabelling (X : Setup K N) (hS : X.Std) : IsLabelling₂ X (lab X) := by
  refine ⟨fun g z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨b, hb⟩ := rep_rel X z
    have h : X.vertexAction₂ (g * b) (rep X z) = X.vertexAction₂ g z :=
      (ArtinGaloisProofs.z6quo.T_mul X g b _).trans (congrArg (X.vertexAction₂ g) hb)
    rw [label_eq_mul_shortest_choose X hS (rep_cone X hz) (rep_vact_invariant X g z) h, label_eq_mul_shortest_choose X hS (rep_cone X hz) rfl hb, mul_assoc]
  · obtain ⟨b, hb⟩ := rep_rel X z
    have hr := rep_cone X hz
    refine ⟨col_ne _ _, ?_⟩
    rw [label_eq_mul_shortest_choose X hS hr rfl hb, col_mul]
    obtain ⟨hv, hmin⟩ := (shortest X hr).choose_spec
    have h1 : X.act b (rep X z).1 = z.1 := congrArg Prod.fst hb
    have h2 : iK K N b • (rep X z).2 = z.2 := congrArg Prod.snd hb
    constructor
    · have := ArtinGaloisProofs.z4trunc.inLat_smul hS b hv
      rwa [QuotientGroup.out_eq', h2] at this
    · intro v hv0 hvL
      refine scaleFreeLength_mono X hz ?_
      have hw := ArtinGaloisProofs.z4trunc.inLat_smul hS b⁻¹ hvL
      rw [QuotientGroup.out_eq', ← h2, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at hw
      have e : b.val *ᵥ ((b⁻¹ : GL (Fin N) K).val *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      have hw0 : (b⁻¹ : GL (Fin N) K).val *ᵥ v ≠ 0 := fun h => hv0 (by rw [← e, h, Matrix.mulVec_zero])
      rw [← h1]
      conv_rhs => rw [← e, ArtinGaloisProofs.z4trunc.vector_length_act_mulVec]
      rw [ArtinGaloisProofs.z4trunc.vector_length_act_mulVec]
      exact hmin _ hw0 hw

end ArtinGaloisProofs.LabellingExistence

theorem ArtinGalois.FundamentalChainRealization.shortestVectorLabellingExists_holds : ArtinGalois.FundamentalChainRealization.ShortestVectorLabellingExists := by
  unfold ArtinGalois.FundamentalChainRealization.ShortestVectorLabellingExists
  intro K _ _ N X hS
  exact ⟨ArtinGaloisProofs.LabellingExistence.lab X, ArtinGaloisProofs.LabellingExistence.lab_isLabelling X hS⟩
