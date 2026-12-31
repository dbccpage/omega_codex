import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LocalFactors
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.LevelSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.KirillovModel
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.KirillovCellSupport
open SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg

variable {x : LocalCorrespondence.LF} {m : ℕ}

abbrev E (x : LocalCorrespondence.LF) (m : ℕ) : x.G m →* x.G (m + 1) := emb (A := x.K) m.le_succ

theorem mem_integralGL_of_inKm {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {l : ℕ} (hl : 1 ≤ l) {X : ArtinGalois.EllipticWhittakerLocal.IntegralLocalMatrix x m} {g : x.G m}
    (hg : ArtinGalois.EllipticWhittakerLocal.InCongruenceSubgroup₂ ϖ l X g) : g ∈ IntegralGLSubgroup x.v (Fin m) := by
  have h := (ArtinGaloisProofs.a5_e1b.mem_maximalCompact_iff_mem_integralGL (x := x)).2 (ArtinGaloisProofs.a5_e1b.mem_integral_KO_of_inKm hϖ hl hg)
  exact mem_integralGL_iff_norm_det.2 ⟨fun i j => h.1.1 i j, h.1.2⟩

theorem emb_principalCongruenceSubgroupGL {L : ℕ} (hL : 0 < L) {k : x.G m} (hk : k ∈ PrincipalCongruenceSubgroupGL x.v (Fin m) L) :
    E x m k ∈ PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) L := by
  rw [mem_principalCongruenceSubgroupGL_pos hL] at hk ⊢
  intro a b
  rw [emb_val, Matrix.sub_apply, upperLeftEmbedMatrix_apply]
  split_ifs with h
  · have := hk ⟨a, h.1⟩ ⟨b, h.2⟩
    rw [Matrix.sub_apply] at this
    rw [show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) a b = (1 : Matrix (Fin m) (Fin m) x.K) ⟨a, h.1⟩ ⟨b, h.2⟩
      from by simp [Matrix.one_apply, Fin.ext_iff]]
    exact this
  · rw [sub_self, norm_zero]; exact pow_nonneg (inv_nonneg.2 (residueCard_pos₃ _).le) _

def blk (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) : Matrix (Fin m) (Fin m) x.K :=
  (LeadingInclusionMatrix x.K (m + 1) m)ᵀ * M * LeadingInclusionMatrix x.K (m + 1) m

theorem blk_apply (M : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (i j : Fin m) :
    blk M i j = M (i.castLE m.le_succ) (j.castLE m.le_succ) := by
  rw [blk, mul_leadingInclusionMatrix_apply m.le_succ, leadingInclusionMatrix_transpose_mul_apply m.le_succ]

theorem transpose_projection_mul_embedding (g : Matrix (Fin m) (Fin m) x.K) :
    (LeadingInclusionMatrix x.K (m + 1) m)ᵀ * upperLeftEmbedMatrix (m + 1) g = g * (LeadingInclusionMatrix x.K (m + 1) m)ᵀ := by
  rw [upperLeftEmbedMatrix, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, PtP m.le_succ]
  simp [Matrix.sub_mul]

theorem blk_emb (a b : Matrix (Fin m) (Fin m) x.K) (W : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) :
    blk (upperLeftEmbedMatrix (m + 1) a * W * upperLeftEmbedMatrix (m + 1) b) = a * blk W * b := by
  rw [blk, blk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, transpose_projection_mul_embedding, Matrix.mul_assoc _ (upperLeftEmbedMatrix (m + 1) b),
    upperLeftEmbedMatrix_mul_leadingInclusion m.le_succ]
  simp only [Matrix.mul_assoc]

theorem blk_uni {w : x.G (m + 1)} (hw : UniT w) (i j : Fin m) (h : j ≤ i) :
    blk w.val i j = (1 : Matrix (Fin m) (Fin m) x.K) i j := by
  have h' : j.castLE m.le_succ ≤ i.castLE m.le_succ := by
    rw [Fin.le_def] at h ⊢; simpa using h
  rw [blk_apply, hw _ _ h']
  simp [Matrix.one_apply, Fin.ext_iff]

theorem blk_det {w : x.G (m + 1)} (hw : UniT w) : (blk w.val).det ≠ 0 := by
  rw [det_of_isUpperTriangular (M := blk w.val) fun i j e => by
    rw [blk_uni hw i j e.le]; exact one_apply_ne (ne_of_gt e)]
  rw [Finset.prod_eq_one fun i _ => by rw [blk_uni hw i i le_rfl, one_apply_eq]]
  exact one_ne_zero

def upperLeftBlockGL (w : x.G (m + 1)) (hw : UniT w) : x.G m := GeneralLinearGroup.mkOfDetNeZero _ (blk_det hw)

theorem upperLeftBlockGL_val (w : x.G (m + 1)) (hw : UniT w) : (upperLeftBlockGL w hw).val = blk w.val := rfl

theorem upperLeftBlockGL_unitriangular (w : x.G (m + 1)) (hw : UniT w) : UniT (upperLeftBlockGL w hw) := fun i j h => blk_uni hw i j h

theorem blk_principalCongruenceSubgroupGL {L : ℕ} (hL : 0 < L) (w : x.G (m + 1)) (hw : UniT w) (g h : x.G m)
    (hk : (E x m g)⁻¹ * w * E x m h ∈ PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) L) :
    g⁻¹ * upperLeftBlockGL w hw * h ∈ PrincipalCongruenceSubgroupGL x.v (Fin m) L := by
  rw [mem_principalCongruenceSubgroupGL_pos hL] at hk ⊢
  intro i j
  have e : (g⁻¹ * upperLeftBlockGL w hw * h).val = blk ((E x m g)⁻¹ * w * E x m h).val := by
    rw [← map_inv, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, emb_val, emb_val, blk_emb, upperLeftBlockGL_val]
  have := hk (i.castLE m.le_succ) (j.castLE m.le_succ)
  rw [e, Matrix.sub_apply, blk_apply]
  rw [Matrix.sub_apply] at this
  rw [show (1 : Matrix (Fin m) (Fin m) x.K) i j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)
    (i.castLE m.le_succ) (j.castLE m.le_succ) from by simp [Matrix.one_apply, Fin.ext_iff]]
  exact this

theorem lastBasisVector_apply (i : Fin (m + 1)) : eA (m + 1) x.K i = if i = Fin.last m then 1 else 0 := by
  simp [eA, Fin.ext_iff]

theorem mem_mirabolic_of_last_row {g : x.G (m + 1)} (h : ∀ j, g.val (Fin.last m) j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j) :
    g ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v := by
  show eA (m + 1) _ ᵥ* g.val = eA (m + 1) _
  funext j
  simp only [vecMul, dotProduct, lastBasisVector_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h, Matrix.one_apply]
  simp [eq_comm]

theorem mem_mirabolic_of_uniT {w : x.G (m + 1)} (hw : UniT w) : w ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v :=
  mem_mirabolic_of_last_row fun j => hw _ _ (Fin.le_last j)

theorem embedding_mem_mirabolic (g : x.G m) : E x m g ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v :=
  mem_mirabolic_of_last_row fun j => by
    rw [emb_val, upperLeftEmbedMatrix_apply, dif_neg (by simp)]

end ArtinGaloisProofs.KirillovCellSupport
