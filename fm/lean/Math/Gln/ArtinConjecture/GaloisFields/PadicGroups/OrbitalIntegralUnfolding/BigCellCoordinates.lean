import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.MeasureLemmas
import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.BigCellIdentity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {n r M : ℕ}

def eTA (h : n = r + (M + r)) : TA n r ≃ Tri M where
  toFun p := ⟨(⟨p.1.1.val, by have := Fin.lt_def.1 p.2.1; have := p.2.2; omega⟩, ⟨p.1.2.val, by have := p.2.2; omega⟩),
    Fin.mk_lt_mk.2 (Fin.lt_def.1 p.2.1)⟩
  invFun q := ⟨(⟨q.1.1.val, by omega⟩, ⟨q.1.2.val, by omega⟩), Fin.mk_lt_mk.2 (Fin.lt_def.1 q.2), by simp; omega⟩
  left_inv p := by ext <;> rfl
  right_inv q := by ext <;> rfl

def eYM (h : n = r + (M + r)) : InertMiddleCoordinates n r ≃ Tri M where
  toFun p := ⟨(⟨p.1.1.val - r, by have := Fin.lt_def.1 p.2.1; have := p.2.2; omega⟩,
      ⟨p.1.2.val - r, by have := p.2.2; omega⟩),
    Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 p.2.1; have := p.2.2; omega)⟩
  invFun q := ⟨(⟨r + q.1.1.val, by omega⟩, ⟨r + q.1.2.val, by omega⟩),
    Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 q.2; omega), by simp, by simp; omega⟩
  left_inv p := by
    have := Fin.lt_def.1 p.2.1; have := p.2.2
    ext <;> simp <;> omega
  right_inv q := by ext <;> simp

def bottomTriangleMiddleRightIndex (h : n = r + (M + r)) : Tri r ⊕ (Fin M × Fin r) ≃ UpperTriangularTailIndex n r where
  toFun
    | Sum.inl q => ⟨(⟨M + q.1.1.val, by omega⟩, ⟨M + q.1.2.val, by omega⟩),
        Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 q.2; omega), by simp; omega⟩
    | Sum.inr q => ⟨(⟨q.1.val, by omega⟩, ⟨M + q.2.val, by omega⟩), Fin.mk_lt_mk.2 (by omega), by simp; omega⟩
  invFun p :=
    if h1 : p.1.1.val < M then Sum.inr (⟨p.1.1.val, h1⟩, ⟨p.1.2.val - M, by omega⟩)
    else Sum.inl ⟨(⟨p.1.1.val - M, by omega⟩, ⟨p.1.2.val - M, by omega⟩),
      Fin.mk_lt_mk.2 (by have := Fin.lt_def.1 p.2.1; omega)⟩
  left_inv q := by
    rcases q with q | q
    · simp only [Fin.val_mk]
      rw [dif_neg (by omega)]
      congr 1; ext <;> simp
    · simp only [Fin.val_mk]
      rw [dif_pos q.1.isLt]
      congr 1; ext <;> simp
  right_inv p := by
    have := Fin.lt_def.1 p.2.1; have := p.2.2
    dsimp only
    split_ifs with h1 <;> ext <;> simp <;> omega

def middleRightTopRightIndex (h : n = r + (M + r)) (hM : 0 < M) : (Fin M × Fin r) ⊕ (Fin r ⊕ (Fin r × Fin (n - r - 1))) ≃ OffBlockIndex n r where
  toFun
    | Sum.inl q => ⟨(⟨r + q.1.val, by omega⟩, ⟨r + (M + q.2.val), by omega⟩),
        Fin.mk_lt_mk.2 (by omega), by simp, by simp; omega, by simp; omega⟩
    | Sum.inr (Sum.inl i) => ⟨(⟨i.val, by omega⟩, ⟨r, by omega⟩),
        Fin.mk_lt_mk.2 i.isLt, by simp, by (simp <;> omega), by (simp <;> omega)⟩
    | Sum.inr (Sum.inr q) => ⟨(⟨q.1.val, by omega⟩, ⟨r + 1 + q.2.val, by omega⟩),
        Fin.mk_lt_mk.2 (by omega), by (simp <;> omega), by (simp <;> omega), by (simp <;> omega)⟩
  invFun p :=
    if h1 : p.1.1.val < r then
      if h2 : p.1.2.val = r then Sum.inr (Sum.inl ⟨p.1.1.val, h1⟩)
      else Sum.inr (Sum.inr (⟨p.1.1.val, h1⟩, ⟨p.1.2.val - r - 1, by have := p.2.2.1; omega⟩))
    else Sum.inl (⟨p.1.1.val - r, by have := p.2.2.2.1; omega⟩, ⟨p.1.2.val - r - M, by omega⟩)
  left_inv q := by
    rcases q with q | i | q
    · simp only [Fin.val_mk]
      rw [dif_neg (by omega)]
      congr 1; ext <;> simp <;> omega
    · simp
    · simp only [Fin.val_mk]
      rw [dif_pos q.1.isLt, dif_neg (by omega)]
      congr 2; ext <;> simp <;> omega
  right_inv p := by
    have := Fin.lt_def.1 p.2.1; have := p.2.2
    dsimp only
    split_ifs with h1 h2 <;> ext <;> simp <;> omega

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G)

def MiddleUnitriangularBlock₂ (b : Tri M → Q.y.K) : Matrix (Fin M) (Fin M) Q.x.K := Q.unipotentQuotientRepresentative b
def MiddleRightBlock (b : Fin M × Fin r → Q.x.K) : Matrix (Fin M) (Fin r) Q.x.K := Matrix.of fun i j => b (i, j)
def BigCellTopRowEntry (z : Fin r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K) (i : Fin r) (c : ℕ) : Q.x.K :=
  if c = 0 then z i else if hc : c - 1 < n - r - 1 then Z (i, ⟨c - 1, hc⟩) else 0
def W1 (z : Fin r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K) : Matrix (Fin r) (Fin M) Q.x.K :=
  Matrix.of fun i j => BigCellTopRowEntry Q z Z i j.val
def W2 (z : Fin r → Q.x.K) (Z : Fin r × Fin (n - r - 1) → Q.x.K) : Matrix (Fin r) (Fin r) Q.x.K :=
  Matrix.of fun i j => BigCellTopRowEntry Q z Z i (M + j.val)

abbrev OrbitVariables (n r : ℕ) : Type :=
  (Fin r → Q.x.K) × ((TA n r → Q.y.K) × ((UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)))

abbrev BigCellVariables (n r M : ℕ) : Type :=
  (Tri M → Q.y.K) × ((Fin M × Fin r → Q.x.K) × ((Fin r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)))

abbrev mR (n r : ℕ) : Measure (OrbitVariables Q n r) :=
  (mu Q.Dx (Fin r)).prod ((mu Q.Dy (TA n r)).prod ((mu Q.Dx (UpperTriangularTailIndex n r)).prod (mu Q.Dx (Fin r × Fin (n - r - 1)))))
abbrev mW (n r M : ℕ) : Measure (BigCellVariables Q n r M) :=
  (mu Q.Dy (Tri M)).prod ((mu Q.Dx (Fin M × Fin r)).prod ((mu Q.Dx (Fin r)).prod
    (mu Q.Dx (Fin r × Fin (n - r - 1)))))

def sh (h : n = r + (M + r)) (p : OrbitVariables Q n r) : (Tri r → Q.x.K) × BigCellVariables Q n r M :=
  ((fun q => p.2.2.1 (bottomTriangleMiddleRightIndex h (Sum.inl q))), ((fun q => p.2.1 ((eTA h).symm q)),
    ((fun q => p.2.2.1 (bottomTriangleMiddleRightIndex h (Sum.inr q))), (p.1, p.2.2.2))))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem sh_mp (h : n = r + (M + r)) :
    MeasurePreserving (sh Q h) (mR Q n r) ((mu Q.Dx (Tri r)).prod (mW Q n r M)) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have hA := measurePreserving_reindex Q.Dy (eTA h).symm
  have hB := (split Q.Dx (ι := Tri r) (κ := Fin M × Fin r)).comp (measurePreserving_reindex Q.Dx (bottomTriangleMiddleRightIndex h))
  have e0 := (MeasurePreserving.id (mu Q.Dx (Fin r))).prod (hA.prod (hB.prod
    (MeasurePreserving.id (mu Q.Dx (Fin r × Fin (n - r - 1))))))
  have e1 := lcomm (mu Q.Dx (Fin r)) (mu Q.Dy (Tri M))
    (((mu Q.Dx (Tri r)).prod (mu Q.Dx (Fin M × Fin r))).prod (mu Q.Dx (Fin r × Fin (n - r - 1))))
  have e2 := (MeasurePreserving.id (mu Q.Dy (Tri M))).prod ((MeasurePreserving.id (mu Q.Dx (Fin r))).prod
    (measurePreserving_prodAssoc (mu Q.Dx (Tri r)) (mu Q.Dx (Fin M × Fin r))
      (mu Q.Dx (Fin r × Fin (n - r - 1)))))
  have e3 := (MeasurePreserving.id (mu Q.Dy (Tri M))).prod (lcomm (mu Q.Dx (Fin r)) (mu Q.Dx (Tri r))
    ((mu Q.Dx (Fin M × Fin r)).prod (mu Q.Dx (Fin r × Fin (n - r - 1)))))
  have e4 := lcomm (mu Q.Dy (Tri M)) (mu Q.Dx (Tri r)) ((mu Q.Dx (Fin r)).prod
    ((mu Q.Dx (Fin M × Fin r)).prod (mu Q.Dx (Fin r × Fin (n - r - 1)))))
  have e5 := (MeasurePreserving.id (mu Q.Dx (Tri r))).prod ((MeasurePreserving.id (mu Q.Dy (Tri M))).prod
    (lcomm (mu Q.Dx (Fin r)) (mu Q.Dx (Fin M × Fin r)) (mu Q.Dx (Fin r × Fin (n - r - 1)))))
  exact e5.comp (e4.comp (e3.comp (e2.comp (e1.comp e0))))

def cell₃ (h : n = r + (M + r)) (hM : 0 < M) (w : BigCellVariables Q n r M) : (InertMiddleCoordinates n r → Q.y.K) × (OffBlockIndex n r → Q.x.K) :=
  ((fun p => w.1 (eYM h p)), fun p => Sum.elim w.2.1 (Sum.elim w.2.2.1 w.2.2.2) ((middleRightTopRightIndex h hM).symm p))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem measurePreserving_and_measurableEmbedding_cel (h : n = r + (M + r)) (hM : 0 < M) :
    MeasurePreserving (cell₃ Q h hM) (mW Q n r M) ((mu Q.Dy (InertMiddleCoordinates n r)).prod (mu Q.Dx (OffBlockIndex n r))) ∧
      MeasurableEmbedding (cell₃ Q h hM) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  let E1 := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin r ⊕ (Fin r × Fin (n - r - 1)) => Q.x.K)).symm
  let E2 := (MeasurableEquiv.sumPiEquivProdPi
    (fun _ : (Fin M × Fin r) ⊕ (Fin r ⊕ (Fin r × Fin (n - r - 1))) => Q.x.K)).symm
  let E := (MeasurableEquiv.refl (Tri M → Q.y.K)).prodCongr
    ((MeasurableEquiv.refl (Fin M × Fin r → Q.x.K)).prodCongr E1)
  let E' := (MeasurableEquiv.piCongrLeft (fun _ : InertMiddleCoordinates n r => Q.y.K) (eYM h).symm).prodCongr
    (E2.trans (MeasurableEquiv.piCongrLeft (fun _ : OffBlockIndex n r => Q.x.K) (middleRightTopRightIndex h hM)))
  have h1 := (measurePreserving_sumPiEquivProdPi
    (fun _ : Fin r ⊕ (Fin r × Fin (n - r - 1)) => Q.Dx.dx)).symm
  have h2 := (measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin M × Fin r) ⊕ (Fin r ⊕ (Fin r × Fin (n - r - 1))) => Q.Dx.dx)).symm
  have hE := (MeasurePreserving.id (mu Q.Dy (Tri M))).prod ((MeasurePreserving.id (mu Q.Dx (Fin M × Fin r))).prod h1)
  have hE' := (measurePreserving_piCongrLeft (fun _ : InertMiddleCoordinates n r => Q.Dy.dx) (eYM h).symm).prod
    ((measurePreserving_piCongrLeft (fun _ : OffBlockIndex n r => Q.Dx.dx) (middleRightTopRightIndex h hM)).comp h2)
  have e : cell₃ Q h hM = E' ∘ E := by
    funext w
    refine Prod.ext ?_ ?_
    · funext p
      obtain ⟨q, rfl⟩ := (eYM h).symm.surjective p
      show w.1 ((eYM h) ((eYM h).symm q)) =
        MeasurableEquiv.piCongrLeft (fun _ : InertMiddleCoordinates n r => Q.y.K) (eYM h).symm w.1 ((eYM h).symm q)
      rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.apply_symm_apply]
    · funext p
      obtain ⟨q, rfl⟩ := (middleRightTopRightIndex h hM).surjective p
      show Sum.elim w.2.1 (Sum.elim w.2.2.1 w.2.2.2) ((middleRightTopRightIndex h hM).symm (middleRightTopRightIndex h hM q)) =
        MeasurableEquiv.piCongrLeft (fun _ : OffBlockIndex n r => Q.x.K) (middleRightTopRightIndex h hM) (E2 (w.2.1, E1 w.2.2)) (middleRightTopRightIndex h hM q)
      rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
      rcases q with q | q | q <;> rfl
  rw [e]
  exact ⟨hE'.comp hE, (E.trans E').measurableEmbedding⟩

end ArtinGaloisProofs.InertUnfolding₂
