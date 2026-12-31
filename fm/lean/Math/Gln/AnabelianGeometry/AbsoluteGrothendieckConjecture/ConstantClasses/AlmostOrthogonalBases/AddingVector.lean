import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthogonalBases.TriangularMatrices

namespace AbsoluteGrothendieck.ConstantClassPlane.Orth
open Matrix
noncomputable section

variable {Φ : Type} [NormedField Φ] {R : ℕ}

def orExt {m : ℕ} (V : Matrix (Fin m) (Fin m) Φ) (f : Fin m → Φ) : Matrix (Fin (m + 1)) (Fin (m + 1)) Φ :=
  fun i k => Fin.lastCases (Fin.lastCases 1 (fun i' => -f i') i) (fun k' => Fin.lastCases 0 (fun i' => V i' k') i) k

section
variable {m : ℕ} (V : Matrix (Fin m) (Fin m) Φ) (f : Fin m → Φ)

@[simp] theorem orExt_cc (i k : Fin m) : orExt V f i.castSucc k.castSucc = V i k := by simp [orExt]
@[simp] theorem orExt_lc (k : Fin m) : orExt V f (Fin.last m) k.castSucc = 0 := by simp [orExt]
@[simp] theorem orExt_cl (i : Fin m) : orExt V f i.castSucc (Fin.last m) = -f i := by simp [orExt]
@[simp] theorem extendedMatrix_last_last : orExt V f (Fin.last m) (Fin.last m) = 1 := by simp [orExt]

theorem orExt_V {P : Subfield Φ} (hV : OrV P V) (hf : ∀ j, f j ∈ P) : OrV P (orExt V f) := by
  refine ⟨fun i k => ?_, fun k => ?_, fun i k hik => ?_⟩
  · cases k using Fin.lastCases with
    | last => cases i using Fin.lastCases with
      | last => simpa using one_mem P
      | cast i => simpa using neg_mem (hf i)
    | cast k => cases i using Fin.lastCases with
      | last => simpa using zero_mem P
      | cast i => simpa using hV.1 i k
  · cases k using Fin.lastCases with
    | last => simp
    | cast k => simpa using hV.2.1 k
  · cases k using Fin.lastCases with
    | last => exact absurd hik (not_lt.mpr (Fin.le_last i))
    | cast k => cases i using Fin.lastCases with
      | last => simp
      | cast i => simpa using hV.2.2 i k (Fin.castSucc_lt_castSucc_iff.mp hik)

theorem orCol_ext_cs (e : Fin (m + 1) → Fin R → Φ) (k : Fin m) :
    orCol (orExt V f) e k.castSucc = orCol V (fun i => e i.castSucc) k := by
  rw [orCol, linearCombo_castSucc_add_last]; simp [orCol]

theorem orCol_ext_last (e : Fin (m + 1) → Fin R → Φ) :
    orCol (orExt V f) e (Fin.last m) = e (Fin.last m) - orE (fun i => e i.castSucc) f := by
  rw [orCol, linearCombo_castSucc_add_last]
  simp [orE, neg_smul, Finset.sum_neg_distrib]
  try abel

end
end
end AbsoluteGrothendieck.ConstantClassPlane.Orth
