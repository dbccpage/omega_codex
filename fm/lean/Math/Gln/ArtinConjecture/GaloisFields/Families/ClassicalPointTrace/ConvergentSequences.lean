import Gln.ArtinConjecture.GaloisFields.Families.ClassicalPointTrace.MatricesAtLevelPoints
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.F8t_cl
open ArtinGalois.Fam ArtinGalois.Fam.F8t_cl
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
set_option genInjectivity false
set_option genSizeOf false
set_option maxHeartbeats 800000

section cv
variable (p : ℕ) [Fact p.Prime]
def Cv : Subring (ℕ → Ql p) where
  carrier := {a | ∃ l, Tendsto a NatHyperfilter₂ (𝓝 l)}
  mul_mem' := by rintro a b ⟨l, hl⟩ ⟨l', hl'⟩; exact ⟨l * l', hl.mul hl'⟩
  one_mem' := ⟨1, tendsto_const_nhds⟩
  add_mem' := by rintro a b ⟨l, hl⟩ ⟨l', hl'⟩; exact ⟨l + l', hl.add hl'⟩
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  neg_mem' := by rintro a ⟨l, hl⟩; exact ⟨-l, hl.neg⟩
variable {p}
theorem tendsto_convergentSeq_limUnder (a : Cv p) : Tendsto a.1 NatHyperfilter₂ (𝓝 (limUnder NatHyperfilter₂ a.1)) := tendsto_nhds_limUnder a.2
def convergentSeqLimit : Cv p →+* Ql p where
  toFun a := limUnder NatHyperfilter₂ a.1
  map_one' := tendsto_nhds_unique (tendsto_convergentSeq_limUnder 1) tendsto_const_nhds
  map_mul' a b := tendsto_nhds_unique (tendsto_convergentSeq_limUnder (a * b)) ((tendsto_convergentSeq_limUnder a).mul (tendsto_convergentSeq_limUnder b))
  map_zero' := tendsto_nhds_unique (tendsto_convergentSeq_limUnder 0) tendsto_const_nhds
  map_add' a b := tendsto_nhds_unique (tendsto_convergentSeq_limUnder (a + b)) ((tendsto_convergentSeq_limUnder a).add (tendsto_convergentSeq_limUnder b))
theorem convergentSeqLimit_tendsto (a : Cv p) : Tendsto a.1 NatHyperfilter₂ (𝓝 (convergentSeqLimit a)) := tendsto_convergentSeq_limUnder a
theorem convergentSeqLimit_eq {a : Cv p} {l : Ql p} (h : Tendsto a.1 NatHyperfilter₂ (𝓝 l)) : convergentSeqLimit a = l :=
  tendsto_nhds_unique (tendsto_convergentSeq_limUnder a) h
def convergentSeqEval (n : ℕ) : Cv p →+* Ql p := (Pi.evalRingHom (fun _ => Ql p) n).comp (Cv p).subtype
def convergentSeqConst : Ql p →+* Cv p :=
  (algebraMap (Ql p) (ℕ → Ql p)).codRestrict (Cv p) (fun q => ⟨q, tendsto_const_nhds⟩)
theorem convergentSeqLimit_cst (q : Ql p) : convergentSeqLimit (convergentSeqConst q) = q := convergentSeqLimit_eq tendsto_const_nhds
end cv

variable {B : Base} {D : Datum B} {c : Coef B}
def ToConvergentSeqHom (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y0 : bT D c →+* Ql B.p) (hf : IsLim y0 f) : bT D c →+* Cv B.p :=
  (RingHom.pi fun n => (f n).comp (prT D c n)).codRestrict (Cv B.p) fun t => ⟨y0 t, hf t⟩
theorem convergentSeqEval_toConvergentSeqHom (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y0 : bT D c →+* Ql B.p) (hf : IsLim y0 f) (n : ℕ) (t : bT D c) :
    convergentSeqEval n (ToConvergentSeqHom f y0 hf t) = f n (t n) := rfl
theorem convergentSeqLimit_toConvergentSeqHom (f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y0 : bT D c →+* Ql B.p) (hf : IsLim y0 f) (t : bT D c) :
    convergentSeqLimit (ToConvergentSeqHom f y0 hf t) = y0 t := convergentSeqLimit_eq (hf t)

def sg (n : ℕ) (u : AbstractLevelHeckeAlgebra D c n) : bT D c := Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n u
theorem levelSingle_apply (n : ℕ) (u : AbstractLevelHeckeAlgebra D c n) (k : ℕ) : (sg n u : bT D c) k = Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n u k := rfl
theorem levelMap_mul (n : ℕ) (a b : AbstractLevelHeckeAlgebra D c n) : (sg n (a * b) : bT D c) = sg n a * sg n b := by
  funext k
  show Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n (a * b) k = Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n a k * Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n b k
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]
theorem levelSingle_add (n : ℕ) (a b : AbstractLevelHeckeAlgebra D c n) : (sg n (a + b) : bT D c) = sg n a + sg n b := by
  funext k
  show Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n (a + b) k = Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n a k + Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n b k
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]
theorem levelSingle_zero (n : ℕ) : (sg n 0 : bT D c) = 0 := by
  funext k
  show Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n 0 k = 0
  simp
theorem levelSingle_one (n : ℕ) : (sg n 1 : bT D c) = ind {n} := by
  funext k
  show Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n 1 k = (ind {n} : bT D c) k
  rw [ind_apply]
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]
theorem mul_ind_single (t : bT D c) (n : ℕ) : t * ind {n} = sg n (t n) := by
  funext k
  show t k * (ind {n} : bT D c) k = Pi.single (M := fun n => AbstractLevelHeckeAlgebra D c n) n (t n) k
  rw [ind_apply]
  by_cases hk : k = n
  · subst hk; simp
  · simp [hk]

def lvl {L : Type} [Field L] (y : bT D c →+* L) (n : ℕ) (h : y (ind {n}) = 1) : AbstractLevelHeckeAlgebra D c n →+* L where
  toFun u := y (sg n u)
  map_one' := by rw [levelSingle_one, h]
  map_mul' a b := by rw [levelMap_mul, map_mul]
  map_zero' := by rw [levelSingle_zero, map_zero]
  map_add' a b := by rw [levelSingle_add, map_add]

theorem lvl_comp {L : Type} [Field L] (y : bT D c →+* L) (n : ℕ) (h : y (ind {n}) = 1) :
    (lvl y n h).comp (prT D c n) = y := by
  ext t
  show y (sg n (t n)) = y t
  rw [← mul_ind_single, map_mul, h, mul_one]

end ArtinGaloisProofs.F8t_cl
