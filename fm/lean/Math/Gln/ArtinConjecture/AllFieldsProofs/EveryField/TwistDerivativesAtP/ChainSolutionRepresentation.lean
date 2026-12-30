import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.KuriharaDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KuranishiAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ}

theorem c3_toMat_sub_one {B : Type} [CommRing B] (t : Fin n → B) (y : Mat n B) (i k : Fin (n + 1)) :
    (toMat t y - 1) i k = wt t i k * (y - 1) i k := by
  rcases eq_or_ne i k with rfl | h
  · have hw : wt t i i = 1 := Finset.prod_eq_one fun j _ => if_neg fun h => lt_irrefl _ (h.1.trans_lt h.2)
    rw [Matrix.sub_apply, Matrix.sub_apply, toMat_apply, hw, one_mul, one_mul]
  · rw [Matrix.sub_apply, Matrix.sub_apply, toMat_apply, Matrix.one_apply_ne h, sub_zero, sub_zero]

section Rep
variable {B : Type} [CommRing B] {P : Pl D Empty n B} {Λ : Type} [CommRing Λ] [Algebra Λ B] {S : D.K.Lev}

theorem c3_mat_eq (s : IsPlainSolution 0 D.F Λ S P) (g : D.K.G) : P.toSol.mat g = toMat P.t (P.r g) := by
  rw [Sol.mat, s.x]

theorem c3_mat_mul (s : IsPlainSolution 0 D.F Λ S P) (g h : D.K.G) : P.toSol.mat (g * h) = P.toSol.mat g * P.toSol.mat h := by
  rw [c3_mat_eq s, c3_mat_eq s, c3_mat_eq s, s.mul_K D.K_le_F, Pl.mul, dmul_zero_exp_eq_omul, toMat_orderMul]

theorem c3_mat_one (s : IsPlainSolution 0 D.F Λ S P) : P.toSol.mat 1 = 1 := by
  rw [c3_mat_eq s, OneMemClass.coe_one, s.junk 1 (Or.inr (Or.inl rfl)), toMat_one]

def c3_rep (s : IsPlainSolution 0 D.F Λ S P) : MatRep D.K.G (Fin (n + 1)) B where
  toFun g := P.toSol.mat g
  map_one' := c3_mat_one s
  map_mul' := c3_mat_mul s

theorem c3_rep_apply (s : IsPlainSolution 0 D.F Λ S P) (g : D.K.G) : c3_rep s g = P.toSol.mat g := rfl
end Rep

def c3_dual {G ι A : Type} [Group G] [Fintype ι] [DecidableEq ι] [CommRing A] (ρ : MatRep G ι A) : MatRep G ι A where
  toFun g := (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by simp only [mul_inv_rev, map_mul, Matrix.transpose_mul]

theorem c3_dual_apply {G ι A : Type} [Group G] [Fintype ι] [DecidableEq ι] [CommRing A] (ρ : MatRep G ι A) (g : G) :
    c3_dual ρ g = (ρ g⁻¹)ᵀ := rfl

variable {E : ImagQuad p} {F : Fld E} {B : Type} [CommRing B] [IsCNL B] [PComplete p B]

theorem c3_small_dual {T : F.Lev} {ρ : MatRep F.G (Fin (n + 1)) B} (h : MC.Small T ρ) : MC.Small T (c3_dual ρ) := by
  obtain ⟨⟨pm, c, u⟩, one, tame⟩ := h
  refine ⟨⟨pm, fun i j => ?_, fun g hg => ?_⟩, fun g i k => ?_, tame⟩
  · exact (c j i).comp (f := fun g : F.G => g⁻¹) continuous_inv
  · obtain ⟨w, hw, hI⟩ := hg
    rw [c3_dual_apply, u g⁻¹ ⟨w, hw, by simpa using w.I.inv_mem hI⟩, Matrix.transpose_one]
  · rw [c3_dual_apply, ← Matrix.transpose_one, ← Matrix.transpose_sub, Matrix.transpose_apply]
    exact one _ _ _

omit [PComplete p B] in
theorem c3_small_rep {T : D.K.Lev} {P : Pl D Empty n B} (s : IsPlainSolution 0 D.F B T P) (m : ∀ a, P.co a ∈ maximalIdeal B)
    (hp : (p : B) ∈ nonunits B) (tame : (MC.tames T).Nonempty) : MC.Small T (c3_rep s) := by
  refine ⟨⟨hp, fun i j => ?_, fun g hg => ?_⟩, fun g i k => ?_, tame⟩
  · have e : (fun g : D.K.G => c3_rep s g i j) = fun g : D.K.G => wt P.t i j • P.r (g : 𝔾 p) i j :=
      funext fun g => by rw [c3_rep_apply, c3_mat_eq s, toMat_apply, smul_eq_mul]
    rw [e]
    exact (s.cont_K D.K_le_F i j).const_smul _
  · rw [c3_rep_apply, c3_mat_eq s, s.unr g hg, toMat_one]
  · rw [c3_rep_apply, c3_mat_eq s, c3_toMat_sub_one]
    exact Ideal.mul_mem_left _ _ (m (.inr (.inr ((g : 𝔾 p), i, k))))

def c3_kRep {O : Type} [CommRing O] (k : Kind O D) {A : Type} [CommRing A] (ρ : MatRep D.K.G (Fin (n + 1)) A) :
    MatRep D.K.G (Fin (n + 1)) A := if k.dual then c3_dual ρ else ρ

theorem c3_kRep_apply {O : Type} [CommRing O] (k : Kind O D) {A : Type} [CommRing A] (ρ : MatRep D.K.G (Fin (n + 1)) A)
    (g : D.K.G) : c3_kRep k ρ g = k.rep (fun g => ρ g) g := by
  unfold c3_kRep Kind.rep
  split_ifs <;> rfl

theorem c3_small_kRep {O : Type} [CommRing O] (k : Kind O D) {T : D.K.Lev} {ρ : MatRep D.K.G (Fin (n + 1)) B}
    (h : MC.Small T ρ) : MC.Small T (c3_kRep k ρ) := by
  unfold c3_kRep
  split_ifs
  · exact c3_small_dual h
  · exact h

theorem c3_rep_map {O : Type} [CommRing O] (k : Kind O D) {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A')
    (x : D.K.G → Mat n A) (g : D.K.G) : (k.rep x g).map f = k.rep (fun g => (x g).map f) g := by
  unfold Kind.rep
  split_ifs <;> simp [Matrix.transpose_map]

theorem c3_sol_mat_map {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (P : RankInduction₂.Sol D.K n A) (g : D.K.G) :
    (P.map f).mat g = (P.mat g).map f := by
  simp only [RankInduction₂.Sol.mat, map_toMat]
  rfl
end ArtinAllFieldsProofs.KuranishiAtP
