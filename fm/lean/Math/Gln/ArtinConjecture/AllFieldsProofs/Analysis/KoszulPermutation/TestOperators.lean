import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.BernsteinRelations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulPermutation.PermOps
open CategoryTheory _root_.ArtinAllFields.EF.An _root_.ArtinAllFields.EF.An.IwahoriModuleEnd ArtinSoluble ArtinSoluble.L

theorem U_last {p N : ℕ} [Fact p.Prime] {L : PField p} [FiniteDimensional ℚ_[p] L] (ϖ : Lˣ) :
    IwahoriModuleEnd.U N ϖ N = 1 := by
  have e : dg N N ϖ = 1 := by
    simp only [dg, Fin.is_lt, if_true]
    exact map_one _
  rw [IwahoriModuleEnd.U, e, _root_.ArtinAllFields.EF.An.Bern.T_unit]

variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] {V : Places p K}
  {R : Type} [CommRing R] {M : ∀ u, LocalMonoidModule N R (V.𝒦 u)} (h : V.Good M) (hA : ∀ u, IsAct (intg (V.𝒦 u) N) fun g => (M u).A g)

theorem heckeU_mem_ring_intg (u : V.ι) (i : ℕ) : IwahoriModuleEnd.U N (V.ϖ u) i ∈ ring (intg (V.𝒦 u) N) :=
  Subring.closure_mono (Set.image_mono mon_le) (IwahoriModuleEnd.U_mem (Places.Good.ϖ_le u))

include h

theorem hecke_nsmul {u : V.ι} {Δ : Submonoid (GL (Fin N) (V.𝒦 u))} (hΔ : IsAct Δ fun g => (M u).A g)
    {a : IwahoriModuleEnd (V.𝒦 u) N} (ha : a ∈ ring Δ) (n : ℕ) : V.hecke M u (n • a) = n • V.hecke M u a := by
  obtain ⟨r, hr⟩ := h.exists_hom hΔ
  rw [← hr ⟨a, ha⟩, ← map_nsmul, ← MulOpposite.op_smul, hr, AddSubmonoidClass.coe_nsmul]

include hA

theorem X_comm (u v : V.ι) (i l : Fin N) :
    V.hecke M u (IwahoriModuleEnd.X (V.ϖ u) (V.q u) i) ≫ V.hecke M v (IwahoriModuleEnd.X (V.ϖ v) (V.q v) l) =
      V.hecke M v (IwahoriModuleEnd.X (V.ϖ v) (V.q v) l) ≫ V.hecke M u (IwahoriModuleEnd.X (V.ϖ u) (V.q u) i) := by
  have m (u : V.ι) (i : Fin N) := (V.unif u).X_mem_ring_intg (N := N) i
  obtain rfl | n := eq_or_ne u v
  · rw [← h.hecke_mul (hA u) (m _ _) (m _ _), ← h.hecke_mul (hA u) (m _ _) (m _ _), ((V.unif u).X_comm i l).eq]
  · exact h.hecke_comm n (hA u) (m _ _) (hA v) (m _ _)

theorem X_U (u : V.ι) (j : Fin N) :
    V.hecke M u (IwahoriModuleEnd.X (V.ϖ u) (V.q u) j) ≫ V.hecke M u (IwahoriModuleEnd.U N (V.ϖ u) (j + 1)) =
      V.q u ^ j.rev.1 • V.hecke M u (IwahoriModuleEnd.U N (V.ϖ u) j) := by
  rw [← h.hecke_mul (hA u) ((V.unif u).X_mem_ring_intg j) (heckeU_mem_ring_intg u _), (V.unif u).X_mul_U,
    hecke_nsmul h (hA u) (heckeU_mem_ring_intg u _)]

theorem op_succ (e : ℕ) (x : V.ι → Fin N → R) (u : V.ι) (j j' : Fin N) (hj : j.1 + 1 = j'.1) :
    V.op M e x (u, j) = (p ^ e • V.hecke M u (IwahoriModuleEnd.X (V.ϖ u) (V.q u) j)) ≫ V.op M e x (u, j') +
      (∏ i ∈ Finset.Ioi j, x u i) • (p ^ e • V.hecke M u (IwahoriModuleEnd.X (V.ϖ u) (V.q u) j) - x u j • 𝟙 _) := by
  have hI : Finset.Ici j' = Finset.Ioi j := by
    ext i
    simp only [Finset.mem_Ici, Finset.mem_Ioi, Fin.le_def, Fin.lt_def]
    omega
  have hC : p ^ (e * (N - j.1)) * V.q u ^ (N - j.1).choose 2 =
      p ^ e * (p ^ (e * (N - j'.1)) * V.q u ^ (N - j'.1).choose 2) * V.q u ^ j.rev.1 := by
    have hs : N - j.1 = (N - j'.1) + 1 := by omega
    have hr : j.rev.1 = N - j'.1 := by rw [Fin.val_rev]; omega
    rw [hs, hr, Nat.choose_succ_succ', Nat.choose_one_right, Nat.mul_succ, pow_add, pow_add]
    ring
  have hP : ∏ i ∈ Finset.Ici j, x u i = x u j * ∏ i ∈ Finset.Ioi j, x u i := by
    rw [← Finset.Ioi_insert, Finset.prod_insert Finset.notMem_Ioi_self]
  have hXU := X_U h hA u j
  rw [hj] at hXU
  simp only [Places.op, hI, hP, hC, Preadditive.comp_sub, Preadditive.nsmul_comp,
    Linear.comp_smul, Category.comp_id, hXU]
  module

theorem op_last (e : ℕ) (x : V.ι → Fin N → R) (u : V.ι) (j : Fin N) (hj : j.1 + 1 = N) :
    V.op M e x (u, j) = p ^ e • V.hecke M u (IwahoriModuleEnd.X (V.ϖ u) (V.q u) j) - x u j • 𝟙 _ := by
  have hI : Finset.Ici j = {j} := by
    ext i
    simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
    have := i.2
    omega
  have hs : N - j.1 = 1 := by omega
  have hr : j.rev.1 = 0 := by rw [Fin.val_rev]; omega
  have hXU := X_U h hA u j
  rw [hj, U_last, h.hecke_one, Category.comp_id, hr, pow_zero, one_smul] at hXU
  simp [Places.op, hI, hs, hXU]

end ArtinAllFieldsProofs.KoszulPermutation.PermOps
