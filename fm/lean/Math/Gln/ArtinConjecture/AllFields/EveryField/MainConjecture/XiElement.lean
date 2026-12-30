import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Multiplicative
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Position
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {ι Λ Λ' A A' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [IsCNL Λ'] [CommRing A] [CommRing A'] {ρ : MatRep F.G ι Λ} {S T : F.Lev}

def IsCycles (f : Λ →+* A) (ρ : MatRep F.G ι Λ) (c : Conds B F ι A) : Prop :=
  ∀ v i y, (c v i).val (fun g => ((cpt ρ v g).map f).mulVec y - y) = 0
variable (B) in
def IsReg (f : Λ →+* A) (ρ : MatRep F.G ι Λ) : Prop := ∀ v : B.PrimesAboveP F.K, Regular f (cpt ρ v) fun g => padicIntHom p Λ (fixingCyclotomicCharacter g)

theorem card_half (v : B.PrimesAboveP F.K) : 2 * Fintype.card (Half v × ι) = Module.finrank ℚ_[p] v.K * Fintype.card ι := by simp [← mul_assoc, Det.two_half]
theorem map_xi (a : A →+* A') (f : Λ →+* A) (c : Conds B F ι A) : a (xi f ρ S c) = xi (a.comp f) ρ S (c.map a) := by
  rw [xi, C.Gal.map_app]
  exact congrArg (C.Gal.app _) (funext fun i => (Finsupp.mapDomain_mapRange _ _ _ _ a.map_add).symm)

variable (h : ρ.IsRep Λ S.set) (ne : (tames S).Nonempty)
include h ne
theorem exists_isGal : ∃ Δ, IsGal (B := B) ρ S Δ := Det.exists_isGal h ne

theorem IsGal.eq_xi {Δ} (k : IsGal (B := B) ρ S Δ) : ∃ u : Λˣ, ∀ (A : Type) [CommRing A] (f : Λ →+* A) (c : Conds B F ι A), IsCycles f ρ c →
    C.Gal.app (f ∘ Δ) c.glue = f u * xi f ρ S c := by
  obtain ⟨z, hz, n, D, u, P, e⟩ := k
  obtain ⟨w, H⟩ := Det.model_eq h P hz
  exact ⟨w⁻¹, fun A _ f c k => by rw [H f c k, Det.app_eq f e, ← mul_assoc, ← map_mul]; simp⟩

theorem xi_map (φ : Λ →+* Λ') [IsLocalHom φ] : ∃ u : Λ'ˣ, ∀ (A : Type) [CommRing A] (f : Λ' →+* A) (c : Conds B F ι A), IsCycles (f.comp φ) ρ c →
    xi f (ρ.map φ) S c = f u * xi (f.comp φ) ρ S c := by
  obtain ⟨z, hz, n, D, u, P, e⟩ := Det.exists_model B h ne
  let _ := φ.toAlgebra
  have : IsLocalHom (algebraMap Λ Λ') := ‹_›
  refine (Det.model_eq (B := B) ((h.base Λ').extend Λ') ((h.base Λ').presents_H1_extend (K := F.K) Λ' S.isLevel.1 (Det.defect B hz).stable
    (P.base_symbol Λ')) hz).imp fun w H A _ f c k => ?_
  rw [e]; exact H f c k

theorem xi_level (l : S ≤ T) : ∃ u : Λˣ, ∀ (A : Type) [CommRing A] (f : Λ →+* A) (c : Conds B F ι A), IsCycles f ρ c →
    xi f ρ T c = f (u * eul ρ S T) * xi f ρ S c := by
  obtain ⟨z, hz, n, D, u, P, e⟩ := Det.exists_model B h ne
  obtain ⟨N, u', P', eu⟩ := Selmer.presents_level (K := F.K) S.isLevel.1.1 T.isLevel.1.1 (Det.defect B hz).stable Set.sdiff_subset l ne h
    (Det.isReps_new S T) (fun v => isFrob_frob v.1) P
  rw [show tames S ∪ T.set \ S.set = tames T from (Set.union_comm ..).trans (sdiff_sup_sdiff_cancel l S.isLevel.2)] at P'
  let d := (Equiv.sumAssoc (Fin n) (Idx B F ι) (ι × ↥(T.primes \ S.primes))).trans (((Equiv.refl _).sumCongr (.sumComm ..)).trans (Equiv.sumAssoc ..).symm)
  refine (Det.model_eq (B := B) (S := T) (h.mono l) (P'.reindex (.refl _) d.symm) ⟨l hz.1, hz.2⟩).imp fun w H A _ f c k => ?_
  rw [H f c k, e, map_mul, mul_assoc, mul_comm (f (eul ..)), eul, ← Finset.prod_coe_sort, ← Matrix.det_blockDiagonal, f.map_det,
    ← Matrix.det_fromBlocks_zero₁₂ _ (N.map f), ← Matrix.det_submatrix_equiv_self d]
  refine congrArg (f w * Matrix.det ·) ?_
  have eu (g : F.G) := eu (z, g • z) ⟨hz, (Det.defect B hz).stable g g.2 z hz⟩
  ext ((a | a) | a) ((b | b) | b) <;> simp [d, Det.rows, eu, Form.val]

theorem xi_change [IsLocalRing A] {f : Λ →+* A} (reg : IsReg B f ρ) {c c' : Conds B F ι A} (M : ∀ v : B.PrimesAboveP F.K, Matrix (Half v × ι) (Half v × ι) A)
    (e : ∀ v i, (c' v i).on f (cpt ρ v) = ∑ k, M v i k • (c v k).on f (cpt ρ v)) : xi f ρ S c' = (∏ v, (M v).det) * xi f ρ S c := 
  letI := f.toAlgebra; Det.xi_change h ne reg M e

theorem xi_eq_zero {k : Type} [Field k] [Algebra Λ k] {c : Conds B F ι k} (cyc : IsCycles (algebraMap Λ k) ρ c) {z} (hz : z ∈ tames S) :
    xi (algebraMap Λ k) ρ S c = 0 ↔ ∃ b ∈ ρ.H1 Λ S.set (tames S) k, b ≠ 0 ∧ ∀ i, (c.glue i).val (fun g => b (z, g • z)) = 0 := by
  obtain ⟨-, -, n, D, u, P, -⟩ := Det.exists_model B h ne
  obtain ⟨w, H⟩ := Det.model_eq h P hz
  rw [H _ c cyc, (w.isUnit.map _).mul_right_eq_zero, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [← SetLike.mem_coe, ← (P k).image_eq, Set.exists_mem_image, Matrix.fromRows_mulVec, Conds.glue, Det.val_push]
  refine exists_congr fun x => ?_
  have o {m : Type} (D : Matrix m (Fin n ⊕ Idx B F ι) Λ) : mvec D (0 : Fin n ⊕ Idx B F ι → k) = 0 := (DetForm.act D).map_zero
  rw [show (Det.rows _ u z c).mulVec x = _ from Det.mulVec_rows_eq_moduleFormValue u z c x, show (D.map (algebraMap Λ k)).mulVec x = _ from matVec_map_algebraMap (R' := k) D x]
  refine ⟨fun ⟨n, e⟩ => ?_, fun ⟨a, n, b⟩ => ⟨fun e => n (funext fun _ => e ▸ o _), funext (Sum.forall.2 ⟨congrFun a, b⟩)⟩⟩
  have m : mvec D x = 0 := congrArg (· ∘ Sum.inl) e
  exact ⟨m, fun e => n ((P k).injOn m (o D) (e.trans (funext fun _ => (o _).symm))), fun i => congrFun e (.inr i)⟩

theorem xi_mul [IsCNL A] {f : Λ →+* A} {t j} (edge : ∀ v : B.PrimesAboveP F.K, AtEdge f (cpt ρ v)) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {ρ₁ : MatRep F.G ι₁ Λ} {ρ₂ : MatRep F.G ι₂ Λ} {M : Matrix ι ι₁ Λ} {N : Matrix ι₂ ι Λ} (hM : ∀ g, ρ g * M = M * ρ₁ g)
    (hN : ∀ g, ρ₂ g * N = N * ρ g) (inj : Function.Injective M.mulVec) (ex : Function.Exact M.mulVec N.mulVec) (surj : Function.Surjective N.mulVec)
    {c : Conds B F ι A} {c₁ : Conds B F ι₁ A} {c₂ : Conds B F ι₂ A} (k : ∀ v, IsPos t j f (cpt ρ v) (c v))
    (k₁ : ∀ v, IsPos t j f (cpt ρ₁ v) (c₁ v)) (k₂ : ∀ v, IsPos t j f (cpt ρ₂ v) (c₂ v)) :
    Associated (xi f ρ S c) (xi f ρ₁ S c₁ * xi f ρ₂ S c₂) := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ A, f = algebraMap Λ A := ⟨f.toAlgebra, rfl⟩
  obtain ⟨R, s, sp⟩ := Det.exists_split inj ex surj
  obtain ⟨h₁, e₁⟩ := Det.of_retract (B := B) (f := algebraMap Λ A) h sp.RX fun g => .inl (hM g)
  obtain ⟨h₂, -⟩ := Det.of_retract (B := B) (f := algebraMap Λ A) h sp.Ns fun g => .inr (hN g)
  choose d W W₁ u u₁ cyc a a₁ a₂ using fun v => Det.exists_adapted h (edge v) sp hM hN (k v) (k₁ v) (k₂ v)
  have := Det.xi_split ne h h₁ h₂ sp hM hN (c := d) cyc
    (fun v i => Det.cycle_comp hM (d := mvec (Det.kr _ (algebraMap Λ A) R) (d v) i) (by simp [Det.formVal_mulVec_eq_sum, cyc])) (k₂ · |>.cycle) (fun _ _ => rfl) a₂
  rwa [xi_change h ne (edge · |>.regular) W a, xi_change h₁ ne (fun v => (e₁ v (edge v)).regular) W₁ a₁, mul_assoc,
    associated_isUnit_mul_left_iff (IsUnit.prod_univ_iff.2 u), associated_isUnit_mul_right_iff (IsUnit.prod_univ_iff.2 u₁)] at this

end ArtinAllFields.EF.MC
