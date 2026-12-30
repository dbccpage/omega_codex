import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Determinant.Local
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.GeneratorsLemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix
namespace ArtinAllFieldsProofs.CochainLinearForms
open ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology

section
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ' : Type} [Fintype ι] [DecidableEq ι]
  [CommRing Λ'] [IsCNL Λ']

theorem exists_unit_minor {k : Type} [Field k] (r : MatRep K.fixingSubgroup ι Λ') (hp : (p : Λ') ∈ maximalIdeal Λ')
    (c : r.Cont Λ') (φ : ℤ_[p] →+* Λ') (e : Λ' →+* k)
    (two : ∀ v : ι → k, (∀ g, v ᵥ* (r g).map e = e (φ (fixingCyclotomicCharacter g)) • v) → v = 0) :
    ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) Λ') (u : _) (X : Matrix (Fin n) (Fin m) Λ') (Δ : Λ'),
      Presents (r.cocycleFam Λ' ∅) D u ∧ D * X = Δ • 1 ∧ e Δ ≠ 0 := by
  have hε : Continuous (fixingCyclotomicCharacter (K := K)) := (cyclotomicCharacter.continuous p ℚ_[p] (PadicAlgCl p)).comp continuous_subtype_val
  obtain ⟨r', c', er⟩ : ∃ r' : MatRep K.fixingSubgroup ι Λ', r'.Cont Λ' ∧ ∀ g, r' g = φ (fixingCyclotomicCharacter g) • (r g⁻¹)ᵀ :=
    ⟨r.dual.twist ((Units.map φ.toMonoidHom).comp fixingCyclotomicCharacter), c.dual.twist (IsCont.padic hp φ (Units.continuous_val.comp hε)), fun _ => rfl⟩
  obtain ⟨m, n, D, u, u', P, P', -⟩ := (CohomologyPosition.CocycleGenerators.counts _).presents hε (Net.Eqns.bounded_cocycle _) Model.bounded_invEqns hp c c'
    (fun ψ g => by rw [er, padicHom_unique hp φ ψ]) (r.cocycleFam Λ' ∅) (fun M _ i _ _ => letI := i; (r'.tensor M).invariants.comap (LinearMap.proj ()))
    (CohomologyPosition.CocycleGenerators.sols Λ' r).1 (CohomologyPosition.CocycleGenerators.sols Λ' r').2
  let _ : Algebra Λ' k := e.toAlgebra
  obtain ⟨s, hs⟩ := Det.exists_minor (D := D.map e) fun y hy => by
    have hm : mvec Dᵀ y = 0 := funext fun j => by
      have := congrFun hy j
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at this
      simp only [mvec, Matrix.transpose_apply, Pi.zero_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have z0 : mvec Dᵀ (0 : Fin m → k) = 0 := funext fun j => by simp [mvec]
    refine (P' k).injOn hm z0 ?_
    have inv := (P' k).mapsTo hm
    set b := mvec (u' ()) y with hb
    have hinv : ∀ g, (r'.tensor k g) b = b := fun g => inv g
    have b0 : b = 0 := two b fun g => by
      have h1 : mvec (r' g⁻¹) b = b := hinv g⁻¹
      rw [er, inv_inv] at h1
      have hu : e (φ ↑(fixingCyclotomicCharacter g)) * e (φ ↑(fixingCyclotomicCharacter g⁻¹)) = 1 := by
        rw [← map_mul, ← map_mul, ← Units.val_mul, ← map_mul fixingCyclotomicCharacter, mul_inv_cancel, map_one, Units.val_one, map_one, map_one]
      funext j
      have := congrFun h1 j
      simp only [mvec, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
        map_mul] at this
      simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
      conv_rhs => rw [← this]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination -(e (r g i j) * b i) * hu
    funext t; cases t
    show b = mvec (u' ()) 0
    rw [b0]; exact (funext fun j => by simp [mvec]).symm
  refine ⟨m, n, D, u, (1 : Matrix (Fin n) (Fin n) Λ').submatrix id s * (D.submatrix id s).adjugate, (D.submatrix id s).det, P, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_adjugate]; congr 1; ext; simp [Matrix.mul_apply, Matrix.one_apply]
  · rw [RingHom.map_det]; exact hs

theorem span_at {R : Type} [NormedCommRing R] [IsUltrametricDist R] (e : Λ' →+* R) (pt : IsPoint e) (r : MatRep K.fixingSubgroup ι Λ')
    {m n : ℕ} {D : Matrix (Fin m) (Fin n) Λ'} {u} (P : Presents (r.cocycleFam Λ' ∅) D u) {X : Matrix (Fin n) (Fin m) Λ'} {Δ : Λ'}
    (hX : D * X = Δ • 1) : ∃ (y : Fin n → contCocycles Λ' r.lin ∅) (L : Fin n → Form K.fixingSubgroup ι Λ'),
      ∀ z ∈ Blk.cocycles fun g => (r g).map e, ∀ g i, e Δ * z g i = ∑ l, ((L l).map e).val z * e ((y l).1 g i) := by
  obtain ⟨y, L, H⟩ := CohomologyPosition.CocycleGenerators.exists_gens P hX
  refine ⟨y, L, fun z hz g i => ?_⟩
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra Λ' R, algebraMap Λ' R = e := ⟨e.toAlgebra, rfl⟩
  refine CohomologyPosition.CocycleGenerators.eq_of_quot pt hz fun N c => ?_
  rw [← Algebra.smul_def, map_smul, H _ _ c, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, Form.val, Form.map, Finsupp.sum_mapRange_index (by simp)]
  simp only [← Algebra.smul_def, map_smul, map_finsuppSum]

end

theorem val_map {G ι A A' : Type} [CommRing A] [CommRing A'] (c : Form G ι A) (f : A →+* A') (z : G → ι → A') :
    (c.map f).val z = c.sum fun a r => f r * z a.1 a.2 := by
  rw [Form.val, Form.map, Finsupp.sum_mapRange_index (by simp)]

end ArtinAllFieldsProofs.CochainLinearForms
