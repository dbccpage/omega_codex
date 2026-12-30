import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.UnipotentApproximation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise
noncomputable section
namespace ArtinGaloisProofs.FiniteDoubleCosetDecomposition
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def ConjugateIntegralAddSubgroup (z : Fin n → (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K) where
  carrier := {a | ∀ i j, ((z i)⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val * a * (z j).val ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K}
  add_mem' {a b} ha hb i j := by rw [mul_add, add_mul]; exact add_mem (ha i j) (hb i j)
  zero_mem' i j := by rw [mul_zero, zero_mul]; exact zero_mem _
  neg_mem' {a} ha i j := by rw [mul_neg, neg_mul]; exact neg_mem (ha i j)

theorem isOpen_adelic_additive_subgroup (z : Fin n → (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) : IsOpen ((ConjugateIntegralAddSubgroup z : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := by
  have e : ((ConjugateIntegralAddSubgroup z : AddSubgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) =
      ⋂ i, ⋂ j, (fun a => ((z i)⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val * a * (z j).val) ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := by
    ext a; simp only [Set.mem_iInter, Set.mem_preimage]; exact Iff.rfl
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage ((continuous_const.mul continuous_id).mul continuous_const)

theorem exists_sub_algebraMap_mem_Vz (z : Fin n → (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ K) :
    ∃ α : K, a - algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) α ∈ ConjugateIntegralAddSubgroup z := by
  have ho : IsOpen {x : AutomorphicRepresentationsGL.FiniteAdeles₄ K | a - x ∈ ConjugateIntegralAddSubgroup z} := (isOpen_adelic_additive_subgroup z).preimage (continuous_const.sub continuous_id)
  obtain ⟨α, hα⟩ := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.exists_mem_open ho ⟨a, by simp [zero_mem]⟩
  exact ⟨α, hα⟩

theorem unitDiagonal_inv_val {A : Type} [CommRing A] (z : Fin n → Aˣ) :
    ((SymplecticTransfer.dg z)⁻¹).val = Matrix.diagonal fun i => ((z i)⁻¹ : Aˣ).val := rfl

theorem unitDiagonal_val {A : Type} [CommRing A] (z : Fin n → Aˣ) : (SymplecticTransfer.dg z).val = Matrix.diagonal fun i => (z i).val := rfl

theorem conj_entry (z : Fin n → (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (m : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (a b : Fin n) :
    ((SymplecticTransfer.dg z)⁻¹ * m * SymplecticTransfer.dg z).val a b = ((z a)⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val * m.val a b * (z b).val := by
  rw [Units.val_mul, Units.val_mul, unitDiagonal_inv_val, unitDiagonal_val, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem conj_mem (z : Fin n → (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ) (m : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (hm : IsAdelicUpperUnitriangular m)
    (hV : ∀ a b, a < b → m.val a b ∈ ConjugateIntegralAddSubgroup z) : (SymplecticTransfer.dg z)⁻¹ * m * SymplecticTransfer.dg z ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n) := by
  classical
  have hdm : m.val.det = 1 := by
    rw [Matrix.det_of_upperTriangular (fun a b h => (hm a b (le_of_lt h)).trans (Matrix.one_apply_ne (ne_of_gt h)))]
    exact Finset.prod_eq_one fun i _ => by rw [hm i i le_rfl, Matrix.one_apply_eq]
  have hdet : ((SymplecticTransfer.dg z)⁻¹ * m * SymplecticTransfer.dg z).val.det = 1 := by
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_right_comm, ← det_mul, Units.inv_mul, det_one,
      one_mul, hdm]
  refine AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, ?_⟩
  · rw [localComponent_val_apply, conj_entry]
    rcases lt_trichotomy a b with h | h | h
    · exact AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 (hV a b h a b) v
    · subst h
      rw [hm a a le_rfl, Matrix.one_apply_eq, mul_one, Units.inv_mul, map_one, norm_one]
    · rw [hm a b h.le, Matrix.one_apply_ne h.ne', mul_zero, zero_mul, map_zero, norm_zero]
      exact zero_le_one
  · show ‖((AutomorphicRepresentationsGL.ev v).mapMatrix ((SymplecticTransfer.dg z)⁻¹ * m * SymplecticTransfer.dg z).val).det‖ = 1
    rw [← RingHom.map_det, hdet, map_one, norm_one]

theorem norm_one_of_v {v : Pl K} (x : Fv K v) (h : Valued.v x = 1) : ‖x‖ = 1 := by
  have h0 : x ≠ 0 := by rintro rfl; simp at h
  have h1 : ‖x‖ ≤ 1 := (SymplecticTransfer.mem_int_iff x).1 (by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact h.le)
  have h2 : ‖x⁻¹‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 (by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, h, inv_one])
  rw [norm_inv] at h2
  exact le_antisymm h1 ((inv_le_one₀ (norm_pos_iff.2 h0)).1 h2)

theorem entry4 {A : Type} [CommRing A] (d1 d2 d3 : Fin n → A) (M : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    (Matrix.diagonal d1 * M * Matrix.diagonal d2 * Matrix.diagonal d3) i j = d1 i * M i j * d2 j * d3 j := by
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem decomp : ∃ D : Finset (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)), ∀ x : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K),
    ∃ γ : GL (Fin n) K, ∃ d ∈ D, ∃ k ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n), x = iKK γ * d * k := by
  classical
  obtain ⟨X, hX⟩ := ClassFieldsTheory.B.idele_fin' (E := K)
  refine ⟨(Finset.univ : Finset (Fin n → X)).image fun z => SymplecticTransfer.dg fun i => (z i).val, fun x => ?_⟩
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₄ x
  choose y hy using diag_unit b hb
  choose z hzX al hw using fun i => hX (y i)
  let W : Fin n → (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := fun i => FiniteAdeleRing.unitEmbedding (𝓞 K) K (al i)
  let w : Fin n → (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ := fun i => y i * (W i * z i)⁻¹
  have hyw : ∀ i, y i = W i * z i * w i := fun i => by
    simp only [w]; rw [mul_comm (y i), ← mul_assoc, mul_inv_cancel, one_mul]
  have hwK : SymplecticTransfer.dg w ∈ AutomorphicRepresentationsGL.Loc.Kf K (Fin n) := by
    refine AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => ?_
    have e : AutomorphicRepresentationsGL.Loc.cp v (SymplecticTransfer.dg w) = SymplecticTransfer.dg fun i => Units.map (AutomorphicRepresentationsGL.ev v).toMonoidHom (w i) := by
      refine Units.ext ?_
      show (SymplecticTransfer.dg w).val.map (AutomorphicRepresentationsGL.ev v) = _
      rw [unitDiagonal_val, unitDiagonal_val, Matrix.diagonal_map (map_zero _)]
      rfl
    rw [e, SymplecticTransfer.diagonal_mem_integralGL_iff]
    intro i
    exact norm_one_of_v _ (hw i v)
  let τ : GL (Fin n) K := SymplecticTransfer.dg al
  have hτ : ((iKK τ)⁻¹).val = Matrix.diagonal fun i => ((W i)⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val := by
    rw [← map_inv]
    show ((SymplecticTransfer.dg al)⁻¹).val.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) = _
    rw [unitDiagonal_inv_val, Matrix.diagonal_map (map_zero _)]
    rfl
  let n0 : GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K) := (iKK τ)⁻¹ * b * (SymplecticTransfer.dg w)⁻¹ * (SymplecticTransfer.dg z)⁻¹
  have hn0e : ∀ i j, n0.val i j =
      ((W i)⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val * b.val i j * ((w j)⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val * ((z j)⁻¹ : (AutomorphicRepresentationsGL.FiniteAdeles₄ K)ˣ).val := by
    intro i j
    simp only [n0, Units.val_mul]
    rw [hτ, unitDiagonal_inv_val, unitDiagonal_inv_val, entry4]
  have hn0 : IsAdelicUpperUnitriangular n0 := by
    intro i j hij
    rw [hn0e]
    rcases hij.lt_or_eq with h | h
    · rw [hb i j h, Matrix.one_apply_ne h.ne', mul_zero, zero_mul, zero_mul]
    · subst h
      rw [Matrix.one_apply_eq, ← hy, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, hyw,
        show (W j)⁻¹ * (W j * z j * w j) * (w j)⁻¹ * (z j)⁻¹ = 1 by group, Units.val_one]
  obtain ⟨ν, hν1, hν2⟩ := clear (ConjugateIntegralAddSubgroup z) (exists_sub_algebraMap_mem_Vz z) n0 hn0 n
  refine ⟨τ * ν, SymplecticTransfer.dg z, Finset.mem_image.2 ⟨fun i => ⟨z i, hzX i⟩, Finset.mem_univ _, rfl⟩,
    (SymplecticTransfer.dg z)⁻¹ * ((iKK ν)⁻¹ * n0) * SymplecticTransfer.dg z * SymplecticTransfer.dg w * k,
    mul_mem (mul_mem (conj_mem z _ hν1 fun a c h => hν2 a c h c.2) hwK) hk, ?_⟩
  simp only [n0, map_mul]
  group

theorem exists_finite_double_coset_representatives (U : Subgroup (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))) (hU : IsOpen (U : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)))) :
    ∃ (r : ℕ) (g : Fin r → GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)), ∀ x, ∃ i γ, ∃ u ∈ U, x = iKK γ * g i * u := by
  classical
  obtain ⟨D, hD⟩ := decomp (K := K) (n := n)
  obtain ⟨H, hH⟩ := (AutomorphicRepresentationsGL.Loc.Kf_compact (K := K) (ι := Fin n)).elim_finite_subcover
    (fun h : AutomorphicRepresentationsGL.Loc.Kf K (Fin n) => h.val • (U : Set (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K))))
    (fun h => hU.smul h.val) (fun k hk => Set.mem_iUnion.2 ⟨⟨k, hk⟩, Set.mem_smul_set.2 ⟨1, U.one_mem, by simp⟩⟩)
  let T : Finset (GL (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) := (D ×ˢ H).image fun p => p.1 * p.2.val
  refine ⟨T.card, fun i => (T.equivFin.symm i).val, fun x => ?_⟩
  obtain ⟨γ, d, hd, k, hk, rfl⟩ := hD x
  obtain ⟨h, hh, hkh⟩ := Set.mem_iUnion₂.1 (hH hk)
  obtain ⟨u, hu, e⟩ := Set.mem_smul_set.1 hkh
  have hT : d * h.val ∈ T := Finset.mem_image.2 ⟨(d, h), Finset.mem_product.2 ⟨hd, hh⟩, rfl⟩
  refine ⟨T.equivFin ⟨_, hT⟩, γ, u, hu, ?_⟩
  show iKK γ * d * k = iKK γ * (T.equivFin.symm (T.equivFin ⟨d * h.val, hT⟩)).val * u
  rw [Equiv.symm_apply_apply, ← e, smul_eq_mul]
  simp only [mul_assoc]

end ArtinGaloisProofs.FiniteDoubleCosetDecomposition
