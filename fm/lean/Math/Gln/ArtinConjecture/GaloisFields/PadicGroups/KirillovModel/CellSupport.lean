import Gln.ArtinConjecture.GaloisFields.PadicGroups.KirillovModel.BasicVector
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.KirillovCellSupport
open SymplecticTransfer LocalHarmonicAnalysis.MirabolicRankinSelberg

variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem ev_E (W : x.G (m + 1) → ℂ) (g : x.G m) : LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 g.val) = W (E x m g) := by
  have e : ArtinGalois.EllipticWhittakerLocal.QL.d1 g.val = (E x m g).val := by
    refine Matrix.ext fun i j => ?_
    rw [emb_val, upperLeftEmbedMatrix_apply, ArtinGalois.EllipticWhittakerLocal.QL.d1, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> first | rfl | omega
  have d : (E x m g).val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero _
  rw [LocalCorrespondence.ev, dif_pos (by rw [e]; exact d)]
  exact congrArg W (Units.ext e)

def rel (x : LocalCorrespondence.LF) (m L : ℕ) (g h : x.G m) : Prop := ∃ v : x.G m, UniT v ∧ ∃ n ∈ PrincipalCongruenceSubgroupGL x.v (Fin m) L, h = v * g * n

def dcS (x : LocalCorrespondence.LF) (m L : ℕ) : Setoid (x.G m) where
  r := rel x m L
  iseqv := ⟨fun g => ⟨1, UniT.one, 1, one_mem _, by simp⟩,
    fun {g h} ⟨v, hv, n, hn, e⟩ => ⟨v⁻¹, hv.inv, n⁻¹, inv_mem hn, by rw [e]; group⟩,
    fun {g h k} ⟨v, hv, n, hn, e⟩ ⟨v', hv', n', hn', e'⟩ => ⟨v' * v, hv'.mul hv, n * n', mul_mem hn hn',
      by rw [e', e]; group⟩⟩

section cell
variable (D : LocalCorrespondence.Ms x) (σ : LocalCorrespondence.Irr x (m + 1)) (Λ : σ.V →ₗ[ℂ] ℂ)

theorem cell_val (hΛ : ∀ u : x.G (m + 1), u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b,
      Λ (σ.π u b) = (D.ψ (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) : ℂ) * Λ b)
    {L : ℕ} (hL : 0 < L) {u t : x.G m} (ht : t ∈ IntegralGLSubgroup x.v (Fin m)) {B : x.G (m + 1) → ℂ} (hB : B ∈ WhittakerSpaceOfFunctional σ Λ)
    (hBp : ∀ p : x.G (m + 1), p ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v → p ∈ ConjugatedCongruenceSubgroup x m u L → B p = 1)
    {v n : x.G m} (hv : UniT v) (hn : n ∈ PrincipalCongruenceSubgroupGL x.v (Fin m) L) :
    B (E x m (v * (u * t) * n) * (E x m (u * t))⁻¹) = D.ψ (supA v.val) := by
  have hw := isWhittakerSpace_PW σ D.ψ Λ hΛ
  have e : E x m (v * (u * t) * n) * (E x m (u * t))⁻¹ =
      E x m v * (E x m (u * t) * E x m n * (E x m (u * t))⁻¹) := by
    simp only [map_mul]; group
  have hmir : E x m (u * t) * E x m n * (E x m (u * t))⁻¹ ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v := by
    rw [← map_inv, ← map_mul, ← map_mul]; exact embedding_mem_mirabolic _
  have hmem : E x m (u * t) * E x m n * (E x m (u * t))⁻¹ ∈ ConjugatedCongruenceSubgroup x m u L := by
    rw [mem_conjugatedCongruenceSubgroup]
    have e2 : (E x m u)⁻¹ * (E x m (u * t) * E x m n * (E x m (u * t))⁻¹) * E x m u =
        E x m t * E x m n * (E x m t)⁻¹ := by simp only [map_mul]; group
    rw [e2]
    exact principalCongruenceSubgroupGL_conj (emb_K _ ht) (emb_principalCongruenceSubgroupGL hL hn)
  rw [e, hw B hB (E x m v) (emb_uni _ hv), emb_sup, hBp _ hmir hmem, mul_one]

theorem cell_supp {L : ℕ} (hL : 0 < L) {u t : x.G m} (ht : t ∈ IntegralGLSubgroup x.v (Fin m)) {B : x.G (m + 1) → ℂ}
    (hBp : ∀ p : x.G (m + 1), p ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v → B p ≠ 0 → ∃ w, UniT w ∧ w⁻¹ * p ∈ ConjugatedCongruenceSubgroup x m u L)
    {h : x.G m} (hne : B (E x m h * (E x m (u * t))⁻¹) ≠ 0) : rel x m L (u * t) h := by
  have hp : E x m h * (E x m (u * t))⁻¹ ∈ WhittakerFunctionals.Mirabolic₂ (m + 1) x.v := by
    rw [← map_inv, ← map_mul]; exact embedding_mem_mirabolic _
  obtain ⟨w, hw, hj⟩ := hBp _ hp hne
  rw [mem_conjugatedCongruenceSubgroup] at hj
  have hj' : (E x m u)⁻¹ * w⁻¹ * E x m (h * t⁻¹) ∈ PrincipalCongruenceSubgroupGL x.v (Fin (m + 1)) L := by
    convert hj using 1; simp only [map_mul, map_inv]; group
  have hk := blk_principalCongruenceSubgroupGL hL w⁻¹ hw.inv u (h * t⁻¹) hj'
  refine ⟨(upperLeftBlockGL w⁻¹ hw.inv)⁻¹, (upperLeftBlockGL_unitriangular _ _).inv, t⁻¹ * (u⁻¹ * upperLeftBlockGL w⁻¹ hw.inv * (h * t⁻¹)) * t, ?_, by group⟩
  have := principalCongruenceSubgroupGL_conj (inv_mem ht) hk
  rwa [inv_inv] at this

end cell
end ArtinGaloisProofs.KirillovCellSupport
