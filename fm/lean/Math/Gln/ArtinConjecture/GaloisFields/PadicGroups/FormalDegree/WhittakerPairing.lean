import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegree.FrobeniusReciprocity
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SchurOrthogonalityConstant
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.ContragredientWhittakerVector ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ} {σ σ₂ : LocalCorrespondence.Irr x n} {L : Lam x n} {ψ : AddChar x.K Circle}

theorem psi_conj (ψ : AddChar x.K Circle) (s : x.K) : conj ((ψ s : Circle) : ℂ) = ((ψ⁻¹ s : Circle) : ℂ) := by
  rw [AddChar.inv_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem conj_mem_integralMaximalCompact (hn : 1 ≤ n) {t : x.G n} {u : Uni x n} (hu : u ∈ UnipotentInterConjugate t) : t⁻¹ * (u : x.G n) * t ∈ Kg x n := by
  have hd : ∀ w : Uni x n, ‖(t⁻¹ * (w : x.G n) * t).val.det‖ = 1 := fun w => by
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul,
      Units.mul_inv, Matrix.det_one, one_mul, Matrix.det_of_isUpperTriangular w.2.1,
      Finset.prod_eq_one fun i _ => w.2.2 i, norm_one]
  refine mem_Kg_iff_mem_KO.2 ⟨⟨conj_int hn u.2 (mem_Ht.1 hu), hd u⟩, ?_⟩
  rw [show (t⁻¹ * (u : x.G n) * t)⁻¹ = t⁻¹ * ((u⁻¹ : Uni x n) : x.G n) * t by rw [Subgroup.coe_inv]; group]
  exact ⟨conj_int hn (u⁻¹).2 (mem_Ht.1 (inv_mem hu)), hd _⟩

theorem CompactInductionModel.get_a (M : CompactInductionModel σ L) (hn : 1 ≤ n) {Λ : σ.V →ₗ[ℂ] ℂ} (hW : IsWhittakerFunctional ψ σ Λ) (h0 : Λ ≠ 0) {t : x.G n}
    (hs : ∀ v g, Λ (σ.π g v) ≠ 0 → ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ M.T v (t⁻¹ * u * g) ≠ 0) :
    ∃ a : L.V, M.P Λ t a = 1 ∧ (∀ k ∈ Kg x n, conj (M.P Λ t (L.ρ k a)) = M.P Λ t (L.ρ k⁻¹ a)) ∧ Eig ψ L t a := by
  have hP : M.P Λ t ≠ 0 := fun h => h0 (LinearMap.ext fun v =>
    M.lam_van hW hs v fun u _ => by rw [h]; rfl)
  obtain ⟨l, hl⟩ := M.lvl 0
  haveI := L.nontriv
  obtain ⟨a, h1, h2, h3⟩ := inv_form (finiteQuotientRepresentation L l fun g hg => (hl g hg).2) _ hP
  refine ⟨a, h1, fun k hk => h2 (QuotientGroup.mk (⟨k, hk⟩ : Kg x n)), fun u hu => ?_⟩
  refine h3 (QuotientGroup.mk (⟨_, conj_mem_integralMaximalCompact hn hu⟩ : Kg x n)) (superdiagonalCharacter ψ (u : x.G n)) ?_ fun v => ?_
  · rw [unipotentChar_eq_apply_superdiagonal, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  · show M.P Λ t (L.ρ (t⁻¹ * (u : x.G n) * t) v) = _
    simp only [CompactInductionModel.P, LinearMap.comp_apply]
    rw [← M.iota_rho (mem_Ht.1 hu), ← Module.End.mul_apply, ← map_mul,
      show t * (t⁻¹ * (u : x.G n) * t) = u * t by group, map_mul, Module.End.mul_apply, hW _ u.2.1 u.2.2]
    rfl

structure DualInducedModel (σ₂ : LocalCorrespondence.Irr x n) (L : Lam x n) where
  T : σ₂.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V)
  inj : Function.Injective T
  rng : Set.range T = cIndDSet L
  tr : ∀ g b h, T (σ₂.π g b) h = T b (h * g)

variable (N : DualInducedModel σ₂ L) {t : x.G n} {a : L.V}

theorem DualInducedModel.mem (v : σ₂.V) : N.T v ∈ cIndDSet L := N.rng ▸ Set.mem_range_self v

def DualInducedModel.lam (ψ : AddChar x.K Circle) (t : x.G n) (a : L.V) : σ₂.V →ₗ[ℂ] ℂ where
  toFun b := ContragredientCosetSum ψ L t a (N.T b)
  map_add' b c := by rw [map_add, contragredientCosetSum_add (N.mem b) (N.mem c)]
  map_smul' r b := by rw [map_smul, Ls_map_smul r (N.mem b)]; rfl

theorem DualInducedModel.isWhittakerFunctional_of_eigenvector (ha : Eig ψ L t a) : IsWhittakerFunctional ψ⁻¹ σ₂ (N.lam ψ t a) := fun u h1 h2 b =>
  Ls_unipotent_translate ha (N.mem b) (⟨u, h1, h2⟩ : Uni x n) fun g => N.tr u b g

theorem DualInducedModel.lam_van (ψ : AddChar x.K Circle) {v : σ₂.V} (h : ∀ u : x.G n, IsUpperUnitriangularLocal u → N.T v (t⁻¹ * u) a = 0) :
    N.lam ψ t a v = 0 := by
  show ContragredientCosetSum ψ L t a (N.T v) = 0
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  simp [ContragredientSummand, h _ q.out.2]

theorem Ls_F2_eq_apply (ha : Eig ψ L t a) (P : Module.Dual ℂ L.V) : ContragredientCosetSum ψ L t a (F2 L t P) = P a := by
  unfold ContragredientCosetSum
  rw [finsum_eq_single _ (Quotient.mk (QuotientGroup.rightRel (UnipotentInterConjugate t)) 1)]
  · rw [Fs_out ha (F2_mem L t P)]
    have h1 : (1 : x.G n) ∈ CenterMulIntegralPoints x n := one_mem (ZKs x n)
    simp [ContragredientSummand, F2, unipotentChar_eq_apply_superdiagonal, sd_one, h1, L.one]
  · intro q hq
    by_contra h0
    have h2 : F2 L t P (t⁻¹ * (q.out : x.G n)) ≠ 0 := fun h => h0 (by simp [ContragredientSummand, h])
    have h3 : q.out ∈ UnipotentInterConjugate t := mem_Ht.2 (F2_ne L t P h2)
    refine hq ?_
    rw [← Quotient.out_eq q]
    exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using h3))

def DualInducedModel.vec (t : x.G n) (P : Module.Dual ℂ L.V) : σ₂.V := Function.invFun N.T (F2 L t P)

theorem DualInducedModel.T_vec (t : x.G n) (P : Module.Dual ℂ L.V) : N.T (N.vec t P) = F2 L t P :=
  Function.invFun_eq (show F2 L t P ∈ Set.range N.T from N.rng ▸ F2_mem L t P)

theorem mem_integralMaximalCompact_of_row_eq_one {n : ℕ} {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) (l : Fin n)
    (hr : ∀ j, k.val l j = (1 : Matrix (Fin n) (Fin n) x.K) l j) : k ∈ Kg x n := by
  obtain ⟨z, k₀, hk₀, rfl⟩ := hk
  have hr' : ∀ j, ((RamanujanSelberg.blockScalarDiagonal n z * k₀)⁻¹).val l j = (1 : Matrix (Fin n) (Fin n) x.K) l j := fun j => by
    have h := Matrix.ext_iff.2 (Units.mul_inv (RamanujanSelberg.blockScalarDiagonal n z * k₀)) l j
    rw [Matrix.mul_apply, Finset.sum_eq_single l (fun i _ hi => by rw [hr, Matrix.one_apply_ne (Ne.symm hi), zero_mul])
      (fun hi => absurd (Finset.mem_univ l) hi), hr, Matrix.one_apply_eq, one_mul] at h
    exact h
  have a1 : (z : x.K) * k₀.val l l = 1 := by
    simpa [Units.val_mul, scalarMatrix_val_eq_smul] using hr l
  have a2 : ((z⁻¹ : x.Kˣ) : x.K) * (k₀⁻¹).val l l = 1 := by
    have e : (RamanujanSelberg.blockScalarDiagonal n z * k₀)⁻¹ = RamanujanSelberg.blockScalarDiagonal n z⁻¹ * k₀⁻¹ := by
      rw [inv_eq_iff_mul_eq_one, mul_assoc, ← mul_assoc k₀, ← scalarMatrix_mul_eq_mul z⁻¹ k₀, mul_assoc, mul_inv_cancel, mul_one,
        ← scalarMatrix_map_mul, mul_inv_cancel, scalarMatrix_map_one]
    have := hr' l
    rw [e] at this
    simpa [Units.val_mul, scalarMatrix_val_eq_smul] using this
  have b1 : 1 ≤ ‖(z : x.K)‖ := by
    have h := congrArg (fun r => ‖r‖) a1
    simp only [norm_mul, norm_one] at h
    nlinarith [hk₀.1.1 l l, norm_nonneg (z : x.K)]
  have b2 : 1 ≤ ‖(z : x.K)‖⁻¹ := by
    have h := congrArg (fun r => ‖r‖) a2
    simp only [norm_mul, norm_one, Units.val_inv_eq_inv_val, norm_inv] at h
    nlinarith [hk₀.2.1 l l, inv_nonneg.2 (norm_nonneg (z : x.K))]
  have hz : ‖(z : x.K)‖ = 1 := le_antisymm ((one_le_inv₀ (by linarith)).1 b2) b1
  have hd : ∀ w : x.Kˣ, ‖(w : x.K)‖ = 1 → IsIntegralUnitDet (RamanujanSelberg.blockScalarDiagonal n w : x.G n).val := fun w hw => by
    refine ⟨fun i j => ?_, ?_⟩
    · rw [scalarMatrix_val_eq_smul, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp [hw]
    · rw [scalarMatrix_val_eq_smul, Matrix.det_smul, Matrix.det_one, mul_one, norm_pow, hw, one_pow]
  refine mul_mem ?_ (mem_Kg_iff_mem_KO.2 hk₀)
  refine mem_Kg_iff_mem_KO.2 ⟨hd z hz, ?_⟩
  rw [inv_eq_of_mul_eq_one_right (show (RamanujanSelberg.blockScalarDiagonal n z : x.G n) * RamanujanSelberg.blockScalarDiagonal n z⁻¹ = 1 by
    rw [← scalarMatrix_map_mul, mul_inv_cancel, scalarMatrix_map_one])]
  exact hd _ (by rw [Units.val_inv_eq_inv_val, norm_inv, hz, inv_one])

theorem pointwise (M : CompactInductionModel σ L) {Λ : σ.V →ₗ[ℂ] ℂ} (hW : IsWhittakerFunctional ψ σ Λ)
    (hs : ∀ v g, Λ (σ.π g v) ≠ 0 → ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ M.T v (t⁻¹ * u * g) ≠ 0) (ha : Eig ψ L t a)
    (hc : ∀ k ∈ Kg x n, conj (M.P Λ t (L.ρ k a)) = M.P Λ t (L.ρ k⁻¹ a)) (l : Fin n) (hl : ∀ i : Fin n, i ≤ l)
    {d : Fin n → x.Kˣ} (ht : t.val = Matrix.diagonal fun i => (d i : x.K)) (g : x.G n)
    (hg : ∀ j, g.val l j = (1 : Matrix (Fin n) (Fin n) x.K) l j) :
    N.lam ψ t a (σ₂.π g (N.vec t (M.P Λ t))) = conj (Λ (σ.π g (σ.π t (M.iota a)))) := by
  by_cases hu : ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ t⁻¹ * u * g * t ∈ CenterMulIntegralPoints x n
  · obtain ⟨u, hu, hk⟩ := hu
    obtain ⟨k, hk'⟩ : ∃ k, k = t⁻¹ * u * g * t := ⟨_, rfl⟩
    rw [← hk'] at hk
    have hkK : k ∈ Kg x n := by
      refine mem_integralMaximalCompact_of_row_eq_one hk l fun j => ?_
      have e : t.val * k.val = (u * g * t).val := by rw [← Units.val_mul, hk']; congr 1; group
      have h := Matrix.ext_iff.2 e l j
      rw [ht, Matrix.diagonal_mul, Units.val_mul, Units.val_mul, ht, Matrix.mul_diagonal, Matrix.mul_apply,
        Finset.sum_eq_single l (fun i _ hi => by rw [hu.1 (lt_of_le_of_ne (hl i) hi), zero_mul])
        (fun hi => absurd (Finset.mem_univ l) hi), hu.2, one_mul, hg] at h
      rw [Matrix.one_apply] at h ⊢
      split_ifs with hj
      · subst hj; simpa using h
      · simpa [hj] using h
    have hu' : IsUpperUnitriangularLocal u⁻¹ := inv_mem (s := Uni x n) hu
    have e1 : σ.π g (σ.π t (M.iota a)) = σ.π u⁻¹ (σ.π t (M.iota (L.ρ k a))) := by
      rw [← M.iota_rho hk]
      simp only [← Module.End.mul_apply, ← map_mul]
      congr 2
      rw [hk']; group
    have e2 : σ₂.π g (N.vec t (M.P Λ t)) = σ₂.π u⁻¹ (N.vec t ((M.P Λ t).comp (L.ρ k⁻¹))) := by
      refine N.inj (funext fun h => ?_)
      rw [N.tr, N.tr, N.T_vec, N.T_vec]
      have e3 : h * g * t = h * u⁻¹ * t * k := by rw [hk']; group
      unfold F2
      by_cases hh : h * u⁻¹ * t ∈ CenterMulIntegralPoints x n
      · rw [e3, if_pos (centreCompact_mul_mem hh hk), if_pos hh, _root_.mul_inv_rev, L.mul _ (centreCompact_inv_mem hk) _ (centreCompact_inv_mem hh),
          LinearMap.comp_assoc]
      · rw [e3, if_neg (fun h2 => hh (by simpa [mul_assoc] using centreCompact_mul_mem h2 (centreCompact_inv_mem hk))), if_neg hh]
    rw [e1, e2, N.isWhittakerFunctional_of_eigenvector ha _ hu'.1 hu'.2, hW _ hu'.1 hu'.2, map_mul, psi_conj]
    refine congrArg _ ?_
    show ContragredientCosetSum ψ L t a (N.T _) = conj (M.P Λ t (L.ρ k a))
    rw [N.T_vec, Ls_F2_eq_apply ha, hc k hkK]
    rfl
  · have h1 : Λ (σ.π g (σ.π t (M.iota a))) = 0 := by
      by_contra h0
      obtain ⟨u, hu', h2⟩ := hs _ _ h0
      rw [M.tr, M.T_iota] at h2
      exact hu ⟨u, hu', mem_ZK_of_Fa_ne_zero h2⟩
    rw [h1, map_zero]
    refine N.lam_van ψ fun u hu' => ?_
    rw [N.tr, N.T_vec]
    have : F2 L t (M.P Λ t) (t⁻¹ * u * g) = 0 := by
      by_contra h0
      exact hu ⟨u, hu', F2_ne L t _ h0⟩
    rw [this, LinearMap.zero_apply]

theorem pair_vec (M : CompactInductionModel σ L) (P : Module.Dual ℂ L.V) (B : σ.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ)
    (hB : ∀ (v : σ.V) (b : σ₂.V) (C : Finset (x.G n)), (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c) →
      (∀ g, M.T v g ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, g = k * c) → B v b = ∑ c ∈ C, N.T b c (M.T v c)) (t : x.G n) :
    (∀ a b, B (σ.π t (M.iota a)) b = N.T b t⁻¹ a) ∧ ∀ v, B v (N.vec t P) = P (M.T v t⁻¹) := by
  constructor
  · intro a b
    rw [hB _ _ {t⁻¹} (by simp) fun g hg => ⟨t⁻¹, Finset.mem_singleton_self _, g * t, ?_, by group⟩,
      Finset.sum_singleton, M.tr, M.T_iota, inv_mul_cancel, cosetVector_apply_one]
    rw [M.tr, M.T_iota] at hg
    exact mem_ZK_of_Fa_ne_zero hg
  · intro v
    obtain ⟨C, hC⟩ := (M.mem v).2.1
    let C' := (C.image (Quotient.mk (QuotientGroup.rightRel (ZKs x n)))).image Quotient.out
    have hsep : ∀ c ∈ C', ∀ c' ∈ C', c ≠ c' → ∀ k ∈ CenterMulIntegralPoints x n, c' ≠ k * c := by
      intro c hc c' hc' hne k hk he
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hc
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 hc'
      refine hne (congrArg Quotient.out ?_)
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by rw [he, mul_inv_cancel_right]; exact hk))
    have hcov : ∀ g, M.T v g ≠ 0 → ∃ c ∈ C', ∃ k ∈ CenterMulIntegralPoints x n, g = k * c := by
      intro g hg
      obtain ⟨c, hc, k, hk, rfl⟩ := hC g hg
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hc),
        k * (c * (Quotient.mk (QuotientGroup.rightRel (ZKs x n)) c).out⁻¹), centreCompact_mul_mem hk
          (QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel (ZKs x n)) c)), by group⟩
    rw [hB v _ C' hsep hcov, N.T_vec]
    by_cases h : ∃ c ∈ C', c * t ∈ CenterMulIntegralPoints x n
    · obtain ⟨c, hc, hct⟩ := h
      rw [Finset.sum_eq_single c (fun c' hc' hne => ?_) (fun h => absurd hc h)]
      · rw [F2, if_pos hct, LinearMap.comp_apply, ← (M.mem v).1 _ (centreCompact_inv_mem hct)]
        congr 2; group
      · rw [F2, if_neg fun h' => hsep c hc c' hc' (Ne.symm hne) (c' * t * (c * t)⁻¹) (centreCompact_mul_mem h' (centreCompact_inv_mem hct))
          (by group), LinearMap.zero_apply]
    · push Not at h
      rw [Finset.sum_eq_zero fun c hc => by rw [F2, if_neg (h c hc), LinearMap.zero_apply]]
      by_contra h0
      obtain ⟨c, hc, k, hk, he⟩ := hcov t⁻¹ fun h1 => h0 (by rw [h1, map_zero])
      refine h c hc ?_
      rw [show c * t = k⁻¹ by rw [show c = k⁻¹ * (k * c) by group, ← he]; group]
      exact centreCompact_inv_mem hk

end ArtinGaloisProofs.SchurOrthogonalityConstant
