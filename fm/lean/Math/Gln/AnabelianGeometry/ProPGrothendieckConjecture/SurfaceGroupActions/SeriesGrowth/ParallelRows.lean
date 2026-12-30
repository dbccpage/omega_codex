import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonzeroRowStatements

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Matrix

theorem det_size {S ι : Type} [CommRing S] [Fintype ι] [DecidableEq ι] [Nonempty ι] (Q : ℝ → S → Prop)
    (hQ : ∀ M F M' F', 0 ≤ M → 0 ≤ M' → Q M F → Q M' F' → Q (M * M') (F * F') ∧ Q (max M M') (F - F'))
    (M : ι → ℝ) (hM : ∀ a, 0 ≤ M a) (A : Matrix ι ι S) (hA : ∀ a j, Q (M a) (A a j)) :
    Q (∏ a, M a) A.det := by
  have hsub : ∀ M F F', 0 ≤ M → Q M F → Q M F' → Q M (F - F') := fun M F F' h0 h1 h2 => by
    simpa using (hQ M F M F' h0 h0 h1 h2).2
  have hneg : ∀ M F, 0 ≤ M → Q M F → Q M (-F) := fun M F h0 h1 => by
    simpa using hsub M _ _ h0 (hsub M _ _ h0 h1 h1) h1
  have hadd : ∀ M F F', 0 ≤ M → Q M F → Q M F' → Q M (F + F') := fun M F F' h0 h1 h2 => by
    simpa using hsub M _ _ h0 h1 (hneg M _ h0 h2)
  have hprod : ∀ (m : ι → ℝ) (f : ι → S), (∀ a, 0 ≤ m a) → (∀ a, Q (m a) (f a)) →
      ∀ s : Finset ι, s.Nonempty → Q (∏ a ∈ s, m a) (∏ a ∈ s, f a) := by
    intro m f h0 h1 s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => simpa using h1 a
    | cons a s ha hs ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      exact (hQ _ _ _ _ (h0 a) (Finset.prod_nonneg fun b _ => h0 b) (h1 a) ih).1
  have h0 : 0 ≤ ∏ a, M a := Finset.prod_nonneg fun b _ => hM b
  rw [Matrix.det_apply]
  refine Finset.sum_induction_nonempty _ (Q (∏ a, M a)) (fun a b => hadd _ a b h0) Finset.univ_nonempty ?_
  intro σ _
  have h1 : Q (∏ a, M a) (∏ i, A (σ i) i) := by
    rw [← Equiv.prod_comp σ M]
    exact hprod _ _ (fun a => hM _) (fun a => hA _ _) _ Finset.univ_nonempty
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact h1
  · rw [h, Units.neg_smul, one_smul]; exact hneg _ _ h0 h1

theorem det_X_pow_dvd {C ι : Type} [Field C] [Fintype ι] [DecidableEq ι] (A : Matrix ι ι C⟦X⟧)
    (U : Submodule C (ι → C)) (hU : ∀ v ∈ U, ∀ a, ∑ j, coeff 0 (A a j) * v j = 0) :
    X ^ Module.finrank C U ∣ A.det := by
  obtain ⟨W, hW⟩ := U.exists_isCompl
  let b0 := ((Module.finBasis C U).prod (Module.finBasis C W)).map (Submodule.prodEquivOfIsCompl U W hW)
  let e := b0.indexEquiv (Pi.basisFun C ι)
  let b := b0.reindex e
  let P : Matrix ι ι C := (Pi.basisFun C ι).toMatrix b
  have hP : IsUnit P.det := by
    have := (Pi.basisFun C ι).invertibleToMatrix b
    exact Matrix.isUnit_det_of_invertible P
  let w : ι → C⟦X⟧ := fun j => Sum.elim (fun _ => X) (fun _ => 1) (e.symm j)
  have hd : ∀ a j, w j ∣ (A * P.map PowerSeries.C) a j := by
    intro a j
    obtain ⟨k, rfl⟩ := e.surjective j
    rcases k with k | k
    · simp only [w, Equiv.symm_apply_apply, Sum.elim_inl]
      rw [X_dvd_iff, Matrix.mul_apply, map_sum]
      have hm : b0 (Sum.inl k) ∈ U := by simp [b0]
      have := hU _ hm a
      simpa [P, b, Module.Basis.toMatrix_apply] using this
    · simp [w]
  choose B hB using hd
  have h1 : A * P.map PowerSeries.C = Matrix.of B * Matrix.diagonal w := by
    ext1 a j
    rw [hB, Matrix.mul_diagonal, mul_comm]; rfl
  have h2 : ∏ j, w j = X ^ Module.finrank C U := by
    rw [← Equiv.prod_comp e w]
    simp [w, Fintype.prod_sum_type]
  have h3 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, h2] at h3
  have h4 : IsUnit (P.map PowerSeries.C).det := by
    have := hP.map (PowerSeries.C : C →+* C⟦X⟧)
    rwa [RingHom.map_det] at this
  rw [← h4.dvd_mul_right, h3]
  exact Dvd.intro_left _ rfl

def symplecticPairingDual (R : Type) [CommRing R] (h : ℕ) : (Ix h → R) →ₗ[R] (Ix h → R) where
  toFun v := Sum.elim (fun i => v (.inr i)) (fun i => -v (.inl i))
  map_add' u v := by ext (i | i) <;> simp [add_comm]
  map_smul' c v := by ext (i | i) <;> simp

theorem symplectic_eq_dotProduct_pairingDual {R : Type} [CommRing R] {h : ℕ} (u v : Ix h → R) : sy u v = u ⬝ᵥ symplecticPairingDual R h v := by
  simp [sy, symplecticPairingDual, dotProduct, Fintype.sum_sum_type, sub_eq_add_neg, Finset.sum_add_distrib]

theorem symplecticPairingDual_injective {R : Type} [CommRing R] {h : ℕ} : Function.Injective (symplecticPairingDual R h) := by
  intro u v huv
  ext (i | i)
  · simpa [symplecticPairingDual] using congrFun huv (.inr i)
  · simpa [symplecticPairingDual] using congrFun huv (.inl i)

theorem symplectic_self_eq_zero {R : Type} [CommRing R] {h : ℕ} (u : Ix h → R) : sy u u = 0 := by
  simp [sy, mul_comm]

theorem X_pow_dvd_det_of_rows_orthogonal {C : Type} [Field C] {h : ℕ} (A : Matrix (Ix h) (Ix h) C⟦X⟧) (a₀ : Ix h)
    (U : Submodule C (Ix h → C)) (hU : ∀ v ∈ U, ∀ a, a ≠ a₀ → sy (fun j => coeff 0 (A a j)) v = 0) :
    X ^ (Module.finrank C U - 1) ∣ A.det := by
  let φ : U →ₗ[C] C := (dotProductBilin C C (fun j => coeff 0 (A a₀ j))) ∘ₗ symplecticPairingDual C h ∘ₗ U.subtype
  let ι : LinearMap.ker φ →ₗ[C] (Ix h → C) := symplecticPairingDual C h ∘ₗ U.subtype ∘ₗ (LinearMap.ker φ).subtype
  have hι : Function.Injective ι := symplecticPairingDual_injective.comp (U.injective_subtype.comp (LinearMap.ker φ).injective_subtype)
  have h1 := LinearMap.finrank_range_of_inj hι
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : Module.finrank C (LinearMap.range φ) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range φ)
  refine (pow_dvd_pow _ (by omega)).trans (det_X_pow_dvd A (LinearMap.range ι) ?_)
  rintro _ ⟨⟨v, hv⟩, rfl⟩ a
  by_cases ha : a = a₀
  · subst ha
    exact hv
  · have := hU v v.2 a ha
    rw [symplectic_eq_dotProduct_pairingDual] at this
    exact this

theorem det_rel {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι] {m : ℕ} (σ : ι ≃ Fin m)
    (u : Fin m → ι → R) (hu : (Matrix.of fun a => u (σ a)).det = 0) :
    ∃ c : Fin m → R, c ≠ 0 ∧ ∑ a, c a • u a = 0 := by
  obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hu
  refine ⟨fun a => v (σ.symm a), fun h0 => hv ?_, ?_⟩
  · ext a; simpa using congrFun h0 (σ a)
  · rw [← Equiv.sum_comp σ]
    ext j
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun h j

theorem det_par {R ι : Type} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι] {r : ℕ} (σ : ι ≃ Fin (r + 1 + 1))
    (W : Fin (r + 1) → ι → R) (hW : LinearIndependent R W) (z w f : ι → R) (hz : ∀ a, W a ⬝ᵥ z = 0) (hf : f ⬝ᵥ z = 0)
    (hw : w ⬝ᵥ z ≠ 0)
    (hd : ∀ l : Fin r, (Matrix.of fun a => (Fin.cons w (Function.update W l.succ f) : Fin (r + 1 + 1) → ι → R) (σ a)).det = 0) :
    ∃ x y : R, x ≠ 0 ∧ x • f + y • W 0 = 0 := by
  have hI := Fintype.linearIndependent_iff.1 hW
  have hz0 : z ≠ 0 := fun h => hw (by simp [h])
  obtain ⟨c, hc0, hc⟩ := det_rel σ (Fin.cons f W) (by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨z, hz0, ?_⟩
    ext a
    show (Fin.cons f W : Fin (r + 1 + 1) → ι → R) (σ a) ⬝ᵥ z = 0
    induction σ a using Fin.cases with
    | zero => exact hf
    | succ b => exact hz b)
  rw [Fin.sum_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  have hx : c 0 ≠ 0 := by
    intro h
    rw [h, zero_smul, zero_add] at hc
    refine hc0 (funext fun a => ?_)
    induction a using Fin.cases with
    | zero => exact h
    | succ b => exact hI _ hc b
  have hl : ∀ l : Fin r, c l.succ.succ = 0 := by
    intro l
    obtain ⟨e, he0, he⟩ := det_rel σ _ (hd l)
    rw [Fin.sum_univ_succ] at he
    simp only [Fin.cons_zero, Fin.cons_succ] at he
    have hup : ∀ a, Function.update W l.succ f a ⬝ᵥ z = 0 := by
      intro a
      by_cases ha : a = l.succ
      · subst ha; simpa using hf
      · rw [Function.update_of_ne ha]; exact hz a
    have e0 : e 0 = 0 := by
      have := congrArg (· ⬝ᵥ z) he
      simp only [add_dotProduct, smul_dotProduct, sum_dotProduct, hup, mul_zero, Finset.sum_const_zero,
        add_zero, zero_dotProduct, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hw
    rw [e0, zero_smul, zero_add] at he
    have he' : e l.succ.succ • f + ∑ a, Function.update (fun a : Fin (r + 1) => e a.succ) l.succ 0 a • W a = 0 := by
      rw [← he, ← Finset.add_sum_erase _ _ (Finset.mem_univ l.succ), ← Finset.add_sum_erase _ _ (Finset.mem_univ l.succ)]
      simp only [Function.update_self, zero_smul, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase ha), Function.update_of_ne (Finset.ne_of_mem_erase ha)]
    have el : e l.succ.succ ≠ 0 := by
      intro h
      rw [h, zero_smul, zero_add] at he'
      refine he0 (funext fun a => ?_)
      induction a using Fin.cases with
      | zero => exact e0
      | succ b =>
        by_cases hb : b = l.succ
        · subst hb; exact h
        · have := hI _ he' b
          rwa [Function.update_of_ne hb] at this
    have := hI (fun a => e l.succ.succ * c a.succ - c 0 * Function.update (fun a : Fin (r + 1) => e a.succ) l.succ 0 a) (by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [eq_neg_of_add_eq_zero_right hc, eq_neg_of_add_eq_zero_right he', smul_neg, smul_neg, smul_comm, sub_self]) l.succ
    simpa [el] using this
  refine ⟨c 0, c (Fin.succ 0), hx, ?_⟩
  rw [Fin.sum_univ_succ] at hc
  simpa [hl] using hc

end ProPGrothendieck.SeriesGrowthTranscendence
