import Gln.ArtinConjecture.GaloisFields.Families.UnobstructedPoints.MinimalComplexAtPoint
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnobstructedNeighbours
open ArtinGalois.Fam ArtinGaloisProofs.f7_74
open DworkFamily.St (AbsGaloisRat)

theorem descend {R K M ι : Type} [CommRing R] [Field K] [AddCommGroup M] [Module R M] (ρ : R →+* K)
    (T : M →ₗ[R] (ι → R)) (v : ι → R)
    (hv : (fun j => ρ (v j)) ∈ Submodule.span K (Set.range fun m => fun j => ρ (T m j))) :
    ∃ (b : R) (m : M), ρ b ≠ 0 ∧ ∀ j, ρ (T m j) = ρ b * ρ (v j) := by
  set k0 : Subfield K := Subfield.closure (ρ.range : Set K) with hk0
  have hmem : ∀ s : R, ρ s ∈ k0 := fun s => Subfield.subset_closure ⟨s, rfl⟩
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k0 K)
    (LinearMap.ker_eq_bot.2 (algebraMap k0 K).injective)
  have hp' : ∀ q : k0, p (q : K) = q := fun q => LinearMap.congr_fun hp q
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv
  have hl' : ∀ j, ∑ m ∈ l.support, ((p (l m) : k0) : K) * ρ (T m j) = ρ (v j) := by
    intro j
    have h1 : ∑ m ∈ l.support, l m * ρ (T m j) = ρ (v j) := by
      simpa [Finsupp.sum] using congrFun hl j
    have h2 := congrArg (fun z : K => ((p z : k0) : K)) h1
    simp only [map_sum, hp' ⟨_, hmem (v j)⟩] at h2
    rw [← h2, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show l m * ρ (T m j) = (⟨_, hmem (T m j)⟩ : k0) • l m from mul_comm _ _, map_smul]
    exact mul_comm _ _
  have hfr : ∀ q : k0, ∃ a b : R, ρ b ≠ 0 ∧ ρ a = ρ b * (q : K) := by
    rintro ⟨q, hq⟩
    obtain ⟨x, hx, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hq
    rw [Subring.closure_eq] at hx hz
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hz
    by_cases hb : ρ b = 0
    · exact ⟨0, 1, by simp, by simp [hb]⟩
    · exact ⟨a, b, hb, by field_simp⟩
  choose A Bd hBd hA using hfr
  refine ⟨∏ m ∈ l.support, Bd (p (l m)), ∑ m ∈ l.support, ((∏ m' ∈ l.support.erase m, Bd (p (l m'))) * A (p (l m))) • m,
    by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun m _ => hBd _, fun j => ?_⟩
  rw [map_sum, Finset.sum_apply, map_sum, ← hl' j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, hA,
    ← Finset.mul_prod_erase l.support (fun m' => Bd (p (l m'))) hm, map_mul]
  ring

variable {B : Base} {D : Datum B} {c : Coef B} {L : Type} [Field L] {H : Type} {R : Type} [CommRing R]

namespace Chart
variable {C : Cx D c H} {y : bT D c →+* L} {σ : bS D c →+* R} {yb : R →+* L} {r : ℕ → ℕ}
  {e : List (bT D c × R)} {Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} {rD : ℕ → ℕ}
  {dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R} {f : ∀ i, Matrix (Fin (r i)) (Fin (rD i)) R}
  {g : ∀ i, Matrix (Fin (rD i)) (Fin (r i)) R}
variable (K : Chart C y σ yb r e Ep rD dD f g)
include K

theorem P_mulVec {i j : ℕ} (X : Matrix (Fin (r i)) (Fin (r j)) R) (x : Fin (r j) → L) :
    K.P X *ᵥ (x ∘ finCongr (K.hrk j)) = (X.map yb *ᵥ x) ∘ finCongr (K.hrk i) := by
  rw [P, Phi, Matrix.submatrix_mulVec_equiv]
  congr 2

theorem comp_finCongr_mem_genEigen_of_mem_overBase {i : ℕ} {w : Fin (r i) → L} (hw : w ∈ C.GeneralizedEigenCycles σ r y yb i) :
    w ∘ finCongr (K.hrk i) ∈ C.GeneralizedEigenvectorsAtPoint y i := by
  refine ⟨?_, fun t => ?_⟩
  · show (matrixFamilyAtPoint y fun n => C.d n i) *ᵥ _ = 0
    have h0 : (C.baseChangedDifferential σ r i).map yb *ᵥ w = 0 := hw.1
    rw [← K.P_d, K.P_mulVec, h0]
    rfl
  obtain ⟨k, hk⟩ := hw.2 t
  refine ⟨k, ?_⟩
  have hpow : ∀ (k : ℕ) (x : Fin (r i) → L),
      (tY C y t i - y t • (1 : DegreeSquareMatrix C y i)) ^ k *ᵥ (x ∘ finCongr (K.hrk i)) =
        (((C.tR σ r t i).map yb - y t • 1) ^ k *ᵥ x) ∘ finCongr (K.hrk i) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ, ← mulVec_mulVec, ← mulVec_mulVec]
      have h1 : (tY C y t i - y t • (1 : DegreeSquareMatrix C y i)) *ᵥ (x ∘ finCongr (K.hrk i)) =
          (((C.tR σ r t i).map yb - y t • 1) *ᵥ x) ∘ finCongr (K.hrk i) := by
        rw [sub_mulVec, smul_mulVec, one_mulVec, show tY C y t i = K.P (C.tR σ r t i) from (K.toPoint_specializedMatrix_eq_matrixAtPoint _).symm,
          K.P_mulVec, sub_mulVec, smul_mulVec, one_mulVec]
        rfl
      rw [h1, ih]
  show (tY C y t i - y t • (1 : DegreeSquareMatrix C y i)) ^ k *ᵥ _ ∈ C.Bc y i
  rw [hpow]
  generalize ((C.tR σ r t i).map yb - y t • 1) ^ k *ᵥ w = u at hk
  cases i with
  | zero =>
    obtain rfl : u = 0 := hk
    exact Submodule.zero_mem _
  | succ j =>
    obtain ⟨z, rfl⟩ := hk
    refine ⟨z ∘ finCongr (K.hrk j), ?_⟩
    rw [Matrix.mulVecLin_apply, ← K.P_d, K.P_mulVec]
    rfl

theorem F_ge (hd : ∀ j, (dD j).map yb = 0)
    (hlast : ∀ i, ∀ x ∈ C.BaseChangeCycles₂ σ r yb i, (Ep i).map yb *ᵥ x ∈ C.GeneralizedEigenCycles σ r y yb i) (i : ℕ) (v : Fin (rD i) → L) :
    K.F i *ᵥ v ∈ C.GeneralizedEigenvectorsAtPoint y i := by
  have hF : K.F i *ᵥ v = ((f i).map yb *ᵥ v) ∘ finCongr (K.hrk i) := rfl
  have hz : K.F i *ᵥ v ∈ C.CyclesAtPoint y i := K.FZ (by rw [hd i, zero_mulVec])
  have hx : (f i).map yb *ᵥ v ∈ C.BaseChangeCycles₂ σ r yb i := by
    show (C.baseChangedDifferential σ r i).map yb *ᵥ _ = 0
    rw [mulVec_mulVec, ← Matrix.map_mul, K.hfd, Matrix.map_mul, hd i, Matrix.mul_zero, zero_mulVec]
  have h := K.comp_finCongr_mem_genEigen_of_mem_overBase (hlast i _ hx)
  rw [← K.P_mulVec, ← hF] at h
  refine ge_eqv K.hR h ?_
  have := (K.incl_proj_equiv_idempotent hz).symm
  rwa [K.proj_incl_eq_self (fun j _ => hd j) (by rw [hd i, zero_mulVec])] at this

theorem low (hd : ∀ j, (dD j).map yb = 0)
    (hlast : ∀ i, ∀ x ∈ C.BaseChangeCycles₂ σ r yb i, (Ep i).map yb *ᵥ x ∈ C.GeneralizedEigenCycles σ r y yb i) {i : ℕ} (hocc : ¬ C.OccursInDegree i y) :
    rD i = 0 := by
  by_contra hne
  let v : Fin (rD i) → L := fun _ => 1
  refine hocc ⟨K.F i *ᵥ v, K.F_ge hd hlast i v, fun hb => ?_⟩
  have := K.proj_boundary_eq_zero (fun j _ => hd j) hb
  rw [K.proj_incl_eq_self (fun j _ => hd j) (by rw [hd i, zero_mulVec])] at this
  exact one_ne_zero (congrFun this ⟨0, Nat.pos_of_ne_zero hne⟩)

theorem element (hd : ∀ j, (dD j).map yb = 0)
    (hlast : ∀ i, ∀ x ∈ C.BaseChangeCycles₂ σ r yb i, (Ep i).map yb *ᵥ x ∈ C.GeneralizedEigenCycles σ r y yb i) {β : ℕ} (hU : C.IsUnobstructed₂ β y) :
    ∃ (b : R) (a : FreeAlgebra R (H ⊕ {g : AbsGaloisRat // GalK D g})), yb b ≠ 0 ∧
      (g β * FreeAlgebra.lift R (generatorMatricesOverBase C σ r β) a * f β).map yb = yb b • 1 ∧
      (g (β + 1) * FreeAlgebra.lift R (generatorMatricesOverBase C σ r (β + 1)) a * f (β + 1)).map yb = 0 := by
  obtain ⟨⟨-, hocc, hspan⟩, -, P0, hP1, hP2⟩ := hU
  have hB : ∀ i j, j + 1 = i → (dD j).map yb = 0 := fun i j _ => hd j
  have hvz : ∀ i (v : Fin (rD i) → L), (dD i).map yb *ᵥ v = 0 := fun i v => by rw [hd i, zero_mulVec]
  let Z := fun i (Q : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g})) => K.Tr i (FreeAlgebra.lift L (gen C y i) Q)
  have Zmul : ∀ i Q Q', Z i (Q * Q') = Z i Q * Z i Q' := fun i Q Q' => by
    simp only [Z, map_mul]
    exact K.Tr_mul (hB i) (hd i) (K.good_lift Q) (K.good_lift Q')
  have Zadd : ∀ i Q Q', Z i (Q + Q') = Z i Q + Z i Q' := fun i Q Q' => by
    simp only [Z, map_add, Tr, Matrix.mul_add, Matrix.add_mul]
  have Zc : ∀ i (s : L), Z i (algebraMap L _ s) = s • 1 := fun i s => by
    show K.Tr i _ = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Tr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    congr 1
    exact Matrix.ext_of_mulVec_single fun a => by rw [← mulVec_mulVec, K.proj_incl_eq_self (hB i) (hvz i _), one_mulVec]
  have hsurj : ∀ M0 : Matrix (Fin (rD β)) (Fin (rD β)) L, ∃ Q, Z β Q = M0 := by
    intro M0
    obtain ⟨m, hm, hmf⟩ := hspan (K.F β * M0 * K.G β).mulVecLin
      (fun x _ => by
        rw [Matrix.mulVecLin_apply, Matrix.mul_assoc, ← mulVec_mulVec]
        exact K.F_ge hd hlast β _)
      (fun x hx => by
        rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, K.proj_boundary_eq_zero (hB β) hx, mulVec_zero]
        exact Submodule.zero_mem _)
    have hle : Submodule.span L (Set.range fun h : H => C.hY y h β) ≤
        LinearMap.range (FreeAlgebra.lift L (gen C y β)).toLinearMap :=
      Submodule.span_le.2 (by
        rintro _ ⟨h, rfl⟩
        exact ⟨FreeAlgebra.ι L (Sum.inl h), FreeAlgebra.lift_ι_apply _ _⟩)
    obtain ⟨Q, rfl⟩ := hle hm
    refine ⟨Q, Matrix.ext_of_mulVec_single fun a => ?_⟩
    have h := K.G_eqv (hB β) (hmf _ (K.F_ge hd hlast β (Pi.single a 1)))
    rw [Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec, K.proj_incl_eq_self (hB β) (hvz β _), K.proj_incl_eq_self (hB β) (hvz β _)] at h
    simp only [Z, Tr, ← mulVec_mulVec]
    exact h
  have hz0 : Z (β + 1) P0 = 0 := by
    refine Matrix.ext_of_mulVec_single fun a => ?_
    have h := K.proj_boundary_eq_zero (hB (β + 1)) (hP2 _ (K.F_ge hd hlast (β + 1) (Pi.single a 1)))
    rw [zero_mulVec]
    simp only [Z, Tr, ← mulVec_mulVec]
    exact h
  have hne : Z β P0 ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxn⟩ := hocc
    apply hP1 x hx hxn
    refine K.mem_boundaries_of_fixed_of_mulVec_eq_zero ((K.good_lift P0).1.1 x hx.1) (K.fix_map (K.good_lift P0) hx.1 (K.fix hx)) ?_
    show K.G β *ᵥ (FreeAlgebra.lift L (gen C y β) P0 *ᵥ x) = 0
    rw [K.key (hB β) (K.good_lift P0) hx.1, show K.Tr β (FreeAlgebra.lift L (gen C y β) P0) = 0 from h0, zero_mulVec]
  obtain ⟨Q1, hQ1, hQ2⟩ : ∃ Q, Z β Q = 1 ∧ Z (β + 1) Q = 0 := by
    obtain ⟨p, q, hpq⟩ : ∃ p q, Z β P0 p q ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by ext p q; exact hall p q)
    have : ∀ l : Fin (rD β), ∃ Q, Z β Q = Matrix.single l l ((Z β P0 p q)⁻¹ * Z β P0 p q) ∧ Z (β + 1) Q = 0 := by
      intro l
      obtain ⟨Q, hQ⟩ := hsurj (Matrix.single l p (Z β P0 p q)⁻¹)
      obtain ⟨Q', hQ'⟩ := hsurj (Matrix.single q l 1)
      refine ⟨Q * P0 * Q', ?_, by simp [Zmul, hz0]⟩
      rw [Zmul, Zmul, hQ, hQ', Matrix.single_mul_mul_single, mul_one]
    choose Q hQ hQ' using this
    have hsum : ∀ (i : ℕ) (s : Finset (Fin (rD β))), Z i (∑ l ∈ s, Q l) = ∑ l ∈ s, Z i (Q l) := fun i s =>
      map_sum (AddMonoidHom.mk' (Z i) (Zadd i)) Q s
    refine ⟨∑ l, Q l, ?_, by rw [hsum]; simp [hQ']⟩
    rw [hsum]
    simp only [hQ, inv_mul_cancel₀ hpq]
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, ite_and]
  let ι := (Fin (rD β) × Fin (rD β)) ⊕ (Fin (rD (β + 1)) × Fin (rD (β + 1)))
  let AR := fun i (a : FreeAlgebra R (H ⊕ {g : AbsGaloisRat // GalK D g})) => g i * FreeAlgebra.lift R (generatorMatricesOverBase C σ r i) a * f i
  let T : FreeAlgebra R (H ⊕ {g : AbsGaloisRat // GalK D g}) →ₗ[R] (ι → R) :=
    { toFun := fun a => Sum.elim (fun p => AR β a p.1 p.2) (fun p => AR (β + 1) a p.1 p.2)
      map_add' := fun a a' => by
        ext j; cases j <;> simp [AR, map_add, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun s a => by
        ext j; cases j <;> simp [AR, map_smul, Matrix.mul_smul, Matrix.smul_mul] }
  let S := Submodule.span L (Set.range fun a => ((AR β a).map yb, (AR (β + 1) a).map yb))
  have hZ : ∀ a, ∃ Q, ∀ i, (AR i a).map yb = Z i Q := fun a => by
    obtain ⟨Q, hQ⟩ := K.exists_lift a
    exact ⟨Q, fun i => by simp only [AR, Z, ← hQ, K.Tr_P]⟩
  have hmul : ∀ a a' i, (AR i (a * a')).map yb = (AR i a).map yb * (AR i a').map yb := fun a a' i => by
    obtain ⟨Q, hQ⟩ := K.exists_lift a
    obtain ⟨Q', hQ'⟩ := K.exists_lift a'
    simp only [AR, ← K.Tr_P, map_mul, K.P_mul, hQ, hQ']
    exact K.Tr_mul (hB i) (hd i) (K.good_lift Q) (K.good_lift Q')
  have hS : S * S ≤ S := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨a', rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * a', by simp [hmul]⟩
  have hall : ∀ Q, (Z β Q, Z (β + 1) Q) ∈ S := by
    intro Q
    induction Q using FreeAlgebra.induction with
    | grade0 s =>
      have h1 : ((AR β 1).map yb, (AR (β + 1) 1).map yb) = (Z β 1, Z (β + 1) 1) := by
        have h : ∀ i, (AR i 1).map yb = Z i 1 := fun i => by
          simp only [AR, Z, ← K.Tr_P, map_one]
          congr 1
          simp [P, Phi, Matrix.map_one yb (map_zero yb) (map_one yb)]
        rw [h, h]
      have := S.smul_mem s (Submodule.subset_span ⟨1, h1⟩)
      simpa [Zc, show ∀ i, Z i 1 = 1 from fun i => by simpa using Zc i 1] using this
    | grade1 x =>
      refine Submodule.subset_span ⟨FreeAlgebra.ι R x, ?_⟩
      cases x <;> simp only [AR, Z, ← K.Tr_P, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr] <;>
        exact Prod.ext (congrArg (K.Tr β) (K.toPoint_specializedMatrix_eq_matrixAtPoint _)) (congrArg (K.Tr (β + 1)) (K.toPoint_specializedMatrix_eq_matrixAtPoint _))
    | mul a b ha hb => rw [Zmul, Zmul]; exact hS (Submodule.mul_mem_mul ha hb)
    | add a b ha hb => rw [Zadd, Zadd]; exact S.add_mem ha hb
  let J : Matrix (Fin (rD β)) (Fin (rD β)) L × Matrix (Fin (rD (β + 1))) (Fin (rD (β + 1))) L →ₗ[L] (ι → L) :=
    { toFun := fun M => Sum.elim (fun p => M.1 p.1 p.2) (fun p => M.2 p.1 p.2)
      map_add' := fun M M' => by ext j; cases j <;> rfl
      map_smul' := fun s M => by ext j; cases j <;> rfl }
  have hJ : J (1, 0) ∈ Submodule.span L (Set.range fun a => fun j => yb (T a j)) := by
    have h := Submodule.mem_map_of_mem (f := J) (hall Q1)
    rw [hQ1, hQ2, Submodule.map_span, ← Set.range_comp] at h
    convert h using 4 with a
    ext j
    cases j <;> rfl
  obtain ⟨b, a, hb, hab⟩ := descend yb T (Sum.elim (fun p => (1 : Matrix _ _ R) p.1 p.2) 0) (by
    convert hJ using 1
    ext j
    cases j <;> simp [J, Matrix.one_apply, apply_ite yb])
  refine ⟨b, a, hb, ?_, ?_⟩
  · ext p q
    have := hab (Sum.inl (p, q))
    simpa [T, AR, Matrix.one_apply, apply_ite yb] using this
  · ext p q
    have := hab (Sum.inr (p, q))
    simpa [T, AR] using this

end Chart
end ArtinGaloisProofs.UnobstructedNeighbours
end
