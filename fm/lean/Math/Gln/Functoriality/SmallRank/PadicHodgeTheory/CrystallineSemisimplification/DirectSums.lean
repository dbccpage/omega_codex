import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DeRhamLaws
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section

open scoped TensorProduct Matrix
open PadicHodge Matrix

noncomputable section
namespace UnitarySimilitudeShimura.Cr
variable {p : ℕ} [Fact p.Prime] {n m : ℕ} {H : Subgroup (Γ p)}

theorem sum_mulVec' {ι K : Type} [Fintype ι] [CommRing K] (M : ι → Matrix (Fin n) (Fin m) K)
    (v : Fin m → K) : (∑ i, M i) *ᵥ v = ∑ i, M i *ᵥ v := by
  ext a
  simp only [mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem map_mulVec_tensor_comm (f : Qp p ⊗[ℚ_[p]] ℂ_[p] →ₐ[Qp p] Qp p ⊗[ℚ_[p]] ℂ_[p]) (A : Matrix (Fin m) (Fin n) (Qp p))
    (x : Fin n → Qp p ⊗[ℚ_[p]] ℂ_[p]) :
    (fun l => f ((A.map (algebraMap _ _) *ᵥ x) l)) = A.map (algebraMap _ _) *ᵥ fun l => f (x l) := by
  ext l
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, AlgHom.commutes]

theorem mulVec_mem_hodgeTateSpace {σ : LRep p n} {τ : LRep p m} (A : Matrix (Fin m) (Fin n) (Qp p))
    (e : ∀ g ∈ H, A * (σ g).val = (τ g).val * A) {γ i x} (hx : x ∈ HodgeTateSpace H σ γ i) :
    A.map (algebraMap _ _) *ᵥ x ∈ HodgeTateSpace H τ γ i := by
  refine ⟨fun g hg => ?_, fun a ha l => ?_⟩
  · rw [map_mulVec_tensor_comm, mulVec_mulVec, ← Matrix.map_mul, ← e g hg, Matrix.map_mul, ← mulVec_mulVec,
      ← Matrix.mulVec_smul, hx.1 g hg]
  · simp only [mulVec, dotProduct, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_smul_comm, hx.2 a ha k, mul_left_comm]

section
variable {Rg B : Type} [CommRing Rg] [CommRing B] [Algebra Rg (Qp p)] [Algebra Rg B]

theorem map_mul_mul_map_algebraMap (T : Qp p ⊗[Rg] B →ₐ[Qp p] Qp p ⊗[Rg] B) {a b : ℕ} (A : Matrix (Fin n) (Fin a) (Qp p))
    (M : Matrix (Fin a) (Fin b) (Qp p ⊗[Rg] B)) (C : Matrix (Fin b) (Fin m) (Qp p)) :
    (A.map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) * M * C.map (algebraMap (Qp p) (Qp p ⊗[Rg] B))).map T =
      A.map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) * M.map T * C.map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) := by
  ext x y
  simp only [Matrix.map_apply, mul_apply, map_sum, map_mul, AlgHom.commutes]

theorem mapSum {ι : Type} [Fintype ι] (T : Qp p ⊗[Rg] B →ₐ[Qp p] Qp p ⊗[Rg] B)
    (Z : ι → Matrix (Fin n) (Fin m) (Qp p ⊗[Rg] B)) : (∑ i, Z i).map T = ∑ i, (Z i).map T := by
  ext x y
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]

theorem adm_sum {ι : Type} [Fintype ι] {mm : ι → ℕ} {ρ : LRep p n} {σ : ∀ i, LRep p (mm i)}
    {sg : Γ p → B →ₐ[Rg] B} (R : ∀ i, Matrix (Fin (mm i)) (Fin n) (Qp p))
    (I : ∀ i, Matrix (Fin n) (Fin (mm i)) (Qp p))
    (e : ∀ i, ∀ g ∈ H, (ρ g).val * I i = I i * (σ i g).val) (h1 : ∀ i, R i * I i = 1)
    (h0 : ∀ i j, i ≠ j → R i * I j = 0) (hs : ∑ i, I i * R i = 1) (a : ∀ i, Adm sg H (σ i)) :
    Adm sg H ρ := by
  choose W hW using a
  have m1 : ∀ i, (R i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) * (I i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) = 1 :=
    fun i => by rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
  have m0 : ∀ i j, i ≠ j →
      (R i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) * (I j).map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) = 0 :=
    fun i j h => by rw [← Matrix.map_mul, h0 i j h, Matrix.map_zero _ (map_zero _)]
  have hs' : ∑ i, (I i * R i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) = 1 := by
    rw [show (∑ i, (I i * R i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B))) =
      (algebraMap (Qp p) (Qp p ⊗[Rg] B)).mapMatrix (∑ i, I i * R i) by
        rw [map_sum]; rfl, hs, map_one]
  let X : Matrix (Fin n) (Fin n) (Qp p ⊗[Rg] B) := ∑ i, (I i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) *
    (W i).val * (R i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B))
  let Y : Matrix (Fin n) (Fin n) (Qp p ⊗[Rg] B) := ∑ i, (I i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) *
    (W i)⁻¹.val * (R i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B))
  have XY : X * Y = 1 := by
    rw [← hs', Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((R i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B))) ((I i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B))), m1, Matrix.one_mul,
        ← Matrix.mul_assoc (W i).val, Units.mul_inv, Matrix.one_mul, Matrix.map_mul]
    · intro j _ hj
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((R i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B))) ((I j).map (algebraMap (Qp p) (Qp p ⊗[Rg] B))), m0 i j (Ne.symm hj)]
      simp
    · simp
  refine ⟨⟨X, Y, XY, mul_eq_one_comm.1 XY⟩, fun g hg => ?_⟩
  show (ρ g).val.map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) * Matrix.map X (algClosureTensorMap (sg g)) = X
  rw [mapSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul_mul_map_algebraMap, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, e i g hg, Matrix.map_mul,
    Matrix.mul_assoc ((I i).map _)]
  exact congrArg (fun Z => (I i).map (algebraMap (Qp p) (Qp p ⊗[Rg] B)) * Z * (R i).map (algebraMap _ _))
    (hW i g hg)
end

theorem crystallineWeights_directSum {ι : Type} [Fintype ι] {mm : ι → ℕ} {ρ : LRep p n} {σ : ∀ i, LRep p (mm i)} {S : Set ℤ}
    (R : ∀ i, Matrix (Fin (mm i)) (Fin n) (Qp p)) (I : ∀ i, Matrix (Fin n) (Fin (mm i)) (Qp p))
    (hρ : IsRepL H ρ) (e : ∀ i, ∀ g ∈ H, (ρ g).val * I i = I i * (σ i g).val) (h1 : ∀ i, R i * I i = 1)
    (h0 : ∀ i j, i ≠ j → R i * I j = 0) (hs : ∑ i, I i * R i = 1) (c : ∀ i, PerfectRingCohomology.IsCrystallineWithWeights H (σ i) S) :
    PerfectRingCohomology.IsCrystallineWithWeights H ρ S := by
  have e' : ∀ i, ∀ g ∈ H, R i * (ρ g).val = (σ i g).val * R i := fun i g hg => by
    rw [← Matrix.mul_one (R i * _), ← hs, Matrix.mul_sum, Finset.sum_eq_single i]
    · rw [← Matrix.mul_assoc, Matrix.mul_assoc (R i), e i g hg, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    · intro j _ hj
      rw [← Matrix.mul_assoc, Matrix.mul_assoc (R i), e j g hg, ← Matrix.mul_assoc, h0 i j (Ne.symm hj),
        Matrix.zero_mul, Matrix.zero_mul]
    · simp
  refine ⟨⟨hρ, adm_sum R I e h1 h0 hs fun i => (c i).1.2⟩, fun γ k hk => ?_⟩
  have : Module.Free (Qp p) (HodgeTateSpace H ρ γ k) := Module.Free.of_divisionRing _ _
  have fin : Module.Finite (Qp p) (HodgeTateSpace H ρ γ k) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hk)
  have : Nontrivial (HodgeTateSpace H ρ γ k) := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hk)
  obtain ⟨x, hx0⟩ := exists_ne (0 : HodgeTateSpace H ρ γ k)
  obtain ⟨j, hj⟩ : ∃ j, (R j).map (algebraMap (Qp p) (Qp p ⊗[ℚ_[p]] ℂ_[p])) *ᵥ x.1 ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hx0 (Subtype.ext ?_)
    calc x.1 = ((∑ j, I j * R j).map (algebraMap (Qp p) (Qp p ⊗[ℚ_[p]] ℂ_[p]))) *ᵥ x.1 := by
          rw [hs, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
      _ = ∑ j, (I j).map (algebraMap _ _) *ᵥ ((R j).map (algebraMap _ _) *ᵥ x.1) := by
          rw [show ((∑ j, I j * R j).map (algebraMap (Qp p) (Qp p ⊗[ℚ_[p]] ℂ_[p]))) =
            (algebraMap (Qp p) (Qp p ⊗[ℚ_[p]] ℂ_[p])).mapMatrix (∑ j, I j * R j) from rfl, map_sum,
            sum_mulVec']
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mulVec_mulVec, RingHom.mapMatrix_apply, Matrix.map_mul]
      _ = 0 := by simp [hc]
  have hy := mulVec_mem_hodgeTateSpace (R j) (fun g hg => e' j g hg) x.2
  let G : HodgeTateSpace H (σ j) γ k →ₗ[Qp p] HodgeTateSpace H ρ γ k :=
    (((mulVecLin ((I j).map (algebraMap (Qp p) (Qp p ⊗[ℚ_[p]] ℂ_[p])))).restrictScalars (Qp p)) ∘ₗ
      (HodgeTateSpace H (σ j) γ k).subtype).codRestrict _ fun y => mulVec_mem_hodgeTateSpace (I j) (fun g hg => (e j g hg).symm) y.2
  have hGv : ∀ y, (G y).1 = (I j).map (algebraMap (Qp p) (Qp p ⊗[ℚ_[p]] ℂ_[p])) *ᵥ y.1 := fun y => rfl
  have hG : Function.Injective G := fun y y' h => Subtype.ext (by
    have := congrArg (fun z : HodgeTateSpace H ρ γ k => (R j).map (algebraMap (Qp p) (Qp p ⊗[ℚ_[p]] ℂ_[p])) *ᵥ z.1) h
    simp only [hGv] at this
    rwa [mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec, one_mulVec] at this)
  have := FiniteDimensional.of_injective G hG
  have : Module.Free (Qp p) (HodgeTateSpace H (σ j) γ k) := Module.Free.of_divisionRing _ _
  refine (c j).2 γ k (Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, hy⟩, fun h => hj ?_⟩).ne'
  exact congrArg Subtype.val h

end UnitarySimilitudeShimura.Cr
end
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace UnitarySimilitudeShimura.Cr
variable {l : ℕ} [Fact l.Prime] {d n : ℕ} {k : Fld} {P : Ideal Zb}

theorem crystallineWeights_at_embedding {r : AutomorphyLiftingStatement.Rep n (Ol l)} (h : CrisBox d k P r) {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P) :
    PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc 0 (d : ℤ)) := by
  obtain ⟨c, M, hM, hw⟩ := h
  refine ⟨c.2 j hj, fun γ i hi => ?_⟩
  rw [← PadicHodge.deRhamWithHodgeTateWeights.ht hM hj γ i, Multiset.count_ne_zero] at hi
  exact hw _ i hi

theorem boxOf {r : AutomorphyLiftingStatement.Rep n (Ol l)} (hl : PadicHodge.Loc l k P r)
    (c : ∀ j, PadicHodge.Ind j P → PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j k P) (localPullbackRep j r) (Set.Icc 0 (d : ℤ))) : CrisBox d k P r := by
  classical
  have : ∀ j, ∃ M, (PadicHodge.Ind j P → HasHT (localGaloisComap j k P) (localPullbackRep j r) 1 M) ∧ ∀ a ∈ M, 0 ≤ a ∧ a ≤ (d : ℤ) :=
    fun j => by
      by_cases hj : PadicHodge.Ind j P
      · obtain ⟨M, -, hM⟩ := ((local_admissibility_laws l).hodgeTateOfDeRham _ _ _ ((local_admissibility_laws l).cris_dR _ _ _ (c j hj).1)).2 1
        exact ⟨M, fun _ => hM, fun a ha => (c j hj).2 1 a (by rwa [← hM, Multiset.count_ne_zero])⟩
      · exact ⟨0, fun a => (hj a).elim, by simp⟩
  choose M h1 h2 using this
  exact ⟨⟨hl, fun j hj => (c j hj).1⟩, M, ⟨hl, fun j hj => ⟨(local_admissibility_laws l).cris_dR _ _ _ (c j hj).1, h1 j hj⟩⟩, h2⟩

theorem CW_reindex {H : Subgroup (Γ l)} {m : ℕ} {S : Set ℤ} (e : Fin m ≃ Fin n) {τ : LRep l m} {ρ : LRep l n}
    (h : ∀ g ∈ H, (τ g).val = (ρ g).val.submatrix e e) (c : PerfectRingCohomology.IsCrystallineWithWeights H τ S) : PerfectRingCohomology.IsCrystallineWithWeights H ρ S :=
  PerfectRingCohomology.PhiModuleAlgebra.isCrystallineWithWeights_subrep (ι := (1 : Matrix (Fin n) (Fin n) (Ql l)).submatrix e (Equiv.refl (Fin n)))
    (l := (1 : Matrix (Fin n) (Fin n) (Ql l)).submatrix (Equiv.refl (Fin n)) e)
    (by rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]) (fun g hg => by
      rw [h g hg]
      show (ρ g).val.submatrix e e * (1 : Matrix (Fin n) (Fin n) (Ql l)).submatrix e (Equiv.refl (Fin n)) =
        (1 : Matrix (Fin n) (Fin n) (Ql l)).submatrix e (Equiv.refl (Fin n)) *
          (ρ g).val.submatrix (Equiv.refl (Fin n)) (Equiv.refl (Fin n))
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.one_mul]) c

theorem gal_of {j : Qb →+* Ql l} {γ : Γ l} (h : γ ∈ localGaloisComap j k P) : res j γ ∈ Gal k :=
  (Subgroup.mem_inf.1 (Subgroup.mem_comap.1 (show γ ∈ (loc k P).comap (res j) from h))).2

theorem loc_le : (loc k P : Set G) ⊆ Gal k := fun _ h => (Subgroup.mem_inf.1 h).2

def galoisMonoidHom {m : ℕ} {R : AutomorphyLiftingStatement.Rep m (Ql l)} (h : IsHom (Gal k) R) : Gal k →* WeilDeligneTheory.Mat m (Ql l) where
  toFun g := (R g).val
  map_one' := by
    have : R 1 = 1 := by simpa using (h 1 (one_mem _) 1 (one_mem _)).symm
    simp [this]
  map_mul' a b := by simp [h a a.2 b b.2]

theorem genHom {m : ℕ} {r : AutomorphyLiftingStatement.Rep m (Ol l)} (h : IsHom (Gal k) r) : IsHom (Gal k) (gen r) :=
  fun a ha b hb => by simp only [gen, h a ha b hb, map_mul]

def LocalRestrictionRep (j : Qb →+* Ql l) {m : ℕ} (σ : Gal k →* WeilDeligneTheory.Mat m (Ql l)) : LRep l m := fun γ =>
  if h : res j γ ∈ Gal k then σ.toHomUnits ⟨res j γ, h⟩ else 1

theorem Lr_val (j : Qb →+* Ql l) {m : ℕ} (σ : Gal k →* WeilDeligneTheory.Mat m (Ql l)) {γ : Γ l} (hγ : γ ∈ localGaloisComap j k P) :
    (LocalRestrictionRep j σ γ).val = σ ⟨res j γ, gal_of hγ⟩ := by
  simp [LocalRestrictionRep, dif_pos (gal_of hγ)]

end UnitarySimilitudeShimura.Cr
end
end
section

open scoped Matrix Classical

noncomputable section
namespace UnitarySimilitudeShimura.Cr
open WeilDeligneTheory AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {E H : Type} [Field E] [Group H]

theorem jh (C : ∀ m : ℕ, (H →* Mat m E) → Prop)
    (hs : ∀ {n a} (ρ : H →* Mat n E) (σ : H →* Mat a E) (R : Matrix (Fin a) (Fin n) E)
      (I : Matrix (Fin n) (Fin a) E), C n ρ → R * I = 1 → (∀ g, ρ g * I = I * σ g) → C a σ)
    (hq : ∀ {n a} (ρ : H →* Mat n E) (σ : H →* Mat a E) (q : Matrix (Fin a) (Fin n) E)
      (s : Matrix (Fin n) (Fin a) E), C n ρ → q * s = 1 → (∀ g, q * ρ g = σ g * q) → C a σ) :
    ∀ n (ρ : H →* Mat n E), C n ρ → ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ)
      (σ : ∀ i, H →* Mat (m i) E), (∀ i, Irred (σ i)) ∧ (∀ i, C _ (σ i)) ∧
      (Finset.univ.val.map fun i => trc (σ i)).sum = trc ρ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ hρ
  by_cases hn : n = 0
  · subst hn
    refine ⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, ?_⟩
    funext g; simp [trc]
  by_cases hi : Irred ρ
  · exact ⟨Unit, inferInstance, fun _ => n, fun _ => ρ, fun _ => hi, fun _ => hρ, by simp⟩
  simp only [Irred, not_and, not_forall, not_or] at hi
  obtain ⟨U, hU, h0, h1⟩ := hi (Nat.pos_of_ne_zero hn)
  obtain ⟨W, c⟩ := Submodule.exists_isCompl U
  obtain ⟨a, σ, R, I, ha, a1, a2, -, -, -⟩ := piece ρ hU c
  have ha0 : 0 < a := ha ▸ Nat.pos_of_ne_zero fun e => h0 (Submodule.finrank_eq_zero.1 e)
  have ha1 : a < n := by simpa [ha] using Submodule.finrank_lt h1
  obtain ⟨b, l, q, s, hb, l1, q1, q2, q3⟩ := PerfectRingCohomology.PhiModuleAlgebra.ex_split I R a1
  have e0 : ∀ g, q * ρ g * I = 0 := fun g => by
    rw [Matrix.mul_assoc, a2, ← Matrix.mul_assoc, q2, Matrix.zero_mul]
  have sq : s * q = 1 - I * l := eq_sub_of_add_eq' q3
  let τ := cmp ρ q s q1 fun g g' => by
    rw [sq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.sub_mul, ← Matrix.mul_assoc, e0,
      Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  have tq : ∀ g, q * ρ g = τ g * q := fun g => by
    show _ = q * ρ g * s * q
    conv_lhs => rw [← Matrix.mul_one (q * ρ g), ← q3]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, e0, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc]
  have t : ∀ g, trc ρ g = trc σ g + trc τ g := fun g => by
    show (ρ g).trace = (σ g).trace + (q * ρ g * s).trace
    have e1 : σ g = l * (ρ g * I) := by rw [a2, ← Matrix.mul_assoc, l1, Matrix.one_mul]
    calc (ρ g).trace = (ρ g * (I * l + s * q)).trace := by rw [q3, Matrix.mul_one]
      _ = (l * (ρ g * I)).trace + (q * (ρ g * s)).trace := by
        rw [Matrix.mul_add, Matrix.trace_add, Matrix.trace_mul_comm l, Matrix.trace_mul_comm q,
          Matrix.mul_assoc, Matrix.mul_assoc]
      _ = _ := by rw [← e1, Matrix.mul_assoc q]
  obtain ⟨ι, _, m, σ', c1, c2, c3⟩ := ih a ha1 σ (hs ρ σ R I hρ a1 a2)
  obtain ⟨ι', _, m', σ'', d1, d2, d3⟩ := ih b (by omega) τ (hq ρ τ q s hρ q1 tq)
  refine ⟨ι ⊕ ι', inferInstance, Sum.rec m m', Sum.rec σ' σ'', Sum.rec c1 d1, Sum.rec c2 d2, ?_⟩
  rw [← Finset.sum_eq_multiset_sum, Fintype.sum_sum_type]
  show (∑ i, trc (σ' i)) + ∑ i, trc (σ'' i) = _
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum, c3, d3]
  funext g
  exact (t g).symm

theorem bnC [CharZero E] (C : ∀ m : ℕ, (H →* Mat m E) → Prop)
    (hs : ∀ {n a} (ρ : H →* Mat n E) (σ : H →* Mat a E) (R : Matrix (Fin a) (Fin n) E)
      (I : Matrix (Fin n) (Fin a) E), C n ρ → R * I = 1 → (∀ g, ρ g * I = I * σ g) → C a σ)
    (hq : ∀ {n a} (ρ : H →* Mat n E) (σ : H →* Mat a E) (q : Matrix (Fin a) (Fin n) E)
      (s : Matrix (Fin n) (Fin a) E), C n ρ → q * s = 1 → (∀ g, q * ρ g = σ g * q) → C a σ)
    {n : ℕ} {ρ ρ' : H →* Mat n E} (hρ : C n ρ) (h' : IsSemisimpleMatrixRep ρ') (e : trc ρ = trc ρ') :
    ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ) (σ : ∀ i, H →* Mat (m i) E)
      (R : ∀ i, Matrix (Fin (m i)) (Fin n) E) (I : ∀ i, Matrix (Fin n) (Fin (m i)) E),
      (∀ i, C _ (σ i)) ∧ (∀ i g, ρ' g * I i = I i * σ i g) ∧ (∀ i, R i * I i = 1) ∧
      (∀ i j, i ≠ j → R i * I j = 0) ∧ ∑ i, I i * R i = 1 := by
  obtain ⟨ι, _, m, σ, c1, cC, t⟩ := jh C hs hq n ρ hρ
  obtain ⟨ι', _, m', s', r', i', d1, d2, d3, d4, d5⟩ := IsSemisimpleMatrixRep.dc n ρ' h'
  have tr' : (Finset.univ.val.map fun i => trc (s' i)).sum = trc ρ' := by
    funext g
    rw [trc, ← mul_one (ρ' g), ← d5, Finset.mul_sum, Matrix.trace_sum, ← Finset.sum_eq_multiset_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.mul_assoc, d2, Matrix.trace_mul_cycle, d3, Matrix.one_mul, trc]
  obtain ⟨ε, hε⟩ := ex_equiv _ _ (multiset_eq_of_sum_irreducible_eq (by simpa using fun j => ⟨_, _, c1 j, rfl⟩)
    (by simpa using fun j => ⟨_, _, d1 j, rfl⟩) (t.trans (e.trans tr'.symm)))
  have key : ∀ j, C _ (s' (ε j)) := fun j => by
    obtain ⟨A, B, x1, x2, x3⟩ := bn' (d1 (ε j)) (c1 j) (hε j)
    refine hs (σ j) (s' (ε j)) A B (cC j) x1 fun g => ?_
    calc σ j g * B = B * A * σ j g * B := by rw [x2, Matrix.one_mul]
      _ = B * (A * σ j g) * B := by simp only [Matrix.mul_assoc]
      _ = B * (s' (ε j) g * A) * B := by rw [x3]
      _ = B * s' (ε j) g := by rw [Matrix.mul_assoc, Matrix.mul_assoc, x1, Matrix.mul_one]
  refine ⟨ι', inferInstance, m', s', r', i', fun i => ?_, d2, d3, d4, d5⟩
  have := key (ε.symm i)
  rwa [Equiv.apply_symm_apply] at this

end UnitarySimilitudeShimura.Cr
end
end
