import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate Kronecker Classical
open AutomorphicCohomology.AlgebraicSchurLemma AutomorphicCohomology.IsotypicTensorDecomposition AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.DecompositionBaseCase AutomorphicCohomology.DecompositionConsStep
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.ProductGLRepDecomposition
variable {n d : ℕ} {T : Type} [Fintype T] {H : Type} [Group H]

def st2 (stH : H → H) (z : (T → GL (Fin n) ℂ) × H) : (T → GL (Fin n) ℂ) × H := (st z.1, stH z.2)

def Ok (stH : H → H) (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ) : Prop :=
  (∀ τ, UnitaryTraceComparison.Wt.Alg ((R.comp (MonoidHom.inl _ _)).comp (sg τ))) ∧ ∀ z, R (st2 stH z) = (R z)ᴴ

abbrev ProductModelIndex (X : T → HighestWeightModel n) (m : ℕ) : Type := (∀ τ, Fin (X τ).e) × Fin m

def TensorProductModelMatrix (X : T → HighestWeightModel n) {m : ℕ} (S : H →* WeilDeligneTheory.Mat m ℂ) (z : (T → GL (Fin n) ℂ) × H) : Matrix (ProductModelIndex X m) (ProductModelIndex X m) ℂ :=
  tt X (Equiv.refl _) z.1 ⊗ₖ S z.2

def IsIntertwinerProjection (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ) (M : WeilDeligneTheory.Mat d ℂ) : Prop :=
  ∃ (X : T → HighestWeightModel n) (m : ℕ) (S : H →* WeilDeligneTheory.Mat m ℂ) (Q : Matrix (Fin d) (ProductModelIndex X m) ℂ),
    Qᴴ * Q = 1 ∧ (∀ z, R z * Q = Q * TensorProductModelMatrix X S z) ∧ (∀ z, Qᴴ * R z = TensorProductModelMatrix X S z * Qᴴ) ∧ M = Q * Qᴴ

def IntertwinerProjectionSums (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ) : AddSubmonoid (WeilDeligneTheory.Mat d ℂ) := AddSubmonoid.closure {M | IsIntertwinerProjection R M}

theorem cl_map {A B : Type} [AddCommMonoid A] [AddCommMonoid B] {S : Set A} {U : AddSubmonoid B} (f : A →+ B)
    (hf : ∀ M ∈ S, f M ∈ U) {M : A} (h : M ∈ AddSubmonoid.closure S) : f M ∈ U :=
  (AddSubmonoid.closure_le (S := U.comap f)).2 hf h

theorem mk {R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ} (X : T → HighestWeightModel n) {m : ℕ} (S : H →* WeilDeligneTheory.Mat m ℂ)
    {J : Type} [Fintype J] [DecidableEq J] (e : ProductModelIndex X m ≃ J) (K : (T → GL (Fin n) ℂ) × H → Matrix J J ℂ)
    (hK : ∀ z, TensorProductModelMatrix X S z = (K z).submatrix e e) (Q : Matrix (Fin d) J ℂ) (hQ : Qᴴ * Q = 1)
    (hr : ∀ z, R z * Q = Q * K z) (hl : ∀ z, Qᴴ * R z = K z * Qᴴ) : IsIntertwinerProjection R (Q * Qᴴ) := by
  refine ⟨X, m, S, Q.submatrix id e, ?_, fun z => ?_, fun z => ?_, ?_⟩
  · rw [conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, hQ, Matrix.submatrix_one_equiv]
  · rw [hK, Matrix.submatrix_mul_equiv, ← hr]
    rfl
  · rw [hK, conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← hl]
    rfl
  · rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

theorem mul_conjTranspose_mem_projectionSums {m : ℕ} {stH : H → H} {R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ} (hR : Ok stH R)
    {B : Matrix (Fin d) (Fin m) ℂ} (hB : Bᴴ * B = 1) (hc : ∀ h, R h * B = B * (Bᴴ * R h * B))
    (h : 1 ∈ IntertwinerProjectionSums (cmp R hB hc)) : B * Bᴴ ∈ IntertwinerProjectionSums R := by
  let f : WeilDeligneTheory.Mat m ℂ →+ WeilDeligneTheory.Mat d ℂ := { toFun := fun M => B * M * Bᴴ, map_zero' := by simp,
                                                                      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul] }
  have := cl_map (U := IntertwinerProjectionSums R) f ?_ h
  · simpa [f] using this
  rintro M ⟨X, k, S, Q, q, hr, hl, rfl⟩
  have e : B * Q * (B * Q)ᴴ = f (Q * Qᴴ) := by
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, conjTranspose_mul, Matrix.mul_assoc]
  rw [← e]
  refine AddSubmonoid.subset_closure (mk X S (Equiv.refl _) (TensorProductModelMatrix X S) (fun z => rfl) (B * Q) ?_ (fun z => ?_) fun z => ?_)
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, hB, Matrix.one_mul, q]
  · rw [← Matrix.mul_assoc, cmp_r hB hc, Matrix.mul_assoc, hr, Matrix.mul_assoc]
  · rw [conjTranspose_mul, Matrix.mul_assoc, cmp_l hB hc hR.2, ← Matrix.mul_assoc, hl, Matrix.mul_assoc]

theorem ok_compression {m : ℕ} {stH : H → H} {R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ} (h : Ok stH R)
    {B : Matrix (Fin d) (Fin m) ℂ} (hB : Bᴴ * B = 1) (hc : ∀ h, R h * B = B * (Bᴴ * R h * B)) :
    Ok stH (cmp R hB hc) :=
  ⟨fun τ => alg_cmp (ξ := (R.comp (MonoidHom.inl _ _)).comp (sg τ))
    (ξ' := ((cmp R hB hc).comp (MonoidHom.inl _ _)).comp (sg τ)) Bᴴ B (fun g => rfl) (h.1 τ),
    fun z => cmp_st (st := st2 stH) hB hc h.2 z⟩

theorem red {stH : H → H}
    (hirr : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ), Ok stH R → WeilDeligneTheory.Irred R → 1 ∈ IntertwinerProjectionSums R) (d : ℕ) :
    ∀ R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ, Ok stH R → 1 ∈ IntertwinerProjectionSums R := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro R hR
  by_cases i : WeilDeligneTheory.Irred R
  · exact hirr d R hR i
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : (1 : WeilDeligneTheory.Mat 0 ℂ) = 0 := Subsingleton.elim _ _
    rw [this]; exact (IntertwinerProjectionSums R).zero_mem
  have : ∃ V : Submodule ℂ (Fin d → ℂ), (∀ g, ∀ v ∈ V, R g *ᵥ v ∈ V) ∧ V ≠ ⊥ ∧ V ≠ ⊤ := by
    by_contra hn
    push Not at hn
    exact i ⟨hd, fun V hV => by
      by_cases b : V = ⊥
      · exact .inl b
      · exact .inr (hn V hV b)⟩
  obtain ⟨V, hV, v0, vt⟩ := this
  obtain ⟨B, hB, hv⟩ := frame V
  obtain ⟨B2, hB2, hv2⟩ := frame (LinearMap.ker Bᴴ.mulVecLin)
  have hs : ∀ g u, ∃ w, R g *ᵥ (B *ᵥ u) = B *ᵥ w := fun g u => (hv _).1 (hV g _ ((hv _).2 ⟨u, rfl⟩))
  have hc := col_of R hB hs
  have hs2 : ∀ g u, ∃ w, R g *ᵥ (B2 *ᵥ u) = B2 *ᵥ w := fun g u => (hv2 _).1 (by
    have m : B2 *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := (hv2 _).2 ⟨u, rfl⟩
    simp only [LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    rw [mulVec_mulVec, cmp_l hB hc hR.2, ← mulVec_mulVec, m, mulVec_zero])
  have hc2 := col_of R hB2 hs2
  have m1 : Module.finrank ℂ V < d := by simpa using Submodule.finrank_lt vt
  have m2 : Module.finrank ℂ (LinearMap.ker Bᴴ.mulVecLin) < d := by
    have : LinearMap.ker Bᴴ.mulVecLin ≠ ⊤ := fun z => v0 (by
      rw [Submodule.eq_bot_iff]
      intro v hv'
      obtain ⟨u, rfl⟩ := (hv v).1 hv'
      have : B *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := z ▸ Submodule.mem_top
      simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, hB, one_mulVec] at this
      simp [this])
    simpa using Submodule.finrank_lt this
  have a1 := mul_conjTranspose_mem_projectionSums hR hB hc (ih _ m1 (cmp R hB hc) (ok_compression hR hB hc))
  have a2 := mul_conjTranspose_mem_projectionSums hR hB2 hc2 (ih _ m2 (cmp R hB2 hc2) (ok_compression hR hB2 hc2))
  have z : B2ᴴ * B = 0 := by
    have : Bᴴ * B2 = 0 := Matrix.mulVec_injective (funext fun u => by
      have m : B2 *ᵥ u ∈ LinearMap.ker Bᴴ.mulVecLin := (hv2 _).2 ⟨u, rfl⟩
      simp only [LinearMap.mem_ker, mulVecLin_apply] at m
      rw [← mulVec_mulVec, m, zero_mulVec])
    simpa [conjTranspose_mul] using congrArg conjTranspose this
  have sum : B * Bᴴ + B2 * B2ᴴ = 1 := Matrix.mulVec_injective (funext fun v => by
    have w : v - B *ᵥ (Bᴴ *ᵥ v) ∈ LinearMap.ker Bᴴ.mulVecLin := by
      simp only [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]
      rw [mulVec_mulVec (Bᴴ *ᵥ v) Bᴴ B, hB, one_mulVec, sub_self]
    obtain ⟨u, hu⟩ := (hv2 _).1 w
    have e : v = B *ᵥ (Bᴴ *ᵥ v) + B2 *ᵥ u := by rw [← hu]; abel
    have e2 : B2ᴴ *ᵥ v = u := by
      conv_lhs => rw [e]
      rw [mulVec_add, mulVec_mulVec (Bᴴ *ᵥ v) B2ᴴ B, z, zero_mulVec, mulVec_mulVec u B2ᴴ B2, hB2, one_mulVec, zero_add]
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e2, one_mulVec, ← e])
  rw [← sum]
  exact (IntertwinerProjectionSums R).add_mem a1 a2

theorem base [IsEmpty T] (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ) : 1 ∈ IntertwinerProjectionSums R := by
  let X : T → HighestWeightModel n := fun τ => isEmptyElim τ
  let e : ProductModelIndex X d ≃ Fin d := Equiv.uniqueProd (Fin d) _
  have rz : ∀ z : (T → GL (Fin n) ℂ) × H, R z = R (1, z.2) := fun z => by rw [← Subsingleton.elim z.1 1]
  have := mk (R := R) X (R.comp (MonoidHom.inr _ _)) e (fun z => R z) (fun z => ?_) 1 (by simp)
    (fun z => by simp) (fun z => by simp)
  · rw [conjTranspose_one, Matrix.mul_one] at this
    exact AddSubmonoid.subset_closure this
  ext a b
  rw [rz z]
  simp [TensorProductModelMatrix, tt, e]

theorem one_mem_intertwinerProjectionSums_of_equiv {T' : Type} [Fintype T'] (e : T ≃ T') {stH : H → H}
    (ih : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ), Ok stH R → 1 ∈ IntertwinerProjectionSums R) (d : ℕ)
    (R : (T' → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ) (hR : Ok stH R) : 1 ∈ IntertwinerProjectionSums R := by
  let pl : (T → GL (Fin n) ℂ) →* (T' → GL (Fin n) ℂ) :=
    { toFun := fun x τ => x (e.symm τ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let pl2 := MonoidHom.prodMap pl (MonoidHom.id H)
  have ps : ∀ τ g, pl (sg τ g) = sg (e τ) g := fun τ g => by
    funext τ'
    by_cases h : τ' = e τ
    · subst h
      simp [pl, singleFactor_same]
    · rw [factorEmbedding_apply_of_ne h, show pl (sg τ g) τ' = sg τ g (e.symm τ') from rfl, factorEmbedding_apply_of_ne]
      exact fun z => h (by rw [← z]; simp)
  have gd : Ok stH (R.comp pl2) := ⟨fun τ => by
    have : ((R.comp pl2).comp (MonoidHom.inl _ _)).comp (sg τ) = (R.comp (MonoidHom.inl _ _)).comp (sg (e τ)) :=
      MonoidHom.ext fun g => by
        show R (pl (sg τ g), 1) = R (sg (e τ) g, 1)
        rw [ps]
    rw [this]; exact hR.1 _, fun z => hR.2 (pl2 z)⟩
  have := cl_map (U := IntertwinerProjectionSums R) (AddMonoidHom.id _) ?_ (ih d _ gd)
  · simpa using this
  rintro M ⟨X, m, S, Q, q, hr, hl, rfl⟩
  let w : (T' → GL (Fin n) ℂ) × H → (T → GL (Fin n) ℂ) × H := fun z => (fun τ => z.1 (e τ), z.2)
  have px : ∀ z, pl2 (w z) = z := fun z => by
    refine Prod.ext (funext fun τ => ?_) rfl
    simp [pl2, pl, w]
  let X' : T' → HighestWeightModel n := fun τ' => X (e.symm τ')
  let g : (∀ τ', Fin (X' τ').e) ≃ ∀ τ, Fin (X τ).e := Equiv.piCongrLeft (fun τ => Fin (X τ).e) e.symm
  refine AddSubmonoid.subset_closure (mk X' S (g.prodCongr (Equiv.refl _)) (fun z => TensorProductModelMatrix X S (w z)) (fun z => ?_) Q q
    (fun z => ?_) fun z => ?_)
  · ext ⟨a, i⟩ ⟨b, j⟩
    simp only [TensorProductModelMatrix, kroneckerMap_apply, submatrix_apply, Equiv.prodCongr_apply, Prod.map, tt, of_apply, w]
    congr 1
    rw [← Equiv.prod_comp e.symm]
    refine Finset.prod_congr rfl fun τ' _ => ?_
    simp [g, X', Equiv.piCongrLeft_apply_apply]
  · have := hr (w z)
    rwa [MonoidHom.comp_apply, px] at this
  · have := hl (w z)
    rwa [MonoidHom.comp_apply, px] at this

theorem opt {stH : H → H} (ih : ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ), Ok stH R → 1 ∈ IntertwinerProjectionSums R)
    (d : ℕ) (R : (Option T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ) (hR : Ok stH R) (hI : WeilDeligneTheory.Irred R) : 1 ∈ IntertwinerProjectionSums R := by
  let R0 := (R.comp (MonoidHom.inl _ _)).comp (sg (none : Option T))
  let Rr := R.comp (MonoidHom.prodMap (ex (n := n) (T := T)) (MonoidHom.id H))
  have h0 : ∀ g, R0 (UnitaryTraceComparison.dgI g) = (R0 g)ᴴ := fun g => by
    show R (sg none (UnitaryTraceComparison.dgI g), 1) = (R (sg none g, 1))ᴴ
    rw [← star_singleFactor_none]
    have e1 := hR.2 (sg none g, 1)
    have e2 : R ((1 : Option T → GL (Fin n) ℂ), stH 1) = 1 := by
      have := hR.2 ((1 : Option T → GL (Fin n) ℂ), 1)
      rw [show st2 stH ((1 : Option T → GL (Fin n) ℂ), (1 : H)) = (1, stH 1) from
        Prod.ext (funext fun τ => conjTransposeInv_one) rfl] at this
      rw [this, show ((1 : Option T → GL (Fin n) ℂ), (1 : H)) = 1 from rfl, map_one, conjTranspose_one]
    rw [← e1, show st2 stH (sg none g, 1) = (st (sg none g), 1) * (1, stH 1) by simp [st2], map_mul, e2, Matrix.mul_one]
  have hr : ∀ y, Rr (st2 stH y) = (Rr y)ᴴ := fun y => by
    show R (ex (st y.1), stH y.2) = (R (ex y.1, y.2))ᴴ
    rw [← st_ex]
    exact hR.2 (ex y.1, y.2)
  have hcm : ∀ g y, R0 g * Rr y = Rr y * R0 g := fun g y => by
    show R (sg none g, 1) * R (ex y.1, y.2) = R (ex y.1, y.2) * R (sg none g, 1)
    rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, comm_x, one_mul, mul_one]
  have hRx : ∀ z : (Option T → GL (Fin n) ℂ) × H, R z = R0 (z.1 none) * Rr (fun t => z.1 (some t), z.2) := fun z => by
    show R z = R (sg none (z.1 none), 1) * R (ex fun t => z.1 (some t), z.2)
    rw [← map_mul, Prod.mk_mul_mk, ← dec_x, one_mul]
  obtain ⟨e, m, a, ξ, Q, Z, an, hw, q1, q2, hZ, hZc, hQ0, hQr⟩ :=
    iso (Rr := Rr) hI.1 (hR.1 none) h0 hcm fun V h1 h2 =>
      hI.2 V fun x v hv => by
        rw [hRx x, ← mulVec_mulVec]
        exact h1 _ _ (h2 _ _ hv)
  let S := cmp Rr hZ hZc
  have gS : Ok stH S := ⟨fun t => alg_cmp (ξ := (R.comp (MonoidHom.inl _ _)).comp (sg (some t)))
    (ξ' := (S.comp (MonoidHom.inl _ _)).comp (sg t)) Zᴴ Z (fun g => by
      show Zᴴ * R (ex (sg t g), 1) * Z = _
      rw [extend_singleFactor]; rfl) (hR.1 (some t)), fun z => cmp_st (st := st2 stH) hZ hZc hr z⟩
  have hS := ih m S gS
  have hQx : ∀ z, R z * Q = Q * (ξ (z.1 none) ⊗ₖ S (fun t => z.1 (some t), z.2) :
      Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) := fun z => by
    rw [hRx, Matrix.mul_assoc, hQr, ← Matrix.mul_assoc, hQ0, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
      Matrix.mul_one]
    rfl
  have hQl : ∀ z, Qᴴ * R z = (ξ (z.1 none) ⊗ₖ S (fun t => z.1 (some t), z.2) :
      Matrix (Fin e × Fin m) (Fin e × Fin m) ℂ) * Qᴴ := fun z => by
    calc Qᴴ * R z = Qᴴ * R z * (Q * Qᴴ) := by rw [q2, Matrix.mul_one]
      _ = Qᴴ * (R z * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQx, ← Matrix.mul_assoc, q1, Matrix.one_mul]
  let f : WeilDeligneTheory.Mat m ℂ →+ WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun M => Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ M) * Qᴴ
      map_zero' := by simp
      map_add' := fun x y => by simp [Matrix.mul_add, Matrix.add_mul, Matrix.kronecker_add] }
  have f1 : f 1 = 1 := by
    show Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * Qᴴ = 1
    rw [one_kronecker_one, Matrix.mul_one]
    exact q2
  rw [← f1]
  refine cl_map f ?_ hS
  rintro M ⟨X, k, S', Q', q', hr', hl', rfl⟩
  let Y : HighestWeightModel n := ⟨a, e, ξ, an, hw⟩
  let c := consIndexEquiv Y X (Equiv.refl (∀ τ, Fin (X τ).e))
  let ε : ProductModelIndex (cons Y X) k ≃ Fin e × ProductModelIndex X k := (c.symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let P := Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ Q')
  have eP : P * Pᴴ = f (Q' * Q'ᴴ) := by
    show _ = Q * ((1 : Matrix (Fin e) (Fin e) ℂ) ⊗ₖ (Q' * Q'ᴴ)) * Qᴴ
    simp only [P, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Q, ← mul_kronecker_mul, Matrix.one_mul]
  rw [← eP]
  refine AddSubmonoid.subset_closure (mk (cons Y X) S' ε
    (fun z => ξ (z.1 none) ⊗ₖ TensorProductModelMatrix X S' (fun t => z.1 (some t), z.2)) (fun z => ?_) P ?_ (fun z => ?_) fun z => ?_)
  · ext ⟨u, i⟩ ⟨v, j⟩
    have t := congrFun (congrFun (tt_cons Y X (Equiv.refl (∀ τ, Fin (X τ).e)) z.1) (c.symm u)) (c.symm v)
    have t0 : tt (cons Y X) c z.1 (c.symm u) (c.symm v) = tt (cons Y X) (Equiv.refl _) z.1 u v := by
      simp only [tt, of_apply, Equiv.apply_symm_apply, Equiv.refl_apply]
    rw [t0] at t
    simp only [TensorProductModelMatrix, kroneckerMap_apply, submatrix_apply, t]
    exact mul_assoc _ _ _
  · simp only [P, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, q1, Matrix.one_mul, ← mul_kronecker_mul, q', Matrix.one_mul,
      one_kronecker_one]
  · simp only [P]
    rw [← Matrix.mul_assoc, hQx, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, hr',
      Matrix.one_mul, Matrix.mul_one]
  · simp only [P, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one]
    rw [Matrix.mul_assoc, hQl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, hl',
      Matrix.one_mul, Matrix.mul_one]

theorem one_mem_tensor_decomposition (T : Type) [Fintype T] (stH : H → H) :
    ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ), Ok stH R → 1 ∈ IntertwinerProjectionSums R := by
  refine Fintype.induction_empty_option
    (P := fun T _ => ∀ (d : ℕ) (R : (T → GL (Fin n) ℂ) × H →* WeilDeligneTheory.Mat d ℂ), Ok stH R → 1 ∈ IntertwinerProjectionSums R) ?_ ?_ ?_ T
  · intro α β _ e h
    letI : Fintype α := Fintype.ofEquiv β e.symm
    exact one_mem_intertwinerProjectionSums_of_equiv e h
  · exact fun d R _ => base R
  · intro α _ ih d
    exact red (fun d R h i => opt ih d R h i) d

end ArtinAllFieldsLemmas.ProductGLRepDecomposition
