import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelBoundaryCohomology.EmbeddingStatements
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace BlockSegmentData
variable {Λ V R : Type} [CommRing Λ] [AddCommGroup V] [Module Λ V] [Group R]
structure PartialBlockData (ρ : Representation Λ R V) {σ : ℕ} (s : Fin σ → Module.End Λ V) (m : ℕ) where
  bl : Fin m → Fin σ
  mono : Monotone bl
  φ : MultilinearMap Λ (fun _ : Fin m => V) Λ
  proj : ∀ v, φ (fun j => s (bl j) (v j)) = φ v
  alt : ∀ v i j, i ≠ j → bl i = bl j → v i = v j → φ v = 0
  ξ : R →* Λˣ
  eqv : ∀ r v, φ (fun j => ρ r (v j)) = (ξ r : Λ) * φ v
  v₀ : Fin m → V
  mem : ∀ j, s (bl j) (v₀ j) = v₀ j
  one : φ v₀ = 1
  eig : ∀ (ψ : V [⋀^Fin m]→ₗ[Λ] Λ) r, ψ (fun j => ρ r (v₀ j)) = (ξ r : Λ) * ψ v₀
structure BlockSegment (ρ : Representation Λ R V) {σ : ℕ} (s : Fin σ → Module.End Λ V) (p : ℕ) (x : Fin σ) where
  D : V [⋀^Fin p]→ₗ[Λ] Λ
  χ : R →* Λˣ
  w : Fin p → V
  proj : ∀ v, D (fun j => s x (v j)) = D v
  eqv : ∀ r v, D (fun j => ρ r (v j)) = (χ r : Λ) * D v
  mem : ∀ j, s x (w j) = w j
  one : D w = 1
  eig : ∀ (ψ : V [⋀^Fin p]→ₗ[Λ] Λ) r, ψ (fun j => ρ r (w j)) = (χ r : Λ) * ψ w
variable {ρ : Representation Λ R V} {σ : ℕ} {s : Fin σ → Module.End Λ V}
def PartialBlockData.emptyBlocks : PartialBlockData ρ s 0 where
  bl := Fin.elim0
  mono := fun i => i.elim0
  φ := MultilinearMap.constOfIsEmpty Λ _ 1
  proj := fun _ => rfl
  alt := fun _ i => i.elim0
  ξ := 1
  eqv := fun r v => by simp
  v₀ := Fin.elim0
  mem := fun i => i.elim0
  one := rfl
  eig := fun ψ r => by
    simp only [MonoidHom.one_apply, Units.val_one, one_mul]
    congr 1
    exact Subsingleton.elim _ _
def embSl {p m n : ℕ} (h : n = p + m) : Fin p ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr h.symm)
theorem embSl_inl {p m n : ℕ} (h : n = p + m) (a : Fin p) : (embSl h (Sum.inl a)).val = a.val := by simp [embSl]
theorem embSl_inr {p m n : ℕ} (h : n = p + m) (b : Fin m) : (embSl h (Sum.inr b)).val = p + b.val := by simp [embSl]
def glue {p m n : ℕ} (h : n = p + m) {W : Type} (a : Fin p → W) (b : Fin m → W) (j : Fin n) : W :=
  Sum.elim a b ((embSl h).symm j)
@[simp] theorem glue_inl {p m n : ℕ} (h : n = p + m) {W : Type} (a : Fin p → W) (b : Fin m → W) (i : Fin p) :
    glue h a b (embSl h (Sum.inl i)) = a i := by simp [glue]
@[simp] theorem glue_inr {p m n : ℕ} (h : n = p + m) {W : Type} (a : Fin p → W) (b : Fin m → W) (i : Fin m) :
    glue h a b (embSl h (Sum.inr i)) = b i := by simp [glue]
theorem glue_updateFactorLinear {p m n : ℕ} (h : n = p + m) {W : Type} (a : Fin p → W) (b : Fin m → W) (i : Fin p) (y : W)
    [DecidableEq (Fin p)] [DecidableEq (Fin n)] :
    glue h (Function.update a i y) b = Function.update (glue h a b) (embSl h (Sum.inl i)) y := by
  funext j
  obtain ⟨z, rfl⟩ := (embSl h).surjective j
  rcases z with c | c
  · by_cases e : c = i
    · subst e; simp
    · have : embSl h (Sum.inl c) ≠ embSl h (Sum.inl i) := fun q => e (Sum.inl_injective ((embSl h).injective q))
      simp [Function.update_of_ne e, Function.update_of_ne this]
  · have : embSl h (Sum.inr c) ≠ embSl h (Sum.inl i) := fun q => by simpa using (embSl h).injective q
    simp
theorem glue_overwriteOn {p m n : ℕ} (h : n = p + m) {W : Type} (a : Fin p → W) (b : Fin m → W) (i : Fin m) (y : W)
    [DecidableEq (Fin m)] [DecidableEq (Fin n)] :
    glue h a (Function.update b i y) = Function.update (glue h a b) (embSl h (Sum.inr i)) y := by
  funext j
  obtain ⟨z, rfl⟩ := (embSl h).surjective j
  rcases z with c | c
  · have : embSl h (Sum.inl c) ≠ embSl h (Sum.inr i) := fun q => by simpa using (embSl h).injective q
    simp
  · by_cases e : c = i
    · subst e; simp
    · have : embSl h (Sum.inr c) ≠ embSl h (Sum.inr i) := fun q => e (Sum.inr_injective ((embSl h).injective q))
      simp [Function.update_of_ne e, Function.update_of_ne this]
def fixSecondGroup {p m n : ℕ} (h : n = p + m) (ψ : V [⋀^Fin n]→ₗ[Λ] Λ) (b : Fin m → V) : V [⋀^Fin p]→ₗ[Λ] Λ where
  toFun a := ψ (glue h a b)
  map_update_add' := fun a i x y => by
    classical
    rw [glue_updateFactorLinear, glue_updateFactorLinear, glue_updateFactorLinear, ψ.map_update_add]
  map_update_smul' := fun a i c x => by
    classical
    rw [glue_updateFactorLinear, glue_updateFactorLinear, ψ.map_update_smul]
  map_eq_zero_of_eq' := fun a i j e ne =>
    ψ.map_eq_zero_of_eq (glue h a b) (i := embSl h (Sum.inl i)) (j := embSl h (Sum.inl j)) (by simpa using e)
      (fun q => ne (Sum.inl_injective ((embSl h).injective q)))
def fixFirstGroup {p m n : ℕ} (h : n = p + m) (ψ : V [⋀^Fin n]→ₗ[Λ] Λ) (a : Fin p → V) : V [⋀^Fin m]→ₗ[Λ] Λ where
  toFun b := ψ (glue h a b)
  map_update_add' := fun b i x y => by
    classical
    rw [glue_overwriteOn, glue_overwriteOn, glue_overwriteOn, ψ.map_update_add]
  map_update_smul' := fun b i c x => by
    classical
    rw [glue_overwriteOn, glue_overwriteOn, ψ.map_update_smul]
  map_eq_zero_of_eq' := fun b i j e ne =>
    ψ.map_eq_zero_of_eq (glue h a b) (i := embSl h (Sum.inr i)) (j := embSl h (Sum.inr j)) (by simpa using e)
      (fun q => ne (Sum.inr_injective ((embSl h).injective q)))
def mulForm {p m n : ℕ} (h : n = p + m) (a : MultilinearMap Λ (fun _ : Fin p => V) Λ)
    (b : MultilinearMap Λ (fun _ : Fin m => V) Λ) : MultilinearMap Λ (fun _ : Fin n => V) Λ :=
  ((LinearMap.mul' Λ Λ).compMultilinearMap (a.domCoprod b)).domDomCongr (embSl h)
theorem mulForm_apply {p m n : ℕ} (h : n = p + m) (a : MultilinearMap Λ (fun _ : Fin p => V) Λ)
    (b : MultilinearMap Λ (fun _ : Fin m => V) Λ) (v : Fin n → V) :
    mulForm h a b v = a (fun i => v (embSl h (Sum.inl i))) * b (fun i => v (embSl h (Sum.inr i))) := rfl
def PartialBlockData.cons {p m n : ℕ} {x : Fin σ} (G : BlockSegment ρ s p x) (P : PartialBlockData ρ s m) (hx : ∀ j, x < P.bl j) (h : n = p + m) :
    PartialBlockData ρ s n where
  bl := glue h (fun _ => x) P.bl
  mono := fun i j hij => by
    obtain ⟨y, rfl⟩ := (embSl h).surjective i
    obtain ⟨z, rfl⟩ := (embSl h).surjective j
    rcases y with a | a <;> rcases z with b | b
    · simp
    · simpa using (hx b).le
    · have h1 := embSl_inl h b
      have h2 := embSl_inr h a
      have : (embSl h (Sum.inr a)).val ≤ (embSl h (Sum.inl b)).val := hij
      have := b.2
      omega
    · have h1 := embSl_inr h a
      have h2 := embSl_inr h b
      have h3 : (embSl h (Sum.inr a)).val ≤ (embSl h (Sum.inr b)).val := hij
      simpa using P.mono (show a ≤ b from by rw [Fin.le_def]; omega)
  φ := mulForm h G.D.toMultilinearMap P.φ
  proj := fun v => by
    simp only [mulForm_apply, glue_inl, glue_inr]
    rw [AlternatingMap.coe_multilinearMap, G.proj, P.proj]
  alt := fun v i j ne e ev => by
    obtain ⟨y, rfl⟩ := (embSl h).surjective i
    obtain ⟨z, rfl⟩ := (embSl h).surjective j
    rw [mulForm_apply]
    rcases y with a | a <;> rcases z with b | b
    · rw [AlternatingMap.coe_multilinearMap, G.D.map_eq_zero_of_eq _ (i := a) (j := b) ev
        (fun q => ne (by rw [q])), zero_mul]
    · simp only [glue_inl, glue_inr] at e
      exact absurd e (hx b).ne
    · simp only [glue_inl, glue_inr] at e
      exact absurd e.symm (hx a).ne
    · simp only [glue_inr] at e
      rw [P.alt _ a b (fun q => ne (by rw [q])) e ev, mul_zero]
  ξ := G.χ * P.ξ
  eqv := fun r v => by
    simp only [mulForm_apply, MonoidHom.mul_apply, Units.val_mul]
    rw [AlternatingMap.coe_multilinearMap, G.eqv, P.eqv]
    ring
  v₀ := glue h G.w P.v₀
  mem := fun j => by
    obtain ⟨y, rfl⟩ := (embSl h).surjective j
    rcases y with a | a
    · simpa using G.mem a
    · simpa using P.mem a
  one := by
    simp only [mulForm_apply, glue_inl, glue_inr]
    rw [AlternatingMap.coe_multilinearMap, G.one, P.one, one_mul]
  eig := fun ψ r => by
    have e : (fun j => ρ r (glue h G.w P.v₀ j)) = glue h (fun a => ρ r (G.w a)) (fun b => ρ r (P.v₀ b)) := by
      funext j
      obtain ⟨y, rfl⟩ := (embSl h).surjective j
      rcases y with a | a <;> simp
    rw [e]
    have h1 := G.eig (fixSecondGroup h ψ fun b => ρ r (P.v₀ b)) r
    have h2 := P.eig (fixFirstGroup h ψ G.w) r
    change ψ _ = _ * ψ _ at h1
    change ψ _ = _ * ψ _ at h2
    rw [h1, h2]
    simp only [MonoidHom.mul_apply, Units.val_mul]
    ring
theorem PartialBlockData.cons_φ {p m n : ℕ} {x : Fin σ} (G : BlockSegment ρ s p x) (P : PartialBlockData ρ s m) (hx : ∀ j, x < P.bl j) (h : n = p + m)
    (v : Fin n → V) : (PartialBlockData.cons G P hx h).φ v = G.D (fun i => v (embSl h (Sum.inl i))) * P.φ (fun i => v (embSl h (Sum.inr i))) := rfl
theorem PartialBlockData.cons_ξ {p m n : ℕ} {x : Fin σ} (G : BlockSegment ρ s p x) (P : PartialBlockData ρ s m) (hx : ∀ j, x < P.bl j) (h : n = p + m) :
    (PartialBlockData.cons G P hx h).ξ = G.χ * P.ξ := rfl
theorem PartialBlockData.cons_block_eq_or_exists {p m n : ℕ} {x : Fin σ} (G : BlockSegment ρ s p x) (P : PartialBlockData ρ s m) (hx : ∀ j, x < P.bl j) (h : n = p + m)
    (j : Fin n) : (PartialBlockData.cons G P hx h).bl j = x ∨ ∃ i, (PartialBlockData.cons G P hx h).bl j = P.bl i := by
  obtain ⟨y, rfl⟩ := (embSl h).surjective j
  rcases y with a | a
  · left; exact glue_inl h _ _ a
  · right; exact ⟨a, glue_inr h _ _ a⟩
end BlockSegmentData
end ArithmeticGroupCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace BlockSegmentData
variable {Λ R : Type} [CommRing Λ] [Group R] {k : ℕ}
abbrev TwoByTwoMatrix (Λ : Type) [CommRing Λ] : Type := Matrix (Fin 2) (Fin 2) Λ
abbrev TwoByTwoMatrixTuple (Λ : Type) [CommRing Λ] (k : ℕ) : Type := Fin (k + 1) → Matrix (Fin 2) (Fin 2) Λ
def componentBlock (i : Fin (k + 1)) : Fin (4 + k) := ⟨3 + i.val, by have := i.2; omega⟩
def blkOf (i : Fin (k + 1)) (a b : Fin 2) : Fin (4 + k) :=
  if i.val = 0 then ⟨2 * a.val + b.val, by have := a.2; have := b.2; omega⟩ else componentBlock i
theorem blkOf_ne {i : Fin (k + 1)} (hi : i.val ≠ 0) (a b : Fin 2) : blkOf i a b = componentBlock i := by simp [blkOf, hi]
def blockComponent (t : Fin (4 + k)) : Fin (k + 1) := if h : t.val < 4 then 0 else ⟨t.val - 3, by have := t.2; omega⟩
theorem eq_blockComponent_of_blockOf_eq {i : Fin (k + 1)} {a b : Fin 2} {t : Fin (4 + k)} (h : blkOf i a b = t) : i = blockComponent t := by
  subst h
  have := a.2
  have := b.2
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    subst this
    have h4 : (blkOf (0 : Fin (k + 1)) a b).val < 4 := by simp [blkOf]; omega
    simp [blockComponent, h4]
  · rw [blkOf_ne hi]
    have h4 : ¬ (componentBlock i).val < 4 := by simp only [componentBlock]; omega
    simp only [blockComponent, h4, dite_false]
    apply Fin.ext
    simp [componentBlock]
def sProj (t : Fin (4 + k)) : Module.End Λ (TwoByTwoMatrixTuple Λ k) where
  toFun v := fun i => Matrix.of fun a b => if blkOf i a b = t then v i a b else 0
  map_add' v w := by
    funext i
    ext a b
    by_cases h : blkOf i a b = t <;> simp [h]
  map_smul' c v := by
    funext i
    ext a b
    by_cases h : blkOf i a b = t <;> simp [h]
theorem sProj_apply (t : Fin (4 + k)) (v : TwoByTwoMatrixTuple Λ k) (i : Fin (k + 1)) (a b : Fin 2) :
    sProj t v i a b = if blkOf i a b = t then v i a b else 0 := rfl
theorem sProj_orth : CompleteOrthogonalIdempotents (sProj (Λ := Λ) (k := k)) where
  idem t := by
    refine LinearMap.ext fun v => funext fun i => Matrix.ext fun a b => ?_
    simp only [Module.End.mul_apply, sProj_apply]
    by_cases h : blkOf i a b = t <;> simp [h]
  ortho t u ne := by
    refine LinearMap.ext fun v => funext fun i => Matrix.ext fun a b => ?_
    simp only [Module.End.mul_apply, sProj_apply]
    by_cases h : blkOf i a b = t
    · simp [h]
      intro q; exact absurd q ne
    · simp [h]
  complete := by
    refine LinearMap.ext fun v => funext fun i => Matrix.ext fun a b => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Matrix.sum_apply, sProj_apply]
theorem projection_componentBlock_apply {i : Fin (k + 1)} (hi : i.val ≠ 0) (v : TwoByTwoMatrixTuple Λ k) : sProj (componentBlock i) v i = v i := by
  ext a b
  simp [sProj_apply, blkOf_ne hi]
theorem sProj_comp {i : Fin (k + 1)} (hi : i.val ≠ 0) {t : Fin (4 + k)} (ht : componentBlock i ≠ t) (v : TwoByTwoMatrixTuple Λ k) : sProj t v i = 0 := by
  ext a b
  simp [sProj_apply, blkOf_ne hi, ht]
def fLin (a b : TwoByTwoMatrix Λ) : TwoByTwoMatrix Λ →ₗ[Λ] TwoByTwoMatrix Λ where
  toFun X := a * X * b
  map_add' X Y := by simp [mul_add, add_mul]
  map_smul' c X := by simp
theorem fLin_apply (a b X : TwoByTwoMatrix Λ) : fLin a b X = a * X * b := rfl
def matrixTupleRep₂ (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) : Representation Λ R (TwoByTwoMatrixTuple Λ k) where
  toFun r :=
    { toFun := fun v i => fLin (A r i).val (D r i)⁻¹.val (v i)
      map_add' := fun v w => by funext i; simp
      map_smul' := fun c v => by funext i; simp }
  map_one' := by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [fLin_apply]
  map_mul' := fun r r' => by
    refine LinearMap.ext fun v => funext fun i => ?_
    simp [fLin_apply, Matrix.mul_assoc]
theorem matrixTupleRep_apply₂ (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (r : R) (v : TwoByTwoMatrixTuple Λ k) (i : Fin (k + 1)) :
    matrixTupleRep₂ A D r v i = (A r i).val * v i * (D r i)⁻¹.val := rfl
theorem matrixTupleRep_apply_zero (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (h : ∀ r, A r 0 = 1 ∧ D r 0 = 1) (r : R) (v : TwoByTwoMatrixTuple Λ k) :
    matrixTupleRep₂ A D r v 0 = v 0 := by
  simp [matrixTupleRep_apply₂, (h r).1, (h r).2]
theorem sProj_comm (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (h : ∀ r, A r 0 = 1 ∧ D r 0 = 1) (t : Fin (4 + k)) (r : R) :
    sProj t * matrixTupleRep₂ A D r = matrixTupleRep₂ A D r * sProj t := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [Module.End.mul_apply]
  by_cases hi : i.val = 0
  · have : i = 0 := Fin.ext hi
    subst this
    rw [matrixTupleRep_apply_zero A D h]
    ext a b
    rw [sProj_apply, sProj_apply, matrixTupleRep_apply_zero A D h]
  · by_cases ht : componentBlock i = t
    · subst ht
      rw [projection_componentBlock_apply hi, matrixTupleRep_apply₂, matrixTupleRep_apply₂, projection_componentBlock_apply hi]
    · rw [sProj_comp hi ht, matrixTupleRep_apply₂, sProj_comp hi ht]
      simp
def cfE : TwoByTwoMatrix Λ ≃ₗ[Λ] (Fin 4 → Λ) where
  toFun X := ![X 0 0, X 0 1, X 1 0, X 1 1]
  invFun c := !![c 0, c 1; c 2, c 3]
  map_add' X Y := by ext q; fin_cases q <;> simp
  map_smul' c X := by ext q; fin_cases q <;> simp
  left_inv X := by ext a b; fin_cases a <;> fin_cases b <;> simp
  right_inv c := by ext q; fin_cases q <;> simp
def bsE : Module.Basis (Fin 4) Λ (TwoByTwoMatrix Λ) := Module.Basis.ofEquivFun cfE
theorem sProj_four (t : Fin (4 + k)) : ∃ e : Fin 4 → TwoByTwoMatrixTuple Λ k, LinearMap.range (sProj t) = Submodule.span Λ (Set.range e) := by
  classical
  let L : TwoByTwoMatrix Λ →ₗ[Λ] TwoByTwoMatrixTuple Λ k := (sProj t).comp (LinearMap.single Λ (fun _ => TwoByTwoMatrix Λ) (blockComponent t))
  refine ⟨fun q => L (bsE q), le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩
    have e1 : sProj t v = L (v (blockComponent t)) := by
      refine funext fun i => Matrix.ext fun a b => ?_
      simp only [L, LinearMap.comp_apply, sProj_apply, LinearMap.single_apply]
      by_cases h : blkOf i a b = t
      · have := eq_blockComponent_of_blockOf_eq h
        subst this
        simp
      · simp [h]
    rw [e1, ← bsE.sum_repr (v (blockComponent t)), map_sum]
    exact Submodule.sum_mem _ fun q _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact ⟨_, rfl⟩
end BlockSegmentData
end ArithmeticGroupCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace BlockSegmentData
variable {Λ R : Type} [CommRing Λ] [Group R] {k : ℕ}
theorem matrixUnitBasis_repr (X : TwoByTwoMatrix Λ) (q : Fin 4) : bsE.repr X q = cfE X q := rfl
theorem matrixUnitBasis_zero : (bsE 0 : TwoByTwoMatrix Λ) = !![1, 0; 0, 0] := by simp [bsE, cfE]
theorem matrixUnitBasis_one : (bsE 1 : TwoByTwoMatrix Λ) = !![0, 1; 0, 0] := by simp [bsE, cfE]
theorem matrixUnitBasis_two : (bsE 2 : TwoByTwoMatrix Λ) = !![0, 0; 1, 0] := by simp [bsE, cfE]
theorem matrixUnitBasis_three : (bsE 3 : TwoByTwoMatrix Λ) = !![0, 0; 0, 1] := by simp [bsE, cfE]
theorem toMatrix_leftRightMul (a b : TwoByTwoMatrix Λ) : LinearMap.toMatrix bsE bsE (fLin a b) = Matrix.of ![
    ![a 0 0 * b 0 0, a 0 0 * b 1 0, a 0 1 * b 0 0, a 0 1 * b 1 0],
    ![a 0 0 * b 0 1, a 0 0 * b 1 1, a 0 1 * b 0 1, a 0 1 * b 1 1],
    ![a 1 0 * b 0 0, a 1 0 * b 1 0, a 1 1 * b 0 0, a 1 1 * b 1 0],
    ![a 1 0 * b 0 1, a 1 0 * b 1 1, a 1 1 * b 0 1, a 1 1 * b 1 1]] := by
  ext i j
  rw [LinearMap.toMatrix_apply, matrixUnitBasis_repr]
  fin_cases j
  · show cfE (fLin a b (bsE 0)) i = _
    rw [matrixUnitBasis_zero]
    fin_cases i <;> simp [fLin_apply, cfE, Matrix.mul_apply, Fin.sum_univ_two]
  · show cfE (fLin a b (bsE 1)) i = _
    rw [matrixUnitBasis_one]
    fin_cases i <;> simp [fLin_apply, cfE, Matrix.mul_apply, Fin.sum_univ_two]
  · show cfE (fLin a b (bsE 2)) i = _
    rw [matrixUnitBasis_two]
    fin_cases i <;> simp [fLin_apply, cfE, Matrix.mul_apply, Fin.sum_univ_two]
  · show cfE (fLin a b (bsE 3)) i = _
    rw [matrixUnitBasis_three]
    fin_cases i <;> simp [fLin_apply, cfE, Matrix.mul_apply, Fin.sum_univ_two]
theorem det_leftRightMul (a b : TwoByTwoMatrix Λ) : LinearMap.det (fLin a b) = a.det ^ 2 * b.det ^ 2 := by
  rw [← LinearMap.det_toMatrix bsE, toMatrix_leftRightMul, Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.det_fin_two, Matrix.submatrix_apply]
  simp [Fin.succAbove]
  ring
def blockComponentDet (A : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (i : Fin (k + 1)) : R →* Λˣ :=
  Matrix.GeneralLinearGroup.det.comp ((Pi.evalMonoidHom _ i).comp A)
def componentDetCharacter (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (i : Fin (k + 1)) : R →* Λˣ :=
  (blockComponentDet A i * (blockComponentDet D i)⁻¹) * (blockComponentDet A i * (blockComponentDet D i)⁻¹)
theorem componentDetCharacter_val (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (i : Fin (k + 1)) (r : R) :
    (componentDetCharacter A D i r : Λ) = ((A r i).val.det * (D r i)⁻¹.val.det) ^ 2 := by
  have h : ((blockComponentDet D i r)⁻¹ : Λˣ) = Matrix.GeneralLinearGroup.det (D r i)⁻¹ := by simp [blockComponentDet, map_inv]
  have h2 : blockComponentDet A i r = Matrix.GeneralLinearGroup.det (A r i) := rfl
  simp only [componentDetCharacter, MonoidHom.mul_apply, MonoidHom.inv_apply, h, h2, Units.val_mul,
    Matrix.GeneralLinearGroup.val_det_apply]
  ring
theorem det_leftRightMul_eq_componentDetCharacter (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (i : Fin (k + 1)) (r : R) :
    LinearMap.det (fLin (A r i).val (D r i)⁻¹.val) = (componentDetCharacter A D i r : Λ) := by
  rw [det_leftRightMul, componentDetCharacter_val, mul_pow]
theorem matrixTupleRep_single₂ (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (r : R) (i : Fin (k + 1)) (X : TwoByTwoMatrix Λ) :
    matrixTupleRep₂ A D r (Pi.single i X) = Pi.single i (fLin (A r i).val (D r i)⁻¹.val X) := by
  funext j
  by_cases e : j = i
  · subst e
    simp [matrixTupleRep_apply₂, fLin_apply]
  · simp [matrixTupleRep_apply₂, Pi.single_eq_of_ne e]
def determinantSegment (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (i : Fin (k + 1)) (hi : i.val ≠ 0) :
    BlockSegment (matrixTupleRep₂ A D) (sProj (Λ := Λ) (k := k)) 4 (componentBlock i) where
  D := (bsE (Λ := Λ)).det.compLinearMap (LinearMap.proj i)
  χ := componentDetCharacter A D i
  w := fun q => Pi.single i (bsE q)
  proj := fun v => by simp [projection_componentBlock_apply hi]
  eqv := fun r v => by
    have := (bsE (Λ := Λ)).det_comp (fLin (A r i).val (D r i)⁻¹.val) (fun j => v j i)
    rw [det_leftRightMul_eq_componentDetCharacter] at this
    exact this
  mem := fun q => by
    funext j
    by_cases e : j = i
    · subst e
      exact projection_componentBlock_apply hi _
    · ext a b
      rw [sProj_apply]
      simp [Pi.single_eq_of_ne e]
  one := by
    simp
    exact (bsE (Λ := Λ)).det_self
  eig := fun ψ r => by
    have e1 := AlternatingMap.eq_smul_basis_det (bsE (Λ := Λ)) (ψ.compLinearMap (LinearMap.single Λ (fun _ => TwoByTwoMatrix Λ) i))
    have e2 : ψ (fun q => Pi.single i (fLin (A r i).val (D r i)⁻¹.val (bsE q))) = ψ (fun q => Pi.single i (bsE q)) *
        (bsE (Λ := Λ)).det (fun q => fLin (A r i).val (D r i)⁻¹.val (bsE q)) :=
      DFunLike.congr_fun e1 (fun q => fLin (A r i).val (D r i)⁻¹.val (bsE q))
    have e3 : (bsE (Λ := Λ)).det (fun q => fLin (A r i).val (D r i)⁻¹.val (bsE q)) = (componentDetCharacter A D i r : Λ) := by
      have := (bsE (Λ := Λ)).det_comp (fLin (A r i).val (D r i)⁻¹.val) bsE
      rw [det_leftRightMul_eq_componentDetCharacter, (bsE (Λ := Λ)).det_self, mul_one] at this
      simpa [Function.comp_def] using this
    simp only [matrixTupleRep_single₂]
    rw [e2, e3, mul_comm]
end BlockSegmentData
end ArithmeticGroupCohomology
end
end
section
open Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace BlockSegmentData
variable {Λ R : Type} [CommRing Λ] [Group R] {k : ℕ}
def scaledEntryForm (a b : Fin 2) (c : Λ) : TwoByTwoMatrixTuple Λ k →ₗ[Λ] Λ where
  toFun v := c * v 0 a b
  map_add' v w := by simp [mul_add]
  map_smul' e v := by simp; ring
theorem scaledEntryForm_apply (a b : Fin 2) (c : Λ) (v : TwoByTwoMatrixTuple Λ k) : scaledEntryForm a b c v = c * v 0 a b := rfl
theorem blkOf_zero_inj {a b a' b' : Fin 2} (h : blkOf (0 : Fin (k + 1)) a' b' = blkOf 0 a b) : a' = a ∧ b' = b := by
  have := congrArg Fin.val h
  simp only [blkOf, Fin.val_zero, if_true] at this
  have := a.2; have := b.2; have := a'.2; have := b'.2
  constructor <;> apply Fin.ext <;> omega
def coordinateSegment (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (hAD : ∀ r, A r 0 = 1 ∧ D r 0 = 1) (a b : Fin 2) (c : Λ)
    (hc : c * c = 1) : BlockSegment (matrixTupleRep₂ A D) (sProj (Λ := Λ) (k := k)) 1 (blkOf 0 a b) where
  D := AlternatingMap.ofSubsingleton Λ (TwoByTwoMatrixTuple Λ k) Λ 0 (scaledEntryForm a b c)
  χ := 1
  w := fun _ => Pi.single 0 (Matrix.single a b c)
  proj := fun v => by simp [scaledEntryForm_apply, sProj_apply]
  eqv := fun r v => by simp [scaledEntryForm_apply, matrixTupleRep_apply_zero A D hAD]
  mem := fun _ => by
    funext i
    ext a' b'
    rw [sProj_apply]
    by_cases h : blkOf i a' b' = blkOf 0 a b
    · simp [h]
    · by_cases e : i = 0
      · subst e
        have : ¬ (a = a' ∧ b = b') := by
          rintro ⟨rfl, rfl⟩
          exact h rfl
        simp [h, this]
      · simp [h, Pi.single_eq_of_ne e]
  one := by simp [scaledEntryForm_apply, hc]
  eig := fun ψ r => by
    have : (fun _ : Fin 1 => matrixTupleRep₂ A D r (Pi.single 0 (Matrix.single a b c) : TwoByTwoMatrixTuple Λ k)) =
        fun _ => (Pi.single 0 (Matrix.single a b c) : TwoByTwoMatrixTuple Λ k) := by
      funext _
      rw [matrixTupleRep_single₂]
      simp [fLin_apply, (hAD r).1, (hAD r).2]
    rw [this]
    simp
theorem coordinateSegment_form_apply (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (hAD : ∀ r, A r 0 = 1 ∧ D r 0 = 1) (a b : Fin 2) (c : Λ)
    (hc : c * c = 1) (u : Fin 1 → TwoByTwoMatrixTuple Λ k) : (coordinateSegment A D hAD a b c hc).D u = c * u 0 0 a b := rfl
theorem exists_preBlocks (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (Js : Finset (Fin (k + 1))) :
    0 ∉ Js → ∀ m, m = 4 * Js.card → ∃ P : PartialBlockData (matrixTupleRep₂ A D) (sProj (Λ := Λ) (k := k)) m, (∀ j, ∃ i ∈ Js, P.bl j = componentBlock i) ∧
      ∀ r, (P.ξ r : Λ) = ∏ i ∈ Js, ((A r i).val.det * (D r i)⁻¹.val.det) ^ 2 := by
  induction Js using Finset.induction_on_min with
  | empty =>
    intro _ m hm
    simp only [Finset.card_empty, mul_zero] at hm
    subst hm
    exact ⟨PartialBlockData.emptyBlocks, fun j => j.elim0, fun r => by simp [PartialBlockData.emptyBlocks]⟩
  | insert a s ha ih =>
    intro h0 m hm
    have has : a ∉ s := fun q => lt_irrefl a (ha a q)
    have hs0 : (0 : Fin (k + 1)) ∉ s := fun q => h0 (Finset.mem_insert_of_mem q)
    have ha0 : a.val ≠ 0 := fun q => h0 (by
      have : a = 0 := Fin.ext q
      rw [← this]
      exact Finset.mem_insert_self _ _)
    obtain ⟨P, hP, hξ⟩ := ih hs0 _ rfl
    have hx : ∀ j, componentBlock a < P.bl j := fun j => by
      obtain ⟨i, hi, e⟩ := hP j
      rw [e, Fin.lt_def]
      have := Fin.lt_def.1 (ha i hi)
      simp only [componentBlock]
      omega
    have hm' : m = 4 + 4 * s.card := by rw [hm, Finset.card_insert_of_notMem has]; ring
    refine ⟨PartialBlockData.cons (determinantSegment A D a ha0) P hx hm', fun j => ?_, fun r => ?_⟩
    · rcases PartialBlockData.cons_block_eq_or_exists (determinantSegment A D a ha0) P hx hm' j with e | ⟨i, e⟩
      · exact ⟨a, Finset.mem_insert_self _ _, e⟩
      · obtain ⟨i', hi', e'⟩ := hP i
        exact ⟨i', Finset.mem_insert_of_mem hi', e.trans e'⟩
    · rw [PartialBlockData.cons_ξ, MonoidHom.mul_apply, Units.val_mul, hξ, Finset.prod_insert has]
      congr 1
      exact componentDetCharacter_val A D a r
theorem exC (A D : R →* (Fin (k + 1) → GL (Fin 2) Λ)) (hAD : ∀ r, A r 0 = 1 ∧ D r 0 = 1) {m₀ : ℕ}
    (P₀ : PartialBlockData (matrixTupleRep₂ A D) (sProj (Λ := Λ) (k := k)) m₀) (hP : ∀ j, 4 ≤ (P₀.bl j).val) :
    ∀ t a : ℕ, a + t ≤ 4 → ∃ P : PartialBlockData (matrixTupleRep₂ A D) (sProj (Λ := Λ) (k := k)) (m₀ + t), (∀ j, a ≤ (P.bl j).val) ∧ P.ξ = P₀.ξ := by
  intro t
  induction t with
  | zero => exact fun a ha => ⟨P₀, fun j => by have := hP j; omega, rfl⟩
  | succ t ih =>
    intro a ha
    obtain ⟨P, hlo, hξ⟩ := ih (a + 1) (by omega)
    let aF : Fin 2 := ⟨a / 2, by omega⟩
    let bF : Fin 2 := ⟨a % 2, by omega⟩
    have hv : (blkOf (0 : Fin (k + 1)) aF bF).val = a := by
      simp only [blkOf, Fin.val_zero, if_true, aF, bF]
      omega
    have hx : ∀ j, blkOf (0 : Fin (k + 1)) aF bF < P.bl j := fun j => by
      rw [Fin.lt_def, hv]
      exact hlo j
    have hn : m₀ + (t + 1) = 1 + (m₀ + t) := by omega
    refine ⟨PartialBlockData.cons (coordinateSegment A D hAD aF bF 1 (by simp)) P hx hn, fun j => ?_, ?_⟩
    · rcases PartialBlockData.cons_block_eq_or_exists (coordinateSegment A D hAD aF bF 1 (by simp)) P hx hn j with e | ⟨i, e⟩
      · rw [e, hv]
      · rw [e]
        have := hlo i
        omega
    · rw [PartialBlockData.cons_ξ, hξ]
      exact one_mul P₀.ξ
def PartialBlockData.toBlocks {V : Type} [AddCommGroup V] [Module Λ V] {ρ : Representation Λ R V} {σ m : ℕ}
    {s : Fin σ → Module.End Λ V} (P : PartialBlockData ρ s m) (orth : CompleteOrthogonalIdempotents s)
    (comm : ∀ i r, s i * ρ r = ρ r * s i) (four : ∀ i, ∃ e : Fin 4 → V, LinearMap.range (s i) = Submodule.span Λ (Set.range e))
    (six : IsUnit (6 : Λ)) : Blocks Λ V R m where
  ρ := ρ
  σ := σ
  s := s
  orth := orth
  comm := comm
  four := four
  six := six
  bl := P.bl
  mono := P.mono
  φ := P.φ
  proj := P.proj
  alt := P.alt
  ξ := P.ξ
  eqv := P.eqv
  v₀ := P.v₀
  mem := P.mem
  one := P.one
  eig := P.eig
end BlockSegmentData
end ArithmeticGroupCohomology
end
end
