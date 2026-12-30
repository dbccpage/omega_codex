import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DeformedFamily
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants

open scoped TensorProduct Matrix

set_option linter.unusedSectionVars false

namespace ArtinAllFieldsProofs.BoundedSuccessiveApproximation
open PadicHodge PadicHodge.Ab

section
variable {B D : Type} [CommRing B] [CommRing D] {S : Ab B D} {n : ℕ}

theorem exists_bound {h c : ℕ} (hc : ∀ a, ∀ y ∈ S.G h a, ∃ x ∈ S.F (a - c), S.φ x = S.π ^ h * x ∧
    S.ξ ^ h ∣ S.ι x - y) (P Q y₀ : Matrix (Fin n) (Fin n) D) (hQP : Q * P = S.ξ ^ h • 1) {bP bQ b0 m s : ℤ}
    (hP : S.HasEntriesInLattice h bP P) (hQ : S.HasEntriesInLattice (2 * h) bQ Q) (h0 : S.HasEntriesInLattice h b0 y₀) (m1 : c + 2 * h - bQ - bP + 1 ≤ m)
    (m2 : s + c - bP - b0 ≤ m) {η : Matrix (Fin n) (Fin n) D} (hη : S.HasEntriesInLattice h m η) :
    ∃ (N : Matrix (Fin n) (Fin n) B) (z v : Matrix (Fin n) (Fin n) D),
      S.HasEntriesInFiltration s N ∧ N.map S.φ = S.π ^ h • N ∧ Q * N.map S.ι = S.ξ ^ h • z ∧
      N.map S.ι + P * η * (y₀ + z) = S.ξ ^ h • v := by
  have hη1 := hη.mono le_rfl m1
  have hη2 := hη.mono le_rfl m2
  have hq : ∀ z, Q * (P * η * z) = S.ξ ^ h • (η * z) := fun z => by
    rw [Matrix.mul_assoc P, ← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.one_mul]
  let St : ℕ → Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) D → Prop := fun k x =>
    x.1.map S.φ = S.π ^ h • x.1 ∧ Q * x.1.map S.ι = S.ξ ^ h • x.2 ∧
      S.HasEntriesInLattice h (s + c + k) (x.1.map S.ι + P * η * (y₀ + x.2))
  have st0 : St 0 (0, 0) := ⟨by simp, by simp, by
    simpa using ((hP.mul hη2).mul h0).mono le_rfl (by omega)⟩
  have nxt : ∀ k x, St k x → ∃ x', St (k + 1) x' ∧ S.HasEntriesInFiltration (s + k) (x'.1 - x.1) := by
    rintro k ⟨N, z⟩ ⟨a1, a2, a3⟩
    obtain ⟨N', z', v, b1, b2, b3, b4, b5⟩ := step hc hQ _ _ (z + η * (y₀ + z)) a3
      (by rw [Matrix.mul_add, a2, hq, smul_add])
    refine ⟨(N + N', z + z'), ⟨?_, ?_, ?_⟩, fun i j => ?_⟩
    · simp only [Matrix.map_add _ (map_add _), a1, b2, smul_add]
    · simp only [Matrix.map_add _ (map_add _), Matrix.mul_add, a2, b4, smul_add]
    · have : (N + N').map S.ι + P * η * (y₀ + (z + z')) = S.ξ ^ h • v + P * η * z' := by
        rw [← b3, Matrix.map_add _ (map_add _)]; simp only [Matrix.mul_add]; abel
      simp only [this]
      exact (HasEntriesInLattice.xi _ _ _).add (((hP.mul hη1).mul b5).mono le_rfl (by push_cast; omega))
    · simpa using S.Fmono (by omega) (b1 i j)
  choose! f hf1 hf2 using nxt
  let x : ℕ → Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) D := fun k =>
    Nat.rec (motive := fun _ => _ × _) (0, 0) (fun k y => f k y) k
  have hx : ∀ k, St k (x k) := fun k => Nat.rec st0 (fun k ih => hf1 k _ ih) k
  choose L hL using fun i j => S.complete s (fun k => (x k).1 i j) fun k => hf2 k _ (hx k) i j
  have hL' : ∀ k : ℕ, S.HasEntriesInFiltration (s + k) (Matrix.of L - (x k).1) := fun k i j => hL i j k
  have hι : ∀ k, (Matrix.of L).map S.ι = (x k).1.map S.ι + (Matrix.of L - (x k).1).map S.ι :=
    fun k => by rw [← Matrix.map_add _ (map_add _), add_sub_cancel]
  obtain ⟨z, hz⟩ := eq_xi_pow_smul_of_hasEntriesInLattice (S := S) h (bQ + (s - h)) (Q * (Matrix.of L).map S.ι) fun k => by
    rw [hι k, Matrix.mul_add, (hx k).2.1]
    exact (HasEntriesInLattice.xi _ _ _).add (((hQ.mono (by omega) le_rfl).mul ((hL' k).iota h)).mono le_rfl (by omega))
  have hz' : ∀ k : ℕ, S.HasEntriesInLattice h (bQ + (s + k - (2 * h : ℕ))) (z - (x k).2) := fun k i j => by
    have := hQ.mul ((hL' k).iota (2 * h)) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.mul_sub, hz, (hx k).2.1, ← smul_sub] at this
    exact S.div h _ _ this
  obtain ⟨v, hv⟩ := eq_xi_pow_smul_of_hasEntriesInLattice (S := S) h (s - h) ((Matrix.of L).map S.ι + P * η * (y₀ + z)) fun k => by
    have : (Matrix.of L).map S.ι + P * η * (y₀ + z) = ((x k).1.map S.ι + P * η * (y₀ + (x k).2)) +
        ((Matrix.of L - (x k).1).map S.ι + P * η * (z - (x k).2)) := by
      rw [hι k]; simp only [Matrix.mul_add, Matrix.mul_sub, ← hι k]; rw [hι k]; abel
    rw [this]
    exact ((hx k).2.2.mono le_rfl (by omega)).add ((((hL' k).iota h).mono le_rfl (by omega)).add
      (((hP.mul hη1).mul (hz' k)).mono le_rfl (by push_cast; omega)))
  refine ⟨Matrix.of L, z, v, fun i j => by simpa [x] using hL i j 0, Matrix.ext fun i j => ?_, hz, hv⟩
  refine sub_eq_zero.1 (S.sepB s _ fun k => ?_)
  have e := congrFun (congrFun (hx k).1 i) j
  have hp : ∀ (m : ℕ) y, y ∈ S.F (s + k) → S.π ^ m * y ∈ S.F (s + k) := fun m y hy => by
    induction m with
    | zero => simpa using hy
    | succ m ih => rw [pow_succ', mul_assoc]; exact S.πF ih
  have := sub_mem (S.φF (hL i j k)) (hp h _ (hL i j k))
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at e ⊢
  convert this using 1
  rw [map_sub, e]; ring

end

section
variable {T : Type} [CommRing T]

theorem det_near (G : ℤ → AddSubgroup T) (one : (1 : T) ∈ G 0)
    (mul : ∀ {a b x y}, x ∈ G a → y ∈ G b → x * y ∈ G (a + b)) {κ : Type} [Fintype κ] [DecidableEq κ]
    {X W : Matrix κ κ T} {b : ℤ} (hX : ∀ i l, X i l ∈ G 0) (hb : G b ≤ G 0) (hW : ∀ i l, W i l ∈ G b) :
    (X + W).det - X.det ∈ G b := by
  have key : ∀ (σ : Equiv.Perm κ) (u : Finset κ),
      ∏ i ∈ u, X (σ i) i ∈ G 0 ∧ ∏ i ∈ u, (X + W) (σ i) i - ∏ i ∈ u, X (σ i) i ∈ G b := by
    intro σ u
    induction u using Finset.induction_on with
    | empty => simp [one]
    | @insert a u ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine ⟨by simpa using mul (hX _ _) ih.1, ?_⟩
      have h1 : (X + W) (σ a) a ∈ G 0 := add_mem (hX _ _) (hb (hW _ _))
      have h2 := add_mem (by simpa using mul h1 ih.2 : _ ∈ G b) (by simpa using mul (hW (σ a) a) ih.1 : _ ∈ G b)
      convert h2 using 1
      simp only [Matrix.add_apply]; ring
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  exact sum_mem fun σ _ => by
    rw [← smul_sub, Units.smul_def]; exact zsmul_mem (key σ _).2 _

end

noncomputable section
variable {R B D O : Type} [CommRing R] [CommRing B] [CommRing D] [CommRing O] [Algebra R B] [Algebra R D]
  [Algebra R O] {κ : Type} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ R O)

def tensorBasisCoord (X : Type) [CommRing X] [Algebra R X] (x : X ⊗[R] O) (i : κ) : X :=
  (Algebra.TensorProduct.basis X b).repr x i

variable {X Y : Type} [CommRing X] [Algebra R X] [CommRing Y] [Algebra R Y]

theorem tensorCoord_tmul (x : X) (o : O) (i : κ) : tensorBasisCoord b X (x ⊗ₜ o) i = b.repr o i • x := by
  simp [tensorBasisCoord, Algebra.smul_def, mul_comm]
theorem tensorCoord_add (x y : X ⊗[R] O) (i : κ) : tensorBasisCoord b X (x + y) i = tensorBasisCoord b X x i + tensorBasisCoord b X y i := by simp [tensorBasisCoord]
theorem tensorCoord_zero (i : κ) : tensorBasisCoord b X (0 : X ⊗[R] O) i = 0 := by simp [tensorBasisCoord]
theorem tensorCoord_neg (x : X ⊗[R] O) (i : κ) : tensorBasisCoord b X (-x) i = -tensorBasisCoord b X x i := by simp [tensorBasisCoord]
theorem tensorCoord_sub (x y : X ⊗[R] O) (i : κ) : tensorBasisCoord b X (x - y) i = tensorBasisCoord b X x i - tensorBasisCoord b X y i := by simp [tensorBasisCoord]
theorem tensorCoord_sum {ι : Type} (u : Finset ι) (f : ι → X ⊗[R] O) (i : κ) :
    tensorBasisCoord b X (∑ l ∈ u, f l) i = ∑ l ∈ u, tensorBasisCoord b X (f l) i := by simp [tensorBasisCoord]
theorem coord_algebraMap_mul (a : X) (x : X ⊗[R] O) (i : κ) : tensorBasisCoord b X (algebraMap X _ a * x) i = a * tensorBasisCoord b X x i := by
  rw [← Algebra.smul_def]; simp [tensorBasisCoord]
theorem ext_of_coord_eq {x y : X ⊗[R] O} (h : ∀ i, tensorBasisCoord b X x i = tensorBasisCoord b X y i) : x = y :=
  (Algebra.TensorProduct.basis X b).repr.injective (Finsupp.ext h)
theorem sum_coord_tmul_basis (x : X ⊗[R] O) : ∑ i, tensorBasisCoord b X x i ⊗ₜ[R] b i = x := by
  conv_rhs => rw [← (Algebra.TensorProduct.basis X b).sum_repr x]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [tensorBasisCoord, Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul']
theorem exists_tensorCoord_eq (f : κ → X) : ∃ x, ∀ i, tensorBasisCoord b X x i = f i :=
  ⟨(Algebra.TensorProduct.basis X b).equivFun.symm f, fun i =>
    congrFun ((Algebra.TensorProduct.basis X b).equivFun.apply_symm_apply f) i⟩

abbrev baseChangeAlgHom₂ (f : X →ₐ[R] Y) : X ⊗[R] O →ₐ[R] Y ⊗[R] O := Algebra.TensorProduct.map f (AlgHom.id R O)

theorem tensorCoord_baseChangeAlgHom (f : X →ₐ[R] Y) (x : X ⊗[R] O) (i : κ) : tensorBasisCoord b Y (baseChangeAlgHom₂ f x) i = f (tensorBasisCoord b X x i) := by
  induction x with
  | zero => simp [tensorCoord_zero]
  | tmul a o => simp [tensorCoord_tmul]
  | add a c ha hc => simp [tensorCoord_add, ha, hc]

theorem coord_mul_mem {Ga Gb Gc : AddSubgroup X} (mul : ∀ x ∈ Ga, ∀ y ∈ Gb, x * y ∈ Gc)
    (smul : ∀ (r : R), ∀ x ∈ Gc, r • x ∈ Gc) {x y : X ⊗[R] O} (hx : ∀ i, tensorBasisCoord b X x i ∈ Ga)
    (hy : ∀ i, tensorBasisCoord b X y i ∈ Gb) (k : κ) : tensorBasisCoord b X (x * y) k ∈ Gc := by
  rw [← sum_coord_tmul_basis b x, ← sum_coord_tmul_basis b y, Finset.sum_mul_sum, tensorCoord_sum]
  refine sum_mem fun i _ => ?_
  rw [tensorCoord_sum]
  refine sum_mem fun l _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, tensorCoord_tmul]
  exact smul _ _ (mul _ (hx i) _ (hy l))

def coordSubgroup (G : AddSubgroup X) : AddSubgroup (X ⊗[R] O) where
  carrier := {x | ∀ i, tensorBasisCoord b X x i ∈ G}
  zero_mem' := fun i => by simp [tensorCoord_zero]
  add_mem' := fun hx hy i => by rw [tensorCoord_add]; exact add_mem (hx i) (hy i)
  neg_mem' := fun hx i => by rw [tensorCoord_neg]; exact neg_mem (hx i)

theorem one_coordSubgroup {G : AddSubgroup X} (one : (1 : X) ∈ G) (smul : ∀ (r : R), ∀ x ∈ G, r • x ∈ G) :
    (1 : X ⊗[R] O) ∈ coordSubgroup b G := fun i => by
  rw [Algebra.TensorProduct.one_def, tensorCoord_tmul]; exact smul _ _ one

theorem isUnit_near (G : ℤ → AddSubgroup X) (one : (1 : X) ∈ G 0)
    (mul : ∀ {a b x y}, x ∈ G a → y ∈ G b → x * y ∈ G (a + b)) (h10 : G 1 ≤ G 0)
    (smul : ∀ a (r : R), ∀ x ∈ G a, r • x ∈ G a) (unit : ∀ x, x - 1 ∈ G 1 → IsUnit x)
    {x : X ⊗[R] O} (hx : x - 1 ∈ coordSubgroup b (G 1)) : IsUnit x := by
  let B' := Algebra.TensorProduct.basis X b
  let M := Algebra.leftMulMatrix B' x
  have hW : ∀ i l, (M - 1) i l ∈ G 1 := by
    intro i l
    have e : (M - 1) i l = tensorBasisCoord b X ((x - 1) * B' l) i := by
      rw [sub_mul, one_mul, tensorCoord_sub]
      simp [M, tensorBasisCoord, B', Algebra.leftMulMatrix_eq_repr_mul, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [e]
    refine coord_mul_mem b (Gb := G 0) (fun a ha c hc => by simpa using mul ha hc) (smul 1) hx (fun q => ?_) i
    simp only [B', Algebra.TensorProduct.basis_apply, tensorCoord_tmul]
    exact smul 0 _ _ one
  have hd : IsUnit M.det := by
    refine unit _ ?_
    simpa using det_near G one mul (X := 1) (W := M - 1) (b := 1)
      (fun i l => by rw [Matrix.one_apply]; split_ifs; exacts [one, zero_mem _]) h10 hW
  refine isUnit_iff_exists_inv.2 ⟨B'.equivFun.symm (M⁻¹ *ᵥ B'.equivFun 1), B'.equivFun.injective ?_⟩
  have := Algebra.leftMulMatrix_mulVec_repr B' x (B'.equivFun.symm (M⁻¹ *ᵥ B'.equivFun 1))
  refine Eq.trans this.symm ?_
  show M *ᵥ B'.equivFun (B'.equivFun.symm _) = _
  rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]

variable (S : Ab B D)

structure Lin : Prop where
  ι : ∀ r : R, S.ι (algebraMap R B r) = algebraMap R D r
  φ : ∀ r : R, S.φ (algebraMap R B r) = algebraMap R B r
  Fsmul : ∀ a (r : R), ∀ x ∈ S.F a, r • x ∈ S.F a
  Gsmul : ∀ k a (r : R), ∀ x ∈ S.G k a, r • x ∈ S.G k a

variable {S}

def Lin.ιA (H : Lin (R := R) S) : B →ₐ[R] D := { S.ι with commutes' := H.ι }
def Lin.φA (H : Lin (R := R) S) : B →ₐ[R] B := { S.φ with commutes' := H.φ }

def Lin.ext (H : Lin (R := R) S) : Ab (B ⊗[R] O) (D ⊗[R] O) where
  π := algebraMap B _ S.π
  ι := (baseChangeAlgHom₂ H.ιA).toRingHom
  φ := (baseChangeAlgHom₂ H.φA).toRingHom
  ξ := algebraMap D _ S.ξ
  F a := coordSubgroup b (S.F a)
  G k a := coordSubgroup b (S.G k a)
  Fmono h := fun _ hx i => S.Fmono h (hx i)
  Gmono h h' := fun _ hx i => S.Gmono h h' (hx i)
  Filtration_mul_mem hx hy := coord_mul_mem b (fun _ ha _ hc => S.Filtration_mul_mem ha hc) (H.Gsmul _ _) hx hy
  Gxi k a d := fun i => by rw [← map_pow, coord_algebraMap_mul]; exact S.Gxi k a _
  φF hx := fun i => by
    show tensorBasisCoord b B (baseChangeAlgHom₂ H.φA _) i ∈ _
    rw [tensorCoord_baseChangeAlgHom]; exact S.φF (hx i)
  πF hx := fun i => by rw [coord_algebraMap_mul]; exact S.πF (hx i)
  complete a f h := by
    choose L hL using fun i => S.complete a (fun k => tensorBasisCoord b B (f k) i) fun k => by
      rw [← tensorCoord_sub]; exact h k i
    obtain ⟨x, hx⟩ := exists_tensorCoord_eq b L
    exact ⟨x, fun k i => by rw [tensorCoord_sub, hx]; exact hL i k⟩
  sepB a x h := ext_of_coord_eq b fun i => by rw [tensorCoord_zero]; exact S.sepB a _ fun k => h k i
  iota k a x hx := fun i => by
    show tensorBasisCoord b D (baseChangeAlgHom₂ H.ιA x) i ∈ _
    rw [tensorCoord_baseChangeAlgHom]; exact S.iota k (hx i)
  bdd k y := by
    choose a ha using fun i => S.bdd k (tensorBasisCoord b D y i)
    obtain ⟨a', ha'⟩ := (Set.finite_range a).bddBelow
    exact ⟨a', fun i => S.Gmono le_rfl (ha' ⟨i, rfl⟩) (ha i)⟩
  sep k a y h := by
    choose d hd using fun i => S.sep k a (tensorBasisCoord b D y i) fun q => h q i
    obtain ⟨x, hx⟩ := exists_tensorCoord_eq b d
    exact ⟨x, ext_of_coord_eq b fun i => by rw [← map_pow, coord_algebraMap_mul, hx, hd]⟩
  div h a z hz := fun i => S.div h a _ (by have := hz i; rwa [← map_pow, coord_algebraMap_mul] at this)
  fs1 h := by
    obtain ⟨c, hc⟩ := S.fs1 h
    refine ⟨c, fun a y hy => ?_⟩
    choose x h1 h2 d hd using fun i => hc a _ (hy i)
    obtain ⟨x', hx'⟩ := exists_tensorCoord_eq b x
    obtain ⟨d', hd'⟩ := exists_tensorCoord_eq b d
    refine ⟨x', fun i => by rw [hx']; exact h1 i, ext_of_coord_eq b fun i => ?_, d', ext_of_coord_eq b fun i => ?_⟩
    · show tensorBasisCoord b B (baseChangeAlgHom₂ H.φA x') i = _
      rw [tensorCoord_baseChangeAlgHom, ← map_pow, coord_algebraMap_mul, hx']; exact h2 i
    · show tensorBasisCoord b D (baseChangeAlgHom₂ H.ιA x' - y) i = _
      rw [tensorCoord_sub, tensorCoord_baseChangeAlgHom, ← map_pow, coord_algebraMap_mul, hx', hd']; exact hd i

theorem Lin.ext_fs1 (H : Lin (R := R) S) {h c : ℕ}
    (hc : ∀ a, ∀ y ∈ S.G h a, ∃ x ∈ S.F (a - c), S.φ x = S.π ^ h * x ∧ S.ξ ^ h ∣ S.ι x - y) :
    ∀ a, ∀ y ∈ (H.ext b).G h a, ∃ x ∈ (H.ext b).F (a - c),
      (H.ext b).φ x = (H.ext b).π ^ h * x ∧ (H.ext b).ξ ^ h ∣ (H.ext b).ι x - y := by
  intro a y hy
  choose x h1 h2 d hd using fun i => hc a _ (hy i)
  obtain ⟨x', hx'⟩ := exists_tensorCoord_eq b x
  obtain ⟨d', hd'⟩ := exists_tensorCoord_eq b d
  refine ⟨x', fun i => by rw [hx']; exact h1 i, ext_of_coord_eq b fun i => ?_, d', ext_of_coord_eq b fun i => ?_⟩
  · show tensorBasisCoord b B (baseChangeAlgHom₂ H.φA x') i = tensorBasisCoord b B (algebraMap B _ S.π ^ h * x') i
    rw [tensorCoord_baseChangeAlgHom, ← map_pow, coord_algebraMap_mul, hx']; exact h2 i
  · show tensorBasisCoord b D (baseChangeAlgHom₂ H.ιA x' - y) i = tensorBasisCoord b D (algebraMap D _ S.ξ ^ h * d') i
    rw [tensorCoord_sub, tensorCoord_baseChangeAlgHom, ← map_pow, coord_algebraMap_mul, hx', hd']; exact hd i

end

end ArtinAllFieldsProofs.BoundedSuccessiveApproximation
