import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Inverse

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Model
open MvPowerSeries

variable {σ τ κ κ' Q : Type} [CommRing Q] {R : Subring Q} {U : κ → MvPowerSeries σ Q}
  {h q : MvPowerSeries σ Q}

variable (σ R) in
def coeffsIn : Subring (MvPowerSeries σ Q) :=
  (map (σ := σ) R.subtype).range.copy {h | HasCoeffsIn R h} <| Set.ext fun h =>
    ⟨fun H => ⟨fun d => ⟨_, H d⟩, rfl⟩, by rintro ⟨f, rfl⟩ d; exact (coeff d f).2⟩

theorem hasCoeffsIn_C {c : Q} (hc : c ∈ R) : HasCoeffsIn R (C c : MvPowerSeries σ Q) := fun d => by
  classical
  rw [coeff_C]
  split_ifs <;> simp [hc]

theorem hasCoeffsIn_X (i : σ) : HasCoeffsIn R (X i : MvPowerSeries σ Q) := fun d => by
  classical
  rw [coeff_X]
  split_ifs <;> simp

theorem hasCoeffsIn_subst {x : σ → MvPowerSeries τ Q} (hx : HasSubst x)
    (hR : ∀ i, HasCoeffsIn R (x i)) (hh : HasCoeffsIn R h) : HasCoeffsIn R (subst x h) := fun e => by
  rw [coeff_subst hx]
  exact finsum_induction _ R.zero_mem (fun _ _ => R.add_mem) fun d => R.mul_mem (hh d)
    ((coeffsIn τ R).prod_mem (fun i _ => (coeffsIn τ R).pow_mem (hR i) _) e)

theorem hasCoeffsIn_of_mul (hh : HasCoeffsIn R (h * q)) (hq : HasCoeffsIn R q)
    (h1 : constantCoeff q = 1) : HasCoeffsIn R h := by
  let q' : MvPowerSeries σ R := fun d => ⟨_, hq d⟩
  have e := congrArg (map R.subtype) (mul_invOfUnit q' 1 (Subtype.ext h1))
  rw [map_mul, map_one] at e
  rw [← mul_one h, ← e, ← mul_assoc]
  exact (coeffsIn σ R).mul_mem hh fun d => (coeff d (invOfUnit q' 1)).2

def polynomials (R : Subring Q) (U : κ → MvPowerSeries σ Q) : Subring (MvPowerSeries σ Q) :=
  Subring.closure (C '' R ∪ Set.range U)

def regular (R : Subring Q) (U : κ → MvPowerSeries σ Q) : Subring (MvPowerSeries σ Q) where
  carrier := {h | ∃ q ∈ polynomials R U, constantCoeff q = 1 ∧ h * q ∈ polynomials R U}
  zero_mem' := ⟨1, by simp⟩
  one_mem' := ⟨1, by simp⟩
  neg_mem' := fun ⟨q, hq, h1, hh⟩ => ⟨q, hq, h1, by simpa using hh⟩
  add_mem' := fun ⟨q, hq, h1, hh⟩ ⟨q', hq', h1', hh'⟩ => ⟨q * q', mul_mem hq hq', by simp [h1, h1'], by
    convert add_mem (mul_mem hh hq') (mul_mem hh' hq) using 1
    ring⟩
  mul_mem' := fun ⟨q, hq, h1, hh⟩ ⟨q', hq', h1', hh'⟩ => ⟨q * q', mul_mem hq hq', by simp [h1, h1'], by
    rw [mul_mul_mul_comm]
    exact mul_mem hh hh'⟩

theorem C_mem_polynomials {c : Q} (hc : c ∈ R) : C c ∈ polynomials R U :=
  Subring.subset_closure (.inl ⟨c, hc, rfl⟩)

theorem self_mem_polynomials (i : κ) : U i ∈ polynomials R U := Subring.subset_closure (.inr ⟨i, rfl⟩)

theorem polynomials_le {A : Subring (MvPowerSeries σ Q)} (hC : ∀ c ∈ R, C c ∈ A) (hU : ∀ i, U i ∈ A) :
    polynomials R U ≤ A :=
  Subring.closure_le.2 (Set.union_subset (Set.image_subset_iff.2 hC) (Set.range_subset_iff.2 hU))

theorem polynomials_le_regular : polynomials R U ≤ regular R U := fun _ hh => ⟨1, by simpa⟩

theorem mem_regular_of_mul (hh : h * q ∈ regular R U) (hq : q ∈ regular R U)
    (h1 : constantCoeff q = 1) : h ∈ regular R U := by
  obtain ⟨a, ha, ha1, hha⟩ := hh
  obtain ⟨b, hb, hb1, hqb⟩ := hq
  refine ⟨q * b * a, mul_mem hqb ha, by simp [h1, ha1, hb1], ?_⟩
  convert mul_mem hha hb using 1
  ring

theorem hasCoeffsIn_of_mem_regular (hU : ∀ i, HasCoeffsIn R (U i)) (hh : h ∈ regular R U) :
    HasCoeffsIn R h :=
  have le : polynomials R U ≤ coeffsIn σ R := polynomials_le (fun _ => hasCoeffsIn_C) hU
  let ⟨_, hq, h1, hhq⟩ := hh
  hasCoeffsIn_of_mul (le hhq) (le hq) h1

theorem pderiv_mem_of_mem_polynomials {A : Subring (MvPowerSeries σ Q)} (hA : polynomials R U ≤ A)
    {k : σ} (hU : ∀ i, pderiv k (U i) ∈ A) (hh : h ∈ polynomials R U) : pderiv k h ∈ A := by
  induction hh using Subring.closure_induction with
  | mem f hf => obtain ⟨c, -, rfl⟩ | ⟨i, rfl⟩ := hf <;> simp [hU]
  | zero => simp
  | one => simp
  | add _ _ _ _ a b => simpa using add_mem a b
  | neg _ _ a => simpa using a
  | mul _ _ hf hf' a b => rw [pderiv_mul_eq]; exact add_mem (mul_mem a (hA hf')) (mul_mem (hA hf) b)

theorem pderiv_mem_regular {k : σ} (hU : ∀ i, pderiv k (U i) ∈ regular R U) (hh : h ∈ regular R U) :
    pderiv k h ∈ regular R U := by
  have ⟨q, hq, h1, hhq⟩ := hh
  refine mem_regular_of_mul ?_ (polynomials_le_regular hq) h1
  rw [eq_sub_of_add_eq (pderiv_mul_eq k h q).symm]
  exact sub_mem (pderiv_mem_of_mem_polynomials polynomials_le_regular hU hhq)
    (mul_mem hh (pderiv_mem_of_mem_polynomials polynomials_le_regular hU hq))

theorem algHom_mem_polynomials (ψ : MvPowerSeries σ Q →ₐ[Q] MvPowerSeries τ Q)
    {V : κ' → MvPowerSeries τ Q} (hU : ∀ i, ψ (U i) ∈ polynomials R V) (hh : h ∈ polynomials R U) :
    ψ h ∈ polynomials R V :=
  polynomials_le (A := (polynomials R V).comap ψ.toRingHom)
    (fun c hc => by simpa [algHom_C] using C_mem_polynomials hc) hU hh

theorem subst_mem_regular [Finite σ] {x : σ → MvPowerSeries τ Q}
    (h0 : ∀ a, constantCoeff (x a) = 0) (hh : h ∈ regular R U) :
    subst x h ∈ regular R fun i => subst x (U i) := by
  have hx := hasSubst_of_constantCoeff_zero h0
  have key {f} (hf : f ∈ polynomials R U) : subst x f ∈ polynomials R fun i => subst x (U i) := by
    rw [← coe_substAlgHom hx]
    exact algHom_mem_polynomials _ (self_mem_polynomials (U := fun i => substAlgHom hx (U i))) hf
  obtain ⟨q, hq, h1, hhq⟩ := hh
  exact ⟨_, key hq, by rwa [constantCoeff_subst_of_zero h0], subst_mul hx h q ▸ key hhq⟩

theorem mem_regular_of_linear [Fintype τ] [DecidableEq τ] {M : τ → τ → MvPowerSeries σ Q}
    (hM : ∀ a k, M a k ∈ regular R U) (h1 : ∀ a k, constantCoeff (M a k) = if a = k then 1 else 0)
    {v : τ → MvPowerSeries σ Q} (hv : ∀ k, ∑ a, v a * M a k ∈ regular R U) (a : τ) :
    v a ∈ regular R U := by
  let N : Matrix τ τ (regular R U) := .of fun a k => ⟨_, hM a k⟩
  let φ := (regular R U).subtype
  refine mem_regular_of_mul (q := φ N.det) ?_ N.det.2 ?_
  · have e : Matrix.vecMul (Matrix.vecMul v (φ.mapMatrix N)) (φ.mapMatrix N.adjugate) a =
        v a * φ N.det := by
      rw [Matrix.vecMul_vecMul, φ.map_adjugate, Matrix.mul_adjugate, ← φ.map_det,
        Matrix.smul_one_eq_diagonal, Matrix.vecMul_diagonal]
    rw [← e]
    exact Subring.sum_mem _ fun k _ => mul_mem (hv k) (N.adjugate k a).2
  · rw [← RingHom.comp_apply, RingHom.map_det,
      show (constantCoeff.comp φ).mapMatrix N = 1 from Matrix.ext h1, Matrix.det_one]

theorem mem_of_sq_mul_mem {B : Type} [CommRing B] [Fintype κ] {A : Subring B} {c u : κ → B}
    (hc : ∀ i, c i ∈ A) (hu : ∀ i, u i ∈ A) (h1 : ∑ i, c i * u i = 1) {f : B}
    (hf : ∀ i, u i ^ 2 * f ∈ A) : f ∈ A := by
  let I : Ideal A :=
    { carrier := {a | a * f ∈ A}
      zero_mem' := by simp
      add_mem' := fun ha hb => by simpa [add_mul] using add_mem ha hb
      smul_mem' := fun a _ hb => by simpa [mul_assoc] using mul_mem a.2 hb }
  obtain ⟨n, hn⟩ : ∑ i, (⟨_, hc i⟩ * ⟨_, hu i⟩ : A) ∈ I.radical :=
    sum_mem fun i _ => Ideal.mul_mem_left _ _ ⟨2, hf i⟩
  simpa [I, h1] using hn

end MainClauses.AnabelianReciprocity.ProP.Comparison.Model
