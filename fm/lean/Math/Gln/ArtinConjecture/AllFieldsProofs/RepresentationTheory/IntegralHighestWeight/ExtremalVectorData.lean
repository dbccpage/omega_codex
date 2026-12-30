import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.IntegralHighestWeight.Statement
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
noncomputable section
open TensorProduct
namespace ArtinAllFieldsLemmas.HighestWeightLatticeDatum

def Dat (O : Type) [CommRing O] {G : Type} [Group G] (Lo Up : Set G) (Cg : O → Set G) (χ : G → O) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module O V) (ρ : Representation O G V) (v : V) (ell : V →ₗ[O] O),
    Module.Free O V ∧ Module.Finite O V ∧ ell v = 1 ∧ (∀ g ∈ Lo, ρ g v = χ g • v) ∧
    (∀ g ∈ Up, ell ∘ₗ ρ g = χ g • ell) ∧ ∀ q, ∀ g ∈ Cg q, ∀ x, ∃ y, ρ g x - x = q • y

section
variable {O : Type} [CommRing O] {G : Type} [Group G] {Lo Up : Set G} {Cg : O → Set G}

theorem Dat.char (φ : G →* O) (h : ∀ q, ∀ g ∈ Cg q, q ∣ φ g - 1) : Dat O Lo Up Cg φ := by
  let ρ : Representation O G O :=
    { toFun := fun g => φ g • LinearMap.id
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_comm] }
  refine ⟨O, inferInstance, inferInstance, ρ, 1, LinearMap.id, inferInstance, inferInstance, rfl,
    fun g _ => rfl, fun g _ => LinearMap.ext fun x => rfl, fun q g hg x => ?_⟩
  obtain ⟨c, hc⟩ := h q g hg
  refine ⟨c * x, ?_⟩
  show φ g * x - x = q * (c * x)
  linear_combination x * hc

theorem Dat.congr {χ χ' : G → O} (h : Dat O Lo Up Cg χ) (e : ∀ g ∈ Lo ∪ Up, χ' g = χ g) : Dat O Lo Up Cg χ' := by
  obtain ⟨V, i1, i2, ρ, v, l, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨V, i1, i2, ρ, v, l, h1, h2, h3, fun g hg => by rw [e g (Or.inl hg)]; exact h4 g hg,
    fun g hg => by rw [e g (Or.inr hg)]; exact h5 g hg, h6⟩

theorem Dat.comap {H : Type} [Group H] {Lo' Up' : Set H} {Cg' : O → Set H} (φ : H →* G) {χ : G → O}
    (h : Dat O Lo Up Cg χ) (hl : ∀ x ∈ Lo', φ x ∈ Lo) (hu : ∀ x ∈ Up', φ x ∈ Up)
    (hc : ∀ q, ∀ x ∈ Cg' q, φ x ∈ Cg q) : Dat O Lo' Up' Cg' (χ ∘ φ) := by
  obtain ⟨V, i1, i2, ρ, v, l, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨V, i1, i2, ρ.comp φ, v, l, h1, h2, h3, fun g hg => h4 _ (hl g hg),
    fun g hg => h5 _ (hu g hg), fun q g hg => h6 q _ (hc q g hg)⟩

theorem Dat.mul {χ χ' : G → O} (h : Dat O Lo Up Cg χ) (h' : Dat O Lo Up Cg χ') :
    Dat O Lo Up Cg (fun g => χ g * χ' g) := by
  obtain ⟨V, i1, i2, ρ, v, l, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨W, j1, j2, σ, w, m, k1, k2, k3, k4, k5, k6⟩ := h'
  refine ⟨V ⊗[O] W, inferInstance, inferInstance, ρ.tprod σ, v ⊗ₜ w, LinearMap.mul' O O ∘ₗ TensorProduct.map l m,
    inferInstance, inferInstance, ?_, fun g hg => ?_, fun g hg => ?_, fun q g hg x => ?_⟩
  · simp [h3, k3]
  · simp [Representation.tprod_apply, h4 g hg, k4 g hg, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  · refine TensorProduct.ext' fun x y => ?_
    have e1 : l (ρ g x) = χ g * l x := LinearMap.congr_fun (h5 g hg) x
    have e2 : m (σ g y) = χ' g * m y := LinearMap.congr_fun (k5 g hg) y
    simp [Representation.tprod_apply, e1, e2]
    ring
  · induction x with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
      obtain ⟨y, hy⟩ := h6 q g hg a
      obtain ⟨z, hz⟩ := k6 q g hg b
      refine ⟨y ⊗ₜ σ g b + a ⊗ₜ z, ?_⟩
      rw [Representation.tprod_apply, TensorProduct.map_tmul, smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
        ← hy, ← hz, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    | add a b ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y + z, by rw [map_add, smul_add, ← hy, ← hz]; abel⟩

theorem Dat.one : Dat O Lo Up Cg (fun _ => 1) := Dat.char (1 : G →* O) (fun q g _ => ⟨0, by simp⟩)

theorem Dat.prod {α : Type} (s : Finset α) (χ : α → G → O) (h : ∀ a ∈ s, Dat O Lo Up Cg (χ a)) :
    Dat O Lo Up Cg (fun g => ∏ a ∈ s, χ a g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Dat.one : Dat O Lo Up Cg _)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

end

variable (O : Type) [CommRing O] (N : ℕ)

def loT : Set (GL (Fin N) O) := {g | g.val.BlockTriangular OrderDual.toDual}
def upT : Set (GL (Fin N) O) := {g | g.val.BlockTriangular id}
def congruentOneSet (q : O) : Set (GL (Fin N) O) := {g | ∀ i j, q ∣ g.val i j - (1 : Matrix (Fin N) (Fin N) O) i j}

variable {O N}

open Classical in
def du (g : GL (Fin N) O) (i : Fin N) : Oˣ := if h : IsUnit (g.val i i) then h.unit else 1

theorem det_tri {g : GL (Fin N) O} (hg : g ∈ loT O N ∪ upT O N) : g.val.det = ∏ i, g.val i i := by
  rcases hg with hg | hg
  · exact Matrix.det_of_lowerTriangular _ hg
  · exact Matrix.det_of_upperTriangular hg

theorem diagUnit_val₄ {g : GL (Fin N) O} (hg : g ∈ loT O N ∪ upT O N) (i : Fin N) : (du g i : O) = g.val i i := by
  have h : IsUnit (g.val.det) := (Matrix.GeneralLinearGroup.det g).isUnit
  rw [det_tri hg] at h
  have := isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun i => g.val i i) (Finset.mem_univ i)) h
  rw [du, dif_pos this, IsUnit.unit_spec]

def wt (e : Fin N → ℤ) (g : GL (Fin N) O) : O := ((∏ i, du g i ^ e i : Oˣ) : O)

def P (O : Type) [CommRing O] {N : ℕ} (e : Fin N → ℤ) : Prop := Dat O (loT O N) (upT O N) (congruentOneSet O N) (wt e)

theorem P.add {e f : Fin N → ℤ} (h : P O e) (h' : P O f) : P O (fun i => e i + f i) :=
  (h.mul h').congr fun g _ => by simp [wt, zpow_add, Finset.prod_mul_distrib]

theorem P.det (n : ℤ) : P O (fun _ : Fin N => n) := by
  refine (Dat.char ((Units.coeHom O).comp ((zpowGroupHom n).comp Matrix.GeneralLinearGroup.det)) ?_).congr ?_
  · intro q g hg
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_one]
    let π := Ideal.Quotient.mk (Ideal.span {q})
    have h1 : g.val.map π = 1 := by
      ext i j
      have := Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hg i j))
      rw [Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    have h2 : Units.map (π : O →* O ⧸ Ideal.span {q}) (Matrix.GeneralLinearGroup.det g) = 1 := by
      ext
      show π g.val.det = 1
      rw [RingHom.map_det, RingHom.mapMatrix_apply, h1, Matrix.det_one]
    show ((Units.map (π : O →* O ⧸ Ideal.span {q})) (Matrix.GeneralLinearGroup.det g ^ n) : O ⧸ Ideal.span {q}) = 1
    rw [map_zpow, h2, one_zpow, Units.val_one]
  · intro g hg
    show ((∏ i, du g i ^ n : Oˣ) : O) = ((Matrix.GeneralLinearGroup.det g ^ n : Oˣ) : O)
    rw [Finset.prod_zpow]
    congr 2
    ext
    rw [Units.coe_prod, Finset.prod_congr rfl (fun i _ => diagUnit_val₄ hg i), ← det_tri hg]
    rfl

theorem alt_cong {r : ℕ} {M W : Type} [AddCommGroup M] [Module O M] [AddCommGroup W] [Module O W]
    (f : M [⋀^Fin r]→ₗ[O] W) (q : O) (z m : Fin r → M) (h : ∀ a, ∃ y, z a - m a = q • y) :
    ∃ y, f z - f m = q • y := by
  classical
  suffices H : ∀ s : Finset (Fin r), ∃ y, f (s.piecewise z m) - f m = q • y by simpa using H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨y, hy⟩ := h a
    obtain ⟨y', hy'⟩ := ih
    refine ⟨f (Function.update (s.piecewise z m) a y) + y', ?_⟩
    rw [smul_add, ← hy', ← f.map_update_smul, ← hy, f.map_update_sub, Finset.piecewise_insert]
    have : Function.update (s.piecewise z m) a (m a) = s.piecewise z m :=
      Function.update_eq_self_iff.2 (Finset.piecewise_eq_of_notMem _ _ _ ha).symm
    rw [this]
    abel

theorem P.step (s : ℕ) (hs : s ≤ N) : P O (fun i : Fin N => if s ≤ (i : ℕ) then 1 else 0) := by
  classical
  let r := N - s
  let emb : Fin r → Fin N := fun b => ⟨s + b, by omega⟩
  have hinj : Function.Injective emb := fun a b h => by
    have := congrArg Fin.val h
    simp [emb] at this
    exact Fin.ext this
  have hout : ∀ i : Fin N, i ∉ Set.range emb → (i : ℕ) < s := fun i hi => by
    by_contra hc
    exact hi ⟨⟨(i : ℕ) - s, by omega⟩, Fin.ext (by simp [emb]; omega)⟩
  let ρ : Representation O (GL (Fin N) O) (⋀[O]^r (Fin N → O)) :=
    { toFun := fun g => exteriorPower.map r g.val.mulVecLin
      map_one' := by simp [Module.End.one_eq_id]
      map_mul' := fun a b => by simp [Matrix.mulVecLin_mul, Module.End.mul_eq_comp] }
  let v0 : Fin r → (Fin N → O) := fun a => Pi.single (emb a) 1
  let dA : (Fin N → O) [⋀^Fin r]→ₗ[O] O :=
    (Matrix.detRowAlternating (n := Fin r) (R := O)).compLinearMap (LinearMap.funLeft O O emb)
  have hdA : ∀ m, dA m = Matrix.det (Matrix.of fun a b => m a (emb b)) := fun m => rfl
  have hwt : ∀ g ∈ loT O N ∪ upT O N,
      (g.val.submatrix emb emb).det = wt (fun i : Fin N => if s ≤ (i : ℕ) then 1 else 0) g := by
    intro g hg
    have e : (g.val.submatrix emb emb).det = ∏ b, g.val (emb b) (emb b) := by
      rcases hg with hg | hg
      · exact Matrix.det_of_lowerTriangular _ fun a b hab => hg (show (emb a : ℕ) < (emb b : ℕ) from
          Nat.add_lt_add_left (show (a : ℕ) < (b : ℕ) from hab) s)
      · exact Matrix.det_of_upperTriangular fun a b hab => hg (show (emb b : ℕ) < (emb a : ℕ) from
          Nat.add_lt_add_left (show (b : ℕ) < (a : ℕ) from hab) s)
    rw [e, wt, Units.coe_prod]
    refine Fintype.prod_of_injective emb hinj _ _ (fun i hi => ?_) (fun b => ?_)
    · have := hout i hi
      simp [Nat.not_le.2 this]
    · simp [emb, diagUnit_val₄ hg]
  refine ⟨⋀[O]^r (Fin N → O), inferInstance, inferInstance, ρ, exteriorPower.ιMulti O r v0,
    exteriorPower.alternatingMapLinearEquiv dA, inferInstance, inferInstance, ?_, fun g hg => ?_, fun g hg => ?_,
    fun q g hg x => ?_⟩
  · rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, hdA]
    convert Matrix.det_one (n := Fin r) (R := O)
    ext a b
    simp [v0, Pi.single_apply, Matrix.one_apply, hinj.eq_iff, eq_comm]
  · show exteriorPower.map r g.val.mulVecLin (exteriorPower.ιMulti O r v0) = _
    rw [exteriorPower.map_apply_ιMulti, ← hwt g (Or.inl hg)]
    let A := (exteriorPower.ιMulti O r (M := Fin N → O)).compLinearMap (Fintype.linearCombination O v0)
    let B : (Fin r → O) [⋀^Fin r]→ₗ[O] ⋀[O]^r (Fin N → O) :=
      (LinearMap.toSpanSingleton O _ (exteriorPower.ιMulti O r v0)).compAlternatingMap Matrix.detRowAlternating
    have hAB : A = B := by
      refine Module.Basis.ext_alternating (Pi.basisFun O (Fin r)) fun w hw => ?_
      let π : Equiv.Perm (Fin r) := Equiv.ofBijective w (Finite.injective_iff_bijective.1 hw)
      show A ((fun b => Pi.basisFun O (Fin r) b) ∘ π) = B ((fun b => Pi.basisFun O (Fin r) b) ∘ π)
      rw [A.map_perm, B.map_perm]
      congr 1
      simp only [A, B, AlternatingMap.compLinearMap_apply, LinearMap.compAlternatingMap_apply,
        LinearMap.toSpanSingleton_apply, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
      have : (Matrix.detRowAlternating fun b : Fin r => (Pi.single b 1 : Fin r → O)) = 1 := by
        show Matrix.det (Matrix.of fun b : Fin r => (Pi.single b 1 : Fin r → O)) = 1
        rw [show Matrix.of (fun b : Fin r => (Pi.single b 1 : Fin r → O)) = 1 from
          Matrix.ext fun a b => by simp [Pi.single_apply, Matrix.one_apply, eq_comm], Matrix.det_one]
      rw [this, one_smul]
    have hm : (g.val.mulVecLin ∘ v0) = fun a => Fintype.linearCombination O v0 (fun b => g.val (emb b) (emb a)) := by
      funext a i
      simp only [Function.comp_apply, Matrix.mulVecLin_apply, v0, Matrix.mulVec_single_one, Fintype.linearCombination_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i ∈ Set.range emb
      · obtain ⟨c, rfl⟩ := hi
        simp [Pi.single_apply, hinj.eq_iff]
      · rw [Finset.sum_eq_zero fun b _ => by rw [Pi.single_eq_of_ne (fun hc => hi ⟨b, hc.symm⟩), mul_zero]]
        exact hg (show (i : ℕ) < (emb a : ℕ) from lt_of_lt_of_le (hout i hi) (Nat.le_add_right s a))
    rw [hm]
    show A _ = _
    rw [hAB]
    simp only [B, LinearMap.compAlternatingMap_apply, LinearMap.toSpanSingleton_apply]
    congr 1
    rw [← Matrix.det_transpose (g.val.submatrix emb emb)]
    rfl
  · refine exteriorPower.linearMap_ext (AlternatingMap.ext fun m => ?_)
    show exteriorPower.alternatingMapLinearEquiv dA (exteriorPower.map r g.val.mulVecLin (exteriorPower.ιMulti O r m)) =
      wt _ g * exteriorPower.alternatingMapLinearEquiv dA (exteriorPower.ιMulti O r m)
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, ← hwt g (Or.inr hg), hdA, hdA,
      mul_comm, ← Matrix.det_transpose (g.val.submatrix emb emb), ← Matrix.det_mul]
    congr 1
    ext a b
    simp only [Matrix.of_apply, Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.submatrix_apply]
    refine (Fintype.sum_of_injective emb hinj (fun c => m a (emb c) * g.val (emb b) (emb c)) (fun i => g.val (emb b) i * m a i)
      (fun i hi => ?_) (fun c => mul_comm _ _)).symm
    rw [hg (show (i : ℕ) < (emb b : ℕ) from lt_of_lt_of_le (hout i hi) (Nat.le_add_right s b)), zero_mul]
  · let S : Submodule O (⋀[O]^r (Fin N → O)) :=
      (LinearMap.range (LinearMap.lsmul O _ q)).comap (ρ g - LinearMap.id)
    suffices hS : S = ⊤ by
      obtain ⟨y, hy⟩ := (show x ∈ S by rw [hS]; trivial)
      exact ⟨y, hy.symm⟩
    rw [eq_top_iff, ← exteriorPower.ιMulti_span, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    obtain ⟨y, hy⟩ := alt_cong (exteriorPower.ιMulti O r) q (g.val.mulVecLin ∘ m) m fun a => by
      choose c hc using hg
      refine ⟨fun i => ∑ j, c i j * m a j, funext fun i => ?_⟩
      simp only [Pi.sub_apply, Function.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← mul_assoc, ← hc, sub_mul, Finset.sum_sub_distrib]
      simp [Matrix.one_apply]
    refine ⟨y, ?_⟩
    show q • y = exteriorPower.map r g.val.mulVecLin _ - _
    rw [exteriorPower.map_apply_ιMulti, LinearMap.id_apply, hy]

theorem P.of_monotone (hN : 0 < N) (e : Fin N → ℤ) (he : Monotone e) : P O e := by
  have key : ∀ n : ℕ, (hn : n < N) → P O (fun i : Fin N => e ⟨min (i : ℕ) n, by omega⟩) := by
    intro n
    induction n with
    | zero => intro hn; simpa using P.det (O := O) (N := N) (e ⟨0, hn⟩)
    | succ n ih =>
      intro hn
      obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 (he (show (⟨n, by omega⟩ : Fin N) ≤ ⟨n + 1, hn⟩ from Nat.le_succ n)))
      have hk : ∀ d : ℕ, P O (fun i : Fin N => if n + 1 ≤ (i : ℕ) then (d : ℤ) else 0) := by
        intro d
        induction d with
        | zero => simpa using P.det (O := O) (N := N) 0
        | succ d ihd =>
          convert ihd.add (P.step (O := O) (n + 1) hn.le) using 1
          funext i
          split_ifs <;> simp
      convert (ih (by omega)).add (hk d) using 1
      funext i
      by_cases hi : n + 1 ≤ (i : ℕ)
      · simp only [Nat.min_eq_right hi, Nat.min_eq_right (Nat.le_of_succ_le hi), if_pos hi]
        omega
      · simp only [Nat.min_eq_left (by omega : (i : ℕ) ≤ n + 1), Nat.min_eq_left (by omega : (i : ℕ) ≤ n), if_neg hi, add_zero]
  convert key (N - 1) (by omega) using 1
  funext i
  congr 1
  exact Fin.ext (by simp; omega)

end ArtinAllFieldsLemmas.HighestWeightLatticeDatum
