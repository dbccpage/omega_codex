import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.SelmerIdeal
noncomputable section
namespace ArtinAllFields.BaseChange₃.Probe
open ArtinSoluble PowerSeries Module

theorem pow_mem_fitt {k R : Type} [Field k] [CommRing R] [Algebra k R] {s : R} (hs : IsNilpotent s) (n : ℕ) (M : Type) [AddCommGroup M]
    [Module R M] [Module k M] [IsScalarTower k R M] [FiniteDimensional k M] (h : finrank k M ≤ n) : s ^ n ∈ fitt R M := by
  induction n generalizing M with
  | zero => rw [fitt_eq_top_iff.2 (Module.finrank_zero_iff.1 (Nat.le_zero.1 h))]; trivial
  | succ n ih =>
    by_cases hx : ∀ x : M, s • x = 0 → x = 0
    · have a (j : ℕ) (x : M) : s ^ j • x = 0 → x = 0 := by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', mul_smul]; exact fun e => ih (hx _ e)
      obtain ⟨j, hj⟩ := hs
      rw [fitt_eq_top_iff.2 (subsingleton_of_forall_eq 0 fun x => a j x (by simp [hj]))]; trivial
    push Not at hx
    obtain ⟨x, h1, h2⟩ := hx
    let N := Submodule.span R (Set.range fun _ : Unit => x)
    have e : finrank k (M ⧸ N) + finrank k (N.restrictScalars k) = finrank k M := (N.restrictScalars k).finrank_quotient_add_finrank
    have : 0 < finrank k (N.restrictScalars k) :=
      Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨x, Submodule.subset_span ⟨(), rfl⟩⟩, fun e => h2 (congrArg Subtype.val e)⟩
    refine Selmer.det_mul_fitt_le (c := fun _ : Unit => x) (B := Matrix.of fun _ _ => s) (by ext; simp [mvec, h1]) ?_
    rw [pow_succ']
    exact Ideal.mul_mem_mul (by simp) (ih (M ⧸ N) (by omega))

theorem det_dvd_pow {k R : Type} [Field k] [CommRing R] [Algebra k R] [FiniteDimensional k R] {s : R} (hs : IsNilpotent s) {r n : ℕ}
    (D : Matrix (Fin r) (Fin r) R) (h : finrank k (LinearMap.ker (matVecLin R D)) ≤ n) : D.det ∣ s ^ n := by
  rw [← Ideal.mem_span_singleton, ← fitt_coker_matrix]
  refine pow_mem_fitt (k := k) hs n _ ?_
  let f := D.mulVecLin.restrictScalars k
  have a := f.finrank_range_add_finrank_ker
  have b := (LinearMap.range f).finrank_quotient_add_finrank
  change finrank k (LinearMap.ker f) ≤ n at h
  change finrank k (_ ⧸ LinearMap.range f) ≤ n
  omega

variable (p m : ℕ) [Fact p.Prime]

def Q : Type := (ZMod p)⟦X⟧ ⧸ Ideal.span {(X : (ZMod p)⟦X⟧) ^ (m + 1)}
instance : CommRing (Q p m) := inferInstanceAs (CommRing ((ZMod p)⟦X⟧ ⧸ Ideal.span {(X : (ZMod p)⟦X⟧) ^ (m + 1)}))
instance : Algebra (ZMod p)⟦X⟧ (Q p m) := RingHom.toAlgebra (Ideal.Quotient.mk _)
instance : Algebra (ZMod p) (Q p m) := ((algebraMap (ZMod p)⟦X⟧ (Q p m)).comp PowerSeries.C).toAlgebra
instance : Module (ZMod p) (Q p m) := Algebra.toModule
variable {p m}

namespace Q
def mk : (ZMod p)⟦X⟧ →+* Q p m := algebraMap _ _
def s : Q p m := mk X
theorem mk_surj : Function.Surjective (mk : _ → Q p m) := Ideal.Quotient.mk_surjective
theorem mk_eq_zero {f} : (mk f : Q p m) = 0 ↔ X ^ (m + 1) ∣ f := Ideal.Quotient.eq_zero_iff_dvd _ _

def low : Q p m →+* ZMod p := Ideal.Quotient.lift _ constantCoeff fun _ h =>
  X_dvd_iff.1 ((dvd_pow_self _ m.succ_ne_zero).trans (Ideal.mem_span_singleton.1 h))
def top : Q p m →+ ZMod p := QuotientAddGroup.lift _ (coeff m).toAddMonoidHom fun _ h =>
  X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 h) m m.lt_succ_self
theorem low_mk (f) : low (mk f : Q p m) = constantCoeff f := rfl
theorem top_mk (f) : top (mk f : Q p m) = coeff m f := rfl

instance instFinite : Finite (Q p m) := by
  refine .of_injective (fun x (i : Fin (m + 1)) => coeff i (Function.surjInv mk_surj x)) fun x y e => ?_
  rw [← Function.surjInv_eq mk_surj x, ← Function.surjInv_eq mk_surj y, ← sub_eq_zero, ← map_sub, mk_eq_zero, X_pow_dvd_iff]
  exact fun i hi => by rw [map_sub, sub_eq_zero]; exact congrFun e ⟨i, hi⟩

variable {x : Q p m} {j : ℕ}
theorem p_eq : (p : Q p m) = 0 := by rw [← map_natCast (algebraMap (ZMod p) _), ZMod.natCast_self, map_zero]
theorem s_pow : (s : Q p m) ^ (m + 1) = 0 := by rw [s, ← map_pow, mk_eq_zero]
@[simp] theorem low_s : low (s : Q p m) = 0 := by simp [s, low_mk]
theorem isUnit (h : low x ≠ 0) : IsUnit x := by
  obtain ⟨f, rfl⟩ := mk_surj x
  exact (isUnit_iff_constantCoeff.2 h.isUnit).map mk
theorem top_pow_mul (x : Q p m) : top (s ^ m * x) = low x := by
  obtain ⟨f, rfl⟩ := mk_surj x
  rw [s, ← map_pow, ← map_mul, top_mk, low_mk]; simp [coeff_X_pow_mul']
theorem top_pow : top (s ^ m : Q p m) = 1 := by simpa using top_pow_mul (1 : Q p m)
theorem pow_ne : (s ^ m : Q p m) ≠ 0 := fun h => by simpa [h] using top_pow (p := p) (m := m)
theorem pow_dvd {i : ℕ} (e : j + i ≤ m + 1) (h : s ^ j * x = 0) : s ^ i ∣ x := by
  obtain ⟨f, rfl⟩ := mk_surj x
  rw [s, ← map_pow, ← map_mul, mk_eq_zero] at h
  have := (pow_dvd_pow _ e).trans h
  rw [pow_add, mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)] at this
  rw [s, ← map_pow]; exact map_dvd _ this
theorem top_mul (h : s * x = 0) (y) : top (x * y) = top x * low y := by
  obtain ⟨z, rfl⟩ := pow_dvd (x := x) (add_comm 1 m).le (by simpa using h)
  rw [mul_assoc, top_pow_mul, top_pow_mul, map_mul]
theorem eq_zero (h : s * x = 0) (e : top x = 0) : x = 0 := by
  obtain ⟨z, rfl⟩ := pow_dvd (x := x) (add_comm 1 m).le (by simpa using h)
  obtain ⟨f, rfl⟩ := mk_surj z
  rw [top_pow_mul, low_mk] at e
  obtain ⟨g, rfl⟩ := X_dvd_iff.2 e
  rw [map_mul, ← s, ← mul_assoc, ← pow_succ, s_pow, zero_mul]

variable (p m) in
def ann (j : ℕ) : Submodule (ZMod p) (Q p m) := LinearMap.ker (LinearMap.mulLeft (ZMod p) (s ^ j))
theorem mem_ann : x ∈ ann p m j ↔ s ^ j * x = 0 := .rfl

theorem finrank_ann (j : ℕ) : finrank (ZMod p) (ann p m j) ≤ j := by
  let f : ann p m j →ₗ[ZMod p] Fin j → ZMod p :=
    .pi fun i => top.toZModLinearMap p ∘ₗ LinearMap.mulLeft (ZMod p) (s ^ i.1) ∘ₗ Submodule.subtype _
  have a (x : Q p m) (j : ℕ) : s ^ j * x = 0 → (∀ i < j, top (s ^ i * x) = 0) → x = 0 := by
    induction j with
    | zero => simp
    | succ j ih => exact fun h k => ih (eq_zero (by rw [← h]; ring) (k j j.lt_succ_self)) fun i hi => k i (by omega)
  simpa using f.finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero f).2 fun x e => Subtype.ext (a x j x.2 fun i hi => congrFun e ⟨i, hi⟩))

theorem finrank_pi_ann {ι : Type} [Fintype ι] (e : ι → ℕ) : finrank (ZMod p) (∀ i, ann p m (e i)) ≤ ∑ i, e i := by
  rw [Module.finrank_pi_fintype]; exact Finset.sum_le_sum fun _ _ => finrank_ann _

theorem count {H ι κ : Type} [AddCommGroup H] [Module (ZMod p) H] [Finite H] [Fintype ι] [Fintype κ] (e : ι → ℕ) (f : κ → ℕ)
    (Φ : ι → H →+ Q p m) (N : AddSubgroup (H × Q p m)) (Ψ : κ → H × Q p m →+ Q p m) (o : ι) (ho : e o ≤ m)
    (hΦ : ∀ i h, s ^ (e i + 1) * Φ i h = 0) (sum : ∀ h, ∑ i, s ^ e i * Φ i h = 0) (hN : (0, s ^ m) ∈ N)
    (lift : ∀ h, (∀ i, Φ i h = 0) → ∃ y, (h, y) ∈ N) (hΨ : ∀ i, ∀ x ∈ N, s ^ f i * Ψ i x = 0) (inj : ∀ x ∈ N, (∀ i, Ψ i x = 0) → x = 0) :
    finrank (ZMod p) H + 2 ≤ ∑ i, (e i + 1) + ∑ i, f i := by
  classical
  let N' := AddSubgroup.toZModSubmodule p N
  let a : H →ₗ[ZMod p] ∀ i, ann p m (e i + 1) := .pi fun i => ((Φ i).toZModLinearMap p).codRestrict _ (hΦ i)
  let b : N' →ₗ[ZMod p] ∀ i, ann p m (f i) := .pi fun i => ((Ψ i).toZModLinearMap p).restrict (hΨ i)
  let c : N' →ₗ[ZMod p] H := LinearMap.fst _ _ _ ∘ₗ N'.subtype
  have h1 := (b.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero b).2 fun x e =>
    Subtype.ext (inj x x.2 fun i => congrArg Subtype.val (congrFun e i)))).trans (finrank_pi_ann f)
  have h2 : LinearMap.range a ≠ ⊤ := fun h => by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ho
    obtain ⟨x, hx⟩ := LinearMap.range_eq_top.1 h (Pi.single o ⟨s ^ j, by rw [mem_ann, ← pow_add, add_right_comm, ← hj, s_pow]⟩)
    have : ∑ i, s ^ e i * (a x i).1 = 0 := sum x
    rw [hx, Fintype.sum_eq_single o fun i hi => by simp [hi], Pi.single_eq_same] at this
    exact pow_ne (((congrArg (s ^ ·) hj).trans (pow_add ..)).trans this)
  have h3 := (Submodule.finrank_lt h2).trans_le (finrank_pi_ann _)
  have h4 : LinearMap.ker a ≤ LinearMap.range c := fun h e =>
    let ⟨y, hy⟩ := lift h fun i => congrArg Subtype.val (congrFun e i); ⟨⟨_, hy⟩, rfl⟩
  have h5 : 0 < finrank (ZMod p) (LinearMap.ker c) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨⟨_, hN⟩, rfl⟩, fun e => pow_ne (congrArg (·.1.1.2) e)⟩
  have := Submodule.finrank_mono h4
  have := a.finrank_range_add_finrank_ker
  have := c.finrank_range_add_finrank_ker
  omega
end Q
end ArtinAllFields.BaseChange₃.Probe
