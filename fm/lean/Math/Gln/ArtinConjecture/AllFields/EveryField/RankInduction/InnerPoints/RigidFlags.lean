import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
namespace ArtinAllFields.EF.RankInduction₂.InnerPoints
open Matrix
variable {ι A k : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Field k] {f : A →+* k} {o : ι → ℤ} {Λ : Set (Matrix ι ι A)}

variable (f o Λ) in
structure Rig : Prop where
  inj : Function.Injective o
  one : 1 ∈ Λ
  mul : ∀ a ∈ Λ, ∀ b ∈ Λ, a * b ∈ Λ
  tri : ∀ a ∈ Λ, ∀ i j, o j < o i → a i j = 0
  rig : ∀ i j, i ≠ j → (∀ b ∈ Λ, b i i = 0 → f (b j j) = 0) →
    (o i + 1 = o j ∨ o j + 1 = o i) ∧ ∃ b ∈ Λ, b i i = 0 ∧ (f (b i j) ≠ 0 ∨ f (b j i) ≠ 0)

theorem Rig.dual (h : Rig f o Λ) : Rig f (-o ·) {a | aᵀ ∈ Λ} :=
  ⟨neg_injective.comp h.inj, by simpa using h.one, fun a x b y => by simpa using h.mul _ y _ x, fun a x i j l => h.tri _ x j i (by omega), fun i j ne H =>
    let ⟨e, b, m, z, w⟩ := h.rig i j ne fun b => H bᵀ; ⟨by omega, bᵀ, m, z, w.symm⟩⟩

theorem Rig.col (h : Rig f o Λ) {b i} (m : b ∈ Λ) (z : b i i = 0) {j l} (x : o l ≤ o i) (y : o i ≤ o j) : b j l = 0 := by
  by_cases c : o l < o j
  · exact h.tri b m _ _ c
  · rwa [@h.inj j i (by omega), @h.inj l i (by omega)]

theorem Rig.step (h : Rig f o Λ) {a b : Matrix ι ι A} {i} (m : b ∈ Λ) (z : b i i = 0) (H : ∀ r l, o l < o i → a r l = 0) (r l) (x : o l ≤ o i) : (a * b) r l = 0 :=
  Finset.sum_eq_zero fun j _ => (lt_or_ge (o j) (o i)).elim (fun c => mul_eq_zero_of_left (H r j c) _) fun c => mul_eq_zero_of_right _ (h.col m z x c)

theorem Rig.ker (h : Rig f o Λ) (m : ℤ) : ∀ v, (∀ a ∈ Λ, (∀ r l, o l < m → a r l = 0) → a.map f *ᵥ v = 0) → ∀ j, m ≤ o j → v j = 0 := by
  obtain ⟨m₀, le, lo⟩ := (Set.finite_range o).bddBelow.exists_le m
  induction m, le using Int.leInduction with
  | base => exact fun v H j _ => by simpa using congrFun (H 1 h.one fun r l c => (c.not_ge (lo _ ⟨l, rfl⟩)).elim) j
  | succ m le ih =>
  intro v H
  by_cases! ex : ∀ i, o i ≠ m
  · exact fun j c => ih v (fun a x y => H a x fun r l c => y r l (by have := ex l; omega)) j (by omega)
  obtain ⟨i, rfl⟩ := ex
  by_contra! ne
  obtain ⟨j, ⟨lt, ne⟩, mx⟩ := Set.exists_max_image {j | o i + 1 ≤ o j ∧ v j ≠ 0} o (Set.toFinite _) ne
  have key {b} (m : b ∈ Λ) (z : b i i = 0) {r} (c : o i ≤ o r) (w : ∀ l, o l < o j → b r l = 0) : f (b r j) = 0 := by
    refine (mul_eq_zero_iff_right ne).1 (.trans (Finset.sum_eq_single_of_mem (f := fun l => f (b r l) * v l) j (Finset.mem_univ _) fun l _ e => ?_).symm
      (ih (b.map f *ᵥ v) (fun a x y => ?_) r c))
    · obtain c | c := (h.inj.ne e).lt_or_gt
      · simp [w l c]
      · exact mul_eq_zero_of_right _ (by_contra fun n => c.not_ge (mx l ⟨by omega, n⟩))
    · rw [mulVec_mulVec, ← Matrix.map_mul]; exact H _ (h.mul a x b m) fun r l c => h.step m z y r l (by omega)
  obtain ⟨e, b, m, z, w | w⟩ := h.rig i j (by rintro rfl; omega) fun b m z => key m z (by omega) (h.tri b m j)
  · exact w (key m z le_rfl fun l c => h.col m z (by omega) le_rfl)
  · exact w (by rw [h.tri b m j i lt, map_zero])

theorem Rig.flag {W : Type} [Monoid W] {α : W →* Matrix ι ι A} (h : Rig f o (.range α)) (D : W → Matrix ι ι k)
    (mul : ∀ a b, D (a * b) = (α a).map f * D b + D a * (α b).map f) (zero : ∀ a, α a = 0 → D a = 0) :
    ∃ X : Matrix ι ι k, ∀ b i j, α b i i = 0 → o i ≤ o j → ((α b).map f * X + D b - X * (α b).map f) j i = 0 := by
  let L (i) : Submodule k (ι → k) :=
    { carrier := {v | ∃ x, ∀ a, (∀ r l, o l ≤ o i → α a r l = 0) → (α a).map f *ᵥ x + D a *ᵥ v = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨x, e⟩ ⟨y, e'⟩ => ⟨x + y, fun a c => by rw [mulVec_add, mulVec_add, add_add_add_comm, e a c, e' a c, add_zero]⟩
      smul_mem' := fun s _ ⟨x, e⟩ => ⟨s • x, fun a c => by rw [mulVec_smul, mulVec_smul, ← smul_add, e a c, smul_zero]⟩ }
  have mem i : (fun j => if i = j then 1 else 0) ∈ L i := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ m => by
    refine h.dual.ker (-o i) (fun l => φ fun j => if l = j then 1 else 0) (fun a ⟨b, e⟩ z => funext fun r => ?_) i le_rfl
    obtain rfl : (α b)ᵀ = a := congrArg transpose e
    refine (φ.pi_apply_eq_sum_univ fun l => f (α b l r)).symm.trans ((Submodule.mem_dualAnnihilator _).1 m _ ⟨(D b · r), fun a c => funext fun s => ?_⟩)
    exact congrFun₂ ((mul a b).symm.trans (zero _ ((map_mul ..).trans (Matrix.ext fun x y => Finset.sum_eq_zero fun l _ =>
      (le_or_gt (o l) (o i)).elim (fun e => mul_eq_zero_of_left (c x l e) _) fun e => mul_eq_zero_of_right _ (z y l (by omega)))))) s r
  choose x hx using mem
  obtain ⟨X, hX⟩ : ∃ X : Matrix ι ι k, ∀ a i, (∀ r l, o l ≤ o i → α a r l = 0) → ∀ r, ((α a).map f * X + D a - X * (α a).map f) r i = 0 :=
    ⟨(of x)ᵀ, fun a i c r => by simpa [mul_apply, mulVec, dotProduct, c _ i] using congrFun (hx i a c) r⟩
  let E a := (α a).map f * X + D a - X * (α a).map f
  refine ⟨X, fun b i j z => h.ker (o i) (E b · i) (Set.forall_mem_range.2 fun a c => funext fun r => ?_) j⟩
  have : (α a).map f * E b = E (a * b) - E a * (α b).map f := by simp only [E, mul, map_mul α, Matrix.map_mul]; noncomm_ring
  refine (congrFun₂ this r i).trans (sub_eq_zero.2 ((hX _ i (by rw [map_mul α]; exact h.step ⟨b, rfl⟩ z c) r).trans (Finset.sum_eq_zero fun l _ => ?_).symm))
  obtain e | e := lt_or_ge (o l) (o i)
  · exact mul_eq_zero_of_left (hX a l (fun _ _ x => c _ _ (x.trans_lt e)) r) _
  · simp [h.col ⟨b, rfl⟩ z le_rfl e]

open TrivSqZeroExt

def fs : Matrix ι ι (DualNumber A) →ₐ[A] Matrix ι ι A := (fstHom A A A).mapMatrix
def sn : Matrix ι ι (DualNumber A) →ₗ[A] Matrix ι ι A := (sndHom A A).mapMatrix
def tl : Matrix ι ι (DualNumber A) →ₗ[A] A := traceLinearMap ι A A ∘ₗ sn

section
variable (a b : Matrix ι ι (DualNumber A))
theorem fs_apply (i j) : fs a i j = (a i j).fst := rfl
theorem sn_apply_eq_snd (i j) : sn a i j = (a i j).snd := rfl
theorem tangentTrace_apply : tl a = (sn a).trace := rfl
theorem tl_eq_trace_snd : tl a = a.trace.snd := (snd_sum _ _).symm
theorem dualNumberSndMatrix_mul : sn (a * b) = fs a * sn b + sn a * fs b := by ext; simp [fs_apply, sn_apply_eq_snd, mul_apply, snd_sum, Finset.sum_add_distrib]
theorem dualNumberSndMatrix_one : sn (1 : Matrix ι ι (DualNumber A)) = 0 := by simpa using dualNumberSndMatrix_mul (1 : Matrix ι ι (DualNumber A)) 1
variable {a b}
theorem dualNumber_matrix_ext (h : fs a = fs b) (k : sn a = sn b) : a = b := Matrix.ext fun i j => TrivSqZeroExt.ext (congrFun₂ h i j) (congrFun₂ k i j)

theorem eq_zero_of_tl_mul_eq_zero {G : Type} {r : G → Matrix ι ι (DualNumber A)} (s : Submodule.span A (.range fun g => fs (r g)) = ⊤) (z : fs a = 0)
    (H : ∀ g, tl (r g * a) = 0) : a = 0 := dualNumber_matrix_ext (by simpa) <| ext_iff_trace_mul_left.2 fun x => by
  simpa using LinearMap.congr_fun (f := traceLinearMap ι A A ∘ₗ .mulRight A (sn a)) (g := 0)
    (LinearMap.ext_on_range s fun g => by simpa [tangentTrace_apply, dualNumberSndMatrix_mul, z] using H g) x
end

theorem exists_trace [CharZero k] [Nonempty ι] {M : Matrix ι ι k} (u : IsUnit M) : ∃ m, (M ^ (m + 1)).trace ≠ 0 := by
  by_contra! H
  have := congrArg trace M.aeval_self_charpoly
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at this
  exact (M.isUnit_iff_isUnit_det.1 u).ne_zero (by simpa [H, det_eq_sign_charpoly_coeff] using this)

theorem charpoly_section [Nonempty ι] (s : Matrix ι ι k →ₐ[k] Matrix ι ι (DualNumber k)) (e : ∀ m, fs (s m) = m) (m i) : ((s m).charpoly.coeff i).snd = 0 := by
  obtain ⟨z⟩ := ‹Nonempty ι›
  let c : Matrix ι ι k →ₐ[k] Matrix ι ι (DualNumber k) := (Algebra.ofId k _).mapMatrix
  have e' m : fs (c m) = m := rfl
  obtain ⟨P, one, H⟩ : ∃ P, fs P = 1 ∧ s m * P = P * c m := by
    refine ⟨∑ i, s (single i z 1) * c (single z i 1), by simp [e, e', sum_single_one], ?_⟩
    induction m using Matrix.induction_on with
    | h_add a b x y => rw [map_add, map_add, add_mul, mul_add, x, y]
    | h_std_basis i j x =>
      rw [show single i j x = x • single i j 1 by simp, map_smul, map_smul, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul,
        Fintype.sum_eq_single j fun l h => by simp [← mul_assoc, ← map_mul s, h.symm], Fintype.sum_eq_single i fun l h => by simp [mul_assoc, ← map_mul c, h],
        ← mul_assoc, ← map_mul s, mul_assoc, ← map_mul c]
      simp
  obtain ⟨P, rfl⟩ : IsUnit P := P.isUnit_iff_isUnit_det.2 (isUnit_iff_isUnit_fst.2 (by
    rw [show P.det.fst = (fs P).det from (fstHom k k k).map_det P, one]; simp))
  rw [(Units.eq_mul_inv_iff_mul_eq _).2 H, charpoly_mul_comm, Units.inv_mul_cancel_left, show c m = m.map (algebraMap k _) from rfl, charpoly_map,
    Polynomial.coeff_map]; rfl

theorem twist [CharZero k] [Nonempty ι] {G : Type} [Group G] {Γ : Subgroup G} [N : Γ.Normal] (r : G →* Matrix ι ι (DualNumber k))
    (s : Submodule.span k (.range fun g : Γ => fs (r g)) = ⊤) (H : ∀ g ∈ Γ, tl (r g) = 0) {g} (hg : ∀ m : ℕ, tl (r (g ^ m)) = 0) {h} (hh : h ∈ Γ) (i) :
    ((r (g * h) - 1).charpoly.coeff i).snd = 0 := by
  let 𝒜 := Algebra.adjoin k (Γ.toSubmonoid.map r : Set (Matrix ι ι (DualNumber k)))
  have mem {x} (m : x ∈ Γ) : r x ∈ 𝒜 := Algebra.subset_adjoin ⟨x, m, rfl⟩
  have ind (W : Submodule k _) (w : ∀ x ∈ Γ, r x ∈ W) : 𝒜.toSubmodule ≤ W := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]; exact Submodule.span_le.2 (Set.image_subset_iff.2 w)
  have t {a} (m : a ∈ 𝒜) : tl a = 0 := ind (LinearMap.ker tl) H m
  have inj {a b} (x : a ∈ 𝒜) (y : b ∈ 𝒜) (e : fs a = fs b) : a = b :=
    sub_eq_zero.1 (eq_zero_of_tl_mul_eq_zero s (by simp [e]) fun g => t (mul_mem (mem g.2) (sub_mem x y)))
  have sur m : ∃ a ∈ 𝒜, fs a = m :=
    (s.ge.trans ((Submodule.span_le (p := (𝒜.map fs).toSubmodule)).2 (Set.range_subset_iff.2 fun g => ⟨_, mem g.2, rfl⟩))) (Submodule.mem_top (x := m))
  suffices r g ∈ 𝒜 by
    let e := AlgEquiv.ofBijective (fs.comp 𝒜.val) ⟨fun a b e => Subtype.ext (inj a.2 b.2 e), fun m => let ⟨a, x, e⟩ := sur m; ⟨⟨a, x⟩, e⟩⟩
    simpa using charpoly_section (𝒜.val.comp e.symm.toAlgHom) e.apply_symm_apply (e ⟨_, sub_mem (mul_mem this (mem hh)) (one_mem _)⟩) i
  obtain ⟨z, m, one⟩ : ∃ z, r g * z ∈ 𝒜 ∧ fs z = 1 :=
    let ⟨a, m, e⟩ := sur (fs (r g))
    ⟨r g⁻¹ * a, by rwa [← mul_assoc, ← map_mul r, mul_inv_cancel, r.map_one, one_mul], by rw [map_mul fs, e, ← map_mul fs, ← map_mul r]; simp⟩
  have cm : LinearMap.mulRight k (sn z) = .mulLeft k (sn z) := LinearMap.ext_on_range s fun x => by
    have : r g * (r x * z) ∈ 𝒜 := by
      have := mul_mem (mem (N.conj_mem x x.2 g)) m
      rwa [← mul_assoc, ← map_mul r, inv_mul_cancel_right, map_mul r, mul_assoc] at this
    simpa [dualNumberSndMatrix_mul, one, add_comm (sn _)] using congrArg sn (((Group.isUnit g).map r).mul_left_cancel ((inj this (mul_mem m (mem x.2)) (by simp [one])).trans (mul_assoc ..)))
  obtain ⟨c, e⟩ := mem_range_scalar_of_commute_single (M := sn z) fun _ _ _ => LinearMap.congr_fun cm _
  rw [scalar_apply, ← smul_one_eq_diagonal] at e
  have pw (j : ℕ) : sn (z ^ j) = (j * c) • 1 := by
    induction j with
    | zero => simp [dualNumberSndMatrix_one]
    | succ j ih => simp [pow_succ', dualNumberSndMatrix_mul, one, ih, ← e, add_mul, add_smul]
  obtain ⟨j, ne⟩ := exists_trace (((Group.isUnit g).map r).map fs)
  have := t (pow_mem m (j + 1))
  rw [Commute.mul_pow (dualNumber_matrix_ext (by simp [one]) (by simp [dualNumberSndMatrix_mul, one, ← e, add_comm])), tangentTrace_apply, dualNumberSndMatrix_mul, pw, map_pow fs z, one, one_pow, mul_one, trace_add, ← tangentTrace_apply,
    ← map_pow r, hg] at this
  obtain rfl : c = 0 := by simpa [ne, Nat.cast_add_one_ne_zero] using this
  rwa [show z = 1 from dualNumber_matrix_ext (by simpa) (by simp [← e, dualNumberSndMatrix_one]), mul_one] at m

end ArtinAllFields.EF.RankInduction₂.InnerPoints
