import Gln.ForMathlib.WittJet.Teichmuller
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {K A M : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [AddCommMonoid M]

variable (p) in
noncomputable def coeffSubring (n : ℕ) (R : Subring A) : Subring (WittVector p A) :=
  ((truncate n).comp (map R.subtype)).range.comap (truncate n)

theorem mem_coeffSubring {n : ℕ} {R : Subring A} {x : WittVector p A} :
    x ∈ coeffSubring p n R ↔ ∀ j < n, x.coeff j ∈ R := by
  suffices (∃ y : WittVector p R, ∀ j < n, y.coeff j = x.coeff j) ↔ ∀ j < n, x.coeff j ∈ R by
    simpa [coeffSubring, TruncatedWittVector.ext_iff, Fin.forall_iff]
  refine ⟨fun ⟨y, hy⟩ j hj => hy j hj ▸ (y.coeff j).2, fun h => ?_⟩
  exact ⟨mk p fun j => if hj : j < n then ⟨_, h j hj⟩ else 0, fun j hj => by simp [hj]⟩

def IsIsobaricBelow (𝒜 : M → Submodule K A) (n : ℕ) (c : M) (x : WittVector p A) : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • c)

variable {n : ℕ} {𝒜 : M → Submodule K A} {c c' : M} {x y : WittVector p A}

theorem IsIsobaricBelow.zero : IsIsobaricBelow 𝒜 n c (0 : WittVector p A) := fun j _ => by simp

theorem IsIsobaricBelow.teichmuller {a : A} (ha : a ∈ 𝒜 c) :
    IsIsobaricBelow 𝒜 n c (teichmuller p a) := by
  rintro (_ | j) _
  · simpa using ha
  · simp [teichmuller_coeff_pos]

omit [Fact p.Prime] in
theorem IsIsobaricBelow.mono [PartialOrder M] [IsOrderedAddMonoid M] (mono : Monotone 𝒜)
    (hx : IsIsobaricBelow 𝒜 n c x) (hc : c ≤ c') : IsIsobaricBelow 𝒜 n c' x :=
  fun j hj => mono (nsmul_le_nsmul_right hc _) (hx j hj)

variable [SetLike.GradedMonoid 𝒜]

theorem isIsobaricBelow_iff_mem_reesRing :
    IsIsobaricBelow 𝒜 n c x ↔
      teichmuller p (.single c 1) * map AddMonoidAlgebra.singleZeroRingHom x ∈
        coeffSubring p n (SetLike.reesRing 𝒜).toSubring := by
  simp [IsIsobaricBelow, mem_coeffSubring, coeff_teichmuller_mul, SetLike.single_mem_reesRing]

variable (p n 𝒜) in
noncomputable def isobaricBelow (c : M) : Submodule ℤ (WittVector p A) :=
  AddSubgroup.toIntSubmodule <| .ofSub {x | IsIsobaricBelow 𝒜 n c x} ⟨0, .zero⟩ fun x hx y hy => by
    rw [Set.mem_ofPred_eq, isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
    simpa only [← sub_eq_add_neg, map_sub, mul_sub] using sub_mem hx hy

namespace IsIsobaricBelow

theorem add (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x + y) :=
  (isobaricBelow p n 𝒜 c).add_mem hx hy

theorem sub (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x - y) :=
  (isobaricBelow p n 𝒜 c).sub_mem hx hy

theorem sum {α : Type*} {s : Finset α} {f : α → WittVector p A}
    (hf : ∀ a ∈ s, IsIsobaricBelow 𝒜 n c (f a)) : IsIsobaricBelow 𝒜 n c (∑ a ∈ s, f a) :=
  (isobaricBelow p n 𝒜 c).sum_mem hf

theorem const (a : WittVector p K) : IsIsobaricBelow 𝒜 n 0 (map (algebraMap K A) a) :=
  fun j _ => by simpa using SetLike.algebraMap_mem_graded 𝒜 (a.coeff j)

theorem one : IsIsobaricBelow 𝒜 n 0 (1 : WittVector p A) := by
  simpa using const (𝒜 := 𝒜) (1 : WittVector p K)

theorem mul (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c' y) :
    IsIsobaricBelow 𝒜 n (c + c') (x * y) := by
  rw [isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
  rw [← mul_one (1 : A), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy

instance _root_.WittVector.gradedMonoid_isobaricBelow :
    SetLike.GradedMonoid (isobaricBelow p n 𝒜) where
  one_mem := one
  mul_mem _ _ _ _ := mul

theorem pow (hx : IsIsobaricBelow 𝒜 n c x) (e : ℕ) : IsIsobaricBelow 𝒜 n (e • c) (x ^ e) :=
  SetLike.pow_mem_graded (A := isobaricBelow p n 𝒜) e hx

theorem prod {α : Type*} {s : Finset α} {f : α → WittVector p A} {w : α → M}
    (hf : ∀ a ∈ s, IsIsobaricBelow 𝒜 n (w a) (f a)) :
    IsIsobaricBelow 𝒜 n (∑ a ∈ s, w a) (∏ a ∈ s, f a) :=
  SetLike.prod_mem_graded (isobaricBelow p n 𝒜) w f hf

theorem teichmuller_pow_mul [CharP A p] {m e : ℕ} {u : WittVector p A} (hn : n = m + 1)
    (hu : IsIsobaricBelow 𝒜 n c u) (hx : IsIsobaricBelow 𝒜 n c' (u ^ e * x)) :
    IsIsobaricBelow 𝒜 n (m • c + c') (WittVector.teichmuller p (u.coeff 0 ^ (e + m)) * x) := by
  let y := WittVector.teichmuller p (u.coeff 0) - u
  have hy : IsIsobaricBelow 𝒜 n c y := .sub (teichmuller (by simpa using hu 0 (by omega))) hu
  have term {i k} (sum_eq : i + k = e + m) :
      IsIsobaricBelow 𝒜 n (m • c + c') (y ^ i * (u ^ k * x)) := by
    obtain lt | ⟨l, rfl⟩ := (lt_or_ge m i).imp_right exists_add_of_le
    ·
      let I (i) := RingHom.ker (truncate (p := p) (R := A) i)
      have y_mem : y ∈ I 1 := sub_mem_comm_iff.1 (sub_teichmuller_mem_ker_truncate u)
      have power_mem : y ^ i ∈ I i := by simpa using SetLike.pow_mem_graded i y_mem
      have vanishes : ∀ j < i, (y ^ i * (u ^ k * x)).coeff j = 0 :=
        (mem_ker_truncate i _).1 ((I i).mul_mem_right _ power_mem)
      intro j hj
      simp [vanishes j (by omega)]
    ·
      obtain rfl : k = l + e := by omega
      simpa only [pow_add, add_nsmul, mul_assoc] using ((hy.pow i).mul (hu.pow l)).mul hx
  rw [map_pow, ← sub_add_cancel (WittVector.teichmuller p _) u, (Commute.all y u).add_pow',
    Finset.sum_mul]
  refine sum fun ⟨i, k⟩ mem ↦ ?_
  rw [smul_mul_assoc, mul_assoc]
  exact (isobaricBelow p n 𝒜 _).nsmul_mem (term (by simpa using mem)) _

end IsIsobaricBelow

variable [PartialOrder M] [IsOrderedAddMonoid M] (mono : Monotone 𝒜) {R ι : Type*} [CommRing R]
  {ω : ι → M} {z : ι → WittVector p A} {f : MvPolynomial ι R}
include mono

theorem isobaricBelow_mono : Monotone (isobaricBelow p n 𝒜) :=
  fun _ _ h _ hx => IsIsobaricBelow.mono mono hx h

theorem _root_.WittJet.isIsobaricBelow_eval₂ (σ : R →+* WittVector p K)
    (hz : ∀ i, IsIsobaricBelow 𝒜 n (ω i) (z i)) (hf : f ∈ weightLE R ω c) :
    IsIsobaricBelow 𝒜 n c (eval₂ ((map (algebraMap K A)).comp σ) z f) :=
  eval₂_mem_of_mem_weightLE (isobaricBelow p n 𝒜) (isobaricBelow_mono mono)
    (fun a => IsIsobaricBelow.const (σ a)) hz hf

theorem _root_.WittJet.isIsobaricBelow_eval₂_of_totalDegree_le (σ : R →+* WittVector p K)
    (hc : 0 ≤ c) (hz : ∀ i, IsIsobaricBelow 𝒜 n c (z i)) {e : ℕ} (hf : f.totalDegree ≤ e) :
    IsIsobaricBelow 𝒜 n (e • c) (eval₂ ((map (algebraMap K A)).comp σ) z f) :=
  WittJet.isIsobaricBelow_eval₂ mono σ hz (mem_weightLE_of_totalDegree_le hc hf)

end WittVector
