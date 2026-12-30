import Gln.GaussianModel.AllRanks.Complexes.ReesAlgebra
import Gln.GaussianModel.AllRanks.Complexes.Defs
import Gln.GaussianModel.AllRanks.Families.Defs
import Gln.GaussianModel.AllRanks.Toric.Chow
import Gln.GaussianModel.AllRanks.Toric.ConvexPolytopes

noncomputable section
namespace Grand
open Toric RamanujanBound RamanujanBound.Axes Filter

variable {E : Type} [AddCommGroup E] {D D' P Q H : Val E → ℝ} {φ ψ : E}

def Toric.full {α : Type*} [CompleteLattice α] (N : (Val E → ℝ) → α) (D : Val E → ℝ) : α := ⨆ P : {P // IsPolytope P ∧ P ≤ D}, N P

section
variable {α : Type*} [CompleteLattice α] {N : (Val E → ℝ) → α}

theorem Toric.le_full (p : IsPolytope P) (l : P ≤ D) : N P ≤ full N D := le_iSup_of_le ⟨P, p, l⟩ le_rfl

theorem Toric.full_mono (l : D ≤ D') : full N D ≤ full N D' := iSup_le fun P => le_full P.2.1 (P.2.2.trans l)

theorem Toric.full_eq (p : IsPolytope P) (h : ∀ Q, IsPolytope Q → Q ≤ P → N Q ≤ N P) : full N P = N P :=
  (iSup_le fun Q => h _ Q.2.1 Q.2.2).antisymm (le_full p le_rfl)

end

namespace ToricAlg
variable (𝒜 : ToricAlg E)

theorem smul_mem_full {R M : Type} [Ring R] [AddCommGroup M] [Module R M] [Module 𝒜.A M] {N : (Val E → ℝ) → Submodule R M}
    (h : ∀ {P Q a m}, IsPolytope P → IsPolytope Q → a ∈ 𝒜.sec P → m ∈ N Q → a • m ∈ N (P + Q)) {a m} (ha : a ∈ full 𝒜.sec D) (hm : m ∈ full N D') :
    a • m ∈ full N (D + D') := by
  refine Submodule.iSup_induction _ (motive := fun a => a • m ∈ _) ha (fun P a ha => ?_) (by simp) fun _ _ a b => by rw [add_smul]; exact add_mem a b
  exact Submodule.iSup_induction _ (motive := fun m => a • m ∈ _) hm (fun Q m hm => le_full (N := N) (P.2.1.add Q.2.1) (add_le_add P.2.2 Q.2.2)
    (h P.2.1 Q.2.1 ha hm)) (by simp) fun _ _ a b => by rw [smul_add]; exact add_mem a b

theorem mul_mem_full {a b} (ha : a ∈ full 𝒜.sec D) (hb : b ∈ full 𝒜.sec D') : a * b ∈ full 𝒜.sec (D + D') := 𝒜.smul_mem_full 𝒜.mul_mem ha hb

theorem unit_mem_full (l : lin φ ≤ D) : 𝒜.unit φ ∈ full 𝒜.sec D := le_full (N := 𝒜.sec) (isPolytope_lin φ) l (𝒜.unit_mem φ)

theorem one_mem_full (l : 0 ≤ D) : 1 ∈ full 𝒜.sec D := 𝒜.unit.map_zero_eq_one ▸ 𝒜.unit_mem_full (by rwa [map_zero])

end ToricAlg

namespace GradedComplexes

scoped instance : DecidableEq (Val E → ℝ) := Classical.decEq _

theorem exists_dvd {ι : Type} [Finite ι] {D : ι → Val E → ℝ} (z : ∀ i, 0 ≤ D i) (p : ∀ i, IsPolytope (H - D i)) (h : ∀ G, ∃ i, D i G = 0) (l : lin ψ ≤ H) :
    ∃ (k : ℕ) (i : ι), lin (k • ψ) ≤ k • H - D i := by
  have := Fintype.ofFinite ι
  choose s a b using fun i => isPolytope_iff.1 (p i)
  obtain ⟨c, pos, e, one⟩ := exists_mean (s := Finset.univ.sigma s) (a := fun i => lin i.2) (ψ := lin ψ) fun G => by
    obtain ⟨i, z⟩ := h (G.comp lin)
    obtain ⟨φ, m, e⟩ := b i (G.comp lin)
    exact ⟨⟨i, φ⟩, by simpa, (l (G.comp lin)).trans (by simpa [z] using e.ge)⟩
  obtain ⟨i, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  obtain ⟨k, big⟩ := exists_lt_nsmul (Rat.cast_pos (K := ℝ) |>.2 ((pos i).lt_of_ne' n)) 1
  refine ⟨k, i.1, fun G => ?_⟩
  have w j (m : j ∈ Finset.univ.sigma s) : D j.1 G ≤ H G - G j.2 := le_sub_comm.1 (a _ _ (Finset.mem_sigma.1 m).2 G)
  have := Finset.single_le_sum (f := fun j => c j * (H G - G j.2)) (fun j m => mul_nonneg (mod_cast pos j) ((z _ G).trans (w j m))) m
  replace e : ∑ j ∈ Finset.univ.sigma s, c j * G j.2 = G ψ := by simpa [Rat.smul_def] using congrFun e G
  rw [Finset.sum_congr rfl fun _ _ => mul_sub .., Finset.sum_sub_distrib, e, ← Finset.sum_mul, ← Rat.cast_sum, one, Rat.cast_one, one_mul] at this
  have p : 0 ≤ D i.1 G := z _ G
  simp only [lin_apply, map_nsmul, Pi.sub_apply, Pi.smul_apply]; simp only [nsmul_eq_mul] at *
  nlinarith [w i m, mul_le_mul_of_nonneg_left this k.cast_nonneg]

variable (E) in
structure Fan where
  G : AddSubgroup (Val E → ℝ)
  r : ℕ
  x : Fin (r + 1 + 1) → E
  h : G
  le (i) : lin (x i) ≤ h
  exists_eq (v : Val E) : ∃ i, v (x i) = h.1 v
  mem_iff {D : Val E → ℝ} : D ∈ G ↔ ∃ n : ℕ, Dominates (n • h.1) D

namespace Fan
variable (X : Fan E)

theorem polytope : IsPolytope X.h.1 := isPolytope_of_finite X.x X.le X.exists_eq

theorem toric (D : X.G) : IsToric D.1 := let ⟨n, h⟩ := X.mem_iff.1 D.2; ⟨_, _, h.1, X.polytope.nsmul n, by simp⟩

theorem mem_of_dominates (m : H ∈ X.G) (d : Dominates H D) : D ∈ X.G := X.mem_iff.2 ((X.mem_iff.1 m).imp fun _ h => d.mono h.2)

theorem mem_of_sub (m : H ∈ X.G) (p : IsPolytope P) (q : IsPolytope (H - P)) : P ∈ X.G := X.mem_of_dominates m ((Dominates.self p).mono q)

theorem lin_mem (φ : E) : lin φ ∈ X.G := X.mem_of_dominates X.h.2 (.unit X.polytope φ)

theorem exists_h_eq (p : IsPolytope H) : ∃ X : Fan E, X.h = H := by
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  have : Nonempty s := let ⟨φ, m, _⟩ := b 0; ⟨⟨φ, m⟩⟩
  obtain ⟨e⟩ : Nonempty (s ↪ Fin (s.card + 1 + 1)) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  exact ⟨⟨⟨⟨⟨{D | ∃ n : ℕ, Dominates (n • H) D}, fun ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, add_smul m n H ▸ a.add b⟩⟩, 0, .zero (p.nsmul 0)⟩, .imp fun _ => .neg⟩,
    s.card, fun i => (Function.invFun e i).1, ⟨H, 1, by simpa using Dominates.self p⟩, fun _ => a _ (Subtype.prop _),
    fun v => let ⟨φ, m, w⟩ := b v; ⟨e ⟨φ, m⟩, by rwa [Function.leftInverse_invFun e.injective]⟩, .rfl⟩, rfl⟩

end Fan

def fine : Filter (Fan E) where
  sets := {S | ∃ H, IsPolytope H ∧ ∀ X : Fan E, H ∈ X.G → X ∈ S}
  univ_sets := ⟨0, .zero, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨H, p, h⟩ l => ⟨H, p, fun X m => l (h X m)⟩
  inter_sets := fun ⟨_, p, a⟩ ⟨_, q, b⟩ => ⟨_, p.add q, fun X m => ⟨a X (X.mem_of_sub m p (by simpa)), b X (X.mem_of_sub m q (by simpa))⟩⟩

instance : (fine (E := E)).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, p, h⟩ => let ⟨X, e⟩ := Fan.exists_h_eq p; ⟨X, h X (e ▸ X.h.2)⟩

theorem eventually_mem (h : IsToric D) : ∀ᶠ X : Fan E in fine, D ∈ X.G := h.exists_dominates.imp fun _ d => ⟨d.1, fun X m => X.mem_of_dominates m d.2⟩

theorem eventually_fine {p : Fan E → Prop} : (∀ᶠ X in fine, p X) ↔ ∃ H, IsPolytope H ∧ ∀ X, H ∈ X.G → p X := .rfl

attribute [irreducible] fine

variable (𝒜 : ToricAlg E) (G : AddSubgroup (Val E → ℝ))

abbrev filt (D : G) : Submodule ℚ 𝒜.A := full 𝒜.sec D

instance : SetLike.GradedMonoid (filt 𝒜 G) where
  one_mem := 𝒜.one_mem_full le_rfl
  mul_mem _ _ _ _ := 𝒜.mul_mem_full

abbrev graded := Rees.deg (filt 𝒜 G)

variable {G}

abbrev secForm (D : G) (a : 𝒜.A) (h : a ∈ full 𝒜.sec D) (c : ∀ b, Commute a b) : Form (graded 𝒜 G) :=
  ⟨D, .of _ D a h, Rees.of_mem .., Rees.central (Rees.of_mem ..) (by rwa [Rees.val_of])⟩

abbrev unitForm (D : G) (φ : E) (l : lin φ ≤ D) := secForm 𝒜 D (𝒜.unit φ) (𝒜.unit_mem_full l) (𝒜.central φ)

abbrev oneForm (D : G) (l : 0 ≤ D.1) := secForm 𝒜 D 1 (𝒜.one_mem_full l) .one_left

variable {𝒜} in
theorem mem_of_dvd {I : Ideal (Rees (filt 𝒜 G))} {x y} {a b : G} (hx : x ∈ graded 𝒜 G a) (hy : y ∈ graded 𝒜 G b) (m : y ∈ I) {c}
    (hc : c ∈ full 𝒜.sec (a - b).1) (e : Rees.val _ x = c * Rees.val _ y) : x ∈ I :=
  (Rees.ext hx (sub_add_cancel a b ▸ SetLike.mul_mem_graded (Rees.of_mem (F := filt 𝒜 G) (a - b) c hc) hy) (by simp [e])).symm ▸ I.mul_mem_left _ m

variable (X : Fan E)

theorem exists_pow_mem' {I : Ideal (Rees (filt 𝒜 X.G))} (Q : X.G) {ι : Type} [Finite ι] {s : ι → E} (a : ∀ j, lin (s j) ≤ Q) (b : ∀ v : Val E, ∃ j, v (s j) = Q.1 v)
    (h : ∀ j, (unitForm 𝒜 Q _ (a j)).x ∈ I) (i) : ∃ n : ℕ, (unitForm 𝒜 X.h _ (X.le i)).x ^ n ∈ I := by
  obtain ⟨n, -, d⟩ := X.mem_iff.1 Q.2
  obtain ⟨k, j, l⟩ := exists_dvd (D := fun j => Q - lin (s j)) (H := n • X.h.1) (ψ := n • X.x i) (fun j => sub_nonneg.2 (a j))
    (fun j => sub_add _ Q.1 _ ▸ d.add (isPolytope_lin (s j))) (fun v => (b v).imp fun _ e => sub_eq_zero.2 e.symm)
    (map_nsmul lin n (X.x i) ▸ nsmul_le_nsmul_right (X.le i) n)
  refine ⟨k * n, mem_of_dvd (SetLike.pow_mem_graded _ (Rees.of_mem ..)) (Rees.of_mem ..) (h j) (𝒜.unit_mem_full (φ := k • n • X.x i - s j) ?_) ?_⟩
  · grw [map_sub, l]; exact le_of_eq (by push_cast; module)
  · simp [← AddChar.map_add_eq_mul, ← AddChar.map_nsmul_eq_pow, mul_smul]

theorem exists_pow_mem {I : Ideal (Rees (filt 𝒜 X.G))} (Q : X.G) (p : IsPolytope Q.1) (h : ∀ φ l, (unitForm 𝒜 Q φ l).x ∈ I) :
    ∀ i, ∃ n : ℕ, (unitForm 𝒜 X.h _ (X.le i)).x ^ n ∈ I :=
  let ⟨s, a, b⟩ := isPolytope_iff.1 p
  exists_pow_mem' 𝒜 X Q (ι := s) (fun φ => a _ φ.2) (fun v => let ⟨φ, m, e⟩ := b v; ⟨⟨φ, m⟩, e⟩) fun _ => h ..

abbrev axes : Axes (graded 𝒜 X.G) (X.r + 1) where
  h := X.h
  x i := (unitForm 𝒜 X.h _ (X.le i)).x
  mem _ := Rees.of_mem ..
  central _ := Form.central _
  strong g :=
    let ⟨n, d, _⟩ := X.mem_iff.1 g.2
    exists_pow_mem 𝒜 X (g + (n : ℤ) • X.h) (by rwa [add_comm, natCast_zsmul]) fun _ _ => Ideal.subset_span (Set.mem_iUnion.2 ⟨n, Rees.of_mem ..⟩)

abbrev unitLine (τ : E) (m : seg τ ∈ X.G) : (axes 𝒜 X).Line :=
  ⟨⟨_, m⟩, (oneForm 𝒜 ⟨_, m⟩ (seg_nonneg τ)).cen, (unitForm 𝒜 ⟨_, m⟩ τ (lin_le_seg τ)).cen, Rees.of_mem .., Rees.of_mem ..,
    exists_pow_mem' 𝒜 X ⟨_, m⟩ (s := ![0, τ]) (by simp [seg_nonneg, lin_le_seg]) (fun v => by simpa [seg] using le_total ..) fun j =>
      Ideal.subset_span (by fin_cases j <;> simp)⟩

theorem noZero_of_apart {ι : Type} [Finite ι] (D : ι → X.G) (z : ∀ i, 0 ≤ (D i).1) (h : ∀ v, ∃ i, (D i).1 v = 0) :
    (axes 𝒜 X).NoZero (Form.x '' .range fun i => oneForm 𝒜 (D i) (z i)) := by
  obtain ⟨n, p⟩ := (eventually_all.2 fun i => (X.mem_iff.1 (D i).2).elim fun m d => (eventually_ge_atTop m).mono fun n l =>
    (d.mono (H' := n • X.h.1) (by rw [sub_eq_add_neg, ← sub_nsmul _ l]; exact X.polytope.nsmul _)).2).exists
  refine fun j => ?_
  obtain ⟨k, i, l⟩ := exists_dvd z p h (ψ := n • X.x j) (map_nsmul lin n (X.x j) ▸ nsmul_le_nsmul_right (X.le j) n)
  exact ⟨k * n, mem_of_dvd (SetLike.pow_mem_graded _ (Rees.of_mem ..)) (oneForm 𝒜 (D i) (z i)).mem (Ideal.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩)
    (𝒜.unit_mem_full (l.trans_eq (by push_cast; module))) (by simp [← AddChar.map_nsmul_eq_pow, mul_smul])⟩

end GradedComplexes
end Grand
