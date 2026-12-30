import Gln.GaussianModel.Cohomology.Formula.Marriage.Main

noncomputable section
namespace GaussianCohomology.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology
open RamanujanBound (IsHard)
variable {R N J κ : Type} [OpField R] [Ring N] {ρ : R →+* N} {S : Set Site} {z : J → R} {B : Subring N} {U V W : Submodule N N} {ε c : ℝ} {Λ : Set N}

def plus (B : Subring N) (ν : Submodule N N → ℝ) (U V : Submodule N N) : ℝ := sSup (ν '' {W | Definable B W ∧ V ≤ W ∧ W ≤ U})

variable {ν : Submodule N N → ℝ}

theorem le_plus (b : BddAbove (.range ν)) (d : Definable B W) (lo : V ≤ W) (hi : W ≤ U) : ν W ≤ plus B ν U V :=
  le_csSup (b.mono (Set.image_subset_range ..)) ⟨W, ⟨d, lo, hi⟩, rfl⟩

theorem IsFormula.plus_le (h : IsFormula B U V) (l : ∀ W, Definable B W → V ≤ W → W ≤ U → ν W ≤ c) : plus B ν U V ≤ c :=
  csSup_le ⟨_, U, ⟨h.top, h.le, le_rfl⟩, rfl⟩ (Set.forall_mem_image.2 fun W m => l W m.1 m.2.1 m.2.2)

theorem IsFormula.exists_near (h : IsFormula B U V) (ν) (pos : 0 < ε) : ∃ W, Definable B W ∧ V ≤ W ∧ W ≤ U ∧ plus B ν U V - ε < ν W := by
  by_contra! n; linarith [h.plus_le n]

variable (S z) in
structure IsHom (f : R) : Prop where
  lies : Lies S f
  commute (j) : Commute (z j) f

theorem IsHom.keeps {f : R} (h : IsHom S z f) (o : Λ ⊆ off ρ S) (d : Definable (words (ρ ∘ z) Λ) U) : ρ f ∈ keeping U :=
  d.keeps fun _ m => Eq.symm <| words_le (B := .centralizer {ρ f}) (fun j _ e => e ▸ ((h.commute j).map ρ).symm)
    (fun _ m _ e => let ⟨_, _, d, w⟩ := mem_off.1 (o m); e ▸ FormsAsCovers.Hall.wild_commute w h.lies d.symm) m _ rfl

variable [Norm N] [Neumann N]

def gain (x f : N) (U V : Submodule N N) : ℝ := exc (img U x) V - exc (img U f) V

theorem bddAbove_gain {x f : N} : BddAbove (.range (gain x f U)) := ⟨1, Set.forall_mem_range.2 fun _ => (sub_le_self _ (relDim_nonneg₃ ..)).trans (relDim_le_one ..)⟩

def coker (x f ψ : N) (U V : Submodule N N) : ℝ := exc (img U x) (img U (f * ψ * x) ⊔ V)

theorem gain_le_coker {x f : N} (ψ : N) (l : V ≤ W) (k : x ∈ keeping W) : gain x f U W ≤ coker x f ψ U V + exc (img W ψ) W := by
  have a := relDim_triangle₃ (img U x) (img U (f * ψ * x) ⊔ V) W
  have b := relDim_sup_le (img U (f * ψ * x)) V W
  have c := (relDim_mono le_rfl (mem_keeping.1 k)).trans (relDim_img_le (img U (f * ψ)) W x)
  have d := relDim_img_le (img U f) W ψ
  rw [img_img] at c d
  unfold gain coker; linarith [relDim_of_le l, relDim_triangle₃ (img U (f * ψ)) (img W ψ) W]

theorem coker_le_gain {x f ψ : N} (l : V ≤ U) (i : x * x = x) (kU : f ∈ keeping U) (kV : x ∈ keeping V) (k : x ∈ keeping (W ⊓ U ⊔ V)) :
    coker x f ψ U V + exc (img (img U f) ψ) (pre V x) ≤ gain x f U (W ⊓ U ⊔ V) + (exc (img U f) W + exc W (pre V x)) + exc (img U ψ) U := by
  have a := relDim_sup (img U x) (img U (f * ψ * x)) V
  rw [sup_comm, relDim_sup] at a
  have b : exc (img U (f * ψ * x)) (img U x ⊔ V) ≤ exc (img U ψ) U := by
    refine le_trans ?_ (relDim_img_le _ _ x); rw [← img_img, ← img_img]; gcongr; exacts [mem_keeping.1 kU, le_sup_left]
  have c := rank_add_of_idem le_sup_right (sup_le inf_le_right l) k i
  have d : exc (img (W ⊓ U ⊔ V) x) V ≤ exc W (pre V x) := by
    rw [relDim_img_eq_relDim_pre, ← relDim_sup_self (A := W)]; gcongr; exacts [inf_le_left, kV]
  have e : exc (img U f) (W ⊓ U ⊔ V) ≤ exc (img U f) W := by
    rw [← relDim_inf_self (C := W), inf_comm (img U f)]; gcongr; exact le_sup_of_le_left (inf_le_inf_left _ (mem_keeping.1 kU))
  rw [← relDim_img_eq_relDim_pre, img_img, img_img, ← mul_assoc]; unfold gain coker; linarith

theorem eventually_plus_le {x : R} (hx : IsHom S z x) (f : N) (o : Λ ⊆ off ρ S) (h : IsFormula (words (ρ ∘ z) Λ) U V) (pos : 0 < ε) :
    ∀ᶠ ψ in homs S z, plus (words (ρ ∘ z) Λ) (gain (ρ x) f U) U V ≤ coker (ρ x) f (ρ ψ) U V + ε := by
  obtain ⟨W, d, l, -, n⟩ := h.exists_near (gain (ρ x) f U) (half_pos pos)
  filter_upwards [(d.tendsto_homs o).eventually_le_const (half_pos pos)] with ψ k
  linarith [gain_le_coker (f := f) (U := U) (ρ ψ) l (hx.keeps o d)]

theorem frequently_generic [IsHard (lin R)] [Finite J] [Finite κ] (c : S.Countable) (lies : Lies S z) {x f : κ → R} (hx : ∀ k, IsHom S z (x k))
    (i : ∀ k, x k * x k = x k) (hf : ∀ k, IsHom S z (f k)) {Λ : κ → Set N} (co : ∀ k, Coeffs ρ S (Λ k)) {U V : κ → Submodule N N}
    (h : ∀ k, IsFormula (words (ρ ∘ z) (Λ k)) (U k) (V k)) (pos : 0 < ε) : ∃ᶠ ψ in homs S z, ∀ k,
      |coker (ρ (x k)) (ρ (f k)) (ρ ψ) (U k) (V k) - plus (words (ρ ∘ z) (Λ k)) (gain (ρ (x k)) (ρ (f k)) (U k)) (U k) (V k)| ≤ ε := by
  have := Fintype.ofFinite κ
  have mem {x : R} (l : Lies S x) (k) := arrow_mem_words (fun x : lying R S => ρ x) (Λ k) ⟨x, l⟩
  have le (k) : words (ρ ∘ z) (Λ k) ≤ words (fun x : lying R S => ρ x) (Λ k) := words_le (fun j => mem (lies.apply j) k) fun _ => mem_words
  obtain ⟨W, d, m⟩ := marriage c lies co (fun k => ((h k).top.mono (le k)).img (mem (hf k).lies k)) (fun k => ((h k).bot.mono (le k)).pre (mem (hx k).lies k)) (half_pos pos)
  refine m.mp ?_
  filter_upwards [eventually_all.2 fun k => eventually_plus_le (hx k) (ρ (f k)) (co k).off (h k) pos,
    eventually_all.2 fun k => ((h k).top.tendsto_homs (co k).off).eventually_le_const (half_pos pos)] with ψ a b m k
  replace d := ((d k).inf (h k).top).sup (h k).bot
  have p := coker_le_gain (ψ := ρ ψ) (h k).le (by rw [← map_mul, i k]) ((hf k).keeps (co k).off (h k).top) ((hx k).keeps (co k).off (h k).bot) ((hx k).keeps (co k).off d)
  have q := le_plus (ν := gain (ρ (x k)) (ρ (f k)) (U k)) bddAbove_gain d le_sup_right (sup_le inf_le_right (h k).le)
  exact abs_le.2 ⟨by linarith [a k], by linarith [b k, m k]⟩

def Dominated (B : Subring N) (x f x' y' : N) : Prop := ∀ U V, IsFormula B U V → gain x f U V ≤ plus B (gain x' y' U) U V

end GaussianCohomology.Formula
