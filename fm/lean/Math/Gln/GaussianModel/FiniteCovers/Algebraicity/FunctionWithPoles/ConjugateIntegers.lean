import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Main

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Carrier Model Index

variable {I : Index} {X : Primes} {A : Carrier I} {F : Elements I} {M : Model I}

def Conj (I : Index) (X : Primes) : Carrier I := (int I).pow (Fintype.card X.G)

namespace Conj

def index (σ : X.G) : I.N := (Fintype.equivFin X.G σ : ℕ)

theorem index_lt (σ : X.G) : (index σ : I.N) < Fintype.card X.G := Nat.cast_lt.2 (Fin.is_lt _)

@[simp] theorem index_inj {σ τ : X.G} : (index σ : I.N) = index τ ↔ σ = τ := by simp [index, Fin.val_inj]

theorem exists_index {j : I.N} (h : j < Fintype.card X.G) : ∃ σ : X.G, index σ = j := by
  have (n : ℕ) : j < n → ∃ k < n, (k : I.N) = j := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro h
      rcases (N.lt_add_one_iff.1 (by simpa using h : j < n + 1)).lt_or_eq with h | h
      · exact (ih h).imp fun _ k => ⟨by omega, k.2⟩
      · exact ⟨n, by omega, h.symm⟩
  obtain ⟨k, lt, rfl⟩ := this _ h
  exact ⟨(Fintype.equivFin X.G).symm ⟨k, lt⟩, by simp [index]⟩

def get (σ : X.G) : (Conj I X).Hom (int I) := .eval _ _ (index σ)
def put (σ : X.G) : (int I).Hom (Conj I X) := .single _ _ (index σ)

open Classical in
@[simp] theorem get_put (σ τ : X.G) (x : F.E (int I)) : get σ (put τ x) = if σ = τ then x else 0 :=
  (Hom.eval_single x).trans (by simp [index_lt])

@[ext] theorem ext [F.Separated] {x y : F.E (Conj I X)} (h : ∀ σ, get σ x = get σ y) : x = y :=
  pow_ext fun _ lt => let ⟨σ, e⟩ := exists_index lt; e ▸ h σ

theorem sum_put_get_eq [F.Separated] (x : F.E (Conj I X)) : ∑ σ, put σ (get σ x) = x := ext fun σ =>
  (map_sum (F.hom (get σ)) _ _).trans (by classical simp)

theorem exists_lift (f : X.G → A.Hom (int I)) :
    ∃ g : A.Hom (Conj I X), ∀ {F : Elements I} (σ) (x : F.E A), get σ (g x) = f σ x := by
  classical
  have (s : Finset X.G) : ∃ g : A.Hom (Conj I X), ∀ {F : Elements I} (σ) (x : F.E A),
      get σ (g x) = if σ ∈ s then f σ x else 0 := by
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert τ s h ih =>
      obtain ⟨g, e⟩ := ih
      exact ⟨g + (put τ).comp (f τ), fun σ x => by by_cases k : σ = τ <;> simp [e, k, h]⟩
  simpa using this .univ

def lift (f : X.G → A.Hom (int I)) : A.Hom (Conj I X) := (exists_lift f).choose

@[simp] theorem get_lift (f : X.G → A.Hom (int I)) (σ) (x : F.E A) : get σ (lift f x) = f σ x :=
  (exists_lift f).choose_spec σ x

def widths (X : Primes) (w : I.K) : (Conj I X).Widths := (Widths.const _ w).pow _

theorem holds_get {w : I.K} {α} (h : (widths X w).Holds α) (σ) : (Widths.const _ w).Holds (get σ α) :=
  Widths.Holds.eval h _

end Conj

def Model.Noise.conj (Y : M.Noise (int I)) (X : Primes) : M.Noise (Conj I X) := .pi _ fun _ => Y

variable {Y Z : M.Noise (int I)}

@[simp] theorem Model.Noise.mem_conj {x} : x ∈ Y.conj X ↔ ∀ σ, Conj.get σ x ∈ Y :=
  (mem_pi (Y := fun _ => Y)).trans ⟨fun h σ => h _ (Conj.index_lt σ), fun h _ lt =>
    let ⟨σ, e⟩ := Conj.exists_index lt; e ▸ h σ⟩

@[gcongr] theorem Model.Noise.conj_mono (h : Y ≤ Z) : Y.conj X ≤ Z.conj X :=
  le_iff.2 fun _ k => mem_conj.2 fun σ => h (mem_conj.1 k σ)

theorem Model.Noise.conj_inf : (Y ⊓ Z).conj X = Y.conj X ⊓ Z.conj X := by ext; simp [forall_and]

theorem Model.Noise.conj_eq_sup : Y.conj X = Finset.univ.sup fun σ => Y.map (Conj.put σ) := by
  refine le_antisymm (le_iff.2 fun x h => ?_) (Finset.sup_le fun σ _ => map_le_iff.2 fun x h => mem_conj.2 fun τ => ?_)
  · rw [← Conj.sum_put_get_eq x]
    exact _root_.sum_mem fun σ k => Finset.le_sup (f := fun σ => Y.map (Conj.put σ)) k (app_mem_map _ (mem_conj.1 h σ))
  · rw [Conj.get_put]; split_ifs
    exacts [h, zero_mem _]

theorem Model.Noise.conj_sup : (Y ⊔ Z).conj X = Y.conj X ⊔ Z.conj X := by
  simp only [conj_eq_sup, map_sup]; exact Finset.sup_sup

@[fun_prop] theorem Internal.noise_internal_conj {S : Type*} [Plots I S] {Y : S → M.Noise (int I)} (h : Internal Y) :
    Internal fun x => (Y x).conj X := Internal.noise_internal_pi₂ (Y := fun x _ => Y x) (by fun_prop)

@[simp] theorem Model.box_conj {w t} : M.box (Conj.widths X w) t = (M.β (w + t)).conj X :=
  box_pow.trans (by rw [box_const]; rfl)

@[simp] theorem Model.Rank.dim_conj (r : M.Rank) : r.dim (Y.conj X) = Fintype.card X.G * r.dim Y :=
  (r.dim_pi _ fun _ => Y).trans (by simp [N.sum])

@[simp] theorem Model.Rank.gap_conj (r : M.Rank) : r.gap (Y.conj X) (Z.conj X) = Fintype.card X.G * r.gap Y Z := by
  simp only [gap, ← Noise.conj_sup, dim_conj, mul_sub]

theorem Model.Rank.gap_conj_le (r : M.Rank) (W : M.Noise (Conj I X)) :
    r.gap W (Z.conj X) ≤ ∑ σ, r.gap (W.map (Conj.get σ)) Z := by
  classical
  have (s : Finset X.G) : r.Nearly W (∑ σ ∈ s, r.gap (W.map (Conj.get σ)) Z) fun x => ∀ σ ∈ s, Conj.get σ x ∈ Z := by
    induction s using Finset.induction with
    | empty => exact r.nearly (by simp)
    | insert τ s h ih =>
      exact (((r.nearly_app_mem (f := Conj.get τ) (V := Z)).2 le_rfl).and ih).mono (by rw [Finset.sum_insert h]) (by simp)
  exact r.nearly_mem.1 ((this .univ).mono le_rfl (by simp))

@[simp] theorem Theory.hat_conj (T : Theory I X) (Y : T.gen.Noise (int I)) : T.hat (Y.conj X) = (T.hat Y).conj X :=
  T.hat_pi (Y := fun _ => Y)

theorem Pretheory.Ht.conj {T : Theory I X} {Y : T.gen.Noise (int I)} {ξ H} (h : T.Ht ξ Y H) :
    T.Ht ξ (Y.conj X) (Fintype.card X.G * H) :=
  (Ht.pi (Y := fun _ => Y) (H := fun _ => H) fun _ _ => h).mono (by simp [N.sum])

end FiniteCoverTheory.DivisibilityMarkings
