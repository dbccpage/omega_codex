import Mathlib

namespace AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
open Matrix Module
noncomputable section

theorem minor_field {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    {w : κ → Fin n → K} (hw : LinearIndependent K w) :
    ∃ c : κ → Fin n, (Matrix.of fun i j => w i (c j)).det ≠ 0 := by
  classical
  set M : Matrix κ (Fin n) K := Matrix.of w with hM
  have hrank : finrank K (Submodule.span K (Set.range M.col)) = Fintype.card κ := by
    rw [← Matrix.rank_eq_finrank_span_cols, ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols,
      Matrix.col_transpose]
    exact finrank_span_eq_card hw
  have htop : Submodule.span K (Set.range M.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fintype_fun_eq_card])
  obtain ⟨τ, a, ha, hsp, hli⟩ := exists_linearIndependent' K M.col
  have : Finite τ := Finite.of_injective a ha
  letI : Fintype τ := Fintype.ofFinite τ
  have hcard : Fintype.card τ = Fintype.card κ := by
    have := finrank_span_eq_card hli
    rw [hsp, htop, finrank_top, Module.finrank_fintype_fun_eq_card] at this
    exact this.symm
  let e : κ ≃ τ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent K (M.col ∘ a ∘ e) := hli.comp e e.injective
  have hu : IsUnit (Matrix.of fun i j => w i (a (e j))) := by
    refine Matrix.linearIndependent_cols_iff_isUnit.1 ?_
    have hcol : (Matrix.of fun i j => w i (a (e j))).col = M.col ∘ a ∘ e := by ext j i; rfl
    rw [hcol]; exact hli'
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

theorem linearIndependent_of_minor_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    {u : κ → Fin n → R} (c : κ → Fin n) (hc : (Matrix.of fun i j => u i (c j)).det ≠ 0) :
    LinearIndependent R u := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : g ᵥ* (Matrix.of fun i j => u i (c j)) = 0 := by
    funext j
    have := congrFun hg (c j)
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
  exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hc h0) i

theorem minor_dom {R : Type*} [CommRing R] [IsDomain R] {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    {u : κ → Fin n → R} (hu : LinearIndependent R u) :
    ∃ c : κ → Fin n, (Matrix.of fun i j => u i (c j)).det ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)
  let f : (Fin n → R) →ₗ[R] (Fin n → FractionRing R) := (Algebra.linearMap R (FractionRing R)).compLeft (Fin n)
  have hf : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.2 (fun x y hxy => funext fun j => hinj (congrFun hxy j))
  have h1 : LinearIndependent R (f ∘ u) := hu.map' f hf
  have h2 : LinearIndependent (FractionRing R) (f ∘ u) := (LinearIndependent.iff_fractionRing R _).1 h1
  obtain ⟨c, hc⟩ := minor_field h2
  refine ⟨c, fun h0 => hc ?_⟩
  have : (Matrix.of fun i j => (f ∘ u) i (c j)) =
      (algebraMap R (FractionRing R)).mapMatrix (Matrix.of fun i j => u i (c j)) := by
    ext i j; rfl
  rw [this, ← RingHom.map_det, h0, map_zero]

section
variable {R : Type*} [CommRing R] [IsDomain R] {K : Type*} [Field K] {m n : ℕ}

theorem finrank_span_values_le_finrank_span (f : R →+* K) (u : Fin m → Fin n → R) :
    finrank K (Submodule.span K (Set.range fun i j => f (u i j))) ≤
      finrank R (Submodule.span R (Set.range u)) := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K (fun i j => f (u i j))
  have : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  rw [← hsp, finrank_span_eq_card hli]
  obtain ⟨c, hc⟩ := minor_field hli
  have hc' : (Matrix.of fun i j => u (a i) (c j)).det ≠ 0 := by
    intro h0; apply hc
    have : (Matrix.of fun i j => ((fun i j => f (u i j)) ∘ a) i (c j)) =
        f.mapMatrix (Matrix.of fun i j => u (a i) (c j)) := by ext i j; rfl
    rw [this, ← RingHom.map_det, h0, map_zero]
  have hli2 : LinearIndependent R (u ∘ a) := linearIndependent_of_minor_det_ne_zero c hc'
  rw [← finrank_span_eq_card hli2]
  haveI : Module.Finite R (Submodule.span R (Set.range u)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_span (Set.finite_range u))
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range a u))

theorem finrank_span_le_finrank_span_values (u : Fin m → Fin n → R) : ∃ D : R, D ≠ 0 ∧ ∀ f : R →+* K, f D ≠ 0 →
    finrank R (Submodule.span R (Set.range u)) ≤ finrank K (Submodule.span K (Set.range fun i j => f (u i j))) := by
  classical
  set S := Submodule.span R (Set.range u) with hS
  obtain ⟨z, hz⟩ := exists_linearIndependent_of_le_finrank (R := R) (M := S) le_rfl
  have hz' : LinearIndependent R (fun i => (z i : Fin n → R)) := hz.map' S.subtype (Submodule.ker_subtype S)
  obtain ⟨c, hc⟩ := minor_dom hz'
  refine ⟨_, hc, fun f hf => ?_⟩
  have hli : LinearIndependent K (fun i j => f ((z i : Fin n → R) j)) := by
    refine linearIndependent_of_minor_det_ne_zero c ?_
    have : (Matrix.of fun i j => f ((z i : Fin n → R) (c j))) =
        f.mapMatrix (Matrix.of fun i j => (z i : Fin n → R) (c j)) := by ext i j; rfl
    rw [this, ← RingHom.map_det]; exact hf
  have hmem : ∀ i, (fun j => f ((z i : Fin n → R) j)) ∈ Submodule.span K (Set.range fun i j => f (u i j)) := by
    intro i
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (z i).2
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun l => f (g l), ?_⟩
    funext j
    rw [← hg]
    simp [Finset.sum_apply, map_sum]
  calc finrank R S = Fintype.card (Fin (finrank R S)) := (Fintype.card_fin _).symm
    _ = finrank K (Submodule.span K (Set.range fun i j => f ((z i : Fin n → R) j))) :=
        (finrank_span_eq_card hli).symm
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hmem i))

end

end
end AbsoluteGrothendieck.WeightTowerSplitting.GenericRank₂
