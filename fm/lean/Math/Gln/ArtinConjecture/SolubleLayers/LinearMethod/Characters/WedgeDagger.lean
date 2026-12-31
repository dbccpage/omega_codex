import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
noncomputable section
namespace ArtinSoluble.L.CharacterCase.WedgeDagger
open C.Gal Matrix
variable {A R k G I σ ι : Type} [CommRing A] [CommRing R] [Algebra A R] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

theorem reindex {F : Families A R I Unit} {e : G → I} {Δ : (ι → G) → R} (h : IsDet F e Δ) (ε : ι ≃ σ) : IsDet F e fun g => Δ (g ∘ ε) := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  have Q := P.reindex (.refl n) ((Equiv.refl n).sumCongr ε.symm)
  refine ⟨n, inferInstance, inferInstance, _, _, Q, fun g => ?_⟩
  dsimp only
  rw [h, ← det_submatrix_equiv_self ((Equiv.refl n).sumCongr ε.symm)]
  refine congrArg det (Matrix.ext ?_); rintro (i | i) j <;> simp

theorem app_reindex (Δ : (ι → G) → R) (ε : ι ≃ σ) (c : σ → G →₀ R) : app (fun g => Δ (g ∘ ε)) c = app Δ (c ∘ ε) :=
  Finset.sum_equiv (ε.symm.arrowCongr (.refl G)) (fun g => by simp only [Fintype.mem_piFinset]; exact ε.surjective.forall)
    fun g _ => congrArg (· * _) (ε.prod_comp _).symm

theorem app_smul (Δ : (ι → G) → R) (w : ι → R) (c : ι → G →₀ R) : app Δ (fun i => w i • c i) = (∏ i, w i) * app Δ c := by
  obtain ⟨f, e, -⟩ := exists_multilinear Δ
  rw [e]; exact f.map_smul_univ w c

theorem val_eq (c : G →₀ R) (h : G → R) : val c h = ∑ g ∈ c.support, c g * h g := rfl
theorem val_single (g : G) (r : R) (h : G → R) : val (.single g r) h = r * h g := Finsupp.linearCombination_single R r g
theorem val_smul (r : R) (c : G →₀ R) (h : G → R) : val (r • c) h = r * val c h := (Finsupp.linearCombination R h).map_smul r c

def lin (c : G →₀ R) : (G → R) →ₗ[R] R := (Finsupp.bilinearCombination R R).flip c
theorem lin_apply (c : G →₀ R) (h) : lin c h = val c h := rfl

theorem det_option (M : Matrix (Option σ) (Option σ) R) (h : ∀ i, M (some i) none = 0) : M.det = M none none * (M.submatrix some some).det := by
  rw [← det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} σ).symm, ← fromBlocks_toBlocks (M.submatrix _ _),
    show toBlocks₁₂ _ = 0 from Matrix.ext fun i _ => by exact h i, det_fromBlocks_zero₁₂, det_unique (n := Unit), mul_comm]
  rfl

theorem det_block (M : Matrix (Option (σ ⊕ ι)) (Option (σ ⊕ ι)) R) (h : ∀ i (j : Option σ), M (some (.inr i)) (j.map .inl) = 0) :
    M.det = (M.submatrix (Option.map .inl) (Option.map .inl)).det * (M.submatrix (some ∘ .inr) (some ∘ .inr)).det := by
  let e : Option σ ⊕ ι ≃ Option (σ ⊕ ι) := ⟨Sum.elim (Option.map .inl) (some ∘ .inr), Option.elim' (.inl none) (Sum.map some id),
    by rintro ((_ | _) | _) <;> rfl, by rintro (_ | _ | _) <;> rfl⟩
  rw [← det_submatrix_equiv_self e, ← fromBlocks_toBlocks (M.submatrix e e), show toBlocks₂₁ (M.submatrix e e) = 0 from Matrix.ext h,
    det_fromBlocks_zero₂₁]
  rfl

theorem det_three {τ : G → R} {e : σ → G → R} (h : ι → G → R) {c : σ ⊕ ι → G →₀ R} (cτ : ∀ i, val (c i) τ = 0)
    (ce : ∀ i j, val (c (.inr i)) (e j) = 0) (g : G) :
    (of fun i j => val (Option.elim' (.single g 1) c i) (Option.elim' τ (Sum.elim e h) j)).det =
      τ g * (of fun i j => val (c (.inl i)) (e j)).det * (of fun i j => val (c (.inr i)) (h j)).det := by
  rw [det_block _ (by rintro i (_ | j); exacts [cτ _, ce i j]), det_option _ fun i => by exact cτ _, ← one_mul (τ g), ← val_single g 1 τ]
  rfl

theorem app_wedge (h : ι → G → R) (c : ι → G →₀ R) : app (fun g => (of fun i j => h j (g i)).det) c = (of fun i j => val (c i) (h j)).det :=
  (app_multilinear (detRowAlternating (n := ι) (R := R)).toMultilinearMap (fun g j => h j g) c).trans
    (congrArg det (Matrix.ext fun _ j => Finset.sum_apply j _ _))

theorem isDagger [CA.IsCNL A] [Field k] [Algebra A k] {F : Families A k G Unit} {d : (Option (σ ⊕ ι) → G) → k} (hd : IsDet F id d) {χ : G → k} {e : σ → G → k}
    {h : ι → G → k} (mem : ∀ j, (fun g _ => Option.elim' (χ - 1) (Sum.elim e h) j g) ∈ F k) {c : σ ⊕ ι → G →₀ k}
    (cτ : ∀ i, val (c i) (χ - 1) = 0) (ce : ∀ i j, val (c (.inr i)) (e j) = 0) (ch : (of fun i j => val (c (.inr i)) (h j)) = 1)
    {g₀ u} (ne : χ g₀ ≠ 1) (u0 : u ≠ 0) (vol : app d (Option.elim' (.single g₀ 1) c) = u * (χ g₀ - 1)) {w : ι → k}
    (hw : u * ∏ i, w i = (of fun i j => val (c (.inl i)) (e j)).det) : IsDagger χ d e fun i => w i • c (.inr i) := by
  refine ⟨fun i => by rw [val_smul, cτ, mul_zero], fun g => ?_⟩
  have n := mul_ne_zero u0 (sub_ne_zero.2 ne)
  let c' := Option.elim' (.single (g none) 1) (Sum.elim (fun j => .single (g (some j)) 1) (c ∘ .inr))
  have r := hd.ratio mem (vol ▸ n.isUnit) c'
  have s : (of fun i j => val (c' i) (Option.elim' (χ - 1) (Sum.elim e h) j)).det = (of fun i j => Option.elim' (χ - 1) e j (g i)).det * 1 := by
    rw [det_block _ (by rintro i (_ | j); exacts [cτ _, ce i j])]
    refine congrArg₂ _ (congrArg _ ?_) ((congrArg det ch).trans det_one)
    ext (_ | i) (_ | j) <;> exact (val_single ..).trans (one_mul _)
  erw [det_three h cτ ce, s, vol, ch, det_one, ← hw] at r
  have t := app_smul d (Option.elim' 1 (Sum.elim 1 w)) c'
  refine ((congrArg _ (funext ?_)).trans t).trans (mul_left_cancel₀ n ?_)
  · rintro (_ | _ | _) <;> simp [c']
  · rw [show ∏ i, Option.elim' 1 (Sum.elim (1 : σ → k) w) i = ∏ i, w i by simp]
    rw [Pi.sub_apply, Pi.one_apply] at r
    linear_combination r

end ArtinSoluble.L.CharacterCase.WedgeDagger
