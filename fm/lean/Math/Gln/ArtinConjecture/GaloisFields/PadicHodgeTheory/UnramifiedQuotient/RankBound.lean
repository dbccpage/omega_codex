import Gln.ArtinConjecture.GaloisFields.Statements.SlopesAndWeights.SlopesAndUnitCriterion
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.UnramifiedQuotientOnComponent
open DworkFamily.St ArtinGalois.Data

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem deg_conj (h g : Γ p) (hg : PadicHodge.Deg g 0 0) : PadicHodge.Deg (h * g * h⁻¹) 0 0 := by
  intro x hx
  have hy : ‖h⁻¹ x‖ ≤ 1 := by rw [norm_gal]; exact hx
  have e := hg (h⁻¹ x) hy
  simp only [pow_zero, pow_one] at e ⊢
  have : (h * g * h⁻¹) x - x = h (g (h⁻¹ x) - h⁻¹ x) := by
    rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply]
    congr 1
    exact (AlgEquiv.apply_symm_apply h x).symm
  rw [this, norm_gal]; exact e

theorem unr_le (H : Subgroup (Γ p)) (W : LocalGaloisMatrixFunction p n) : UnrQuot H W ≤ n := by
  unfold UnrQuot
  refine csSup_le' fun e he => ?_
  obtain ⟨V, -, -, rfl⟩ := he
  exact (Submodule.finrank_quotient_le V).trans (by simp)

theorem unr_congr (H : Subgroup (Γ p)) (W W' : LocalGaloisMatrixFunction p n) (h : ∀ g ∈ H, W g = W' g) :
    UnrQuot H W = UnrQuot H W' := by
  unfold UnrQuot
  congr 1
  ext e
  refine exists_congr fun V => and_congr (forall₂_congr fun g hg => by rw [h g hg])
    (and_congr_left' (forall₂_congr fun g hg => by rw [h g hg]))

theorem ht_congr (H : Subgroup (Γ p)) (W W' : LocalGaloisMatrixFunction p n) (h : ∀ g ∈ H, W g = W' g) (γ : Γ p) (M : Multiset ℤ) :
    HasHodgeTateWeightMultiset H W γ M ↔ HasHodgeTateWeightMultiset H W' γ M := by
  have e : ∀ i, HodgeTateSpace H W γ i = HodgeTateSpace H W' γ i := fun i => by
    ext x
    show (_ ∧ _) ↔ (_ ∧ _)
    exact and_congr_left' (forall₂_congr fun g hg => by rw [h g hg])
  exact forall_congr' fun i => by rw [e i]

theorem mulVec_col (M : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) (x : Fin n → PadicAlgClosure p) :
    M *ᵥ x = ∑ c, x c • fun a => M a c := by
  ext a
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem unr_lower (H : Subgroup (Γ p)) (W : LocalGaloisMatrixFunction p n) (r : ℕ)
    (hom : ∀ a ∈ H, ∀ b ∈ H, W (a * b) = W a * W b)
    (hmin : ∀ (g : Fin (r + 1) → Γ p) (row col : Fin (r + 1) → Fin n), (∀ t, g t ∈ H ∧ PadicHodge.Deg (g t) 0 0) →
      (Matrix.of fun a t => ((W (g t)).val - 1) (row a) (col t)).det = 0) :
    n - r ≤ UnrQuot H W := by
  classical
  set cols : Set (Fin n → PadicAlgClosure p) :=
    {v | ∃ g ∈ H, PadicHodge.Deg g 0 0 ∧ ∃ c, v = fun a => ((W g).val - 1) a c} with hcols
  set V := Submodule.span (PadicAlgClosure p) cols with hV
  have hmv : ∀ (M : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) x, (∀ c, (fun a => M a c) ∈ V) → M *ᵥ x ∈ V :=
    fun M x hM => by
      rw [mulVec_col]
      exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hM c)
  have hcolV : ∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ c, (fun a => ((W g).val - 1) a c) ∈ V :=
    fun g hg hd c => Submodule.subset_span ⟨g, hg, hd, c, rfl⟩
  have hstab : ∀ h ∈ H, ∀ v ∈ V, (W h).val *ᵥ v ∈ V := by
    intro h hh v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, hg, hd, c, rfl⟩ := hv
      have hc : (fun a => ((W g).val - 1) a c) = ((W g).val - 1) *ᵥ Pi.single c 1 := by
        ext a; simp [Matrix.mulVec_single_one]
      have hgc : h * g * h⁻¹ ∈ H := H.mul_mem (H.mul_mem hh hg) (H.inv_mem hh)
      have key : (W h).val * ((W g).val - 1) = ((W (h * g * h⁻¹)).val - 1) * (W h).val := by
        have e1 : W (h * g * h⁻¹ * h) = W (h * g * h⁻¹) * W h := hom _ hgc _ hh
        have e2 : W (h * g) = W h * W g := hom _ hh _ hg
        rw [show h * g * h⁻¹ * h = h * g by group, e2] at e1
        rw [Matrix.mul_sub, Matrix.sub_mul, mul_one, one_mul, ← Units.val_mul, ← Units.val_mul, ← e1]
      rw [hc, Matrix.mulVec_mulVec, key, ← Matrix.mulVec_mulVec]
      exact hmv _ _ (hcolV _ hgc (deg_conj h g hd))
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact V.add_mem hx hy
    | smul a x _ hx => rw [Matrix.mulVec_smul]; exact V.smul_mem a hx
  have hin : ∀ g ∈ H, PadicHodge.Deg g 0 0 → ∀ x, (W g).val *ᵥ x - x ∈ V := fun g hg hd x => by
    rw [show (W g).val *ᵥ x - x = ((W g).val - 1) *ᵥ x by rw [Matrix.sub_mulVec, Matrix.one_mulVec]]
    exact hmv _ _ (hcolV g hg hd)
  have hrk : Module.finrank (PadicAlgClosure p) V ≤ r := by
    by_contra hlt
    push_neg at hlt
    obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent (PadicAlgClosure p) cols
    haveI : Finite b := hli.finite
    letI : Fintype b := Fintype.ofFinite b
    have hcard : Module.finrank (PadicAlgClosure p) V = Fintype.card b := by
      rw [hV, ← hspan, ← finrank_span_eq_card hli, Subtype.range_coe]
    rw [hcard] at hlt
    let emb : Fin (r + 1) ↪ b := (Fin.castLEEmb hlt).trans (Fintype.equivFin b).symm.toEmbedding
    have hli2 : LinearIndependent (PadicAlgClosure p) fun t => ((emb t : b) : Fin n → PadicAlgClosure p) := hli.comp emb emb.injective
    have hmem : ∀ t, ∃ g, (g ∈ H ∧ PadicHodge.Deg g 0 0) ∧ ∃ c, ((emb t : b) : Fin n → PadicAlgClosure p) =
        fun a => ((W g).val - 1) a c := fun t => by
      obtain ⟨g, hg, hd, c, e⟩ := hb (emb t).2
      exact ⟨g, ⟨hg, hd⟩, c, e⟩
    choose g hg col hcol using hmem
    let Mx : Matrix (Fin n) (Fin (r + 1)) (PadicAlgClosure p) := Matrix.of fun a t => ((W (g t)).val - 1) a (col t)
    have hcolsM : ∀ t, Mx.col t = ((emb t : b) : Fin n → PadicAlgClosure p) := fun t => by
      rw [hcol t]; rfl
    have hrank : Mx.rank = r + 1 := by
      rw [Matrix.rank_eq_finrank_span_cols, show Set.range Mx.col = Set.range fun t => ((emb t : b) : Fin n → PadicAlgClosure p)
        from congrArg Set.range (funext hcolsM), finrank_span_eq_card hli2, Fintype.card_fin]
    rw [Matrix.rank_eq_finrank_span_row] at hrank
    have htop : Submodule.span (PadicAlgClosure p) (Set.range Mx.row) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrank]; simp)
    obtain ⟨b', hb', hspan', hli'⟩ := exists_linearIndependent (PadicAlgClosure p) (Set.range Mx.row)
    haveI : Finite b' := hli'.finite
    letI : Fintype b' := Fintype.ofFinite b'
    have hcard' : Fintype.card b' = r + 1 := by
      rw [← finrank_span_eq_card hli', Subtype.range_coe, hspan', htop, finrank_top]; simp
    let e : Fin (r + 1) ≃ b' := (Fintype.equivFinOfCardEq hcard').symm
    have hr : ∀ t, ∃ a, Mx.row a = ((e t : b') : Fin (r + 1) → PadicAlgClosure p) := fun t => hb' (e t).2
    choose row hrow using hr
    have hli3 : LinearIndependent (PadicAlgClosure p) fun t => ((e t : b') : Fin (r + 1) → PadicAlgClosure p) := hli'.comp e e.injective
    have hsq : (Matrix.of fun a t => ((W (g t)).val - 1) (row a) (col t)).row =
        fun t => ((e t : b') : Fin (r + 1) → PadicAlgClosure p) := funext fun a => by
      rw [← hrow a]; rfl
    have hu : IsUnit (Matrix.of fun a t => ((W (g t)).val - 1) (row a) (col t)) := by
      rw [← Matrix.linearIndependent_rows_iff_isUnit, hsq]; exact hli3
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero (hmin g row col hg)
  have hq : Module.finrank (PadicAlgClosure p) ((Fin n → PadicAlgClosure p) ⧸ V) = n - Module.finrank (PadicAlgClosure p) V := by
    have := Submodule.finrank_quotient_add_finrank V
    simp only [Module.finrank_fin_fun] at this
    omega
  unfold UnrQuot
  refine le_trans ?_ (le_csSup ⟨n, fun e he => ?_⟩ ⟨V, hstab, hin, rfl⟩)
  · rw [hq]; omega
  · obtain ⟨V', -, -, rfl⟩ := he
    exact (Submodule.finrank_quotient_le V').trans (by simp)

end ArtinGaloisProofs.UnramifiedQuotientOnComponent
