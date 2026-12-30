import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Vertex
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.LocalOperators
noncomputable section
open scoped Classical
open Matrix Function Module
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx HeckeOperators HeckeOperators.Dvr
variable {n n' : ℕ} {k V A B F : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [Field F]

theorem exists_graded [FiniteDimensional k A] [FiniteDimensional k B] (θ : V ≃ₗ[k] A × B) : ∃ t : Submodule k V → Submodule k A × Submodule k B,
    (∀ Z, ∃ φ : B →ₗ[k] A, ∀ x, x ∈ Z ↔ (θ x).1 + φ (θ x).2 ∈ (t Z).1 ∧ (θ x).2 ∈ (t Z).2) ∧
    ∀ G, Nat.card {Z // t Z = G} = Nat.card k ^ (finrank k G.2 * (finrank k A - finrank k G.1)) := by
  let P : V →ₗ[k] A := .fst k A B ∘ₗ θ.toLinearMap
  let Q : V →ₗ[k] B := .snd k A B ∘ₗ θ.toLinearMap
  let t (Z : Submodule k V) := (Z.comap (θ.symm.toLinearMap ∘ₗ .inl k A B), Z.map Q)
  obtain ⟨g, hg⟩ : ∃ g : Submodule k A × Submodule k B → (B →ₗ[k] A) → Submodule k V, ∀ G φ x, x ∈ g G φ ↔ (θ x).1 + φ (θ x).2 ∈ G.1 ∧ (θ x).2 ∈ G.2 :=
    ⟨fun G φ => G.1.comap (P + φ ∘ₗ Q) ⊓ G.2.comap Q, fun _ _ _ => .rfl⟩
  have tg (G φ) : t (g G φ) = G := Prod.ext (by ext; simp [t, hg]) <|
    le_antisymm (Submodule.map_le_iff_le_comap.2 fun x h => ((hg ..).1 h).2) fun y h => ⟨θ.symm (-φ y, y), by simp [hg, h, Q]⟩
  have ex (Z) : ∃ φ, g (t Z) φ = Z := by
    obtain ⟨s, hs⟩ := (Q.submoduleMap Z).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (Q.submoduleMap_surjective Z))
    obtain ⟨φ, hφ⟩ := (P ∘ₗ Z.subtype ∘ₗ s).exists_extend
    refine ⟨-φ, Submodule.ext fun x => (hg ..).trans (.trans (and_congr_left fun m => ?_) (and_iff_left_of_imp fun h => ⟨x, h, rfl⟩))⟩
    have e₁ : φ (θ x).2 = (θ (s ⟨_, m⟩)).1 := congr($hφ ⟨_, m⟩)
    have e₂ : (θ (s ⟨_, m⟩)).2 = (θ x).2 := congr(($hs ⟨_, m⟩).1)
    rw [← Z.sub_mem_iff_left (s ⟨_, m⟩).2]
    exact iff_of_eq (congrArg (· ∈ Z) (θ.symm_apply_eq.2 (Prod.ext (by simp [e₁, sub_eq_add_neg]) (by simp [e₂]))))
  refine ⟨t, fun Z => (ex Z).imp fun φ e x => by rw [← hg, e], fun G => ?_⟩
  have eq (φ ψ : B →ₗ[k] A) : g G φ = g G ψ ↔ G.1.mkQ ∘ₗ φ ∘ₗ G.2.subtype = G.1.mkQ ∘ₗ ψ ∘ₗ G.2.subtype := by
    trans ∀ y ∈ G.2, φ y - ψ y ∈ G.1
    swap; simp [LinearMap.ext_iff, Submodule.Quotient.eq]
    simp only [SetLike.ext_iff, hg]
    refine ⟨fun h y m => by simpa [m, neg_add_eq_sub] using h (θ.symm (-ψ y, y)), fun h x => and_congr_left fun m => ?_⟩
    rw [← G.1.sub_mem_iff_left (h _ m), add_sub_assoc, sub_sub_cancel]
  have su (ψ : G.2 →ₗ[k] A ⧸ G.1) : ∃ φ : B →ₗ[k] A, G.1.mkQ ∘ₗ φ ∘ₗ G.2.subtype = ψ := by
    obtain ⟨ψ, rfl⟩ := projective_lifting_property G.1.mkQ ψ G.1.mkQ_surjective
    exact ψ.exists_extend.imp fun φ e => by rw [e]
  choose L hL using su
  rw [← Submodule.finrank_quotient, ← finrank_linearMap k k, ← natCard_eq_pow_finrank]
  refine (Nat.card_eq_of_bijective (fun ψ => (⟨g G (L ψ), tg ..⟩ : {Z // t Z = G})) ⟨fun ψ ψ' e => by simpa [eq, hL] using e, fun Z => ?_⟩).symm
  obtain ⟨φ, e⟩ := ex Z
  rw [Z.2] at e
  exact ⟨_, Subtype.ext (((eq _ φ).2 (hL _)).trans e)⟩

variable (D : Dvr F)

theorem has_levi {g : LeviGroup n n' F} {G : CoordinateSubspace₂ D.k n × CoordinateSubspace₂ D.k n'} (h₁ : D.Has g.1 G.1) (h₂ : D.Has g.2 G.2) : D.Has (levi g) (coordDirectSum G) := by
  have e (ξ) : D.IsIntegralVector₉ (ξ ᵥ* (levi g).val) ↔ D.IsIntegralVector₉ (ξ ∘ Fin.castAdd n' ᵥ* g.1.val) ∧ D.IsIntegralVector₉ (ξ ∘ Fin.natAdd n ᵥ* g.2.val) := by
    simp only [IsIntegralVector₉, finSumFinEquiv.surjective.forall, vecMul, dotProduct, ← finSumFinEquiv.sum_comp, ← toBlockMatrix_apply]; simp
  refine ⟨fun ξ h => (Fin.forall_fin_add _).2 (((e ξ).1 h).imp (h₁.int _) (h₂.int _)), fun z => ?_⟩
  have d (x) : D.r ∘ z ⬝ᵥ x = D.r ∘ z ∘ Fin.castAdd n' ⬝ᵥ (sp x).1 + D.r ∘ z ∘ Fin.natAdd n ⬝ᵥ (sp x).2 := Fin.sum_univ_add _
  rw [e, comp_assoc, comp_assoc, h₁.iff, h₂.iff]
  simp only [d, mem_coordDirectSum]
  exact ⟨fun h x m => by rw [h.1 _ m.1, h.2 _ m.2, add_zero], fun h => ⟨fun x => by simpa using h (sp.symm (x, 0)), fun x => by simpa using h (sp.symm (0, x))⟩⟩

variable (n n') in
theorem satake (b : Bool) (M : Type) [AddCommGroup M] : ∃ t : CoordinateSubspace₂ D.k (n + n') → CoordinateSubspace₂ D.k n × CoordinateSubspace₂ D.k n',
    (∀ Z, ∃ w, ∃ u ∈ D.K _, rep Z = rad b w * levi (rep (t Z).1, rep (t Z).2) * u) ∧ ∀ (ψ : _ → M) i, ∑ Z ∈ gr D.k (n + n') i, ψ (t Z) =
      ∑ j ∈ Finset.range (i + 1), ∑ Z ∈ gr D.k n j, ∑ Y ∈ gr D.k n' (i - j), Nat.card D.k ^ (if b then (i - j) * (n - j) else j * (n' - (i - j))) • ψ (Z, Y) := by
  obtain ⟨t, ex, card⟩ : ∃ t : CoordinateSubspace₂ D.k (n + n') → CoordinateSubspace₂ D.k n × CoordinateSubspace₂ D.k n', (∀ Z, ∃ w, mv (rad b w) (coordDirectSum (t Z)) = Z) ∧ ∀ G, Nat.card {Z // t Z = G} =
      Nat.card D.k ^ if b then finrank D.k G.2 * (n - finrank D.k G.1) else finrank D.k G.1 * (n' - finrank D.k G.2) := by
    cases b
    · obtain ⟨t, ex, card⟩ := exists_graded (sp (n := n) (n' := n') (B := D.k) ≪≫ₗ .prodComm _ _ _)
      refine ⟨fun Z => (t Z).swap, fun Z => ?_, fun ⟨G, H⟩ => by simpa [Prod.swap_eq_iff_eq_swap] using card (H, G)⟩
      obtain ⟨φ, e⟩ := ex Z
      exact ⟨mat.symm φ.toMatrix'ᵀ, by ext x; simp [e, mem_coordDirectSum, sp_mulVec_eq_toBlocks, and_comm, add_comm (φ _)]⟩
    · obtain ⟨t, ex, card⟩ := exists_graded (sp (n := n) (n' := n') (B := D.k))
      refine ⟨t, fun Z => ?_, fun G => by simpa using card G⟩
      obtain ⟨φ, e⟩ := ex Z
      exact ⟨mat.symm φ.toMatrix', by ext x; simp [e, mem_coordDirectSum, sp_mulVec_eq_toBlocks]⟩
  have dec (Z) : ∃ w, ∃ u ∈ D.K _, rep Z = rad b w * levi (rep (t Z).1, rep (t Z).2) * u := by
    obtain ⟨w, e⟩ := ex Z
    obtain ⟨w, rfl⟩ := D.onto.comp_left w
    have := (has_levi D (g := (rep (t Z).1, rep (t Z).2)) (has_rep _) (has_rep _)).move (rad b w)
    rw [map_rad, map_rad, e, ← rad_neg] at this
    exact ⟨_, _, this.coset (has_rep Z), (mul_inv_cancel_left _ _).symm⟩
  have dim (Z : CoordinateSubspace₂ D.k (n + n')) : finrank D.k Z = finrank D.k (t Z).1 + finrank D.k (t Z).2 := by
    obtain ⟨w, u, hu, e⟩ := dec Z
    have := congr(D.v (GeneralLinearGroup.det $e).val)
    simp only [map_mul, det_rad, det_levi, one_mul, Units.val_mul, GeneralLinearGroup.val_det_apply, (mem_K.1 hu).2, mul_one, v_rep (mem_gr.2 rfl),
      ← WithZero.exp_add, WithZero.exp_inj] at this
    exact_mod_cast this
  refine ⟨t, dec, fun ψ i => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun Z => finrank D.k (t Z).1) (t := .range (i + 1)) fun Z m => by simp [← mem_gr.1 m, dim]]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to' (t := gr D.k n j ×ˢ gr D.k n' (i - j)) fun Z m => by simp [dim] at m ⊢; omega]
  refine Finset.sum_congr rfl fun G m => ?_
  simp only [Finset.mem_product, mem_gr, Finset.mem_range] at m hj
  have := card G
  rw [m.1, m.2] at this
  rw [Finset.sum_const, ← this]
  refine congrArg (· • ψ G) (Nat.subtype_card _ fun Z => ?_).symm
  simp only [Finset.mem_filter, mem_gr, dim, and_iff_right_iff_imp]
  rintro rfl; omega

end ArtinAllFields.EF.Sh.Face
