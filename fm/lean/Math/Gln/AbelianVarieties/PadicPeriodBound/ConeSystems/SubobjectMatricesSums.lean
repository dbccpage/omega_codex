import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.RationalLattice

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open Classical
variable {F k ι κ μ ν ν' B B' : Type} [Field F] [Field k] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype ν'] [Fintype B]
  [Fintype B'] {W : LeveledPartitionPartyModel F}
namespace FieldMatrixRepresentation
variable (ρ : FieldMatrixRepresentation F k)
omit [Fintype ι] [Fintype μ] in
theorem m_mul (s : Matrix μ κ k) (t : Matrix κ ι k) : ρ.m (s * t) = ρ.m s * ρ.m t := by
  ext p q; simp [m, mul_apply, map_sum, Matrix.sum_apply, Fintype.sum_prod_type]
omit [Fintype ι] [Fintype κ] in
theorem m_add (s t : Matrix κ ι k) : ρ.m (s + t) = ρ.m s + ρ.m t := by ext p q; simp [m]
omit [Fintype ι] [Fintype κ] in
theorem m_ne {t : Matrix κ ι k} {p q} (h : ρ.m t p q ≠ 0) : t p.1 q.1 ≠ 0 := fun e => h (by simp [m, e])
omit [Fintype ι] [Fintype κ] in
theorem representation_indexMatrix (e : ι → κ) : ρ.m (mx k e) = mx F (Prod.map e id) := by
  ext ⟨a, x⟩ ⟨c, y⟩
  by_cases h : a = e c <;> simp [m, mx, h, one_apply]
omit [Fintype ι] in
theorem m_one [DecidableEq ι] [DecidableEq (ι × ρ.B)] : ρ.m (1 : Matrix ι ι k) = 1 := by
  ext ⟨a, x⟩ ⟨c, y⟩
  by_cases h : a = c <;> simp [m, h, one_apply]
omit [Fintype ι] [Fintype κ] in
theorem m_cast (t : Matrix κ ι ℤ) (p q) : ρ.m (intCastMatrix₂ k t) p q = if p.2 = q.2 then (t p.1 q.1 : F) else 0 := by
  simp [m, intCastMatrix₂, Matrix.intCast_apply, apply_ite (Int.cast : ℤ → F)]
theorem map_map (s : Matrix μ κ k) (t : Matrix κ ι k) (S : W.M.Sub (ι × ρ.B)) : (S.map (ρ.m t)).map (ρ.m s) = S.map (ρ.m (s * t)) := by
  rw [Sub.map_map, m_mul]
theorem map_one [DecidableEq ι] (S : W.M.Sub (ι × ρ.B)) : S.map (ρ.m 1) = S := by rw [m_one, Sub.map_one]
variable {ρ}
theorem Stb.smul {S : W.M.Sub (ι × ρ.B)} (h : ρ.Stb S) (c : k) (t : Matrix κ ι k) : S.map (ρ.m (c • t)) ≤ S.map (ρ.m t) := by
  rw [show c • t = t * (diagonal fun _ => c : Matrix ι ι k) from by ext; simp [mul_comm], ← map_map]
  exact Sub.map_mono _ (h c)
theorem Stb.map {S : W.M.Sub (ι × ρ.B)} (h : ρ.Stb S) (t : Matrix κ ι k) : ρ.Stb (W := W) (S.map (ρ.m t)) := fun α => by
  rw [map_map, show (diagonal fun _ => α : Matrix κ κ k) * t = α • t from by ext; simp]
  exact h.smul α t
theorem Stb.comap {S : W.M.Sub (κ × ρ.B)} (h : ρ.Stb S) (t : Matrix κ ι k) : ρ.Stb (W := W) (S.comap (ρ.m t)) := fun α => by
  rw [← Sub.map_le_iff, map_map, show t * (diagonal fun _ => α : Matrix ι ι k) = (diagonal fun _ => α : Matrix κ κ k) * t from by ext; simp [mul_comm], ← map_map]
  exact (Sub.map_mono _ (Sub.map_le_iff.2 le_rfl)).trans (h α)
theorem Stb.rn {S : W.M.Sub (ι × ρ.B)} (h : ρ.Stb S) (g) : ρ.Stb (rn g S) := fun α => by
  rw [← Hom.app_map]; exact Hom.mono _ (h α)
end FieldMatrixRepresentation
theorem map_add_le (s t : Matrix κ ι F) (S : W.M.Sub ι) : S.map (s + t) ≤ S.map s ⊔ S.map t := by
  rintro _ ⟨x, h, rfl⟩
  rw [act_add]; exact Submodule.add_mem_sup ⟨x, h, rfl⟩ ⟨x, h, rfl⟩
theorem length_subobject_nonneg (S : W.M.Sub ι) : 0 ≤ lg S := RkLat.val_nonneg S
theorem subobject_length_le_card (S : W.M.Sub ι) : lg S ≤ card ι := (ValLat.val_mono (le_top (a := S))).trans_eq (by rw [val_eq_length, length_top_eq, W.mass, mul_one])
theorem subobject_length_sup_le (S S' : W.M.Sub ι) : lg (S ⊔ S') ≤ lg S + lg S' := by linarith [length_modular₂ S S', length_subobject_nonneg (S ⊓ S')]
theorem subobject_length_mono {S S' : W.M.Sub ι} (h : S ≤ S') : lg S ≤ lg S' := ValLat.val_mono h
omit [Fintype κ] in
theorem rank_fac (t : Matrix κ ι k) : ∃ (a : Matrix κ (Fin t.rank) k) (c : Matrix (Fin t.rank) ι k), t = a * c := by
  let e := Module.finBasis k (LinearMap.range t.mulVecLin)
  refine ⟨.of fun x i => (e i).1 x, .of fun i y => e.repr ⟨_, Pi.single y 1, rfl⟩ i, ?_⟩
  ext x y
  have := congrArg (fun v => v.1 x) (e.sum_repr ⟨_, Pi.single y 1, rfl⟩)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at this
  simp only [mul_apply, of_apply]
  exact Eq.trans (by simp) (this.symm.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _))
theorem ginv [DecidableEq ι] (t : Matrix κ ι k) : ∃ g : Matrix ι κ k, t * g * t = t ∧ (1 - g * t).rank + t.rank ≤ card ι := by
  obtain ⟨s, hs⟩ := t.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, hg⟩ := s.exists_extend
  have e : ∀ x, t *ᵥ (LinearMap.toMatrix' g *ᵥ (t *ᵥ x)) = t *ᵥ x := fun x => by
    rw [← toLin'_apply (LinearMap.toMatrix' g), toLin'_toMatrix']
    have a := LinearMap.congr_fun hg ⟨_, x, rfl⟩
    exact (congrArg (t *ᵥ ·) a).trans (congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, x, rfl⟩))
  have e' : t * LinearMap.toMatrix' g * t = t := ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, ← mulVec_mulVec, e]
  exact ⟨_, e', by
    rw [add_comm]; exact rank_add_rank_le_card_of_mul_eq_zero (by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e', sub_self])⟩
theorem FieldMatrixRepresentation.length_map_le_rank_mul (ρ : FieldMatrixRepresentation F k) (t : Matrix κ ι k) (S : W.M.Sub (ι × ρ.B)) : lg (S.map (ρ.m t) : W.M.Sub _) ≤ t.rank * card ρ.B := by
  obtain ⟨a, c, e⟩ := rank_fac t
  have := (length_map_le₆ (ρ.m a) _).trans (subobject_length_le_card (W := W) (S.map (ρ.m c)))
  rwa [ρ.map_map, ← e, card_prod, card_fin, Nat.cast_mul] at this
theorem FieldMatrixRepresentation.subobject_length_map_sup_le_add_rank_sub (ρ : FieldMatrixRepresentation F k) (t t' : Matrix κ ι k) (S : W.M.Sub (ι × ρ.B)) :
    lg (S.map (ρ.m t) ⊔ S.map (ρ.m t') : W.M.Sub _) ≤ lg (S.map (ρ.m t') : W.M.Sub _) + (t - t').rank * card ρ.B := by
  have := map_add_le (ρ.m t') (ρ.m (t - t')) S
  rw [← ρ.m_add, add_sub_cancel] at this
  exact ((subobject_length_mono (sup_le this le_sup_left)).trans (subobject_length_sup_le _ _)).trans (add_le_add_right (ρ.length_map_le_rank_mul _ _) _)
theorem FieldMatrixRepresentation.subobject_length_le_map_add_corank (ρ : FieldMatrixRepresentation F k) (t : Matrix κ ι k) (S : W.M.Sub (ι × ρ.B)) :
    lg S ≤ lg (S.map (ρ.m t) : W.M.Sub _) + (card ι - t.rank) * card ρ.B := by
  obtain ⟨g, -, h⟩ := ginv t
  have a := (subobject_length_mono le_sup_left).trans (ρ.subobject_length_map_sup_le_add_rank_sub 1 (g * t) S)
  rw [ρ.map_one, ← ρ.map_map] at a
  have c : ((1 - g * t).rank : ℝ) ≤ card ι - t.rank := le_sub_iff_add_le.2 (by exact_mod_cast h)
  exact a.trans (add_le_add (length_map_le₆ _ _) (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _)))

theorem directSum_map_le {t : Matrix κ ι F} {z : ι → W.M.Sub Unit} {z' : κ → W.M.Sub Unit} (h : ∀ a' a, t a' a ≠ 0 → z a ≤ z' a') :
    (HarderNarasimhan.directSumSub z : W.M.Sub ι).map t ≤ HarderNarasimhan.directSumSub z' := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_subobjectDirectSum_iff.2 fun a' => ?_
  rw [show (fun _ : Unit => act W.M.W t x a') = ∑ a, t a' a • fun _ : Unit => x a from by ext; simp [act_apply]]
  refine Submodule.sum_mem _ fun a _ => ?_
  by_cases e : t a' a = 0
  · simp [e]
  · exact Submodule.smul_mem _ _ (h _ _ e (mem_subobjectDirectSum_iff.1 hx a))
theorem mem_piS {S : ν → W.M.Sub (ι × B)} {x} : x ∈ (piS S).1 ↔ ∀ q, (fun p => x ((p.1, q), p.2)) ∈ (S q).1 := by
  rw [piS, Sub.mem_comap_selection_iff, Sub.mem_pi]; rfl
theorem productSub_mono {S S' : ν → W.M.Sub (ι × B)} (h : ∀ q, S q ≤ S' q) : piS S ≤ piS S' := Sub.comap_mono _ (Sub.pi_mono h)
theorem productSub_inf (S S' : ν → W.M.Sub (ι × B)) : piS (fun q => S q ⊓ S' q) = piS S ⊓ piS S' :=
  (congrArg _ (Sub.pi_inf _ _)).trans (Sub.comap_inf _ _ _)
theorem rename_productSub (g) (S : ν → W.M.Sub (ι × B)) : rn g (piS S) = piS fun q => rn g (S q) := by
  unfold rn; rw [piS, piS, Hom.app_comap, Hom.app_pi]
theorem length_comap_reindex (e : κ ≃ ι) (S : W.M.Sub κ) : lg (S.comap (sel F e) : W.M.Sub ι) = lg S := by
  have a : sel F e * sel F e.symm = 1 := by rw [sel_mul_sel_eq_sel_comp, e.symm_comp_self]; exact sel_id_eq_one
  have c : sel F e.symm * sel F e = 1 := by rw [sel_mul_sel_eq_sel_comp, e.self_comp_symm]; exact sel_id_eq_one
  rw [← Sub.map_eq_comap c a]
  have := length_map_le₆ (M := W.M) (sel F e) (S.map (sel F e.symm))
  rw [Sub.map_map, a, Sub.map_one] at this
  exact le_antisymm (length_map_le₆ _ _) this
theorem length_productSub (S : ν → W.M.Sub (ι × B)) : lg (piS S) = ∑ q, lg (S q) :=
  (length_comap_reindex ⟨fun x : (ι × B) × ν => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩ _).trans (length_pi₂ _)
theorem productSub_map_le {S : ν → W.M.Sub (ι × B)} {t : Matrix κ ((ι × ν) × B) F} {S' : W.M.Sub κ}
    (h : ∀ q, (S q).map (t.submatrix id fun p => ((p.1, q), p.2)) ≤ S') : (piS S).map t ≤ S' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [show act W.M.W t x = ∑ q, act W.M.W (t.submatrix id fun p : ι × B => ((p.1, q), p.2)) fun p => x ((p.1, q), p.2) from by
    ext a; simp only [act_apply, Finset.sum_apply, Fintype.sum_prod_type]; rw [Finset.sum_comm]; rfl]
  exact Submodule.sum_mem _ fun q _ => h q ⟨_, mem_piS.1 hx q, rfl⟩
theorem map_le_productSub {S : W.M.Sub κ} {t : Matrix ((ι × ν) × B) κ F} {S' : ν → W.M.Sub (ι × B)}
    (h : ∀ q, S.map (t.submatrix (fun p => ((p.1, q), p.2)) id) ≤ S' q) : S.map t ≤ piS S' := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_piS.2 fun q => h q ⟨x, hx, rfl⟩
theorem FieldMatrixRepresentation.productSub_map_kronecker_le (ρ : FieldMatrixRepresentation F k) {S : ν → W.M.Sub (ι × ρ.B)} {S' : ν' → W.M.Sub (κ × ρ.B)} (t : Matrix κ ι k) (c : Matrix ν' ν k)
    (s : ∀ q, ρ.Stb (S q)) (h : ∀ q' q, c q' q ≠ 0 → (S q).map (ρ.m t) ≤ S' q') : (piS S).map (ρ.m (t ⊗ₖ c)) ≤ piS S' :=
  productSub_map_le fun q => map_le_productSub fun q' => by
    have e : ((ρ.m (t ⊗ₖ c)).submatrix id fun a : ι × ρ.B => ((a.1, q), a.2)).submatrix (fun p : κ × ρ.B => ((p.1, q'), p.2)) id =
        ρ.m (c q' q • t) := by
      ext p a; simp only [submatrix_apply, id, FieldMatrixRepresentation.m, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    rw [e]
    by_cases z : c q' q = 0
    · rw [show ρ.m (c q' q • t) = 0 from by ext; simp [FieldMatrixRepresentation.m, z], Sub.map_zero_matrix]; exact bot_le
    · exact ((s q).smul _ _).trans (h _ _ z)
theorem FieldMatrixRepresentation.stable_productSub {ρ : FieldMatrixRepresentation F k} {S : ν → W.M.Sub (ι × ρ.B)} (s : ∀ q, ρ.Stb (S q)) : ρ.Stb (piS S) := fun α => by
  convert ρ.productSub_map_kronecker_le (S' := S) (diagonal fun _ => α) 1 s fun q' q h => (by_contra fun n => h (one_apply_ne n) : q' = q) ▸ s q' α
  ext ⟨a, q⟩ ⟨a', q'⟩
  by_cases h : a = a' <;> by_cases h' : q = q' <;> simp [h, h', diagonal_apply, one_apply]
theorem FieldMatrixRepresentation.stable_directSum (ρ : FieldMatrixRepresentation F k) (z : ι → W.M.Sub Unit) : ρ.Stb (HarderNarasimhan.directSumSub fun p => z p.1 : W.M.Sub (ι × ρ.B)) := fun _ =>
  directSum_map_le fun _ _ h => (congrArg z (by_contra fun n => ρ.m_ne h (diagonal_apply_ne _ n))).ge

end PeriodBoundConeSystems
