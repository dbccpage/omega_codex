import Gln.GaussianModel.AllRanks.LefschetzLift.UltraLimit
import Gln.GaussianModel.AllRanks.Variety.AmbientSpace

noncomputable section
namespace Grand.Lift
open GaussianFoundations.Laurent QuaternionForms Set Variety TensorProduct
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F R L L' ι : Type} [OpField K] [OpField F] [Algebra ℚ F] [CommRing R] [Algebra ℚ R] [OpField L] [OpField L'] {c : K → F} {j : K →ₒ L}
  {σ : F ⊗[ℚ] R →+* L} {S T : Set Site}

structure IsSpace (c : K → F) (j : K →ₒ L) (σ : F ⊗[ℚ] R →+* L) (S : Set Site) : Prop where
  const (a) : σ (c a ⊗ₜ 1) = ev (j a)
  smul {g h : 𝔖} : (∀ t, h (even t) = even (g t)) → (∀ t ∈ S, h t = t) → ∀ s r, h • σ (s ⊗ₜ r) = σ ((g • s) ⊗ₜ r)
  lies {T : Set Site} {s} (r) : Lies T s → Lies (S ∪ even '' T) (σ (s ⊗ₜ r))

theorem even_not_odd (t) : even t ∉ range odd := disjoint_left.1 disjoint_halves ⟨t, rfl⟩

theorem exists_even (g : 𝔖) : ∃ h : 𝔖, (∀ t, h (even t) = even (g t)) ∧ ∀ t ∈ range odd, h t = t :=
  ⟨g.viaEmbedding even, g.viaEmbedding_apply _, fun _ m => g.viaEmbedding_apply_of_notMem _ _ (disjoint_right.1 disjoint_halves m)⟩

theorem IsSpace.lives (h : IsSpace c j σ S) (l : S ⊆ range odd) (a) : Lies (S ∪ (range odd)ᶜ) (σ a) ∧ ∀ b, Across (range odd) (σ a) (σ b) := by
  classical
  refine ⟨?_, fun b e f same far => ?_⟩
  · induction a using TensorProduct.inductionOn with
    | tmul s r => exact (h.lies r (Nominal.lies s)).mono (union_subset_union_right _ (image_subset_iff.2 fun t _ => even_not_odd t))
    | add _ _ a b => exact map_add σ .. ▸ lies_add a b
  change Commute (moveHom e _) (moveHom f _)
  induction a using TensorProduct.inductionOn with
  | add _ _ a b => simpa only [map_add] using a.add_left b
  | tmul s r =>
  induction b using TensorProduct.inductionOn with
  | add _ _ a b => simpa only [map_add] using a.add_right b
  | tmul s' r' =>
  obtain ⟨g, T, o, o'⟩ := exists_apart_copy s s'
  obtain ⟨k, p, q⟩ := exists_even g
  have back (t) : k⁻¹ (even t) = even (g⁻¹ t) := Equiv.Perm.inv_eq_iff_eq.2 (by simp [p])
  have ne {u} (m : u ∈ even '' T) (v) : e (k⁻¹ u) ≠ f v := by obtain ⟨t, -, rfl⟩ := m; rw [back]; exact far _ (even_not_odd _) v
  obtain ⟨w, hw⟩ : ∃ w : Site ↪ Site, ∀ u, w u = if u ∈ even '' T then e (k⁻¹ u) else f u := ⟨⟨fun u => if u ∈ even '' T then e (k⁻¹ u) else f u, fun u v => by
    dsimp only; split_ifs with a b b; simp; simp [-Equiv.Perm.coe_inv, ne a]; simp [-Equiv.Perm.coe_inv, (ne b _).symm]; simp⟩, fun _ => rfl⟩
  have old {t} (m : t ∈ S) : w t = f t := (hw t).trans (ite_eq_right fun ⟨u, _, e⟩ => even_not_odd u (e ▸ l m))
  convert (((o.apart o' disjoint_compl_right).commute.tmul (R := ℚ) (.all r r')).map σ).map (moveHom w) using 1
  · rw [← h.smul p (fun _ m => q _ (l m)), moveHom_apply w, move_copy]
    refine move_congr (h.lies r (lies_smul_iff.1 o)) ?_
    rintro t (m | ⟨t, m, rfl⟩)
    · simp [q t (l m), old m, same t (l m)]
    · exact ((hw (k _)).trans ((ite_eq_left ⟨_, m, (p t).symm⟩).trans (by simp))).symm
  · refine move_congr (h.lies r' o') ?_
    rintro t (m | ⟨t, m, rfl⟩); exacts [(old m).symm, ((hw _).trans (ite_eq_right (by simpa))).symm]

theorem IsSum.space {ρ : ι → F ⊗[ℚ] R →+* L} (h : IsSum T ρ σ) (k : ∀ i, IsSpace c j (ρ i) S) (l : S ⊆ T) (sub : T ⊆ range odd) : IsSpace c j σ T := by
  obtain ⟨s, a, b, o, one, -, -, comm⟩ := h
  have e (x) : σ x = ∑ p ∈ s, b p * ρ p.2 x * a p := by simp [(comm _ x).1, mul_assoc, ← Finset.mul_sum, one]
  refine ⟨fun x => ?_, fun p q x r => ?_, fun r m => ?_⟩
  · simp [e, (k _).const, ((lies_ev _).apart ((o _).1.mono sub) disjoint_halves).commute.right_comm, ← Finset.sum_mul, one]
  · simp [e, Finset.smul_sum, (o _).1.fixed q, (o _).2.fixed q, (k _).smul p fun _ m => q _ (l m)]
  · exact e _ ▸ lies_sum fun p _ => lies_mul (lies_mul ((o p).2.mono le_sup_left) (((k _).lies r m).mono (union_subset_union_left _ l))) ((o p).1.mono le_sup_left)

theorem Like.space {i : L →ₒ L'} {σ'} (h : Like i σ σ') (k : IsSpace c j σ S) (l : S ⊆ range odd) : IsSpace c (i.comp j) σ' {home} := by
  have lies {T s} (r) (o : Lies T s) : Lies ({home} ∪ even '' T) (σ' (s ⊗ₜ r)) := h.lies _ ((k.lies r o).mono (union_subset_union_left _ l))
  refine ⟨fun a => (h.const _ (k.const a ▸ (lies_ev _).mono disjoint_halves.subset_compl_right)).trans (by simp [k.const]), fun {g f} p q s r => ?_, lies⟩
  obtain ⟨f', p', q'⟩ := exists_even g
  refine ((lies r (Nominal.lies s)).congr ?_).trans (h.smul _ _ (forall_mem_range.1 q') (k.smul p' (fun _ m => q' _ (l m)) s r))
  rintro t (rfl | ⟨t, -, rfl⟩); exacts [(q _ rfl).trans (q' _ ⟨_, rfl⟩).symm, (p t).trans (p' t).symm]

theorem Ultra.space {K' : ℕ → Type} [∀ n, OpField (K' n)] (φ : Ultra L K') {j : ∀ n, K →ₒ K' n} {σ : ∀ n, F ⊗[ℚ] R →+* K' n} (h : ∀ n, IsSpace c (j n) (σ n) S) :
    ∃ j, IsSpace c j (φ.toRingHom.comp (RingHom.pi σ)) S := by
  let i : K →ₒ L := ⟨φ.toRingHom.comp (RingHom.pi fun n => (j n).toRingHom),
    fun g x => (congrArg φ.toNHom (funext fun n => map_smul (j n) g x)).trans (map_smul φ.toNHom g _), RamanujanBound.norm_ringHom _⟩
  refine ⟨i, fun a => (congrArg φ.toNHom (funext fun n => ((h n).const a).trans (map_ev ..).symm)).trans (map_ev i a),
    fun p q s r => (map_smul φ.toNHom ..).symm.trans (congrArg φ.toNHom (funext fun n => (h n).smul p q s r)), fun r o => ?_⟩
  choose T l c o using fun n => (h n).lies r o
  exact φ.toNHom.lies ⟨⋃ n, T n, iUnion_subset l, countable_iUnion c, fun g f => funext fun n => o n g fun _ m => f _ (mem_iUnion_of_mem n m)⟩

end Grand.Lift
