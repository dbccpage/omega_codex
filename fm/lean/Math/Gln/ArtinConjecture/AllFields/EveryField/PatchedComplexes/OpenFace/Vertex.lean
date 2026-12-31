import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Block
noncomputable section
open scoped Classical Pointwise TensorProduct
open Matrix Function Topology Filter
namespace ArtinAllFields.EF.Sh.Face
open Ch _root_.ArtinAllFields.Cx Lc
variable {p n n' : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)} {b : Bool} {E E' : Set Bool} {π : Submodule R (GA K (n + n') → W)} {σ : Submodule R (LeviGroup n n' (Af K) → W)}
  {γ : GeneralLinearOver K (n + n')} {v : SubspaceFlagVertex K (n + n')} {F : CoordSubspace K (n + n')} {G : CoordSubspace K n × CoordSubspace K n'}

def coordDirectSum : CoordSubspace K n × CoordSubspace K n' →o CoordSubspace K (n + n') :=
  ⟨fun G => (G.1.prod G.2).comap sp.toLinearMap, fun _ _ h => Submodule.comap_mono (Submodule.prod_mono h.1 h.2)⟩

omit [NumberField K] in
theorem mem_coordDirectSum {x} : x ∈ coordDirectSum G ↔ (sp x).1 ∈ G.1 ∧ (sp x).2 ∈ G.2 := .rfl
theorem mem_projections_fst {y} : y ∈ (projectionDatum F).1 ↔ ∃ x ∈ F, (sp x).1 = y := .rfl
theorem mem_projections_snd {y} : y ∈ (projectionDatum F).2 ↔ ∃ x ∈ F, (sp x).2 = y := .rfl

@[simp] theorem prs_dsum_eq_self : projectionDatum (coordDirectSum G) = G := Prod.ext
  (le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ h => h.1) fun y h => mem_projections_fst.2 ⟨sp.symm (y, 0), by simp [mem_coordDirectSum, h]⟩)
  (le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ h => h.2) fun y h => mem_projections_snd.2 ⟨sp.symm (0, y), by simp [mem_coordDirectSum, h]⟩)

variable (n n' K b) in
def mid : CoordSubspace K n × CoordSubspace K n' := if b then (⊤, ⊥) else (⊥, ⊤)

theorem dsum_mid_eq_endSub : coordDirectSum (mid n n' K b) = endSub n n' K b := by ext; cases b <;> simp [mem_coordDirectSum, mid, mem_endSub]

theorem exists_dsum_eq_of_comparable_endSub (c : F ≤ endSub n n' K b ∨ endSub n n' K b ≤ F) : ∃ G, coordDirectSum G = F ∧ (G.1 = (mid n n' K b).1 ∨ G.2 = (mid n n' K b).2) := by
  refine ⟨projectionDatum F, le_antisymm (fun x h => ?_) fun x h => ⟨⟨x, h, rfl⟩, x, h, rfl⟩, ?_⟩
  · obtain ⟨y, hy, e₁⟩ := mem_projections_fst.1 (mem_coordDirectSum.1 h).1
    obtain ⟨z, hz, e₂⟩ := mem_projections_snd.1 (mem_coordDirectSum.1 h).2
    simp only [SetLike.le_def, mem_endSub] at c
    cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at c <;> obtain c | c := c
    · rwa [← sp.injective (Prod.ext ((c hz).trans ((c hy).symm.trans e₁)) e₂)]
    · exact (F.sub_mem_iff_left hy).1 (c (by simp [e₁]))
    · rwa [← sp.injective (Prod.ext e₁ ((c hy).trans ((c hz).symm.trans e₂)))]
    · exact (F.sub_mem_iff_left hz).1 (c (by simp [e₂]))
  · have := c.imp (projectionDatum.mono ·) (projectionDatum.mono ·)
    rw [← dsum_mid_eq_endSub, prs_dsum_eq_self] at this
    cases b <;> simpa [mid, Prod.le_def, or_comm] using this

theorem prs_move_eq_move_split (h : γ ∈ par (endSub n n' K b)) (c : F ≤ endSub n n' K b ∨ endSub n n' K b ≤ F) :
    projectionDatum (CoordSubspace.move γ F) = (CoordSubspace.move (split b γ).2.1 (projectionDatum F).1, CoordSubspace.move (split b γ).2.2 (projectionDatum F).2) := by
  obtain ⟨G, rfl, k⟩ := exists_dsum_eq_of_comparable_endSub c
  obtain ⟨w, m, rfl⟩ := (mem_par_end b).1 h
  have mv {N : ℕ} (γ : GeneralLinearOver K N) (F x) : x ∈ CoordSubspace.move γ F ↔ γ⁻¹.val *ᵥ x ∈ F := ⟨by rintro ⟨y, h, rfl⟩; simpa using h, fun h => ⟨_, h, by simp⟩⟩
  have r (w x) : (rad b w).val *ᵥ x ∈ coordDirectSum G ↔ x ∈ coordDirectSum G := by
    cases b <;> obtain k | k := k <;> simp +contextual [mem_coordDirectSum, sp_mulVec_eq_toBlocks, k, mid]
  refine .trans (congrArg projectionDatum (Submodule.ext fun x => ?_)) prs_dsum_eq_self
  rw [mv, par_inv, Units.val_mul, ← mulVec_mulVec, r, mem_coordDirectSum, mem_coordDirectSum, mv, mv, sp_mulVec_eq_toBlocks, toBlockMatrix_levi]
  simp

theorem endSub_mem_smul (h : γ ∈ par (endSub n n' K b)) : endSub n n' K b ∈ (γ • v).fl ↔ endSub n n' K b ∈ v.fl :=
  ⟨fun m => inv_smul_smul γ v ▸ (⟨_, m, (par _).inv_mem h⟩ : endSub n n' K b ∈ (γ⁻¹ • γ • v).fl), fun m => ⟨_, m, h⟩⟩

theorem endVx_eq (h : endSub n n' K b ∈ v.fl) : faceVertexRetraction b v = v := Vx.ext rfl (if_pos h)

theorem shares_endVx (s : List (SubspaceFlagVertex K (n + n'))) : Shares (s.map (faceVertexRetraction b)) (endSub n n' K b) :=
  List.forall_mem_map.2 fun v _ => by by_cases h : endSub n n' K b ∈ v.fl <;> simp [faceVertexRetraction, h]

theorem endVx_smul (h : γ ∈ par (endSub n n' K b)) (v : SubspaceFlagVertex K (n + n')) : faceVertexRetraction b (γ • v) = γ • faceVertexRetraction b v := by
  by_cases m : endSub n n' K b ∈ v.fl
  · rw [endVx_eq m, endVx_eq ((endSub_mem_smul h).2 m)]
  refine Vx.ext rfl ((if_neg (mt (endSub_mem_smul h).1 m)).trans ?_)
  show _ = CoordSubspace.move γ '' ite _ _ _
  rw [if_neg m, Set.image_singleton]; exact congrArg _ (Eq.symm h)

theorem mem_faceVertexRetraction (v : SubspaceFlagVertex K (n + n')) : endSub n n' K b ∈ (faceVertexRetraction b v).fl := shares_endVx [v] _ List.mem_cons_self

theorem leviVertex_flag (h : endSub n n' K b ∈ v.fl) : (leviVertex b v).1.fl = (fun F => (projectionDatum F).1) '' v.fl ∧ (leviVertex b v).2.fl = (fun F => (projectionDatum F).2) '' v.fl := by
  rw [leviVertex, endVx_eq h]; exact ⟨rfl, rfl⟩

theorem leviVx_smul (h : γ ∈ par (endSub n n' K b)) (v : SubspaceFlagVertex K (n + n')) :
    leviVertex b (γ • v) = ((split b γ).2.1 • (leviVertex b v).1, (split b γ).2.2 • (leviVertex b v).2) := by
  have e : (split b (toPar (endSub n n' K b) (γ * v.g))).2 = (split b γ).2 * (split b (toPar (endSub n n' K b) v.g)).2 := by
    rw [toPar_mul h, split_mul_snd h (toPar_mem _ _)]
  have k {F} (m : F ∈ (faceVertexRetraction b v).fl) := prs_move_eq_move_split h ((faceVertexRetraction b v).chain.total m (mem_faceVertexRetraction v))
  rw [leviVertex, endVx_smul h]
  refine Prod.ext (Vx.ext (congrArg Prod.fst e) ?_) (Vx.ext (congrArg Prod.snd e) ?_) <;>
    refine (Set.image_image _ _ _).trans (.trans (Set.image_congr fun F hF => ?_) (Set.image_image _ _ _).symm)
  exacts [congrArg Prod.fst (k hF), congrArg Prod.snd (k hF)]

variable (b) in
theorem exists_leviVx (u : SubspaceFlagVertex K n × SubspaceFlagVertex K n') : ∃ v : SubspaceFlagVertex K (n + n'), endSub n n' K b ∈ v.fl ∧ u.1.fl ⊆ (leviVertex b v).1.fl ∧ u.2.fl ⊆ (leviVertex b v).2.fl := by
  let v : Vx (GeneralLinearOver K (n + n')) (CoordSubspace K n × CoordSubspace K n') := ⟨1, insert (mid n n' K b) ((·, (mid n n' K b).2) '' u.1.fl ∪ ((mid n n' K b).1, ·) '' u.2.fl), by
    rintro _ (rfl | ⟨F, m, rfl⟩ | ⟨F, m, rfl⟩) _ (rfl | ⟨G, k, rfl⟩ | ⟨G, k, rfl⟩) - <;> cases b <;> simp [mid] <;> exact (Vx.chain _).total m k⟩
  have m : endSub n n' K b ∈ (v.map id coordDirectSum).fl := ⟨_, .inl rfl, dsum_mid_eq_endSub⟩
  refine ⟨_, m, ?_⟩
  simp only [leviVertex_flag m, Vx.map_fl, Set.image_image, prs_dsum_eq_self]
  exact ⟨fun F h => ⟨_, .inr (.inl ⟨F, h, rfl⟩), rfl⟩, fun F h => ⟨_, .inr (.inr ⟨F, h, rfl⟩), rfl⟩⟩

abbrev Inner₂ (r : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n')) : Prop := Inner (r.map Prod.fst) ∧ Inner (r.map Prod.snd)

theorem Inner₂.mono {r t : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n')} (h : Inner₂ r) (le : ∀ i ∈ r, ∃ j ∈ t, j.1.fl ⊆ i.1.fl ∧ j.2.fl ⊆ i.2.fl) : Inner₂ t := by
  refine h.imp ?_ ?_ <;> refine fun h F sh => h F (List.forall_mem_map.2 fun i m => ?_) <;> obtain ⟨j, m, l⟩ := le i m
  exacts [l.1 (sh _ (List.mem_map_of_mem m)), l.2 (sh _ (List.mem_map_of_mem m))]

theorem Inner₂.subset {r t : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n')} (h : Inner₂ r) (le : r ⊆ t) : Inner₂ t := h.mono fun i m => ⟨i, le m, subset_rfl, subset_rfl⟩

theorem inner_iff {s : List (SubspaceFlagVertex K (n + n'))} (ne : s ≠ []) (sh : Shares s (endSub n n' K b)) :
    Inner₂ (s.map (leviVertex b)) ↔ ∀ F, Shares s F → F = ⊥ ∨ F = ⊤ ∨ F = endSub n n' K b := by
  have triv {G} (k : G.1 = (mid n n' K b).1 ∨ G.2 = (mid n n' K b).2) :
      coordDirectSum G = ⊥ ∨ coordDirectSum G = ⊤ ∨ coordDirectSum G = endSub n n' K b ↔ (G.1 = ⊥ ∨ G.1 = ⊤) ∧ (G.2 = ⊥ ∨ G.2 = ⊤) := by
    rw [← dsum_mid_eq_endSub, show (⊥ : CoordSubspace K (n + n')) = coordDirectSum ⊥ from Submodule.ext fun x => (sp.map_eq_zero_iff (x := x)).symm.trans Prod.ext_iff,
      show (⊤ : CoordSubspace K (n + n')) = coordDirectSum ⊤ from Submodule.ext fun _ => and_self_iff.symm]
    simp only [(LeftInverse.injective (f := coordDirectSum) fun _ => prs_dsum_eq_self).eq_iff, Prod.ext_iff]
    cases b <;> simp [mid] at k ⊢ <;> tauto
  simp only [Inner₂, Inner, Shares, List.forall_mem_map]
  refine ⟨fun h F k => ?_, fun h => ?_⟩
  · obtain ⟨v, hv⟩ := s.exists_mem_of_ne_nil ne
    obtain ⟨G, rfl, c⟩ := exists_dsum_eq_of_comparable_endSub (v.chain.total (k v hv) (sh v hv))
    exact (triv c).2 ⟨h.1 _ fun v m => (leviVertex_flag (sh v m)).1.ge ⟨_, k v m, by simp⟩, h.2 _ fun v m => (leviVertex_flag (sh v m)).2.ge ⟨_, k v m, by simp⟩⟩
  have t := (triv (.inl rfl)).1 (.inr (.inr dsum_mid_eq_endSub))
  refine ⟨fun F k => not_not.1 fun no => no ((triv (G := (F, _)) (.inr rfl)).1 (h _ fun v m => ?_)).1,
    fun F k => not_not.1 fun no => no ((triv (G := (_, F)) (.inl rfl)).1 (h _ fun v m => ?_)).2⟩
  all_goals
    replace k := k v m
    simp only [leviVertex_flag (sh v m)] at k
    obtain ⟨F, hF, rfl⟩ := k
    obtain ⟨G, rfl, c⟩ := exists_dsum_eq_of_comparable_endSub (v.chain.total hF (sh v m))
    simp only [prs_dsum_eq_self] at no ⊢
  · exact Set.mem_of_eq_of_mem (congrArg (fun x => coordDirectSum (G.1, x)) (c.resolve_left fun e => no (e ▸ t.1)).symm) hF
  · exact Set.mem_of_eq_of_mem (congrArg (fun x => coordDirectSum (x, G.2)) (c.resolve_right fun e => no (e ▸ t.2)).symm) hF

end ArtinAllFields.EF.Sh.Face
