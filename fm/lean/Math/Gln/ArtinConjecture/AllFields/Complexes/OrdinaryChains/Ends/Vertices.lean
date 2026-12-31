import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
open scoped Classical
open Matrix Function
namespace ArtinAllFields.Cx.End
open Ch Lc
variable {n : ℕ} {K : Type} [Field K] [NumberField K] {b : Bool} {γ : GeneralLinearOver K (n + 1)} {v : SubspaceFlagVertex K (n + 1)}

theorem flag_leviVertex (h : endSub n K b ∈ v.fl) : (leviVertex₂ b v).1.fl = Submodule.map (LinearMap.funLeft K K Fin.castSucc) '' v.fl := by
  simp only [leviVertex₂, if_pos h]; rfl

theorem endSub_mem_smul (h : γ ∈ par (endSub n K b)) : endSub n K b ∈ (γ • v).fl ↔ endSub n K b ∈ v.fl :=
  ⟨fun m => inv_smul_smul γ v ▸ (⟨_, m, (par _).inv_mem h⟩ : endSub n K b ∈ (γ⁻¹ • γ • v).fl), fun m => ⟨_, m, h⟩⟩

theorem map_funLeft_castSucc_move (h : γ ∈ par (endSub n K b)) {F : CoordSubspace K (n + 1)} (c : F ≤ endSub n K b ∨ endSub n K b ≤ F) :
    (CoordSubspace.move γ F).map (LinearMap.funLeft K K Fin.castSucc) = CoordSubspace.move (split b γ).2.1 (F.map (LinearMap.funLeft K K Fin.castSucc)) := by
  by_cases k : b = true ∧ endSub n K b ≤ F
  · obtain ⟨rfl, k⟩ := k
    have top {F : CoordSubspace K (n + 1)} (k : endSub n K true ≤ F) : F.map (LinearMap.funLeft K K Fin.castSucc) = ⊤ :=
      eq_top_iff.2 fun x _ => ⟨Fin.snoc x 0, k (by simp [mem_endSub]), by ext; simp⟩
    rw [top k, top (F := CoordSubspace.move γ F) ((Eq.ge h).trans (Submodule.map_mono k))]
    exact (eq_top_iff.2 fun x _ => ⟨(split true γ).2.1⁻¹.val *ᵥ x, trivial, by simp⟩).symm
  obtain ⟨w, m, rfl⟩ := (mem_par_end b).1 h
  refine SetLike.coe_injective ?_
  simp only [CoordSubspace.move_coe, Submodule.map_coe, Set.image_image, split_eq]
  refine Set.image_congr fun x hx => funext fun i => ?_
  cases b
  · simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_castSucc]
  · have : x (.last n) = 0 := (mem_endSub true).1 (c.resolve_right (fun l => k ⟨rfl, l⟩) hx)
    simp [mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_castSucc, this]

theorem leviVx_smul (h : γ ∈ par (endSub n K b)) (v : SubspaceFlagVertex K (n + 1)) :
    leviVertex₂ b (γ • v) = ((split b γ).2.1 • (leviVertex₂ b v).1, (split b γ).2.2 • (leviVertex₂ b v).2) := by
  have e : (split b (toPar (endSub n K b) (γ * v.g))).2 = (split b γ).2 * (split b (toPar (endSub n K b) v.g)).2 := by
    rw [toPar_mul h, split_mul_snd h (toPar_mem _ _)]
  refine Prod.ext (Vx.ext (congrArg Prod.fst e) ?_) (Vx.ext (congrArg Prod.snd e) (Set.image_empty _).symm)
  refine (Set.image_image _ _ _).trans (.trans (Set.image_congr fun F hF => ?_) (Set.image_image _ _ _).symm)
  by_cases m : endSub n K b ∈ v.fl
  · rw [if_pos m, if_pos ((endSub_mem_smul h).2 m)]; exact map_funLeft_castSucc_move h (v.chain.total hF m)
  · rw [if_neg m, if_neg (mt (endSub_mem_smul h).1 m)]; exact (Submodule.map_bot _).symm

variable (b) in
def endVertex (v : SubspaceFlagVertex K (n + 1)) : SubspaceFlagVertex K (n + 1) :=
  ⟨v.g, if endSub n K b ∈ v.fl then v.fl else {endSub n K b}, by split_ifs; exacts [v.chain, .singleton]⟩

theorem endVx_eq (h : endSub n K b ∈ v.fl) : endVertex b v = v := Vx.ext rfl (if_pos h)

theorem shares_endVx (s : List (SubspaceFlagVertex K (n + 1))) : Shares (s.map (endVertex b)) (endSub n K b) :=
  List.forall_mem_map.2 fun v _ => by by_cases h : endSub n K b ∈ v.fl <;> simp [endVertex, h]

theorem endVx_smul (h : γ ∈ par (endSub n K b)) (v : SubspaceFlagVertex K (n + 1)) : endVertex b (γ • v) = γ • endVertex b v := by
  by_cases m : endSub n K b ∈ v.fl
  · rw [endVx_eq m, endVx_eq ((endSub_mem_smul h).2 m)]
  refine Vx.ext rfl ((if_neg (mt (endSub_mem_smul h).1 m)).trans ?_)
  show _ = CoordSubspace.move γ '' ite _ _ _
  rw [if_neg m, Set.image_singleton]; exact congrArg _ (Eq.symm h)

variable (b) in
theorem exists_leviVx (u : SubspaceFlagVertex K n) : ∃ v : SubspaceFlagVertex K (n + 1), endSub n K b ∈ v.fl ∧ u.fl ⊆ (leviVertex₂ b v).1.fl := by
  let l : CoordSubspace K n →o CoordSubspace K (n + 1) := ⟨fun F => F.comap (LinearMap.funLeft K K Fin.castSucc) ⊓ if b then endSub n K true else ⊤,
    fun _ _ h => inf_le_inf_right _ (Submodule.comap_mono h)⟩
  refine ⟨⟨1, insert (endSub n K b) (u.map id l).fl, (u.map id l).chain.insert ?_⟩, .inl rfl, fun F hF => ?_⟩
  · rintro _ ⟨F, -, rfl⟩ -
    cases b
    · exact .inl fun x hx => ⟨Set.mem_of_eq_of_mem (s := (F : Set (Fin n → K))) (funext ((mem_endSub false).1 hx)) F.zero_mem, trivial⟩
    · exact .inr inf_le_right
  · rw [flag_leviVertex (Set.mem_insert _ _)]
    refine ⟨l F, .inr ⟨F, hF, rfl⟩, le_antisymm (Submodule.map_le_iff_le_comap.2 inf_le_left) fun x hx => ?_⟩
    have e : LinearMap.funLeft K K Fin.castSucc (Fin.snoc x 0 : Fin (n + 1) → K) = x := by ext; simp
    exact ⟨_, ⟨by simpa [e], by cases b <;> simp [mem_endSub]⟩, e⟩
end ArtinAllFields.Cx.End
