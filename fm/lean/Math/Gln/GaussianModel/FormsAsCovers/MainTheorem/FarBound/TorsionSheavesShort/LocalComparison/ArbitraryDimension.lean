import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.SimpleWordCriterion

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far.Boxes

open GaussianFoundations.Laurent Grand.Variety Words

variable {K Φ P Arr B : Type} [OpField K] [OpField Φ] [Consts K Φ] {S : Surface K Φ P} {r r' : ℕ} (D₀ : S.Excess) (le : r ≤ r')

abbrev Rows.weaken {𝔸} (B : Rows S r 0 𝔸) : Rows S r' D₀ 𝔸 := { B with
  small {D} m := (B.small m).trans <| by
    have := B.pos
    gcongr; exact le_of_eq_of_le (show _ + 2 * 0 + 0 = _ by simp) (D₀.ge m)
  skoda {D U V} a b c := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
    simpa only [add_nsmul, add_assoc] using B.skoda (add_mem a (nsmul_mem (S.sup_mem b c) k)) b c
  axes {L} m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨x, comm, central, keeps, onto⟩ := B.axes m
    refine ⟨(x <| .ofNat _ ·), fun _ _ => comm _ _, fun _ => central _, fun _ => keeps _, fun E a b D c =>
      (onto _ (add_mem a (nsmul_mem m k)) (b.trans_eq (by module)) D c).trans (iSup_mono' fun i => ⟨i.castLE (by omega), ?_⟩)⟩
    rw [add_nsmul, add_assoc]; simp }

abbrev Reference.weaken (ρ : Reference S r 0) : Reference S r' D₀ := { ρ with rows := ρ.rows.weaken D₀ le }

variable {ρ : ℕ → Reference S r 0}

theorem AreReached.weaken {g : ℕ → P → ℝ} {X : ∀ j, Cross S (g j)} (h : AreReached ρ X) : AreReached (ρ · |>.weaken D₀ le) X :=
  ⟨h.one, fun j => let ⟨e, Γ, γ, k, rest⟩ := h.reaches j; ⟨e, Γ, γ, { k with }, rest⟩, h.narrow⟩

end FormsAsCovers.Summit.Far.Boxes
