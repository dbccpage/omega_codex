import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Presentation
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedCurvesAndGraphsOfGroups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open RegularWreathProduct

variable {p : ℕ} [Fact p.Prime]

namespace Covers
variable {A Q : Type} [Group A] [Group Q]

def diagonal : A × Q →* A ≀ᵣ Q := .mk' (fun x => ⟨fun _ => x.1, x.2⟩) fun _ _ => rfl

theorem diagonal_injective : Function.Injective (diagonal : A × Q → A ≀ᵣ Q) :=
  fun _ _ h => congrArg (fun w : A ≀ᵣ Q => (w.left 1, w.right)) h

theorem isConj_diagonal {a : A} {q : Q} (h : ∀ n : ℤ, q ^ n = 1 → a ^ n = 1) : IsConj (inl q) (diagonal (a, q)) := by
  have (x : Q) : ∃ n : ℤ, ((x⁻¹ : Q) : Q ⧸ Subgroup.zpowers q).out = x⁻¹ * q ^ n := by
    obtain ⟨⟨_, n, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.zpowers q) x⁻¹
    exact ⟨n, e⟩
  choose n hn using this
  refine isConj_iff.2 ⟨⟨(a ^ n ·), 1⟩, mul_inv_eq_of_eq_mul (RegularWreathProduct.ext (funext fun x => ?_) (by simp [diagonal]))⟩
  have e := hn (q⁻¹ * x)
  rw [mul_inv_rev, inv_inv, QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_zpowers q), hn, mul_assoc, mul_right_inj] at e
  have := h (n x - (1 + n (q⁻¹ * x)))
  simp only [zpow_sub, zpow_one_add, mul_inv_eq_one] at this
  simpa [diagonal] using this e

end Covers

theorem GraphOfGroups.exists_isConj {P Q : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group Q] [Finite Q]
    (G : GraphOfGroups p P) (hQ : IsPGroup p Q) (π : P →* Q) (φ : ∀ v, G.group v →* Q) (hφ : ∀ v, IsLocallyConstant (φ v))
    (h : ∀ b, IsConj (π (G.gen b)) (φ _ ⟨_, G.gen_mem b⟩)) :
    ∃ f : P →* Q, IsLocallyConstant f ∧ ∀ v x, IsConj (φ v x) (f x) := by
  choose c hc using fun b => isConj_iff.1 (h b)
  obtain ⟨a, ⟨const, -, conj, -⟩, -⟩ := G.presents Q hQ φ (fun e => c (e, true) * π (G.letter e) * (c (e, false))⁻¹) hφ
    fun e => by simpa [← hc, mul_assoc] using congrArg (c (e, true) * π · * (c (e, true))⁻¹) (G.relation e)
  exact ⟨a.1, const, fun v x => isConj_iff.2 ⟨_, (conj v x).symm⟩⟩

theorem exists_unramified_cover_dominating_covers_of_pieces : UnramifiedCoversGlue p := by
  classical
  intro P _ _ _ _ _ G V₀ U unramified
  have := Fintype.ofFinite G.Vertex
  let A (v) := G.group v ⧸ (U v).toSubgroup
  let π := QuotientGroup.mk' V₀.toSubgroup
  let ψ (v) := (MonoidHom.mulSingle A v).comp (QuotientGroup.mk' (U v).toSubgroup)
  have ker {v x} : ψ v x = 1 ↔ x ∈ U v := Pi.mulSingle_eq_one_iff.trans (QuotientGroup.eq_one_iff x)
  have hA : IsPGroup p (∀ v, A v) := by
    choose n hn using fun v => IsPGroup.iff_card.1 ((G.isPuncturedGroup v).1 (U v))
    exact .of_card (n := ∑ v, n v) (by simp [A, Nat.card_pi, hn, Finset.prod_pow_eq_pow_sum])
  obtain ⟨f, const, conj⟩ := G.exists_isConj (Cusps.Wreath.isPGroup hA (G.isPGroup V₀)) (inl.comp π)
    (fun v => Covers.diagonal.comp ((ψ v).prod (π.comp (G.group v).subtype)))
    (fun v => (((Forms.Rigidity.isLocallyConstant_mk (U v)).comp (MonoidHom.mulSingle A v)).prodMk
      ((Forms.Rigidity.isLocallyConstant_mk V₀).comp_continuous continuous_subtype_val)).comp Covers.diagonal)
    fun b => Covers.isConj_diagonal fun n hn => (map_zpow ..).symm.trans <| ker.2 <| unramified _
      ⟨⟨⟨b, rfl⟩, 1, Subgroup.le_topologicalClosure _ ⟨n, by simp [GraphOfGroups.cusps]⟩⟩,
        (QuotientGroup.eq_one_iff (G.gen b ^ n)).1 hn⟩
  have iff {v} {x : G.group v} (hx : x.1 ∈ V₀) : f x = 1 ↔ x ∈ U v := by
    obtain ⟨c, hc⟩ := isConj_iff.1 (conj v x)
    rw [← hc, conj_eq_one_iff, MonoidHom.comp_apply, map_eq_one_iff _ Covers.diagonal_injective, ← ker]
    exact Prod.mk_eq_one.trans (and_iff_left ((QuotientGroup.eq_one_iff x.1).2 hx))
  exact ⟨V₀ ⊓ ⟨⟨f.ker, const.isOpen_fiber 1⟩, f.normal_ker⟩, inf_le_left, fun v =>
    ⟨fun x hx => (iff hx.1).1 hx.2, fun x hx => ⟨hx.2, (iff hx.2).2 (unramified v hx)⟩⟩⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
