import Mathlib

set_option autoImplicit false

open Submodule

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Rank

variable {G : Type} [Group G]

structure Classes (D : Subgroup G) (C : ℕ) where
  rep : G → G
  cls : G → Fin C
  lift : Fin C → G
  rep_mul : ∀ γ ∈ D, ∀ σ, rep (γ * σ) = rep σ
  ncard_le : ((fun γ σ => cls (γ * σ)) '' (D : Set G)).ncard ≤ C

def Classes.point {D : Subgroup G} {C : ℕ} (P : Classes D C) (σ : G) : G :=
  P.lift (P.cls σ) * P.rep σ

theorem Classes.ncard_point_le [Finite G] {D : Subgroup G} {C : ℕ} (P : Classes D C) {X : Type*}
    (f : G → X) : ((fun γ σ => f (P.point (γ * σ))) '' (D : Set G)).ncard ≤ C := by
  refine le_trans ?_ ((Set.ncard_image_le
    (f := fun (κ : G → Fin C) σ => f (P.lift (κ σ) * P.rep σ))).trans P.ncard_le)
  rw [Set.image_image]
  exact (congrArg _ (Set.image_congr fun γ hγ => by simp only [point, P.rep_mul γ hγ])).le

theorem exists_classes {M : Type*} [Monoid M] [Finite M] {D : Subgroup G} (φ : D →* M) {C : ℕ}
    (hC : Nat.card M ≤ C) : ∃ P : Classes D C, ∀ σ, ∃ n : D, φ n = 1 ∧ P.point σ = n * σ := by
  obtain ⟨T, hT, -⟩ := D.exists_isComplement_right 1
  let ι : M ↪ Fin C := (Finite.equivFin M).toEmbedding.trans (Fin.castLEEmb hC)
  let part (σ : G) : D := (hT.equiv σ).1
  refine ⟨⟨fun σ => (hT.equiv σ).2, fun σ => ι (φ (part σ)), fun i => (ι ∘ φ).invFun i,
    fun γ hγ σ => by rw [hT.equiv_mul_left_of_mem hγ], ?_⟩, fun σ => ?_⟩
  · refine (Set.ncard_le_ncard (t := Set.range fun m σ => ι (m * φ (part σ))) ?_).trans
      ((Finite.card_range_le _).trans hC)
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨φ ⟨γ, hγ⟩, funext fun σ => ?_⟩
    simp only [part, hT.equiv_mul_left_of_mem hγ, map_mul]
  · refine ⟨(ι ∘ φ).invFun (ι (φ (part σ))) * (part σ)⁻¹, ?_, ?_⟩
    · rw [map_mul, ι.injective (Function.invFun_eq (f := ι ∘ φ) ⟨part σ, rfl⟩), ← map_mul,
        mul_inv_cancel, map_one]
    · rw [Subgroup.coe_mul, mul_assoc]
      exact congrArg _ (hT.equiv_snd_eq_inv_mul σ)

variable {R : Type} [Fintype R] {N l : ℕ} [NeZero N]

theorem card_quotient_le (hl : 0 < l) (V : Submodule (ZMod N) (R → ZMod N)) :
    Nat.card (V ⧸ LinearMap.range (l : Module.End (ZMod N) V)) ≤ l ^ Fintype.card R := by
  classical
  let f : V →+ V := (l : Module.End (ZMod N) V).toAddMonoidHom
  calc _ = Nat.card f.ker := AddSubgroup.index_range (f := f)
    _ ≤ Nat.card (R → {x : ZMod N // l • x = 0}) :=
      Nat.card_le_card_of_injective (fun v x => ⟨v.1.1 x, congrArg (fun w : V => w.1 x) v.2⟩)
        fun _ _ e => Subtype.ext (Subtype.ext (funext fun x => congrArg (·.1) (congrFun e x)))
    _ ≤ _ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_subtype]
      exact Nat.pow_le_pow_left (IsAddCyclic.card_nsmul_eq_zero_le hl) _

theorem exists_classes_orbit (hl : 0 < l) (D : Subgroup G)
    (ρ : G →* Module.End (ZMod N) (R → ZMod N)) (e : R → ZMod N) :
    ∃ P : Classes D ((l ^ Fintype.card R) ^ l ^ Fintype.card R), ∀ γ ∈ D, ∀ σ,
      ∃ w ∈ span (ZMod N) ((ρ · e) '' (D : Set G)),
        ρ (P.point (γ * σ) * σ⁻¹) e = ρ γ e + l • w := by
  set V := span (ZMod N) ((ρ · e) '' (D : Set G))
  have hV (γ : D) : V ≤ V.comap (ρ γ) := span_le.2 <| by
    rintro _ ⟨σ, hσ, rfl⟩
    exact subset_span ⟨γ * σ, D.mul_mem γ.2 hσ, by simp⟩
  let ρV := Representation.subrepresentation (ρ.comp D.subtype) V hV
  let W := LinearMap.range (l : Module.End (ZMod N) V)
  let φ := ρV.quotient W <| by
    rintro γ _ ⟨v, rfl⟩
    exact ⟨ρV γ v, (map_nsmul (ρV γ) l v).symm⟩
  have : Finite (V ⧸ W) := .of_surjective _ W.mkQ_surjective
  have : Finite (Module.End (ZMod N) (V ⧸ W)) := .of_injective _ DFunLike.coe_injective
  obtain ⟨P, hP⟩ := exists_classes φ (C := (l ^ Fintype.card R) ^ l ^ Fintype.card R) <|
    (Nat.card_le_card_of_injective _ DFunLike.coe_injective).trans <| Nat.card_fun.trans_le <|
      pow_le_pow (card_quotient_le hl V) (Nat.one_le_pow _ _ hl) (card_quotient_le hl V)
  refine ⟨P, fun γ hγ σ => ?_⟩
  obtain ⟨n, hn, hσ⟩ := hP (γ * σ)
  obtain ⟨w, hw⟩ := (Submodule.Quotient.eq W).1
    (LinearMap.congr_fun hn (W.mkQ ⟨ρ γ e, subset_span ⟨γ, hγ, rfl⟩⟩))
  refine ⟨w, w.2, ?_⟩
  rw [hσ, ← mul_assoc, mul_inv_cancel_right, map_mul]
  exact eq_add_of_sub_eq' (congrArg Subtype.val hw).symm

end MainClauses.AnabelianReciprocity.ProP.Bound.Rank
