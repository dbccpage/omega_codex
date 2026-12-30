import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.Shapiro
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Transfer
import Gln.ArtinConjecture.AllFields.Chains.Cuts.Flags
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace
open Ch ArtinAllFields.Cx
section
open ArtinSoluble.Z.K (map_cob cob_congr cob_sub)
variable {R G Γ Γ' 𝔾 I I' J B B' : Type} [CommRing R] [Group G] [Group Γ] [Group 𝔾] [TopologicalSpace 𝔾] [AddCommGroup B] [Module R B]
  [AddCommGroup B'] [Module R B'] {C : CorrespondenceFibre₃ G Γ 𝔾 I} {Ψ : Sys R Γ J B} {T : Sys R Γ' I' B'} {P : Subgroup G} {𝔎 : Fib P I}

variable (C) in
def whole : CorrespondenceFibre₃ G Γ 𝔾 I := { C with 𝔉.bd := fun _ => False }

theorem valid_whole (h : C.Valid) : (whole C).Valid := ⟨{ h.fib with bd_anti := fun _ _ _ => id, bd_act := fun _ _ => id }, h.comm⟩

theorem stokes (vf : C.𝔉.Valid) (v : (C.tot Ψ).Valid) (w : ((whole C).tot Ψ).Valid) (Θ : ((whole C).tot Ψ).Ch →ₗ[R] T.Ch) {e} (hΘ : IsHom e Θ)
    (F : ((C.piece 𝔎).tot Ψ).Ch →ₗ[R] T.Ch) (comm : ∀ x, d (F x) = F (d x))
    (eq : ∀ t, ∀ φ ∈ (C.tot Ψ).sub t, 𝔎.ok (t.map Prod.fst) → F (Sys.of _ t φ) = Θ (Sys.of _ t φ))
    (van : ∀ t, ∀ φ ∈ (C.tot Ψ).sub t, C.𝔉.bd (t.map Prod.fst) → (¬ ∃ γ, 𝔎.ok ((t.map Prod.fst).map (C.𝔉.act γ))) → Θ (Sys.of _ t φ) = 0) :
    Htpy R (-1 + e) (F ∘ₗ C.toFace Ψ 𝔎) 0 := by
  obtain z | tf : C.toFace Ψ 𝔎 = 0 ∨ ∀ t, ∀ φ ∈ (C.tot Ψ).sub t,
      C.toFace Ψ 𝔎 (Sys.of _ t φ) = (-1 : ℤ) ^ t.length • (cob (C.onFace Ψ 𝔎 · φ) t - d (C.onFace Ψ 𝔎 t φ)) := by
    rw [CorrespondenceFibre₃.toFace, Sys.desc]; split_ifs with h; exacts [.inr h.choose_spec, .inl rfl]
  · exact .of_eq (by simp [z])
  let On (t : List (I × J)) := ∃ γ, 𝔎.ok ((t.map Prod.fst).map (C.𝔉.act γ))
  have inv (γ t) : On (List.map ((C.tot Ψ).act γ) t) ↔ On t :=
    (Equiv.mulRight γ.1).exists_congr (by simp [Function.comp_def, vf.act_mul])
  obtain ⟨η, hη⟩ : ∃ η : _ → _ → T.Ch, ∀ t φ, η t φ = if On t then 0 else Θ (Sys.of _ t φ) := ⟨_, fun _ _ => rfl⟩
  have c₀ := ((whole C).tot Ψ).isCo_of.post Θ
  have c₁ : (C.tot Ψ).IsCo η := by
    refine ⟨by simp [hη], fun t => .of_comb fun r a ma b mb => ?_, fun t φ m z => ?_, fun γ t φ m m' => ?_⟩
    · simp only [hη]; split_ifs; exacts [by simp, (c₀.lin t).comb r ma mb]
    · rw [hη, ite_eq_left_iff]
      by_cases b : C.𝔉.bd (t.map Prod.fst)
      · exact van t φ m b
      · exact fun _ => c₀.null t φ m (by rw [CorrespondenceFibre₃.tot_null, if_neg b] at z; rwa [CorrespondenceFibre₃.tot_null, if_neg (by exact id)])
    · rw [hη, hη]; exact if_congr (inv γ t) rfl (c₀.inv γ t φ m m')
  have key (t φ) (m : φ ∈ (C.tot Ψ).sub t) : F (C.onFace Ψ 𝔎 t φ) = Θ (Sys.of _ t φ) - η t φ := by
    rw [hη, CorrespondenceFibre₃.onFace]
    by_cases h : On t
    · rw [dif_pos h, if_pos h, sub_zero, eq _ _ (v.sub_act _ t φ m) (by 
        have o := h.choose_spec; generalize h.choose = γ at o; rwa [List.map_map] at o ⊢)]
      exact congrArg Θ (w.of_act _ m)
    · rw [dif_neg h, if_neg h, sub_self, map_zero]
  have c := Sys.IsCo.byLength fun n => c₁.zsmul ((-1) ^ n)
  refine Sys.htpy_of_gen (f' := 0) ((C.tot Ψ).desc fun t φ => (-1 : ℤ) ^ t.length • η t φ) (fun t φ m => ?_) fun t _ φ m => ?_
  · rw [c.desc_of m, hη, ← add_assoc]
    exact zsmul_mem (by split_ifs; exacts [zero_mem _, hΘ.deg (Sys.of_mem (by simp))]) _
  rw [c.desc_of m, c.desc_d v m, Shuffle.cob_sign, LinearMap.comp_apply, tf t φ m, map_zsmul, map_zsmul, map_sub, ← comm, key t φ m, map_sub, hΘ.comm,
    w.d_of m, map_cob Θ, map_cob F, cob_congr (c' := fun u => Θ (Sys.of _ u φ) - η u φ) fun u le _ => ?_, cob_sub, LinearMap.zero_apply]
  · module
  rcases eq_or_ne u [] with rfl | ne
  · simp [CorrespondenceFibre₃.onFace, c₁.nil]
  · exact key u φ (v.sub_anti ne le m)
end

open EndAndLeviPositions Module in
theorem survive {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Side p K} {S 𝓘 E} {b : Bool} {F : CoordSubspace K (n + 1)} {a} {x : GA K n}
    (lev : IsLev p S) (n0 : n ≠ 0) (pp : IsProper n 𝓘) (dom : Dom X S n (X.pos F a) (X.pos (if b then ⊤ else ⊥) x))
    (ne : F ≠ if b then ⊤ else ⊥) (al : X.Allows (X.allow S (step n 𝓘 E)) F a) : b ∈ E ∧ finrank K F = finrank K (endSub n K b) := by
  obtain ⟨T, t, k⟩ := (allows_iff lev).1 al
  obtain ⟨T', t', e, i⟩ := dom.type lev le_rfl n.le_succ t
  have s : IsStd S (X.pos (if b then ⊤ else ⊥) x) (if b then .range n else ∅) := fun v _ => by
    split_ifs
    exacts [Finset.eq_of_subset_of_card_le (pos_subset ..) (by simp [card_pos]), Finset.card_eq_zero.1 (by rw [card_pos, finrank_bot])]
  obtain rfl := type_unique lev s t'
  obtain ⟨sub, c⟩ := type_subset lev t
  obtain rfl : T = endType n b := by
    have o := eq_or_insert sub
    rw [← e] at o
    cases b <;> rcases o with rfl | rfl
    · exact (ne (by simpa using c.symm)).elim
    · simp [endType]
    · simp [endType]
    · exact (ne (Submodule.eq_top_of_finrank_eq (by simp [← c]))).elim
  refine ⟨?_, by rw [← c, finrank_end]⟩
  rcases k with k | k | k
  · cases b <;> simp [endType, n0] at k
  · have := congrArg Finset.card k; cases b <;> simp [endType, n0] at this
  · exact (end_std pp).1 (k.2 (i s))

end ArtinAllFields.Zeta.ZetaThetaLift.ThetaLiftFace
