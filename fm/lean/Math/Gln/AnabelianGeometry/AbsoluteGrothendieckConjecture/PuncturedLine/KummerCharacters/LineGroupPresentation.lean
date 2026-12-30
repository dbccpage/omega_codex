import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.KummerCharacters.LineGroupProjective

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
  {m : ℕ} {x : Fin (m + 1) → F} {d : Fin (m + 1) → Option (Qb p)} {π : RatFuncAbsGaloisGroup p →* F} {ε : ℕ → Qb p}

theorem sum_snoc_neg_sum (a : Fin m → ℤ) : ∑ c : Fin (m + 1), (Fin.snoc a (-∑ i, a i) : Fin (m + 1) → ℤ) c = 0 := by
  rw [Fin.sum_univ_castSucc]; simp

theorem generators_castSucc_of_isPi (h : IsPi p x d π ε) : Gens p fun i : Fin m => x i.castSucc := by
  classical
  have hp : p.Prime := Fact.out
  choose t h1 h2 using fun α : Fin m → ZMod p => exists_character_prime_of_sum_eq_zero p h _ (sum_snoc_neg_sum fun i => ((α i).val : ℤ))
  have h3 : ∀ α (i : Fin m), t α (x i.castSucc) = Multiplicative.ofAdd (α i) := fun α i => by
    rw [h2]; simp
  have hinj : Function.Injective fun α => (t α).comp π := fun α β e => by
    funext i
    obtain ⟨γ, hγ⟩ := h.2.2.1 (x i.castSucc)
    have := DFunLike.congr_fun e γ
    simp only [MonoidHom.comp_apply, hγ, h3] at this
    exact Multiplicative.ofAdd.injective this
  have key : ∀ χ : F →* Multiplicative (ZMod p), IsLocallyConstant χ → (∀ i : Fin m, χ (x i.castSucc) = 1) →
      χ = t 0 := by
    intro χ hχ hx
    have hgood : ∀ ψ : F →* Multiplicative (ZMod p), IsLocallyConstant ψ → IsOpen ((ψ.comp π).ker : Set (RatFuncAbsGaloisGroup p)) ∧
        ∀ a ∉ Set.range d, ∀ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O a → ∀ δ : RatFuncAbsGaloisGroup p, Ine p O δ → ψ.comp π δ = 1 :=
      fun ψ hψ => ⟨(hψ.comp_continuous h.2.1) {1}, fun a ha O hO δ hδ => by
        rw [MonoidHom.comp_apply, unramified_of_isPi p h a ha O hO δ hδ, map_one]⟩
    have hmem : χ.comp π ∈ Finset.univ.image fun α => (t α).comp π := by
      by_contra hn
      have h4 := card_unramified_characters_le_pow₃ p m d h.1 (insert (χ.comp π) (Finset.univ.image fun α => (t α).comp π)) (by
        intro ψ hψ
        rcases Finset.mem_insert.mp hψ with rfl | hψ
        · exact hgood χ hχ
        · obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hψ
          exact hgood _ (h1 α))
      rw [Finset.card_insert_of_notMem hn, Finset.card_image_of_injective _ hinj] at h4
      simp at h4
    obtain ⟨α, -, hα⟩ := Finset.mem_image.mp hmem
    have h5 : t α = χ := (MonoidHom.cancel_right h.2.2.1).1 hα
    have h6 : α = 0 := funext fun i => Multiplicative.ofAdd.injective (by rw [← h3, h5, hx]; rfl)
    rw [← h5, h6]
  intro χ hχ hx
  rw [key χ hχ hx, ← key 1 (IsLocallyConstant.const 1) fun _ => rfl]

theorem freeSys_castSucc_of_isPi (hL : UnramifiedEmbeddingSolutions p) (hF : FreenessStatement p) (h : IsPi p x d π ε) :
    FreeSys p (⊤ : Subgroup F) m fun i : Fin m => ⟨x i.castSucc, Subgroup.mem_top _⟩ := by
  refine hF F m (fun i => x i.castSucc) (projective_of_isPi p hL (Nat.succ_pos m) h) (generators_castSucc_of_isPi p h) fun i => ?_
  obtain ⟨χ, h1, h2⟩ := exists_character_prime_of_sum_eq_zero p h _ (sum_snoc_neg_sum fun j => if j = i then 1 else 0)
  refine ⟨χ, h1, fun j => ?_⟩
  rw [h2]
  simp

theorem character_prod_eq_one_of_isPi (hL : UnramifiedEmbeddingSolutions p) (hF : FreenessStatement p) (h : IsPi p x d π ε) (k : ℕ)
    (χ : F →* Multiplicative (ZMod (p ^ k))) (hχ : IsLocallyConstant χ) : χ (List.ofFn x).prod = 1 := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨t, h1, h2⟩ := exists_character_prime_pow_of_sum_eq_zero p h k _ (sum_snoc_neg_sum fun i => ((Multiplicative.toAdd (χ (x i.castSucc))).val : ℤ))
  have h3 : t.comp (⊤ : Subgroup F).subtype = χ.comp (⊤ : Subgroup F).subtype :=
    (freeSys_castSucc_of_isPi p hL hF h _ (isPGroup_multiplicative_zmod_pow p k) fun i => χ (x i.castSucc)).unique
      ⟨h1.comp_continuous continuous_subtype_val, fun i => by
        show t (x i.castSucc) = _
        rw [h2]; simp⟩
      ⟨hχ.comp_continuous continuous_subtype_val, fun i => rfl⟩
  have h4 : χ = t := MonoidHom.ext fun y => (DFunLike.congr_fun h3 ⟨y, trivial⟩).symm
  have h5 := congrArg (Int.cast : ℤ → ZMod (p ^ k))
    (sum_snoc_neg_sum fun i => ((Multiplicative.toAdd (χ (x i.castSucc))).val : ℤ))
  rw [Int.cast_sum, Int.cast_zero] at h5
  calc χ (List.ofFn x).prod = ∏ c, t (x c) := by
        rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
        exact Finset.prod_congr rfl fun c _ => DFunLike.congr_fun h4 (x c)
    _ = 1 := by simp only [h2]; rw [← ofAdd_sum, h5]; rfl

def freeSystemPresentsGenusZeroGroup : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (m : ℕ) (α β : Fin 0 → F)
    (x : Fin (m + 1) → F), 2 ≤ m →
    FreeSys p (⊤ : Subgroup F) m (fun i : Fin m => ⟨x i.castSucc, Subgroup.mem_top _⟩) → (List.ofFn x).prod = 1 →
    MarkSys p α β x

theorem puncturedLineGroupType_of_freeness_of_marking (hL : UnramifiedEmbeddingSolutions p) (hF : FreenessStatement p) (hM : MarkingTheorem p) (hS : freeSystemPresentsGenusZeroGroup p) : PuncturedLineGroupType p := by
  intro F _ _ _ _ _ _ n α β x d π ε hn h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨x', h1, h2⟩ := hM F _ x (proP_of_isPi p h) (fun χ hχ hx => generators_castSucc_of_isPi p h χ hχ fun i => hx _)
    (character_prod_eq_one_of_isPi p hL hF h)
  exact ⟨proP_of_isPi p h, ⟨m, _, freeSys_castSucc_of_isPi p hL hF h⟩, x', h1,
    hS F m α β x' (by omega) (freeSys_castSucc_of_isPi p hL hF (isPi_conj p h h1)) h2⟩

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineKummerCharacters
