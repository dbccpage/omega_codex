import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.IwasawaProductPrimes.TwoFactors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.CompleteLocalDomainArc
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing ArtinAllFields

def splitAt {ι Γ : Type} [DecidableEq ι] [CommGroup Γ] [TopologicalSpace Γ] (i : ι) :
    (ι → Γ) ≃ₜ* Γ × ({j // j ≠ i} → Γ) where
  toFun f := (f i, fun j => f j)
  invFun x j := if h : j = i then x.1 else x.2 ⟨j, h⟩
  left_inv f := funext fun j => by by_cases h : j = i <;> simp [h]
  right_inv x := Prod.ext (by simp) (funext fun j => by simp [j.2])
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_apply i).prodMk (continuous_pi fun j => continuous_apply j.1)
  continuous_invFun := continuous_pi fun j => by
    by_cases h : j = i
    · simpa [h] using continuous_fst
    · simp only [dif_neg h]
      exact (continuous_apply (⟨j, h⟩ : {j // j ≠ i})).comp continuous_snd

theorem zpFinite_pi {p : ℕ} [Fact p.Prime] {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] :
    ∀ (n : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = n → IsFiniteZpModule p (ι → Γ)
  | 0, ι, _, h => by
    have := Fintype.card_eq_zero_iff.1 h
    exact IsFiniteZpModule.of_isPGroup fun g => ⟨0, Subsingleton.elim _ _⟩
  | n + 1, ι, _, h => by
    classical
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card ι by omega)
    have := zpFinite_pi n {j // j ≠ i} (Γ := Γ) (by simp [Fintype.card_subtype_compl, h])
    exact IsFiniteZpModule.of_equiv (splitAt i)

abbrev single {ι Γ : Type} [DecidableEq ι] [CommGroup Γ] [TopologicalSpace Γ] (i : ι) : Γ →ₜ* (ι → Γ) :=
  ⟨MonoidHom.mulSingle (fun _ : ι => Γ) i, continuous_mulSingle (A := fun _ : ι => Γ) i⟩

set_option maxHeartbeats 2000000 in
theorem isPrime_pi {p : ℕ} [Fact p.Prime] {O Γ : Type} [CommRing O] [IsCoef p O] [CommGroup Γ] [TopologicalSpace Γ]
    [IsFiniteZpModule p Γ] : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
    ∀ (𝔭 : ι → Ideal (Iwasawa O Γ)), (∀ i, (𝔭 i).IsPrime) → (∀ i, (p : Iwasawa O Γ) ∈ 𝔭 i) →
    (Ideal.span {(p : Iwasawa O (ι → Γ))} ⊔ ⨆ i, (𝔭 i).map (push O (single i)).toRingHom).IsPrime
  | 0, ι, _, _, h, 𝔭, _, _ => by
    have := Fintype.card_eq_zero_iff.1 h
    have : IsFiniteZpModule p (ι → Γ) := zpFinite_pi 0 ι h
    have hinj : Function.Injective (aug O (ι → Γ)) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have : x ∈ augIdeal O (Set.univ : Set (ι → Γ)) := by rw [← ker_aug]; exact hx
      refine Iwasawa.ext fun U => ?_
      rw [map_zero]
      exact mem_augIdeal_iff.1 this U (fun g _ => Subsingleton.elim 1 g ▸ one_mem U)
    have hsurj : Function.Surjective (aug O (ι → Γ)) := fun a => ⟨algebraMap O _ a, AlgHom.commutes _ a⟩
    have e : Ideal.span {(p : Iwasawa O (ι → Γ))} ⊔ ⨆ i, (𝔭 i).map (push O (single i)).toRingHom =
        (maximalIdeal O).comap (aug O (ι → Γ)) := by
      rw [iSup_of_empty, sup_bot_eq, IsCoef.maximalIdeal_eq (p := p)]
      refine le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (by simp)) fun x hx => ?_
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (Ideal.mem_comap.1 hx)
      refine Ideal.mem_span_singleton.2 ⟨algebraMap O _ b, hinj ?_⟩
      rw [hb]; simp
    rw [e]
    infer_instance
  | n + 1, ι, _, _, h, 𝔭, h𝔭, hp => by
    obtain ⟨i⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card ι by omega)
    have hcard : Fintype.card {j // j ≠ i} = n := by simp [Fintype.card_subtype_compl, h]
    have : IsFiniteZpModule p ({j // j ≠ i} → Γ) := zpFinite_pi n _ hcard
    let Q : Ideal (Iwasawa O ({j // j ≠ i} → Γ)) :=
      Ideal.span {(p : Iwasawa O ({j // j ≠ i} → Γ))} ⊔ ⨆ j : {j // j ≠ i}, (𝔭 j).map (push O (single j)).toRingHom
    have : Q.IsPrime := isPrime_pi n _ hcard (fun j => 𝔭 j) (fun j => h𝔭 j) fun j => hp j
    have hQ : (p : Iwasawa O ({j // j ≠ i} → Γ)) ∈ Q := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    have := h𝔭 i
    have H := isPrime_pair (𝔭 i) (hp i) Q hQ
    let E := (pushEquiv O (splitAt (Γ := Γ) i)).toRingEquiv.toRingHom
    suffices e : Ideal.span {(p : Iwasawa O (ι → Γ))} ⊔ (⨆ j, (𝔭 j).map (push O (single j)).toRingHom) =
        (Ideal.span {(p : Iwasawa O (Γ × ({j // j ≠ i} → Γ)))} ⊔
          (𝔭 i).map (push O (ContinuousMonoidHom.inl Γ ({j // j ≠ i} → Γ))).toRingHom ⊔
          Q.map (push O (ContinuousMonoidHom.inr Γ ({j // j ≠ i} → Γ))).toRingHom).comap E by
      rw [e]; exact H.comap E
    have hE : Function.Bijective E := (pushEquiv O (splitAt (Γ := Γ) i)).bijective
    have key : ∀ j, ((𝔭 j).map (push O (single j)).toRingHom).map E =
        (𝔭 j).map (push O ((splitAt (Γ := Γ) i : (ι → Γ) →ₜ* _).comp (single j))).toRingHom := fun j => by
      rw [Ideal.map_map]; congr 1
      exact RingHom.ext fun x => push_push _ _ x
    have hi : (splitAt (Γ := Γ) i : (ι → Γ) →ₜ* _).comp (single i) = ContinuousMonoidHom.inl Γ ({j // j ≠ i} → Γ) := by
      ext g j
      · exact Pi.mulSingle_eq_same (M := fun _ : ι => Γ) i g
      · exact Pi.mulSingle_eq_of_ne (M := fun _ : ι => Γ) j.2 g
    have hj : ∀ j : {j // j ≠ i}, (splitAt (Γ := Γ) i : (ι → Γ) →ₜ* _).comp (single (j : ι)) =
        (ContinuousMonoidHom.inr Γ ({j // j ≠ i} → Γ)).comp (single j) := fun j => by
      ext g k
      · exact Pi.mulSingle_eq_of_ne (M := fun _ : ι => Γ) (Ne.symm j.2) g
      · show Pi.mulSingle (M := fun _ : ι => Γ) (j : ι) g (k : ι) = Pi.mulSingle (M := fun _ : {j // j ≠ i} => Γ) j g k
        simp [Pi.mulSingle_apply, Subtype.ext_iff]
    have hmap : (Ideal.span {(p : Iwasawa O (ι → Γ))} ⊔ (⨆ j, (𝔭 j).map (push O (single j)).toRingHom)).map E =
        Ideal.span {(p : Iwasawa O (Γ × ({j // j ≠ i} → Γ)))} ⊔
          (𝔭 i).map (push O (ContinuousMonoidHom.inl Γ ({j // j ≠ i} → Γ))).toRingHom ⊔
          Q.map (push O (ContinuousMonoidHom.inr Γ ({j // j ≠ i} → Γ))).toRingHom := by
      have hsplit : (⨆ j, (𝔭 j).map (push O (single j)).toRingHom) = (𝔭 i).map (push O (single i)).toRingHom ⊔
          ⨆ j : {j // j ≠ i}, (𝔭 j).map (push O (single (j : ι))).toRingHom := by
        refine le_antisymm (iSup_le fun j => ?_) (sup_le (le_iSup_of_le i le_rfl) (iSup_le fun j => le_iSup_of_le (j : ι) le_rfl))
        by_cases hji : j = i
        · subst hji; exact le_sup_left
        · exact le_sup_of_le_right (le_iSup_of_le ⟨j, hji⟩ le_rfl)
      rw [hsplit]
      simp only [Q, Ideal.map_sup, Ideal.map_iSup, key, hi, hj, Ideal.map_span, Set.image_singleton, map_natCast]
      simp only [Ideal.map_map]
      have : ∀ j : {j // j ≠ i}, (push O ((ContinuousMonoidHom.inr Γ ({j // j ≠ i} → Γ)).comp (single j))).toRingHom =
          (push O (ContinuousMonoidHom.inr Γ ({j // j ≠ i} → Γ))).toRingHom.comp (push O (single j)).toRingHom :=
        fun j => RingHom.ext fun x => (push_push _ _ x).symm
      simp only [this]
      conv_rhs => rw [← sup_idem (Ideal.span {(p : Iwasawa O (Γ × ({j // j ≠ i} → Γ)))})]
      ac_rfl
    rw [← hmap, Ideal.comap_map_of_bijective E hE]

end ArtinAllFieldsProofs.CompleteLocalDomainArc
