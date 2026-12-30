import Gln.AlgebraicGeometry.Flattening.Gluing.Factorisation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory.Join
open IsLocalRing

section
variable {S X V Y : Scheme.{u}} {g : Y ⟶ S} (Q : ValuativeCommSq g)

theorem ext (f : X ⟶ S) [UniversallyClosed f] (a : Spec (.of Q.K) ⟶ X) (e : a ≫ f = Q.i₁ ≫ g) :
    ∃ l : Spec (.of Q.R) ⟶ X, Spec.map (CommRingCat.ofHom (algebraMap Q.R Q.K)) ≫ l = a ∧ l ≫ f = Q.i₂ := by
  have h : ValuativeCriterion.Existence f := (UniversallyClosed.eq_valuativeCriterion.le _ _ _ ‹_›).1
  obtain ⟨l, h1, h2⟩ := (h (.mk Q.R Q.K a Q.i₂ ⟨e.trans Q.commSq.w⟩)).exists_lift
  exact ⟨l, h1, h2⟩

variable {y : V ⟶ X} [IsOpenImmersion y] {i : V ⟶ Y} {f : X ⟶ S} (e : i ≫ g = y ≫ f)
include e

theorem fin (a : Spec (.of Q.K) ⟶ V) (ha : a ≫ i = Q.i₁) (l : Spec (.of Q.R) ⟶ X)
    (h1 : Spec.map (CommRingCat.ofHom (algebraMap Q.R Q.K)) ≫ l = a ≫ y) (h2 : l ≫ f = Q.i₂)
    (h3 : l (closedPoint Q.R) ∈ Set.range y) : Q.commSq.HasLift := by
  obtain ⟨l, rfl⟩ := fac y l h3
  refine ⟨⟨l ≫ i, ?_, ?_⟩⟩
  · rw [← ha, ← Category.assoc, (cancel_mono y).1 ((Category.assoc _ _ _).trans h1)]
  · rw [Category.assoc, e, ← h2, Category.assoc]

theorem half [UniversallyClosed f] [IsOpenImmersion i] (O : X.Opens) (hy : ∀ x ∉ O, x ∈ Set.range y) (x : V)
    (hx : i x = Q.i₁ (closedPoint Q.K)) (hO : y x ∉ O) : Q.commSq.HasLift := by
  obtain ⟨a, ha⟩ := fac i Q.i₁ ⟨x, hx⟩
  obtain rfl : a (closedPoint Q.K) = x := i.isOpenEmbedding.injective ((app ha _).trans hx.symm)
  obtain ⟨l, h1, h2⟩ := ext Q f (a ≫ y) (by rw [Category.assoc, ← e, ← ha, Category.assoc])
  refine fin Q e a ha l h1 h2 (hy _ fun h => hO ?_)
  refine (congrArg (· ∈ O) (app2 h1 _)).mp ?_
  exact ((specializes_closedPoint _).map l.continuous).mem_open O.isOpen h
end

theorem proper {S X₁ X₂ Y₁ Y₂ G W : Scheme.{u}} [QuasiSeparatedSpace S] [CompactSpace Y₁] [CompactSpace Y₂]
    {g₁ : X₁ ⟶ S} {g₂ : X₂ ⟶ S} {y₁ : Y₁ ⟶ X₁} {y₂ : Y₂ ⟶ X₂}
    {p₁ : G ⟶ X₁} {p₂ : G ⟶ X₂} {ι : W ⟶ G} {w₁ : W ⟶ Y₁} {w₂ : W ⟶ Y₂} [IsOpenImmersion w₁] [IsOpenImmersion w₂]
    [IsOpenImmersion y₁] [IsOpenImmersion y₂] [IsProper p₁] [IsProper p₂] [IsProper g₁] [IsProper g₂]
    (g : pushout w₁ w₂ ⟶ S) (e₁ : pushout.inl _ _ ≫ g = y₁ ≫ g₁) (e₂ : pushout.inr _ _ ≫ g = y₂ ≫ g₂)
    (e : p₁ ≫ g₁ = p₂ ≫ g₂) (f₁ : w₁ ≫ y₁ = ι ≫ p₁) (f₂ : w₂ ≫ y₂ = ι ≫ p₂)
    (H : ∀ z, p₁ z ∈ Set.range y₁ → p₂ z ∈ Set.range y₂ → z ∈ Set.range ι)
    (H' : ∀ z, p₁ z ∈ Set.range y₁ ∨ p₂ z ∈ Set.range y₂) (O₁ : X₁.Opens) (O₂ : X₂.Opens)
    (a₁ : ∀ x ∉ O₁, x ∈ Set.range y₁) (a₂ : ∀ x ∉ O₂, x ∈ Set.range y₂)
    (b₁ : ∀ x, y₁ x ∈ O₁ → x ∈ Set.range w₁) (b₂ : ∀ x, y₂ x ∈ O₂ → x ∈ Set.range w₂) : IsProper g := by
  have c : w₁ ≫ pushout.inl w₁ w₂ = w₂ ≫ pushout.inr w₁ w₂ := pushout.condition
  have : IsSeparated g := by
    refine ⟨.of_isPreimmersion _ ⟨isOpen_iff_mem_nhds.2 fun t ht => ?_⟩⟩
    obtain h | h := pushout_surj _ _ (pullback.fst g g t) <;> obtain h' | h' := pushout_surj _ _ (pullback.snd g g t) <;>
      refine loc g _ _ ?_ t h h' ht
    · exact cross (p₁ := 𝟙 _) (p₂ := 𝟙 _) (ι := y₁) (w₁ := 𝟙 _) (w₂ := 𝟙 _) e₁ e₁ rfl (by simp) (by simp) rfl
        (fun _ h _ => h) fun x _ _ => ⟨x, rfl⟩
    · exact cross e₁ e₂ e f₁ f₂ c H fun x y h => (exists_of_pushout_inl_eq_inr _ _ x y h).imp fun _ h => h.1
    · exact cross e₂ e₁ e.symm f₂ f₁ c.symm (fun z h h' => H z h' h) fun x y h => (exists_of_pushout_inl_eq_inr _ _ y x h.symm).imp fun _ h => h.2
    · exact cross (p₁ := 𝟙 _) (p₂ := 𝟙 _) (ι := y₂) (w₁ := 𝟙 _) (w₂ := 𝟙 _) e₂ e₂ rfl (by simp) (by simp) rfl
        (fun _ h _ => h) fun x _ _ => ⟨x, rfl⟩
  have : CompactSpace ↥(pushout w₁ w₂) := ⟨by
    convert (isCompact_range (pushout.inl w₁ w₂).continuous).union (isCompact_range (pushout.inr w₁ w₂).continuous)
    exact (Set.eq_univ_of_forall (pushout_surj w₁ w₂)).symm⟩
  have := quasiCompact_of_compactSpace g
  have : UniversallyClosed g := .of_valuativeCriterion _ fun Q => by
    by_cases h : Q.i₁ (closedPoint Q.K) ∈ Set.range (w₁ ≫ pushout.inl w₁ w₂)
    · obtain ⟨a, ha⟩ := fac _ _ h
      obtain ⟨l, h1, h2⟩ := ext Q (p₁ ≫ g₁) (a ≫ ι) (by simp only [← ha, Category.assoc, e₁, reassoc_of% f₁])
      obtain h | h := H' (l (closedPoint Q.R))
      · exact fin Q e₁ (a ≫ w₁) (by simpa using ha) (l ≫ p₁) (by simp only [reassoc_of% h1, Category.assoc, f₁])
          (by simpa using h2) h
      · exact fin Q e₂ (a ≫ w₂) (by simpa [c] using ha) (l ≫ p₂) (by simp only [reassoc_of% h1, Category.assoc, f₂])
          (by simpa [e] using h2) h
    obtain ⟨x, hx⟩ | ⟨x, hx⟩ := pushout_surj _ _ (Q.i₁ (closedPoint Q.K))
    · refine half Q e₁ O₁ a₁ x hx fun hO => h ?_
      obtain ⟨w, rfl⟩ := b₁ x hO
      exact ⟨w, (app rfl w).symm.trans hx⟩
    · refine half Q e₂ O₂ a₂ x hx fun hO => h ?_
      obtain ⟨w, rfl⟩ := b₂ x hO
      exact ⟨w, (app c.symm w).symm.trans hx⟩
  have : LocallyOfFiniteType g := by
    have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
    refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType.{u}) (Scheme.Cover.mkOfCovers Bool
      (fun b => b.rec Y₁ Y₂) (fun b => b.rec (pushout.inl w₁ w₂) (pushout.inr w₁ w₂)) (fun x => ?_) ?_) ?_
    · exact (pushout_surj _ _ x).elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    · rintro (_ | _)
      exacts [inl_open _ _, inr_open _ _]
    · rintro (_ | _)
      · exact e₁.symm ▸ (inferInstance : LocallyOfFiniteType (y₁ ≫ g₁))
      · exact e₂.symm ▸ (inferInstance : LocallyOfFiniteType (y₂ ≫ g₂))
  exact {}

end FlatteningTheory.Join
