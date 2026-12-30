import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.CyclicTowerDefs
namespace ArtinAllFields.Tr
open CategoryTheory

variable {S : Type} [CommRing S] {f : S} {l l' : List S} {E E' E'' : ℕ → ModuleCat.{0} S} {M M' N : ModuleCat.{0} S} {J J' : ℕ → Ideal S}

theorem Kills.mono (h : Kills J M) (hJ : ∀ m, J' m ≤ J m) : Kills J' M := fun x => (h x).imp fun m h a ha => h a (hJ m ha)

theorem Kills.finset (h : Kills J M) (hJ : Antitone J) {ι : Type} (s : Finset ι) (x : ι → M) : ∃ m, ∀ i ∈ s, ∀ a ∈ J m, a • x i = 0 := by
  choose m hm using h
  exact ⟨s.sup (m ∘ x), fun i hi a ha => hm _ a (hJ (Finset.le_sup (f := m ∘ x) hi) ha)⟩

theorem Kills.uniform [Module.Finite S M] (h : Kills J M) (hJ : Antitone J) : ∃ m, ∀ a ∈ J m, ∀ x : M, a • x = 0 := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := S) (M := M)
  obtain ⟨m, hm⟩ := h.finset hJ s id
  exact ⟨m, fun a ha x => (Submodule.span_le (p := Submodule.torsionBy S M a)).2 (fun y hy => hm y hy a ha) (hs.ge trivial)⟩

theorem IsCone.kills [IsNoetherianRing S] (h : IsCone f E E') (hJ : Antitone J) (hE : ∀ i, Kills J (E i)) (i : ℕ) :
    Kills (fun m => (J m ⊔ Ideal.span {f}) ^ 2) (E' i) := by
  obtain ⟨h0, α, β, hα, h⟩ := h
  have hJ' : Antitone fun m => J m ⊔ Ideal.span {f} := hJ.sup antitone_const
  have key : ∀ {M : ModuleCat.{0} S} (x : M) m, (∀ a ∈ J m, a • x = 0) → f • x = 0 → ∀ a ∈ J m ⊔ Ideal.span {f}, a • x = 0 :=
    fun x m h h' => sup_le (c := Ideal.torsionOf S _ x) h ((Ideal.span_singleton_le_iff_mem _).2 h')
  have h₁ : ∀ i y, ∃ m, ∀ a ∈ J m ⊔ Ideal.span {f}, a • α i y = 0 := fun i y => (hE i y).imp fun m hm =>
    key _ m (fun a ha => by rw [← map_smul, hm a ha, map_zero]) (by rw [← map_smul]; exact (h i).2.2.apply_apply_eq_zero y)
  intro x
  match i with
  | 0 => exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
  | 1 => obtain ⟨y, rfl⟩ := hα x; exact (h₁ 0 y).imp fun m hm a ha => hm a (Ideal.pow_le_self two_ne_zero ha)
  | i + 2 =>
    obtain ⟨m, hm⟩ := hE i (β i x)
    obtain ⟨s, hs⟩ := IsNoetherian.noetherian (J m ⊔ Ideal.span {f})
    have : ∀ b ∈ s, ∃ m', ∀ a ∈ J m' ⊔ Ideal.span {f}, a • b • x = 0 := fun b hb => by
      obtain ⟨y, hy⟩ := ((h i).1 (b • x)).1 (by
        rw [map_smul]; exact key _ m hm ((h i).2.1.apply_apply_eq_zero x) b (hs.le (Submodule.subset_span hb)))
      exact hy ▸ h₁ _ y
    choose! m' hm' using this
    refine ⟨m ⊔ s.sup m', show _ ^ 2 ≤ Ideal.torsionOf S _ x from ?_⟩
    rw [sq, Ideal.mul_le]
    intro b hb a ha
    rw [Ideal.mem_torsionOf_iff, mul_smul]
    exact (Submodule.span_le (p := Ideal.torsionOf S _ (a • x))).2
      (fun b hb => (smul_comm b a x).trans (hm' b hb a (hJ' (le_sup_of_le_right (Finset.le_sup hb)) ha))) (hs.ge (hJ' le_sup_left hb))

theorem IsKoszul.kills [IsNoetherianRing S] (h : IsKoszul l E E') (hJ : Antitone J) (hE : ∀ i, Kills J (E i)) (i : ℕ) :
    Kills (fun m => (J m ⊔ Ideal.ofList l) ^ 2 ^ l.length) (E' i) := by
  induction l generalizing E J with
  | nil =>
    intro x
    obtain ⟨y, rfl⟩ := (h i).some.toLinearEquiv.surjective x
    exact (hE i y).imp fun m hm a ha => by rw [← map_smul, hm a (by simpa using ha), map_zero]
  | cons f l ih =>
    obtain ⟨E₁, h, h'⟩ := h
    refine (ih h' (fun a b hab => Ideal.pow_right_mono (sup_le_sup_right (hJ hab) _) 2) (h.kills hJ hE)).mono fun m => ?_
    rw [List.length_cons, pow_succ' 2, pow_mul, Ideal.ofList_cons, ← sup_assoc]
    refine Ideal.pow_right_mono ?_ _
    generalize J m ⊔ Ideal.span {f} = I
    rw [sq, sq, Ideal.sup_mul, Ideal.mul_sup]
    exact sup_le (sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _) (le_sup_of_le_right (Ideal.mul_le_inf.trans inf_le_left))

theorem IsKoszul.artinian (h : IsKoszul l E E') (hE : ∀ i, IsArtinian S (E i)) (i : ℕ) : IsArtinian S (E' i) := by
  induction l generalizing E with
  | nil => exact isArtinian_of_linearEquiv (h i).some.toLinearEquiv
  | cons f l ih =>
    obtain ⟨E₁, ⟨h0, α, β, hα, h⟩, h'⟩ := h
    exact ih h' fun
      | 0 => inferInstance
      | 1 => isArtinian_of_surjective _ _ hα
      | i + 2 => isArtinian_of_range_eq_ker _ _ (h i).1.linearMap_ker_eq.symm

theorem Coregular.congr (h : Coregular l M N) (e : M ≃ₗ[S] M') : Coregular l M' N := by
  cases l with
  | nil => exact ⟨e.symm.trans h.some⟩
  | cons f l =>
    obtain ⟨hs, E₁, u, hu, he, h⟩ := h
    refine ⟨e.surjective.forall.2 fun x => ?_, E₁, e ∘ₗ u, e.injective.comp hu, e.surjective.forall.2 fun x => ?_, h⟩
    · obtain ⟨y, rfl⟩ := hs x; exact ⟨e y, by simp⟩
    · simpa only [← map_smul, e.map_eq_zero_iff, Set.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, e.injective.eq_iff] using he x

theorem IsKoszul.single (h : IsKoszul l E E') {d : ℕ} (hd : ∀ i, i ≠ d → Subsingleton (E i)) (hr : Coregular l (E d) N) :
    ∃ d', (∀ i, i ≠ d' → Subsingleton (E' i)) ∧ Nonempty (E' d' ≃ₗ[S] N) := by
  induction l generalizing E d with
  | nil => exact ⟨d, fun i hi => (h i).some.toLinearEquiv.subsingleton_congr.1 (hd i hi), hr.congr (h d).some.toLinearEquiv⟩
  | cons f l ih =>
    obtain ⟨E₁, ⟨h0, α, β, hα, h⟩, h'⟩ := h
    obtain ⟨hs, K, u, hu, he, hr⟩ := hr
    have h₁ : ∀ i x, α i x = 0 := fun i x => by
      by_cases hi : i = d
      · subst hi; exact ((h i).2.2 x).2 (hs x)
      · rw [(hd i hi).elim x 0, map_zero]
    have h₂ : ∀ i, Function.Injective (β i) := fun i => (injective_iff_map_eq_zero _).2 fun x hx => by
      obtain ⟨y, rfl⟩ := ((h i).1 x).1 hx; exact h₁ _ y
    refine ih h' (d := d + 2) (fun
      | 0, _ => h0
      | 1, _ => subsingleton_of_forall_eq 0 (hα.forall.2 (h₁ 0))
      | i + 2, hi => have := hd i (by omega); (h₂ i).subsingleton) (hr.congr ?_)
    exact LinearEquiv.ofInjective u hu ≪≫ₗ LinearEquiv.ofEq _ _ (Submodule.ext fun x => (he x).symm.trans ((h d).2.1 x)) ≪≫ₗ
      (LinearEquiv.ofInjective (β d) (h₂ d)).symm

theorem IsKoszul.append (h : IsKoszul l E E') (h' : IsKoszul l' E' E'') : IsKoszul (l ++ l') E E'' := by
  induction l generalizing E with
  | cons f l ih => exact h.imp fun _ h => ⟨h.1, ih h.2⟩
  | nil =>
    cases l' with
    | nil => exact fun i => ⟨(h i).some ≪≫ (h' i).some⟩
    | cons f l =>
      have e := fun i => (h i).some.toLinearEquiv
      obtain ⟨E₁, ⟨h0, α, β, hα, h⟩, h'⟩ := h'
      refine ⟨E₁, ⟨h0, fun i => α i ∘ₗ (e i).toLinearMap, fun i => (e i).symm.toLinearMap ∘ₗ β i, hα.comp (e 0).surjective,
        fun i => ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩⟩, h'⟩
      · simpa [(e (i + 1)).surjective.exists] using (h i).1 x
      · simpa only [← map_smul, LinearEquiv.map_eq_zero_iff, Set.mem_range, LinearEquiv.coe_coe, LinearMap.comp_apply,
          LinearEquiv.symm_apply_eq] using (h i).2.1 (e i x)
      · simpa [(e i).surjective.exists, ← map_smul] using (h i).2.2 (e i x)

end ArtinAllFields.Tr
