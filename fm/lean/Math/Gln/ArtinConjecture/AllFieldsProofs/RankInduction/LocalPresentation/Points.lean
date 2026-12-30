import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.GeneratorValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingSubstitution
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

def IsGen (L : ∀ v : WildPrime F, LocBasis v.1) : LCo F n → Prop
  | .par .w => True
  | .par (.δ v g _) => ∃ i, g = (L v).g i
  | .t _ => True
  | .c v g _ => g = (L v).s ∨ ∃ i, g = (L v).g i

section
variable {B : Type} [CommRing B] [IsLocalRing B]

theorem Loc.eq_of_gens (hp : (p : B) ∈ maximalIdeal B) (sep : IsHausdorff (maximalIdeal B) B) (L : ∀ v : WildPrime F, LocBasis v.1)
    {P P' : Loc F n B} (hP : IsLoc P) (hP' : IsLoc P') (r : ∀ a, P.co a ∈ maximalIdeal B) (r' : ∀ a, P'.co a ∈ maximalIdeal B)
    (h : ∀ a, IsGen L a → P.co a = P'.co a) : P = P' := by
  have hw : P.w = P'.w := h (.par .w) trivial
  have ht : P.t = P'.t := funext fun j => h (.t j) trivial
  have hc (v : WildPrime F) (g : Dec v.1) (hg : g = (L v).s ∨ ∃ i, g = (L v).g i) : P.c v g = P'.c v g := by
    rw [← Rep.of_val (P.c v g), ← Rep.of_val (P'.c v g)]
    exact congrArg ElementCoordinate.of (funext fun a => h (.c v g a) hg)
  refine Loc.ext hw (funext fun v => ?_) ht (funext fun v => ?_)
  · have e (k : Fin (n + 1)) : (fun g => P.δ v g k) = fun g => P'.δ v g k := by
      refine char_eq hp sep (L v) (hP.chr v k) (hP'.chr v k) (fun g => r (.par (.δ v g k))) (fun g => r' (.par (.δ v g k))) fun i => ?_
      have := h (.par (.δ v ((L v).g i) k)) ⟨i, rfl⟩
      simpa [Loc.co, Par.co] using this
    funext g k
    exact congrFun (e k) g
  · have h2 : ArtinAllFields.EF.RankInduction₂.IsHom P.t (P'.c v) := by rw [ht]; exact hP'.comp v
    exact comp_eq hp sep (L v) (hP.comp v) h2 (fun g a => r (.c v g a)) (fun g a => r' (.c v g a))
      (hc v _ (.inl rfl)) fun i => hc v _ (.inr ⟨i, rfl⟩)

end

section
variable {B : Type} [CommRing B] [IsCNL B]

omit [Fact p.Prime] in
theorem p_mem (O : Type) [CommRing O] [IsScal p O] [Algebra O B] [AnalyticLocalRing O B] : (p : B) ∈ maximalIdeal B := by
  have := AnalyticLocalRing.loc (O := O) (B := B)
  rw [← map_natCast (algebraMap O B) p]
  exact map_nonunit (algebraMap O B) _ IsScal.p_mem

variable {O : Type} [CommRing O] [IsScal p O] [Algebra O B] [AnalyticLocalRing O B]

omit [IsScal p O] [IsCNL B] [AnalyticLocalRing O B] in
theorem coord_map_universalLocal (f : 𝕃 O F n →ₐ[O] B) (a : LCo F n) : ((uL O F n).map f).co a = f (Ser.X O a) := by
  rw [Rep.loc_co_map, uL, Rep.loc_co_of]

theorem hom_eq_of_gens (L : ∀ v : WildPrime F, LocBasis v.1) (f f' : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] [IsLocalHom f']
    (hf : locs O F n ≤ RingHom.ker f) (hf' : locs O F n ≤ RingHom.ker f')
    (h : ∀ a, IsGen L a → f (Ser.X O a) = f' (Ser.X O a)) : f = f' := by
  have E : (uL O F n).map f = (uL O F n).map f' := by
    refine Loc.eq_of_gens (p_mem O) inferInstance L ((locs_le_ker_iff_isLoc f).1 hf) ((locs_le_ker_iff_isLoc f').1 hf')
      (fun a => ?_) (fun a => ?_) fun a ha => ?_
    · rw [coord_map_universalLocal]; exact Rep.X_mem f a
    · rw [coord_map_universalLocal]; exact Rep.X_mem f' a
    · rw [coord_map_universalLocal, coord_map_universalLocal]; exact h a ha
  calc f = ((uL O F n).map f).hom O := (Loc.hom_map f).symm
    _ = ((uL O F n).map f').hom O := by rw [E]
    _ = f' := Loc.hom_map f'

theorem hom_eq_of_gens_of_le (L : ∀ v : WildPrime F, LocBasis v.1) {I : Ideal (𝕃 O F n)} (hI : locs O F n ≤ I)
    (f f' : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] [IsLocalHom f'] (hf : I ≤ RingHom.ker f) (hf' : I ≤ RingHom.ker f')
    (h : ∀ a, IsGen L a → f (Ser.X O a) = f' (Ser.X O a)) : f = f' :=
  hom_eq_of_gens L f f' (hI.trans hf) (hI.trans hf') h

theorem hom_eq_of_gens_pattern (L : ∀ v : WildPrime F, LocBasis v.1) {I : Ideal (𝕃 O F n)} (hI : locs O F n ≤ I)
    (free : WildPrime F → Fin (n + 1) → Fin (n + 1) → Prop)
    (hz : ∀ v g (i k : Fin (n + 1)), i ≠ k → ¬ free v i k → Ser.X O (.c v g (.y i k)) ∈ I)
    (f f' : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] [IsLocalHom f'] (hf : I ≤ RingHom.ker f) (hf' : I ≤ RingHom.ker f')
    (h : ∀ a, IsGen L a → (∀ v g (i k : Fin (n + 1)), a = .c v g (.y i k) → i = k ∨ free v i k) → f (Ser.X O a) = f' (Ser.X O a)) :
    f = f' := by
  refine hom_eq_of_gens_of_le L hI f f' hf hf' fun a ha => ?_
  by_cases H : ∀ v g (i k : Fin (n + 1)), a = .c v g (.y i k) → i = k ∨ free v i k
  · exact h a ha H
  · simp only [not_forall, not_or] at H
    obtain ⟨v, g, i, k, rfl, ne, nf⟩ := H
    have m := hz v g i k ne nf
    rw [RingHom.mem_ker.1 (hf m), RingHom.mem_ker.1 (hf' m)]

end

end ArtinAllFieldsProofs.ErasingSubstitution
