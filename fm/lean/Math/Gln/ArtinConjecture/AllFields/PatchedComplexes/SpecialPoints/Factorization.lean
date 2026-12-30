import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.Word
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Measures.LinearForms
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.MovedPointDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Shift
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFields.CyclicPatchedModules.S1
open ArtinSoluble ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.CyclicPatchedModules Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O : Type} [CommRing O] [IsCoef p O] {Pa : Patched E O}

theorem push_sub_mem {c : S.LevelClassGroup →ₜ* S.H} (hc : ∀ g, S.art (c g) = g) (μ : S.𝔸 O N) : push O (torMap N (c.comp S.art)) μ - μ ∈ S.eis O N := by
  refine Ideal.Quotient.eq.1 ?_
  have h : ((Pt.univ O (S.Tor N)).pull (torMap N (c.comp S.art))).map (Ideal.Quotient.mk (S.eis O N)) = (Pt.univ O (S.Tor N)).map (Ideal.Quotient.mk _) := by
    have := Pt.pull_congr (Ideal.Quotient.mk (S.eis O N)) (φ := torMap N (c.comp S.art)) (ψ := .id _) fun t => ?_
    · exact this.trans (by simp)
    induction t using Pi.mulSingle_induction with
    | one => simp
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | mulSingle i a =>
      change Sd.ch _ (torMap N _ (S.emb i a)) = Sd.ch _ (S.emb i a)
      rw [torMap_emb, ← div_eq_one, ← map_div, ← map_div, Sd.character_eq_one_iff_sub_one_mem]
      exact (eis_le_iff.1 le_rfl).2 i _ (by rw [mem_U, map_div]; simp [hc])
  exact RingHom.congr_fun h μ

theorem exists_word_through (H : Pa.Imports) (hS : S.Large) {c : S.LevelClassGroup →ₜ* S.H} (hc : ∀ g, S.art (c g) = g) {𝔰 : Ideal (S.𝔸 O (n + 1))}
    [𝔰.IsPrime] (seed : S.IsSeedPt 𝔰) : ∃ z, Pa.IsSeedWord (.id _) 𝔰 z ∧ Through c z := by
  let φ := torMap (n + 1) (c.comp S.art)
  have hid : 𝔰.comap (push O (ContinuousMonoidHom.id (S.Tor (n + 1)))) = 𝔰 := by ext; simp
  have : CA.IsCNL (S.𝔸 O (n + 1)) := {}
  obtain ⟨z, h⟩ := H.exists_seedWord hS.polar.1 hS.polar.2 (δ := .id (S.Tor (n + 1))) ⟨.id _, fun _ => rfl⟩ (𝔰 := 𝔰) (by rwa [hid])
  have le : S.eis O (n + 1) ≤ 𝔰 := by simpa [hid] using h.seed.eis_le
  have cg {l : S.LevelClassGroup → S.𝔸 O (n + 1)} (g) : (push O φ ∘ l) g - l g ∈ S.eis O (n + 1) := push_sub_mem hc _
  refine ⟨z.map (push O φ ∘ ·), ⟨⟨?_, ?_, fun i => ?_⟩, h.full, h.par, h.prime, h.seed⟩, ?_⟩
  · exact List.forall_mem_map.2 fun l m => PolarWords.letter_push φ (h.letter l m)
  · refine List.forall_mem_map.2 fun l m e => h.unit l m ?_
    simpa using sub_mem e (le ((PolarWords.letter_push φ (h.letter l m)).integ_congr_mod (Pa.tail (.id (S.Tor (n + 1))) le_rfl 0) (h.letter l m) cg))
  · obtain ⟨_, m', k⟩ := h.polar i
    obtain ⟨l, m, rfl⟩ := List.mem_map.1 m'
    have lp := PolarWords.letter_push φ (h.letter l m)
    refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem m), lp.conv _, fun j hj => ?_⟩
    have e : ∀ g, conv (Pa.tail (.id _) le_rfl (i + 1)) (push O φ ∘ l) g - conv (Pa.tail (.id _) le_rfl (i + 1)) l g ∈
        (S.eis O (n + 1)).map (push O (ContinuousMonoidHom.id (S.Tor (n + 1)))) := fun g =>
      (LetterLinearForms.left lp g).integ_congr_mod _ (LetterLinearForms.left (h.letter l m) g) fun a => by simpa using Ideal.mem_map_of_mem (push O (ContinuousMonoidHom.id (S.Tor (n + 1)))) (cg (l := l) (g * a))
    simpa using add_mem ((lp.conv _).integ_congr_mod (shift ((ContinuousMonoidHom.id _).comp (S.glob i)) j) ((h.letter l m).conv _) e) (k.2 j hj)
  · refine List.forall_mem_map.2 fun l _ g => ⟨push O (torMap (n + 1) S.art) (l g), ?_⟩
    change push O (torMap (n + 1) c) (push O (torMap (n + 1) S.art) (l g)) = push O φ (l g)
    rw [push_push]; rfl

end ArtinAllFields.CyclicPatchedModules.S1
