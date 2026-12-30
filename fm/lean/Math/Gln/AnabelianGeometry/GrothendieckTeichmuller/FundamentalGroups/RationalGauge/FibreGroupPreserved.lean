import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge

private theorem forgetKernel_key {m : ProfiniteInt₃} {B : Fam} (hs : Sys m B) {I : Type} [Finite I]
    (A : M (Option I)) {g : G (M (Option I))} (hg : g ∈ P A A) :
    profinitePathMap (fg Function.Embedding.some) (B (Option I) g) = 1 ↔
      profinitePathMap (fg Function.Embedding.some) g = 1 := by
  obtain ⟨c0, -, hc0⟩ := hs.forgetAux (Option I) I Function.Embedding.some A
  rw [hc0 g (mem_Pi.2 hg)]
  have hb := hs.bij I (fg Function.Embedding.some A) (fg Function.Embedding.some A)
  have hm : profinitePathMap (fg Function.Embedding.some) g ∈
      P (fg Function.Embedding.some A) (fg Function.Embedding.some A) := P.map _ hg
  constructor
  · intro h
    have h1 : B I (profinitePathMap (fg Function.Embedding.some) g) = B I 1 := by
      rw [map_one]
      have h2 := congrArg (fun z => c0⁻¹ * z * c0) h
      simpa [mul_assoc] using h2
    exact hb.injOn hm (P.one _) h1
  · intro h
    rw [h, map_one, mul_one, mul_inv_cancel]

theorem rationalGaugeClauseOne_holds : rationalGaugeClauseOne := by
  intro hb _ m B hs I _ _ a x c hc
  have hcP : c ∈ P (inc a x) (inc a x) := mem_Pi.1 hc
  have hN : ∀ g, g ∈ profinitePathMap (inc a) '' (ProfiniteFundamentalGroup x : Set (G (PuncturedLine a))) ↔
      (g ∈ P (inc a x) (inc a x) ∧ profinitePathMap (fg Function.Embedding.some) g = 1) := by
    intro g
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hb.ex I a x x).mapsTo (mem_Pi.1 hp)
    · intro hg
      obtain ⟨p, hp, rfl⟩ := (hb.ex I a x x).surjOn hg
      exact ⟨p, mem_Pi.2 hp, rfl⟩
  have hB := hs.bij (Option I) (inc a x) (inc a x)
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨hgP, hg1⟩ := (hN g).1 hg
    refine (hN _).2 ⟨?_, ?_⟩
    · exact P.mul (P.mul hcP (hB.mapsTo hgP)) (P.inv hcP)
    · simp only [tr, map_mul, map_inv, (forgetKernel_key hs _ hgP).2 hg1, mul_one, mul_inv_cancel]
  · intro g1 h1 g2 h2 he
    have he' : B (Option I) g1 = B (Option I) g2 := by
      simpa [tr] using he
    exact hB.injOn ((hN g1).1 h1).1 ((hN g2).1 h2).1 he'
  · intro n hn
    obtain ⟨hnP, hn1⟩ := (hN n).1 hn
    have hn'P : c⁻¹ * n * c ∈ P (inc a x) (inc a x) := P.mul (P.mul (P.inv hcP) hnP) hcP
    obtain ⟨g, hgP, hgB⟩ := hB.surjOn hn'P
    have hg1 : profinitePathMap (fg Function.Embedding.some) g = 1 := by
      refine (forgetKernel_key hs _ hgP).1 ?_
      rw [hgB]
      simp only [map_mul, map_inv, hn1, mul_one, inv_mul_cancel]
    refine ⟨g, (hN g).2 ⟨hgP, hg1⟩, ?_⟩
    simp only [tr, hgB]
    group

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
