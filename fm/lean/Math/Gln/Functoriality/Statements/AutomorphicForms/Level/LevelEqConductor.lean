import Gln.Functoriality.Statements.AutomorphicForms.Level.Defs
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Genericity
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.CuspidalComponents
import Gln.Functoriality.SmallRank.PadicGroups.GenericRepresentations.ShalikaGenericity
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace WeilDeligneDictionary.LevelEqConductor
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
theorem gen_loc (hn : 0 < n) (p : AutomorphicRepresentationsGL.Cusp F (Fin n)) (v : RamanujanSelberg.Pl F) (σ : Irr (lf v) n)
    (h : AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp (p.loc v)) : σ.Generic := by
  have g := LocalHarmonicAnalysis.Ms.loc_gen hn (LocalHarmonicAnalysis.locAll.1 F n p v).1
  exact (LocalCorrespondence.LocalGenericityComparison.gen σ (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v)).2 (AutomorphicRepresentationsGL.Red.gen_iso h g)
theorem mem_fixed {x : LF} (σ : Irr x n) (l : ℕ) (y : σ.V) :
    y ∈ fixed σ l ↔ ∀ k ∈ MirabolicCongruenceSubgroup x n l, σ.π k y = y := by
  simp [fixed, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
theorem fixed_ne {x : LF} (σ : Irr x n) (l : ℕ) : fixed σ l ≠ ⊥ ↔ ∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ MirabolicCongruenceSubgroup x n l, σ.π k y = y := by
  constructor
  · intro h
    obtain ⟨y, hy, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    exact ⟨y, h0, (mem_fixed σ l y).1 hy⟩
  · rintro ⟨y, h0, hy⟩ e
    have : y ∈ fixed σ l := (mem_fixed σ l y).2 hy
    rw [e] at this
    exact h0 (by simpa using this)
theorem fix_gen {H : Type} [Group H] (ρ ρ' : AutomorphicComparison.Rp H) (h : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ') (S : Set H) :
    (∃ y : ρ.Y, y ≠ 0 ∧ ∀ k ∈ S, ρ.π k y = y) ↔ ∃ y : ρ'.Y, y ≠ 0 ∧ ∀ k ∈ S, ρ'.π k y = y := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨y, h0, hy⟩
    refine ⟨e y, e.map_ne_zero_iff.2 h0, fun k hk => ?_⟩
    rw [← he k y, hy k hk]
  · rintro ⟨y, h0, hy⟩
    refine ⟨e.symm y, e.symm.map_ne_zero_iff.2 h0, fun k hk => ?_⟩
    apply e.injective
    rw [he k, LinearEquiv.apply_symm_apply, hy k hk]
theorem fix_to (p : AutomorphicRepresentationsGL.Cusp F (Fin n)) (v : RamanujanSelberg.Pl F) (σ : Irr (lf v) n) (h : AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp (p.loc v))
    (S : Set (AutomorphicComparison.GLv (Fin n) v)) : (∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ S, σ.π k y = y) ↔
      ∃ y : (p.loc v).Y, y ≠ 0 ∧ ∀ k ∈ S, (p.loc v).π k y = y :=
  fix_gen σ.rp (p.loc v) h S
end WeilDeligneDictionary.LevelEqConductor
namespace WeilDeligneDictionary
open WeilDeligneDictionary.LevelEqConductor
theorem levels : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → IsoCond → MirabolicCongruenceSubgroupIsOpen → LocalGlobalFixedVectors → Conductors → Levels := by
  rintro - hI hK hF ⟨-, hL, hC⟩ a ε rec hl F _ _ n π φ hc hr
  obtain ⟨hCo, hNV⟩ := hC a ε rec hl
  have hn : 0 < n := hc.1
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison F n
  obtain ⟨p, hp⟩ := AutomorphicRepComparison.dnR F n e he π hc
  obtain ⟨-, hV, -, -, hLc, -, -⟩ := AutomorphicRepComparison.ofR F n e he hn π p hp
  have hje : ∀ v k, e (RamanujanSelberg.finitePlaceEmbedding v k) = AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k := (RamanujanSelberg.isoB F n e he).2.1
  have iso : ∀ v (σ : Irr (lf v) n), π.Loc v σ.π → AutomorphicRepresentationsGL.IsIsomorphicRep σ.rp (p.loc v) :=
    fun v σ h => (hLc v σ.rp (GenericRepresentationComparison.good σ)).1 h
  have gen : ∀ v (σ : Irr (lf v) n), π.Loc v σ.π → σ.Generic :=
    fun v σ h => gen_loc hn p v σ (iso v σ h)
  refine ⟨gen, ?_⟩
  choose σ hσL hσI using hr
  have cnd : ∀ v, ∃ f, IsCond (rec _ _ (σ v)) f := fun v => by
    obtain ⟨ψ, p1, p2⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds (lf v)).1
    obtain ⟨D, -⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds (lf v)).2 ψ p1 p2
    obtain ⟨Φ, hΦ⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi (lf v)
    obtain ⟨d, hd⟩ := hL (lf v) D
    obtain ⟨f, c, hf, -, -⟩ := hCo (lf v) D n (rec _ _ (σ v)) Φ d hΦ hd
    exact ⟨f, hf⟩
  choose f hf using cnd
  have hNw := fun v => hNV (lf v) n (σ v) (f v) hn (gen v _ (hσL v)) (hf v)
  have le : ∀ v l, (∃ y : (p.loc v).Y, y ≠ 0 ∧ ∀ k ∈ MirabolicCongruenceSubgroup (lf v) n l, (p.loc v).π k y = y) → f v ≤ l := by
    intro v l h
    by_contra c
    exact (fixed_ne (σ v) l).2 ((fix_to p v (σ v) (iso v _ (hσL v)) _).2 h) ((hNw v).2 l (not_le.1 c))
  choose U hU1 hU2 hU3 hU4 using fun (v : RamanujanSelberg.Pl F) l => hK (lf v) n l
  have fin : (Function.support f).Finite := by
    have hs := (LocalHarmonicAnalysis.flathAll F n p).unr
    rw [Filter.eventually_cofinite] at hs
    refine hs.subset fun v hv c => hv ?_
    obtain ⟨y, h0, hy⟩ := c _ (LocalHarmonicAnalysis.locAll.1 F n p v).1
    refine Nat.le_zero.1 (le v 0 ⟨y, h0, fun k hk => hy k ?_⟩)
    have : k ∈ (U v 0 : Set _) := (hU1 v 0).symm ▸ hk
    rw [hU4 v 0 rfl] at this
    exact this
  refine ⟨f, fun v => hI _ _ _ _ _ (hσI v) (hf v), fin, ?_, ?_⟩
  · have ex : ∀ v, ∃ y : (p.loc v).Y, y ≠ 0 ∧ ∀ k ∈ U v (f v), (p.loc v).π k y = y := fun v => by
      have ne : fixed (σ v) (f v) ≠ ⊥ := fun h => by
        have := (hNw v).1
        rw [h] at this
        simp at this
      obtain ⟨y, h0, hy⟩ := (fix_to p v (σ v) (iso v _ (hσL v)) _).1 ((fixed_ne _ _).1 ne)
      exact ⟨y, h0, fun k hk => hy k ((hU1 v (f v)) ▸ hk)⟩
    obtain ⟨ψ, hψ, h0, hfx⟩ := (hF F n p (fun v => U v (f v)) fun v => ⟨hU2 v _, hU3 v _⟩).1 ex
    have hm : (fun g => ψ (e g)) ∈ (π.V : Set (AutomorphicRepresentation.AdelicFunction F n)) := by
      rw [hV]
      exact ⟨ψ, hψ, rfl⟩
    refine ⟨_, hm, fun z => h0 (funext fun g => ?_), fun v k hk => funext fun g => ?_⟩
    · have := congrFun z (e.symm g)
      simpa using this
    · have := congrFun (hfx v k (by rw [← SetLike.mem_coe, hU1]; exact hk)) (e g)
      simpa [AutomorphicRepresentation.rt, SymplecticTransfer.rt, hje] using this
  · intro y hy y0 v l hfx
    have hy' : y ∈ (π.V : Set (AutomorphicRepresentation.AdelicFunction F n)) := hy
    rw [hV] at hy'
    obtain ⟨ψ, hψ, rfl⟩ := hy'
    have h0 : ψ ≠ 0 := by
      rintro rfl
      exact y0 rfl
    refine le v l ?_
    have hz : ∀ k ∈ U v l, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v k) ψ = ψ := fun k hk => funext fun g => by
      have := congrFun (hfx k (by rw [← hU1 v l]; exact hk)) (e.symm g)
      simpa [AutomorphicRepresentation.rt, SymplecticTransfer.rt, hje] using this
    have hq := (hF F n p (fun v => U v l) fun v => ⟨hU2 v _, hU3 v _⟩).2 ψ hψ h0 v hz
    obtain ⟨w, w0, hw⟩ := hq
    exact ⟨w, w0, fun k hk => hw k (by rw [← SetLike.mem_coe, hU1]; exact hk)⟩
end WeilDeligneDictionary
