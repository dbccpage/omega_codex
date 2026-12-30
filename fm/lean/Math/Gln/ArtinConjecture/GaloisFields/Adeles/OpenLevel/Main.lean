import Gln.ArtinConjecture.GaloisFields.Adeles.OpenLevel.IntegralMatrices
set_option autoImplicit false
open NumberField IsDedekindDomain ArtinGalois.AutomorphicAnalyticInputs
noncomputable section
namespace ArtinGaloisProofs.LevelSubgroupOpen₂

theorem cpt_entry (k : Type) [Field k] [NumberField k] (r : ℕ) (v : RamanujanSelberg.Pl k) (u : RamanujanSelberg.G k r) (i j : Fin r) :
    (((cpt v u : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j
      = ((((u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) - 1) i j).2 v) := by
  by_cases h : i = j
  · subst h; simp [cpt]; rfl
  · simp [cpt, h]; rfl

theorem nat_le_one (k : Type) [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) (L : ℕ) :
    Valued.v ((L : ℕ) : v.adicCompletion k) ≤ 1 :=
  natCast_mem (v.adicCompletionIntegers k) L

theorem entry_int (k : Type) [Field k] [NumberField k] (v : RamanujanSelberg.Pl k) (r L : ℕ)
    (g : Matrix (Fin r) (Fin r) (v.adicCompletion k))
    (hg : ∀ i j, Valued.v ((g - 1) i j) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)) :
    ∀ i j, g i j ∈ v.adicCompletionIntegers k := by
  intro i j
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  have e : g i j = (g - 1) i j + (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j := by
    rw [Matrix.sub_apply]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ((hg i j).trans (nat_le_one k v L)) ?_)
  rw [Matrix.one_apply]
  split_ifs <;> simp

def W (k : Type) [Field k] [NumberField k] (L : ℕ) : Set (FiniteAdeleRing (𝓞 k) k) :=
  {a | ∀ v, Valued.v (a v) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)}

def U (k : Type) [Field k] [NumberField k] (r L : ℕ) : Set (RamanujanSelberg.G k r) :=
  {u | ∀ i j, (((u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) - 1) i j).2 ∈ W k L ∧
    ((((u⁻¹ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) - 1) i j).2 ∈ W k L}

theorem isOpen_U (k : Type) [Field k] [NumberField k] (r L : ℕ) (hL : 0 < L) : IsOpen (U k r L) := by
  have hW : IsOpen (W k L) := isOpen_fin k L hL
  have c1 : Continuous (fun u : RamanujanSelberg.G k r => (u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) := Units.continuous_val
  have c2 : Continuous (fun u : RamanujanSelberg.G k r => ((u⁻¹ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k))) :=
    Units.continuous_coe_inv
  have e : U k r L = ⋂ i, ⋂ j, ((fun u : RamanujanSelberg.G k r => (((u : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) - 1) i j).2) ⁻¹' W k L ∩
      (fun u : RamanujanSelberg.G k r => ((((u⁻¹ : RamanujanSelberg.G k r) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) - 1) i j).2) ⁻¹' W k L) := by
    ext u; simp [U]
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
  · exact hW.preimage (continuous_snd.comp ((c1.sub continuous_const).matrix_elem i j))
  · exact hW.preimage (continuous_snd.comp ((c2.sub continuous_const).matrix_elem i j))

end ArtinGaloisProofs.LevelSubgroupOpen₂

theorem ArtinGalois.AutomorphicHeckeAnalysis.LevelSubgroupOpen.levelNeighbourhoodOpen_holds : ArtinGalois.AutomorphicHeckeAnalysis.LevelSubgroupOpen.LevelNeighbourhoodOpen := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.LevelSubgroupOpen.LevelNeighbourhoodOpen
  intro k _ _ r L hL
  refine ⟨ArtinGaloisProofs.LevelSubgroupOpen₂.U k r L, ArtinGaloisProofs.LevelSubgroupOpen₂.isOpen_U k r L hL, ?_, ?_⟩
  · intro i j
    refine ⟨fun v => ?_, fun v => ?_⟩ <;>
    · simp only [inv_one, Units.val_one, sub_self, Matrix.zero_apply]
      show Valued.v (0 : v.adicCompletion k) ≤ _
      simp
  · intro u hu v
    have h1 : ∀ i j, Valued.v ((((cpt v u : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j)
        ≤ Valued.v ((L : ℕ) : v.adicCompletion k) := by
      intro i j
      rw [ArtinGaloisProofs.LevelSubgroupOpen₂.cpt_entry]
      exact (hu i j).1 v
    have h2 : ∀ i j, Valued.v ((((cpt v u⁻¹ : GL (Fin r) (v.adicCompletion k)) : Matrix (Fin r) (Fin r) (v.adicCompletion k)) - 1) i j)
        ≤ Valued.v ((L : ℕ) : v.adicCompletion k) := by
      intro i j
      rw [ArtinGaloisProofs.LevelSubgroupOpen₂.cpt_entry]
      exact (hu i j).2 v
    refine ⟨ArtinGaloisProofs.LevelSubgroupOpen₂.mem_integralGL_of_entries_mem₂ k v r _ (ArtinGaloisProofs.LevelSubgroupOpen₂.entry_int k v r L _ h1) ?_, h1⟩
    rw [← map_inv]
    exact ArtinGaloisProofs.LevelSubgroupOpen₂.entry_int k v r L _ h2
