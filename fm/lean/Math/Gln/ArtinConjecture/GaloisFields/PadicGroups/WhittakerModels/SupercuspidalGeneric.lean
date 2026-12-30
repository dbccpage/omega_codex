import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.GenericityKirillov
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalGeneric

abbrev toSmoothRepresentation {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : AutomorphicComparison.Rp (LocalHarmonicAnalysis.MirabolicRankinSelberg.GG n (F := x.F) x.v) := ⟨σ.V, σ.π⟩

theorem irred {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Irred (toSmoothRepresentation σ).π := by
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    refine (bot_ne_top : (⊥ : Subrepresentation σ.π) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective ?_)
    ext v
    rw [Subsingleton.elim v 0]
    exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
  · let S : Subrepresentation σ.π := ⟨W, fun g _ hv => hW g _ hv⟩
    rcases h.eq_bot_or_eq_top S with e | e
    · exact Or.inl (congrArg Subrepresentation.toSubmodule e)
    · exact Or.inr (congrArg Subrepresentation.toSubmodule e)

theorem supercuspidal_toRepresentation {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (h : σ.SC) : AutomorphicRepresentationsGL.SCusp (toSmoothRepresentation σ) := by
  intro c ⟨b, hb⟩ y
  have hi := h (c.val + 1) (by omega) (by have := b.2; have : c.val < b.val := hb; omega)
  have hy : y ∈ (⊤ : Submodule ℂ σ.V) := Submodule.mem_top
  rw [← hi] at hy
  refine Submodule.span_mono ?_ hy
  rintro _ ⟨u, a, rfl⟩
  refine ⟨RamanujanSelberg.uni u, Subgroup.subset_closure ?_, a, rfl⟩
  intro p q hpq
  simp [RamanujanSelberg.uni, RamanujanSelberg.blk]
  intro hp hq
  simp [hp, not_le.2 hq] at hpq

theorem gen {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (hn : 1 ≤ n) (hsc : σ.SC) : σ.Generic := by
  intro ψ hc h1
  obtain ⟨W, ⟨Λ, hΛ, y, rfl⟩, hW⟩ :=
    LocalHarmonicAnalysis.Ja.sc_gen (v := x.v) hc h1 (σ := toSmoothRepresentation σ) ⟨hn, ⟨σ.smooth, irred σ⟩, supercuspidal_toRepresentation σ hsc⟩
  refine ⟨_, ⟨Λ, y, fun u hu hd b => ?_, rfl⟩, hW⟩
  have hT : SymplecticTransfer.UniT u := by
    intro i j hij
    rcases eq_or_lt_of_le hij with e | e
    · subst e; simp [hd]
    · rw [hu e, Matrix.one_apply_ne (ne_of_gt e)]
  rw [show (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0) = SymplecticTransfer.supA u.val from by
    rw [SymplecticTransfer.superdiagonalSum_fin]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [eq_comm]]
  exact hΛ u hT b

end ArtinGaloisProofs.SupercuspidalGeneric

theorem ArtinGalois.EllipticWhittakerLocal.sCGenSt_holds : ArtinGalois.EllipticWhittakerLocal.GelfandKazhdanSupercuspidalGeneric := by
  unfold ArtinGalois.EllipticWhittakerLocal.GelfandKazhdanSupercuspidalGeneric
  intro x n σ hn hsc
  exact ArtinGaloisProofs.SupercuspidalGeneric.gen σ hn hsc
