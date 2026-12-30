import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.EulerProductFactorisation.FrobeniusValue
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.UniformiserDensity
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G
open C.Zeta (pl grp)
variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ Qb) [NumberField K] (S : Set QPlace)

def read (rec : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) ≃* (K.fixingSubgroup ⧸ galKer K (levelOf K S)))
    (χ : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) →* ℂ_[p]ˣ) (g : GQ) : ℂ_[p] :=
  if h : g ∈ K.fixingSubgroup then (χ (rec.symm (QuotientGroup.mk ⟨g, h⟩)) : ℂ_[p]) else 0

theorem continuousOn_read (rec : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) ≃* (K.fixingSubgroup ⧸ galKer K (levelOf K S)))
    (hc : Continuous rec.symm) (χ : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) →* ℂ_[p]ˣ) (hχ : ArtinAllFieldsProofs.Z.Cont χ) :
    ContinuousOn (read K S rec χ) (K.fixingSubgroup : Set GQ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((hχ.comp hc).comp QuotientGroup.continuous_mk).congr fun g => ?_
  simp only [Set.domRestrict_apply, read]
  rw [dif_pos (show (g : GQ) ∈ K.fixingSubgroup from g.2)]
  rfl

theorem not_mem_levelOf {v : QPlace} (hv : v.char ∉ QPlace.char '' S) : pl K v ∉ levelOf K S := by
  rintro ⟨v', hS, e⟩
  refine hv ⟨v', hS, ?_⟩
  have h : ((v.char : ℕ) : 𝓞 K) ∈ (pl K v).asIdeal := by
    show _ ∈ v.ideal.under (𝓞 K)
    rw [Ideal.mem_comap, map_natCast]
    exact v.char_mem
  rw [← e, Ideal.mem_comap, map_natCast, QPlace.natCast_mem_iff] at h
  exact (Nat.prime_dvd_prime_iff_eq v'.char_prime v.char_prime).1 h

theorem natCast_not_mem {v : QPlace} (hv : v.char ≠ p) : (p : 𝓞 K) ∉ (pl K v).asIdeal := by
  intro h
  change _ ∈ v.ideal.under (𝓞 K) at h
  rw [Ideal.mem_comap, map_natCast, QPlace.natCast_mem_iff] at h
  exact hv ((Nat.prime_dvd_prime_iff_eq v.char_prime (Fact.out : p.Prime)).1 h)

theorem main : DenseRec (p := p) := by
  intro K _ S hS rec hrec χ₁ χ₂ h₁ h₂ h
  have key : ∀ g ∈ grp K, read K S rec χ₁ g = read K S rec χ₂ g := by
    refine ArtinSoluble.Z.PadicHeckeCharacter.eq_of_frob (continuousOn_read K S rec hrec.2.1 χ₁ h₁)
      (continuousOn_read K S rec hrec.2.1 χ₂ h₂) ?_
    obtain ⟨N, hN⟩ := hS.finite.bddAbove
    refine ((eventually_gt_atTop (max N p)).comap QPlace.char).mono fun v hv φ f => ?_
    have hw : pl K v ∉ levelOf K S :=
      not_mem_levelOf K S fun m => absurd (hN m) (by omega)
    have hp : (p : 𝓞 K) ∉ (pl K v).asIdeal := natCast_not_mem K (by omega)
    obtain ⟨y, hy⟩ := ArtinAllFieldsLemmas.UniformiserIdeleClass.exists_isUnif (pl K v)
    have e := hrec.2.2 _ hw y hy v φ f rfl
    have hm : φ ∈ K.fixingSubgroup := f.1
    unfold read
    rw [dif_pos hm, dif_pos hm, ← e, MulEquiv.symm_apply_apply]
    exact congrArg _ (h _ hw hp y hy)
  refine MonoidHom.ext fun x => Units.ext ?_
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (rec x)
  have k := key g.1 g.2
  unfold read at k
  rw [dif_pos g.2, dif_pos g.2] at k
  have hg' : rec.symm (QuotientGroup.mk (⟨g.1, g.2⟩ : K.fixingSubgroup)) = x :=
    (congrArg rec.symm hg).trans (rec.symm_apply_apply x)
  rwa [hg'] at k

end ArtinAllFieldsLemmas.UniformiserDensity

theorem ArtinAllFieldsProofs.Z.G.denseRecAll_holds : ArtinAllFieldsProofs.Z.G.DenseRecAll := by
  unfold ArtinAllFieldsProofs.Z.G.DenseRecAll
  exact fun p _ => ArtinAllFieldsLemmas.UniformiserDensity.main
