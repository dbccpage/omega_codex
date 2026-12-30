import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.HeckeFrobeniusValue
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G
open C.Zeta (pl grp)

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K]

theorem exists_frob (v : QPlace) : ∃ φ, IsFrob (grp K) v φ := by
  obtain ⟨m, d, -⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PadicHeckeCharacter.pt K v)
  obtain ⟨n, h⟩ := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem _ _).1 m
  obtain rfl := d.symm.trans (LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq _ _ _ h)
  exact ⟨_, C.Zeta.ArtinReciprocity.isFrob (F := K) h⟩

theorem eq_one_of_mem {S : Set QPlace} {χ : GQ → ℂ_[p]} (h : IsChar K.fixingSubgroup S χ)
    {g : K.fixingSubgroup} (hg : g ∈ galKer K (levelOf K S)) : χ g = 1 := by
  let f : K.fixingSubgroup →* ℂ_[p] :=
    { toFun := fun g => χ g
      map_one' := h.one
      map_mul' := fun a b => h.mul _ a.2 _ b.2 }
  let H : Subgroup K.fixingSubgroup := f.toHomUnits.ker
  have mem : ∀ g : K.fixingSubgroup, g ∈ H ↔ χ g = 1 := fun g => by
    simp only [H, MonoidHom.mem_ker]
    exact ⟨fun e => congrArg Units.val e, fun e => Units.ext e⟩
  have hc : IsClosed (H : Set K.fixingSubgroup) := by
    have e : (H : Set K.fixingSubgroup) = (fun g : K.fixingSubgroup => χ g) ⁻¹' {1} := Set.ext mem
    rw [e]
    exact isClosed_singleton.preimage h.cont.domRestrict
  refine (mem g).1 (Subgroup.topologicalClosure_minimal _ ?_ hc hg)
  refine sup_le (Abelianization.commutator_subset_ker _) (Subgroup.normalClosure_le_normal ?_)
  rintro i ⟨v, hv, hi⟩
  refine (mem i).2 (h.unr v (fun hvS => ?_) _ i.2 hi)
  exact hv (pl K v) ⟨v, hvS, rfl⟩ rfl

theorem frobVal : FrobVal (p := p) := by
  intro ι K _ S _ rec hrec η χ hav hch w hw hpw y hy
  obtain ⟨v, rfl⟩ := C.Zeta.place_surjective_of_field K w
  have hvS : v ∉ S := fun h => hw ⟨v, h, rfl⟩
  have hvp : v.char ≠ p := fun e => hpw (show algebraMap (𝓞 K) AlgebraicIntegers₃ p ∈ v.ideal by
    rw [map_natCast, ← e]; exact v.char_mem)
  obtain ⟨φ, hφ⟩ := exists_frob (K := K) v
  have e := hrec.2.2 _ hw y hy v φ hφ rfl
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (galKer K (levelOf K S)) ⟨φ, hφ.1⟩
  have hp : pull rec χ (ArtinAllFieldsProofs.Z.cls K (levelOf K S) y) = χ φ := by
    rw [pull, e, hn, Subgroup.coe_mul, hch.mul _ hφ.1 _ (n : K.fixingSubgroup).2, eq_one_of_mem hch n.2, mul_one]
  have u : η.Unr (pl K v) := (hav.unr_iff hvp).2 fun i m I => hch.unr v hvS i m I
  let ϖ : (AdelicSymplecticBasics.Fv K (pl K v))ˣ := Units.map (AutomorphicRepresentationsGL.ev (pl K v)).toMonoidHom y
  have hval : Valued.v ϖ.val = WithZero.exp (-1 : ℤ) := hy.1
  have hϖ : ‖ϖ.val‖ = ((LocalCorrespondence.lf (pl K v)).q : ℝ)⁻¹ := by
    rw [SymplecticTransfer.norm_of_val _ hval, zpow_neg_one]; rfl
  have hj : AutomorphicRepresentationsGL.localIdeleEmbedding₂ (pl K v) ϖ = (1, y) := by
    refine Prod.ext rfl (Units.ext (AutomorphicRepresentationsGL.ext_ev fun w' => ?_))
    by_cases h : w' = pl K v
    · subst h; exact AutomorphicRepresentationsGL.ev_update_self _ _ _
    · exact (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (hy.2 w' h).symm
  rw [hp, hav.frob hvp u hφ hϖ, AutomorphicRepresentationsGL.Hecke.loc_apply, hj]

end ArtinAllFieldsLemmas.HeckeFrobeniusValue

theorem ArtinAllFieldsProofs.Z.G.frobValAll_holds : ArtinAllFieldsProofs.Z.G.FrobValAll := by
  unfold ArtinAllFieldsProofs.Z.G.FrobValAll
  intro p _
  exact ArtinAllFieldsLemmas.HeckeFrobeniusValue.frobVal
