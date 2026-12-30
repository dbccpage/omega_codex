import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Character
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.WildDeterminant.DeepLevel
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.WildDeterminant.LocalDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.WildDeterminant.LocalDescent
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.WildDeterminant.ClassGroupExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantWildPart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem assemble {D : Setting p} {A : D.Cls} {S : D.K.Lev} (hSA : D.IsLevel A.set S) (hl : S.L1) (L : Dom E)
    (c : Cmp D.K n L) (hc : ∀ v, IsLift (c v)) (hd : DetTrivialOnTorsion c) :
    ∃ χ₀ : D.K.G → L, (∀ g h, χ₀ (g * h) = χ₀ g * χ₀ h) ∧ IsCont L χ₀ ∧ (∀ g ∈ inertiaOff D.K.G S.set, χ₀ g = 1) ∧
      ∀ (v : WildPrime D.K) (g : Dec v.1), χ₀ ↑g = (c v g).det := by
  have hp : (p : L) ∈ maximalIdeal L := (mem_maximalIdeal _).2 (L.p_nonunit)
  have hD : S.IsDeep := isDeep hSA
  have loc : ∀ v : WildPrime D.K, ∃ ψ' : v.1.H →* L, (∀ h, ψ' h - 1 ∈ maximalIdeal L) ∧ (∀ h, IsOfFinOrder h → ψ' h = 1) ∧
      ∀ g : Dec v.1, ψ' (cl v.1.D Set.univ ((g : D.K.G) : 𝔾 p)) = (c v g).det := fun v => by
    obtain ⟨m, e, k⟩ := det_loc c hc v
    exact desc_loc hp v.1 (fun g => (c v g).det) m e k fun g t => hd v g t
  choose ψ hψm hψt hψg using loc
  obtain ⟨χ, hχm, hχ⟩ := ext_cl hl hD L ψ hψm hψt
  refine ⟨fun g => χ (S.toCl g), fun g h => by simp only [map_mul], ?_, fun g ⟨w, x, y⟩ => ?_, fun v g => ?_⟩
  · exact (isCont_char_iff (χ := (χ.comp S.toCl.toMonoidHom).toHomUnits)).2 fun k => by
      filter_upwards [((IsFiniteZpModule.isOpen_range_pow (p := p) S.LevelClassGroup k).preimage S.toCl.continuous).mem_nhds (x := 1) ⟨1, by simp⟩]
        with g ⟨c', (e : c' ^ _ = S.toCl g)⟩
      change χ (S.toCl g) - 1 ∈ _
      rw [← e, map_pow]
      exact MC.FlagPathCongruence.pow_near hp (hχm c') k
  · exact (congrArg χ (show S.toCl g = 1 from (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_sInf.2 fun U h => h.2.2.2 w x y))).trans χ.map_one
  · have hw : v.1.place ∈ S := S.mem_primes.1 (Wild.mem v.2 S)
    show χ (S.toCl (g : D.K.G)) = _
    rw [← S.artin_loc hw (g : D.K.G) g.2, S.loc_place, hχ v, hψg v g]

end ArtinAllFieldsProofs.DeterminantWildPart
