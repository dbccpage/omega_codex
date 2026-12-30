import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
namespace ArtinAllFields.EisensteinLadder.FlagBrackets
open ArtinSoluble Gal Iwasawa Fld.Lev Fld.Lev.Ample BaseChange₃ BaseChange₃.UnitsAndCharacters
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {R : Type} [CommRing R] {S : F.Lev}

theorem exists_padic_sum (hS : S.HasSplitArtinAndInjectiveUnits) (deep : S.IsDeep) (ρ : ℤ_[p] →+* R) {N : ℕ} (hN : (p : R) ^ N = 0)
    {μ : F.G → R} (add : ∀ g g', μ (g * g') = μ g + μ g') (lc : IsLocallyConstant μ)
    (unr : ∀ g ∈ inertiaOff F.G S.set, μ g = 0) (tors : ∀ v, Wild v → ∀ g ∈ Gal.Tors v, μ g = 0) :
    ∃ (k : ℕ) (η : Fin k → F.G → ℤ_[p]) (r : Fin k → R), (∀ i, η i ∈ S.homs ℤ_[p]) ∧ ∀ g, μ g = ∑ i, r i * ρ (η i g) := by
  have hμ : μ ∈ S.homs R := by
    let f : F.G →* Multiplicative R := .mk' (fun g => .ofAdd (μ g)) add
    exact ⟨add, fun g h => Subgroup.mem_sInf.1 h f.ker ⟨lc.isOpen_fiber 0, Abelianization.commutator_subset_ker f,
      ⟨N, fun g => Multiplicative.toAdd.injective (a₁ := f _) (a₂ := 1) (by simp [hN])⟩, fun w hw g hg => unr g ⟨w, hw, hg⟩⟩⟩
  obtain ⟨ξ, c, rfl⟩ := exists_additiveCharacter_comp_toCl hμ
  have loc (v : S.primes) (x : v.1.H) (o : IsOfFinOrder x) : ξ (S.art (S.incl v x)) = 0 := by
    obtain w | d := deep _ (S.mem_primes.1 v.2)
    swap; · simp [free_deep d x o, additiveCharacter_one c]
    obtain ⟨g, rfl⟩ := toCl_surjective _ _ x
    rw [← lc_ov_eq_toCl, ← Ov.loc_eq, S.artin_loc (chosenPlaceAbove₃ v.1).mem_lev _ g.2.1]
    exact tors v w _ ⟨g.2.1, by rwa [← cl_coe] at o⟩
  have tor (x) (o : IsOfFinOrder x) : ξ x = 0 := by
    obtain ⟨s, hs⟩ := hS.split
    rw [← hs x, additiveCharacter_eq_sum_incl_proj (comp_mem_additiveCharacters c S.art) (s x)]
    exact Finset.sum_eq_zero fun v _ => loc v _ (((S.proj v).comp s).toMonoidHom.isOfFinOrder o)
  obtain ⟨n, q, s, e, k⟩ := IsFiniteZpModule.exists_torus (p := p) S.LevelClassGroup
  let L : (Fin n → ℤ_[p]) →+ R := .mk' (fun z => ξ (s (.ofAdd z))) (comp_mem_additiveCharacters c s)
  have lin (M : ℤ_[p] →+ R) (a) : M a = M 1 * ρ a := by
    obtain ⟨y, h⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec N a)
    rw [show a = a.appr N • 1 + p ^ N • y by simp [← h]]
    simp only [map_add, map_nsmul]; simp [hN, mul_comm]
  refine ⟨n, fun i g => (q (S.toCl g)).toAdd i, fun i => L (Pi.single i 1),
    fun i => comp_mem_homs (comp_mem_additiveCharacters (show (·.toAdd i) ∈ Ch (Multiplicative (Fin n → ℤ_[p])) ℤ_[p] from fun _ _ => rfl) q), fun g => ?_⟩
  have : L (q (S.toCl g)).toAdd = ξ (S.toCl g) := sub_eq_zero.1 ((additiveCharacter_div c _ _).symm.trans (tor _ (by simp [k, e])))
  rw [← Finset.univ_sum_single (q _).toAdd, map_sum] at this
  exact this.symm.trans (Finset.sum_congr rfl fun i _ => lin (L.comp (AddMonoidHom.single (fun _ => ℤ_[p]) i)) _)

theorem padic_tors {η : F.G → ℤ_[p]} (hη : η ∈ S.homs ℤ_[p]) {v : F.Prime} (hv : v ∈ S.primes) {g : F.G} (hg : g ∈ Gal.Tors v) : η g = 0 := by
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hη
  have fin := hg.2
  rw [cl_of_mem (show ↑g ∈ v.D from ⟨hg.1, g.2⟩)] at fin
  have : IsOfFinOrder (S.toCl g) := by
    have : IsOfFinOrder (S.art (S.incl v _)) := (S.art.comp (S.incl v)).toMonoidHom.isOfFinOrder fin
    obtain ⟨v, rfl⟩ : ∃ w : S.primes, w.1 = v := ⟨⟨v, hv⟩, rfl⟩
    rwa [← lc_ov_eq_toCl, ← Ov.loc_eq, S.artin_loc (chosenPlaceAbove₃ v.1).mem_lev _ hg.1] at this
  simp [hf, (f.isOfFinOrder this).eq_one']

end ArtinAllFields.EisensteinLadder.FlagBrackets
