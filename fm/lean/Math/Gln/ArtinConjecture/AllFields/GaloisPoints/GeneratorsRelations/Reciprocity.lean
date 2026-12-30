import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
noncomputable section
namespace ArtinAllFields.Gal.Pres
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {M : Type} [CommMonoid M]

theorem recip (hF : F.F1) (hS : S.L1) (hd : S.IsDeep) (χ : F.G →* M) (lc : IsLocallyConstant χ) {a : ℕ} (ha : ∀ g, χ g ^ p ^ a = 1)
    (unr : ∀ g ∈ inertiaOff F.G S.set, χ g = 1) {u : F.Prime} (hu : Wild u) (h : ∀ v, Wild v → v ≠ u → ∀ g ∈ Tors v, χ g = 1) :
    ∀ g ∈ Tors u, χ g = 1 := by
  obtain ⟨s, sU, so, -, -, -, gen⟩ := BaseChange₃.exists_root (S := S)
    ⟨⟨E.v, ⟨1, one_mem _, one_smul ..⟩, hF _ E.v_mem⟩, ⟨E.star.v, E.star_P ▸ ⟨1, one_mem _, one_smul ..⟩, hF _ E.star.v_mem⟩, hS⟩
  have fin : IsOfFinOrder s := orderOf_pos_iff.1 (so ▸ pow_pos (Fact.out : p.Prime).pos _)
  have has : S.Has χ.toHomUnits := fun g hg => Subgroup.mem_sInf.1 hg χ.toHomUnits.ker
    ⟨(IsLocallyConstant.desc χ.toHomUnits Units.val lc Units.val_injective).isOpen_fiber 1, Abelianization.commutator_subset_ker _,
      ⟨a, fun g => Units.ext ((map_pow χ _ _).trans (ha g))⟩, fun w n g i => Units.ext (unr g ⟨w, n, i⟩)⟩
  obtain ⟨θ, θs, hθ⟩ : ∃ θ : S.H →* M, θ s = 1 ∧ ∀ v ∈ S.primes, ∀ g ∈ Dec v, θ (S.incl v (cl v.D .univ g)) = χ g := by
    refine ⟨(Units.coeHom M).comp ((S.desc χ.toHomUnits).comp S.art.toMonoidHom), by simp [S.mem_U.1 sU], fun v hv g hg => ?_⟩
    show (S.desc χ.toHomUnits (S.art _)).1 = _
    rw [← S.loc_place, S.artin_loc (S.mem_primes.1 hv) g hg, S.desc_toCl has]; rfl
  rw [← S.prod_incl_proj s, map_prod, Fintype.prod_eq_single (⟨u, hu.mem S⟩ : S.primes)] at θs
  · intro g hg
    obtain ⟨k, e⟩ := ((S.proj ⟨u, hu.mem S⟩).toMonoidHom.isOfFinOrder fin).mem_powers_iff_mem_zpowers.2 ((gen ⟨u, hu.mem S⟩ (hF _ hu)).le hg.2)
    rw [← hθ u (hu.mem S) g hg.1, ← e, map_pow, map_pow]
    exact (congrArg (· ^ k) θs).trans (one_pow _)
  intro v ne
  obtain ⟨g, hg, e⟩ : ∃ g ∈ Dec v.1, cl v.1.D .univ g = S.proj v s :=
    let ⟨x, e⟩ := toCl_surjective _ _ (S.proj v s); ⟨⟨x, x.2.2⟩, x.2.1, (cl_coe x).trans e⟩
  have t : g ∈ Tors v.1 := ⟨hg, e ▸ (S.proj v).toMonoidHom.isOfFinOrder fin⟩
  rw [← e, hθ v v.2 g hg]
  obtain w | d := hd _ (S.mem_primes.1 v.2)
  · exact h v w (fun e => ne (Subtype.ext e)) g t
  obtain ⟨B, B1, -⟩ := exists_deepBasis (v := v.1) d
  exact B.kills (χ.comp (Dec v.1).subtype) (lc.comp_continuous continuous_subtype_val) (fun g => ha g) (by rw [B1, map_one])
    (fun _ _ => .all _ _) (g := ⟨g, hg⟩) fun i => hom_tors _ t

end ArtinAllFields.Gal.Pres
