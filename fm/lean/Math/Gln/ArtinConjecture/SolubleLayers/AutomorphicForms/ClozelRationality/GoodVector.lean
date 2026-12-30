import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.UnramifiedComponents
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
namespace ArtinSoluble.X.GoodVectorOfForm
open Filter Polynomial Matrix ArtinSoluble.Z.Form.FC

theorem GoodVec.unr_of_iso {x : LocalCorrespondence.LF} {n} {U V : LocalCorrespondence.WD x n} (h : V.Iso U) (u : V.Unr) : U.Unr := by
  obtain ⟨X, hN, hρ⟩ := h
  have a : U.N = 0 := by simpa [u.1, u.2] using hN
  have b : U.inv = ⊤ := top_unique fun y _ => mem_inv.2 fun w d => by
    obtain ⟨z, rfl⟩ := mulVec_surjective_iff_isUnit.2 X.isUnit y
    rw [mulVec_mulVec, hρ, ← mulVec_mulVec, mem_inv.1 (by simp [u.1, u.2]) w d]
  constructor <;> assumption

theorem GoodVec.det_roots {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) : (1 - c • M).det = (M.charpoly.roots.map (1 - c * ·)).prod := by
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  have s := IsAlgClosed.splits M.charpoly
  have e a : 1 - c * a = c * (c⁻¹ - a) := by field_simp
  simp only [e, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  rw [← s.eval_eq_prod_roots_of_monic M.charpoly_monic, eval_charpoly, ← s.natDegree_eq_card_roots, charpoly_natDegree_eq_dim, ← det_smul,
    scalar_apply, ← smul_one_eq_diagonal, smul_sub, smul_inv_smul₀ c0]

theorem FormVec_holds : ArtinGalois.GLnCohomologyOccurrence.FormVec := fun π _ => by
  obtain ⟨P, h⟩ := π.exists_isCusp
  obtain ⟨⟨m, pos, φ, c⟩, rfl : m = π.f.n, s, i⟩ := RamanujanSelberg.up π.K ⟨⟨_, P⟩, π.odd.pos, h.unitary⟩
  have loc v := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ _ P v (link π.odd.pos π.f.cusp h.sat)).1
  have inf σ : RamanujanSelberg.HasInfinitesimalCharacter σ φ ((π.weights σ).val.map fun k : ℤ => (k : ℂ) - π.x) := h.inf σ ▸ i σ
  have same v a (e : RamanujanSelberg.Sat v π.f.φ a) : RamanujanSelberg.Sat v φ a := (loc v a e).2 ▸ s v (loc v a e).1
  refine ⟨⟨_, pos, φ, c⟩, rfl, .of_forall same, π.sph.mono fun v => .imp (same v),
    fun σ => ⟨_, inf σ, (π.weights σ).nodup.map (sub_left_injective.comp Int.cast_injective), fun z hz => ?_⟩, inf, fun v ⟨V, par, u⟩ => ?_⟩
  · obtain ⟨k, -, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨j, e⟩ := π.odd
    exact ⟨k - j, by simp [e]⟩
  · obtain ⟨a, ε, r, L⟩ := llc.2.2.1
    obtain ⟨σ, iso, e⟩ := h.par L (π.pl v)
    exact ⟨_, s _ ((ArtinGaloisProofs.StrongMultiplicityOneSatake₂.rec_unr L σ P iso).1.1 (GoodVec.unr_of_iso (iso_symm ((e V).1 par)) u))⟩

theorem UnrSat_holds : ArtinGalois.GLnCohomologyOccurrence.UnrSat := by
  rintro π ⟨m, pos, φ, c⟩ v a - (rfl : m = _) same sat
  obtain ⟨P, h⟩ := π.exists_isCusp
  obtain ⟨sph, rfl⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds _ _ φ P _ (link pos c ((h.sat.and same).mono fun _ e => e.2 _ e.1))).1 a sat
  obtain ⟨a, ε, r, L⟩ := llc.2.2.1
  obtain ⟨σ, iso, e⟩ := h.par L (π.pl v)
  obtain ⟨u, roots⟩ := ArtinGaloisProofs.StrongMultiplicityOneSatake₂.rec_unr L σ P iso
  generalize r _ _ σ = V at e u roots
  have par := (e V).2 (iso_refl V)
  replace u := u.2 sph
  obtain ⟨Φ, hΦ⟩ := exists_frob (LocalCorrespondence.lf (π.pl v))
  have top (c : ℂ) : LinearMap.det (1 - c • frob V Φ) = (1 - c • V.ρ Φ).det := by
    rw [← LinearMap.det_toLin', ← LinearMap.det_conj _ (LinearEquiv.ofTop V.inertiaInvariantsKerMonodromy (by simp [LocalCorrespondence.WD.inertiaInvariantsKerMonodromy, u.1, u.2])), _root_.map_sub, _root_.map_smul,
      toLin'_one]
    rfl
  refine ⟨⟨V, par, u⟩, Polynomial.funext fun t => ?_⟩
  rw [par.eval_euler hΦ, top, GoodVec.det_roots, roots sph Φ hΦ, Z.ofRoots, eval_multiset_prod, Z.PartialLFunctionIdentity.q_eq π, RamanujanSelberg.q, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  simp only [Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun _ _ => by simp; ring)

end ArtinSoluble.X.GoodVectorOfForm
