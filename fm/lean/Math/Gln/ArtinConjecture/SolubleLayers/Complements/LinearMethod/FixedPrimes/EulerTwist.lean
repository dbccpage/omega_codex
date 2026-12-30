import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TwistedEulerPolynomial
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.EulerTwistLocal
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fix
variable {J : ArtinGalois.Fam.Base} {B : Base J.p} [Fam.IsIso B]

theorem H_twist_eulTw (hB : B.toZ.Fits) {k : DworkFamily.St.Fld} [NumberField k] {n} {φ : RamanujanSelberg.G k n → ℂ} {π : Z.Form} (h : π.IsUnitaryFormOf φ) (le : π.G ≤ B.E)
    {η : DworkFamily.St.Gal k →* ℂˣ} (fin : IsOfFinOrder η) {χ : GQ → ℂ_[J.p]} (wt : Fam.HasWt B π.G χ 0) (e : ∀ g : DworkFamily.St.Gal k, χ g.1 = B.ι (η g))
    {v : QPlace} (hv : v.char ≠ J.p) {P} (hP : ArtinGalois.Fam.EulTw J (Main.LayerFamilies.pl k v) φ η P) :
    (Fam.twist B π χ).H B.ι v = P.map (algebraMap _ ℂ_[J.p]) := by
  have x0 : π.x = 0 := by obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
  obtain ⟨η, e, hP⟩ : ∃ η : DworkFamily.St.Gal π.K →* ℂˣ, (∀ g : DworkFamily.St.Gal π.K, χ g.1 = B.ι (η g)) ∧ ArtinGalois.Fam.EulTw J (π.pl v) π.f.φ η P := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ⟨η, e, hP⟩
  obtain ⟨V, a, ε, r, σ, L, loc, iso⟩ := π.exists_isPar (π.pl v)
  obtain ⟨U, s, hU⟩ := hP a ε r L V ⟨σ, ⟨π.sph, loc⟩, iso⟩
  obtain ⟨V', iso', N, d⟩ := Z.Weil.exists_diagonal s
  obtain ⟨α, _, -, av⟩ := Fam.FamilyFunctionalEquation.exists_hecke (K := π.K) wt
  obtain ⟨i, ov, hi⟩ := EulerPolynomialTwist.exists_img L wt av v (w := π.pl v) rfl
  have key (u g) (m : RegularReciprocity.St.IsWeilGroupImage i u g) : ArtinGalois.Fam.galoisCharacterValue η g = α.loc (π.pl v) (a (LocalCorrespondence.lf (π.pl v)) u) := by
    obtain ⟨g', (hg : g' ∈ DworkFamily.St.Gal π.K), m', c⟩ := hi u
    obtain rfl : g = g' := AlgEquiv.ext fun z => i.injective ((m z).trans (m' z).symm)
    exact (dif_pos hg).trans (B.ι.injective ((e ⟨g, hg⟩).symm.trans c))
  obtain ⟨Φ, hΦ⟩ := Z.Form.FC.exists_frob (LocalCorrespondence.lf (π.pl v))
  obtain ⟨g, -, m, -⟩ := hi Φ
  have eι (z) : algebraMap _ ℂ_[J.p] (J.iC.symm z) = B.ι z := (hB.ι _).symm.trans (congrArg B.ι (J.iC.apply_symm_apply z))
  rw [hU i Φ g ov hΦ m, Z.Form.H, EulerPolynomialTwist.twist_euler L ⟨a, ε, r, σ, L, loc, Z.Form.FC.iso_trans iso iso'⟩ N d le wt av hΦ,
    Polynomial.map_prod, Polynomial.map_prod, key _ _ m]
  refine Finset.prod_congr (Finset.ext fun j => ?_) fun j _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall_congr' fun u => ⟨fun h g z m => by rw [key u g m, h z], fun h z => ?_⟩
    obtain ⟨g, -, m, -⟩ := hi u
    rw [← key u g m, h g z m]
  · simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, eι, x0,
      Complex.ofReal_zero, neg_zero, Complex.cpow_zero, one_mul]

end ArtinSoluble.L.Fix
