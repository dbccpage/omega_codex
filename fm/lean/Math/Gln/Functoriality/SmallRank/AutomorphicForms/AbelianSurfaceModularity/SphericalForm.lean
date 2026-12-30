import Gln.Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.OrdinaryFontaineMazur
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DeterminantOnDisc
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleTower
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SolubleExtension
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField
open EllipticTateModule (du md ez SplC)
open scoped Classical Matrix Pointwise
noncomputable section
namespace AbelianSurfaceModularity
open LatticeRepresentationDictionary

namespace SphericalAtUnramifiedPrime
lemma not_mem {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (ne : l ≠ p) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (h : (p : Zb) ∈ Q) : (l : Zb) ∉ Q := fun h' => by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hp).2 ne)
  have e' : (a : Zb) * (l : Zb) + (b : Zb) * (p : Zb) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) e
  exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ Q.add_mem (Q.mul_mem_left _ h') (Q.mul_mem_left _ h)))

lemma gal_over {k k₀ : Fld} (h : SolStep k k₀) : GalOver k k₀ := by
  obtain ⟨kk, -, nrm, -⟩ := h
  exact ⟨kk, fun g hg x hx => Subgroup.mem_subgroupOf.1
    (nrm.conj_mem ⟨x, Gal_anti kk hx⟩ (Subgroup.mem_subgroupOf.2 hx) ⟨g, hg⟩)⟩
end SphericalAtUnramifiedPrime
open SphericalAtUnramifiedPrime

theorem fontaineMazur_ordinary_exact_of (hG : TotallyRealModularity.AbelianSurfaceAuxiliary.PotentialModularityLiftAtP) (hD : TotallyRealModularity.AbelianSurfaceAuxiliary.Down) (hP : TotallyRealModularity.AbelianSurfaceAuxiliary.Par) (hK : TotallyRealModularity.AbelianSurfaceAuxiliary.Ker) (p : ℕ) : T.OrdinaryFontaineMazurAtPrime p := by
  obtain ⟨C0, f0⟩ := ordinaryFontaineMazurDescent_of_rankTwo TotallyRealModularity.fontaineMazur_ordinary_unramified TotallyRealModularity.shapeO TotallyRealModularity.FontaineLaffaille.ordBox
  obtain ⟨C1, f1⟩ := TotallyRealModularity.fontaineMazur_ordinary_unramified
  obtain ⟨C2, f2⟩ := TotallyRealModularity.FontaineLaffaille.ordBox
  obtain ⟨C3, f3⟩ := hG
  refine ⟨max (max (max C0 C1) (max C2 C3)) 5, fun l _ k k' _ ι s hC tk tk' ss sp rp dt od fl un => ?_⟩
  have c0 : C0 < l := by omega
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  have l2 : l ≠ 2 := by omega
  by_cases hp : p.Prime ∧ l ≠ p
  swap
  · obtain ⟨π, w, B, h⟩ := f0 l k k' ι s c0 tk tk' ss sp rp dt od fl
    exact ⟨π, w, B, fun Q hQ o => h Q hQ (o.resolve_right fun v => hp ⟨v.1, v.2.1⟩)⟩
  have hs := hom_of rp.hom
  obtain ⟨k₀, le0, ss0, e0⟩ := hK l k k' s tk' ss.1 hs dt
  have t0 : TR k₀ := TotallyRealModularity.SmoothingRotationAverages.tr_le le0 tk'
  have := t0.2
  have : NumberField k₀ := { to_finiteDimensional := t0.1 }
  have an0 := Gal_anti le0
  have kk := ss0.1
  have an := Gal_anti kk
  have sp0 : SplC l k₀ := fun Q hQ hl => (sp Q hQ hl).trans an0
  have dt0 : ∀ g ∈ Gal k₀, (s g).val.det = ez l g := fun g hg => ((e0 g).1 hg).2
  have fl0 : EllipticTateModule.Full k₀ s := fun t ht => by
    obtain ⟨g, hg, e⟩ := fl t ht
    exact ⟨g, ⟨an0 hg.1, hg.2⟩, e⟩
  have rk := rep rp.hom rp.cont
  have rk0 : IsRep (Gal k₀) (du s) := ⟨rk.1.mono an, rk.2.mono an⟩
  obtain ⟨B, hB⟩ := rp.fin
  have dd : ∀ g ∈ Gal k₀, eps l g * (gen (du s) g).val.det = 1 := fun g hg => det_res dt0 hg
  have res : TotallyRealModularity.IsBigResidualCyclotomicDet k₀ (md s) := ⟨fz (rp.hom.mono an) (rp.cont.mono an), fun g hg => det_modReduction_eq_cyclotomic dt0 hg, fun t ht => by
    obtain ⟨g, hg, e⟩ := fl0 t ht
    exact ⟨g, hg.1, e⟩⟩
  have od' : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → TotallyRealModularity.IsOrdinaryDistinguished k₀ Q (md s) := fun Q hQ hl => ord_d kk sp0 od hQ hl
  have box : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → TameTaylorWilesSystems.Box 2 1 k₀ Q (du s) := fun Q hQ hl =>
    f2 l k₀ Q (du s) c2 t0.1 hQ hl (sp0 Q hQ hl) (TotallyRealModularity.Se.rep_loc rk0) (fun g hg => dd g hg.2) (tri kk sp0 od hQ hl)
  have tg : TotallyRealModularity.CrystallineLiftDatum k₀ (du s) (md s) := ⟨rk0, ⟨B, fun Q hQ o g hg => unr (hB Q hQ o) g ⟨hg.1, an hg.2⟩⟩, dd, box, res,
    dual_red⟩
  have pot := TotallyRealModularity.potOf TotallyRealModularity.shapeO l k₀ (md s) l2 t0.1 sp0 res od'
  have u0 : TotallyRealModularity.AbelianSurfaceAuxiliary.HoldsAtPlacesOver p fun Q => Unram k₀ Q (du s) := fun Q hQ hq g hg =>
    dualRep_eq_one_iff.2 (un Q hQ ⟨hp.1, hp.2, hq⟩ g ⟨hg.1, an hg.2⟩)
  obtain ⟨π₀, w0, B0, h0⟩ := f1 l k₀ ι (du s) (md s) t0 c1 (TotallyRealModularity.Pg.unramIn_of_SplC sp0) tg pot
  obtain ⟨K, E₀, _, π', gK, tK, iq, ru, sE, irr, w', at', sph'⟩ :=
    f3 l p k₀ ι (du s) (md s) hp.1 hp.2 t0 c3 (TotallyRealModularity.Pg.unramIn_of_SplC sp0) tg pot u0
  have s0 := hD l p k₀ K E₀ ι (du s) π₀ π' t0 tK gK iq ru sE rk0 irr w0.1 w' ⟨B0, h0⟩ at' sph'
  obtain ⟨π, w, B1, h1⟩ := f0 l k k₀ ι s c0 tk t0 ss0 sp0 rp dt0 od fl0
  have ru0 : TotallyRealModularity.AbelianSurfaceAuxiliary.IsRelativelyUnramifiedAt p k k₀ := fun Q hQ hq g hg => (e0 g).2 ⟨hg.2, by
    rw [un Q hQ ⟨hp.1, hp.2, hq⟩ g hg, TotallyRealModularity.FrobeniusRootsBaseChange.cyclotomicCharacter_inertia_eq_one hQ (not_mem (Fact.out) hp.1 hp.2 hQ hq) hg.1]; simp⟩
  have irr0 : Irr (Gal (k₀ ⊔ E₀)) (red (du s)) := TotallyRealModularity.Pg.irr_mono irr (Gal_anti (sup_le_sup_right gK.1 _))
  have s1 := hD l p k k₀ E₀ ι (du s) π π₀ tk t0 (gal_over ss0) iq ru0 sE rk irr0 w w0.1 ⟨B1, h1⟩
    ⟨B0, fun Q hQ o _ => h0 Q hQ o⟩ s0
  have pr := hP l k ι (du s) π tk rk (TotallyRealModularity.Pg.irr_mono irr0 (Gal_sup_le_left.trans an)) w ⟨B1, h1⟩
  exact ⟨π, w, B1, fun Q hQ o => o.elim (h1 Q hQ) fun v =>
    ⟨s1 Q hQ v.2.2, pr Q hQ (not_mem (Fact.out) hp.1 hp.2 hQ v.2.2) (s1 Q hQ v.2.2)⟩⟩
end AbelianSurfaceModularity
