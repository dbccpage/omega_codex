import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.ClassicalPoints
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.Chart
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Multivectors.Germs.PatchedLimits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Multivectors.Germ
open ArtinGalois.Fam hiding NatHyperfilter₂
open ArtinGaloisProofs.F9_germ Iwasawa Filter Polynomial
open DworkFamily.St (Ql)
open Fam.Partner (moreF)
open Main.LayerFamilies (pl place_surjective₃ natCast_mem_place_iff)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝔊 : Loci D c} {𝓕 : FamilyThroughAnchor 𝔊 φ0} {R : Type} [CommRing R] {g : 𝓕.TT →+* R}

theorem sat_unique {φ : RamanujanSelberg.G D.K D.N → ℂ} (cu : IsAlmostSphericalCuspForm φ) {w a b} (s : SatAt w φ a) (t : SatAt w φ b) : a = b := by
  obtain ⟨ar, ε, r, L⟩ := Z.Form.FC.llc.2.2.1
  obtain ⟨⟨V, par⟩, -, h⟩ := (moreF.ins.smo D.K _ φ J.fp.out.pos cu).1 ar ε r L w
  obtain ⟨Φ, d⟩ : ∃ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 := Z.Form.FC.exists_frob _
  exact (((h V a par).1 s).2 Φ d).symm.trans (((h V b par).1 t).2 Φ d)

theorem EulerAt.at0 (hF : Main.FamilyTheorems) (ho : 𝓕.χ0.IsOrigin) {x w Q} (h : EulerAt 𝓕 x w Q) (hx : 𝓕.LiesOverAnchor x) : ∃ a, SatAt w φ0 a ∧ Q = hp J a := by
  obtain ⟨h, P, n, e, k⟩ := h
  have xa (a) : x (algebraMap _ _ a) = 𝓕.x0 a := RingHom.congr_fun hx a
  have cu : IsAlmostSphericalCuspForm φ0 := ⟨𝓕.anc.2.1.1.1, sph_anchor 𝓕.anc⟩
  obtain ⟨d, nd, good⟩ := exists_good hF.up moreF.fake 𝓕
  obtain ⟨a, s, l⟩ := k 𝓕.χ0 x (fun _ => φ0) ⟨⟨good (x.comp (algebraMap _ _)) ((xa d).trans_ne nd), 𝓕.anc.2.2.1, by
    convert aug_evSr (c := c) _ ho using 1; exact RingHom.ext fun s => (xa _).trans (isPt_base moreF.weights 𝓕.hx0 ho s)⟩,
    by have := 𝓕.hx0.1.2; rwa [← hx] at this, .of_forall fun _ => 𝓕.anc.1⟩ ho.1 ((xa h).trans_ne n) (.of_forall fun _ => cu.2)
  rw [e, xa, inv_smul_smul₀ n] at l
  obtain ⟨m, t⟩ := s.exists
  exact ⟨_, t, Polynomial.ext fun i => tendsto_nhds_unique (l i) (tendsto_nhds_of_eventually_eq (s.mono fun _ s => by rw [sat_unique cu t s]))⟩

namespace Chart
variable (U : Chart 𝓕)

theorem ker_le (wt : ∀ w : WeightGroup D, g (algebraMap (WeightDiamondIwasawaAlgebra D c) _ (of c.O (w, 1))) = 1) :
    RingHom.ker (push c.O U.ν).toRingHom ≤ RingHom.ker (g.comp (algebraMap (WeightDiamondIwasawaAlgebra D c) _)) :=
  have := coefficientRing_padicComplete moreF.rings c
  have := zW moreF.weights D c
  have := zW moreF.weights U.D₂ c
  Germ.ker_le J.p fun ⟨w, d⟩ h => by obtain rfl : d = 1 := (U.ker _).1 h; exact wt w

theorem lift (wt : ∀ w : WeightGroup D, g (algebraMap (WeightDiamondIwasawaAlgebra D c) _ (of c.O (w, 1))) = 1) (u : IsUnit (g (algebraMap _ _ U.h))) : ∃ f : _ →+* R, f.comp U.q = g :=
  lift_frac U.is.frac u fun t z => U.is.vanishesOnFibreAway₂ t z R g (U.ker_le wt) u

theorem cl {χ x} (h : U.fam.Cl χ x) (n : x (U.q (algebraMap _ _ U.h)) ≠ 0) : ∃ ψ, 𝓕.Cl ψ (x.comp U.q) ∧ ψ.μ = 1 := by
  obtain ⟨ψ, k⟩ := evSr_push h.2.1 h.2.2 U.ν (g := (x.comp U.q).comp (algebraMap (WeightDiamondIwasawaAlgebra D c) _)) fun s => congrArg x (U.is.comm s)
  refine ⟨ψ, ⟨U.good _ n, k⟩, (mu_one k.2).2 fun w => (congrArg x (U.is.comm _)).trans ?_⟩
  have : push c.O U.ν (of c.O (w, 1)) = 1 := by rw [push_of, (U.ker _).2 rfl, MonoidHom.map_one]
  exact (congrArg (x.comp (algebraMap (WeightDiamondIwasawaAlgebra U.D₂ c) _)) this).trans (RingHom.map_one _)

variable (hF : Main.FamilyTheorems) (hg : IsGerm 𝓕 g)
include U hF hg

theorem eq_zero {t} (h : ∀ χ x Fs, 𝓕.Appr χ x Fs → χ.μ = 1 → (∀ᶠ n in NatHyperfilter, ArtinGalois.Aut.Sph (Fs n)) → x t = 0) : g t = 0 := by
  have u := hg.unit _ U.ne
  rw [← u.mul_left_eq_zero, ← map_mul]
  refine U.is.vanishesOnFibreAway₂ _ (by_contra fun n => ?_) R g (U.ker_le hg.wt) u
  obtain ⟨χ, x, _, a, n⟩ := (hecke_finite_and_exists_approximant_ne_zero U.fam hF).2 _ n
  rw [map_mul, map_mul, mul_ne_zero_iff] at n
  obtain ⟨ψ, cl, μ⟩ := U.cl a.1 n.2
  obtain ⟨Fs, l, s⟩ := (exists_approximants_and_eventually_spherical_toral hF.up moreF.fake 𝓕 (x := (x.comp U.q).comp (algebraMap _ _)) cl).1
  exact n.1 (h ψ _ Fs ⟨cl, l, s.mono fun _ => And.right⟩ μ (s.mono fun _ => And.left))

theorem euler_unique {w Q Q'} : EulerAt 𝓕 g w Q → EulerAt 𝓕 g w Q' → Q = Q' := fun ⟨h, P, n, e, k⟩ ⟨h', P', n', e', k'⟩ => by
  have u := ((hg.unit _ n).mul (hg.unit _ n')).pow 2
  generalize algebraMap _ 𝓕.TT h = h, algebraMap _ 𝓕.TT h' = h' at *
  ext i
  have := U.eq_zero hF hg (t := h * h' * (h' * P.coeff i - h * P'.coeff i)) fun χ x Fs a μ sp => by
    simp only [map_mul, map_sub]
    refine mul_eq_zero_of_ne_zero_imp_eq_zero fun n => ?_
    obtain ⟨n, n'⟩ := mul_ne_zero_iff.1 n
    obtain ⟨b, s, l⟩ := k χ x Fs a μ n sp
    obtain ⟨b', s', l'⟩ := k' χ x Fs a μ n' sp
    obtain ⟨_, f, -⟩ := a.2.1
    have := tendsto_nhds_unique_of_eventuallyEq (l i) (l' i) (by filter_upwards [s, s', f, sp] with m s s' f sp; rw [sat_unique ⟨f.1.1, sp⟩ s s'])
    simp only [coeff_smul, coeff_map, smul_eq_mul] at this
    field_simp at this
    linear_combination this
  simp only [map_mul, map_sub, ← coeff_map, e, e', coeff_smul, smul_eq_mul] at this
  exact u.mul_left_cancel (by linear_combination this)

theorem exists_euler {f : _ →+* R} (e : f.comp U.q = g) {v : QPlace} (hv : ↑J.p ∈ v.ideal) : ∃ (n : ℕ) (P : U.fam.TT[X]) (Q : R[X]), n ≠ 0 ∧
    P.map f = (n : R) • Q ∧ EulerAt 𝓕 g (pl _ v) Q ∧ ∀ χ x Fs, U.fam.Appr χ x Fs → (∀ᶠ n in NatHyperfilter, ArtinGalois.Aut.Sph (Fs n)) →
      ∃ a : ℕ → Multiset ℂ, (∀ᶠ n in NatHyperfilter, SatAt (pl _ v) (Fs n) (a n)) ∧ PolynomialTendsto (fun n => hp J (a n)) ((n : Ql J.p)⁻¹ • P.map x) := by
  obtain ⟨r, P, k⟩ := Partner.eulerP U.fam hF U.max (natCast_mem_place_iff.2 hv)
  have n0 := NeZero.ne (J.p ^ r)
  rw [← Nat.cast_pow] at k
  generalize J.p ^ r = n at *
  obtain ⟨u, hu⟩ : IsUnit (n : R) := by simpa only [map_natCast] using hg.unit n (by simpa)
  obtain ⟨Q, eQ⟩ : ∃ Q : R[X], P.map f = (n : R) • Q := ⟨u⁻¹.1 • P.map f, by rw [← hu, smul_smul, u.mul_inv, one_smul]⟩
  obtain ⟨P', eP⟩ := U.is.poly P
  refine ⟨n, P, Q, n0, eQ, ⟨U.h * n, P', by simp [U.ne, n0], ?_, fun χ x Fs a μ ne _ => ?_⟩, k⟩
  · rw [← e, ← Polynomial.map_map, eP, Polynomial.map_smul, eQ, smul_smul]; simp only [map_mul, map_natCast, RingHom.comp_apply]
  simp only [map_mul, map_natCast, mul_ne_zero_iff] at ne ⊢
  obtain ⟨x, rfl⟩ := U.lift (g := x) ((mu_one a.1.2.2).1 μ) ne.1.isUnit
  obtain ⟨ψ, Gs, a, bc⟩ := U.appr χ x Fs a ne.1
  rw [← Polynomial.map_map, eP, Polynomial.map_smul, mul_inv_rev, mul_smul, ← RingHom.comp_apply x, inv_smul_smul₀ ne.1]
  exact (k ψ x Gs a (bc.mono fun _ h => h.2.2.2.1)).imp fun _ => .imp_left fun s => (s.and bc).mono fun _ h => (same U.K_eq h.2).1 _ _ h.1

end Chart
end ArtinSoluble.L.Multivectors.Germ
