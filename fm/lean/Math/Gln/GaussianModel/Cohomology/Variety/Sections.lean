import Gln.GaussianModel.Cohomology.Variety.SubschemeClass
import Gln.GaussianModel.Cohomology.Variety.Ruled

noncomputable section
namespace RamanujanBound.Variety.Ruled

variable {k : Type} [Field k] {X : Variety k} {h : X.G} {w : X.A} (hw : w ∈ X.deg h)

abbrev sectionAt : Map X (X.ruled h) :=
  lift (.id X) 0 1 w X.one_mem (by rw [add_zero]; exact hw) fun x _ => Ideal.le_radical (Ideal.mem_span_pair.2 ⟨x, 0, by simp⟩)

def sectionForm : (X.ruled h).Form := ⟨_, _, sub_mem (mul_u_mem hw) (v_mem X h)⟩

theorem sectionAt_form : (sectionAt hw).ring (sectionForm hw).val = 0 := by simp [sectionForm]

instance : (sectionAt hw).IsClosedImmersion := by
  have : (sectionAt hw).Affine := ⟨(Ideal.map_mono ((irr_eq X h).trans_le (Ideal.mul_le_inf.trans inf_le_left))).trans <|
    ((Ideal.map_map (proj X h).ring _).trans congr(X.irr.map ($(show (proj X h).comp (sectionAt hw) = .id X from proj_comp_lift ..)).ring)).trans_le Map.Affine.out⟩
  refine .of_forms _ fun x g b hb => ?_
  by_cases m : (u X h).val ∈ x.ideal
  · refine ⟨sectionForm hw, fun s => ?_, 0, zero_mem _, by rw [sectionAt_form, map_zero, zero_mul]⟩
    exact (Fin.exists_fin_two.1 ((relProj X h).exists_notMem x)).elim (· m) (· ((Submodule.sub_mem_iff_right _ (x.ideal.mul_mem_left _ m)).1 s))
  replace hb : b ∈ X.deg (g.1 + g.2 • 0) := hb
  refine ⟨u X h ^ (-g.2).toNat, Form.pow_notMem_point m _, _, (X.ruled h).mul_mem ((proj X h).map_mem hb) (u X h ^ g.2.toNat).mem (Prod.ext ?_ ?_), by simp⟩
  · exact show g.1 + g.2 • 0 + g.2.toNat • 0 = (-g.2).toNat • 0 + g.1 by simp
  · exact show 0 + g.2.toNat • (1 : ℤ) = (-g.2).toNat • 1 + g.2 by simp only [nsmul_eq_mul]; omega

open MvPolynomial in
theorem dvd_sub_eval {A : Type} [CommRing A] (w : A) {p : MvPolynomial (Fin 2) A} {n : ℕ} (h : ∀ d ∈ p.support, d 0 + d 1 = n) :
    C w * .X 0 - .X 1 ∣ C (eval₂ (.id A) ![1, w] p) * .X 0 ^ n - p := by
  conv_rhs => rw [p.as_sum]
  rw [eval₂_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun d m => ?_
  convert (sub_dvd_pow_sub_pow (C w * .X (0 : Fin 2)) (.X 1) (d 1)).mul_left (C (p.coeff d) * .X 0 ^ d 0) using 1
  simp [monomial_eq, ← h d m]; ring

theorem imageIdeal_sectionAt : (sectionAt hw).imageIdeal = .span {(sectionForm hw).val} := by
  refine le_antisymm (le_of_forms fun s m => Ideal.mem_span_singleton.2 ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 ((Map.mem_imageIdeal _ (sectionForm hw).mem).2 (sectionAt_form hw)))
  have key (g : X.G × ℤ) (p : MvPolynomial (Fin 2) X.A) (hp : p ∈ (X.ruledCone h).deg g) (z : p.eval₂ (.id X.A) ![1, w] = 0) :
      .C w * .X 0 - .X 1 ∣ p := by
    simpa only [z, map_zero, zero_mul, zero_sub, dvd_neg] using dvd_sub_eval w (p := p) (n := g.2.toNat) fun d m => by_contra fun n =>
      MvPolynomial.mem_support_iff.1 m <| (X.regrade_deg_eq_bot (.inl X.G ℤ) (l := g - Finsupp.weight (![(0, 1), (h, 1)] : Fin 2 → X.G × ℤ) d) fun _ e => by
        have := congrArg Prod.snd e
        simp [Finsupp.weight_eq_sum] at this; omega).le (((X.regrade (.inl X.G ℤ)).mem_poly (![(0, 1), (h, 1)] : Fin 2 → X.G × ℤ) (g := g) (p := p)).1 hp d)
  exact key s.deg s.val s.mem ((sectionAt hw).imageIdeal_eq_zero m)

theorem sectionForm_regular : Function.Injective (LinearMap.lsmul (X.ruled h).A (X.ruled h).A (sectionForm hw).val) := (injective_iff_map_eq_zero _).2 fun a z => by
  have : (v X h).val * (inv hw).ring a = 0 := by
    simpa [sectionForm] using congrArg (inv hw).ring (show (sectionForm hw).val * a = 0 from z)
  have := congrArg (inv hw).ring ((MvPolynomial.isRegular_X (R := X.A) (n := (1 : Fin 2))).left (this.trans (mul_zero (v X h).val).symm))
  exact congr(($(inv_comp_inv hw)).ring a).symm.trans (this.trans (map_zero _))

end RamanujanBound.Variety.Ruled

namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety GaussianFoundations.Laurent Ruled

variable {k : Type} [Field k] {X T : Variety k} [X.Projective] [T.Projective] {h : X.G} {w w' : X.A}

theorem push_sectionAt_one {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] (hw : w ∈ X.deg h) :
    push (sectionAt hw) (1 : ClassSpace X R) = 1 - twist (-((proj X h).deg h + (u X h).deg)) 1 := by
  have H {Z : Variety k} [Z.Projective] (s : Z.Form) (I : Ideal Z.A) [Z.Homog I] (e : I = .span {s.val}) (i : Function.Injective (LinearMap.lsmul Z.A Z.A s.val)) :
      ord R (Z.O.quot I) = 1 - twist (-s.deg) 1 := by
    subst e
    have r := regularSeq_singleton.2 (InjOn.of_injective (X := Z) (S := .univ) i)
    have := (Map.cuts_cutMap (.span {s.val})).finiteTor_divisor r
    rw [← push_cutMap_one, ← push_pull_divisor (Map.cuts_cutMap _) r, pull_one]
  exact (push_immersion_one R _).trans (H _ _ (imageIdeal_sectionAt hw) (sectionForm_regular hw))

variable {R : Type} [OpField R] [Algebra k R] [X.IsSmooth] [T.IsSmooth]

theorem pull_sectionAt (hw : w ∈ X.deg h) (hw' : w' ∈ X.deg h) (z : ClassSpace (X.ruled h) R) : pull (sectionAt hw) z = pull (sectionAt hw') z := by
  have : push (sectionAt hw) (pull (sectionAt hw) z) = push (sectionAt hw') (pull (sectionAt hw') z) := by
    rw [push_pull_eq_mul, push_pull_eq_mul, push_sectionAt_one, push_sectionAt_one]
  simpa only [push_push, proj_comp_lift, push_id] using congrArg (push (proj X h)) this

theorem _root_.RamanujanBound.Variety.Double.pull_inv_toRuled (D : X.Double h) [D.cover.IsSmooth] (x : ClassSpace (T.prod (X.ruled h)) R) :
    pull ((Map.id T).prodMap D.inv) (pull ((Map.id T).prodMap D.toRuled) x) = pull ((Map.id T).prodMap D.toRuled) x := by
  have H {Y : Variety k} [Y.Projective] [Y.IsSmooth] (t : Map Y T) (φ : Map Y X) [t.Linear] [φ.Linear] : ∃ y : ClassSpace Y R, ∀ (j : Map Y (X.ruled h)) [j.Linear],
      (proj X h).comp j = φ → j.deg (u X h).deg = 0 → j.ring (u X h).val = 1 → pull (t.pair j) x = y := by
    let p := proj Y (φ.deg h)
    obtain ⟨m, _, a, b, c, d⟩ : ∃ (m : Map (Y.ruled (φ.deg h)) (X.ruled h)) (_ : m.Linear), (proj X h).comp m = φ.comp p ∧ m.deg (u X h).deg = (u Y _).deg ∧
        m.ring (u X h).val = (u Y _).val ∧ m.ring (v X h).val = (v Y _).val :=
      ⟨Ruled.lift (φ.comp p) _ _ _ (u Y (φ.deg h)).mem (v_mem Y (φ.deg h)) ((irr_eq ..).trans_le (Ideal.mul_le_inf.trans (inf_le_right.trans Ideal.le_radical))),
        ⟨fun c => (lift_proj ..).trans (Map.Linear.commutes (f := φ.comp p) c)⟩, proj_comp_lift ..,
        show (φ.comp p).deg 0 + (1 : ℤ) • (u Y (φ.deg h)).deg = _ by rw [map_zero, zero_add, one_zsmul], lift_u .., lift_v ..⟩
    refine ⟨pull (sectionAt (zero_mem _)) (pull ((t.comp p).pair m) x), fun j _ e z one => ?_⟩
    have hw := j.map_mem (v_mem X h)
    rw [map_add, z, add_zero, show j.deg ((proj X h).deg h) = φ.deg h from congr(($e).deg h)] at hw
    have q : p.comp (sectionAt hw) = .id Y := proj_comp_lift ..
    have : m.comp (sectionAt hw) = j := map_ext (by rw [← Maps.comp_assoc, a, Maps.comp_assoc, q, e]; rfl)
      ((congrArg (sectionAt hw).deg b).trans (show (0 : Y.G) + (1 : ℤ) • 0 = _ by rw [z]; simp)) (by simp [c, one]) (by simp [d])
    rw [pull_sectionAt _ hw, pull_pull]
    simp only [Maps.pair_comp, Maps.comp_assoc, q, this, Maps.comp_id]
  obtain ⟨y, H⟩ := H (T.fst D.cover) (D.proj.comp (T.snd _))
  have p : (proj X h).comp D.toRuled = D.proj := proj_comp_lift ..
  have z : D.toRuled.deg (u X h).deg = 0 := show (0 : X.G) + (1 : ℤ) • 0 = 0 by simp
  have e (i : Map (T.prod D.cover) D.cover) [i.Linear] (e : D.proj.comp i = D.proj.comp (T.snd _)) := H (D.toRuled.comp i)
    (by rw [← Maps.comp_assoc, p, e]) ((congrArg i.deg z).trans (map_zero _)) (by simp)
  have := (e (D.inv.comp (T.snd _)) (by rw [← Maps.comp_assoc, D.proj_comp_inv])).trans (e (T.snd _) rfl).symm
  simpa only [pull_pull, Map.prodMap, Maps.pair_comp, Maps.comp_assoc, Map.fst_pair, Map.snd_pair, Maps.id_comp] using this

end GaussianCohomology.ClassSpace
