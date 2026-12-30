import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.SmallCharacter
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
open Filter Topology Polynomial Main.LayerFamilies
variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {c : ArtinGalois.Fam.Coef J} {G : Main.Ground Δ c} {B : Base J.p} {v : QPlace}

namespace Small
set_option synthInstance.maxHeartbeats 200000
open NumberField LocalCorrespondence Fam.Tr
open ArtinGalois.Fam (Datum IsCentralCharacterAvatar IsForm)
variable {D : Datum J} {ar : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem cc_eq (hB : B.toZ.Fits) {n χ φ ρ ω} {π : Z.Form} (h : IsForm (D := D) n χ φ) (is : π.IsUnitaryFormOf φ) (av : IsCentralCharacterAvatar J φ ρ) (cc : Fam.IsCC B π ω) {a s}
    (ha : a ∈ D.K.fixingSubgroup) (hs : s ∈ D.K.fixingSubgroup) : ω (a * s * a⁻¹) = algebraMap (PadicHodge.Qp J.p) _ ((ρ s).val 0 0) := by
  have hM := Fam.Partner.moreF
  rw [Fam.IsCC, (euler_satAt hM is).1, show π.N = D.N by obtain ⟨_, _, _, _, _, _, rfl⟩ := is; rfl] at cc
  rw [cc.1.mul _ (mul_mem ha hs) _ (inv_mem ha), cc.1.mul _ ha _ hs, mul_right_comm, ← cc.1.mul _ ha _ (inv_mem ha), mul_inv_cancel, cc.1.one, one_mul]
  obtain ⟨_, _, -, -, rep, -⟩ := id av
  refine Z.PadicHeckeCharacter.eq_of_frob (K := D.K) cc.1.cont (((continuous_algebraMap _ ℂ_[J.p]).comp (continuous_id.matrix_elem (0 : Fin 1) (0 : Fin 1))).comp_continuousOn rep.2) ?_ s hs
  filter_upwards [cc.2, ae_off D n, tendsto_comap.eventually (eventually_ne_atTop J.p)] with v cc off ne g fr
  obtain ⟨b, sat, card, e⟩ := coeff_H hM hB is h off
  have := ArtinGaloisProofs.F8c_frob.cen_val hM.ins ⟨h.1, (euler_satAt hM is).2.1⟩ av (fun m => ne ((Nat.prime_dvd_prime_iff_eq v.char_prime J.fp.out).1
    ((v.natCast_mem_iff _).1 (natCast_mem_place_iff.1 m)))) sat ⟨v.isMaximal, rfl⟩ (Z.PadicHeckeCharacter.isFrob_iff.1 fr)
  rw [cc g fr, e, Odd.neg_one_pow (n := D.N) is.2.2.1, neg_one_mul, neg_neg, show b.esymm D.N = b.prod by simp [← card, Multiset.esymm], ← this,
    J.iC.symm_apply_apply]; rfl

theorem unr_eq {n χ φ ρ u} {π : Z.Form} (h : IsForm (D := D) n χ φ) (fin : IsOfFinOrder χ.μ) (is : π.IsUnitaryFormOf φ) (av : IsCentralCharacterAvatar J φ ρ) (hp : (J.p : AlgebraicIntegers₃) ∈ v.ideal)
    (W : Z.Weil D.K v (pl _ v)) (d : LF.deg u = 0) {v'} (e : pl D.K v' = pl _ v) (unr : π.Unr v') : (ρ (W.θ u)).val 0 0 = 1 := by
  have hM := Fam.Partner.moreF
  obtain ⟨ar, ε, r, L, V, par, un⟩ : ∃ ar ε r, IsLocalLanglandsData ar ε r ∧ ∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r (pl D.K v) φ V ∧ V.Unr := by
    have sph := (euler_satAt hM is).2.1
    obtain ⟨_, _, _, _, _, _, rfl⟩ := is; obtain ⟨V, ⟨ar, ε, r, σ, L, loc, iso⟩, un⟩ := unr
    rw [← e]; exact ⟨ar, ε, r, L, V, ⟨σ, ⟨sph, loc⟩, iso⟩, un⟩
  have : IsTotallyComplex D.K := let _ := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra; isTotallyComplex_of_algebra J.E D.K
  refine J.iC.injective ((ArtinSoluble.X.D9.CentralCharacterUnits.central hM.ins.smo hM.ins.hecke L J.fp.out.pos ⟨h.1, (euler_satAt hM is).2.1⟩
    (ArtinSoluble.X.D9.CentralCharacterUnits.weight (ArtinGaloisProofs.F8T_form.m_zero hM.weights χ fin) h.2.2.1) av (natCast_mem_place_iff.2 hp) W.isOver d (W.img u) par).trans ?_)
  rw [exp_unr un u d, Matrix.det_one, map_one]

end Small

theorem exists_ramified (hF : Main.FamilyTheorems) (M : Model G B) {v : ℕ → QPlace} (hv : Place.ofSeq J.p v ∈ pPlaces J.p) (h : ∀ᶠ n in NatHyperfilter, IsHida G (v n))
    {b} (Sl : ArtinGalois.Fam.Slice G.axis b) {X : Z.Family B.toZ M.S.K Sl.Λ} (hX : G.IsPushedForwardFamily (S := M.S) X Sl.s {x | Sl.IsFiniteOrderSlicePoint x}) {f : ℕ} (pos : 0 < f) :
    ∃ d ≠ 0, ∀ x ∈ X.pts, x d ≠ 0 → ∀ C, Fam.IsLim B M.setting.basic M.S.K (X.π x) X.S₀ C → (∀ᶠ n in NatHyperfilter, ¬ (X.π x n).Unr (v n)) ∧
      ∃ g : M.S.K.toSubgroup, g.1 ∈ (Place.ofSeq J.p v).I ∧ Fam.cen B M.S.K (X.π x) g ^ f ≠ 1 := by
  have hp : ∀ᶠ n in NatHyperfilter, (J.p : AlgebraicIntegers₃) ∈ (v n).ideal := (Germ.coe_eq.1 ((Place.char_ofSeq v).symm.trans hv)).mono fun n e => ((v n).natCast_mem_iff _).2 (dvd_of_eq e)
  obtain ⟨w, -, same⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun w n => pl G.D.K (v n) = w)
    (Ideal.finite_factors (I := .span {(J.p : NumberField.RingOfIntegers G.D.K)}) (by simp [J.fp.out.ne_zero]))).1
    (hp.mono fun n m => ⟨_, Ideal.dvd_span_singleton.2 (natCast_mem_place_iff.2 m), rfl⟩)
  obtain ⟨m, rfl, hp, h⟩ := (same.and (hp.and h)).exists
  obtain ⟨a, ha⟩ : ∃ a : ℕ → GQ, ∀ᶠ n in NatHyperfilter, a n ∈ G.D.K.fixingSubgroup ∧ a n • v m = v n :=
    (same.mono fun n e => show ∃ a : GQ, a ∈ G.D.K.fixingSubgroup ∧ a • v m = v n from (ArtinSoluble.C.Zeta.place_eq_iff_exists_smul (F := G.D.K)).1 e.symm).choice
  obtain ⟨W⟩ : Nonempty (Z.Weil G.D.K (v m) (pl _ (v m))) := Z.Weil.nonempty _ _
  obtain ⟨ζ, hζ, -⟩ := (hF.f8_2b _ _ _ _ _ G.fam).1
  obtain ⟨u, g, d, inf, hg⟩ := Small.infinite hF hp h W Sl hζ
  refine ⟨_, sub_ne_zero.2 fun e => inf (isOfFinOrder_iff_pow_eq_one.2 ⟨f, pos, e⟩), fun x hx ne C lim => ?_⟩
  obtain ⟨χ, y, Fs, ap, ext, is⟩ := hX.forms x hx
  have ne : y (ζ g) ^ f ≠ 1 := fun e => ne (by rw [x.map_sub, x.map_pow, ← x.comp_apply, ext.1, ← map_pow, e, map_one, map_one, sub_self])
  obtain ⟨_, form, -⟩ := ap.2.1
  obtain ⟨ρ, av⟩ := (form.mono fun _ k => ArtinGaloisProofs.F8c_frob.ex_cen Fam.Partner.moreF.ins Fam.Partner.moreF.weights c ap.1.2.1 k.1).choice
  have T := hζ.2.2 χ y Fs ρ ap av (fun _ => W.θ u) g (fun _ => (W.mem u).2) hg
  constructor
  · filter_upwards [T.eventually_ne (b₂ := 1) fun e => ne (by rw [e, one_pow]), form, is, av, same] with n ne k is av e
    exact mt (Small.unr_eq k.1 ap.1.2.1 is av hp W d e) ne
  have : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩
  have : B.Over M.S.K.toSubgroup := M.setting.isOver M.setting.K_le_kF
  obtain ⟨ω, lift, cc⟩ := lim.cen_spec
  have mem := (lim.field fun n => a n * W.θ u * (a n)⁻¹).2 ((ha.and is).mono fun n k =>
    (Fam.Tr.euler_satAt Fam.Partner.moreF k.2).1.ge (mul_mem (mul_mem k.1.1 (W.mem u).2) (inv_mem k.1.1)))
  refine ⟨⟨_, mem⟩, Z.ofSeq_mem_I (ha.mono fun n k => ?_), fun e => ne ((algebraMap _ ℂ_[J.p]).injective ?_)⟩
  · rw [← k.2, QPlace.mem_I_smul]; simpa [mul_assoc] using Small.inertia W d
  rw [map_pow, map_one, ← tendsto_nhds_unique_of_eventuallyEq (lift.lim _ mem) (((continuous_algebraMap _ ℂ_[J.p]).tendsto _).comp T)]
  · exact congrArg Units.val e
  filter_upwards [form, is, av, cc, ha] with n k is av cc ha using Small.cc_eq M.base k.1 is av cc ha.1 (W.mem u).2

end ArtinSoluble.L.PatchedFamilies
