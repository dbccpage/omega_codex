import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.RationalChambers
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Contraction

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}

variable (𝔊) in
def fixedPairs : Subring (𝔊.F.O × PowerSeries 𝔊.k) := (both 𝔊.k 𝔊).comap ((algebraMap _ _).prodMap (.id _)) ⊓
  ((PowerSeries.map (frob 𝔊)).comp (.snd ..)).eqLocus (.snd ..)

instance : Algebra (fixedPairs 𝔊) (𝔊.F.K × LaurentSeries 𝔊.k) :=
  (((algebraMap 𝔊.F.O 𝔊.F.K).prodMap (algebraMap (PowerSeries 𝔊.k) (LaurentSeries 𝔊.k))).comp (fixedPairs 𝔊).subtype).toAlgebra

theorem isUnit_fixedPairs {x : fixedPairs 𝔊} (u : IsUnit x.1.1) : IsUnit x := by
  obtain ⟨v, e⟩ : IsUnit x.1 := Prod.isUnit_iff.2 ⟨u, PowerSeries.isUnit_iff_constantCoeff.2 ((res_both ⟨_, x.2.1⟩).subst ((u.map (algebraMap _ (𝔊.Δ 𝔊.k))).map Δ.res))⟩
  have inv {A : Type} [CommRing A] (f g : 𝔊.F.O × PowerSeries 𝔊.k →+* A) (h : f x = g x) : f v⁻¹.1 = g v⁻¹.1 :=
    left_inv_eq_right_inv (a := f v) (by rw [← map_mul, v.inv_mul, map_one]) (by rw [e, h, ← e, ← map_mul, v.mul_inv, map_one])
  exact .of_mul_eq_one ⟨v⁻¹.1, inv ((Δ.trunc.comp (algebraMap _ (𝔊.Δ 𝔊.k))).comp (.fst ..)) ((Ideal.Quotient.mk _).comp (.snd ..)) x.2.1, inv _ _ x.2.2⟩
    (Subtype.ext (by simp [← e]))

variable (𝔊) in
abbrev rational : Disc 𝔊.F.O 𝔊.F.K := .ofIrreducible _ (RamanujanBound.irreducible_unif _)

variable (𝔊) in
def fixedDisc : Disc (fixedPairs 𝔊) (𝔊.F.K × LaurentSeries 𝔊.k) where
  t := ⟨(𝔊.F.ϖ, .X), Δ.trunc_t, PowerSeries.map_X (frob 𝔊 (R := 𝔊.k))⟩
  τ := MulEquiv.prodUnits.symm ((rational 𝔊).τ, (loop 𝔊.k).τ)
  map_t := Prod.ext rfl (loop 𝔊.k).map_t
  injective := ((rational 𝔊).injective.prodMap (loop 𝔊.k).injective).comp Subtype.val_injective
  isUnit c := isUnit_fixedPairs ((rational 𝔊).isUnit c.1.1)

theorem within_affLift {Δ L : Type} [CommRing Δ] [CommRing L] [Algebra Δ L] (D : Disc Δ L) (y) : D.Within (G.stride * y.length) (G.affLift D y) := by
  induction y using AffWeyl.induction with
  | one => simpa using within_of_mem (G.affLift_one D)
  | step y s pos ih =>
    obtain ⟨z, e⟩ := G.affLift_mul_weyl D s.aff y
    rw [AffWeyl.length_up pos, ← mul_inv_eq_of_eq_mul e]
    exact ((ih.mul (G.within_affineRootSL2 D s SL2.weyl)).mul (within_of_mem (G.affTorus_mem D z)).inv).mono (Nat.mul_succ ..).ge

theorem exists_fixed_close {γ} (m : γ ∈ G.points 𝔊.F.K) : ∃ g, Close G 𝔊 (G.stride * (G.pos (𝔊.disc 𝔊.k) (𝔊.const _ γ)).length) (𝔊.const 𝔊.k γ) g ∧
    GeneralLinearGroup.map (Loop.map (frob 𝔊)) g = g ∧ G.pos (loop 𝔊.k) g = G.pos (𝔊.disc 𝔊.k) (𝔊.const _ γ) := by
  have maps : (rational 𝔊).Maps (𝔊.disc 𝔊.k) (algebraMap _ _) := ⟨Units.ext (algebraMap_field _), fun c => ⟨_, algebraMap_field c⟩⟩
  have iwahori {i} (mem : i ∈ G.I (rational 𝔊)) : ∃ g, Close G 𝔊 0 (𝔊.const 𝔊.k i) g ∧ GeneralLinearGroup.map (Loop.map (frob 𝔊)) g = g := by
    obtain ⟨i, m, rfl⟩ := exists_preimage (D := fixedDisc 𝔊) (f := (RingHom.fst ..).comp (fixedPairs 𝔊).subtype) (φ := .fst ..) ⟨rfl, fun _ => rfl⟩
      (fun a => ⟨⟨(a, (algebraMap _ (𝔊.Δ 𝔊.k) a).series), Δ.trunc_eq _, by simp [Δ.series, ← Δ.digit_σ]⟩, rfl⟩) (fun _ => isUnit_fixedPairs) mem
    have : (fixedDisc 𝔊).Hom (double 𝔊.k 𝔊) (((algebraMap _ _).prodMap (.id _)).restrict _ _ fun _ => And.left) ((algebraMap _ _).prodMap (.id _)) :=
      ⟨rfl, fun c => Prod.ext (algebraMap_field c.1.1) rfl⟩
    refine ⟨_, close_of_mem (this.maps.mem_group G m), ?_⟩
    obtain ⟨i, -, rfl⟩ := G.hyper_eq (fixedDisc 𝔊) ▸ G.I_le_hyper _ m
    ext a b : 2
    exact ((hom_loop _).comm _).trans (congrArg (algebraMap (PowerSeries 𝔊.k) _) (i a b).2.2)
  obtain ⟨i, p, j, q, e⟩ := G.inCell_pos (rational 𝔊) (G.points_le_scheme m)
  obtain ⟨⟨g, cg, fg⟩, h, ch, fh⟩ := And.intro (iwahori p) (iwahori q)
  rw [show G.pos (𝔊.disc 𝔊.k) (𝔊.const _ γ) = _ from maps.pos G (G.points_le_scheme m)]
  generalize G.pos (rational 𝔊) γ = y at e
  have lift : 𝔊.const 𝔊.k (G.affLift (rational 𝔊) y) = _ := maps.affLift G y
  refine ⟨g * G.affLift (loop _) y * h, ?_, by simp only [map_mul, fg, fh, (Loop.maps _).affLift], InCell.pos_eq
    ⟨g, cg.mem_loop (NeZero.pos _) (maps.mem_group G p), h, ch.mem_loop (NeZero.pos _) (maps.mem_group G q), rfl⟩⟩
  simpa [e, lift] using (cg.mul ⟨_, G.affLift_mem _ y, within_affLift _ y, hom_fst.maps.affLift G y, hom_snd.maps.affLift G y⟩).mul ch

theorem exists_fixed_gallery {γ} (m : γ ∈ G.points 𝔊.F.K) {u μ} (h : (G.chain (𝔊.disc 𝔊.k) u μ u.length)⁻¹ * 𝔊.const _ γ ∈ G.I (𝔊.disc 𝔊.k))
    (lt : 2 * (G.stride * u.length) < 𝔊.r) : ∃ g, Close G 𝔊 (G.stride * u.length) (𝔊.const 𝔊.k γ) g ∧ GeneralLinearGroup.map (Loop.map (frob 𝔊)) g = g ∧
      G.pos (loop 𝔊.k) g = G.pos (𝔊.disc 𝔊.k) (𝔊.const _ γ) ∧ ∃ r, (G.last u r)⁻¹ * g ∈ G.I (loop 𝔊.k) := by
  obtain ⟨⟨g, close, fix, pos⟩, ν, p⟩ := And.intro (exists_fixed_close m) (exists_close_chain_bend G u μ)
  have this (j) (l : j ≤ u.length) : (G.pos (𝔊.disc 𝔊.k) (G.chain (𝔊.disc 𝔊.k) u μ j)).length ≤ j := by
    induction j with
    | zero => simp [G.pos_eq_one _ (one_mem _)]
    | succ j ih =>
      have := ih (by omega)
      rw [G.chain_succ _ _ _ l]
      obtain e | e := G.pos_mul_affineRootSL2 (𝔊.disc 𝔊.k) u[j] (G.chain_mem (𝔊.disc 𝔊.k) u μ j) (μ j) <;> rw [e]
      exacts [by omega, (AffWeyl.length_mul_le ..).trans (by simpa)]
  have := this _ le_rfl
  rw [← G.pos_mul_I _ (G.chain_mem _ _ _ _) h, mul_inv_cancel_left] at this
  replace close := close.mono (Nat.mul_le_mul_left _ this)
  obtain ⟨r, q⟩ := G.exists_gallery (w := u) (G.chain (loop 𝔊.k) u ν) (one_mem _) fun j l => ⟨ν j, 1, one_mem _, by rw [G.chain_succ _ _ _ l, mul_one]⟩
  exact ⟨g, close, fix, pos, r, by simpa [mul_assoc] using mul_mem (q _ le_rfl) (((p 0 u.length).inv.mul close).mem_loop (by omega) (by simpa using h))⟩

end ArthurParameters.Carrier
