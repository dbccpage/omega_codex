import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.RigidExponentials
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Banach
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.TateGaloisCohomology
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ElementaryDivisors.CohomologyAtTwist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MinorOrders
open ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

set_option maxHeartbeats 1000000 in
theorem dec {χ : F.G →* Rˣ} {ι : 𝕆 R →+* C.C} (pt : IsPoint ι) {k : ℤ} {m : Emb p u.K → ℤ} (hi : High t m ![k]) (γ : Path 𝒯 t C m)
    {V : MatRep u.K.fixingSubgroup Unit C.C} (o : IsOrd V (fun _ => k)) (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g)))
    {Fr : Blk.Frame u.K} {e} (he : IsExps (𝒯 := 𝒯) t m V Fr (fun _ => k) e) {fs} (hf : IsCoord u (.ofChar χ) (ev pt γ.χ) fs) :
    ∃ (α : Half u → C.C⟦X⟧) (β : Matrix (Fin (2 * hu u)) (Half u) C.C⟦X⟧) (D : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) C.C⟦X⟧)
      (Z : Fin (2 * hu u) → u.K.fixingSubgroup → C.C⟦X⟧), IsUnit D.det ∧
      (Matrix.of fun i a => γ.jet fun χ' => ((fs i).map (ev pt χ')).val (e χ' (rig u t a, ()))) = D * β ∧
      ∀ g a, γ.jet (fun χ' => e χ' (rig u t a, ()) g ()) = γ.jet (fun χ' => (χ' (𝒯.π g) : C.C) * V g () () - 1) * α a + ∑ l, Z l g * β l a := by
  classical
  letI : NormedAlgebra ℚ_[p] C.C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C.C
  set H := 𝒯.hol t C m C.C
  let evH : Chars 𝒯.G C.C → H →+* C.C := fun χ' => (Pi.evalRingHom (fun _ => C.C) χ').comp H.val.toRingHom
  have evH_apply : ∀ χ' (f : H), evH χ' f = f.1 χ' := fun _ _ => rfl
  let jH : H →+* C.C⟦X⟧ := (γ.jetHom C.C).toRingHom
  have layerCorrespondence_jH_apply : ∀ f : H, jH f = γ.jet f.1 := fun _ => rfl
  have jH_zero : ∀ f : H, (∀ χ' ∈ 𝒯.hyp t C m, f.1 χ' = 0) → jH f = 0 := fun f h => by
    rw [layerCorrespondence_jH_apply, γ.jet_congr (g := fun _ => (0 : C.C)) h, γ.jet_const, map_zero]
  have jH_cc : ∀ f : H, PowerSeries.constantCoeff (jH f) = f.1 γ.χ := fun f => γ.jet_zero f.2
  let Fh : Fin (2 * hu u) → u.K.fixingSubgroup × Unit → H := fun i x => ⟨fun χ' => ev pt χ' (fs i x), Torus.holOn_ev pt _⟩
  let Eh : Half u → u.K.fixingSubgroup → H := fun a g => ⟨fun χ' => e χ' (rig u t a, ()) g (), he.hol _ g ()⟩
  let Φh : u.K.fixingSubgroup → H := fun g =>
    ⟨fun χ' => ev pt χ' (atU (RingHom.id _) ((locTw 𝒯.π (cpt (MatRep.ofChar χ) u)) g () ())), Torus.holOn_ev pt _⟩
  have Φh_apply : ∀ g χ', (Φh g).1 χ' = (χ' (𝒯.π g) : C.C) * V g () () := fun g χ' => tw_ev pt hV χ' g
  obtain ⟨z, hz⟩ := hf.indep.indep
  let Zh : Fin (2 * hu u) → u.K.fixingSubgroup → H := fun l g => ⟨fun χ' => ev pt χ' (atU (RingHom.id _) ((z l).1 g ())), Torus.holOn_ev pt _⟩
  let Jh : Matrix (Fin (2 * hu u)) (Half u) H := Matrix.of fun i a => ∑ x ∈ (fs i).support, Fh i x * Eh a x.1
  let Dh : Matrix (Fin (2 * hu u)) (Fin (2 * hu u)) H := Matrix.of fun i l => ∑ x ∈ (fs i).support, Fh i x * Zh l x.1
  let bh : u.K.fixingSubgroup → H := fun g => Φh g - 1
  let ρh : Half u → u.K.fixingSubgroup → H := fun a g => Dh.det * Eh a g - ∑ l, Zh l g * (Dh.adjugate * Jh) l a
  have hn : Module.finrank ℚ_[p] u.K = 2 * hu u := by
    have := CohomologyPosition.BoundarySplittingRank.two_card u.K t; simp only [hu]; omega
  have Fval : ∀ (χ' : Chars 𝒯.G C.C) i (y : u.K.fixingSubgroup → Unit → C.C),
      ((fs i).map (ev pt χ')).val y = ∑ x ∈ (fs i).support, ev pt χ' (fs i x) * y x.1 x.2 := by
    intro χ' i y
    simp only [Form.val, Form.map]
    rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _)]
    rfl
  have Ly0 : ∀ i a, ∑ x ∈ (fs i).support, Fh i x * ρh a x.1 = 0 := by
    intro i a
    have gen : ∀ W : Matrix (Fin (2 * hu u)) (Half u) H,
        ∑ x ∈ (fs i).support, Fh i x * (Dh.det * Eh a x.1 - ∑ l, Zh l x.1 * W l a) = Dh.det * Jh i a - (Dh * W) i a := by
      intro W
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Matrix.mul_apply, Jh, Dh, Matrix.of_apply, Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun x _ => by ring
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x _ => by ring
    rw [show (∑ x ∈ (fs i).support, Fh i x * ρh a x.1) = _ from gen (Dh.adjugate * Jh), ← Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul, sub_self]
  have Lb0 : ∀ χ' i, ∑ x ∈ (fs i).support, ev pt χ' (fs i x) * (bh x.1).1 χ' = 0 := by
    intro χ' i
    have c0 := congrArg (ev pt χ') (hf.cycle i (fun _ => 1))
    rw [map_zero, ← val_map, Fval] at c0
    rw [← c0]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp [bh, Φh, Matrix.mulVec, dotProduct, Matrix.map_apply]
  have zmem : ∀ χ' l, (fun g (_ : Unit) => (Zh l g).1 χ') ∈ Blk.cocycles ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat (phi (𝒯 := 𝒯) o.cont χ')) := by
    intro χ' l
    have hpt : IsPoint (atU (R := R) (𝒯 := 𝒯) (ev pt χ')) := (pt.isPoint_evHom χ').comp _
    refine Blk.BlockBundleRank.EulerCharacteristicDuality.mem_mat.2 ⟨CohomologyPosition.GeneratorProjection.cont hpt (z l).2.cont (LinearMap.proj ()), fun a b => ?_⟩
    have m1 := congrFun ((z l).2.mul a b) ()
    simp only [Pi.add_apply] at m1
    show ev pt χ' (atU (RingHom.id _) ((z l).1 (a * b) ())) = ev pt χ' (atU (RingHom.id _) ((z l).1 a ())) +
      phi (𝒯 := 𝒯) o.cont χ' a * ev pt χ' (atU (RingHom.id _) ((z l).1 b ()))
    rw [m1, map_add, map_add, phi_apply, ← tw_ev pt hV χ' a, ← map_mul, ← map_mul]
    congr 3
    simp [MatRep.lin, MatRep.tensor, Matrix.mulVec, dotProduct]
  have emem : ∀ χ' ∈ 𝒯.hyp t C m, ∀ a, (fun g (_ : Unit) => (Eh a g).1 χ') ∈ Blk.cocycles ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat (phi (𝒯 := 𝒯) o.cont χ')) := by
    intro χ' hχ a
    have h1 := (he.pos χ' hχ (rig u t a, ())).1
    have hfun : (fun g => (χ' (𝒯.π g) : C.C) • V g) = ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat (phi (𝒯 := 𝒯) o.cont χ')) := by
      funext g; ext i j; cases i; cases j
      simp [phi_apply, Blk.BlockBundleRank.EulerCharacteristicDuality.mat]
      rfl
    rw [hfun] at h1
    exact h1
  have bmem : ∀ χ', (fun g (_ : Unit) => (bh g).1 χ') ∈ Blk.cocycles ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat (phi (𝒯 := 𝒯) o.cont χ')) := by
    intro χ'
    have e1 : (fun g (_ : Unit) => (bh g).1 χ') = fun g _ => phi (𝒯 := 𝒯) o.cont χ' g - 1 := by
      funext g x; simp [bh, Φh_apply, phi_apply]
    rw [e1]
    refine Blk.BlockBundleRank.EulerCharacteristicDuality.mem_mat.2 ⟨((phi (𝒯 := 𝒯) o.cont χ').continuous.sub continuous_const), fun a b => ?_⟩
    rw [map_mul]; ring
  have pw : ∀ χ' ∈ 𝒯.hyp t C m, ∀ a g g₀, (Dh.det * (ρh a g * bh g₀ - ρh a g₀ * bh g)).1 χ' = 0 := by
    intro χ' hχ a g g₀
    rw [← evH_apply, map_mul, map_sub, map_mul, map_mul]
    by_cases hΔ : evH χ' Dh.det = 0
    · rw [hΔ, zero_mul]
    refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    let L : (u.K.fixingSubgroup → Unit → C.C) →ₗ[C.C] (Fin (2 * hu u) → C.C) := LinearMap.pi fun i => CohomologyPosition.GeneratorProjection.pair ((fs i).map (ev pt χ'))
    have L_apply : ∀ y i, L y i = ∑ x ∈ (fs i).support, ev pt χ' (fs i x) * y x.1 x.2 := fun y i => by
      rw [← Fval, CohomologyPosition.GeneratorProjection.val_eq]; rfl
    have hD : IsUnit (Matrix.of fun i l => L (fun (g : u.K.fixingSubgroup) (_ : Unit) => (Zh l g).1 χ') i).det := by
      have e : (Matrix.of fun i l => L (fun (g : u.K.fixingSubgroup) (_ : Unit) => (Zh l g).1 χ') i) = (evH χ').mapMatrix Dh := by
        ext i l
        rw [Matrix.of_apply, L_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
        simp only [Dh, Matrix.of_apply, map_sum, map_mul]
        rfl
      rw [e, ← RingHom.map_det]
      exact isUnit_iff_ne_zero.2 hΔ
    have hy : (fun (g : u.K.fixingSubgroup) (_ : Unit) => (ρh a g).1 χ') ∈ Blk.cocycles ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat (phi (𝒯 := 𝒯) o.cont χ')) := by
      have e : (fun (g : u.K.fixingSubgroup) (_ : Unit) => (ρh a g).1 χ') = evH χ' Dh.det • (fun (g : u.K.fixingSubgroup) (_ : Unit) => (Eh a g).1 χ') -
          ∑ l, evH χ' ((Dh.adjugate * Jh) l a) • (fun (g : u.K.fixingSubgroup) (_ : Unit) => (Zh l g).1 χ') := by
        funext g x
        simp only [ρh, ← evH_apply, map_sub, map_mul, map_sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        congr 1
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [e]
      exact sub_mem (Submodule.smul_mem _ _ (emem χ' hχ a)) (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (zmem χ' l))
    have Ly : L (fun (g : u.K.fixingSubgroup) (_ : Unit) => (ρh a g).1 χ') = 0 := by
      funext i
      rw [L_apply, Pi.zero_apply, ← map_zero (evH χ'), ← Ly0 i a, map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul]; rfl
    have Lb : L (fun (g : u.K.fixingSubgroup) (_ : Unit) => (bh g).1 χ') = 0 := by
      funext i
      rw [L_apply]; exact Lb0 χ' i
    have key := key_point (C := C) (phi (𝒯 := 𝒯) o.cont χ') (phi_ne hi o hχ).1 hn L (fun l (g : u.K.fixingSubgroup) (_ : Unit) => (Zh l g).1 χ') (zmem χ') hD
      (y := fun (g : u.K.fixingSubgroup) (_ : Unit) => (ρh a g).1 χ') (b := fun (g : u.K.fixingSubgroup) (_ : Unit) => (bh g).1 χ') hy (bmem χ') Ly Lb g g₀
    simpa only [evH_apply] using key
  have hjz : ∀ a g g₀, jH (Dh.det * (ρh a g * bh g₀ - ρh a g₀ * bh g)) = 0 := fun a g g₀ => jH_zero _ fun χ' hχ => pw χ' hχ a g g₀
  set D := Dh.map jH with hDdef
  set Jm := Jh.map jH with hJdef
  have hΔ : IsUnit D.det := by
    rw [hDdef, ← RingHom.mapMatrix_apply, ← RingHom.map_det, PowerSeries.isUnit_iff_constantCoeff, jH_cc]
    have e : (Dh.det).1 γ.χ = (Matrix.of fun i k =>
        Form.on (atU (ev pt γ.χ)) (locTw 𝒯.π (cpt (MatRep.ofChar χ) u)) (Form.map (ev pt γ.χ) (fs i)) (z k)).det := by
      rw [← evH_apply, RingHom.map_det]
      congr 1
      ext i l
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Form.on, Fval]
      simp only [Dh, Matrix.of_apply, map_sum, map_mul]
      rfl
    rw [e]; exact hz
  obtain ⟨g₀, hg₀⟩ := (phi_ne hi o γ.mem_hyp).2
  have hb₀ : IsUnit (jH (bh g₀)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, jH_cc, isUnit_iff_ne_zero]
    show (Φh g₀).1 γ.χ - 1 ≠ 0
    rw [Φh_apply]; exact sub_ne_zero.2 hg₀
  have hρ : ∀ a g, jH (ρh a g) * jH (bh g₀) = jH (ρh a g₀) * jH (bh g) := by
    intro a g
    have h1 := hjz a g g₀
    rw [map_mul, map_sub, map_mul, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, ← hDdef] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hΔ.ne_zero)
  have hρ' : ∀ a g, jH (ρh a g) = D.det * jH (Eh a g) - ∑ l, jH (Zh l g) * (D.adjugate * Jm) l a := by
    intro a g
    simp only [ρh, map_sub, map_mul, map_sum, RingHom.map_det, RingHom.mapMatrix_apply, ← hDdef]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [hDdef, hJdef, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, ← Matrix.map_mul]; rfl
  obtain ⟨uΔ, huΔ⟩ := hΔ
  obtain ⟨ub, hub⟩ := hb₀
  refine ⟨fun a => (↑uΔ⁻¹ : C.C⟦X⟧) * (jH (ρh a g₀) * ↑ub⁻¹), (↑uΔ⁻¹ : C.C⟦X⟧) • (D.adjugate * Jm), D, fun l g => jH (Zh l g), huΔ ▸ uΔ.isUnit, ?_, ?_⟩
  · have hJ : (Matrix.of fun i a => γ.jet fun χ' => ((fs i).map (ev pt χ')).val (e χ' (rig u t a, ()))) = Jm := by
      refine Matrix.ext fun i a => ?_
      rw [Matrix.of_apply, hJdef, Matrix.map_apply, layerCorrespondence_jH_apply]
      congr 1
      funext χ'
      rw [Fval, ← evH_apply]
      show _ = evH χ' (∑ x ∈ (fs i).support, Fh i x * Eh a x.1)
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_mul]; rfl
    rw [hJ, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← huΔ, Units.inv_mul, one_smul]
  · intro g a
    have hbg : γ.jet (fun χ' => (χ' (𝒯.π g) : C.C) * V g () () - 1) = jH (bh g) := by
      rw [layerCorrespondence_jH_apply]; congr 1; funext χ'
      show _ = (Φh g).1 χ' - 1
      rw [Φh_apply]
    have hEg : γ.jet (fun χ' => e χ' (rig u t a, ()) g ()) = jH (Eh a g) := rfl
    rw [hbg, hEg]
    have h1 := hρ a g
    have h2 := hρ' a g
    simp only [Matrix.smul_apply, smul_eq_mul]
    have h3 : jH (ρh a g) = jH (bh g) * (jH (ρh a g₀) * ↑ub⁻¹) := by
      rw [← hub] at h1
      rw [← mul_assoc, mul_comm (jH (bh g)), ← h1, mul_assoc, Units.mul_inv, mul_one]
    rw [← huΔ] at h2
    have h4 : jH (Eh a g) = ↑uΔ⁻¹ * (jH (ρh a g) + ∑ l, jH (Zh l g) * (D.adjugate * Jm) l a) := by
      rw [h2, sub_add_cancel, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h4, h3, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun l _ => by ring

end ArtinAllFieldsProofs.MinorOrders
