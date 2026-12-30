import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.InducedComparison.CocycleCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ContinuousCocycles
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Charpoly
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open Filter IsLocalRing Matrix
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
open Fam (RotationKernelField rotationKernelField_le RankOneConditions)
open Fam.GalAux
open Lines (inK)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : Fix.Lev D.K} {C A Λ : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CommRing A] [CA.IsCNL A] [PComplete p A] [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

theorem det_rows {n V : Type} {I : V → Type} [Fintype n] [DecidableEq n] [Fintype V] [DecidableEq V] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
    (B : Matrix n (n ⊕ Sigma I) C) (P : ∀ v, Matrix (I v) (I v) C) (R : Sigma I → n ⊕ Sigma I → C) :
    (B.fromRows (of fun k : Sigma I => ∑ i, P k.1 k.2 i • R ⟨k.1, i⟩)).det = (∏ v, (P v).det) * (B.fromRows (of R)).det := by
  have := det_mul (fromBlocks (1 : Matrix n n C) 0 0 (blockDiagonal' P)) (B.fromRows (of R))
  rw [det_fromBlocks_zero₂₁, det_one, one_mul, Selmer.det_blockDiagonal', fromBlocks_mul_fromRows] at this
  rw [← this]; congr 2
  · simp
  ext ⟨v, i⟩ j
  rw [Matrix.zero_mul, zero_add, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single v fun u n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]
  simp

theorem det_map {R n n' I : Type} [CommRing R] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype I] [DecidableEq I] (f : R →+* C) (m : n' ≃ n)
    {B : Matrix n (n ⊕ I) R} {U U' : I → n ⊕ I → R} {d} (e : d = (B.fromRows (of U)).det) (h : ∀ k, U' k = U k) :
    f d = (((B.submatrix m (m.sumCongr (.refl I))).map f).fromRows (of fun k j => f (U' k (m.sumCongr (.refl I) j)))).det := by
  rw [e, funext h, f.map_det, ← det_submatrix_equiv_self (m.sumCongr (.refl I))]
  refine congrArg det ?_
  ext (k | k) j <;> rfl

variable (T) in
def norm : Cl (RotationKernelField D).toSubgroup T.S →ₜ* Torus D.K.toSubgroup T.S := (Torus.ofCl _ _).comp (Cl.map (K := D.K.toSubgroup) (rotationKernelField_le D) (subset_refl T.S))

theorem norm_toCl (g) : norm T (toCl _ _ g) = toTorus _ _ ((sites D).inc g) := by simp [norm]

theorem cocycle {ρ₀ : D.GK → Matrix (ZMod p) (ZMod p) C} (X : Form D T ρ₀) {χ x} (h : X.B χ *ᵥ x = 0) :
    (X.u χ · *ᵥ x) ∈ Blk.cocycles fun g => (χ (toTorus _ _ g) : C) • ρ₀ g := by
  let _ := (X.point.evHom χ).toAlgebra
  have b : IsSymbol _ _ _ _ _ := (X.M.presents.base_symbol C C).mapsTo h
  have c := b.cocycle (fun g => (T.2.toIsPrimeSet.diff (isLevel_pPlaces D.K.toSubgroup).stable).stable g g.2) X.M.mem
  rw [show (fun g => (χ (toTorus _ _ g) : C) • ρ₀ g) = X.ρ.base C from funext₃ fun g i j => (X.ev_ρ χ g i j).symm]
  exact ⟨continuous_pi fun i => Crys.continuous_of_isCont (X.point.isPoint_evHom χ) (c.cont.apply i), c.mul⟩

variable {ι : A →+* C} (pt : IsPoint ι) {V : MatRep D.GK (ZMod p) A} (rep : V.IsRep A T.S) (zero : ∀ (g : D.GK) i j, D.act g j ≠ i → V g i j = 0)
  {z : Place p} (hz : z ∈ T.S \ pPlaces p)
include pt

theorem val_prod (i : Λ →+* A) [IsLocalHom i] {ψ : Cl (RotationKernelField D).toSubgroup (pPlaces p) →* Aˣ} {hψ} {Θ₁ : Bool → (Fam.edge D.B (RotationKernelField D) T.S).𝔸 Λ}
    {Θ : Bool → (Fam.edge D.B D.K T.S).𝔸 A} (ov : ∀ t, (Θ t).IsOver) (sim : Fam.Sim _ (fun t => Fam.induce D.B i (rotationKernelField_le D) ψ hψ (Θ₁ t)) Θ)
    {χ₀ : Chars (Cl (RotationKernelField D).toSubgroup T.S) C} (e : ∀ g, ι (ψ (Cl.map le_rfl T.2.pPlaces_subset g)) = χ₀ g) {f} (h : Has (ι.comp i) (Θ₁ true * Θ₁ false) f) :
    ∃ c : C, c ≠ 0 ∧ ∀ᶠ χ : Chars _ C in (T.edge D.B).near C,
      ∏ t, (Fam.edge D.B D.K T.S).val ι (Θ t) (χ.comp (Torus.ofCl _ _)) = c * f (χ₀ * χ.comp (norm T)) := by
  obtain ⟨β, w, hw, hβ⟩ := sim
  have k : Has ι (Fam.induce D.B i (rotationKernelField_le D) ψ hψ (Θ₁ true * Θ₁ false)) fun χ => f (χ₀ * χ.comp (Cl.map (K := D.K.toSubgroup) (rotationKernelField_le D) (subset_refl T.S))) :=
    Has.map pt (Fam.isHom_map D.B (rotationKernelField_le D) (subset_refl T.S)) (.id A)
      ((h.map pt (Edge.isHom_id _) i).twist pt (ψ.comp (Cl.map le_rfl T.2.pPlaces_subset).toMonoidHom) (fun _ => hψ _) e)
  refine ⟨ι w, (w.isUnit.map ι).ne_zero, ((Fix.isHom_ofCl D.B T).tendsto (C := C)).eventually
    ((Has.prod pt .univ fun t => has_val ι (ov t)).eq ((has_ev _ pt (algebraMap A _ w)).mul pt k) ?_) |>.mono fun χ h => h.trans ?_⟩
  · rw [Fintype.prod_bool, hβ, hβ, mul_mul_mul_comm, ← RingHom.map_mul, hw, RingHom.map_mul]
    exact congrArg (· * _) ((Rep.Shear.map_const ..).trans (IsScalarTower.algebraMap_apply A (Iwasawa A (Cl D.K.toSubgroup T.S)) _ _))
  · exact congrArg (· * _) (ev_algebraMap ..)

include rep zero hz

theorem exists_form (i : Λ →+* A) [IsLocalHom i] (η : Cl (RotationKernelField D).toSubgroup T.S →* Aˣ) (hη : ∀ g, (η g : A) - 1 ∈ maximalIdeal A)
    (corner : ∀ g, V ((sites D).inc g) 0 0 = η (toCl _ _ g)) {χ₀ : Chars _ C} (e : ∀ g, ι (η g) = χ₀ g)
    {r : MatRep (RotationKernelField D).toSubgroup Unit (Iwasawa Λ (Cl (RotationKernelField D).toSubgroup T.S))} (hr : r.IsRep (Iwasawa Λ (Cl (RotationKernelField D).toSubgroup T.S)) T.S)
    (er : ∀ g, r g () () = Iwasawa.of Λ (toCl _ T.S g)) {Δ : (Idx D → 𝔾 p) → _}
    (h : ArtinSoluble.C.Gal.IsGal (Iwasawa Λ (Cl (RotationKernelField D).toSubgroup T.S)) r T.S (T.S \ pPlaces p) z Δ) :
    ∃ X : Form D T (V.map ι), ∀ (χ : Chars _ C) g, ev (ι.comp i) (Δ g) (χ₀ * χ.comp (norm T)) =
      ((X.B χ).fromRows (of fun k => X.u χ ((sites D).inc (inK _ (g k))) 0)).det := by
  obtain ⟨J, _, J1, J2⟩ : ∃ J : Iwasawa Λ (Cl (RotationKernelField D).toSubgroup T.S) →+* Iwasawa A (Torus D.K.toSubgroup T.S), IsLocalHom J ∧
      (∀ a (χ : Chars _ C), pt.evHom χ (J a) = ev (ι.comp i) a (χ₀ * χ.comp (norm T))) ∧ ∀ g, J (Iwasawa.of Λ g) = Iwasawa.of A (norm T g) * algebraMap A _ (η g) := by
    refine ⟨(Iwasawa.push A (norm T)).toRingHom.comp ((Edge.twist₀ (p := p) η hη).comp (Iwasawa.mapCoeff _ i)), ⟨fun a u => ?_⟩, fun a χ => ?_, fun g => ?_⟩
    · exact isUnit_of_map_unit (Iwasawa.mapCoeff _ i) _ ((MulEquiv.isUnit_map (F := _ ≃ₐ[A] _) _).1 ((Iwasawa.isLocalHom_push (A := A) _).1 _ u))
    · exact (pt.ev_push ..).trans ((pt.ev_twist _ _ _ _ χ₀ e _ _).trans (ev_mapCoeff ..))
    · simp [mul_comm]
  have ind : Rep.Ind.IsInd (sites D).C (V.twistBy (toTorus D.K.toSubgroup T.S)) (r.map J) :=
    ⟨fun g i j a => by simp [MatRep.twistBy_apply, zero g i j a], fun l => show _ = J (r l () ()) by rw [er, J2, norm_toCl, ← corner]; rfl⟩
  have st := (T.2.toIsPrimeSet.diff (isLevel_pPlaces D.K.toSubgroup).stable).stable
  obtain ⟨n, _, _, B, u, Q, E⟩ := ArtinSoluble.C.Gal.IsDet.map h (Fam.level_up (rotationKernelField_le D) T.S).1.toIsPrimeSet (fun g h => st g h.1) hr J J fun _ => rfl
  obtain ⟨u', Q, eu⟩ := ind.presents T.2.stable st (fun w _ g h => ⟨h.2, (D.mem_K1.1 (D.K1_unram w ⟨h.1, D.K_le_F h.2⟩)).2⟩) Q
  have m := (Fintype.equivFin n).symm
  refine ⟨⟨A, ι, pt, V.twistBy (toTorus D.K.toSubgroup T.S), ?_, fun χ g i j => ?_, ⟨z, hz, _, _, _, Q.reindex m (m.sumCongr (.refl _))⟩⟩, fun χ g => ?_⟩
  · exact (rep.localHom (algebraMap A (Iwasawa A (Torus D.K.toSubgroup T.S)))).twist_cl (χ := (Iwasawa.univChar A _).comp (Torus.ofCl _ _).toMonoidHom)
      ((ArtinSoluble.R.Main.isCont_univChar (p := p)).comp (Torus.ofCl _ _).continuous)
  · rw [MatRep.twistBy_apply, pt.ev_mul, ev_of, ev_algebraMap]; rfl
  · have := det_map (pt.evHom χ) m (E g) fun k => eu (z, inK (RotationKernelField D).toSubgroup (g k) • z)
    exact (J1 (Δ g) χ).symm.trans (this.trans (congrArg det rfl))

end ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
