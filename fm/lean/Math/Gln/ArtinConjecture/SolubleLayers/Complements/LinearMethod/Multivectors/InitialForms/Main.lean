import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.InitialGaloisForm.InducedComparison.Main
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.RankOne
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
open Filter IsLocalRing Matrix
noncomputable section
namespace ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
open Fam (RotationKernelField rotationKernelField_le RankOneConditions)
open Fam.GalAux
open Lines (inK)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : Fix.Lev D.K} {C A Λ : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CommRing A] [CA.IsCNL A] [PComplete p A] [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]

variable {ι : A →+* C} (pt : IsPoint ι) {V : MatRep D.GK (ZMod p) A} (rep : V.IsRep A T.S) (zero : ∀ (g : D.GK) i j, D.act g j ≠ i → V g i j = 0)
  {z : Place p} (hz : z ∈ T.S \ pPlaces p)
include pt

include rep zero hz

theorem isTrue [NormedAlgebra (PadicAlgCl p) C] [Fam.IsIso D.B] {V₁ : Fam.Values D.B .one} (hV : V₁.Laws) (std : V₁.IsStd) {𝒞 : Fam.Coef p} (i : 𝒞.WW →+* A) [IsLocalHom i]
    (lin : ∀ w (a : PadicAlgCl p), w.1 = algebraMap ℂ_[p] _ a → ι (i w) = algebraMap _ C a) {ψ : Cl (RotationKernelField D).toSubgroup (pPlaces p) →* Aˣ} {hψ}
    {Θ : Bool → (Fam.edge D.B D.K T.S).𝔸 A}
    (sim : Fam.Sim _ (fun t => Fam.induce D.B i (rotationKernelField_le D) ψ hψ (V₁.Θ₁ (RotationKernelField D) 𝒞 (Fam.Ch.res (Fam.br D false) (rotationKernelField_le _)) T.S t)) Θ) (ov : ∀ t, (Θ t).IsOver)
    (corner : ∀ g, V (Subgroup.inclusion (rotationKernelField_le D) g) 0 0 = ψ (toCl _ _ g)) (𝔏 : Locals p) {θ : Bool → _}
    (hθ : ∀ t, θ t =ᶠ[(Fam.edge D.B D.K T.S).near C] (Fam.edge D.B D.K T.S).val ι (Θ t)) : IsTrue D T (V.map ι) 𝔏 θ := fun ξ hξ => by
  have l1 : D.K1 ≤ RotationKernelField D := fun g h => ⟨D.K1_le_K h, (D.mem_K1.1 h).2⟩
  have G := RankOneConditions.ground l1 (rotationKernelField_le D)
  obtain ⟨Y⟩ := RankOneConditions.nonempty D.B 𝒞 G.mu
  let η := ψ.comp (Cl.map le_rfl T.2.pPlaces_subset).toMonoidHom
  replace corner (g) : V ((sites D).inc g) 0 0 = η (toCl _ _ g) := (corner g).trans (by simp [η])
  obtain ⟨χ₀, e⟩ := exists_char p pt η fun _ => hψ _
  obtain ⟨W, hW⟩ := exists_vertices D
  have pt₁ := pt.comp i
  choose ε d hol ne rows using fun b => (hW b).rows (norm_toCl (T := T)) (χ₀ := χ₀) ((Edge.tendsto_mul _ χ₀).comp
    (((Fam.isHom_map D.B (rotationKernelField_le D) (subset_refl T.S)).tendsto (C := C)).comp ((Fix.isHom_ofCl D.B T).tendsto (C := C)))) (ρ := V.map ι)
    (fun g i j a => (congrArg ι (zero g i j a)).trans ι.map_zero) (fun g => (congrArg ι (corner g)).trans (e _)) (hξ b) (𝔏.Bd b.1.K)
    (Y.H (W b) _ (toCl _ T.S)) pt₁ fun a => lin _ _ (Y.coe_j a)
  let l (t) : Idx D ≃ Σ w : D.B.PrimesAboveP (RotationKernelField D), cmType w.K t := W.sigmaCongr (ε · t)
  have hr := RankOneConditions.isRep (K := RotationKernelField D) (S := T.S) 𝒞.WW (s := 1) continuous_const fun _ _ _ _ => rfl
  obtain ⟨Δ, h⟩ := ArtinSoluble.C.Gal.exists_isGal (ι := Idx D) (by rw [Fintype.card_congr (l true), RankOneConditions.card]; exact RankOneConditions.defect D.B hz) hr
  obtain ⟨X, hX⟩ := exists_form pt rep zero hz i η (fun _ => hψ _) corner e hr (fun g => by simp) h
  let Ξ : Fam.Xi₁ D.B (RotationKernelField D) T.S 𝒞 (Fam.Ch.res (Fam.br D false) (rotationKernelField_le _)) := ⟨Y.Fr, Y.D, Y.j, Y.coe_j, fun v => Y.H v _ _, 1,
    ⟨fun _ => one_pow _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl, 1, fun _ => Int.cast_one.symm, fun _ => Int.cast_one.symm, Idx D, l, Δ, z, hz, h⟩
  obtain ⟨u, hu⟩ := std.rankOne_mul G (Fam.isPadicAvatar_triv D.B _ 𝒞)
    (hV.hasΘ_lim (S := T.S) (Fam.isLim_triv D.B (RotationKernelField D) 𝒞) ((Fam.isFix_branchCharacter D false).res (rotationKernelField_le D)) fun _ => one_mem _) Ξ
  have has (t) : Has (ι.comp i) (Ξ.val t) _ := HasChain₂.app pt₁ (α := Idx D)
    (fun k => (hasC _ ((Y.H (W k.1) _ (toCl _ T.S)).over_c (ε k.1 (!t) k.2).1)).mapDomain fun s => (D.B.loc (RotationKernelField D) (W k.1).emb s).1) fun g => has_ev _ pt₁ (Δ g)
  replace has := (has_ev _ pt₁ u.1).mul pt₁ ((has true).mul pt₁ (has false))
  rw [← hu] at has
  obtain ⟨c, c0, val⟩ := val_prod pt i ov sim e has
  refine ⟨X, _, holOn_mul (((Chars.Hol.const c).mul ((pt₁.hol_ev u.1).affine χ₀ (norm T))).holOn _) (holOn_prod hol), fun χ o =>
    mul_ne_zero (mul_ne_zero c0 (u.isUnit.map (pt₁.evHom (χ₀ * χ.comp (norm T)))).ne_zero) (Finset.prod_ne_zero_iff.2 fun b _ => ne b χ (o b)), ?_⟩
  filter_upwards [val, eventually_all.2 rows, ((Fix.isHom_ofCl D.B T).tendsto (C := C)).eventually (eventually_all.2 hθ)] with χ val rows hθ
  choose Q det hQ using rows
  let R (t) (k : Idx D) := Finsupp.linearCombination C (fun g => X.u χ ((sites D).inc (D.B.loc (RotationKernelField D) (W k.1).emb g)) 0)
    (chainAt (ι.comp i) ((Y.H (W k.1) _ (toCl _ T.S)).c (ε k.1 t k.2).1) (χ₀ * χ.comp (norm T)))
  refine ⟨fun b σ => ∑ j, Q b σ j • R (side σ) ⟨b, j⟩, fun x hx b => (hQ b _ (cocycle X hx)).trans ?_, ?_⟩
  · simp only [R, Finsupp.linearCombination_apply, Finsupp.sum, sum_dotProduct, smul_dotProduct, smul_eq_mul, mulVec]
  simp only [IsPoint.evHom_apply, ArtinSoluble.C.Gal.app_det (fun g => X.u χ ((sites D).inc (inK _ g)) 0) (hX χ), Finsupp.linearCombination_mapDomain,
    Function.comp_def, Lines.inK_coe, ← hθ] at val
  change _ = _ * (_ * (((X.B χ).fromRows (of (R false))).det * ((X.B χ).fromRows (of (R true))).det)) at val
  simp only [(enum_bijective _).2]
  refine val.trans (.trans ?_ (congrArg _ (Finset.prod_congr rfl fun t _ => (det_rows (X.B χ) (fun b => of fun j => Q b (enum _ t j)) (R t)).symm)))
  rw [Finset.prod_mul_distrib, Finset.prod_comm, mul_assoc (c * _), ← mul_assoc (∏ b, d b χ), ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun b _ => det b, Fintype.prod_bool]
  ring

end ArtinSoluble.L.Multivectors.SeedGaloisForm.Tr
