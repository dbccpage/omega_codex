import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.TwoVariables.CosetParts
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.MatrixCoefficients.PatchedHomology.TrivialZeros
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Support
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ReferenceFunction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.TwistRetraction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SenTheory.Circle
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinAllFields.EF.Op (mu)
open ArtinAllFields.EF.MC (𝕆)
open scoped ArtinAllFields.EF.MC
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R]

namespace ArtinAllFields.EF.An.Diag
open Iwasawa Two.Aux
variable {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒯 : Torus K} {F : Model 𝔈 K} {η : 𝒯.G →* Rˣ} (hη : ∀ g, (η g).val - 1 ∈ maximalIdeal R) {s : Bool} {φ : GL (Fin N) K → R}

private theorem unit_near {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A] {x y : A} (u : IsUnit y) (h : x - y ∈ I) : IsUnit x :=
  (isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)).1 _ (Ideal.Quotient.eq.2 h ▸ u.map _)

set_option maxHeartbeats 500000 in
theorem exists_twTwo {Θ} (x : 𝒯.Ext F s φ Θ) : ∃ Φ : Two 𝒯.E R →+* Two 𝒯.E R, (∀ y, MC.tw η (x.m.mc y) = x.m.mc (Φ y)) ∧
    ∀ y, x.m.edge (Φ y) = 𝒯.E.twist _ (small_map hη (algebraMap R (𝕆 R))) (x.m.edge y) := by
  have s₁ := small_map hη (algebraMap R (𝕆 R))
  have : IsLocalHom (PowerSeries.C (R := R)) := ⟨fun a u => by simpa using u.map PowerSeries.constantCoeff⟩
  have s₂ := small_map hη (PowerSeries.C (R := R))
  obtain ⟨τ, a, b⟩ : ∃ τ : MC.𝕀 R 𝒯.G →+* MC.𝕀 R 𝒯.G, (∀ a : PowerSeries R, τ (algebraMap _ _ a) = algebraMap _ _ a) ∧ ∀ g, τ (of _ g) = algebraMap _ _ (PowerSeries.C (η g).1) * of _ g :=
    ⟨Edge.twist₀ _ s₂, by simp, by simp⟩
  have e₁ := Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p _) (F := (MC.inc R 𝒯.G).comp τ) (F' := (MC.tw η).comp (MC.inc R 𝒯.G))
    (by simpa [tw_eq hη, MC.inc] using s₁) (by simp [tw_eq hη, MC.inc, a]) (by simp [tw_eq hη, MC.inc, b])
  have e₂ := Edge.iwasawa_hom_ext _ (PComplete.mem_maximalIdeal p _) (F := (tw R 𝒯.d).comp τ) (F' := τ.comp (tw R 𝒯.d))
    (fun g => by simpa [tw_of, a, b, mul_sub] using add_mem (Ideal.mul_mem_left _ (MC.onePow R (𝒯.d g)).1 (s₂ g)) (onePow_mem R (𝒯.d g)))
    (by simp [a, tw_alg]) (by simp [a, b, tw_alg, tw_of, mul_left_comm])
  simp only [RingHom.comp_apply] at e₁ e₂
  have key (g) : τ (of _ g) - of _ g ∈ diagonalIdeal 𝒯.E R := by
    have : algebraMap (PowerSeries R) _ (.C ((η g).1 - 1)) ∈ diagonalIdeal 𝒯.E R := Ideal.mem_sup_left (Ideal.mem_map_of_mem (algebraMap R _) (hη g))
    simpa only [b, map_sub, map_one, sub_mul, one_mul] using Ideal.mul_mem_right (of _ g) _ this
  have le : diagonalIdeal 𝒯.E R ≤ (diagonalIdeal 𝒯.E R).comap τ := sup_le (Ideal.map_le_iff_le_comap.2 fun r m => by
    rw [Ideal.mem_comap, Ideal.mem_comap, show τ (algebraMap R _ r) = algebraMap R _ r from a (.C r)]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m))
    (augIdeal_le.2 fun g m => Ideal.mem_comap.2 (by simpa using add_mem (key g) (Ideal.mem_sup_right (of_sub_one_mem_augIdeal m))))
  obtain ⟨Φ, h⟩ : ∃ Φ : Two 𝒯.E R →+* Two 𝒯.E R, ∀ a, Φ (Two.of _ _ a) = Two.of _ _ (τ a) :=
    Bdry.exists_lift (I := diagonalIdeal 𝒯.E R) (T := elt 𝒯.E R) ((diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R)) ((Two.of 𝒯.E R).comp τ) (Ideal.map_le_iff_le_comap.2 fun _ m => Ideal.mem_map_of_mem _ (le m))
      (unit_near ((diagonalIdeal 𝒯.E R).map (Two.of 𝒯.E R)) (isUnit_of_elt 𝒯 R) (by
        rw [RingHom.comp_apply, ← map_sub]
        exact Ideal.mem_map_of_mem _ (by simpa [elt, a, mul_sub] using Ideal.mul_mem_left _ (algebraMap (PowerSeries R) _ .X) (key 𝒯.E.γ))))
  replace le {B : Type} [CommRing B] {φ : MC.𝕀 R 𝒯.G →+* B} {J} (h : (diagonalIdeal 𝒯.E R).map φ ≤ J) : (diagonalIdeal 𝒯.E R).map (φ.comp τ) ≤ J := by
    rw [← Ideal.map_map]; exact (Ideal.map_mono (Ideal.map_le_iff_le_comap.2 le)).trans h
  have k₁ (a) : MC.tw η (x.m.mc (Two.of _ _ a)) = MC.inc R _ (tw R 𝒯.d (τ a)) := by rw [mc_of, e₂, e₁]
  have k₂ (a) : 𝒯.E.twist _ s₁ (x.m.edge (Two.of _ _ a)) = algebraMap _ _ (MC.inc R _ (τ a)) := by rw [x.m.edge_of, (𝒯.E.extends_twist _ s₁).eq, e₁, tw_eq hη]; rfl
  exact ⟨Φ, hom_eq (T := elt 𝒯.E R) (le (map_mc R 𝒯.d_eq)) ((MC.tw η).comp x.m.mc) (x.m.mc.comp Φ) k₁ (fun a => (congrArg x.m.mc (h a)).trans (x.m.mc_of _)),
    hom_eq (T := elt 𝒯.E R) (le (map_edge 𝒯.E R).le) (x.m.edge.comp Φ) ((𝒯.E.twist _ s₁).comp x.m.edge) (fun a => (congrArg x.m.edge (h a)).trans (x.m.edge_of _)) k₂⟩

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 600000 in
open ContinuationRules in
theorem exists_ext_twf {Θ} (x : 𝒯.Ext F s φ Θ) (z : 𝒯.Ext F s (twistByDetCharacter 𝒯.S φ η) 0) (hφ : EF.Op.IsCont (maximalIdeal R) φ) {α} (un : IsUnit (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α)) :
    ∃ y : 𝒯.Ext F s (twistByDetCharacter 𝒯.S φ η) (MC.tw η Θ), letI τ := 𝒯.E.twist _ (small_map hη (algebraMap R (𝕆 R)))
      y.m.edge y.θ * τ (𝒯.E.spec (algebraMap R _) (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α)) =
        τ (x.m.edge x.θ) * 𝒯.E.spec (algebraMap R _) (mu F s 𝒯.S R (algebraMap R _ ∘ twistByDetCharacter 𝒯.S φ η) α) := by
  obtain ⟨Φ, a, b⟩ := exists_twTwo hη x
  have sh := MC.ExplicitLocalUnit.sh_tw (p := p) hη
  have e : MC.tw η (𝒯.atInf x.m (EF.Op.meas F s 𝒯.S R α) φ (·.det)) = 𝒯.atInf z.m (EF.Op.meas F s 𝒯.S R α) (twistByDetCharacter 𝒯.S φ η) (·.det) := by
    rw [maps_eq z.m x.m, atInf_eq, atInf_eq, EF.Op.map_adic (J := maximalIdeal _)]
    · simp only [RingHom.comp_apply, Function.comp_apply, map_mul, sh.alg, sh.grp, twistByDetCharacter]
      exact congrArg _ (funext fun _ => by ring)
    · exact dist_map ((EF.Op.isMeas F s N 𝒯.S R).dist α) _
    · exact isCont_twist ((hφ.map (algebraMap R (𝕆 R)) (map_nonunit _)).map (algebraMap _ (MC.𝔸 R 𝒯.G)) (map_nonunit _)) (univChar _ _) (of_mem (p := p) _)
        Matrix.GeneralLinearGroup.continuous_det
    · exact fun _ m u => m (sh.loc.1 _ u)
  rw [x.vec, z.vec, maps_eq z.m x.m, map_mul, a] at e
  obtain ⟨w, one⟩ := ((un.map x.m.here).map Φ).exists_right_inv
  simp only [← x.m.edge_here 𝒯.d_eq, ← b]
  generalize Φ (x.m.here (mu F s 𝒯.S R (algebraMap R _ ∘ φ) α)) = m, x.m.here (mu F s 𝒯.S R (algebraMap R _ ∘ twistByDetCharacter 𝒯.S φ η) α) = m' at e one ⊢
  refine ⟨⟨z.m, m' * (w * Φ x.θ), z.u, z.unit, z.supp, z.vec, (congrArg _ x.eq).trans ?_⟩, ?_⟩
  · rw [maps_eq z.m x.m, map_mul, a, map_mul, ← mul_assoc, ← e, mul_assoc, ← map_mul, ← mul_assoc, one, one_mul]
  · dsimp only
    rw [maps_eq z.m x.m, ← x.m.edge.map_mul, ← x.m.edge.map_mul]
    exact congrArg x.m.edge (by linear_combination m' * Φ x.θ * one)
end ArtinAllFields.EF.An.Diag

namespace ArtinAllFields.EF.Companions₂.TwistedExactFormula
open scoped An
open ArtinSoluble.L.Blk (weilToGalois recip)
open An (ref)
open An.ContinuationRules (twistByDetCharacter)
variable {E : ImagQuad p} {B : L.Base p} {F : Fld E} [B.Over F.G] {t : Bool} {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K} {M : Model 𝔈 u.K} {δ : 𝒯.G →* Rˣ} {k : ℤ}

theorem twistFun_ref_zero_eq_ref (wt : ∀ s : Blk.weil u.K, Blk.deg s.1 = 0 → (δ (𝒯.π (weilToGalois s))).1 = padicIntHom p R ↑(MC.fixingCyclotomicCharacter (weilToGalois s) ^ k)) : twistByDetCharacter 𝒯.S (ref R ![0]) δ = ref R ![k] := by
  ext g
  by_cases m : g ∈ An.iwahoriSubgroup₈ u.K 1; swap; · simp [twistByDetCharacter, ref, m]
  obtain ⟨w, e⟩ := Blk.recip_surjective g.det⁻¹
  have r (k : ℤ) : ref R ![k] g = (An.Find.cyc R w ^ k).1 := by
    rw [← An.Find.cycPow_cyc, e, ← map_inv, Matrix.GeneralLinearGroup.val_det_apply, ref, if_pos m, Fin.prod_univ_one]
    exact congrArg _ (congrArg₂ _ (by simp) rfl)
  rw [twistByDetCharacter, r, r, ← map_inv 𝒯.S.π, ← e, 𝒯.π_recip, wt w ((Blk.Sen.norm_recip_eq_one w).1 (by rw [e, Units.val_inv_eq_inv_val, norm_inv, inv_eq_one]; exact (An.mem_iwahori_iff₆.1 m).1.2)),
    zpow_zero, Units.val_one, mul_one, An.Find.cyc, ← MonoidHom.map_zpow (Units.map ((algebraMap (Z2 p) R).comp Vec.toUnramifiedQuadraticIntegers).toMonoidHom), ← padicIntHom_unique ((algebraMap (Z2 p) R).comp Vec.toUnramifiedQuadraticIntegers)]
  rfl

theorem exists_down {χ : u.K.fixingSubgroup →* Rˣ} {ε : 𝒯.G →* (𝕆 R)ˣ} (h : ∀ g, (ε (𝒯.π g)).1 = algebraMap R _ (χ g)) :
    ∃ δ : 𝒯.G →* Rˣ, ε = (Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp δ ∧ ∀ g, δ (𝒯.π g) = χ g := by
  have inj : Function.Injective (algebraMap R (𝕆 R)) := Function.LeftInverse.injective (g := MC.𝕆.coeff 0) fun r => (MC.BoundaryRing₂.coeffOf 0 (.C r)).trans (by simp)
  obtain ⟨δ, e⟩ : ∃ δ : 𝒯.G →* Rˣ, ∀ g, δ (𝒯.π g) = χ g := ⟨𝒯.π.toMonoidHom.liftOfSurjective 𝒯.onto
    ⟨χ, fun g (m : 𝒯.π g = 1) => Units.ext (inj (by simp [← h, m]))⟩, fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g⟩
  exact ⟨δ, MonoidHom.ext (𝒯.onto.forall.2 fun g => Units.ext (by simp [h, e])), e⟩

theorem map_mu (k α) : Edge.map 𝒯.hom (.id _) (𝒯.E₀.spec (algebraMap R (𝕆 R)) (mu M t 𝒯.S₀ R (algebraMap R _ ∘ ref R ![k]) α)) =
    mu M t 𝒯.S (𝕆 R) (algebraMap (𝕆 R) _ ∘ ref (𝕆 R) ![k]) α := by
  have key {Λ : Type} [CommRing Λ] [IsCNL Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] {E'} (S : Vec.Site u.K E') (h : 𝒯.E₀.IsHom E' (.id _)) (e : 𝒯.S₀.π = S.π) (j : Λ →+* 𝕆 R)
      [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ _ z) = algebraMap _ _ z) :
      Edge.map h j (mu M t 𝒯.S₀ Λ (algebraMap Λ _ ∘ ref Λ ![k]) α) = mu M t S (𝕆 R) (algebraMap (𝕆 R) _ ∘ ref (𝕆 R) ![k]) α := by
    rw [An.map_mu (S' := S) h (fun z _ => DFunLike.congr_fun e z) j hj (An.MeasureScalarRules.cont_algebraMap (An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := Λ) (Subsingleton.strictAnti (α := Fin 1) _)).cont)
      ((Function.support_comp_subset (map_zero _) _).trans An.ContinuationRules.support_reference_subset), ← An.ContinuationRules.comp_reference hj]
    exact congrArg (mu M t S _ · α) (funext fun g => ((Edge.extends_map j h).eq (algebraMap Λ _ _)).trans (by simp; rfl))
  rw [Edge.spec, key 𝒯.S₀ _ rfl (algebraMap R (𝕆 R)) fun _ => rfl, key 𝒯.S 𝒯.hom 𝒯.π₀ (.id (𝕆 R)) fun _ => rfl]

set_option maxHeartbeats 500000 in
theorem exists_twist (sm : ∀ g, (δ g).1 - 1 ∈ maximalIdeal R) (tf : twistByDetCharacter 𝒯.S (ref R ![0]) δ = ref R ![k]) {j : C.Rec.CompletedUnramifiedIntegers p u.K →+* R} {c : MC.Half u × Unit → _} {β}
    (ex : IsExact (𝒯 := 𝒯) t (baseCoefficientHom j) M 1 0 c β) : ∃ (c' : MC.Half u × Unit → _) (β' : _), IsExact t (baseCoefficientHom j) M ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp δ) k c' β' ∧
    ∀ {X T : F.Lev} (r : Retr 𝒯 X T) (x : MatRep F.G Unit R) (Θ : MC.𝔸 R T.LevelClassGroup),
      (∃ (e : 𝒯.an.Ext M t (ref R ![0]) (MC.tw δ⁻¹ (Iwasawa.push _ r.φ Θ))) (a : (Iwasawa (𝕆 R) 𝒯.G)ˣ),
        (Edge.map 𝒯.hom (.id _) (e.m.edge e.θ) : 𝒯.E.𝔸 (𝕆 R)) = a • (β * r.xi t j x ((algebraMap _ _).comp (MC.tw δ⁻¹)) c)) →
      Nonempty (𝒯.an.Ext M t (ref R ![k]) (Iwasawa.push _ r.φ Θ)) ∧ ∃ e : (Iwasawa (𝕆 R) 𝒯.G)ˣ, r.edge t M ![k] Θ = e • (β' * r.xi t j x (algebraMap _ _) c') := by
  have s₁ := An.Diag.small_map (𝒯 := 𝒯.an) sm (algebraMap R (𝕆 R))
  have an (k : ℤ) : StrictAnti ![k] := Subsingleton.strictAnti (α := Fin 1) _
  obtain ⟨_, ⟨v, rfl⟩, ev⟩ := (An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := 𝕆 R) (an 0)).exists_twist t 𝒯.S s₁
  rw [show twistByDetCharacter 𝒯.S (ref (𝕆 R) ![0]) ((Units.map (algebraMap R (𝕆 R)).toMonoidHom).comp δ) = ref (𝕆 R) ![k] by
    rw [← An.ContinuationRules.comp_reference (j := algebraMap R (𝕆 R)) fun _ => rfl, ← An.ContinuationRules.comp_reference (j := algebraMap R (𝕆 R)) fun _ => rfl, ← tf]
    exact funext fun _ => (map_mul (algebraMap R (𝕆 R)) _ _).symm] at ev
  refine ⟨fun i => (c i).map (𝒯.E.twist _ s₁), v⁻¹.1 * 𝒯.E.twist _ s₁ β, ?_, ?_⟩
  · obtain ⟨l, h, Fr, D, κ, V, b, H, e, φ, sc, pr, eφ, ec, eβ⟩ := ex
    simp only [Rep.Shear.twist_one h fun _ => rfl] at ec eβ
    exact ⟨l, s₁, Fr, D, κ, V, b, H, e, φ, sc, pr, eφ, fun i g => congrArg (𝒯.E.twist _ s₁) (ec i g), fun α => by rw [mul_assoc, ← map_mul, eβ, ev, v.inv_mul_cancel_left]⟩
  rintro X T r x Θ ⟨e, a, eq⟩
  have sh := MC.ExplicitLocalUnit.sh_tw (p := p) sm
  have sh' := MC.ExplicitLocalUnit.sh_tw (p := p) (MC.ExplicitLocalUnit.Near.inv sm)
  have inv (y) : MC.tw δ (MC.tw δ⁻¹ y) = y := (RingHom.congr_fun (MC.ExplicitLocalUnit.loc_ext (p := p) (φ := .id _) (ψ := (MC.tw δ).comp (MC.tw δ⁻¹))
    (by simp [sh.alg, sh'.alg]) fun g => by rw [RingHom.comp_apply, sh'.grp, map_mul, sh.alg, sh.grp, ← mul_assoc, ← map_mul, ← map_mul]; simp) y).symm
  have cen (k) := An.ContinuationRules.cen_ref_of_strictAnti (F := M) (R := R) (an k)
  choose α un using fun k => An.mu_unit (F := M) (s := t) (S := 𝒯.an.S) (cen k).cont An.ContinuationRules.support_reference_subset (x := 1) ((cen k).one ▸ isUnit_one)
  have H := fun z => An.Diag.exists_ext_twf (𝒯 := 𝒯.an) sm e z (cen 0).cont (un 0)
  rw [show twistByDetCharacter 𝒯.an.S (ref R ![0]) δ = ref R ![k] by rw [← tf]; ext; simp only [twistByDetCharacter, 𝒯.π₀], inv] at H
  obtain ⟨y, ey⟩ := H (An.ContinuationRules.ext_zero (𝒯 := 𝒯.an) (s := t) (cen k) An.ContinuationRules.support_reference_subset).some
  replace ey := congrArg (Edge.map 𝒯.hom (.id _)) ey
  have cm := Rep.Shear.twist_map 𝒯.hom (.id (𝕆 R)) s₁ s₁ fun _ => rfl
  have uu := (((un 0).map (𝒯.E₀.spec (algebraMap R (𝕆 R)))).map (Edge.map 𝒯.hom (.id _))).map (𝒯.E.twist _ s₁)
  rw [map_mu, ev] at uu
  rw [map_mul, map_mul, ← cm, ← cm, map_mu, map_mu, ev, ← mul_assoc, (isUnit_of_mul_isUnit_right uu).mul_left_inj, ← Units.eq_mul_inv_iff_mul_eq, eq] at ey
  have al (a) : 𝒯.E.twist _ s₁ (algebraMap _ _ a) = algebraMap _ _ (MC.tw δ a) := by rw [(𝒯.E.extends_twist _ s₁).eq, An.Diag.tw_eq (𝒯 := 𝒯.an) sm]
  refine ⟨⟨y⟩, a.map (MC.tw δ).toMonoidHom, ?_⟩
  rw [Retr.edge, dif_pos ⟨y⟩, An.ContinuationRules.edge_eq _ y (un k) 1 (one_smul ..).symm, one_smul, ey]
  simp only [Units.smul_def, Algebra.smul_def, map_mul, al, Retr.map_xi]
  rw [show (𝒯.E.twist _ s₁).comp ((algebraMap _ _).comp (MC.tw δ⁻¹)) = algebraMap _ _ from RingHom.ext fun a => (al _).trans (congrArg _ (inv a))]
  change _ = algebraMap _ _ (MC.tw δ a.1) * _
  ring

end ArtinAllFields.EF.Companions₂.TwistedExactFormula
