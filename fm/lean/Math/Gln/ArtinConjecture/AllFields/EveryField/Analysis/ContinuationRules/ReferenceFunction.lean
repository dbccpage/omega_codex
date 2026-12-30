import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Support
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.Main
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.ContinuationRules.ConstantTerm
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.ScalarsOfSum
noncomputable section
namespace ArtinAllFields.EF.An.ContinuationRules
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa Filter
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Witt)
open _root_.ArtinAllFields.EF.Op (mu)
open scoped MC
open MC (𝕆)
variable {p N M : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] [NeZero M] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {R R' C : Type}
  [CommRing R] [IsCNL R] [PComplete p R] [Algebra (Z2 p) R] [CommRing R'] [IsCNL R'] [PComplete p R'] [Algebra (Z2 p) R']
  [NormedField C] [NormedAlgebra ℂ_[p] C] [NormedAlgebra (PadicAlgCl p) C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [CompleteSpace C]
  {𝒯 𝒯' : Torus K} {F : Model 𝔈 K} {s : Bool} {b : ℤ} {φ : GL (Fin N) K → R} {ω : Rˣ} {Θ Θ' : MC.𝔸 R 𝒯.G} {x : BanachAlgebraPoint p R C} {f f' : Chars 𝒯.G C → x.A}
  {w : Fin N → ℤ} {w' : Fin M → ℤ} {ω' : Rˣ}

variable (F R) in
theorem cen_ref_of_strictAnti (anti : StrictAnti w) : Cen F (ref R w) := by
  have one : ref (K := K) (Z2 p) w 1 = 1 := ClassicalWeights.inc_inj (by rw [inc_reference_eq_norm_highestWeightFunction (one_mem _)]; simp [ClassicalWeights.hwf, Matrix.submatrix_one _ (Fin.castLE_injective _)])
  obtain ⟨𝒱, rfl⟩ := ArtinSoluble.L.Loc.Weight.exists_wt (NeZero.pos N) w anti
  have h := ClassicalWeights.isPrimitiveReferenceFunction_ref F 𝒱
  refine ⟨?_, by rw [reference_eq_algebraMap, one, map_one], fun z g => ?_⟩
  · apply ClassicalWeights.cont_lat (𝒱 := 𝒱); exact Submodule.subset_span ⟨_, h.mem, comp_reference fun _ => rfl⟩
  have a := congrFun (h.neb z) g; have b := congrFun (h.neb z) 1
  simp only [ClassicalWeights.act₀_apply, mul_one, one] at a b
  simp only [reference_eq_algebraMap (Λ := R), ← map_mul]
  rw [← a, mul_left_comm, ← mul_assoc, b, one_mul]

variable (F R) in
theorem term_ref_append (anti : StrictAnti (Fin.append w w')) : Term F (ref R w) (ref R w') (ref R (Fin.append w w')) :=
  ⟨cen_ref_of_strictAnti R F fun _ _ l => by simpa using anti (Fin.strictMono_castAdd M l), cen_ref_of_strictAnti R F fun _ _ l => by simpa using anti (Fin.strictMono_natAdd N l),
    cen_ref_of_strictAnti R F anti, radicalInvariant_reference _, constantTerm_reference_append⟩

variable (h : 𝒯.Continues F s b (ref R w) ω Θ x f)
include h

theorem continues_reference_map (anti : StrictAnti w) (hb : ∀ i, 1 ≤ w i + b) (j : R →+* R') [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ R z) = algebraMap _ R' z)
    {x' : BanachAlgebraPoint p R' C} (r : x.A →A[C] x'.A) (e : ∀ a, r (x.ι a) = x'.ι (MC.𝕆.map j a)) :
    𝒯.Continues F s b (ref R' w) (ω.map j) (MC.measureRingMap j Θ) x' (r ∘ f) := by
  obtain ⟨n, c, u⟩ := exists_under_doms_ref F s anti hb
  have := continues_map h (cen_ref_of_strictAnti R F anti).cont (.id _) (fun _ => rfl) (fun _ => rfl) j hj r e <|
    eventually_dilatedDistribution_comp (φ := x.ι ∘ algebraMap R _ ∘ ref R w) ((Function.support_comp_subset (map_zero x.baseRingHom₂) _).trans support_reference_subset) ⟨n, _,
      (congrArg _ (funext fun g => by simp only [map_smul, Function.comp_apply, reference_eq_algebraMap (Λ := R), z2_𝕆, x.pt.z2]; rfl)).mp (u.map (algebraMapCLM ℂ_[p] x.A))⟩ r
  rwa [comp_reference hj, show ch (.id _) (MC.𝕆.map j) Θ = MC.measureRingMap j Θ by simp [ch, MC.measureRingMap, push_id]] at this

theorem continues_mul [Algebra (Witt p) R] [EF.Op.Agree p R] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
    (hW : ∀ y : Witt p, x.baseRingHom₂ (algebraMap _ R y) = algebraMap ℂ_[p] x.A (y : ℂ_[p])) (h' : 𝒯.Continues F s b (ref R w') ω' Θ' x f') (anti : StrictAnti (Fin.append w w'))
    (hb : ∀ i, 1 ≤ w' i + b) (m : Two.Maps 𝒯.E R 𝒯.d) : 𝒯.Continues F s b (ref R (Fin.append w w')) (ω * ω')
      (𝒯.atInf m (EF.Op.kappa F s N M 𝒯.S R) (fun z => ref R w (Vec.cen N F z.1) * ref R w' (Vec.cen M F z.2))
        (fun z => (Vec.cen N F z.1).det * (Vec.cen M F z.2).det) * Θ * Θ') x (f * f') := by
  obtain ⟨e, α, z, hz, u, a, c⟩ := h
  obtain ⟨e', β, z', hz', u', a', c'⟩ := h'
  rw [Units.ext (hz'.trans hz.symm)] at c'
  generalize 𝒯.E.spec (algebraMap R (𝕆 R)) _ = l at a c
  generalize 𝒯.E.spec (algebraMap R (𝕆 R)) _ = l' at a' c'
  have t := term_ref_append R F anti
  obtain ⟨y⟩ := ext_zero 𝒯 s t.all support_reference_subset
  obtain rfl := maps_eq m y.m
  obtain ⟨γ, uc⟩ := EF.Op.mu_unit F s 𝒯.S R t.all.cont support_reference_subset (g := 1) (t.all.one ▸ isUnit_one)
  have U := u_mul Q root t (fun Λ _ _ _ _ j hj => by simp only [comp_reference hj]; exact term_ref_append Λ F anti) e e' y y.m u u' uc
  generalize 𝒯.atInf y.m (EF.Op.kappa F s N M 𝒯.S R) _ _ = κ at U ⊢
  obtain ⟨_, _, hw⟩ := exists_witt (z2_𝕆 (p := p) (R := R))
  have sp : 𝒯.E.spec (algebraMap R (𝕆 R)) (kp F s 𝒯.S (ref R w) (ref R w')) = kap F s (𝕆 R) 𝒯.S w w' := by
    rw [specialization_product_comm Q root hw t.fst t.snd, comp_reference z2_𝕆, comp_reference z2_𝕆]; rfl
  have E := e.eq; have E' := e'.eq
  rw [maps_eq e.m y.m] at c E
  rw [maps_eq e'.m y.m] at c' E'
  have alg {A : Type} [CommRing A] {κ u u' v k T T' t t' : A} (U : κ * u * u' = v * k) (E : T = u * t) (E' : T' = u' * t') : κ * T * T' = v * (k * (t * t')) := by
    rw [E, E']; linear_combination t * t' * U
  refine continues_of t.all.cont ⟨y.m, y.m.here (kp F s 𝒯.S (ref R w) (ref R w')) * (e.θ * e'.θ), y.u, y.unit, y.supp, y.vec,
    by rw [map_mul, map_mul]; exact alg U E E'⟩ hz uc (l := l * l' * Ring.inverse (kap F s (𝕆 R) 𝒯.S w w'))
    (c := (tn F s (x.baseRingHom₂ ∘ ref R w) · α) * (tn F s (x.baseRingHom₂ ∘ ref R w') · β)) ?_ ?_
  · rw [comp_reference z2_𝕆] at a a' ⊢
    exact An.IsScal.mul Q root (fun y => by rw [← hw]; exact hW y) a a' x.pt anti hb
  rw [pow_add, map_mul (of (𝕆 R)), Units.val_mul, ← smul_mul_smul_comm]
  refine cont_mul x.pt.point c c' ?_
  simp only [RingHom.map_mul, y.m.edge_here 𝒯.d_eq, sp]
  rw [mul_assoc (l * l'), Ring.inverse_mul_cancel_left _ _ (isUnit_kap Q root), mul_mul_mul_comm]

end ArtinAllFields.EF.An.ContinuationRules
