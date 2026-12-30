import Gln.ArtinConjecture.GaloisFields.Statements.Whittaker.Shalika
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GenericLocalComponent
open ArtinGalois.F3G ArtinGalois.Aut
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (w : RamanujanSelberg.Pl K)
def adeleComponentAt : RamanujanSelberg.Ad K →+* w.adicCompletion K where
  toFun a := a.2 w
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
theorem evw_iw_cancel (x : w.adicCompletion K) : adeleComponentAt w (localToAdeleAddHom w x) = x := by
  change (RestrictedProduct.single (fun v : RamanujanSelberg.Pl K => v.adicCompletionIntegers K) w x) w = x
  exact RestrictedProduct.single_eq_same _ _ _
theorem placeInclusion_mul₂ (x : w.adicCompletion K) (e : RamanujanSelberg.Ad K) : localToAdeleAddHom w x * e = localToAdeleAddHom w (x * adeleComponentAt w e) :=
  Prod.ext (zero_mul _) (RestrictedProduct.single_mul _ _ _ _).symm
theorem mul_placeInclusion₃ (x : w.adicCompletion K) (e : RamanujanSelberg.Ad K) : e * localToAdeleAddHom w x = localToAdeleAddHom w (adeleComponentAt w e * x) :=
  Prod.ext (mul_zero _) (RestrictedProduct.mul_single _ _ _ _).symm
theorem jFin_val (k : GL (Fin n) (w.adicCompletion K)) (i j : Fin n) :
    (RamanujanSelberg.finitePlaceEmbedding w k).val i j = (1 : Matrix (Fin n) (Fin n) (RamanujanSelberg.Ad K)) i j +
      localToAdeleAddHom w (k.val i j - (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) i j) := rfl
theorem map_evw_jFin (k : GL (Fin n) (w.adicCompletion K)) : GeneralLinearGroup.map (adeleComponentAt w) (RamanujanSelberg.finitePlaceEmbedding w k) = k := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show adeleComponentAt w ((RamanujanSelberg.finitePlaceEmbedding w k).val i j) = k.val i j
  rw [jFin_val, map_add, evw_iw_cancel]
  by_cases h : i = j <;> simp [one_apply, h]
theorem comm (g : RamanujanSelberg.G K n) (hg : GeneralLinearGroup.map (adeleComponentAt w) g = 1) (k : GL (Fin n) (w.adicCompletion K)) :
    g * RamanujanSelberg.finitePlaceEmbedding w k = RamanujanSelberg.finitePlaceEmbedding w k * g := by
  have he : ∀ i j, adeleComponentAt w (g.val i j) = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion K)) i j := fun i j =>
    congrArg (fun m : GL (Fin n) (w.adicCompletion K) => m.val i j) hg
  ext i j
  simp only [Units.val_mul, mul_apply, jFin_val, mul_add, add_mul, placeInclusion_mul₂, mul_placeInclusion₃, he, Finset.sum_add_distrib]
  simp [one_apply, ← map_sum]
theorem jFin_uni (u : GL (Fin n) (w.adicCompletion K)) (h1 : u.val.BlockTriangular id) (h2 : ∀ i, u.val i i = 1) :
    IsUpperUnitriangular₂ (RamanujanSelberg.finitePlaceEmbedding w u) ∧ superdiagonalSum₄ (RamanujanSelberg.finitePlaceEmbedding w u) = localToAdeleAddHom w (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) := by
  refine ⟨⟨fun i j hij => ?_, fun i => ?_⟩, ?_⟩
  · have hne : i ≠ j := fun e => by subst e; exact lt_irrefl _ hij
    rw [jFin_val, h1 hij, one_apply_ne hne, one_apply_ne hne]; simp
  · rw [jFin_val, h2]; simp
  · unfold superdiagonalSum₄; rw [map_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · have hne : i ≠ j := fun e => by subst e; omega
      rw [jFin_val, one_apply_ne hne, one_apply_ne hne]; simp
    · simp
end
theorem genLoc : GenLoc := by
  rintro K _ _ n φ w σ Ψ Λ ⟨hE, hN⟩ ⟨-, T, hT0, hTe, hTc⟩
  obtain ⟨y0, hy0⟩ : ∃ y, T y ≠ 0 := by
    by_contra! h; exact hT0 (LinearMap.ext h)
  obtain ⟨g0, hg0⟩ := hN _ (hTc y0 hy0).1
  set h := GeneralLinearGroup.map (adeleComponentAt w) g0 with eh
  set g' := g0 * (RamanujanSelberg.finitePlaceEmbedding w h)⁻¹ with eg'
  have hg' : GeneralLinearGroup.map (adeleComponentAt w) g' = 1 := by
    rw [eg', map_mul, map_inv, map_evw_jFin, ← eh, mul_inv_cancel]
  have e2 : RamanujanSelberg.finitePlaceEmbedding w h * g' = g0 := by rw [← comm w g' hg' h, eg', inv_mul_cancel_right]
  clear_value g'
  have cont : ∀ y, Continuous fun x => T y (x * g') := fun y => by
    by_cases hy : T y = 0
    · rw [hy]; exact continuous_const
    · exact (hTc y hy).1.cont.comp (continuous_mul_const g')
  have inv : ∀ y (γ : GL (Fin n) K) (g : RamanujanSelberg.G K n),
      T y (GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * g * g') = T y (g * g') := fun y γ g => by
    by_cases hy : T y = 0
    · rw [hy]; rfl
    · rw [mul_assoc]; exact (hTc y hy).1.inv γ _
  let L : σ.V →ₗ[ℂ] ℂ := Λ ∘ₗ LinearMap.funLeft ℂ ℂ (fun x : RamanujanSelberg.G K n => x * g') ∘ₗ T
  have hL : ∀ y, L y = Λ (fun x => T y (x * g')) := fun _ => rfl
  have key : ∀ (k : GL (Fin n) (w.adicCompletion K)) y,
      L (σ.π k y) = Λ (fun x => (fun x => T y (x * g')) (x * RamanujanSelberg.finitePlaceEmbedding w k)) := fun k y => by
    rw [hL]; congr 1; funext x
    show T (σ.π k y) (x * g') = T y (x * RamanujanSelberg.finitePlaceEmbedding w k * g')
    rw [hTe, mul_assoc, mul_assoc, comm w g' hg' k]
  refine ⟨fun g => L (σ.π g y0), ⟨L, y0, fun u h1 h2 b => ?_, rfl⟩, fun e => hg0 ?_⟩
  · obtain ⟨k1, k2⟩ := jFin_uni w u h1 h2
    rw [key, hE _ (cont b) (inv b) _ k1, k2, hL]; rfl
  · have := congrFun e h
    simp only [Pi.zero_apply] at this
    rw [key] at this
    simp only [mul_assoc, e2] at this
    exact this
end ArtinGaloisProofs.GenericLocalComponent
theorem ArtinGalois.F3G.genLoc_holds : ArtinGalois.F3G.GenLoc := ArtinGaloisProofs.GenericLocalComponent.genLoc
