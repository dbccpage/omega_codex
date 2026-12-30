import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.DetectingPrimes
namespace ArtinAllFields.EF.Rat.LinkedModules.EndColumn
open ArtinSoluble ArtinSoluble.CA Gal Gal.Det Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {A k B B' : Type} [CommRing A] [IsCNL A] [Field k] [CharP k p] [Algebra A k] [Ring B] [Algebra k B] [Algebra A B]
  [IsScalarTower A k B] [FiniteDimensional k B] [Ring B'] [Algebra k B'] {S : F.Lev} {X : F.G →* B}
attribute [local simp] X_inv X_inv'

theorem exists_dual (q : B →ₐ[k] B') (hc : IsCont A X) (hu : ∀ g ∈ inertiaOff F.G S.set, X g = 1) (pX : Sh.RegularPoints.ProP S X) :
    ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module k Z) (_ : FiniteDimensional k Z) (D : F.G → Z →ₗ[k] B →ₗ[k] k),
      (∀ y g h b, q b = 0 → D (g * h) y b = D g y (X h * b) + D h y (b * X g)) ∧ (∀ y b, IsCont A fun g => D g y b) ∧ (∀ g ∈ inertiaOff F.G S.set, ∀ y b, D g y b = 0) ∧ Sh.RegularPoints.ProP S D ∧
      ∀ T, S ≤ T → (∀ w ∈ T.primes \ S.primes, Fresh w S) → ∀ ζ : F.Prime → B, (∀ w, q (ζ w) = 0) → (∀ w, ζ w * X (frob w) = X (frob w) * ζ w) →
        (∀ y, ∑ w ∈ T.primes \ S.primes, D (frob w) y (ζ w) = 0) → ∃ (H : F.G → B) (M : F.Prime → B), IsTan A T X H ∧ (∀ g, q (H g) = 0) ∧ (∀ v, q (M v) = 0) ∧
          (∀ v ∈ S.primes, ∀ g ∈ Dec v, H g = M v * X g - X g * M v) ∧ ∀ w ∈ T.primes \ S.primes, H (tau w) = X (frob w) * ζ w := by
  obtain ⟨r, s, inj, hs⟩ : ∃ (r : ℕ) (s : (Fin r → k) →ₗ[k] B), Function.Injective s ∧ LinearMap.range s = LinearMap.ker q.toLinearMap :=
    have e := (finBasis k (LinearMap.ker q.toLinearMap)).equivFun.symm
    ⟨_, Submodule.subtype _ ∘ₗ e.toLinearMap, Subtype.val_injective.comp e.injective, by simp⟩
  obtain ⟨e, es⟩ := s.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have qs (v) : q (s v) = 0 := hs.le ⟨v, rfl⟩
  have se (b) (h : q b = 0) : s (e b) = b := by obtain ⟨v, rfl⟩ := hs.ge h; exact congrArg s (LinearMap.congr_fun es v)
  obtain ⟨π, hπ⟩ : ∃ π : F.G →* End k (Fin r → k), ∀ g v, π g v = e (X g * s v * X g⁻¹) :=
    ⟨⟨⟨fun g => e ∘ₗ .mulLeftRight k (X g, X g⁻¹) ∘ₗ s, LinearMap.ext fun _ => inj (by simp [se, qs])⟩, fun g h => LinearMap.ext (by simp [se, qs, mul_assoc])⟩, fun _ _ => rfl⟩
  obtain ⟨ρ, eρ⟩ : ∃ ρ : MatRep F.G (Fin r) k, ∀ g, ρ g = (π g).toMatrix' := ⟨⟨⟨fun g => (π g).toMatrix', by simp⟩, by simp [LinearMap.toMatrix'_mul]⟩, fun _ => rfl⟩
  have act (g v) : ρ.lin g v = e (X g * s v * X g⁻¹) := by simp [eρ, hπ]
  have one (g) (h : X g = 1) : ρ g = 1 := by
    have : X g⁻¹ = 1 := by rw [← (X_inv (X := X) g).1, h, one_mul]
    simp [eρ, show π g = 1 from LinearMap.ext fun _ => inj (by simp [hπ, this, h, se, qs])]
  have rep : ρ.IsRep A S.set := ⟨fun u => (u.map (algebraMap A k)).ne_zero (by simp), fun i j =>
    ((((hc.mul (.const (s (Pi.single j 1)))).mul (hc.comp continuous_inv)).map (e.restrictScalars A)).apply i).congr (by simp [eρ, hπ]), fun g h => one g (hu g h)⟩
  have td : ρ.tate A = ρ.dual := by rw [MatRep.tate_eq_dual (CharP.cast_eq_zero k p) F.mu]
  obtain ⟨Z, _, _, _, val, co, su⟩ : ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module k Z) (_ : FiniteDimensional k Z) (val : Z →ₗ[k] F.G → Fin r → k),
      (∀ y, val y ∈ (ρ.tate A).cocycles A S.set) ∧ ∀ y ∈ (ρ.tate A).cocycles A S.set, ∃ z, val z = y :=
    ⟨_, _, _, Selmer.finite_cocycles (complex F) S.isLevel (rep.tate S.isLevel.2), Submodule.subtype _, Subtype.prop, fun y h => ⟨⟨y, h⟩, rfl⟩⟩
  obtain ⟨D, hD⟩ : ∃ D : F.G → Z →ₗ[k] B →ₗ[k] k, ∀ g y b, D g y b = e (X g * b) ⬝ᵥ val y g :=
    ⟨fun g => .mk₂ k (fun y b => e (X g * b) ⬝ᵥ val y g) (by simp) (by simp) (by simp [mul_add]) (by simp), fun _ _ _ => rfl⟩
  refine ⟨Z, _, _, ‹_›, D, ?_⟩
  simp only [hD]
  refine ⟨fun y g h b z => ?_, fun y b => IsCont.sum .univ fun i _ => (((hc.mul (.const b)).map (e.restrictScalars A)).apply i).mul ((co y).cont.apply i),
    fun g h y => by simp [(co y).unr g h], fun x m g => LinearMap.ext₂ fun y b => ?_, fun T l fr ζ z comm sum => ?_⟩
  · rw [(co y).mul, dotProduct_add, MatRep.lin_apply, td, show ρ.dual g = (ρ g⁻¹)ᵀ from rfl, dotProduct_mulVec, vecMul_transpose, ← MatRep.lin_apply, act]
    simp [se, z, mul_assoc]
  · have : Sh.RegularPoints.ProP S ρ := fun x m g => by simp [one x ((pX.one m).trans X.map_one)]
    rw [hD, hD, pX x m g, Sh.RegularPoints.proP_cocycle (by rw [td]; exact this.dual) (co y) x m g]
  obtain ⟨h, hh, h1, h2⟩ := exists_mat rep l fr (fun w => e (X (frob w) * ζ w))
    (fun w => by rw [act]; nth_rw 1 [← comm]; simp [se, z, mul_assoc]) fun y hy => (su y hy).elim fun z e => e ▸ sum z
  choose! M hM using h1
  refine ⟨fun g => s (h g) * X g, fun v => -s (M v), ⟨fun g g' => ?_, (hh.cont.map (s.restrictScalars A)).mul hc, fun g hg => by simp [hh.unr g hg]⟩, by simp [qs], by simp [qs],
    fun v hv g hg => ?_, fun w hw => by simp [h2 w hw, hu _ (tau_off (fr w hw).deep (fr w hw).notMem), se, z]⟩
  · rw [hh.mul, map_add, act]; simp [se, qs, add_mul, mul_assoc]
  · simp only [hM v hv g hg, map_sub, act]; simp [se, qs, sub_mul, mul_assoc]; abel

end ArtinAllFields.EF.Rat.LinkedModules.EndColumn
