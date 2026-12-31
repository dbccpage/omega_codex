import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.MarkedExtensionOfPuncturedCurve
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Eps)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_ringAut_action_of_quotient {L Ω N X : Type} [Field L] [Field Ω] [Algebra L Ω] [Field N] [Group X] (u : N →+* Ω) (q : (Ω ≃ₐ[L] Ω) →* X) (qs : Function.Surjective q)
    (h : ∀ (γ : Ω ≃ₐ[L] Ω) z, ∃ w, γ (u z) = u w) (k : ∀ γ, q γ = 1 → ∀ z, γ (u z) = u z) : ∃ Φ : X →* RingAut N, ∀ γ z, u (Φ (q γ) z) = γ (u z) := by
  choose f hf using h
  let g : (Ω ≃ₐ[L] Ω) → N ≃+* N := fun γ =>
    { toFun := f γ, invFun := f γ⁻¹
      left_inv := fun z => u.injective (by rw [← hf, ← hf]; exact γ.symm_apply_apply _)
      right_inv := fun z => u.injective (by rw [← hf, ← hf]; exact γ.apply_symm_apply _)
      map_mul' := fun x y => u.injective (by simp only [map_mul, ← hf])
      map_add' := fun x y => u.injective (by simp only [map_add, ← hf]) }
  let ψ : (Ω ≃ₐ[L] Ω) →* RingAut N := .mk' g fun s t => RingEquiv.ext fun z => u.injective (by
    show u (f _ z) = u (f s (f t z))
    rw [← hf, ← hf, ← hf]; rfl)
  have e := fun γ => q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv qs) ⟨ψ, fun γ o => RingEquiv.ext fun z => u.injective ((hf γ z).symm.trans (k γ o z))⟩ γ
  exact ⟨_, fun γ z => by rw [e]; exact (hf γ z).symm⟩
theorem image_curve_group_padicClosure (p : ℕ) [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {X F : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [CompactSpace X] [T2Space X]
    [Group F] [TopologicalSpace F] [T2Space F] (ι : F →* X) (pr : X →* Γ) (hs : Function.Surjective pr) (hι : Function.Injective ι) {n : ℕ} (x : Fin n → F)
    (M L : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    [Field L] [Algebra L M] [Normal L M] [IsGalois L (AlgebraicClosure M)] (i : (AlgebraicClosure M ≃ₐ[L] AlgebraicClosure M) →* X) (ic : Continuous i) (is : Function.Surjective i)
    (k1 : ∀ γ c, γ (algebraMap M _ (algebraMap (Qb p) M c)) = algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M ((pr (i γ) : padicAbsGaloisGroup p) c)))
    (k2 : ∀ γ, pr (i γ) = 1 → ∀ z, γ (algebraMap M _ z) = algebraMap M (AlgebraicClosure M) z)
    (S : Finset (Place (Qb p) M)) (b : Fin n → Place (Qb p) M) (ε : ℕ → Qb p) (π : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M →* F) (hε : Eps p ε) (hπ : Grp p S π) (hb : IsCuspGeneratorFamily p ε S π b x)
    (hi : ∀ δ, i (δ.restrictScalars L) = ι (π δ))
    (st : ∀ (γ : AlgebraicClosure M ≃ₐ[L] AlgebraicClosure M) c z z', γ (algebraMap M _ z) = algebraMap M _ z' → (z ∈ (b c).1 ↔ z' ∈ (b c).1)) :
    AbsoluteGrothendieck.CrossedProductExtension.IsCurveE p ι pr x (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (Qb p) M) := by
  let C : FunctionFieldGaloisData := { k := Qb p, M := M, Ω := AlgebraicClosure M, L := L, kp := fun γ c => ⟨_, k1 γ c⟩ }
  have := puncturedCurve_functionField_charZero C
  have : CharZero M := this
  let N := AbsoluteGrothendieck.CrossedProductExtension.Fx π
  have kr : ∀ γ : C.G, (∀ z, γ (algebraMap M _ z) = algebraMap M (AlgebraicClosure M) z) → ∃ δ : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M, δ.restrictScalars L = γ := fun γ h =>
    ⟨AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) h, AlgEquiv.ext fun _ => rfl⟩
  obtain ⟨a, ha⟩ := exists_ringAut_action_of_quotient (algebraMap M (AlgebraicClosure M)) (pr.comp i) (hs.comp is) (exists_apply_algebraMap_eq_algebraMap (C := C)) k2
  replace ha : ∀ γ z, algebraMap M (AlgebraicClosure M) (a (pr (i γ)) z) = γ (algebraMap _ _ z) := ha
  obtain ⟨Φ, hΦ⟩ := exists_ringAut_action_of_quotient (algebraMap N (AlgebraicClosure M)) i is (fun γ z => ⟨⟨γ z, fun δ => by
      obtain ⟨c, -, hc⟩ := exists_conj_geometricGaloisInclusion (C := C) γ
      obtain ⟨δ, o⟩ := δ
      obtain ⟨δ, rfl⟩ := c.surjective δ
      refine (apply_apply_of_geometricGaloisInclusion_eq_conj (hc δ) z).trans (congrArg γ (z.2 ⟨δ, hι ?_⟩))
      have e := (congrArg i (hc δ)).symm.trans ((hi _).trans ((congrArg ι o).trans (map_one ι)))
      rw [map_mul, map_mul, map_inv, conj_eq_one_iff] at e
      exact ((hi δ).symm.trans e).trans (map_one ι).symm⟩, rfl⟩) fun γ o z => by
    obtain ⟨δ, rfl⟩ := kr γ (k2 γ (by rw [o, map_one]))
    exact z.2 ⟨δ, hι (((hi δ).symm.trans o).trans (map_one ι).symm)⟩
  have j := (algebraMap N (AlgebraicClosure M)).injective
  have op : ∀ z : N, IsOpen {e : X | Φ e z = z} := fun z => by
    rw [← (ic.isClosedMap.isQuotientMap ic is).isOpen_preimage]
    convert AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (M := L) z.1 z.1 using 1
    ext γ
    exact j.eq_iff.symm.trans (hΦ γ z ▸ .rfl)
  have h11 : ∀ e z, Φ e (algebraMap M N z) = algebraMap M N (a (pr e) z) := is.forall.2 fun γ z => j ((hΦ γ _).trans (ha γ z).symm)
  have h10 : ∀ (γ : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M) (z : N), ((Φ (ι (π γ)) z : N) : AlgebraicClosure M) = γ z := fun γ z => hi γ ▸ hΦ _ z
  refine ⟨M, _, _, ‹_›, _, ‹_›, b, S, π, a, ε, Φ, rfl, hb.1, hb.2.1, hπ.1, hπ.2.1, fun γ => (hπ.2.2 γ).trans ?_,
    (hs.comp is).forall.2 fun γ => ⟨fun s => (algebraMap M (AlgebraicClosure M)).injective ((ha γ _).trans (k1 γ s)), fun c z => st γ c _ _ (ha γ z).symm⟩,
    (injective_iff_map_eq_one Φ).2 (is.forall.2 fun γ o => ?_), op, h10, h11, fun T hT => AbsoluteGrothendieck.CrossedProductExtension.ProfiniteSections.exists_eq_aut_of_fixes_fixedField Φ op T fun z hz => ?_, hε, fun c => ?_⟩
  · exact ⟨fun H N' a1 a2 a3 a4 => H N' a1 a2 a3 fun V O δ c1 c2 => a4 V O c1 c2.1 δ c2.2,
      fun H N' a1 a2 a3 a4 => H N' a1 a2 a3 fun V O c1 c2 δ c3 => a4 V O δ c1 ⟨c2, c3⟩⟩
  · have e : ∀ z : N, γ z = z := fun z => (hΦ γ z).symm.trans (by rw [o]; rfl)
    obtain ⟨δ, rfl⟩ := kr γ fun z => e (algebraMap M N z)
    have : δ ∈ π.ker := (InfiniteGalois.fixingSubgroup_fixedField ⟨π.ker, isClosed_eq hπ.1 continuous_const⟩).le
      ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => e ⟨z, hz⟩)
    rw [hi, show π δ = 1 from this, map_one]
  · obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) z.1).2 fun γ => (h10 γ z).symm.trans (congrArg Subtype.val (hz _))
    obtain rfl : algebraMap M N y = z := Subtype.ext hy
    exact hT y (hs.forall.2 fun e => (algebraMap M N).injective ((h11 e y).symm.trans (hz e)))
  · obtain ⟨γ, ⟨O, ⟨a1, a2⟩, a4⟩, a3⟩ := hb.2.2 c
    exact ⟨O, γ, a1, a2, a3, a4⟩
end ProPGrothendieck.CuspidalExtension
