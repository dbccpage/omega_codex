import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.TiltMaximalIdeal
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement
section

open CategoryTheory AlgebraicGeometry PadicHodge
namespace PerfectRingCohomology.Q
variable (p : ℕ) [Fact p.Prime]
def U1 {hX : PerfectTestObject p ⥤ Type} (D : CompatibleComparisonMaps hX) : Prop :=
  ∀ (c : hX.Elements) (φ : LocallyConstant (PrimeSpectrum c.1.A) (ZMod (p ^ 1))),
    ((D.u 1).app c ⟨φ⟩).down = (c.1.toPf).mq 1
      (algebraMap (WittVector p c.1.T) c.1.toPf.M (WittVector.teichmuller p (locallyConstantToTilt c.1 φ)))
def PrimitiveComparisonModP : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀)
  (d : ℕ), Base ι → UnitarySimilitudeShimura.SP d f → T.CohomologyAlmostFiniteness p → ∀ D : CompatibleComparisonMaps (pt ι f), U1 p D → ∀ i, IsAlmostIso p (D.A i 1)
end PerfectRingCohomology.Q
end
section

open CategoryTheory AlgebraicGeometry PadicHodge
open scoped TensorProduct
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R₀ : Type} [CommRing R₀] {ι : R₀ →+* PadicComplexIntegers₃ p} {X : Scheme.{0}}
  {f : X ⟶ UnitarySimilitudeShimura.Sp R₀}
theorem U_r' (D : CompatibleComparisonMaps (pt ι f)) (i : ℕ) {n m : ℕ} (h : m ≤ n) (x : ZModPowCohomology ι f i n) :
    AmaxModPowCohomology.r ι f i h (D.U i n x) = D.U i m (ZModPowCohomology.r ι f i h x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact D.U_r i m k x
def primOf (D : CompatibleComparisonMaps (pt ι f)) (h1 : ∀ i, Finite (ZModPowCohomology ι f i 1)) (hb : ∀ i, IsAlmostIso p (D.A i 1))
    (act_r : ∀ g i {n m} (h : m ≤ n) x, ZModPowCohomology.r ι f i h (ZModPowCohomology.act ι f g i n x) = ZModPowCohomology.act ι f g i m (ZModPowCohomology.r ι f i h x))
    (act_smul : ∀ g i n (z : ℤ_[p]) x, ZModPowCohomology.act ι f g i n (z • x) = z • ZModPowCohomology.act ι f g i n x)
    (act_mul : ∀ g h i n x, ZModPowCohomology.act ι f (g * h) i n x = ZModPowCohomology.act ι f g i n (ZModPowCohomology.act ι f h i n x))
    (act_one : ∀ i n x, ZModPowCohomology.act ι f 1 i n x = x)
    (u_act : ∀ g i n x, AmaxModPowCohomology.act ι f g i n (D.U i n x) = D.U i n (ZModPowCohomology.act ι f g i n x))
    (mact : ∀ g i n (a : AmaxRing p) x, AmaxModPowCohomology.act ι f g i n (a • x) = σM g.1 a • AmaxModPowCohomology.act ι f g i n x) :
    T.Prim ι f where
  T := tow (pt ι f) h1
  hr _ _ _ _ := rfl
  act_r := act_r
  act_smul := act_smul
  act_mul := act_mul
  act_one := act_one
  u := D.U
  u_r i n m h x := U_r' D i h x
  u_act := u_act
  actSmulSemilinear := mact
  iso := iso_of D hb
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory Function Ideal PadicHodge
namespace PerfectRingCohomology.Q
noncomputable section
variable {p : ℕ} [Fact p.Prime] (c : PerfectTestObject p)
abbrev π₁ : WittVector p c.T →+* c.toPf.AmaxModPow 1 :=
  (c.toPf.mq 1).toRingHom.comp (algebraMap (WittVector p c.T) c.toPf.M)
theorem amaxModP_teichmuller_zmod (a : ZMod (p ^ 1)) : π₁ c (WittVector.teichmuller p (zc c a)) = ((a.val : ℤ) : c.toPf.AmaxModPow 1) := by
  obtain ⟨w, hw⟩ := (c.toPf.W_dvd (WittVector.teichmuller p (zc c a) - (a.val : WittVector p c.T))).2 (by
    rw [map_sub, c.constantCoeff_teichmuller₃, map_natCast]
    change c.s (ZMod.castHom _ (Fl p) a) - _ = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, map_natCast, sub_self])
  have e := congrArg (π₁ c) hw
  rw [map_sub, map_mul, map_natCast, map_natCast] at e
  have h0 : (p : c.toPf.AmaxModPow 1) = 0 := by
    rw [← map_natCast (c.toPf.mq 1), G.amaxModPow_mk_eq_zero_iff, pow_one]
  rw [h0, zero_mul, sub_eq_zero] at e
  rw [e, Int.cast_natCast]
theorem uc1 (φ : LocallyConstant (PrimeSpectrum c.A) (ZMod (p ^ 1))) :
    c.toPf.mq 1 (lcM c (tl c φ)) = c.toPf.mq 1
      (algebraMap (WittVector p c.T) c.toPf.M (WittVector.teichmuller p (locallyConstantToTilt c φ))) := by
  refine (PerfectRingCohomology.lc c).ext _ (π₁ c) _ _ fun q => ?_
  obtain ⟨e, he, hq, h1⟩ := (PerfectRingCohomology.lc c).spec c.toPf.M (algebraMap (WittVector p c.T) c.toPf.M) ℤ
    (Int.castRingHom _) (tl c φ) q
  obtain ⟨e', he', hq', h2⟩ := (PerfectRingCohomology.lc c).spec c.T c.c0 (ZMod (p ^ 1)) (zc c) φ q
  rw [← locallyConstantToAmax_eq] at h1
  rw [← locallyConstantToTilt_eq, c.constantCoeff_teichmuller₃] at h2
  have h1' := congrArg (c.toPf.mq 1) h1
  rw [map_mul, map_mul] at h1'
  have h2' := congrArg (fun y => π₁ c (WittVector.teichmuller p y)) h2
  simp only [map_mul] at h2'
  rw [amaxModP_teichmuller_zmod] at h2'
  have hX : ((tl c φ q : ℤ) : c.toPf.AmaxModPow 1) = (((φ q).val : ℤ) : c.toPf.AmaxModPow 1) := rfl
  refine ⟨e * e', he.mul he', fun h => ?_, ?_⟩
  · rw [map_mul] at h
    exact (q.isPrime.mem_or_mem h).elim hq hq'
  · change π₁ c (WittVector.teichmuller p (e * e')) * c.toPf.mq 1 (lcM c (tl c φ)) =
      π₁ c (WittVector.teichmuller p (e * e')) * π₁ c (WittVector.teichmuller p (locallyConstantToTilt c φ))
    change π₁ c (WittVector.teichmuller p e) * c.toPf.mq 1 (lcM c (tl c φ)) =
      π₁ c (WittVector.teichmuller p e) * c.toPf.mq 1 (Int.castRingHom c.toPf.M (tl c φ q)) at h1'
    rw [Int.coe_castRingHom, map_intCast, hX] at h1'
    rw [map_mul, map_mul]
    linear_combination (π₁ c (WittVector.teichmuller p e')) * h1' - (π₁ c (WittVector.teichmuller p e)) * h2'
theorem U1_holds_uD (hX : PerfectTestObject p ⥤ Type) : U1 p (uD hX) := fun c φ => uc1 c.1 φ
end
end PerfectRingCohomology.Q
end
section

open CategoryTheory AlgebraicGeometry PadicHodge
namespace PerfectRingCohomology.Q
variable (p : ℕ) [Fact p.Prime]
def Acts : Prop := ∀ {R₀ : Type} [CommRing R₀] (ι : R₀ →+* PadicComplexIntegers₃ p) {X : Scheme.{0}} (f : X ⟶ UnitarySimilitudeShimura.Sp R₀),
  (∀ g i {n m} (h : m ≤ n) x, ZModPowCohomology.r ι f i h (ZModPowCohomology.act ι f g i n x) = ZModPowCohomology.act ι f g i m (ZModPowCohomology.r ι f i h x)) ∧
  (∀ g i n (z : ℤ_[p]) x, ZModPowCohomology.act ι f g i n (z • x) = z • ZModPowCohomology.act ι f g i n x) ∧
  (∀ g h i n x, ZModPowCohomology.act ι f (g * h) i n x = ZModPowCohomology.act ι f g i n (ZModPowCohomology.act ι f h i n x)) ∧
  (∀ i n x, ZModPowCohomology.act ι f 1 i n x = x) ∧
  (∀ g i n x, AmaxModPowCohomology.act ι f g i n ((uD (pt ι f)).U i n x) = (uD (pt ι f)).U i n (ZModPowCohomology.act ι f g i n x)) ∧
  (∀ g i n (a : AmaxRing p) x, AmaxModPowCohomology.act ι f g i n (a • x) = σM g.1 a • AmaxModPowCohomology.act ι f g i n x)
theorem primitiveComparison_of_modP (h1 : T.CohomologyAlmostFiniteness p) (hb : PrimitiveComparisonModP p) (ha : Acts p) : T.ComparisonDataExists p := by
  intro R₀ _ ι X f d hB hS
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ha ι f
  exact ⟨primOf (uD (pt ι f)) (zModP_cohomology_finite (pt ι f) (h1 ι f d hB hS))
    (hb ι f d hB hS h1 (uD (pt ι f)) (U1_holds_uD (pt ι f))) a1 a2 a3 a4 a5 a6⟩
end PerfectRingCohomology.Q
end
