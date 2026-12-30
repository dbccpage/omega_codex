import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.ExplicitComparisonMap
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.UniformizerRatio
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.Uniformizer
import Gln.ArtinConjecture.GaloisFields.LocalFields.CompletionEmbeddings.ResidueDegreeOne
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorTransferNebentypus
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B}

theorem reps_transfer (U U' : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D) (P : FiniteAdelicGL₁₁ D → Prop) (hle : U' ≤ U)
    (hA : ∀ u ∈ U, ∃ a ∈ U', P a ∧ t⁻¹ * (a⁻¹ * u) * t ∈ U)
    (hB : ∀ z ∈ U', t⁻¹ * z * t ∈ U → t⁻¹ * z * t ∈ U')
    (hR : ∃ Rs, IsReps D U t Rs) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), IsReps D U t Rs ∧ (∀ x ∈ Rs, ∃ a ∈ U', P a ∧ x = a * t) ∧
      ∀ (M : Type) [AddCommMonoid M] (F : FiniteAdelicGL₁₁ D → M), (∀ u ∈ U', ∀ g, F (g * u) = F g) →
        ∑ᶠ h ∈ MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U'), F (Quotient.out h) = ∑ x ∈ Rs, F x := by
  obtain ⟨Rs0, hR0⟩ := hR
  have hsel : ∀ x ∈ Rs0, ∃ a ∈ U', P a ∧ (a * t)⁻¹ * x ∈ U := by
    intro x hx
    obtain ⟨u, hu, u', hu', rfl⟩ := hR0.1 x hx
    obtain ⟨a, ha, hP, hc⟩ := hA u hu
    refine ⟨a, ha, hP, ?_⟩
    have e : (a * t)⁻¹ * (u * t * u') = t⁻¹ * (a⁻¹ * u) * t * u' := by group
    rw [e]; exact U.mul_mem hc hu'
  choose a ha hP hc using hsel
  let Rs : Finset (FiniteAdelicGL₁₁ D) := Rs0.attach.image fun x => a x.1 x.2 * t
  have mem : ∀ y ∈ Rs, ∃ x, ∃ hx : x ∈ Rs0, y = a x hx * t := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x.1, x.2, rfl⟩
  have hRs : IsReps D U t Rs := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem y hy
      exact ⟨a x hx, hle (ha x hx), 1, U.one_mem, (mul_one _).symm⟩
    · obtain ⟨x, ⟨hx, hxy⟩, huniq⟩ := hR0.2 y hy
      refine ⟨a x hx * t, ⟨Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, ?_⟩, ?_⟩
      · have e : (a x hx * t)⁻¹ * y = ((a x hx * t)⁻¹ * x) * (x⁻¹ * y) := by group
        rw [e]; exact U.mul_mem (hc x hx) hxy
      · rintro z ⟨hz, hzy⟩
        obtain ⟨x', hx', rfl⟩ := mem z hz
        have e : x'⁻¹ * y = ((a x' hx' * t)⁻¹ * x')⁻¹ * ((a x' hx' * t)⁻¹ * y) := by group
        have hx'y : x'⁻¹ * y ∈ U := by rw [e]; exact U.mul_mem (U.inv_mem (hc x' hx')) hzy
        obtain rfl := huniq x' ⟨hx', hx'y⟩
        rfl
  have hform : ∀ x ∈ Rs, ∃ b ∈ U', P b ∧ x = b * t := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem y hy
    exact ⟨a x hx, ha x hx, hP x hx, rfl⟩
  refine ⟨Rs, hRs, hform, fun M _ F hF => ?_⟩
  have hinj : Set.InjOn (fun x : FiniteAdelicGL₁₁ D => (x : FiniteAdelicGL₁₁ D ⧸ U')) (Rs : Set (FiniteAdelicGL₁₁ D)) := by
    intro x hx y hy h
    obtain ⟨b, hb, -, rfl⟩ := hform y hy
    obtain ⟨z, -, hu⟩ := hRs.2 (b * t) ⟨b, hle hb, 1, U.one_mem, (mul_one _).symm⟩
    exact (hu x ⟨hx, hle (QuotientGroup.eq.1 h)⟩).trans
      (hu (b * t) ⟨hy, by rw [inv_mul_cancel]; exact U.one_mem⟩).symm
  have horb : MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U') = (fun x : FiniteAdelicGL₁₁ D => (x : FiniteAdelicGL₁₁ D ⧸ U')) '' (Rs : Set (FiniteAdelicGL₁₁ D)) := by
    ext h
    constructor
    · rintro ⟨⟨v, hv⟩, rfl⟩
      obtain ⟨y, ⟨hy, hyU⟩, -⟩ := hRs.2 (v * t) ⟨v, hle hv, 1, U.one_mem, (mul_one _).symm⟩
      obtain ⟨b, hb, -, rfl⟩ := hform y hy
      refine ⟨b * t, hy, QuotientGroup.eq.2 ?_⟩
      have e : (b * t)⁻¹ * (v * t) = t⁻¹ * (b⁻¹ * v) * t := by group
      show (b * t)⁻¹ * (v * t) ∈ U'
      rw [e] at hyU ⊢
      exact hB _ (U'.mul_mem (U'.inv_mem hb) hv) hyU
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨b, hb, -, rfl⟩ := hform y hy
      exact ⟨⟨b, hb⟩, rfl⟩
  rw [horb, finsum_mem_image hinj, finsum_mem_coe_finset]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U' x
  rw [hu, hF u.1 u.2]

variable {c : Coef B} {n : ℕ}

theorem invNebentypusAtPoint_congr₃ (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) {x y : FiniteAdelicGL₁₁ D}
    (hP : ∀ w, D.LiesAbovePlaceSet₂ D.P w → lowerBlockDet D (D.N - 1) (atW D w x) = lowerBlockDet D (D.N - 1) (atW D w y))
    (hR : ∀ w, D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w → lowerBlockDet D (B.b + 1) (atW D w x) = lowerBlockDet D (B.b + 1) (atW D w y)) :
    invNebentypusAtPoint f x = invNebentypusAtPoint f y := by
  have h1 : normDetCharacter D x = normDetCharacter D y := by
    unfold normDetCharacter
    exact finprod_congr fun w => finprod_congr fun hw => by rw [hP w hw]
  have h2 : logLowerBlockDet D n x = logLowerBlockDet D n y := by
    unfold logLowerBlockDet
    exact finprod_congr fun w => finprod_congr fun hw => by rw [hR w hw]
  unfold invNebentypusAtPoint
  rw [h1, h2]

theorem lowerBlockDet_mul_diagonal {R : Type} [CommRing R] (k : ℕ) (X A : GL (Fin D.N) R) (e : Fin D.N → R)
    (h : X.val = A.val * Matrix.diagonal e) :
    lowerBlockDet D k X = lowerBlockDet D k A * ∏ i : {i : Fin D.N // k ≤ i.val}, e i.1 := by
  unfold lowerBlockDet
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply, h, Matrix.mul_diagonal]

theorem lowerBlockDet_conj_diagonal {R : Type} [Field R] (k : ℕ) (T Z : GL (Fin D.N) R) (e : Fin D.N → R)
    (hT : T.val = Matrix.diagonal e) (he : ∀ i, e i ≠ 0) : lowerBlockDet D k (T⁻¹ * Z * T) = lowerBlockDet D k Z := by
  have h1 : T.val * (T⁻¹ * Z * T).val = Z.val * T.val := by
    rw [← Units.val_mul, ← Units.val_mul]; congr 1; group
  rw [hT] at h1
  have h2 : (∏ i : {i : Fin D.N // k ≤ i.val}, e i.1) * lowerBlockDet D k (T⁻¹ * Z * T)
      = lowerBlockDet D k Z * ∏ i : {i : Fin D.N // k ≤ i.val}, e i.1 := by
    unfold lowerBlockDet
    rw [← Matrix.det_diagonal, ← Matrix.det_mul, ← Matrix.det_mul]
    congr 1
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply]
    have := congrFun (congrFun h1 i.1) j.1
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
    exact this
  rw [mul_comm] at h2
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => he i.1) h2

theorem levelSubgroup_mem {cc : ℕ} {g : FiniteAdelicGL₁₁ D} : g ∈ LevelSubgroup D n cc ↔ g ∈ LevelSubgroupConditions D n cc :=
  Set.ext_iff.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1 g

theorem loc_mem {cc : ℕ} {w : RamanujanSelberg.Pl D.K} {x : FiniteAdelicGL₁₁ D} (h1 : ∀ w', w' ≠ w → atW D w' x = 1)
    (h : InLocalLevelSubgroup D n cc w (atW D w x)) : x ∈ LevelSubgroup D n cc := by
  rw [levelSubgroup_mem]
  intro w'
  by_cases hw : w' = w
  · subst hw; exact h
  · have h0 := (levelSubgroup_mem (n := n) (cc := cc)).1 (LevelSubgroup D n cc).one_mem w'
    rw [map_one] at h0
    rw [h1 w' hw]; exact h0

section lev
variable {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ} {U' : Subgroup (FiniteAdelicGL₁₁ D)}
  {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  (hP : ArtinGalois.CohomologicalHeckeSystems.IsProd D U' Uw)
  (hU : ∀ w, (Uw w : Set (GL (Fin D.N) (w.adicCompletion D.K))) = UpLoc f cc w)
include hP hU

theorem mem_U' (g : FiniteAdelicGL₁₁ D) : g ∈ U' ↔ ∀ w, atW D w g ∈ Uw w := by
  rw [hP.1 g]
  refine forall_congr' fun w => ⟨?_, fun h => ⟨_, h, rfl⟩⟩
  rintro ⟨h, hh, e⟩
  have e' : atW D w g = h := Units.ext e.symm
  rw [e']; exact hh

theorem mem_localFactor_iff_mem_localLevel (w : RamanujanSelberg.Pl D.K) (g : GL (Fin D.N) (w.adicCompletion D.K)) : g ∈ Uw w ↔ g ∈ UpLoc f cc w :=
  Set.ext_iff.1 (hU w) g

theorem invNebentypusAtPoint_one₂ : invNebentypusAtPoint f (1 : FiniteAdelicGL₁₁ D) = 1 ∨ IsEmpty (RamanujanSelberg.Pl D.K) := by
  rcases isEmpty_or_nonempty (RamanujanSelberg.Pl D.K) with h | h
  · exact Or.inr h
  · obtain ⟨w⟩ := h
    refine Or.inl (((mem_localFactor_iff_mem_localLevel hP hU w 1).1 (Uw w).one_mem).2 1 ⟨?_, fun w' _ => map_one _⟩)
    rw [map_one]

theorem local_mem {w : RamanujanSelberg.Pl D.K} {a : FiniteAdelicGL₁₁ D} (h1 : ∀ w', w' ≠ w → atW D w' a = 1)
    (hlev : InLocalLevelSubgroup D n cc w (atW D w a)) (hneb : invNebentypusAtPoint f a = 1) : a ∈ U' := by
  rw [mem_U' hP hU]
  intro w'
  by_cases hw : w' = w
  · subst hw
    rw [mem_localFactor_iff_mem_localLevel hP hU]
    refine ⟨hlev, fun x hx => ?_⟩
    have e : x = a := by
      refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq D fun v => ?_
      by_cases hv : v = w'
      · subst hv; exact Units.ext hx.1
      · rw [hx.2 v hv, h1 v hv]
    rw [e]; exact hneb
  · rw [h1 w' hw]; exact (Uw w').one_mem

theorem conj_mem {w : RamanujanSelberg.Pl D.K} {t z : FiniteAdelicGL₁₁ D} {e : Fin D.N → w.adicCompletion D.K}
    (ht : IsLocAt D w (Matrix.diagonal e) t) (he : ∀ i, e i ≠ 0) (hz : z ∈ U')
    (hc : t⁻¹ * z * t ∈ LevelSubgroup D n cc) : t⁻¹ * z * t ∈ U' := by
  have hz' := (mem_U' hP hU z).1 hz
  rw [mem_U' hP hU]
  intro w'
  by_cases hw : w' = w
  · subst hw
    rw [mem_localFactor_iff_mem_localLevel hP hU]
    refine ⟨levelSubgroup_mem.1 hc w', fun x hx => ?_⟩
    obtain ⟨y, hy⟩ := ArtinGalois.Fam.locEx_holds B D w' (atW D w' z)
    have h1 : invNebentypusAtPoint f y = 1 := ((mem_localFactor_iff_mem_localLevel hP hU w' _).1 (hz' w')).2 y hy
    rw [← h1]
    have key : ∀ k v, lowerBlockDet D k (atW D v x) = lowerBlockDet D k (atW D v y) := by
      intro k v
      by_cases hv : v = w'
      · subst hv
        have ex : atW D v x = atW D v (t⁻¹ * z * t) := Units.ext hx.1
        have ey : atW D v y = atW D v z := Units.ext hy.1
        rw [ex, ey, map_mul, map_mul, map_inv]
        exact lowerBlockDet_conj_diagonal k _ _ e ht.1 he
      · rw [hx.2 v hv, hy.2 v hv]
    exact invNebentypusAtPoint_congr₃ f (fun v _ => key _ v) fun v _ => key _ v
  · rw [map_mul, map_mul, map_inv, ht.2 w' hw, inv_one, one_mul, mul_one]
    exact hz' w'

end lev
end ArtinGaloisProofs.OperatorTransferNebentypus
