import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.EtaleCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.PoincareDuality
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.GeometricFrobenius
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SpecializationData
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]

theorem pull_zn_eq_hn_pb {X Y : UnitarySimilitudeShimura.SmallScheme₃} (a : X ⟶ Y) (n : ℕ) {i : ℕ} (x : TorsionEtaleCohomology l Y n i) :
    ConstantSheafCohomology.pull a (Zn l n) i x = PerfectRingCohomology.EtaleCohomologyModPower.pb a x := by
  change ((Ext.mk₀ ((constantSheafPullbackIso ℤ_[l] a).inv.app (ModuleCat.of ℤ_[l] ℤ_[l]))).comp
    (x.mapExactFunctor (pb ℤ_[l] a)) (zero_add i)).comp (Ext.mk₀ ((constantSheafPullbackIso ℤ_[l] a).hom.app (Zn l n)))
      (add_zero i) = _
  exact Ext.comp_assoc _ _ _ _ _ (by omega)

def adicLimitToWeil (X : UnitarySimilitudeShimura.SmallScheme₃) (i : ℕ) : PerfectRingCohomology.EtaleCohomologyLimit l X i →ₛₗ[algebraMap ℤ_[l] ℚ_[l]] (W l).H X i where
  toFun x := ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (⟨x.1, fun n m h => x.2 n m h⟩ : IntegralAdicCohomology l X i) : RationalAdicCohomology l X i)
  map_add' x y := TensorProduct.tmul_add (R := ℤ_[l]) (1 : ℚ_[l])
    (⟨x.1, fun n m h => x.2 n m h⟩ : IntegralAdicCohomology l X i) (⟨y.1, fun n m h => y.2 n m h⟩ : IntegralAdicCohomology l X i)
  map_smul' r x := by
    change ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (r • (⟨x.1, fun n m h => x.2 n m h⟩ : IntegralAdicCohomology l X i)) : RationalAdicCohomology l X i) =
      algebraMap ℤ_[l] ℚ_[l] r • ((1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] (⟨x.1, fun n m h => x.2 n m h⟩ : IntegralAdicCohomology l X i) : RationalAdicCohomology l X i)
    rw [TensorProduct.smul_tmul', algebraMap_smul, TensorProduct.smul_tmul]

theorem exists_generator_of_injective_zn {H : Type} [AddCommGroup H] [Module ℤ_[l] H] (n : ℕ) (t : H →ₗ[ℤ_[l]] Zn l n)
    (ht : Function.Injective t) : ∃ g : H, ∀ x, ∃ a : ℤ_[l], x = a • g := by
  have : IsAddCyclic (Zn l n) := ZMod.instIsAddCyclic (l ^ n)
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := (LinearMap.range t).toAddSubgroup)
  have hg2 : (g : Zn l n) ∈ LinearMap.range t := g.2
  obtain ⟨h0, hh0⟩ := LinearMap.mem_range.1 hg2
  refine ⟨h0, fun x => ?_⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hg ⟨t x, x, rfl⟩)
  refine ⟨(k : ℤ_[l]), ht ?_⟩
  rw [map_smul, Int.cast_smul_eq_zsmul, hh0]
  exact (congrArg Subtype.val hk).symm

theorem eq_zero_of_forall_ext_comp_eq_zero {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp Qb} {d : ℕ} (hf : UnitarySimilitudeShimura.SP d f) {i j n k : ℕ} (h : i + j = k)
    (hk : k = 2 * d) (x : TorsionEtaleCohomology l X n i)
    (hx : ∀ y : Ext ((cst ℤ_[l] X).obj (Zn l n)) ((cst ℤ_[l] X).obj (Zn l n)) j, x.comp y h = 0) : x = 0 := by
  subst hk
  obtain ⟨T⟩ := TrFam.nonempty l d
  refine T.nondeg₁ hf h x fun y => ?_
  obtain ⟨y', hy'⟩ := mulN_eq_comp y
  rw [hy' i _ h x, hx y', map_zero]

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian TensorProduct CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace EtaleCohomologyTheory
variable {l : ℕ} [Fact l.Prime]

theorem isPullback_galoisAction (k : Fld) (w : HeightOneSpectrum (𝓞 k)) {X : UnitarySimilitudeShimura.SmallScheme₃} (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (g : G)
    (hg : g ∈ Gal k) :
    IsPullback (UnitarySimilitudeShimura.galMap f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (g : Qb →+* Qb)) (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)))
      (pullback.snd f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) := by
  have hfix : (g : Qb →+* Qb).comp (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
    ext a
    exact hg ⟨_, (UnitarySimilitudeShimura.LocalizedIntegers.toK w a).2⟩
  have e2 : UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb) ≫ UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) = UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hfix]
  rw [UnitarySimilitudeShimura.galMap, dif_pos hfix]
  refine IsPullback.of_right (h₁₂ := pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))) (h₂₂ := UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))
    ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  have e1 : pullback.map f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (𝟙 _) (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) (𝟙 _)
      (by simp) (by rw [Category.comp_id, e2]) ≫ pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) =
        pullback.fst f (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) := (pullback.lift_fst _ _ _).trans (Category.comp_id _)
  rw [e1, e2]
  exact IsPullback.of_hasPullback _ _

theorem galois_traceFamilyPairing_pull_cyclotomic {d : ℕ} (T : TrFam l d) {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) {i j : ℕ}
    (h : i + j = 2 * d) (g : G) (γ : X ⟶ X) (hγ : IsPullback γ f f (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)))
    (x : (W l).H X i) (y : (W l).H X j) :
    (((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) ^ d *
      traceFamilyPairing T f i j ((W l).pull γ i x) ((W l).pull γ j y) = traceFamilyPairing T f i j x y := by
  obtain ⟨B, h1, h2⟩ := traceFamilyPairing_spec T hf h
  refine padic_bilinear_apply_eq_of_one_tmul
    (((((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) ^ d) •
      ((traceFamilyPairing T f i j).comp ((W l).pull γ i)).compl₂ ((W l).pull γ j)) (traceFamilyPairing T f i j) (fun x y => ?_) x y
  change (((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) ^ d *
    traceFamilyPairing T f i j (1 ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) i) x) (1 ⊗ₜ (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) j) y) = _
  rw [h2, h2]
  have key : ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) ^ d *
      B ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) i) x) ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull γ (Zn l n) j) y) = B x y := by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    rw [map_mul, h1, h1, IntegralAdicCohomology.pull_apply, IntegralAdicCohomology.pull_apply, ← pull_mulN]
    exact T.gal f hf g γ hγ n _
  rw [← key, PadicInt.coe_mul, PadicInt.coe_pow]

theorem exists_pairing_pull_equivariant {d : ℕ} {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp Qb} (hf : UnitarySimilitudeShimura.SP d f) {i j : ℕ} (h : i + j = 2 * d) :
    ∃ b : (W l).H X i →ₗ[ℚ_[l]] (W l).H X j →ₗ[ℚ_[l]] ℚ_[l], (∀ x, (∀ y, b x y = 0) → x = 0) ∧
      ∀ (g : G) (γ : X ⟶ X), IsPullback γ f f (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) → ∀ x y,
        eps l g ^ d * algebraMap ℚ_[l] (Ql l) (b ((W l).pull γ i x) ((W l).pull γ j y)) =
          algebraMap _ _ (b x y) := by
  obtain ⟨T⟩ := TrFam.nonempty l d
  refine ⟨traceFamilyPairing T f i j, traceFamilyPairing_nondegenerate T hf h, fun g γ hγ x y => ?_⟩
  have := congrArg (algebraMap ℚ_[l] (Ql l)) (galois_traceFamilyPairing_pull_cyclotomic T hf h g γ hγ x y)
  rw [map_mul, map_pow] at this
  exact this

theorem span_range_adicLimitToWeil (X : UnitarySimilitudeShimura.SmallScheme₃) (i : ℕ) : Submodule.span ℚ_[l] (Set.range (adicLimitToWeil (l := l) X i)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  refine TensorProduct.induction_on (motive := fun z : RationalAdicCohomology l X i =>
    (show (W l).H X i from z) ∈ Submodule.span ℚ_[l] (Set.range (adicLimitToWeil (l := l) X i))) z (zero_mem _)
    (fun a m => ?_) (fun x y hx hy => add_mem hx hy)
  have e := tmul_eq_smul_one_tmul_padic a m
  have := Submodule.smul_mem (Submodule.span ℚ_[l] (Set.range (adicLimitToWeil (l := l) X i))) a
    (Submodule.subset_span ⟨⟨m.1, fun n m' h => m.2 n m' h⟩, rfl⟩)
  exact e ▸ this

theorem exists_generator_top_torsionCohomology {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp Qb} {d : ℕ} (hf : UnitarySimilitudeShimura.SP d f) [IsIntegral X] (n k : ℕ)
    (hk : k = 2 * d) : ∃ t : TorsionEtaleCohomology l X n k, ∀ x, ∃ a : ℤ_[l], x = a • t := by
  subst hk
  obtain ⟨T⟩ := TrFam.nonempty l d
  exact exists_generator_of_injective_zn n (T.t f n) (T.inj_of_integral hf n)

theorem rationalAdicCohomology_subsingleton {X : UnitarySimilitudeShimura.SmallScheme₃} {f : X ⟶ UnitarySimilitudeShimura.Sp Qb} {d : ℕ} (hf : UnitarySimilitudeShimura.SP d f) (i : ℕ) (hi : 2 * d < i) :
    Subsingleton (RationalAdicCohomology l X i) := by
  have : Subsingleton (IntegralAdicCohomology l X i) := ⟨fun a b => Subtype.ext (funext fun n =>
    (TorsionEtaleCohomology.torsionCohomology_subsingleton_of_SP (l := l) hf n i hi).elim _ _)⟩
  infer_instance

theorem exists_limit_pb_adicLimitToWeil_eq_pull {X Y : UnitarySimilitudeShimura.SmallScheme₃} (a : X ⟶ Y) (i : ℕ) (y : PerfectRingCohomology.EtaleCohomologyLimit l Y i) : ∃ x : PerfectRingCohomology.EtaleCohomologyLimit l X i,
    (∀ n, x.1 n = PerfectRingCohomology.EtaleCohomologyModPower.pb a (y.1 n)) ∧ adicLimitToWeil X i x = (W l).pull a i (adicLimitToWeil Y i y) := by
  obtain ⟨z, hz⟩ : ∃ z : IntegralAdicCohomology l X i, z = (IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull a (Zn l n) i) ⟨y.1, fun n m h => y.2 n m h⟩ :=
    ⟨_, rfl⟩
  refine ⟨⟨z.1, fun n m h => z.2 n m h⟩, fun n => ?_, ?_⟩
  · change z.1 n = _
    rw [hz, IntegralAdicCohomology.pull_apply]
    exact pull_zn_eq_hn_pb a n _
  · change (1 : ℚ_[l]) ⊗ₜ[ℤ_[l]] z = _
    rw [hz]
    exact (W_tmul_pull a i 1 ⟨y.1, fun n m h => y.2 n m h⟩).symm

theorem torsionCohomology_eq_zero_of_pb_cover {X : UnitarySimilitudeShimura.SmallScheme₃} (I : Type) [Fintype I] (V : I → UnitarySimilitudeShimura.SmallScheme₃) (a : ∀ k, V k ⟶ X)
    (ha : ∀ k, IsOpenImmersion (a k)) (hcov : ∀ x, ∃! k, x ∈ Set.range (a k)) (i n : ℕ) (x : TorsionEtaleCohomology l X n i)
    (hx : ∀ k, PerfectRingCohomology.EtaleCohomologyModPower.pb (a k) x = 0) : x = 0 := by
  refine (ConstantSheafCohomology.pull_injective_of_sum (M := Zn l n) a hcov i).1 (funext fun k => ?_)
  exact ((pull_zn_eq_hn_pb (a k) n x).trans (hx k)).trans (map_zero (ConstantSheafCohomology.pull (a k) (Zn l n) i)).symm

theorem exists_pairing_gal_equivariant (V : UnitarySimilitudeShimura.Coh l) (k : Fld) (w : HeightOneSpectrum (𝓞 k)) {X : UnitarySimilitudeShimura.SmallScheme₃}
    (f : X ⟶ UnitarySimilitudeShimura.Sp (UnitarySimilitudeShimura.LocalizedIntegers w)) (d i j : ℕ) (hf : UnitarySimilitudeShimura.SP d f)
    (H : ∀ (Y : UnitarySimilitudeShimura.SmallScheme₃) (F : Y ⟶ UnitarySimilitudeShimura.Sp Qb), UnitarySimilitudeShimura.SP d F → ∃ b : V.H Y i →ₗ[ℚ_[l]] V.H Y j →ₗ[ℚ_[l]] ℚ_[l],
      (∀ x, (∀ y, b x y = 0) → x = 0) ∧ ∀ (g : G) (γ : Y ⟶ Y), IsPullback γ F F (UnitarySimilitudeShimura.spectrumMap₂ (g : Qb →+* Qb)) → ∀ x y,
        eps l g ^ d * algebraMap ℚ_[l] (Ql l) (b (V.pull γ i x) (V.pull γ j y)) = algebraMap _ _ (b x y)) :
    ∃ b : V.H (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) i →ₗ[ℚ_[l]] V.H (UnitarySimilitudeShimura.bc f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) j →ₗ[ℚ_[l]] ℚ_[l],
      (∀ x, (∀ y, b x y = 0) → x = 0) ∧ ∀ g ∈ Gal k, ∀ x y,
        eps l g ^ d * algebraMap ℚ_[l] (Ql l)
          (b (V.gal f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) i g x) (V.gal f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) j g y)) = algebraMap _ _ (b x y) := by
  obtain ⟨b, h1, h2⟩ := H _ _ (sp_pullback_snd_spm hf (UnitarySimilitudeShimura.LocalizedIntegers.toQ w))
  exact ⟨b, h1, fun g hg => h2 g _ (isPullback_galoisAction k w f g hg)⟩

end EtaleCohomologyTheory
end
end
