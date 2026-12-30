import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
import Gln.Functoriality.SmallRank.Heights.UnitaryU22.ProductFormula
import Gln.Functoriality.SmallRank.Schemes.Correspondences.Compactification
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.PadicGroups.GL4.LatticesIwasawaDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.AnnihilatorsIdempotents
import Gln.Functoriality.SmallRank.HeckeAlgebras.UnitaryU22.SphericalOperators
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantInvariance
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.HermitianMatrixCells
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.NeatCongruenceSubgroups
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.LevelDescent
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Gln.Functoriality.SmallRank.NumberFields.CMFields.LargeDecompositionPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.MiddleDegreeCuspForm
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.DoubleCosetFunctions
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.LocalHeckeStatements
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace MultiadditiveCocyclePullback
variable {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]

def trM {G H : Type} [Group G] [Group H] (f : H →* G) :
    Rep.res f (Rep.trivial k G V) ⟶ Rep.trivial k H V :=
  Rep.ofHom (⟨LinearMap.id, fun _ => rfl⟩ :
    (Rep.res f (Rep.trivial k G V)).ρ.IntertwiningMap (Rep.trivial k H V).ρ)

def IsMultiAdditive {G : Type} [Group G] {n : ℕ} (c : (Fin n → G) → V) : Prop :=
  ∀ (g : Fin n → G) (i : Fin n) (a b : G),
    c (Function.update g i (a * b)) = c (Function.update g i a) + c (Function.update g i b)

def fn {G : Type} [Group G] {n : ℕ} (z : cocycles (Rep.trivial k G V) n) : (Fin n → G) → V :=
  iCocycles (Rep.trivial k G V) n z

theorem fn_inj {G : Type} [Group G] {n : ℕ} {z w : cocycles (Rep.trivial k G V) n} (h : fn z = fn w) : z = w :=
  (ModuleCat.mono_iff_injective (iCocycles (Rep.trivial k G V) n)).1 inferInstance h

theorem fn_map {G H : Type} [Group G] [Group H] (f : H →* G) {n : ℕ} (z : cocycles (Rep.trivial k G V) n) :
    fn (cocyclesMap f (trM f) n z) = fn z ∘ (fun g => f ∘ g) := by
  have := congrArg (fun u => u.hom z) (HomologicalComplex.cyclesMap_i (cochainsMap f (trM (k := k) (V := V) f)) n)
  exact this

def pull {G H : Type} [Group G] [Group H] (f : H →* G) (n : ℕ) :
    groupCohomology (Rep.trivial k G V) n →ₗ[k] groupCohomology (Rep.trivial k H V) n :=
  (groupCohomology.map f (trM f) n).hom

theorem pull_pi {G H : Type} [Group G] [Group H] (f : H →* G) {n : ℕ} (z : cocycles (Rep.trivial k G V) n) :
    pull f n (π _ n z) = π _ n (cocyclesMap f (trM f) n z) :=
  congrArg (fun u => u.hom z) (groupCohomology.π_map f (trM (k := k) (V := V) f) n)

theorem pull_pull {G H L : Type} [Group G] [Group H] [Group L] (f : H →* G) (g : L →* H) (n : ℕ)
    (x : groupCohomology (Rep.trivial k G V) n) : pull g n (pull f n x) = pull (f.comp g) n x := by
  induction x using groupCohomology_induction_on with
  | h z =>
    rw [pull_pi, pull_pi, pull_pi]
    congr 1
    apply fn_inj
    rw [fn_map, fn_map, fn_map]
    rfl

theorem pull_id {G : Type} [Group G] (n : ℕ) (x : groupCohomology (Rep.trivial k G V) n) :
    pull (MonoidHom.id G) n x = x := by
  induction x using groupCohomology_induction_on with
  | h z =>
    rw [pull_pi]
    congr 1
    apply fn_inj
    rw [fn_map]
    rfl

theorem multiAdditive_comp {G H : Type} [Group G] [Group H] (f : H →* G) {n : ℕ} {c : (Fin n → G) → V} (h : IsMultiAdditive c) :
    IsMultiAdditive (c ∘ (fun g : Fin n → H => f ∘ g)) := by
  intro g i a b
  have e : ∀ u : H, f ∘ Function.update g i u = Function.update (f ∘ g) i (f u) := fun u =>
    Function.comp_update _ _ _ _
  simp only [Function.comp_apply, e, map_mul]
  exact h _ _ _ _

def HasMultiAdditiveCocycles (k V G : Type) [CommRing k] [AddCommGroup V] [Module k V] [Group G] : Prop :=
  ∀ (n : ℕ) (x : groupCohomology (Rep.trivial k G V) n),
    ∃ z : cocycles (Rep.trivial k G V) n, IsMultiAdditive (fn z) ∧ π _ n z = x

theorem multiAdditive_cocyclesMap {G H : Type} [Group G] [Group H] (f : H →* G) {n : ℕ} {z : cocycles (Rep.trivial k G V) n}
    (h : IsMultiAdditive (fn z)) : IsMultiAdditive (fn (cocyclesMap f (trM f) n z)) := by
  rw [fn_map]; exact multiAdditive_comp f h

theorem ML_of_mulEquiv {G H : Type} [Group G] [Group H] (e : H ≃* G) (h : HasMultiAdditiveCocycles k V G) : HasMultiAdditiveCocycles k V H := by
  intro n x
  obtain ⟨z, hz, hx⟩ := h n (pull e.symm.toMonoidHom n x)
  refine ⟨_, multiAdditive_cocyclesMap e.toMonoidHom hz, ?_⟩
  rw [← pull_pi, hx, pull_pull]
  have : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id H := by ext u; simp
  rw [this, pull_id]

theorem ML_of_subsingleton {G : Type} [Group G] [Subsingleton G] : HasMultiAdditiveCocycles k V G := by
  intro n x
  cases n with
  | zero =>
    induction x using groupCohomology_induction_on with
    | h z => exact ⟨z, fun g i => i.elim0, rfl⟩
  | succ n =>
    have hz := (isZero_groupCohomology_succ_of_subsingleton (Rep.trivial k G V) n)
    have : Subsingleton (groupCohomology (Rep.trivial k G V) (n + 1)) :=
      ModuleCat.subsingleton_of_isZero hz
    refine ⟨0, ?_, Subsingleton.elim _ _⟩
    have e : fn (0 : cocycles (Rep.trivial k G V) (n + 1)) = 0 :=
      map_zero (iCocycles (Rep.trivial k G V) (n + 1)).hom
    intro g i a b
    rw [e]
    simp

theorem fn_add {G : Type} [Group G] {n : ℕ} (z w : cocycles (Rep.trivial k G V) n) :
    fn (z + w) = fn z + fn w :=
  map_add (iCocycles (Rep.trivial k G V) n).hom z w

theorem isMultiAdditive_add {G : Type} [Group G] {n : ℕ} {c d : (Fin n → G) → V} (h : IsMultiAdditive c) (h' : IsMultiAdditive d) : IsMultiAdditive (c + d) := by
  intro g i a b
  simp only [Pi.add_apply, h g i a b, h' g i a b]
  abel

theorem multiAdditive_update_one {G : Type} [Group G] {n : ℕ} {c : (Fin n → G) → V} (h : IsMultiAdditive c) (g : Fin n → G) (i : Fin n) :
    c (Function.update g i 1) = 0 := by
  have := h g i 1 1
  rw [mul_one] at this
  simpa using this

theorem multiAdditive_update_pow {G : Type} [Group G] {n : ℕ} {c : (Fin n → G) → V} (h : IsMultiAdditive c) (g : Fin n → G) (i : Fin n)
    (a : G) (l : ℕ) : c (Function.update g i (a ^ l)) = l • c (Function.update g i a) := by
  induction l with
  | zero => simpa using multiAdditive_update_one h g i
  | succ l ih => rw [pow_succ, h, ih, succ_nsmul]

theorem multiAdditive_comp_eq_of_mul_pow {G : Type} [Group G] {n : ℕ} {c : (Fin n → G) → V} (h : IsMultiAdditive c) (l : ℕ) (hl : ∀ v : V, l • v = 0)
    (φ : G → G) (hφ : ∀ a, ∃ b, φ a = a * b ^ l) (g : Fin n → G) : c (φ ∘ g) = c g := by
  classical
  have key : ∀ S : Finset (Fin n), c (fun i => if i ∈ S then φ (g i) else g i) = c g := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      obtain ⟨b, hb⟩ := hφ (g j)
      set u : Fin n → G := fun i => if i ∈ S then φ (g i) else g i with hu
      have e1 : (fun i => if i ∈ insert j S then φ (g i) else g i) = Function.update u j (g j * b ^ l) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hb]
        · simp [hij, hu, Finset.mem_insert]
      have e2 : Function.update u j (g j) = u := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [hu, hj]
        · simp [hij]
      rw [e1, h, multiAdditive_update_pow h, hl, add_zero, e2, ih]
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this

end MultiadditiveCocyclePullback
end ModularityOverCMFields
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace MultiadditiveCocyclePullback
variable {k V G : Type} [CommRing k] [AddCommGroup V] [Module k V] [Group G]

def IntTranslationSet (_ : G →* Multiplicative ℤ) : Type := ℤ

def IntTranslationSet.val {t : G →* Multiplicative ℤ} (m : IntTranslationSet t) : ℤ := m

def IntTranslationSet.mk (t : G →* Multiplicative ℤ) (m : ℤ) : IntTranslationSet t := m

instance (t : G →* Multiplicative ℤ) : MulAction G (IntTranslationSet t) where
  smul g m := IntTranslationSet.mk t (m.val + Multiplicative.toAdd (t g))
  one_smul m := by
    show IntTranslationSet.mk t (m.val + Multiplicative.toAdd (t 1)) = m
    rw [map_one, toAdd_one]
    exact add_zero m.val
  mul_smul a b m := by
    show IntTranslationSet.mk t (m.val + Multiplicative.toAdd (t (a * b))) =
      IntTranslationSet.mk t (m.val + Multiplicative.toAdd (t b) + Multiplicative.toAdd (t a))
    simp only [map_mul, toAdd_mul]
    congr 1
    ring

theorem val_smul (t : G →* Multiplicative ℤ) (g : G) (m : IntTranslationSet t) :
    (g • m).val = m.val + Multiplicative.toAdd (t g) := rfl

def dLin (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (t : G →* Multiplicative ℤ) :
    (IntTranslationSet t → V) →ₗ[k] (IntTranslationSet t → V) where
  toFun F y := F (IntTranslationSet.mk t (y.val + 1)) - F y
  map_add' F F' := by funext y; simp only [Pi.add_apply]; abel
  map_smul' r F := by funext y; simp [smul_sub]

def DifferenceRepHom (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (t : G →* Multiplicative ℤ) :
    ArithmeticGroupCohomology.funRep (IntTranslationSet t) (Rep.trivial k G V) ⟶ ArithmeticGroupCohomology.funRep (IntTranslationSet t) (Rep.trivial k G V) :=
  Rep.ofHom ⟨dLin k V t, fun g => LinearMap.ext fun F => by
    funext y
    show F (g⁻¹ • IntTranslationSet.mk t (y.val + 1)) - F (g⁻¹ • y) = F (IntTranslationSet.mk t ((g⁻¹ • y).val + 1)) - F (g⁻¹ • y)
    congr 2
    show IntTranslationSet.mk t ((IntTranslationSet.mk t (y.val + 1)).val + _) = IntTranslationSet.mk t (y.val + _ + 1)
    congr 1
    show y.val + 1 + _ = _
    ring⟩

def DifferenceShortComplex (k V : Type) [CommRing k] [AddCommGroup V] [Module k V] (t : G →* Multiplicative ℤ) :
    ShortComplex (Rep k G) :=
  ShortComplex.mk (ArithmeticGroupCohomology.constHom (IntTranslationSet t) (Rep.trivial k G V)) (DifferenceRepHom k V t) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    funext y
    exact sub_self v)

def psum {W : Type} [AddCommGroup W] (F : ℤ → W) : ℤ → W
  | Int.ofNat n => ∑ i ∈ Finset.range n, F i
  | Int.negSucc n => - ∑ i ∈ Finset.range (n + 1), F (-1 - i)

theorem psum_step {W : Type} [AddCommGroup W] (F : ℤ → W) (y : ℤ) : psum F (y + 1) - psum F y = F y := by
  cases y with
  | ofNat n =>
    show psum F (Int.ofNat (n + 1)) - psum F (Int.ofNat n) = _
    simp [psum, Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      show psum F (Int.ofNat 0) - psum F (Int.negSucc 0) = _
      simp [psum]
    | succ m =>
      have : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [this]
      simp only [psum]
      rw [Finset.sum_range_succ _ (m + 1)]
      have : (-1 - ((m + 1 : ℕ) : ℤ)) = Int.negSucc (m + 1) := by omega
      rw [this]
      abel

theorem SC_exact (t : G →* Multiplicative ℤ) : (DifferenceShortComplex k V t).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep k G) (ModuleCat k)),
      ShortComplex.moduleCat_exact_iff]
    intro F hF
    have h1 : ∀ y : IntTranslationSet t, F (IntTranslationSet.mk t (y.val + 1)) = F y := fun y =>
      sub_eq_zero.1 (congrFun hF y)
    have h2 : ∀ m : ℤ, F (IntTranslationSet.mk t m) = F (IntTranslationSet.mk t 0) := by
      intro m
      induction m using Int.induction_on with
      | zero => rfl
      | succ i ih => rw [← ih]; exact h1 (IntTranslationSet.mk t i)
      | pred i ih =>
        rw [← ih]
        have := h1 (IntTranslationSet.mk t (-(i : ℤ) - 1))
        rw [← this]
        congr 2
        show -(i : ℤ) - 1 + 1 = -(i : ℤ)
        ring
    exact ⟨F (IntTranslationSet.mk t 0), by funext y; exact (h2 y.val).symm⟩
  · refine (Rep.mono_iff_injective _).2 fun v w h => ?_
    exact congrFun h (IntTranslationSet.mk t 0)
  · refine (Rep.epi_iff_surjective _).2 fun F => ?_
    refine ⟨fun y => psum (fun m => F (IntTranslationSet.mk t m)) y.val, ?_⟩
    funext y
    exact psum_step (fun m => F (IntTranslationSet.mk t m)) y.val

end MultiadditiveCocyclePullback
end ModularityOverCMFields
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace MultiadditiveCocyclePullback
variable {k V G : Type} [CommRing k] [AddCommGroup V] [Module k V] [Group G]

theorem trivial_cocycle_identity (j : ℕ) (zz : cocycles (Rep.trivial k G V) j) (g : Fin (j + 1) → G) :
    fn zz (fun i => g i.succ) + ∑ i : Fin (j + 1), (-1 : k) ^ ((i : ℕ) + 1) •
      fn zz (Fin.contractNth i (· * ·) g) = 0 := by
  have h0 := (inhomogeneousCochains (Rep.trivial k G V)).iCycles_d j (j + 1)
  rw [inhomogeneousCochains.d_def] at h0
  exact congrFun (congrArg (fun u => u.hom zz) h0) g

theorem multiAdditive_smul_tail (t : G →* Multiplicative ℤ) {j : ℕ} {c : (Fin j → G) → V} (h : IsMultiAdditive c) :
    IsMultiAdditive (fun g : Fin (j + 1) → G => (-(Multiplicative.toAdd (t (g 0)))) • c (Fin.tail g)) := by
  intro g i a b
  induction i using Fin.cases with
  | zero =>
    simp only [Function.update_self, Fin.tail_update_zero, map_mul, toAdd_mul, neg_add, add_smul]
  | succ i =>
    simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ, h _ i a b, smul_add]

theorem delta_form (t : G →* Multiplicative ℤ) (j : ℕ) (zz : cocycles (Rep.trivial k G V) j) :
    ∃ W : cocycles (Rep.trivial k G V) (j + 1),
      fn W = (fun g => (-(Multiplicative.toAdd (t (g 0)))) • fn zz (Fin.tail g)) ∧
      groupCohomology.δ (SC_exact (k := k) (V := V) t) j (j + 1) rfl
        (π (ArithmeticGroupCohomology.funRep (IntTranslationSet t) (Rep.trivial k G V)) j
          (cocyclesMap (MonoidHom.id G) (ArithmeticGroupCohomology.constHom (IntTranslationSet t) (Rep.trivial k G V)) j zz)) =
        π (Rep.trivial k G V) (j + 1) W := by
  have hcoc := trivial_cocycle_identity j zz
  let c : (Fin j → G) → V := fn zz
  let E := ArithmeticGroupCohomology.funRep (IntTranslationSet t) (Rep.trivial k G V)
  let Z := cocyclesMap (MonoidHom.id G) (ArithmeticGroupCohomology.constHom (IntTranslationSet t) (Rep.trivial k G V)) j zz
  let z0 : (Fin j → G) → (IntTranslationSet t → V) := fun g _ => c g
  have hZ : iCocycles E j Z = z0 := congrArg (fun u => u.hom zz)
    (HomologicalComplex.cyclesMap_i (cochainsMap (MonoidHom.id G) (ArithmeticGroupCohomology.constHom (IntTranslationSet t) (Rep.trivial k G V))) j)
  have hz0 : (inhomogeneousCochains E).d j (j + 1) z0 = 0 := by
    rw [← hZ]
    exact congrArg (fun u => u.hom Z) ((inhomogeneousCochains E).iCycles_d j (j + 1))
  let y : (Fin j → G) → (IntTranslationSet t → V) := fun g m => m.val • c g
  have hy : (cochainsMap (A := (DifferenceShortComplex k V t).X₂) (B := (DifferenceShortComplex k V t).X₃) (MonoidHom.id G) (DifferenceShortComplex k V t).g).f j y = z0 := by
    funext g m
    show (m.val + 1) • c g - m.val • c g = c g
    rw [add_smul, one_smul]
    abel
  let x : (Fin (j + 1) → G) → V := fun g => (-(Multiplicative.toAdd (t (g 0)))) • c (Fin.tail g)
  have hx : (DifferenceShortComplex k V t).f.hom ∘ x = (inhomogeneousCochains E).d j (j + 1) y := by
    rw [inhomogeneousCochains.d_def]
    funext g m
    show x g = (E.ρ (g 0) (y fun i => g i.succ) + Finset.univ.sum fun i : Fin (j + 1) =>
      (-1 : k) ^ ((i : ℕ) + 1) • y (Fin.contractNth i (· * ·) g)) m
    rw [Pi.add_apply, Finset.sum_apply]
    show x g = ((g 0)⁻¹ • m).val • c (fun i => g i.succ) + ∑ i : Fin (j + 1),
      (-1 : k) ^ ((i : ℕ) + 1) • m.val • c (Fin.contractNth i (· * ·) g)
    have hv : ((g 0)⁻¹ • m).val = m.val - Multiplicative.toAdd (t (g 0)) := by
      rw [val_smul, map_inv, toAdd_inv]; ring
    have hs : ∑ i : Fin (j + 1), (-1 : k) ^ ((i : ℕ) + 1) • m.val • c (Fin.contractNth i (· * ·) g) =
        m.val • ∑ i : Fin (j + 1), (-1 : k) ^ ((i : ℕ) + 1) • c (Fin.contractNth i (· * ·) g) := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    have h3 : ∑ i : Fin (j + 1), (-1 : k) ^ ((i : ℕ) + 1) • c (Fin.contractNth i (· * ·) g) =
        - c (fun i => g i.succ) := eq_neg_of_add_eq_zero_right (hcoc g)
    rw [hv, sub_smul, hs, h3, smul_neg]
    show (-(Multiplicative.toAdd (t (g 0)))) • c (fun i => g i.succ) = _
    rw [neg_smul]
    abel
  have main := groupCohomology.δ_apply (SC_exact (k := k) (V := V) t) (rfl : j + 1 = j + 1) z0 hz0 y hy x hx
  refine ⟨cocyclesMkOfCompEqD (SC_exact (k := k) (V := V) t) hx, iCocycles_mk _ _, ?_⟩
  have hZ2 : Z = cocyclesMk z0 (by simpa [CochainComplex.of.d] using! hz0) :=
    (ModuleCat.mono_iff_injective (iCocycles E j)).1 inferInstance (by rw [hZ, iCocycles_mk])
  show groupCohomology.δ (SC_exact (k := k) (V := V) t) j (j + 1) rfl (π E j Z) = _
  rw [hZ2]
  exact main

theorem ML_of_ML_ker_of_retraction (t : G →* Multiplicative ℤ) (s : G) (hs : Multiplicative.toAdd (t s) = 1) (r : G →* t.ker)
    (hr : r.comp t.ker.subtype = MonoidHom.id _) (h : HasMultiAdditiveCocycles k V t.ker) : HasMultiAdditiveCocycles k V G := by
  intro n x
  cases n with
  | zero =>
    induction x using groupCohomology_induction_on with
    | h z => exact ⟨z, fun g i => i.elim0, rfl⟩
  | succ j =>
  have htr : ∀ y : IntTranslationSet t, ∃ γ : G, γ • IntTranslationSet.mk t 0 = y := fun y => ⟨s ^ y.val, by
    show IntTranslationSet.mk t (0 + Multiplicative.toAdd (t (s ^ y.val))) = y
    rw [map_zpow, toAdd_zpow, hs, zero_add, smul_eq_mul, mul_one]
    rfl⟩
  have hP : ∀ γ, γ ∈ t.ker ↔ γ • IntTranslationSet.mk t 0 = IntTranslationSet.mk t 0 := fun γ => by
    rw [MonoidHom.mem_ker]
    show _ ↔ (0 + Multiplicative.toAdd (t γ) : ℤ) = 0
    rw [zero_add]
    exact ⟨fun e => by rw [e]; rfl, fun e => Multiplicative.toAdd.injective e⟩
  obtain ⟨e1, he1⟩ := ArithmeticGroupCohomology.shapiroLemma_holds k G (IntTranslationSet t) (IntTranslationSet.mk t 0) t.ker (Rep.trivial k G V) htr hP (j + 1)
  obtain ⟨e0, he0⟩ := ArithmeticGroupCohomology.shapiroLemma_holds k G (IntTranslationSet t) (IntTranslationSet.mk t 0) t.ker (Rep.trivial k G V) htr hP j
  obtain ⟨z1, hz1, hpz1⟩ := h (j + 1) (pull t.ker.subtype (j + 1) x)
  have hY : π _ _ (cocyclesMap r (trM r) (j + 1) z1) = pull r _ (pull t.ker.subtype _ x) := by
    rw [← pull_pi, hpz1]
  have hx' : pull t.ker.subtype _ (x - π _ _ (cocyclesMap r (trM r) (j + 1) z1)) = 0 := by
    rw [map_sub, hY, pull_pull, hr, pull_id, sub_self]
  have h1 : ArithmeticGroupCohomology.toStr (IntTranslationSet t) (Rep.trivial k G V) (j + 1) (x - π _ _ (cocyclesMap r (trM r) (j + 1) z1)) = 0 :=
    e1.injective (by rw [he1, map_zero]; exact hx')
  obtain ⟨w, hw⟩ := (ArithmeticGroupCohomology.ShapiroFreeRep.exact_one (SC_exact (k := k) (V := V) t) j _).1 h1
  obtain ⟨z0, hz0, hpz0⟩ := h j (e0 w)
  have hw' : w = ArithmeticGroupCohomology.toStr (IntTranslationSet t) (Rep.trivial k G V) j (π _ _ (cocyclesMap r (trM r) j z0)) :=
    e0.injective (by
      rw [he0]
      show e0 w = pull t.ker.subtype j (π _ _ (cocyclesMap r (trM r) j z0))
      rw [← pull_pi, pull_pull, hr, pull_id, hpz0])
  obtain ⟨W, hW, hδ⟩ := delta_form (k := k) (V := V) t j (cocyclesMap r (trM r) j z0)
  refine ⟨cocyclesMap r (trM r) (j + 1) z1 + W, ?_, ?_⟩
  · rw [fn_add]
    exact isMultiAdditive_add (multiAdditive_cocyclesMap r hz1) (hW ▸ multiAdditive_smul_tail t (multiAdditive_cocyclesMap r hz0))
  · have h2 : π (Rep.trivial k G V) (j + 1) W = x - π _ _ (cocyclesMap r (trM r) (j + 1) z1) := by
      rw [← hδ, ← hw, hw']
      congr 1
      exact (congrArg (fun u => u.hom (cocyclesMap r (trM (k := k) (V := V) r) j z0)) (groupCohomology.π_map (A := Rep.trivial k G V)
        (B := ArithmeticGroupCohomology.funRep (IntTranslationSet t) (Rep.trivial k G V)) (MonoidHom.id G)
        (ArithmeticGroupCohomology.constHom (IntTranslationSet t) (Rep.trivial k G V)) j)).symm
    rw [map_add, h2]
    abel

end MultiadditiveCocyclePullback
end ModularityOverCMFields
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
namespace MultiadditiveCocyclePullback
variable {k V : Type} [CommRing k] [AddCommGroup V] [Module k V]

def kerEquiv (A : Type) [Group A] :
    (MonoidHom.snd A (Multiplicative ℤ)).ker ≃* A where
  toFun g := g.1.1
  invFun a := ⟨(a, 1), rfl⟩
  left_inv g := Subtype.ext (Prod.ext rfl (Eq.symm g.2))
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem ML_prod_multiplicative_int (A : Type) [Group A] (h : HasMultiAdditiveCocycles k V A) : HasMultiAdditiveCocycles k V (A × Multiplicative ℤ) := by
  refine ML_of_ML_ker_of_retraction (MonoidHom.snd A (Multiplicative ℤ)) (1, Multiplicative.ofAdd 1) rfl
    ((kerEquiv A).symm.toMonoidHom.comp (MonoidHom.fst A (Multiplicative ℤ))) ?_
    (ML_of_mulEquiv (kerEquiv A) h)
  ext g
  · rfl
  · exact Eq.symm g.2

def splitEquiv (r : ℕ) : Multiplicative (Fin (r + 1) → ℤ) ≃* Multiplicative (Fin r → ℤ) × Multiplicative ℤ where
  toFun v := (Multiplicative.ofAdd (Fin.tail v.toAdd), Multiplicative.ofAdd (v.toAdd 0))
  invFun p := Multiplicative.ofAdd (Fin.cons p.2.toAdd p.1.toAdd)
  left_inv v := by simp
  right_inv p := by simp
  map_mul' _ _ := rfl

theorem ML_multiplicative_pi_int (r : ℕ) : HasMultiAdditiveCocycles k V (Multiplicative (Fin r → ℤ)) := by
  induction r with
  | zero =>
    have : Subsingleton (Multiplicative (Fin 0 → ℤ)) := inferInstanceAs (Subsingleton (Fin 0 → ℤ))
    exact ML_of_subsingleton
  | succ r ih => exact ML_of_mulEquiv (splitEquiv r) (ML_prod_multiplicative_int _ ih)

end MultiadditiveCocyclePullback
end ModularityOverCMFields

theorem ArithmeticGroupCohomology.multiFix : ArithmeticGroupCohomology.MultiFix := by
  intro k A V _ _ _ _ r l e φ hφ hl b x
  obtain ⟨z, hz, rfl⟩ := ModularityOverCMFields.MultiadditiveCocyclePullback.ML_of_mulEquiv e (ModularityOverCMFields.MultiadditiveCocyclePullback.ML_multiplicative_pi_int r) b x
  show ModularityOverCMFields.MultiadditiveCocyclePullback.pull φ b (π _ b z) = π _ b z
  rw [ModularityOverCMFields.MultiadditiveCocyclePullback.pull_pi]
  congr 1
  apply ModularityOverCMFields.MultiadditiveCocyclePullback.fn_inj
  rw [ModularityOverCMFields.MultiadditiveCocyclePullback.fn_map]
  funext g
  exact ModularityOverCMFields.MultiadditiveCocyclePullback.multiAdditive_comp_eq_of_mul_pow hz l hl φ hφ g

end
end
section
open Matrix NumberField
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.EquivariantEndomorphismAction
open Sum ModularityOverCMFields.LocalComponentsOrbitFinite
variable {A : Type} [CommRing A] [StarRing A]
abbrev SquareMatrixFour (A : Type) : Type := Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) A

def formAdjoint₂ (X : SquareMatrixFour A) : SquareMatrixFour A := UnitaryLift.EvenFormMatrix 2 A * Xᴴ * UnitaryLift.EvenFormMatrix 2 A

theorem formAdjoint_apply (X : SquareMatrixFour A) (i j) : formAdjoint₂ X i j = star (X j.swap i.swap) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [formAdjoint₂, UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]

theorem formAdjoint_mul (X Y : SquareMatrixFour A) : formAdjoint₂ (X * Y) = formAdjoint₂ Y * formAdjoint₂ X := by
  simp only [formAdjoint₂, conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (UnitaryLift.EvenFormMatrix 2 A) (UnitaryLift.EvenFormMatrix 2 A), UnitaryLift.evenFormMatrix_mul_self, Matrix.one_mul]

theorem formAdjoint_mat_eq_inv (g : UnitaryLift.EvenUnitaryGroup 2 A) : formAdjoint₂ (UnitaryLift.mat g) = UnitaryLift.mat g⁻¹ := by
  ext i j; rw [formAdjoint_apply, mat_inv]

theorem mat_mul (g h : UnitaryLift.EvenUnitaryGroup 2 A) : UnitaryLift.mat (g * h) = UnitaryLift.mat g * UnitaryLift.mat h := rfl

def scM (P : SquareMatrixFour A) (x y : A) : SquareMatrixFour A := 1 + (x - 1) • P + (y - 1) • formAdjoint₂ P

theorem formAdjoint_scM (P : SquareMatrixFour A) (x y : A) : formAdjoint₂ (scM P x y) = scM P (star y) (star x) := by
  ext i j
  simp only [scM, formAdjoint_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, star_add, star_mul', star_sub, star_one, swap_swap,
    star_star, one_apply, apply_ite star, star_zero, swap_leftInverse.injective.eq_iff, eq_comm (a := j)]
  ring

theorem scM_mul_scM (P : SquareMatrixFour A) (h1 : P * P = P) (h2 : P * formAdjoint₂ P = 0) (h3 : formAdjoint₂ P * P = 0) (x y x' y' : A) :
    scM P x y * scM P x' y' = scM P (x * x') (y * y') := by
  have h4 : formAdjoint₂ P * formAdjoint₂ P = formAdjoint₂ P := by rw [← formAdjoint_mul, h1]
  simp only [scM, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4, one_mul, mul_one, smul_zero]
  module

def scU (P : SquareMatrixFour A) (h1 : P * P = P) (h2 : P * formAdjoint₂ P = 0) (h3 : formAdjoint₂ P * P = 0) (x y : A) (h : x * star y = 1) :
    UnitaryLift.EvenUnitaryGroup 2 A := UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self (scM P x y) (by
  have e : scM P x y * formAdjoint₂ (scM P x y) = 1 := by
    have : y * star x = 1 := by simpa [mul_comm] using congrArg star h
    rw [formAdjoint_scM, scM_mul_scM P h1 h2 h3, h, this]; simp [scM]
  have := congrArg (· * UnitaryLift.EvenFormMatrix 2 A) e
  simpa only [formAdjoint₂, Matrix.mul_assoc, UnitaryLift.evenFormMatrix_mul_self, Matrix.mul_one, Matrix.one_mul] using this)

structure IsKlingenLeviShape (m : SquareMatrixFour A) (x y : A) : Prop where
  a1 : m (inl 1) (inl 0) = 0
  a2 : m (inr 0) (inl 0) = 0
  a3 : m (inr 1) (inl 0) = 0
  a4 : m (inr 0) (inl 1) = 0
  a5 : m (inr 0) (inr 1) = 0
  b1 : m (inl 0) (inl 0) = x
  b2 : m (inr 0) (inr 0) = y
  b3 : m (inl 1) (inl 1) = 1
  b4 : m (inr 1) (inr 1) = 1
  b5 : m (inl 1) (inr 1) = 0
  b6 : m (inr 1) (inl 1) = 0

theorem forall4 {p : UnitaryLift.EvenUnitaryIndex 2 → Prop} : (∀ i, p i) ↔ p (inl 0) ∧ p (inl 1) ∧ p (inr 0) ∧ p (inr 1) := by
  simp [Sum.forall, Fin.forall_fin_two, and_assoc]

theorem mul_apply_four_terms (X Y : SquareMatrixFour A) (i j) : (X * Y) i j = X i (inl 0) * Y (inl 0) j + X i (inl 1) * Y (inl 1) j +
    (X i (inr 0) * Y (inr 0) j + X i (inr 1) * Y (inr 1) j) := by
  simp [mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem mem_klingen_iff_entries_eq_zero {g : UnitaryLift.EvenUnitaryGroup 2 A} : g ∈ klingen A ↔ UnitaryLift.mat g (inl 1) (inl 0) = 0 ∧ UnitaryLift.mat g (inr 0) (inl 0) = 0 ∧
    UnitaryLift.mat g (inr 1) (inl 0) = 0 ∧ UnitaryLift.mat g (inr 0) (inl 1) = 0 ∧ UnitaryLift.mat g (inr 0) (inr 1) = 0 := by
  show (∀ i, i ≠ inl 0 → UnitaryLift.mat g i (inl 0) = 0 ∧ UnitaryLift.mat g⁻¹ i (inl 0) = 0) ↔ _
  simp only [mat_inv, star_eq_zero, forall4]
  simp
  tauto

def wt4 : UnitaryLift.EvenUnitaryIndex 2 → ℕ := Sum.elim ![0, 1] ![2, 1]
def leviBlockPart (m : SquareMatrixFour A) : SquareMatrixFour A := of fun i j => if wt4 i = wt4 j then m i j else 0
def dgM (x y : A) : SquareMatrixFour A := diagonal (Sum.elim ![x, 1] ![y, 1])

def klingenLeviHom : klingen A →* SquareMatrixFour A where
  toFun g := leviBlockPart (UnitaryLift.mat g.1)
  map_one' := by
    refine Matrix.ext ?_
    simp [forall4, leviBlockPart, wt4, UnitaryLift.mat]
  map_mul' g h := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := mem_klingen_iff_entries_eq_zero.1 g.2
    obtain ⟨b1, b2, b3, b4, b5⟩ := mem_klingen_iff_entries_eq_zero.1 h.2
    refine Matrix.ext ?_
    simp only [forall4, Subgroup.coe_mul, mat_mul, mul_apply_four_terms, leviBlockPart, of_apply]
    simp [wt4, *]

theorem klingenLeviHom_eq_diagonal_iff {g : klingen A} {x y : A} : klingenLeviHom g = dgM x y ↔ IsKlingenLeviShape (UnitaryLift.mat g.1) x y := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := mem_klingen_iff_entries_eq_zero.1 g.2
  rw [← Matrix.ext_iff]
  simp only [forall4]
  simp [klingenLeviHom, leviBlockPart, wt4, dgM]
  exact ⟨fun h => ⟨a1, a2, a3, a4, a5, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto⟩,
    fun h => by simp [h.b1, h.b2, h.b3, h.b4, h.b5, h.b6]⟩

theorem leviDiagonal_one_one : dgM (1 : A) 1 = 1 := by
  refine Matrix.ext ?_
  simp [forall4, dgM]

theorem leviDiagonal_mul_leviBlockPart_comm (x y : A) (m : SquareMatrixFour A) : dgM x y * leviBlockPart m = leviBlockPart m * dgM x y := by
  refine Matrix.ext ?_
  simp only [forall4, dgM, diagonal_mul, mul_diagonal]
  simp [leviBlockPart, wt4, mul_comm]

theorem entries_eq_zero_of_shp_one_one {g : UnitaryLift.EvenUnitaryGroup 2 A} (h : IsKlingenLeviShape (UnitaryLift.mat g) 1 1) (h1 : UnitaryLift.mat g (inl 0) (inl 1) = 0)
    (h2 : UnitaryLift.mat g (inl 0) (inr 1) = 0) : UnitaryLift.mat g (inl 1) (inr 0) = 0 ∧ UnitaryLift.mat g (inr 1) (inr 0) = 0 := by
  have e : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have e1 := congrFun (congrFun e (inl 0)) (inr 1)
  have e2 := congrFun (congrFun e (inl 0)) (inl 1)
  rw [mul_apply_four_terms] at e1 e2
  simp [mat_inv, h1, h2, h.a1, h.a3, h.b1] at e1 e2
  exact ⟨e1, e2⟩

def prM (ρ : UnitaryLift.EvenUnitaryIndex 2 → A) : SquareMatrixFour A := of fun i j => if i = inl 0 then ρ j else 0
def IsNormalisedIsotropic (ρ : UnitaryLift.EvenUnitaryIndex 2 → A) : Prop := ρ (inl 0) = 1 ∧
  ρ (inl 0) * star (ρ (inr 0)) + ρ (inl 1) * star (ρ (inr 1)) +
    (ρ (inr 0) * star (ρ (inl 0)) + ρ (inr 1) * star (ρ (inl 1))) = 0

theorem prM_idempotent_and_adjoint_orthogonal {ρ : UnitaryLift.EvenUnitaryIndex 2 → A} (h : IsNormalisedIsotropic ρ) :
    prM ρ * prM ρ = prM ρ ∧ prM ρ * formAdjoint₂ (prM ρ) = 0 ∧ formAdjoint₂ (prM ρ) * prM ρ = 0 := by
  refine ⟨Matrix.ext ?_, Matrix.ext ?_, Matrix.ext ?_⟩
  · simp only [forall4, mul_apply_four_terms]
    simp [prM, h.1]
  · simp only [forall4, mul_apply_four_terms, formAdjoint_apply]
    simpa [prM] using h.2
  · simp only [forall4, mul_apply_four_terms, formAdjoint_apply]
    simp [prM]

def yU {ρ : UnitaryLift.EvenUnitaryIndex 2 → A} (h : IsNormalisedIsotropic ρ) (x y : A) (hx : x * star y = 1) : UnitaryLift.EvenUnitaryGroup 2 A :=
  scU (prM ρ) (prM_idempotent_and_adjoint_orthogonal h).1 (prM_idempotent_and_adjoint_orthogonal h).2.1 (prM_idempotent_and_adjoint_orthogonal h).2.2 x y hx

theorem mat_yU_eq_scM {ρ : UnitaryLift.EvenUnitaryIndex 2 → A} (h : IsNormalisedIsotropic ρ) (x y : A) (hx : x * star y = 1) :
    UnitaryLift.mat (yU h x y hx) = scM (prM ρ) x y := rfl

theorem shp_mat_yU {ρ : UnitaryLift.EvenUnitaryIndex 2 → A} (h : IsNormalisedIsotropic ρ) (x y : A) (hx : x * star y = 1) : IsKlingenLeviShape (UnitaryLift.mat (yU h x y hx)) x y := by
  rw [mat_yU_eq_scM]
  constructor <;> simp [scM, prM, formAdjoint_apply, h.1]

theorem mem_borelU_of_isKlingenLeviShape {g : UnitaryLift.EvenUnitaryGroup 2 A} {x y : A} (h : IsKlingenLeviShape (UnitaryLift.mat g) x y) : g ∈ borelU A := by
  refine ⟨mem_klingen_iff_entries_eq_zero.2 ⟨h.a1, h.a2, h.a3, h.a4, h.a5⟩, ?_⟩
  show (UnitaryLift.mat g).toBlocks₂₁ = 0
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toBlocks₂₁, h.a2, h.a3, h.a4, h.b6]

variable {R : Subgroup (UnitaryLift.EvenUnitaryGroup 2 A)} (hR : R ≤ klingen A)
def klingenLeviHomRestrict : R →* SquareMatrixFour A := klingenLeviHom.comp (Subgroup.inclusion hR)

theorem mk_eq {y z : R} : (y : R ⧸ (klingenLeviHomRestrict hR).ker) = z ↔ klingenLeviHomRestrict hR y = klingenLeviHomRestrict hR z := by
  rw [QuotientGroup.eq, MonoidHom.mem_ker]
  refine ⟨fun h => ?_, fun h => by rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]⟩
  have := congrArg (klingenLeviHomRestrict hR y * ·) h
  simp only [← map_mul, mul_inv_cancel_left, mul_one] at this
  exact this.symm

theorem mem_ker_levR_iff_shp {a : R} : a ∈ (klingenLeviHomRestrict hR).ker ↔ IsKlingenLeviShape (UnitaryLift.mat a.1) 1 1 := by
  rw [MonoidHom.mem_ker, ← leviDiagonal_one_one]
  exact klingenLeviHom_eq_diagonal_iff

theorem cen_mod {z : R} {x y : A} (hz : IsKlingenLeviShape (UnitaryLift.mat z.1) x y) (q : R ⧸ (klingenLeviHomRestrict hR).ker) :
    (z : R ⧸ (klingenLeviHomRestrict hR).ker) * q = q * z := by
  induction q using QuotientGroup.induction_on with
  | H q =>
    have e : klingenLeviHomRestrict hR z = dgM x y := klingenLeviHom_eq_diagonal_iff.2 hz
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mk_eq, map_mul, map_mul, e]
    exact leviDiagonal_mul_leviBlockPart_comm x y _

theorem mk_eq_iff_isKlingenLeviShape {z y : R} {x x' : A} (hz : IsKlingenLeviShape (UnitaryLift.mat z.1) x x') :
    (y : R ⧸ (klingenLeviHomRestrict hR).ker) = z ↔ IsKlingenLeviShape (UnitaryLift.mat y.1) x x' := by
  have e : klingenLeviHomRestrict hR z = dgM x x' := klingenLeviHom_eq_diagonal_iff.2 hz
  rw [mk_eq, e]
  exact klingenLeviHom_eq_diagonal_iff

def klingenHeisenbergCoordinates {E 𝒢 : Type} [Field E] [NumberField E] [StarRing E] [Group 𝒢] {R : Subgroup (UnitaryLift.EvenUnitaryGroup 2 E)} (hR : R ≤ klingen E)
    (ι : R →* 𝒢) (K : Subgroup 𝒢) (z : R) (x y p : E) (hz : IsKlingenLeviShape (UnitaryLift.mat z.1) x y) (hp : p * x = 1)
    (bd : ∀ g, ∃ D : E, D ≠ 0 ∧ ∀ a, g⁻¹ * ι a * g ∈ K → ∀ i j, ∃ o : 𝓞 E, (o : E) = D * UnitaryLift.mat a.1 i j) :
    HeisenbergCoordinates E ι K (klingenLeviHomRestrict hR).ker z p (p * y) :=
  have alc : ∀ y : R, (y : R ⧸ (klingenLeviHomRestrict hR).ker) = z → ∀ a ∈ (klingenLeviHomRestrict hR).ker,
      UnitaryLift.mat (y⁻¹ * a * y).1 (inl 0) (inl 1) = p * UnitaryLift.mat a.1 (inl 0) (inl 1) ∧
      UnitaryLift.mat (y⁻¹ * a * y).1 (inl 0) (inr 1) = p * UnitaryLift.mat a.1 (inl 0) (inr 1) := fun y hy a ha => by
    have hb := (mem_ker_levR_iff_shp hR).1 (by simpa using (MonoidHom.normal_ker _).conj_mem a ha y⁻¹ : y⁻¹ * a * y ∈ _)
    have hy := (mk_eq_iff_isKlingenLeviShape hR hz).1 hy
    have ha := (mem_ker_levR_iff_shp hR).1 ha
    have e : UnitaryLift.mat y.1 * UnitaryLift.mat (y⁻¹ * a * y).1 = UnitaryLift.mat a.1 * UnitaryLift.mat y.1 := by
      rw [← mat_mul, ← mat_mul]; simp [mul_assoc]
    have e1 := congrFun (congrFun e (inl 0)) (inl 1)
    have e2 := congrFun (congrFun e (inl 0)) (inr 1)
    rw [mul_apply_four_terms, mul_apply_four_terms, hy.b1, hb.b3, hb.a4, hb.b6, ha.b1, hy.b3, hy.a4, hy.b6] at e1
    rw [mul_apply_four_terms, mul_apply_four_terms, hy.b1, hb.b5, hb.a5, hb.b4, ha.b1, hy.b5, hy.a5, hy.b4] at e2
    exact ⟨by linear_combination p * e1 - UnitaryLift.mat (y⁻¹ * a * y).1 (inl 0) (inl 1) * hp,
      by linear_combination p * e2 - UnitaryLift.mat (y⁻¹ * a * y).1 (inl 0) (inr 1) * hp⟩
  have al0 : ∀ a : R, ![UnitaryLift.mat a.1 (inl 0) (inl 1), UnitaryLift.mat a.1 (inl 0) (inr 1)] = 0 →
      UnitaryLift.mat a.1 (inl 0) (inl 1) = 0 ∧ UnitaryLift.mat a.1 (inl 0) (inr 1) = 0 := fun a h => ⟨congrFun h 0, congrFun h 1⟩
  { al := fun a => ![UnitaryLift.mat a.1 (inl 0) (inl 1), UnitaryLift.mat a.1 (inl 0) (inr 1)]
    th := fun a => UnitaryLift.mat a.1 (inl 0) (inr 0)
    abelianCoordinateMulOfMem := fun a ha b hb => by
      have ha := (mem_ker_levR_iff_shp hR).1 ha
      have hb := (mem_ker_levR_iff_shp hR).1 hb
      simp [mat_mul, mul_apply_four_terms, ha.b1, hb.b3, hb.a4, hb.b6, hb.b5, hb.a5, hb.b4, add_comm]
    th_mul := fun a ha b hb h => by
      have ha := (mem_ker_levR_iff_shp hR).1 ha
      have hb := (mem_ker_levR_iff_shp hR).1 hb
      simp [mat_mul, mul_apply_four_terms, ha.b1, hb.b2, (al0 a h).1, (al0 a h).2, add_comm]
    cen := fun a ha b hb h => by
      have ha := (mem_ker_levR_iff_shp hR).1 ha
      have hb := (mem_ker_levR_iff_shp hR).1 hb
      obtain ⟨h1, h2⟩ := al0 a h
      obtain ⟨h3, h4⟩ := entries_eq_zero_of_shp_one_one ha h1 h2
      refine Subtype.ext (Subtype.ext (Units.ext (Matrix.ext ?_)))
      show ∀ i j, (UnitaryLift.mat b.1 * UnitaryLift.mat a.1) i j = (UnitaryLift.mat a.1 * UnitaryLift.mat b.1) i j
      cases ha; cases hb
      simp only [forall4, mul_apply_four_terms]
      simp [*, add_comm]
    inj := fun a ha h h' => by
      have ha := (mem_ker_levR_iff_shp hR).1 ha
      obtain ⟨h1, h2⟩ := al0 a h
      obtain ⟨h3, h4⟩ := entries_eq_zero_of_shp_one_one ha h1 h2
      refine Subtype.ext (Subtype.ext (Units.ext (Matrix.ext ?_)))
      show ∀ i j, UnitaryLift.mat a.1 i j = (1 : SquareMatrixFour E) i j
      cases ha
      simp only [forall4]
      simp [*]
    bd := fun g => by
      obtain ⟨D, h0, h⟩ := bd g
      exact ⟨D, h0, fun a ha => ⟨fun i => by fin_cases i <;> exact h a ha _ _, h a ha _ _⟩⟩
    eigenvector_property := fun y hy a ha => by
      rw [(alc y hy a ha).1, (alc y hy a ha).2]; simp
    th_c := fun y' hy a ha h => by
      obtain ⟨c1, c2⟩ := alc y' hy a ha
      obtain ⟨h1, h2⟩ := al0 a h
      rw [h1, mul_zero] at c1
      rw [h2, mul_zero] at c2
      have hb := (mem_ker_levR_iff_shp hR).1 (by simpa using (MonoidHom.normal_ker _).conj_mem a ha y'⁻¹ : y'⁻¹ * a * y' ∈ _)
      have hy := (mk_eq_iff_isKlingenLeviShape hR hz).1 hy
      have ha := (mem_ker_levR_iff_shp hR).1 ha
      obtain ⟨h3, h4⟩ := entries_eq_zero_of_shp_one_one hb c1 c2
      have e : UnitaryLift.mat y'.1 * UnitaryLift.mat (y'⁻¹ * a * y').1 = UnitaryLift.mat a.1 * UnitaryLift.mat y'.1 := by
        rw [← mat_mul, ← mat_mul]; simp [mul_assoc]
      have e1 := congrFun (congrFun e (inl 0)) (inr 0)
      rw [mul_apply_four_terms, mul_apply_four_terms, hy.b1, h3, h4, hb.b2, ha.b1, h1, h2, hy.b2] at e1
      linear_combination p * e1 - UnitaryLift.mat (y'⁻¹ * a * y').1 (inl 0) (inr 0) * hp }

end ArithmeticGroupCohomology.EquivariantEndomorphismAction
end
end
section
open Matrix NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.EquivariantEndomorphismAction
open Sum ModularityOverCMFields.LocalComponentsOrbitFinite AutomorphicRepresentationsGL
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem norm_star (w : Pl E) (x : FiniteAdeles₄ E) : ‖ev (UnitaryLift.cP w) (star x)‖ = ‖ev w x‖ := by
  have : ev (UnitaryLift.cP w) (star x) = UnitaryLift.cL rfl (ev w x) := DefiniteUnitaryGroup.c_apply (UnitaryLift.cA E) rfl x
  rw [this, UnitaryLift.norm_cL]

theorem star_O {x : FiniteAdeles₄ E} (h : x ∈ IntegralFiniteAdeles₃ E) : star x ∈ IntegralFiniteAdeles₃ E := fun u => by
  have := norm_star (UnitaryLift.cP u) x
  rw [UnitaryLift.conjPlace_conjPlace₆] at this
  rw [this]; exact h _

theorem int_of_K {g : UUa E} (h : g ∈ unitaryProductLevel₃ fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 4)) (i j) : UnitaryLift.mat g i j ∈ IntegralFiniteAdeles₃ E := fun u => by
  have := (SymplecticTransfer.mem_integralGLSubgroup.1 (Subgroup.mem_iInf.1 h u)).1 (ix4 i) (ix4 j)
  simpa [cmp_apply] using this

theorem rat_O {x : E} (h : algebraMap E (FiniteAdeles₄ E) x ∈ IntegralFiniteAdeles₃ E) : ∃ o : 𝓞 E, (o : E) = x :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one E x fun v => by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (SymplecticTransfer.mem_int_iff _).2 (h v)

theorem mat_rat (a : UUq E) : UnitaryLift.mat (unitaryRationalToAdelic E a) = (UnitaryLift.mat a).map (algebraMap E (FiniteAdeles₄ E)) := rfl

theorem bdd {K : Subgroup (UUa E)} (hK : K ≤ unitaryProductLevel₃ fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 4)) (g : UUa E) :
    ∃ D : E, D ≠ 0 ∧ ∀ a : UUq E, g⁻¹ * unitaryRationalToAdelic E a * g ∈ K → ∀ i j, ∃ o : 𝓞 E, (o : E) = D * UnitaryLift.mat a i j := by
  obtain ⟨N, h0, hN⟩ := RankinSelbergTheory.den_cpt (Set.finite_range fun p : UnitaryLift.EvenUnitaryIndex 2 × UnitaryLift.EvenUnitaryIndex 2 => UnitaryLift.mat g p.1 p.2).isCompact
  obtain ⟨M, h1, hM⟩ := RankinSelbergTheory.den_cpt (Set.finite_range fun p : UnitaryLift.EvenUnitaryIndex 2 × UnitaryLift.EvenUnitaryIndex 2 => UnitaryLift.mat g⁻¹ p.1 p.2).isCompact
  refine ⟨N * M, mul_ne_zero (Nat.cast_ne_zero.2 h0.ne') (Nat.cast_ne_zero.2 h1.ne'), fun a ha i j => rat_O ?_⟩
  have hk := int_of_K (hK ha)
  have e : UnitaryLift.mat (unitaryRationalToAdelic E a) = UnitaryLift.mat g * UnitaryLift.mat (g⁻¹ * unitaryRationalToAdelic E a * g) * UnitaryLift.mat g⁻¹ := by
    rw [← mat_mul, ← mat_mul]; simp [mul_assoc]
  have e1 := congrFun (congrFun e i) j
  rw [mat_rat, map_apply] at e1
  rw [map_mul, e1, mul_apply, Finset.mul_sum]
  refine sum_mem fun b _ => ?_
  rw [mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine sum_mem fun c _ => ?_
  have := mul_mem (mul_mem (hN _ ⟨(i, c), rfl⟩) (hk c b)) (hM _ ⟨(b, j), rfl⟩)
  convert this using 1
  simp only [map_mul, map_natCast]
  ring

theorem prim (g0 v : UnitaryLift.EvenUnitaryIndex 2 → FiniteAdeles₄ E) (h : g0 ⬝ᵥ v = 1) :
    ∃ r : UnitaryLift.EvenUnitaryIndex 2 → FiniteAdeles₄ E, r ⬝ᵥ v = 1 ∧ ∀ i j, v i * r j ∈ IntegralFiniteAdeles₃ E := by
  have loc : ∀ u : Pl E, ∃ r : UnitaryLift.EvenUnitaryIndex 2 → Fv E u, ∑ k, r k * ev u (v k) = 1 ∧ (∀ i j, ‖ev u (v i) * r j‖ ≤ 1) ∧
      ((∀ k, ‖ev u (g0 k)‖ ≤ 1) → ∀ j, ‖r j‖ ≤ 1) := fun u => by
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun k => ‖ev u (v k)‖) Finset.univ_nonempty
    have h1 : ∑ k, ev u (g0 k) * ev u (v k) = 1 := by
      have := congrArg (ev u) h
      simpa [dotProduct, map_sum] using this
    have h0 : ev u (v m) ≠ 0 := fun e => by
      rw [Finset.sum_eq_zero fun k _ => ?_] at h1
      · exact zero_ne_one h1
      have := hm k (Finset.mem_univ _)
      rw [e, norm_zero, norm_le_zero_iff] at this
      rw [this, mul_zero]
    have hp : 0 < ‖ev u (v m)‖ := norm_pos_iff.2 h0
    refine ⟨Pi.single m (ev u (v m))⁻¹, ?_, fun i j => ?_, fun hg j => ?_⟩
    · rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (by simp)]; simp [h0]
    · by_cases e : j = m
      · subst e
        rw [Pi.single_eq_same, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one hp]
        exact hm i (Finset.mem_univ _)
      · simp [e]
    · by_cases e : j = m
      · subst e
        rw [Pi.single_eq_same, norm_inv]
        refine inv_le_one_of_one_le₀ ?_
        rw [← norm_one (α := Fv E u), ← h1]
        refine SymplecticTransfer.norm_sum_le_of_le_local _ _ hp.le fun k _ => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hg k)).trans (hm k (Finset.mem_univ _))
      · simp [e]
  choose r h1 h2 h3 using loc
  have hc : ∀ j, ∀ᶠ u in Filter.cofinite, ‖r u j‖ ≤ 1 := fun j =>
    (Filter.eventually_all.2 fun k => ev_int (g0 k)).mono fun u hu => h3 u hu j
  refine ⟨fun j => FiniteAdeles₄.mk' (fun u => r u j) (hc j), ext_ev fun u => ?_, fun i j u => ?_⟩
  · simpa [dotProduct, map_sum] using h1 u
  · simpa using h2 u i j

section ring
variable {A : Type} [CommRing A] [StarRing A]
def starSwapVector (y : UnitaryLift.EvenUnitaryIndex 2 → A) : UnitaryLift.EvenUnitaryIndex 2 → A := fun k => star (y k.swap)

theorem dotProduct_four_terms (x y : UnitaryLift.EvenUnitaryIndex 2 → A) : x ⬝ᵥ y = x (inl 0) * y (inl 0) + x (inl 1) * y (inl 1) +
    (x (inr 0) * y (inr 0) + x (inr 1) * y (inr 1)) := by
  simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]

theorem starSwapVector_vecMul (y : UnitaryLift.EvenUnitaryIndex 2 → A) (M : SquareMatrixFour A) : starSwapVector (y ᵥ* M) = formAdjoint₂ M *ᵥ starSwapVector y := by
  funext k
  simp only [starSwapVector, vecMul, mulVec, dotProduct_four_terms, formAdjoint_apply, star_add, star_mul', swap_inl, swap_inr]
  ring

theorem iso_iff (ρ : UnitaryLift.EvenUnitaryIndex 2 → A) : IsNormalisedIsotropic ρ ↔ ρ (inl 0) = 1 ∧ ρ ⬝ᵥ starSwapVector ρ = 0 := by
  rw [dotProduct_four_terms]; rfl

def isotropicParametrisation (p : A × A × A) : UnitaryLift.EvenUnitaryIndex 2 → A := Sum.elim ![1, p.1] ![-(p.1 * star p.2.1) + p.2.2 - star p.2.2, p.2.1]

theorem isNormalisedIsotropic_parametrisation (p : A × A × A) : IsNormalisedIsotropic (isotropicParametrisation p) := by
  refine ⟨rfl, ?_⟩
  simp [isotropicParametrisation]
  ring

theorem exists_isotropicParametrisation_eq (h : A) (h1 : star h = h) (h2 : h * 2 = 1) {ρ : UnitaryLift.EvenUnitaryIndex 2 → A} (hρ : IsNormalisedIsotropic ρ) : ∃ p, isotropicParametrisation p = ρ := by
  obtain ⟨e1, e2⟩ := hρ
  refine ⟨(ρ (inl 1), ρ (inr 1), h * (ρ (inr 0) + ρ (inl 1) * star (ρ (inr 1)))), funext ?_⟩
  rw [e1, star_one] at e2
  simp only [forall4]
  simp [isotropicParametrisation, e1, h1]
  linear_combination (-h) * e2 + (ρ (inr 0) + ρ (inl 1) * star (ρ (inr 1))) * h2

theorem mul_prM_mul_apply (X Y : SquareMatrixFour A) (ρ : UnitaryLift.EvenUnitaryIndex 2 → A) (i j) : (X * prM ρ * Y) i j = X i (inl 0) * (ρ ᵥ* Y) j := by
  simp only [mul_apply_four_terms, vecMul, dotProduct_four_terms]
  simp [prM]
  ring
end ring

theorem exists_adelic_isotropic_conj_integral (g : UUa E) : ∃ ρ : UnitaryLift.EvenUnitaryIndex 2 → FiniteAdeles₄ E, IsNormalisedIsotropic ρ ∧
    ∀ i j, UnitaryLift.mat g⁻¹ i (inl 0) * (ρ ᵥ* UnitaryLift.mat g) j ∈ IntegralFiniteAdeles₃ E := by
  have e : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have e' : UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  set v : UnitaryLift.EvenUnitaryIndex 2 → FiniteAdeles₄ E := fun i => UnitaryLift.mat g⁻¹ i (inl 0) with hv
  obtain ⟨r, h1, h2⟩ := prim (UnitaryLift.mat g (inl 0)) v ((congrFun (congrFun e (inl 0)) (inl 0)).trans (one_apply_eq _))
  have h3 : starSwapVector v ⬝ᵥ v = 0 := by
    have := congrFun (congrFun e (inr 0)) (inl 0)
    have e3 : starSwapVector v = UnitaryLift.mat g (inr 0) := funext fun k => by simp [starSwapVector, hv, mat_inv]
    rw [e3]
    exact this.trans (one_apply_ne (by simp))
  set c := r (inl 0) * star (r (inr 0)) + r (inl 1) * star (r (inr 1)) with hc
  have h4 : (r - c • starSwapVector v) ⬝ᵥ starSwapVector (r - c • starSwapVector v) = 0 := by
    have h1' := congrArg star h1
    rw [dotProduct_four_terms] at h1 h3 h1' ⊢
    simp only [starSwapVector, swap_inl, swap_inr, star_add, star_mul', star_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      star_sub, star_star] at h3 h1' ⊢
    have hc' : star c = star (r (inl 0)) * r (inr 0) + star (r (inl 1)) * r (inr 1) := by simp [hc]
    linear_combination (-star c) * h1 - c * h1' + c * star c * h3 - hc - hc'
  refine ⟨(r - c • starSwapVector v) ᵥ* UnitaryLift.mat g⁻¹, (iso_iff _).2 ⟨?_, ?_⟩, fun i j => ?_⟩
  · show (r - c • starSwapVector v) ⬝ᵥ v = 1
    rw [sub_dotProduct, smul_dotProduct, h1, h3, smul_zero, sub_zero]
  · rw [starSwapVector_vecMul, formAdjoint_mat_eq_inv, inv_inv, dotProduct_mulVec, vecMul_vecMul, e', vecMul_one, h4]
  · rw [vecMul_vecMul, e', vecMul_one]
    have := sub_mem (h2 i j) (add_mem (mul_mem (h2 i (inl 0)) (star_O (h2 j.swap (inr 0))))
      (mul_mem (h2 i (inl 1)) (star_O (h2 j.swap (inr 1)))))
    convert this using 1
    simp only [starSwapVector, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_mul', hc]
    ring

theorem exists_rational_isotropic_conj_integral (g : UUa E) : ∃ ρ : UnitaryLift.EvenUnitaryIndex 2 → E, IsNormalisedIsotropic ρ ∧
    ∀ i j, (UnitaryLift.mat g⁻¹ * (prM ρ).map (algebraMap E (FiniteAdeles₄ E)) * UnitaryLift.mat g) i j ∈ IntegralFiniteAdeles₃ E := by
  have : ContinuousStar (FiniteAdeles₄ E) := ⟨DefiniteUnitaryGroup.cont_c (UnitaryLift.cA E)⟩
  obtain ⟨ρ, h1, h2⟩ := exists_adelic_isotropic_conj_integral g
  obtain ⟨p, rfl⟩ := exists_isotropicParametrisation_eq (algebraMap E (FiniteAdeles₄ E) 2⁻¹) (by rw [← alg_star]; simp)
    (by rw [← map_ofNat (algebraMap E (FiniteAdeles₄ E)) 2, ← map_mul]; simp) h1
  have hc : ∀ k, Continuous fun p : FiniteAdeles₄ E × FiniteAdeles₄ E × FiniteAdeles₄ E => isotropicParametrisation p k := by
    simp only [forall4]
    simp [isotropicParametrisation]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop
  have ho : IsOpen {p : FiniteAdeles₄ E × FiniteAdeles₄ E × FiniteAdeles₄ E | ∀ i j, UnitaryLift.mat g⁻¹ i (inl 0) * (isotropicParametrisation p ᵥ* UnitaryLift.mat g) j ∈ IntegralFiniteAdeles₃ E} := by
    simp only [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_integralFiniteAdeles₄.preimage ?_
    simp only [vecMul, dotProduct]
    exact continuous_const.mul (continuous_finsetSum _ fun k _ => (hc k).mul continuous_const)
  obtain ⟨q, hq⟩ := ((strongApproximation_finiteAdeles (K := E)).prodMap ((strongApproximation_finiteAdeles (K := E)).prodMap (strongApproximation_finiteAdeles (K := E)))).exists_mem_open
    ho ⟨p, h2⟩
  refine ⟨isotropicParametrisation q, isNormalisedIsotropic_parametrisation q, fun i j => ?_⟩
  have e : (prM (isotropicParametrisation q)).map (algebraMap E (FiniteAdeles₄ E)) = prM (isotropicParametrisation (Prod.map (algebraMap E (FiniteAdeles₄ E))
      (Prod.map (algebraMap E (FiniteAdeles₄ E)) (algebraMap E (FiniteAdeles₄ E))) q)) := by
    refine Matrix.ext ?_
    simp only [forall4]
    simp [prM, isotropicParametrisation, alg_star]
  rw [e, mul_prM_mul_apply]
  exact hq i j

end ArithmeticGroupCohomology.EquivariantEndomorphismAction
end
end
section
open Matrix NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArithmeticGroupCohomology.EquivariantEndomorphismAction
open Sum ModularityOverCMFields.LocalComponentsOrbitFinite AutomorphicRepresentationsGL LatticeIwasawaGLFour
section loc
variable {F O : Type} [Field F] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O F]
  [IsFractionRing O F]

theorem integralMatrix_mul₇ {a b : Matrix (Fin 4) (Fin 4) F} (ha : IsIntegralMatrixFour O a) (hb : IsIntegralMatrixFour O b) : IsIntegralMatrixFour O (a * b) :=
  fun i j => by rw [mul_apply]; exact sum_mem fun k _ => mul_mem (ha i k) (hb k j)

theorem idemInv {P : Matrix (Fin 4) (Fin 4) F} (h : P * P = P) {x y : F} (e : x * y = 1) :
    (1 + (x - 1) • P) * (1 + (y - 1) • P) = 1 := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h, one_mul, mul_one, smul_smul]
  rw [add_assoc, smul_add, smul_smul, ← add_smul, ← add_smul,
    show x - 1 + (y - 1 + (y - 1) * (x - 1)) = 0 by linear_combination e, zero_smul, add_zero]

theorem locV (ϖ : Fˣ) (hϖ : (ϖ : F) ∈ (algebraMap O F).range)
    (v : GL (Fin 4) F ⧸ integralGLFour O F → GL (Fin 4) F ⧸ integralGLFour O F)
    (h0 : v (QuotientGroup.mk 1) = QuotientGroup.mk (diagPrefix ϖ 1)⁻¹) (hv : ∀ p ∈ klingenParabolic F, ∀ x, v (p • x) = p • v x)
    (g h : GL (Fin 4) F) (Q Q' : Matrix (Fin 4) (Fin 4) F) (μ μ' : F) (i1 : IsIntegralMatrixFour O Q) (i2 : IsIntegralMatrixFour O Q')
    (m1 : μ ∈ (algebraMap O F).range) (m2 : μ' ∈ (algebraMap O F).range) (m3 : μ * μ' = 1)
    (q1 : Q * Q = Q) (q2 : Q' * Q' = Q') (q3 : Q * Q' = 0)
    (r1 : ∀ i j, i ≠ 0 → (g.val * Q * (g⁻¹).val) i j = 0) (r2 : (g.val * Q * (g⁻¹).val) 0 0 = 1)
    (hh : h.val = 1 + ((ϖ : F)⁻¹ - 1) • Q + (μ - 1) • Q') : v (QuotientGroup.mk g) = QuotientGroup.mk (g * h) := by
  obtain ⟨p, hp, hk⟩ := iwasawa (O := O) g
  obtain ⟨κ, hκ, rfl⟩ : ∃ κ ∈ integralGLFour O F, g = p * κ⁻¹ := ⟨_, hk, by simp⟩
  have e0 : (QuotientGroup.mk (p * κ⁻¹) : GL (Fin 4) F ⧸ integralGLFour O F) = p • QuotientGroup.mk 1 :=
    QuotientGroup.eq.2 (by simpa using hκ)
  rw [e0, hv p hp, h0]
  refine QuotientGroup.eq.2 ?_
  have e1 : (p • (diagPrefix ϖ 1)⁻¹)⁻¹ * (p * κ⁻¹ * h) = diagPrefix ϖ 1 * κ⁻¹ * h := by simp [mul_assoc]
  rw [e1]
  obtain ⟨k1, k2⟩ := isIntegralMatrixFour_of_mem hκ
  set P := (κ⁻¹).val * Q * κ.val with hP
  set M := (p * κ⁻¹).val * Q * ((p * κ⁻¹)⁻¹).val with hM
  have e2 : P = (p⁻¹).val * M * p.val := by simp [hP, hM, Matrix.mul_assoc]
  have p1 : ∀ i j, i ≠ 0 → P i j = 0 := fun i j hi => by
    rw [e2, Matrix.mul_assoc, mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = 0
    · rw [hb, (hp i hi).2, zero_mul]
    · rw [mul_apply, Finset.sum_eq_zero fun c _ => by rw [r1 b c hb, zero_mul], mul_zero]
  have p2 : P 0 0 = 1 := by
    have e := congrFun (congrFun p.inv_mul 0) 0
    rw [e2]
    simp only [mul_apply, Fin.sum_univ_four, one_apply_eq] at e ⊢
    rw [(hp 1 (by decide)).1, (hp 2 (by decide)).1, (hp 3 (by decide)).1] at e ⊢
    rw [r2, r1 1 0 (by decide), r1 2 0 (by decide), r1 3 0 (by decide)]
    linear_combination e
  have p3 : IsIntegralMatrixFour O P := integralMatrix_mul₇ (integralMatrix_mul₇ k2 i1) k1
  have p4 : P * P = P := by
    rw [hP]
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
    rw [← Matrix.mul_assoc Q Q, q1]
  have hs : ∀ {x : F} {X : Matrix (Fin 4) (Fin 4) F}, x ∈ (algebraMap O F).range → IsIntegralMatrixFour O X → IsIntegralMatrixFour O (1 + (x - 1) • X) := fun hx hX =>
    isIntegralMatrixFour_add isIntegralMatrixFour_one fun i j => mul_mem (sub_mem hx (one_mem _)) (hX i j)
  have e3 : (diagPrefix ϖ 1 * κ⁻¹ * h).val =
      (diagPrefix ϖ 1).val * (1 + ((ϖ : F)⁻¹ - 1) • P) * (κ⁻¹).val * (1 + (μ - 1) • Q') := by
    have : h.val = (1 + ((ϖ : F)⁻¹ - 1) • Q) * (1 + (μ - 1) • Q') := by
      simp only [hh, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, q3, one_mul, mul_one, smul_zero, add_zero]
    rw [Units.val_mul, Units.val_mul, this, ← Matrix.mul_assoc, Matrix.mul_assoc (diagPrefix ϖ 1).val,
      Matrix.mul_assoc (diagPrefix ϖ 1).val]
    simp [hP, mul_add, add_mul, Matrix.mul_assoc]
  have e4 : ((diagPrefix ϖ 1 * κ⁻¹ * h)⁻¹).val =
      (1 + (μ' - 1) • Q') * κ.val * ((1 + ((ϖ : F) - 1) • P) * ((diagPrefix ϖ 1)⁻¹).val) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [e3]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (1 + (μ - 1) • Q'), idemInv q2 m3, Matrix.one_mul, Units.inv_mul_cancel_left,
      ← Matrix.mul_assoc (1 + _ • P), idemInv p4 (inv_mul_cancel₀ ϖ.ne_zero), Matrix.one_mul, Units.mul_inv]
  refine mem_integralGLFour_of_isIntegralMatrixFour ?_ ?_
  · rw [e3]
    refine integralMatrix_mul₇ (integralMatrix_mul₇ (fun i j => ?_) k2) (hs m1 i2)
    show (diagonal _ * _ : Matrix _ _ F) i j ∈ _
    rw [diagonal_mul]
    by_cases hi : i = 0
    · subst hi
      have := add_mem (mul_mem hϖ (isIntegralMatrixFour_one (O := O) (F := F) 0 j)) (mul_mem (sub_mem (one_mem _) hϖ) (p3 0 j))
      convert this using 1
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp
      field_simp
    · have : ¬ (i : ℕ) < 1 := by omega
      simpa [this, p1 i j hi] using isIntegralMatrixFour_one (O := O) (F := F) i j
  · rw [e4]
    refine integralMatrix_mul₇ (integralMatrix_mul₇ (hs m2 i2) k1) fun i j => ?_
    show (_ * diagonal _ : Matrix _ _ F) i j ∈ _
    rw [mul_diagonal]
    by_cases hj : j = 0
    · subst hj
      by_cases hi : i = 0
      · subst hi; simp [p2]
      · simp [hi, p1 i 0 hi]
    · have : ¬ (j : ℕ) < 1 := by omega
      simpa [this] using hs hϖ p3 i j
end loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

def localMatrixComponent (u : Pl E) : SquareMatrixFour (FiniteAdeles₄ E) →+* Matrix (Fin 4) (Fin 4) (Fv E u) :=
  (reindexAlgEquiv ℤ (Fv E u) ix4).toRingEquiv.toRingHom.comp (ev u).mapMatrix

theorem localMatrixComponent_apply (u : Pl E) (X : SquareMatrixFour (FiniteAdeles₄ E)) (a b) : localMatrixComponent u X a b = ev u (X (ix4.symm a) (ix4.symm b)) := rfl
theorem unitaryComponent_val_eq_localMatrixComponent (u : Pl E) (g : UUa E) : (unitaryComponent u g).val = localMatrixComponent u (UnitaryLift.mat g) := rfl
theorem localMatrixComponent_smul (u : Pl E) (c : FiniteAdeles₄ E) (X : SquareMatrixFour (FiniteAdeles₄ E)) : localMatrixComponent u (c • X) = ev u c • localMatrixComponent u X := by
  ext a b; simp [localMatrixComponent_apply]

theorem mem_rng {u : Pl E} {x : Fv E u} : x ∈ (algebraMap (u.adicCompletionIntegers E) (Fv E u)).range ↔ ‖x‖ ≤ 1 :=
  ⟨fun ⟨y, h⟩ => h ▸ (SymplecticTransfer.mem_int_iff _).1 y.2, fun h => ⟨⟨x, (SymplecticTransfer.mem_int_iff _).2 h⟩, rfl⟩⟩

theorem integralGL_eq_integralGLFour (u : Pl E) : SymplecticTransfer.IntegralGLSubgroup u (Fin 4) = integralGLFour (u.adicCompletionIntegers E) (Fv E u) := by
  ext g
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  exact ⟨fun h => mem_integralGLFour_of_isIntegralMatrixFour (fun i j => mem_rng.2 (h.1 i j)) fun i j => mem_rng.2 (h.2 i j),
    fun h => ⟨fun i j => mem_rng.1 ((isIntegralMatrixFour_of_mem h).1 i j), fun i j => mem_rng.1 ((isIntegralMatrixFour_of_mem h).2 i j)⟩⟩

theorem norm_gen {w u : Pl E} {π : 𝓞 E} (h : Ideal.span {π} = w.asIdeal) (hu : u ≠ w) : ‖toV u (π : E)‖ = 1 := by
  refine le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one π) (not_lt.1 fun e => hu (HeightOneSpectrum.ext ?_))
  have := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ π).1 e
  rw [← Ideal.span_singleton_le_iff_mem, h] at this
  exact (w.isMaximal.eq_of_le u.isPrime.ne_top this).symm

theorem conjY (g : UUa E) {ρ : UnitaryLift.EvenUnitaryIndex 2 → E} (hρ : IsNormalisedIsotropic ρ) (x y : E) (hx : x * star y = 1) :
    let Q := UnitaryLift.mat g⁻¹ * (prM ρ).map (algebraMap E (FiniteAdeles₄ E)) * UnitaryLift.mat g
    UnitaryLift.mat (g⁻¹ * unitaryRationalToAdelic E (yU hρ x y hx) * g) = scM Q (algebraMap E _ x) (algebraMap E _ y) ∧
      Q * Q = Q ∧ Q * formAdjoint₂ Q = 0 ∧ UnitaryLift.mat g * Q * UnitaryLift.mat g⁻¹ = (prM ρ).map (algebraMap E (FiniteAdeles₄ E)) := by
  intro Q
  have e : UnitaryLift.mat g * UnitaryLift.mat g⁻¹ = 1 := by rw [← mat_mul, mul_inv_cancel]; rfl
  have e' : UnitaryLift.mat g⁻¹ * UnitaryLift.mat g = 1 := by rw [← mat_mul, inv_mul_cancel]; rfl
  have c : ∀ X : SquareMatrixFour (FiniteAdeles₄ E), UnitaryLift.mat g * (UnitaryLift.mat g⁻¹ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have am : ∀ X : SquareMatrixFour E, formAdjoint₂ (X.map (algebraMap E (FiniteAdeles₄ E))) = (formAdjoint₂ X).map (algebraMap E (FiniteAdeles₄ E)) := fun X => by
    ext i j; simp [formAdjoint_apply, alg_star]
  have a : formAdjoint₂ Q = UnitaryLift.mat g⁻¹ * (formAdjoint₂ (prM ρ)).map (algebraMap E (FiniteAdeles₄ E)) * UnitaryLift.mat g := by
    rw [formAdjoint_mul, formAdjoint_mul, formAdjoint_mat_eq_inv, formAdjoint_mat_eq_inv, inv_inv, am, Matrix.mul_assoc]
  obtain ⟨o1, o2, -⟩ := prM_idempotent_and_adjoint_orthogonal hρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : (scM (prM ρ) x y).map (algebraMap E (FiniteAdeles₄ E)) = 1 + (algebraMap E (FiniteAdeles₄ E) x - 1) • (prM ρ).map (algebraMap E _)
        + (algebraMap E (FiniteAdeles₄ E) y - 1) • (formAdjoint₂ (prM ρ)).map (algebraMap E _) := by
      ext i j; simp [scM, one_apply, apply_ite (algebraMap E (FiniteAdeles₄ E))]
    rw [mat_mul, mat_mul, mat_rat, mat_yU_eq_scM, this, scM, a]
    simp only [Q, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, e']
  · simp only [Q, Matrix.mul_assoc, c]
    rw [← Matrix.mul_assoc (map _ _), ← Matrix.map_mul, o1]
  · rw [a]
    simp only [Q, Matrix.mul_assoc, c]
    rw [← Matrix.mul_assoc (map _ _), ← Matrix.map_mul, o2]
    simp
  · simp only [Q, Matrix.mul_assoc, c, e, Matrix.mul_one]

end ArithmeticGroupCohomology.EquivariantEndomorphismAction
end
end
section
open Matrix NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticGroupCohomology.EquivariantEndomorphismAction
open Sum ModularityOverCMFields.LocalComponentsOrbitFinite AutomorphicRepresentationsGL LatticeIwasawaGLFour
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem lcl {K : Subgroup (UUa E)} {w : Pl E} {jw : GL (Fin 4) (Fv E w) →* UUa E} (hj : IsUnitaryLocalEmbedding w jw)
    (hK : K ≤ unitaryProductLevel₃ fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 4)) (h : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), jw x ∈ K) :
    Lcl jw (unitaryComponent w) (integralGLFour (w.adicCompletionIntegers E) (Fv E w)) K where
  cj := hj.self
  cm g x hg := comm_of fun u => by
    by_cases h1 : u = w
    · rw [h1, hg]; exact Commute.one_left _
    by_cases h2 : u = UnitaryLift.cP w
    · rw [h2, comp_one hg]; exact Commute.one_left _
    · rw [hj.other x u h1 h2]; exact Commute.one_right _
  jK x hx := h x (by rwa [integralGL_eq_integralGLFour])
  cK g hg := by rw [← integralGL_eq_integralGLFour]; exact Subgroup.mem_iInf.1 (hK hg) w

theorem norm_int_star (u : Pl E) (a : 𝓞 E) : ‖toV u (star (a : E))‖ ≤ 1 :=
  star_O (x := algebraMap E (FiniteAdeles₄ E) a) (fun v => SymplecticTransfer.norm_toCompletion_integer_le_one a) u |>.trans_eq' (by rw [← alg_star]; rfl)

theorem moveY {K : Subgroup (UUa E)} {w : Pl E} {jw : GL (Fin 4) (Fv E w) →* UUa E} (π n c : 𝓞 E) (ϖ : (Fv E w)ˣ)
    (hw : UnitaryLift.cP w ≠ w) (hj : IsUnitaryLocalEmbedding w jw) (D : Lcl jw (unitaryComponent w) (integralGLFour (w.adicCompletionIntegers E) (Fv E w)) K)
    (hn : ∀ g ∈ unitaryProductLevel₃ (fun u => SymplecticTransfer.IntegralGLSubgroup u (Fin 4)),
      (∀ u i j, Valued.v ((unitaryComponent u g).val i j - (1 : Matrix (Fin 4) (Fin 4) (Fv E u)) i j) ≤
        Valued.v ((n : E) : Fv E u)) → g ∈ K)
    (hs : star (n : E) = n) (hπ : Ideal.span {π} = w.asIdeal) (hϖ : (ϖ : Fv E w) = toV w (π : E))
    (hc : (π : E) = 1 + n * c) (v : GL (Fin 4) (Fv E w) ⧸ integralGLFour (w.adicCompletionIntegers E) (Fv E w) →
      GL (Fin 4) (Fv E w) ⧸ integralGLFour (w.adicCompletionIntegers E) (Fv E w))
    (h0 : v (QuotientGroup.mk 1) = QuotientGroup.mk (diagPrefix ϖ 1)⁻¹)
    (hv : ∀ p ∈ klingenParabolic (Fv E w), ∀ x, v (p • x) = p • v x) (hx : (π : E)⁻¹ * star (star (π : E)) = 1) (g : UUa E) :
    ∃ ρ, ∃ hρ : IsNormalisedIsotropic ρ, (unitaryRationalToAdelic E (yU hρ _ _ hx) * g)⁻¹ * rpl jw (unitaryComponent w) g (v (unitaryComponent w g)) ∈ K := by
  obtain ⟨ρ, hρ, hQ⟩ := exists_rational_isotropic_conj_integral g
  refine ⟨ρ, hρ, ?_⟩
  obtain ⟨q0, q1, q2, q3⟩ := conjY g hρ _ _ hx
  set Q := UnitaryLift.mat g⁻¹ * (prM ρ).map (algebraMap E (FiniteAdeles₄ E)) * UnitaryLift.mat g
  set h := g⁻¹ * unitaryRationalToAdelic E (yU hρ _ _ hx) * g with hh
  have hQ' : ∀ i j, formAdjoint₂ Q i j ∈ IntegralFiniteAdeles₃ E := fun i j => by rw [formAdjoint_apply]; exact star_O (hQ _ _)
  have hμ : ‖toV w (star (π : E))‖ = 1 := by
    have := norm_star (UnitaryLift.cP w) (algebraMap E (FiniteAdeles₄ E) π)
    rw [UnitaryLift.conjPlace_conjPlace₆, ← alg_star] at this
    exact this.trans (norm_gen hπ hw)
  have hμ0 : toV w (star (π : E)) ≠ 0 := norm_pos_iff.1 (by rw [hμ]; exact one_pos)
  have e1 : v (unitaryComponent w g) = QuotientGroup.mk (unitaryComponent w g * unitaryComponent w h) := by
    have e : (unitaryComponent w g).val * localMatrixComponent w Q * ((unitaryComponent w g)⁻¹).val = localMatrixComponent w ((prM ρ).map (algebraMap E (FiniteAdeles₄ E))) := by
      rw [← map_inv, unitaryComponent_val_eq_localMatrixComponent, unitaryComponent_val_eq_localMatrixComponent, ← map_mul, ← map_mul, q3]
    refine locV ϖ (mem_rng.2 (by rw [hϖ]; exact SymplecticTransfer.norm_toCompletion_integer_le_one π)) v h0 hv _ _ (localMatrixComponent w Q) (localMatrixComponent w (formAdjoint₂ Q))
      (toV w (star (π : E))) (toV w (star (π : E)))⁻¹ (fun i j => mem_rng.2 (hQ _ _ w))
      (fun i j => mem_rng.2 (hQ' _ _ w)) (mem_rng.2 hμ.le) (mem_rng.2 (by rw [norm_inv, hμ, inv_one]))
      (mul_inv_cancel₀ hμ0) (by rw [← map_mul, q1]) (by rw [← map_mul, ← formAdjoint_mul, q1])
      (by rw [← map_mul, q2, map_zero]) (fun i j hi => ?_) ?_ ?_
    · have : ix4.symm i ≠ inl 0 := fun e => hi (by rw [Equiv.symm_apply_eq] at e; exact e)
      rw [e, localMatrixComponent_apply]; simp [prM, this]
    · rw [e, localMatrixComponent_apply, show ix4.symm 0 = inl 0 from rfl]; simp [prM, hρ.1]
    · rw [unitaryComponent_val_eq_localMatrixComponent, q0, scM, map_add, map_add, map_one, localMatrixComponent_smul, localMatrixComponent_smul, map_sub, map_sub, map_one, ev_alg,
        ev_alg, map_inv₀, hϖ]
  have hE : ∀ u, u ≠ w → ∀ i j, ‖ev u (UnitaryLift.mat h i j - (1 : SquareMatrixFour (FiniteAdeles₄ E)) i j)‖ ≤ ‖toV u (n : E)‖ := fun u hu i j => by
    have a0 : toV u (π : E) ≠ 0 := norm_pos_iff.1 (by rw [norm_gen hπ hu]; exact one_pos)
    have a1 : ‖(toV u (π : E))⁻¹ - 1‖ ≤ ‖toV u (n : E)‖ := by
      have : (toV u (π : E))⁻¹ - 1 = -(toV u (n : E) * toV u (c : E)) * (toV u (π : E))⁻¹ := by
        have := congrArg (toV u) hc
        rw [map_add, map_mul, map_one] at this
        field_simp
        linear_combination -this
      rw [this, norm_mul, norm_neg, norm_inv, norm_gen hπ hu, inv_one, mul_one, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (SymplecticTransfer.norm_toCompletion_integer_le_one c)
    have a2 : ‖toV u (star (π : E)) - 1‖ ≤ ‖toV u (n : E)‖ := by
      rw [hc, star_add, star_one, star_mul', hs, map_add, map_one, add_sub_cancel_left, map_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_int_star u c)
    rw [q0, scM, Matrix.add_apply, Matrix.add_apply, add_assoc, add_sub_cancel_left, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_sub, map_sub, map_one, ev_alg,
      ev_alg, map_inv₀]
    refine SymplecticTransfer.norm_add_le_of_le_local ?_ ?_ <;> rw [norm_mul]
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hQ i j u)).trans a1
    · exact (mul_le_of_le_one_right (norm_nonneg _) (hQ' i j u)).trans a2
  have hI : ∀ u, u ≠ w → ∀ i j, ‖ev u (UnitaryLift.mat h i j)‖ ≤ 1 := fun u hu i j => by
    have := SymplecticTransfer.norm_add_le_of_le_local ((hE u hu i j).trans (SymplecticTransfer.norm_toCompletion_integer_le_one n))
      (show ‖ev u ((1 : SquareMatrixFour (FiniteAdeles₄ E)) i j)‖ ≤ 1 by rw [one_apply]; split_ifs <;> simp)
    rwa [← map_add, sub_add_cancel] at this
  have c1 : unitaryComponent w ((jw (unitaryComponent w h))⁻¹ * h) = 1 := by simp [hj.self]
  have c2 : ∀ u, unitaryComponent u ((jw (unitaryComponent w h))⁻¹ * h) = 1 ∨
      (u ≠ w ∧ u ≠ UnitaryLift.cP w ∧ unitaryComponent u ((jw (unitaryComponent w h))⁻¹ * h) = unitaryComponent u h) := fun u => by
    by_cases h1 : u = w
    · exact Or.inl (h1 ▸ c1)
    by_cases h2 : u = UnitaryLift.cP w
    · exact Or.inl (h2 ▸ comp_one c1)
    · exact Or.inr ⟨h1, h2, by rw [map_mul, map_inv, hj.other _ u h1 h2, inv_one, one_mul]⟩
  have hκ : (jw (unitaryComponent w h))⁻¹ * h ∈ K := by
    refine hn _ (Subgroup.mem_iInf.2 fun u => ?_) fun u i j => ?_
    · show unitaryComponent u _ ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 4)
      rcases c2 u with e | ⟨h1, h2, e⟩ <;> rw [e]
      · exact one_mem _
      refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨fun i j => hI u h1 _ _, fun i j => ?_⟩
      rw [← map_inv, cmp_apply, mat_inv]
      have := norm_star (UnitaryLift.cP u) (UnitaryLift.mat h (ix4.symm j).swap (ix4.symm i).swap)
      rw [UnitaryLift.conjPlace_conjPlace₆] at this
      rw [this]
      exact hI _ (fun e => h2 (by rw [← e, UnitaryLift.conjPlace_conjPlace₆])) _ _
    · rcases c2 u with e | ⟨h1, h2, e⟩ <;> rw [e]
      · simp
      have := hE u h1 (ix4.symm i) (ix4.symm j)
      rw [map_sub, ← cmp_apply, ← localMatrixComponent_apply, map_one] at this
      exact Valued.toNormedField.norm_le_iff.1 this
  have h1 := D.inv_mul_rpl_mk_mem g (unitaryComponent w g * unitaryComponent w h)
  rw [inv_mul_cancel_left, ← e1] at h1
  have h2 := K.mul_mem (K.inv_mem hκ) h1
  have e2 : unitaryRationalToAdelic E (yU hρ _ _ hx) * g = g * h := by rw [hh]; simp [mul_assoc]
  rw [e2]
  simpa [mul_assoc] using h2

theorem cmpUU_mem_klingenParabolic (w : Pl E) {γ : UUq E} (h : γ ∈ klingen E) : unitaryComponent w (unitaryRationalToAdelic E γ) ∈ klingenParabolic (Fv E w) := fun i hi => by
  have : ix4.symm i ≠ inl 0 := fun e => hi (by rw [Equiv.symm_apply_eq] at e; exact e)
  rw [← map_inv, ← map_inv, cmp_apply, cmp_apply, mat_rat, mat_rat, map_apply, map_apply,
    show ix4.symm 0 = inl 0 from rfl, (h _ this).1, (h _ this).2]
  simp

theorem irr {w : Pl E} {π : 𝓞 E} (h : Ideal.span {π} = w.asIdeal) :
    ∃ u : w.adicCompletionIntegers E, Irreducible u ∧ algebraMap _ (Fv E w) u = toV w (π : E) := by
  have h0 : π ≠ 0 := by
    rintro rfl
    exact w.ne_bot (by rw [← h]; simp)
  have hv : Valued.v (toV w (π : E)) = WithZero.exp (-1 : ℤ) :=
    (w.valuedAdicCompletion_eq_valuation' (π : E)).trans
      ((w.valuation_of_algebraMap π).trans (w.intValuation_singleton h0 h.symm))
  refine ⟨⟨toV w π, (SymplecticTransfer.mem_int_iff _).2 (SymplecticTransfer.norm_toCompletion_integer_le_one π)⟩, ⟨?_, fun a b e => ?_⟩, rfl⟩
  · rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one, hv, ← WithZero.exp_zero,
      WithZero.exp_inj]
    decide
  · simp only [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one]
    have e1 : Valued.v a.1 * Valued.v b.1 = WithZero.exp (-1 : ℤ) := by
      rw [← map_mul, ← hv]; exact congrArg (fun x => Valued.v x.1) e.symm
    have ha : Valued.v a.1 ≤ 1 := a.2
    have hb : Valued.v b.1 ≤ 1 := b.2
    have a0 : Valued.v a.1 ≠ 0 := left_ne_zero_of_mul (e1 ▸ WithZero.exp_ne_zero)
    have b0 : Valued.v b.1 ≠ 0 := right_ne_zero_of_mul (e1 ▸ WithZero.exp_ne_zero)
    rw [← WithZero.exp_log a0] at ha e1 ⊢
    rw [← WithZero.exp_log b0] at hb e1 ⊢
    rw [← WithZero.exp_add, WithZero.exp_inj] at e1
    rw [← WithZero.exp_zero, WithZero.exp_le_exp] at ha hb
    rw [← WithZero.exp_zero, WithZero.exp_inj, WithZero.exp_inj]
    omega

end ArithmeticGroupCohomology.EquivariantEndomorphismAction
namespace ArithmeticGroupCohomology
open EquivariantEndomorphismAction
theorem l4_of (hloc : ArithmeticGroupCohomology.LocalLatticeIdentityGLFour₂) (hnat : ArithmeticGroupCohomology.HochschildSerreNatural) (hfix : ArithmeticGroupCohomology.MultiFix) : ArithmeticGroupCohomology.L4 := by
  intro E _ _ _ k T _ _ _ _ l _ _ K a t w jw π n ϖ hw hj hK hn hK1 hK2 hs hπ hϖ ⟨c, hc⟩ hq ht R hR j
  have D := lcl hj hK hK1
  obtain ⟨v, β, h0, hv, hβ, hid⟩ := hloc (Fv E w) (w.adicCompletionIntegers E) ϖ (Ideal.absNorm w.asIdeal)
    (by rw [hϖ]; exact irr hπ) (AutomorphyLiftingStatement.card_res w)
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot))
  have hR1 : R ≤ klingen E := by
    rcases hR with rfl | rfl
    exacts [le_rfl, inf_le_left]
  have hR2 : borelU E ≤ R := by
    rcases hR with rfl | rfl
    exacts [inf_le_left, le_rfl]
  rw [integralGL_eq_integralGLFour] at ht
  let ι : R →* UUa E := (unitaryRationalToAdelic E).comp R.subtype
  have hι : ∀ γ : R, unitaryComponent w (ι γ) ∈ klingenParabolic (Fv E w) := fun γ => cmpUU_mem_klingenParabolic w (hR1 γ.2)
  obtain ⟨V, B, h1, h2, hV⟩ := transfer a ι D ϖ _ hq t
    (fun δ => by rw [← integralGL_eq_integralGLFour, ← UnitarySimilitudeShimura.LocalHeckeLift.kos_eq]; exact ModularityOverCMFields.LocalComponentsOrbitFinite.orb_fin w δ) ht v β (fun γ => hv _ (hι γ))
    (fun γ => hβ _ (hι γ)) (hid k)
  have h0π : (π : E) ≠ 0 := by
    intro e
    have : π = 0 := by exact_mod_cast e
    exact w.ne_bot (by rw [← hπ, this]; simp)
  have hx : (π : E)⁻¹ * star (star (π : E)) = 1 := by rw [star_star, inv_mul_cancel₀ h0π]
  have hc' : (π : E) = 1 + l * ((n * c : 𝓞 E) : E) := by rw [hc]; push_cast; ring
  have i1 : IsIntegral ℤ ((n * c : 𝓞 E) : E) := (n * c).isIntegral_coe
  have i2 : IsIntegral ℤ (star ((n * c : 𝓞 E) : E)) := i1.map (starRingEnd E).toIntAlgHom
  let z : R := ⟨yU (isNormalisedIsotropic_parametrisation (0, 0, 0)) _ _ hx, hR2 (mem_borelU_of_isKlingenLeviShape (shp_mat_yU _ _ _ hx))⟩
  have hz : IsKlingenLeviShape (UnitaryLift.mat z.1) (π : E)⁻¹ (star (π : E)) := shp_mat_yU (isNormalisedIsotropic_parametrisation (0, 0, 0)) _ _ hx
  refine exists_pow_smul_groupCohomology_eq_zero a ι t V B h1 h2 j (unipV a ι hfix l (klingenLeviHomRestrict hR1).ker z (π : E) (π * star (π : E)) ⟨_, i1, hc'⟩
    ⟨_, (i1.add i2).add ((isIntegral_natCast l).mul (i1.mul i2)), ?_⟩
    (klingenHeisenbergCoordinates hR1 ι K z _ _ _ hz (mul_inv_cancel₀ h0π) fun g => ?_) (cen_mod hR1 hz)
    (fun g => rpl jw (unitaryComponent w) g (v (unitaryComponent w g))) (fun γ g g' h => ?_) (fun g => ?_) V hV j)
  · rw [hc', star_add, star_one, star_mul', star_natCast]; ring
  · obtain ⟨d, d0, hd⟩ := bdd hK g
    exact ⟨d, d0, fun x => hd x.1⟩
  · have := D.rpl_equivariant (ι γ) g g' h (v (unitaryComponent w g))
    rwa [← hv _ (hι γ), ← D.c_eqv _ g g' h] at this
  · obtain ⟨ρ, hρ, hy⟩ := moveY π n (l * c) ϖ hw hj D hn hs hπ hϖ (by rw [hc]; push_cast; ring) v h0 hv hx g
    exact ⟨⟨yU hρ _ _ hx, hR2 (mem_borelU_of_isKlingenLeviShape (shp_mat_yU _ _ _ hx))⟩, (mk_eq_iff_isKlingenLeviShape hR1 hz).2 (shp_mat_yU hρ _ _ hx), hy⟩

theorem l4 : ArithmeticGroupCohomology.L4 := ArithmeticGroupCohomology.l4_of ArithmeticGroupCohomology.localLatticeIdentityGLFour ArithmeticGroupCohomology.hsNat ArithmeticGroupCohomology.multiFix
end ArithmeticGroupCohomology
end
end
section
open NumberField MvPolynomial
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ReversedDiagonalTranspose
variable {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem localEmbedding_eq_conjPlace (hS : LocStr) {w : Pl F} (hne : cP (E := F) w ≠ w) {j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F}
    (hl : ∀ w, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w (j w)) {τ : TameTaylorWilesSystems.Gv w 4 →* TameTaylorWilesSystems.Gv (cP (E := F) w) 4} (hd : IsDual w τ)
    (h : TameTaylorWilesSystems.Gv w 4) : j (cP (E := F) w) (τ h) = j w h := by
  have hcc : cP (E := F) (cP (E := F) w) = w := UnitaryLift.conjPlace_conjPlace₆ w
  have hnec : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by rw [hcc]; exact hne.symm
  obtain ⟨_, _, _, hcmp, _, hsep, _⟩ := hS F w
  obtain ⟨hn', _, _, hcmp', _, _, _⟩ := hS F (cP (E := F) w)
  obtain ⟨τ', hd', _⟩ := hn' 4
  have hlw := hl w hne
  have hlc := hl _ hnec
  have hself : unitaryComponent (cP (E := F) w) (j w h) = τ h := by rw [hcmp τ hd, hlw.self]
  apply hsep
  intro u
  by_cases h1 : u = cP (E := F) w
  · subst h1
    rw [hlc.self, hself]
  by_cases h2 : u = cP (E := F) (cP (E := F) w)
  · subst h2
    rw [hcmp' τ' hd', hcmp' τ' hd', hlc.self, hself]
  · rw [hlc.other _ u h1 h2, hlw.other _ u (by rwa [hcc] at h2) h1]
theorem fin_orbit (hC : LocComm) (k : Type) [Field k] (u : Pl F) (δ : TameTaylorWilesSystems.Gv u 4)
    (hδ : ∀ a b, a ≠ b → δ.val a b = 0) : (MulAction.orbit (SymplecticTransfer.IntegralGLSubgroup u (Fin 4)) (δ : TameTaylorWilesSystems.Gv u 4 ⧸ SymplecticTransfer.IntegralGLSubgroup u (Fin 4))).Finite := by
  have h1 := (hC F u 4 k (Level.triv k (TameTaylorWilesSystems.Kx u 4)) (fun _ _ => 0) (Or.inl ⟨rfl, rfl⟩) δ δ ⟨hδ, Or.inl rfl⟩
    ⟨hδ, Or.inl rfl⟩).1
  have h2 : Finite (TameTaylorWilesSystems.Kx u 4 ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx u 4) (TameTaylorWilesSystems.Kx u 4) δ) := h1
  rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at h2
  exact orbit_finite _ δ h2
theorem tr_op (hS : LocStr) (hC : LocComm) (k : Type) [Field k] (K : Subgroup (UUa F)) (V : Finset (Pl F))
    (j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F) (ϖ : ∀ w : Pl F, (Fv w)ˣ)
    (a a' : (Level.triv k K).Act (MvPolynomial (Gd F V × Fin 4) k))
    (hK : K ≤ unitaryProductLevel₃ (fun w => SymplecticTransfer.IntegralGLSubgroup w (Fin 4))) (hj : ∀ w ∉ V, ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 4), j w x ∈ K)
    (hl : ∀ w, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w (j w)) (hu : ∀ w, TameTaylorWilesSystems.Unif (ϖ w))
    (ha : a.op = polyOp (sphOp k V j ϖ)) (ha' : a'.op = polyOp (sphOpC k V j ϖ)) (x : Gd F V × Fin 4) :
    TrRel K (sphOp k V j ϖ x) (sphOpC k V j ϖ x) := by
  have hm : sphOp k V j ϖ x ∈ (Level.triv k K).hecke := by
    have := a.mem (X x)
    rwa [ha, PolynomialOperatorMap₂.polyOp_X] at this
  have hm' : sphOpC k V j ϖ x ∈ (Level.triv k K).hecke := by
    have := a'.mem (X x)
    rwa [ha', PolynomialOperatorMap₂.polyOp_X] at this
  obtain ⟨⟨w, hwV, hne⟩, i⟩ := x
  have hcc : cP (E := F) (cP (E := F) w) = w := UnitaryLift.conjPlace_conjPlace₆ w
  have hnec : cP (E := F) (cP (E := F) w) ≠ cP (E := F) w := by rw [hcc]; exact hne.symm
  obtain ⟨hn, hv, _, _, _, _, _⟩ := hS F w
  obtain ⟨τ, hd, hb, hk, _⟩ := hn 4
  have hkw : TameTaylorWilesSystems.Kx w 4 = SymplecticTransfer.IntegralGLSubgroup w (Fin 4) := TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃
  have hkc : TameTaylorWilesSystems.Kx (cP (E := F) w) 4 = SymplecticTransfer.IntegralGLSubgroup (cP (E := F) w) (Fin 4) := TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃
  have hin : ∀ u : Pl F, cP (E := F) u ≠ u → ∀ h, j u h ∈ K → h ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin 4) := fun u hu' h hh => by
    have h2 := (Subgroup.mem_iInf.1 (hK hh)) u
    rw [Subgroup.mem_comap] at h2
    rwa [(hl u hu').self] at h2
  obtain ⟨k₁, h₁, k₂, h₂, e⟩ := dual_diagonalPowerOnSet τ hd hv (ϖ w) (ϖ (cP (E := F) w)) (hu _) (hu _) (TameTaylorWilesSystems.firstS 4 (i.val + 1))
  rw [hkc] at h₁ h₂
  refine tr_dbl (j w) (j (cP (E := F) w)) (SymplecticTransfer.IntegralGLSubgroup w (Fin 4)) (SymplecticTransfer.IntegralGLSubgroup (cP (E := F) w) (Fin 4))
    (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ w) (TameTaylorWilesSystems.firstS 4 (i.val + 1))) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ (cP (E := F) w)) (TameTaylorWilesSystems.firstS 4 (i.val + 1))) τ
    (localEmbedding_eq_conjPlace hS hne hl hd) ?_ ?_ h₁ h₂ e (fin_orbit hC k _ _ (diagonalPowerOnSet_apply_ne _ _)) (fin_orbit hC k _ _ (diagonalPowerOnSet_apply_ne _ _))
    (hj w hwV) (hin w hne) (hin _ hnec) hm hm'
  · intro c hc
    rw [← hkc] at hc
    obtain ⟨m, rfl⟩ := hb.2 c
    exact ⟨m, hkw ▸ (hk m).1 hc, rfl⟩
  · intro c hc
    rw [← hkw] at hc
    rw [← hkc]
    exact (hk c).2 hc
end ReversedDiagonalTranspose
theorem transpU (hS : ArithmeticGroupCohomology.LocStr) (hC : ArithmeticGroupCohomology.LocComm) (hA : ArithmeticGroupCohomology.ActMk) (hG : ArithmeticGroupCohomology.LocGlob) : ArithmeticGroupCohomology.TranspU := by
  intro F _ _ k _ K V j ϖ a a' hK hj _ hl hu ha ha'
  exact ReversedDiagonalTranspose.transp_of_ops a a' _ _ ha ha' (ReversedDiagonalTranspose.tr_op hS hC k K V j ϖ a a' hK hj hl hu ha ha')
end ArithmeticGroupCohomology
end
end
section
namespace ArithmeticGroupCohomology
theorem diesLow_of (hV : MiddleDegreeVanishing.Van) : DiesFiniteLengthLevel := diesLow hV MiddleDegreeVanishing.genNe devChi levDesc actMk locGlob locComm MiddleDegreeVanishing.coefCh
theorem flatCoefficientCohomologyFiniteness_of_chase (hV : MiddleDegreeVanishing.Van) (hB : TopBd) (hF : TopFin) (hS : IntegralDiagramChase) : FlatCoefficientCohomologyFiniteness :=
  s6int_of (diesLow_of hV) hS steinF steinDv (strDies l4) (transpU locStr locComm actMk locGlob) hB topSt geoU'
    shapiroLemma_holds neatLevelUnitary₂ hF levDesc devChi actMk locStr locGlob locComm lrgSplit LocallySymmetricDeRham.coeffRingLocalFreeReduced_holds
theorem midU2_top (G : BaseChangeAndInduction.Glob) (hV : MiddleDegreeVanishing.Van) (hC : LocallySymmetricDeRham.Chr) (hB : TopBd) (hF : TopFin) (hS : IntegralDiagramChase) (hU : UnitaryCohomologyBaseChange) : SiegelMiddleDegreeResidue :=
  LocallySymmetricDeRham.midU2_fin G (flatCoefficientCohomologyFiniteness_of_chase hV hB hF hS) hU (diesLow_of hV) hC
end ArithmeticGroupCohomology
end
