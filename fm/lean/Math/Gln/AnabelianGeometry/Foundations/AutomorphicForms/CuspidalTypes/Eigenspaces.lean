import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspidalTypes.ResidueClasses
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HeckeRootBound.WhittakerTranslate
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.IndicatorFourierTransform
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ThetaSeries.ScalarMatrices
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Twists.Part01
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open HeckeRootBoundMain B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k m : ℕ} {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om}
  {pi : P ka K → Kˣ} {D : WeightData ka K Om (k + 1)} {v x : P ka K} {ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om} {sq : Om} {A : Sat ka K Om}
  {l l' : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ} {φ : Fam ka K (k + 1) → Om}

theorem differential_single_eq_zero_of_integral (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hK : K0 x = 0) {y : K} (hy : x.1.valuation y ≤ 1) : om (Pi.single x y) = 0 := by
  refine (fr.2.2.2.2.1.2.2.2.2.2.1 K0).2 le_rfl _ fun V t _ => ?_
  by_cases h : V = x
  · subst h; simpa [hK] using hy
  · simp [Pi.single_eq_of_ne h]

theorem exists_residue_addChar_ne_one (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (hK : K0 v = 0) {π : Kˣ} (hπ : B.IsUnif v (π : K)) :
    ∃ Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om, Ψ ≠ 1 ∧ ∀ y ∈ v.1, ψ (om (Pi.single v (y / π))) = Ψ (ResidueClassAtPlace v y) := by
  obtain ⟨Ψ, H⟩ := exists_addChar_residueClass (v := v) (Om := Om) ⟨fun y => ψ (om (Pi.single v (y / π))), by simp, fun a b => by
    rw [add_div, Pi.single_add, map_add, AddChar.map_add_eq_mul]⟩ fun y hy => by
      show ψ (om _) = 1
      rw [differential_single_eq_zero_of_integral fr hK (by rw [map_div₀, div_le_one₀ (valuation_units_pos _ _)]; exact hπ.2 _ hy), AddChar.map_zero_eq_one]
  refine ⟨Ψ, ?_, H⟩
  rintro rfl
  have W := fr.2.2.2.2.1.2.2.2.2.2.1
  have : K0 + Finsupp.single v 1 ≤ K0 := (W _).1 fun a ha => by
    have h1 : om (a - Pi.single v (a v)) = 0 := (W K0).2 le_rfl _ fun V t ht => by
      by_cases h : V = v
      · subst h; simp
      · simpa [Pi.single_eq_of_ne h, Finsupp.single_eq_of_ne h] using ha V t ht
    rw [map_sub, sub_eq_zero] at h1
    by_contra h0
    obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 fr.2.2.2.2.2
    have h2 : a v * π ∈ v.1 := by
      have := ha v _ hπ
      rw [← v.1.valuation_le_one_iff, map_mul, ← le_div_iff₀ (valuation_units_pos _ _)]
      simpa [hK] using this
    have h3 : ψ (om (Pi.single v _)) = 1 := H _ (mul_mem (v.2.1 (c / om a)) h2)
    rw [mul_div_assoc, mul_div_cancel_right₀ _ π.ne_zero, ← Algebra.smul_def, Pi.single_smul, map_smul, ← h1, smul_eq_mul, div_mul_cancel₀ _ h0] at h3
    exact hc h3
  simpa using this v

structure AffineGenericHypotheses (gen : ℤ) (K0 : B.HDiv ka K) (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (pi : P ka K → Kˣ) (m : ℕ) (D : WeightData ka K Om (k + 1)) (v : P ka K)
    (ω : MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om) (Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om) : Prop where
  fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ
  un : ∀ V, B.IsUnif V (pi V : K)
  hK : ∀ z ∈ D.T, K0 z = 0
  ok : D.IsValidWeightData
  ty : TyS om ψ pi m D v ω
  ne : Ψ ≠ 1
  ps : ∀ y ∈ v.1, ψ (om (Pi.single v (y / pi v))) = Ψ (ResidueClassAtPlace v y)

theorem exists_affineGenericHypotheses (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) (un : ∀ V, B.IsUnif V (pi V : K)) (hK : ∀ z ∈ D.T, K0 z = 0) (ok : D.IsValidWeightData) (ty : TyS om ψ pi m D v ω) :
    ∃ Ψ, AffineGenericHypotheses gen K0 om ψ pi m D v ω Ψ := by
  obtain ⟨Ψ, h, h'⟩ := exists_residue_addChar_ne_one fr (hK v ty.1) (un v)
  exact ⟨Ψ, fr, un, hK, ok, ty, h, h'⟩

def LocalTypeCharacter (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (pi : P ka K → Kˣ) (m : ℕ) (Ψ : AddChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om) (l : Fin (k + 1) → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ)
    (x : P ka K) (h : GL (Fin (k + 1)) K) : Om := if x = v then Ψ (∑ i, l i * ResidueClassAtPlace v (AffineSimpleCoord (pi v) h i)) else
  ψ (om (Pi.single x ((∑ i : Fin k, h.val i.castSucc i.succ) / (pi x : K) ^ (2 * m))))
def TransformsByCharacter (D : WeightData ka K Om (k + 1)) (χ : P ka K → GL (Fin (k + 1)) K → Om) (φ : Fam ka K (k + 1) → Om) : Prop :=
  ∀ x ∈ D.T, ∀ g, IsAdelicFamily g → ∀ h : GL (Fin (k + 1)) K, h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x) → φ (g * Pi.mulSingle x h) = χ x h * φ g
def IsCuspidalEigenform (D : WeightData ka K Om (k + 1)) (sq : Om) (A : Sat ka K Om) (φ : Fam ka K (k + 1) → Om) : Prop :=
  IsCuspFormWithoutCentralCharacter D.N φ ∧ (∀ g, ¬ IsAdelicFamily g → φ g = 0) ∧ (∀ g, φ (az (one ka K) D 1 * g) = φ g) ∧ ∀ V, D.N V = 0 → EigAt sq φ V (A V)
def LastCoordUnit (k : ℕ) (a : (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ) (i : Fin (k + 1)) : (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ := if i = Fin.last k then a else 1

theorem ov_one_iff {V : P ka K} : liesOverPlace₄ (one ka K) x V ↔ V = x := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
theorem local_hyp_one_of_isUnif (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ) {t : K} (ht : B.IsUnif x t) : LocalExtensionProperties (one ka K) x t := by
  have := fr.1
  have := Fintype.ofFinite ka
  refine ⟨⟨fr.1, fr.2.1, fr.2.1, Module.finrank_self ka, fun _ => rfl, fun c => ?_, Subsingleton.elim _ _⟩, ⟨x, rfl⟩, ht, fun V h => ov_one_iff.1 h ▸ ht,
    fun a h => Submodule.subset_span ⟨a, h x rfl, rfl⟩, pow_one _, fun a _ => ⟨a, rfl⟩⟩
  show algebraMap ka K c = algebraMap ka K c ^ _
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
theorem az_one_eq_centralElementAtPlace : az (one ka K) D 1 = CentralElementAtPlace D.z D.t D.M := by
  funext V
  simp only [az, ov_one_iff, CentralElementAtPlace, Pi.mulSingle_apply, mul_one]
  split_ifs <;> rfl

namespace AffineGenericHypotheses
variable (E : AffineGenericHypotheses gen K0 om ψ pi m D v ω Ψ) {h h' : GL (Fin (k + 1)) K}
include E
theorem nl (hx : x ∈ D.T) : IsNilpotentLevelSubalgebra x (D.N x) (D.i x) := (E.ok.2.2.2.2 x hx).1
theorem n0 : D.N x = 0 ↔ x ∉ D.T := ⟨fun h hx => by have := (E.nl hx).1; omega, E.ok.2.2.2.1 x⟩
theorem nn : 0 ≤ D.N := fun x => by
  by_cases hx : x ∈ D.T
  · exact zero_le_one.trans (E.nl hx).1
  · exact (E.n0.2 hx).ge
theorem jj {N J} (hJ : IsNilpotentLevelSubalgebra x N J) : h ∈ OnePlusExtendedSubalgebra (one ka K) J ↔ h.val - 1 ∈ J :=
  ⟨fun hh => mem_of_matrixBaseChangeHom_mem_constantExtensionSpan (X := one ka K) (local_hyp_one_of_isUnif E.fr (E.un x)).ok (S := J.toSubmodule) (sub_one_mem_constantExtensionSpan_of_mem_JJ (local_hyp_one_of_isUnif E.fr (E.un x)) hJ hh), mem_onePlusExtendedSubalgebra_one_of_sub_one_mem⟩
theorem kx {N J} (hJ : IsNilpotentLevelSubalgebra x N J) (hh : h ∈ OnePlusExtendedSubalgebra (one ka K) J) : h ∈ Kx (k + 1) x :=
  mem_Kx_of_sub_one_mem_constantExtensionSpan (local_hyp_one_of_isUnif E.fr (E.un x)) hJ.2.1 (sub_one_mem_constantExtensionSpan_of_mem_JJ (local_hyp_one_of_isUnif E.fr (E.un x)) hJ hh) rfl
theorem iv : h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i v) ↔ MemProUnipotentIwahori v (pi v) h := by
  rw [E.jj (E.nl E.ty.1), E.ty.2.2.2.2.2.1]
  refine forall₂_congr fun a b => ?_
  rw [← v.1.valuation_le_one_iff]
  split_ifs with hb
  · exact ⟨fun h => (E.un v).2 _ (h.2 hb), fun h => ⟨(h.trans_lt (E.un v).1).le, fun _ => h.trans_lt (E.un v).1⟩⟩
  · simp [hb]
theorem iv' : h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i v) ↔ h ∈ Kx (k + 1) v ∧ ∀ a b, b ≤ a → v.1.valuation ((h.val - 1) a b) < 1 := by
  refine ⟨fun hh => ⟨E.kx (E.nl E.ty.1) hh, fun a b => ((E.ty.2.2.2.2.2.1 _).1 ((E.jj (E.nl E.ty.1)).1 hh) a b).2⟩, fun hh => mem_onePlusExtendedSubalgebra_one_of_sub_one_mem ((E.ty.2.2.2.2.2.1 _).2 fun a b => ⟨?_, hh.2 a b⟩)⟩
  exact (v.1.valuation_le_one_iff _).1 (sub_mem (mem_boundedValuationMatrices_one_of_mem_Kx hh.1) (one_mem_boundedValuationMatrices v) a b)
theorem ip (hx : x ∈ D.T) (hv : x ≠ v) : IsTranslatedHoweType om ψ pi m D x 1 := E.ty.2.2.2.2.2.2.2 x hx hv

theorem x1 (hx : x ∈ D.T) (hh : Cong x (D.N x) h) : h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x) ∧ LocalTypeCharacter om ψ pi m Ψ l x h = 1 := by
  refine ⟨mem_onePlusExtendedSubalgebra_one_of_sub_one_mem ((E.nl hx).2.2 h hh), ?_⟩
  unfold LocalTypeCharacter
  split_ifs with hv
  · subst hv
    rw [E.ty.2.2.2.1] at hh
    simp [residueClass_affineSimpleCoord_eq_zero (E.un x) hh]
  · rw [differential_single_eq_zero_of_integral E.fr (E.hK x hx), AddChar.map_zero_eq_one]
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (valuation_units_pos _ _) _)]
    refine Valuation.map_sum_le _ fun i _ => ?_
    have := hh.2 _ (E.un x) i.castSucc i.succ
    rw [(E.ip hx hv).1] at this
    norm_cast at this
    simpa [(Fin.castSucc_lt_succ (i := i)).ne] using this

theorem xm (hx : x ∈ D.T) (hh : h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x)) (hh' : h' ∈ OnePlusExtendedSubalgebra (one ka K) (D.i x)) :
    LocalTypeCharacter om ψ pi m Ψ l x (h * h') = LocalTypeCharacter om ψ pi m Ψ l x h * LocalTypeCharacter om ψ pi m Ψ l x h' := by
  unfold LocalTypeCharacter
  split_ifs with hv
  · subst hv
    simp only [residueClass_affineSimpleCoord_mul (E.un x) (E.iv.1 hh) (E.iv.1 hh'), mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]
  · have e : (h * h').val = h.val + h'.val + ((h.val - 1) * (h'.val - 1) - 1) := by rw [Units.val_mul]; noncomm_ring
    simp only [e, Matrix.add_apply, Finset.sum_add_distrib, add_div, Pi.single_add, map_add, AddChar.map_add_eq_mul]
    rw [differential_single_eq_zero_of_integral E.fr (E.hK x hx) (y := (∑ i : Fin k, (_ * _ - 1 : Matrix _ _ K) _ _) / _), AddChar.map_zero_eq_one, mul_one]
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos (valuation_units_pos _ _) _)]
    refine Valuation.map_sum_le _ fun i _ => ?_
    have := mul_mem_boundedValuationMatrices (V := x) ((((E.ip hx hv).2.1 h).1 hh).2 _ (E.un x)) ((((E.ip hx hv).2.1 h').1 hh').2 _ (E.un x)) i.castSucc i.succ
    rw [zpow_natCast, ← pow_add, ← two_mul] at this
    simpa [(Fin.castSucc_lt_succ (i := i)).ne] using this

theorem xl (a) (hh : h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i v)) : LocalTypeCharacter om ψ pi m Ψ (LastCoordUnit k a) v h =
    ψ (om (Pi.single v (((∑ i : Fin k, h.val i.castSucc i.succ) + FunctionFieldLFunctionRoots.resLift v a.1 * ((h.val - 1) (Fin.last k) 0 / (pi v : K))) / (pi v : K)))) := by
  have i := affineSimpleCoord_mem (E.iv.1 hh)
  have i1 := sum_mem fun (j : Fin k) (_ : j ∈ Finset.univ) => i j.castSucc
  have i2 := mul_mem (residueClass_resLift a.1).1 (i (Fin.last k))
  simp only [← affineSimpleCoord_castSucc (π := pi v), ← affineSimpleCoord_last]
  rw [E.ps _ (add_mem i1 i2), residueClass_add i1 i2, (residueClass_sum_and_prod fun j : Fin k => i j.castSucc).1, residueClass_mul (residueClass_resLift a.1).1 (i _), (residueClass_resLift a.1).2]
  simp [LocalTypeCharacter, LastCoordUnit, Fin.sum_univ_castSucc, (Fin.castSucc_lt_last _).ne]

theorem transformsByCharacter_iff_howeAt : TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ l) φ ↔ HoweAt om ψ pi (D.T.erase v) m φ ∧
    ∀ g, IsAdelicFamily g → ∀ h : GL (Fin (k + 1)) K, h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i v) → φ (g * Pi.mulSingle v h) = LocalTypeCharacter om ψ pi m Ψ l v h * φ g := by
  refine ⟨fun H => ⟨fun z hz g hg h hh => ?_, H v E.ty.1⟩, fun H z hz g hg h hh => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hz
    rw [H z h2 g hg h (((E.ip h2 h1).2.1 h).2 hh), LocalTypeCharacter, if_neg h1]
  · by_cases h1 : z = v
    · subst h1; exact H.2 g hg h hh
    · rw [H.1 z (Finset.mem_erase.2 ⟨h1, hz⟩) g hg h (((E.ip hz h1).2.1 h).1 hh), LocalTypeCharacter, if_neg h1]

theorem ys (a) : Ys om ψ pi m D sq A v a = Submodule.span Om {φ | IsCuspidalEigenform D sq A φ ∧ TransformsByCharacter D (LocalTypeCharacter om ψ pi m Ψ (LastCoordUnit k a)) φ} := by
  refine congrArg (Submodule.span Om) (Set.ext fun φ => ?_)
  simp only [Set.mem_setOf_eq, E.transformsByCharacter_iff_howeAt, IsCuspidalEigenform, and_assoc]
  iterate 5 refine and_congr Iff.rfl ?_
  exact forall₄_congr fun g _ h hh => by rw [E.xl a hh]
end AffineGenericHypotheses
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
