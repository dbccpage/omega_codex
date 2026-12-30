import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.SteinbergCondition
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
variable {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime]
def HasBigImageWithConjugation (L : Fld) (ρ : Rep 2 ℤ_[l]) : Prop := PolarisedDeformation.Big L (AutomorphyLiftingStatement.red (du ρ)) ∧
  ∃ g ∈ Gal L, ‖eps l g + 1‖ < 1 ∧ (AutomorphyLiftingStatement.red (du ρ) g).val.trace = 0
structure Pre (F E₀ M : Fld) (W A : WeierstrassCurve Qb) (ρ : Rep 2 ℤ_[l]) (ρ' : Rep 2 ℤ_[l']) (θ : G → ℤ_[l']ˣ)
    (S : Set (Ideal Zb)) : Prop where
  tr : TR F
  real : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ F ∧ x ^ 2 = m
  im : ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧ E₀ = IntermediateField.adjoin ℚ {δ}
  ne : l ≠ l'
  ovr : IsEllipticCurveOver F W ∧ IsEllipticCurveOver F A
  tate : (∃ e, Tate F W e ρ) ∧ ∃ e, Tate F A e ρ'
  iso : TorIso F (Gal F) A (md ρ)
  qd : IsQuadraticExtensionFld F M
  cx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M
  cm : IsCMTypeCharacter F M θ
  mon : Mon F M (fun g => um l' (θ g)) (md ρ')
  spl : SplC l (F ⊔ E₀) ∧ SplC l' (F ⊔ E₀ ⊔ M)
  good : ∀ P : Ideal Zb, P.IsMaximal → (P ∈ S ∨ (l : Zb) ∈ P ∨ (l' : Zb) ∈ P) →
    (∃ a, GoodAt F W P a) ∧ ∃ a, GoodAt F A P a
  max : ∀ P ∈ S, P.IsMaximal ∧ Ine P ⊓ Gal F ≤ Gal E₀
  fin : ∃ B : Finset ℕ, ∀ P ∈ S, ¬ Off B P
  inv : ∀ P ∈ S, ∀ g ∈ Gal F, g • P ∈ S
  out : ∃ P ∈ S, ∃ s ∈ loc F P ⊓ Gal E₀, s ∉ Gal M
  big : ∀ K, F ≤ K → FiniteDimensional ℚ K → SplC l (K ⊔ E₀) → (∃ s ∈ Gal (K ⊔ E₀), s ∉ Gal M) → HasBigImageWithConjugation (K ⊔ E₀) ρ
namespace T
def ResiduallyTrivialInertiaUnipotent : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (ρ : Rep 2 ℤ_[l]) (P : Ideal Zb), l ≠ 2 → TameTaylorWilesSystems.Away l k P →
  IsHom (loc k P) ρ → IsRep (loc k P) (du ρ) → Unram k P (md ρ) → ∀ g ∈ Ine P ⊓ Gal k, ((du ρ g).val - 1) ^ 2 = 0
def FullImagePersists : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F L : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l]), C < l →
  IsEllipticCurveOver F W → Tate F W e ρ → Full F ρ → F ≤ L → FiniteDimensional ℚ L → SplC l L → Full L ρ ∧ HasBigImageWithConjugation L ρ
def MonomialImageBigPersists : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F M L : Fld) (ρ : Rep 2 ℤ_[l]) (θ : G → ℤ_[l]ˣ), C < l →
  IsQuadraticExtensionFld F M → IsHom (Gal F) ρ → (∀ g ∈ Gal F, (ρ g).val.det = ez l g) → IsCMTypeCharacter F M θ →
  Mon F M (fun g => um l (θ g)) (md ρ) → F ≤ L → FiniteDimensional ℚ L → SplC l (L ⊔ M) → (∃ s ∈ Gal L, s ∉ Gal M) →
  HasBigImageWithConjugation L ρ
def InducedCharacterBaseCase : Prop := ∀ (l : ℕ) [Fact l.Prime] (K M : Fld) (ρ : Rep 2 ℤ_[l]) (θ : G → ℤ_[l]ˣ), l ≠ 2 → TR K → IsQuadraticExtensionFld K M →
  (∀ c, IsComplexConjugation₄ c → c ∉ Gal M) → SplC l M → IsCMTypeCharacter K M θ → IsHom (Gal K) ρ → (∀ g ∈ Gal K, (ρ g).val.det = ez l g) →
  Mon K M (fun g => um l (θ g)) (md ρ) → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Unram K P (md ρ)) →
  ∃ θ' σ T, TotallyRealModularity.DihedralInducedData K M θ' σ T ∧ ∀ g ∈ Gal K, (AutomorphyLiftingStatement.red T g).val.charpoly = (AutomorphyLiftingStatement.red (du ρ) g).val.charpoly
def FinalSolubleExtension : Prop := ∃ C₀ : ℕ, ∀ (C l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (F E₀ M : Fld) W A (ρ : Rep 2 ℤ_[l])
  (ρ' : Rep 2 ℤ_[l']) θ S, C₀ < l → C₀ < l' → C < l → C < l' → Pre F E₀ M W A ρ ρ' θ S →
  ∃ K U, F ≤ K ∧ TotallyRealModularity.CompatibleSystemChainData C K E₀ U (du ρ) (du ρ') ∧ ∀ P ∈ S, loc F P ≤ Gal K ∧ P ∉ U
def Fits (l : ℕ) (F F' E₀ : Fld) (Z : Finset (Ideal Zb)) (S : Set (Ideal Zb)) : Prop := F ≤ F' ∧
  ∀ P ∈ Z, (l : Zb) ∉ P ∧ ∀ g ∈ Gal F, Dec (g • P) ≤ Gal E₀ ∧ loc F (g • P) ≤ Gal F' ∧ g • P ∈ S
def AuxiliaryChoices (b : Prop) : Prop := ∀ (C : ℕ) (F : Fld) (W : WeierstrassCurve Qb) (Z : Finset (Ideal Zb)), TR F → IsEllipticCurveOver F W →
  (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ F ∧ x ^ 2 = m) → (IsDihedralCurve F W ↔ b) →
  (∀ P ∈ Z, P.IsMaximal ∧ ∃ a, GoodAt F W P a) →
  ∃ (l l' : ℕ) (_ : Fact l.Prime) (_ : Fact l'.Prime) (F' E₀ M : Fld) (A : WeierstrassCurve Qb) (e : ℕ → Fin 2 → Pt W)
    (ρ : Rep 2 ℤ_[l]) (ρ' : Rep 2 ℤ_[l']) (θ : G → ℤ_[l']ˣ) (S : Set (Ideal Zb)), C < l ∧ C < l' ∧
    (∀ k, IsEllipticCurveOver k W → k ≤ F → ∃ ρ₀ : Rep 2 ℤ_[l], Tate k W e ρ₀ ∧ ∀ g ∈ Gal F', ρ₀ g = ρ g) ∧
    Pre F' E₀ M W A ρ ρ' θ S ∧ Fits l F F' E₀ Z S
end T
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.BigImagePersistence
variable {l : ℕ} [Fact l.Prime]

theorem conj_mem_inertia_smul₉ {P : Ideal Zb} {g : G} (t : G) (hg : g ∈ Ine P) : t * g * t⁻¹ ∈ Ine (t • P) := by
  intro x
  have h2 := Ideal.smul_mem_pointwise_smul t _ P (hg (t⁻¹ • x))
  simpa [mul_smul, smul_sub] using h2

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (t : G) : (t • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem nat_smul {P : Ideal Zb} {n : ℕ} (h : (n : Zb) ∈ P) (t : G) : (n : Zb) ∈ t • P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : t⁻¹ • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb t⁻¹) n
  rwa [this]

def dl {A : Type} [CommRing A] : GL (Fin 2) A →* GL (Fin 2) A where
  toFun g := ⟨(g⁻¹.val)ᵀ, g.valᵀ, by rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [mul_inv_rev, Matrix.transpose_mul])

def zmodCastToCharField (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ZMod.castHom (dvd_refl l) (kl l)

def psi (l : ℕ) [Fact l.Prime] : GL (Fin 2) (ZMod l) →* GL (Fin 2) (kl l) :=
  (Matrix.GeneralLinearGroup.map (zmodCastToCharField l)).comp dl

theorem norm_padicIntToIntegers (y : ℤ_[l]) : ‖((zO l y : Ol l) : Ql l)‖ = ‖y‖ := by
  show ‖algebraMap ℚ_[l] (Ql l) (y : ℚ_[l])‖ = _
  rw [norm_algebraMap']; rfl

theorem f_eq (x : ℤ_[l]) : IsLocalRing.residue (Ol l) (zO l x) = zmodCastToCharField l (PadicInt.toZMod x) := by
  set n := (PadicInt.toZMod x).val with hn
  have h1 : ‖x - (n : ℤ_[l])‖ < 1 := PadicInt.mem_nonunits.1 (by
    show _ ∈ IsLocalRing.maximalIdeal ℤ_[l]
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self])
  have h2 := res_zero (l := l) (x := zO l (x - (n : ℤ_[l]))) (by rw [norm_padicIntToIntegers]; exact h1)
  rw [map_sub, map_sub, map_natCast, map_natCast, sub_eq_zero] at h2
  rw [h2, ← ZMod.natCast_zmod_val (PadicInt.toZMod x), map_natCast]

theorem reduction_dualRep_eq (ρ : Rep 2 ℤ_[l]) (g : G) : AutomorphyLiftingStatement.red (du ρ) g = psi l (md ρ g) := by
  apply Units.ext; ext i j
  show IsLocalRing.residue (Ol l) (zO l (((ρ g)⁻¹).val j i)) = zmodCastToCharField l (((md ρ g)⁻¹).val j i)
  rw [f_eq, md, ← map_inv]; rfl

theorem tr_inv {A : Type} [CommRing A] (h : GL (Fin 2) A) (ht : h.val.trace = 0) : (h⁻¹).val.trace = 0 := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.trace_smul]
  rw [Matrix.trace_fin_two] at ht ⊢
  simp [add_comm, ht]

theorem tr_psi (h : GL (Fin 2) (ZMod l)) (ht : h.val.trace = 0) : (psi l h).val.trace = 0 := by
  have := tr_inv h ht
  rw [Matrix.trace_fin_two] at this ⊢
  show zmodCastToCharField l ((h⁻¹).val 0 0) + zmodCastToCharField l ((h⁻¹).val 1 1) = 0
  rw [← map_add, this, map_zero]

theorem psi_inj : Function.Injective (psi l) := fun a b h => by
  have h1 : a⁻¹ = b⁻¹ := by
    apply Units.ext; ext i j
    have := congrArg (fun x : GL (Fin 2) (kl l) => x.val j i) h
    exact (zmodCastToCharField l).injective this
  exact inv_injective h1

theorem unitsToZMod_surjective (b : (ZMod l)ˣ) : ∃ u : ℤ_[l]ˣ, um l u = b := by
  have hx : PadicInt.toZMod ((b.val.val : ℕ) : ℤ_[l]) = b.val := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hu : IsUnit ((b.val.val : ℕ) : ℤ_[l]) := by
    by_contra h
    have h1 : ((b.val.val : ℕ) : ℤ_[l]) ∈ IsLocalRing.maximalIdeal ℤ_[l] := h
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hx] at h1
    exact b.ne_zero h1
  exact ⟨hu.unit, Units.ext hx⟩

theorem um_ez_eq_modCyclotomicCharacter (g : G) : um l (ez l g) = modCyclotomicCharacter l g := rfl

theorem mem_cyc {g : G} : g ∈ Gal (cyc l) ↔ modCyclotomicCharacter l g = 1 :=
  ⟨modCyclotomicCharacter_one, fun h => mem_Gal_cyc.2 fun z hz => by
    have : Fact (1 < l) := ⟨(Fact.out : l.Prime).one_lt⟩
    rw [modCyclotomicCharacter_spec₂ g hz, h]; simp [ZMod.val_one]⟩

theorem hom_one {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  simpa using this

theorem hom_inv {M : Type} [Group M] {H : Subgroup G} {r : G → M} (h : IsHom H r) {g : G} (hg : g ∈ H) :
    r g⁻¹ = (r g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← h _ (inv_mem hg) _ hg]; simp [hom_one h])

theorem isHom_modReduction₂ {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (h : IsHom H ρ) : IsHom H (md ρ) :=
  fun a ha b hb => by simp [md, h a ha b hb]

theorem isHom_reduction_dualRep {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (h : IsHom H ρ) : IsHom H (AutomorphyLiftingStatement.red (du ρ)) :=
  fun a ha b hb => by simp only [reduction_dualRep_eq, isHom_modReduction₂ h a ha b hb, map_mul]

theorem det_e {ρ : Rep 2 ℤ_[l]} {g : G} (h : (ρ g).val.det = ez l g) : (md ρ g).val.det = modCyclotomicCharacter l g := by
  show ((PadicInt.toZMod (p := l)).mapMatrix (ρ g).val).det = _
  rw [← RingHom.map_det, h]; rfl

theorem reduction_dualRep_trace_eq_zero_of_trace_eq_zero (ρ : Rep 2 ℤ_[l]) {g : G} (t : (md ρ g).val.trace = 0) (e : modCyclotomicCharacter l g = -1) :
    ‖eps l g + 1‖ < 1 ∧ (AutomorphyLiftingStatement.red (du ρ) g).val.trace = 0 := by
  refine ⟨?_, by rw [reduction_dualRep_eq]; exact tr_psi _ t⟩
  have h0 : eps l g + 1 = algebraMap ℚ_[l] (Ql l) (((ez l g).val + 1 : ℤ_[l]) : ℚ_[l]) := by
    simp [eps, ez]
  rw [h0, norm_algebraMap']
  refine PadicInt.mem_nonunits.1 ?_
  show _ ∈ IsLocalRing.maximalIdeal ℤ_[l]
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_one]
  have : PadicInt.toZMod (ez l g).val = -1 := by
    show (modCyclotomicCharacter l g : ZMod l) = -1
    rw [e]; simp
  rw [this]; simp

end EllipticTateModule.BigImagePersistence
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.BigImagePersistence
variable {l : ℕ} [Fact l.Prime]

abbrev InertiaImageClosure (l : ℕ) [Fact l.Prime] (r : Rep 2 (ZMod l)) : Subgroup (GL (Fin 2) (ZMod l)) :=
  Subgroup.closure {h | ∃ (P : Ideal Zb) (g : G), P.IsMaximal ∧ (l : Zb) ∈ P ∧ g ∈ Ine P ∧ r g = h}

theorem Hi_lift {L : Fld} {r : Rep 2 (ZMod l)} (hom : IsHom (Gal L) r)
    (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal L) {h : GL (Fin 2) (ZMod l)}
    (hh : h ∈ InertiaImageClosure l r) : ∃ g ∈ Gal L, r g = h := by
  induction hh using Subgroup.closure_induction with
  | mem x hx => obtain ⟨P, g, hP, hl, hg, rfl⟩ := hx; exact ⟨g, spl P hP hl hg, rfl⟩
  | one => exact ⟨1, one_mem _, hom_one hom⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a * b, mul_mem ha hb, hom a ha b hb⟩
  | inv x _ hx => obtain ⟨a, ha, rfl⟩ := hx; exact ⟨a⁻¹, inv_mem ha, hom_inv hom ha⟩

theorem Hi_conj {F : Fld} {r : Rep 2 (ZMod l)} (hom : IsHom (Gal F) r)
    (spl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal F) {t : G} (ht : t ∈ Gal F)
    {h : GL (Fin 2) (ZMod l)} (hh : h ∈ InertiaImageClosure l r) : r t * h * (r t)⁻¹ ∈ InertiaImageClosure l r := by
  induction hh using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨P, g, hP, hl, hg, rfl⟩ := hx
    have gF := spl P hP hl hg
    refine Subgroup.subset_closure ⟨t • P, t * g * t⁻¹, max_smul hP t, nat_smul hl t, conj_mem_inertia_smul₉ t hg, ?_⟩
    rw [hom _ (mul_mem ht gF) _ (inv_mem ht), hom _ ht _ gF, hom_inv hom ht]
  | one => simp [one_mem]
  | mul x y _ _ hx hy => have := mul_mem hx hy; convert this using 1; group
  | inv x _ hx => have := inv_mem hx; convert this using 1; group

def sw (l : ℕ) [Fact l.Prime] : GL (Fin 2) (ZMod l) :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

theorem full_L {F L : Fld} {ρ : Rep 2 ℤ_[l]} (hI : T.AbelianInertiaImages) (odd : l ≠ 2)
    (d2 : ∀ H : Subgroup (GL (Fin 2) (ZMod l)),
      (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∀ h ∈ H, s * h * s⁻¹ ∈ H) →
      (∃ h ∈ H, ∀ c : ZMod l, h.val ≠ c • 1) → ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ H)
    (hom : IsHom (Gal F) ρ) (det : ∀ g ∈ Gal F, (ρ g).val.det = ez l g) (fu : Full F ρ) (hFL : F ≤ L)
    (spl : SplC l L) :
    Full L ρ ∧ ∃ g ∈ Gal L, ‖eps l g + 1‖ < 1 ∧ (AutomorphyLiftingStatement.red (du ρ) g).val.trace = 0 := by
  have hm := isHom_modReduction₂ hom
  have hL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
  have sp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal L :=
    fun P hP hl => (Ideal.inertia_le_stabilizer P).trans (spl P hP hl)
  have hmL : IsHom (Gal L) (md ρ) := fun a ha b hb => hm a (hL ha) b (hL hb)
  have dt : ∀ g ∈ Gal F, (md ρ g).val.det = modCyclotomicCharacter l g := fun g hg => det_e (det g hg)
  obtain ⟨P, hP, lP⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by rw [ZMod.ringChar_zmod_n]; exact odd)
  have a0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  obtain ⟨u, hu⟩ := unitsToZMod_surjective (Units.mk0 a a0)
  obtain ⟨g, gI, gu⟩ := hI.2.1 l P hP lP u
  have gL := sp P hP lP gI
  have gd : (md ρ g).val.det = a := by rw [dt g (hL gL), ← um_ez_eq_modCyclotomicCharacter, gu, hu]; rfl
  have sl : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ InertiaImageClosure l (md ρ) :=
    d2 _ (fun s hs h hh => by
      obtain ⟨t, ht, rfl⟩ := fu s hs
      exact Hi_conj hm (fun P hP hl => (sp P hP hl).trans fun _ => hL) ht.1 hh)
      ⟨md ρ g, Subgroup.subset_closure ⟨P, g, hP, lP, gI, rfl⟩, fun c hc => ha ⟨c, by
        rw [← gd, hc, Matrix.det_smul]; simp [pow_two]⟩⟩
  have fl : Full L ρ := fun s hs => by
    obtain ⟨g, gL, rfl⟩ := Hi_lift hmL sp (sl s hs)
    refine ⟨g, ⟨gL, mem_cyc.2 (Units.ext ?_)⟩, rfl⟩
    rw [← dt g (hL gL)]; simpa using hs
  refine ⟨fl, ?_⟩
  obtain ⟨v, hv⟩ := unitsToZMod_surjective (-1 : (ZMod l)ˣ)
  obtain ⟨i, iI, iv⟩ := hI.2.1 l P hP lP v
  have iL := sp P hP lP iI
  have ie : modCyclotomicCharacter l i = -1 := by rw [← um_ez_eq_modCyclotomicCharacter, iv, hv]
  have hs : (sw l * (md ρ i)⁻¹).val.det = 1 := by
    have h1 : (md ρ i).val.det * ((md ρ i)⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rw [dt i (hL iL), ie] at h1
    rw [Units.val_mul, Matrix.det_mul]
    have h2 : (sw l).val.det = -1 := by simp [sw, Matrix.det_fin_two]
    rw [h2]
    simpa using h1
  obtain ⟨t, ⟨tL, tc⟩, ht⟩ := fl _ hs
  refine ⟨t * i, mul_mem tL iL, reduction_dualRep_trace_eq_zero_of_trace_eq_zero ρ ?_ ?_⟩
  · rw [hmL _ tL _ iL, ht]
    simp [sw, Matrix.trace_fin_two]
  · rw [map_mul, mem_cyc.1 tc, one_mul, ie]

end EllipticTateModule.BigImagePersistence

end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.BigImagePersistence
variable {l : ℕ} [Fact l.Prime]

theorem eq_bot_or_top_of_diagonal_antidiagonal_stable {K : Type} [Field K] (D W : Matrix (Fin 2) (Fin 2) K) (a b : K) (V : Submodule K (Fin 2 → K))
    (hab : a ≠ b) (hD : D = !![a, 0; 0, b]) (w0 : W 0 0 = 0) (w1 : W 1 1 = 0) (n0 : W 0 1 ≠ 0)
    (n1 : W 1 0 ≠ 0) (sD : ∀ v ∈ V, D *ᵥ v ∈ V) (sW : ∀ v ∈ V, W *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  by_cases hV : V = ⊥
  · exact Or.inl hV
  right
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have ab := sub_ne_zero.2 hab
  have ba := sub_ne_zero.2 hab.symm
  have dv : ∀ u : Fin 2 → K, D *ᵥ u = ![a * u 0, b * u 1] := fun u => by
    subst hD; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have wv : ∀ u : Fin 2 → K, W *ᵥ u = ![W 0 1 * u 1, W 1 0 * u 0] := fun u => by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, w0, w1]
  have e0 : v 0 ≠ 0 → (![1, 0] : Fin 2 → K) ∈ V := fun h => by
    have := V.smul_mem ((a - b) * v 0)⁻¹ (V.sub_mem (sD v hv) (V.smul_mem b hv))
    convert this using 1
    rw [dv]; ext i; fin_cases i <;> (simp [Matrix.vecHead, Matrix.vecTail]; try field_simp; try ring)
  have e1 : v 1 ≠ 0 → (![0, 1] : Fin 2 → K) ∈ V := fun h => by
    have := V.smul_mem ((b - a) * v 1)⁻¹ (V.sub_mem (sD v hv) (V.smul_mem a hv))
    convert this using 1
    rw [dv]; ext i; fin_cases i <;> (simp [Matrix.vecHead, Matrix.vecTail]; try field_simp; try ring)
  have t01 : (![1, 0] : Fin 2 → K) ∈ V → (![0, 1] : Fin 2 → K) ∈ V := fun h => by
    have := V.smul_mem (W 1 0)⁻¹ (sW _ h)
    convert this using 1
    rw [wv]; ext i; fin_cases i <;> simp [n1]
  have t10 : (![0, 1] : Fin 2 → K) ∈ V → (![1, 0] : Fin 2 → K) ∈ V := fun h => by
    have := V.smul_mem (W 0 1)⁻¹ (sW _ h)
    convert this using 1
    rw [wv]; ext i; fin_cases i <;> simp [n0]
  have both : (![1, 0] : Fin 2 → K) ∈ V ∧ (![0, 1] : Fin 2 → K) ∈ V := by
    by_cases h : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h' => v0 (by ext i; fin_cases i <;> simp [h, h'])
      exact ⟨t10 (e1 h1), e1 h1⟩
    · exact ⟨e0 h, t01 (e0 h)⟩
  refine eq_top_iff.2 fun u _ => ?_
  have := V.add_mem (V.smul_mem (u 0) both.1) (V.smul_mem (u 1) both.2)
  convert this using 1
  ext i; fin_cases i <;> simp

theorem anti_ne {K : Type} [Field K] (U : GL (Fin 2) K) (h0 : U.val 0 0 = 0) (h1 : U.val 1 1 = 0) :
    U.val 0 1 ≠ 0 ∧ U.val 1 0 ≠ 0 := by
  have := (Matrix.isUnits_det_units U).ne_zero
  rw [Matrix.det_fin_two, h0, h1] at this
  constructor <;> (intro h; apply this; simp [h])

theorem eq_bot_or_top_of_conj_diagonal_antidiagonal_stable {K : Type} [Field K] (A B Y : GL (Fin 2) K) (a b : K) (V : Submodule K (Fin 2 → K))
    (hab : a ≠ b) (dA : (Y * A * Y⁻¹).val = !![a, 0; 0, b]) (w0 : (Y * B * Y⁻¹).val 0 0 = 0)
    (w1 : (Y * B * Y⁻¹).val 1 1 = 0) (sA : ∀ v ∈ V, A.val *ᵥ v ∈ V) (sB : ∀ v ∈ V, B.val *ᵥ v ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  have yy : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul]; simp
  let V' : Submodule K (Fin 2 → K) := V.comap (Matrix.mulVecLin Y⁻¹.val)
  have mV : ∀ u, u ∈ V' ↔ Y⁻¹.val *ᵥ u ∈ V := fun u => Iff.rfl
  have st : ∀ C : GL (Fin 2) K, (∀ v ∈ V, C.val *ᵥ v ∈ V) → ∀ u ∈ V', (Y * C * Y⁻¹).val *ᵥ u ∈ V' := by
    intro C hC u hu
    rw [mV, Matrix.mulVec_mulVec, Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, yy, one_mul,
      ← Matrix.mulVec_mulVec]
    exact hC _ hu
  obtain ⟨n0, n1⟩ := anti_ne _ w0 w1
  rcases eq_bot_or_top_of_diagonal_antidiagonal_stable _ _ a b V' hab dA w0 w1 n0 n1 (st A sA) (st B sB) with h | h
  · left
    refine eq_bot_iff.2 fun v hv => ?_
    have h1 : Y.val *ᵥ v ∈ V' := by rw [mV, Matrix.mulVec_mulVec, yy, Matrix.one_mulVec]; exact hv
    rw [h, Submodule.mem_bot] at h1
    have e : v = Y⁻¹.val *ᵥ (Y.val *ᵥ v) := by rw [Matrix.mulVec_mulVec, yy, Matrix.one_mulVec]
    rw [e, h1, Matrix.mulVec_zero]; exact Submodule.zero_mem _
  · right
    refine eq_top_iff.2 fun v _ => ?_
    have h1 : Y.val *ᵥ v ∈ V' := h ▸ Submodule.mem_top
    rwa [mV, Matrix.mulVec_mulVec, yy, Matrix.one_mulVec] at h1

theorem comm_ne {K : Type} [Field K] {A B W : Matrix (Fin 2) (Fin 2) K} {p q p' q' : K}
    (hA : A = !![p, 0; 0, q]) (hB : B = !![p', 0; 0, q']) (w0 : W 0 0 = 0) (w1 : W 1 1 = 0)
    (n0 : W 0 1 ≠ 0) (n1 : W 1 0 ≠ 0) (hW : B * W * A = W) (hpq : p ^ 2 ≠ q ^ 2) : p * p' ≠ q * q' := by
  subst hA hB
  have e1 : p' * W 0 1 * q = W 0 1 := by
    have := congrFun (congrFun hW 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, w0, w1] using this
  have e2 : q' * W 1 0 * p = W 1 0 := by
    have := congrFun (congrFun hW 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, w0, w1] using this
  intro h; apply hpq
  have f1 : p' * q = 1 := by apply mul_right_cancel₀ n0; linear_combination e1
  have f2 : q' * p = 1 := by apply mul_right_cancel₀ n1; linear_combination e2
  linear_combination p * q * h - p ^ 2 * f1 + q ^ 2 * f2

theorem psi_diag (h : GL (Fin 2) (ZMod l)) {p q : ZMod l} (hh : h.val = !![p, 0; 0, q]) :
    (psi l h).val = !![zmodCastToCharField l p⁻¹, 0; 0, zmodCastToCharField l q⁻¹] := by
  have hd := (Matrix.isUnits_det_units h).ne_zero
  rw [hh, Matrix.det_fin_two_of] at hd
  have p0 : p ≠ 0 := fun e => hd (by simp [e])
  have q0 : q ≠ 0 := fun e => hd (by simp [e])
  have hi : (h⁻¹).val = !![p⁻¹, 0; 0, q⁻¹] := Units.inv_eq_of_mul_eq_one_right (by
    rw [hh]; simp [Matrix.one_fin_two, p0, q0])
  ext i j
  show zmodCastToCharField l ((h⁻¹).val j i) = _
  rw [hi]; fin_cases i <;> fin_cases j <;> simp

theorem psi_anti (h : GL (Fin 2) (ZMod l)) (h0 : h.val 0 0 = 0) (h1 : h.val 1 1 = 0) :
    (psi l h).val 0 0 = 0 ∧ (psi l h).val 1 1 = 0 := by
  have hi : (h⁻¹).val 0 0 = 0 ∧ (h⁻¹).val 1 1 = 0 := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [h0, h1]
  constructor
  · show zmodCastToCharField l ((h⁻¹).val 0 0) = 0
    rw [hi.1, map_zero]
  · show zmodCastToCharField l ((h⁻¹).val 1 1) = 0
    rw [hi.2, map_zero]

theorem diag_pow (A : GL (Fin 2) (ZMod l)) (u v : (ZMod l)ˣ) (h : A.val = !![u.val, 0; 0, v.val]) :
    A ^ (l - 1) = 1 := by
  apply Units.ext
  have e : !![u.val, 0; 0, v.val] = Matrix.diagonal ![u.val, v.val] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hu := congrArg Units.val (ZMod.units_pow_card_sub_one_eq_one l u)
  have hv := congrArg Units.val (ZMod.units_pow_card_sub_one_eq_one l v)
  rw [Units.val_pow_eq_pow_val, h, e, Matrix.diagonal_pow, Units.val_one, ← Matrix.diagonal_one]
  congr 1
  ext i; fin_cases i
  · simpa using hu
  · simpa using hv

end EllipticTateModule.BigImagePersistence
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.T
def AuxiliaryChoicesOverSubfield (b : Prop) : Prop := ∀ (C : ℕ) (k F : Fld) (W : WeierstrassCurve Qb) (Z : Finset (Ideal Zb)), TR F → IsEllipticCurveOver k W →
  k ≤ F → (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ F ∧ x ^ 2 = m) → (IsDihedralCurve F W ↔ b) →
  (∀ P ∈ Z, P.IsMaximal ∧ ∃ a, GoodAt F W P a) →
  ∃ (l l' : ℕ) (_ : Fact l.Prime) (_ : Fact l'.Prime) (F' E₀ M : Fld) (A : WeierstrassCurve Qb) (e : ℕ → Fin 2 → Pt W)
    (ρ : Rep 2 ℤ_[l]) (ρ' : Rep 2 ℤ_[l']) (θ : G → ℤ_[l']ˣ) (S : Set (Ideal Zb)), C < l ∧ C < l' ∧
    Tate k W e ρ ∧ Pre F' E₀ M W A ρ ρ' θ S ∧ Fits l F F' E₀ Z S
def UnramifiedLocalIsomorphism : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb) (φ : G) (r r' : Rep 2 (ZMod l)), l ≠ 2 →
  FiniteDimensional ℚ k → P.IsMaximal → IsFrob k P φ → IsOpenKernelHom (loc k P) r → IsOpenKernelHom (loc k P) r' → Unram k P r → Unram k P r' →
  ((r φ).val.trace = (r' φ).val.trace → (r φ).val.det = (r' φ).val.det →
    ((r φ).val.trace ^ 2 ≠ 4 * (r φ).val.det ∨ (∃ c : ZMod l, (r φ).val = c • 1) ∧ ∃ c : ZMod l, (r' φ).val = c • 1) →
    Iso (loc k P) r r') ∧ ((r φ).val.trace = 0 → Cen (loc k P) r)
def CharactersAgreeInertiaFrobenius : Prop := (∀ (A : Type) [Group A] (k : Fld) (P : Ideal Zb) (φ : G) (χ χ' : G → A), FiniteDimensional ℚ k →
    P.IsMaximal → IsFrob k P φ → IsOpenKernelHom (loc k P) χ → IsOpenKernelHom (loc k P) χ' → (∀ g ∈ Ine P ⊓ Gal k, χ g = χ' g) → χ φ = χ' φ →
    ∀ g ∈ loc k P, χ g = χ' g) ∧
  (∀ (l : ℕ) [Fact l.Prime] (F M : Fld) (θ : G → (ZMod l)ˣ) (r : Rep 2 (ZMod l)) (H : Subgroup G), IsQuadraticExtensionFld F M →
    Mon F M θ r → H ≤ Gal M → Cen H r) ∧
  ∀ (l : ℕ) [Fact l.Prime] (F M F' : Fld) (θ : G → ℤ_[l]ˣ), IsQuadraticExtensionFld F M → F ≤ F' → FiniteDimensional ℚ F' →
    (∃ s ∈ Gal F', s ∉ Gal M) → IsQuadraticExtensionFld F' (F' ⊔ M) ∧ (IsCMTypeCharacter F M θ → IsCMTypeCharacter F' (F' ⊔ M) θ ∧ ∀ r r' : Rep 2 (ZMod l),
      Mon F M (fun g => um l (θ g)) r → Iso (Gal F') r' r → Mon F' (F' ⊔ M) (fun g => um l (θ g)) r')
def FrobeniusSqrtAndRootsOfUnity : Prop := (∀ a q : ℤ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N →
    ∃ x : ZMod l, (x ^ 2) ^ 2 - a * x ^ 2 + q = 0) ∧
  (∀ F : Fld, TR F → (∃ c ∈ Gal F, IsComplexConjugation₄ c) ∧ (∀ c, IsComplexConjugation₄ c → c ∈ Gal F) ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ M, IsQuadraticExtensionFld F M →
    (∃ g ∈ Gal (F ⊔ N), g ∉ Gal M) → ∀ z ∈ M, ∀ n : ℕ, n ≠ 0 → z ^ n = 1 → z ^ 2 = 1) ∧
  ∀ (F : Fld) (d : ℕ) (δ : Qb), TR F → 0 < d → (δ ^ 2 = -(d : Qb) → IsQuadraticExtensionFld F (F ⊔ IntermediateField.adjoin ℚ {δ}) ∧
    ∀ c, IsComplexConjugation₄ c → c ∉ Gal (IntermediateField.adjoin ℚ {δ})) ∧
    (δ ^ 2 = (d : Qb) → TR (F ⊔ IntermediateField.adjoin ℚ {δ}))
def V2 : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F E₀ M : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l])
  (B : Finset ℕ), C < l → IsEllipticCurveOver F W → Tate F W e ρ → Full F ρ → ImaginaryQuadratic E₀ → IsQuadraticExtensionFld F M → (∃ s ∈ Gal (F ⊔ E₀), s ∉ Gal M) →
  ∃ (P : Ideal Zb) (φ : G), P.IsMaximal ∧ Off B P ∧ IsFrob F P φ ∧ φ ∈ Gal E₀ ∧ φ ∉ Gal M ∧ (md ρ φ).val.trace = 0
end EllipticTateModule.T
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.NonDihedralAuxiliaryChoice

theorem gal_sup (A B : Fld) : Gal (A ⊔ B) = Gal A ⊓ Gal B := IntermediateField.fixingSubgroup_sup

theorem splitsCompletely_of_le₂ {l : ℕ} {N N' : Fld} (h : N ≤ N') (s : SplC l N') : SplC l N :=
  fun P a b => (s P a b).trans (Gal_anti h)

theorem splitsCompletely_sup {l : ℕ} {N N' : Fld} (s : SplC l N) (s' : SplC l N') : SplC l (N ⊔ N') :=
  fun P a b => by rw [gal_sup]; exact le_inf (s P a b) (s' P a b)

theorem fd_adj (δ : Qb) : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
  IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)

theorem fd_sup {A B : Fld} (a : FiniteDimensional ℚ A) (b : FiniteDimensional ℚ B) :
    FiniteDimensional ℚ (A ⊔ B : Fld) := IntermediateField.finiteDimensional_sup A B

theorem finiteDimensional_finset_sup₂ (S : Finset (Ideal Zb)) (n : Ideal Zb → Fld) (h : ∀ P ∈ S, FiniteDimensional ℚ (n P)) :
    FiniteDimensional ℚ (S.sup n : Fld) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; show FiniteDimensional ℚ (⊥ : Fld); infer_instance
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact fd_sup (h a (by simp)) (ih fun P hP => h P (by simp [hP]))

theorem exP {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  refine ⟨p, hp, ?_⟩
  have : ((p : ℤ)) ∈ P.under ℤ := by rw [e]; exact Ideal.mem_span_singleton_self _
  simpa [Ideal.under, Ideal.mem_comap] using this

theorem prime_eq {P : Ideal Zb} (hP : P.IsMaximal) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a : (p : Zb) ∈ P) (b : (q : Zb) ∈ P) : p = q := by
  by_contra h
  obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 h)
  have e2 := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e2
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (e2 ▸ P.add_mem (P.mul_mem_left _ a) (P.mul_mem_left _ b)))

theorem nat_smul {P : Ideal Zb} (g : G) (n : ℕ) : (n : Zb) ∈ g • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (n : Zb) = (n : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) n
  rw [this]

theorem max_smul {P : Ideal Zb} (g : G) (h : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem isEllipticCurveOver_of_le {k F : Fld} {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver k W) (e : k ≤ F) (f : FiniteDimensional ℚ F) :
    IsEllipticCurveOver F W := ⟨f, e h.a₁, e h.a₂, e h.a₃, e h.a₄, e h.a₆, h.ne⟩

variable {l : ℕ} [Fact l.Prime]

theorem tate_mono {k F : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} (h : Tate k W e ρ) (a : k ≤ F) :
    Tate F W e ρ := ⟨h.1, fun g hg => h.2 g (Gal_anti a hg)⟩

theorem fz_res {A : Type} [Monoid A] {H H' : Subgroup G} {r : G → A} (h : H ≤ H') (z : IsOpenKernelHom H' r) : IsOpenKernelHom H r :=
  ⟨fun a ha b hb => z.1 a (h ha) b (h hb),
    let ⟨N, a, b⟩ := z.2; ⟨N, a, fun g hg => b g ⟨h hg.1, hg.2⟩⟩⟩

theorem modReduction_val (ρ : Rep 2 ℤ_[l]) (g : G) : (md ρ g).val = (ρ g).val.map PadicInt.toZMod := rfl

theorem trace_modReduction (ρ : Rep 2 ℤ_[l]) (g : G) : (md ρ g).val.trace = PadicInt.toZMod (ρ g).val.trace := by
  rw [modReduction_val]; simp [Matrix.trace_fin_two]

theorem det_modReduction (ρ : Rep 2 ℤ_[l]) (g : G) : (md ρ g).val.det = PadicInt.toZMod (ρ g).val.det := by
  rw [modReduction_val]; simp [Matrix.det_fin_two]

theorem um_eq_one_of_dvd_sub_one {u : ℤ_[l]ˣ} (h : (l : ℤ_[l]) ∣ (u : ℤ_[l]) - 1) : um l u = 1 := by
  have : (u : ℤ_[l]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
    rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have e : PadicInt.toZMod (u : ℤ_[l]) - 1 = 0 := by simpa [RingHom.mem_ker] using this
  exact Units.ext (sub_eq_zero.1 e)

theorem isOpenKernelHom_unitsToZMod_comp {M : Fld} {H : Subgroup G} {θ : G → ℤ_[l]ˣ} (c : IsContinuousPadicChar (Gal M) θ) (h : H ≤ Gal M) :
    IsOpenKernelHom H (fun g => um l (θ g)) := by
  refine ⟨fun a ha b hb => by simp only [c.1 a (h ha) b (h hb), map_mul], ?_⟩
  obtain ⟨N, f, b⟩ := c.2 1
  exact ⟨N, f, fun g hg => um_eq_one_of_dvd_sub_one (by simpa using b g ⟨h hg.1, hg.2⟩)⟩

theorem isOpenKernelHom_modReduction_tate (hX : T.TateModuleExistence) {F : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} (o : IsEllipticCurveOver F W)
    (t : Tate F W e ρ) : IsOpenKernelHom (Gal F) (md ρ) := by
  obtain ⟨-, -, -, a, b⟩ := hX F W o
  obtain ⟨h, -, c, -⟩ := (b l).2 e ρ t
  refine ⟨fun x hx y hy => ?_, tf F W (l ^ 1), (a _ (by simpa using (Fact.out : l.Prime).ne_zero)).1, fun g hg => ?_⟩
  · simp only [md, h x hx y hy, map_mul]
  · have := (c 1 g hg.1).1 hg.2
    refine Units.ext (Matrix.ext fun i j => ?_)
    have d : PadicInt.toZMod (((ρ g).val - 1) i j) = 0 := by
      obtain ⟨c, hc⟩ := this i j
      rw [hc, map_mul, pow_one, map_natCast, ZMod.natCast_self, zero_mul]
    have e2 : (ρ g).val i j = ((ρ g).val - 1) i j + (1 : Matrix (Fin 2) (Fin 2) ℤ_[l]) i j := by simp
    rw [modReduction_val, Matrix.map_apply, e2, map_add, d, zero_add]
    simp [Matrix.one_apply]

theorem mem_decomposition_of_mem_inertia_inf_gal {k : Fld} {P : Ideal Zb} {g : G} (h : g ∈ Ine P ⊓ Gal k) : g ∈ loc k P := ⟨Ine_le_Dec P h.1, h.2⟩

theorem iso_symm {A : Type} [CommRing A] {H : Subgroup G} {r r' : Rep 2 A} (h : Iso H r r') : Iso H r' r := by
  obtain ⟨X, e⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [e g hg]; group⟩

theorem iso_trans {A : Type} [CommRing A] {H : Subgroup G} {r r' r'' : Rep 2 A} (h : Iso H r r') (h' : Iso H r' r'') :
    Iso H r r'' := by
  obtain ⟨X, e⟩ := h
  obtain ⟨Y, e'⟩ := h'
  exact ⟨Y * X, fun g hg => by rw [e' g hg, e g hg]; group⟩

end EllipticTateModule.NonDihedralAuxiliaryChoice
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.NonDihedralAuxiliaryChoice
variable {l : ℕ} [Fact l.Prime] {F M : Fld} {θ : G → ℤ_[l]ˣ} {r : Rep 2 (ZMod l)}

theorem frob (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]}
    {P : Ideal Zb} {a : ℤ} {φ : G} (o : IsEllipticCurveOver F W) (t : Tate F W e ρ) (hP : P.IsMaximal) (g : GoodAt F W P a)
    (hl : (l : Zb) ∉ P) (hφ : IsFrob F P φ) :
    Unram F P (md ρ) ∧ (∀ g ∈ Ine P ⊓ Gal F, um l (ez l g) = 1) ∧ (md ρ φ).val.trace = a ∧
    (md ρ φ).val.det = (normOfPlaceUnder F P : ZMod l) ∧ ((um l (ez l φ) : (ZMod l)ˣ) : ZMod l) = (normOfPlaceUnder F P : ZMod l) ∧
    ∀ m : ℤ, 2 * m = a → m ^ 2 = normOfPlaceUnder F P → (md ρ φ).val = (m : ZMod l) • 1 := by
  obtain ⟨u, hφ'⟩ := hT l F W e ρ P a o t hP g hl
  have hd := hD l F W e ρ o t
  obtain ⟨h1, h2, h3⟩ := hφ' φ hφ
  refine ⟨fun g hg => by simp [md, u g hg], fun g hg => ?_, by rw [trace_modReduction, h1]; simp, by rw [det_modReduction, h2]; simp,
    ?_, fun m a b => ?_⟩
  · have : ez l g = 1 := Units.ext (by rw [ez, ← hd g hg.2, u g hg]; simp)
    simp [this]
  · show PadicInt.toZMod (ez l φ : ℤ_[l]) = _
    rw [ez, ← hd φ hφ.1, h2]; simp
  · rw [modReduction_val, h3 m a b]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

theorem mon_diag (q : IsQuadraticExtensionFld F M) (c : IsCMTypeCharacter F M θ) (m : Mon F M (fun g => um l (θ g)) r) :
    ∃ (X : GL (Fin 2) (ZMod l)) (b : G → (ZMod l)ˣ),
    (∀ g ∈ Gal M, (X * r g * X⁻¹).val = !![(um l (θ g) : ZMod l), 0; 0, (b g : ZMod l)] ∧
      um l (θ g) * b g = um l (ez l g)) ∧ ∀ g ∈ Gal F, g ∉ Gal M → (r g).val.trace = 0 := by
  obtain ⟨X, s, hs, hsM, h⟩ := m
  refine ⟨X, fun g => um l (θ (s * g * s⁻¹)), fun g hg => ⟨(h g (Gal_anti q.le hg)).1 hg,
    by rw [← map_mul, c.nrm s hs hsM g hg]⟩, fun g hg hgM => ?_⟩
  have := (h g hg).2 hgM
  rw [← Matrix.trace_units_conj X, ← Units.val_mul, ← Units.val_mul, Matrix.trace_fin_two, this.1, this.2, add_zero]

theorem mon_unram (q : IsQuadraticExtensionFld F M) (c : IsCMTypeCharacter F M θ) (m : Mon F M (fun g => um l (θ g)) r) {P : Ideal Zb}
    (h : ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal M ∧ θ g = 1 ∧ um l (ez l g) = 1) : Unram F P r := by
  obtain ⟨X, b, hb, -⟩ := mon_diag q c m
  intro g hg
  obtain ⟨hM, h1, h2⟩ := h g hg
  have e := (hb g hM).2
  rw [h1, h2, map_one, one_mul] at e
  have h3 := (hb g hM).1
  rw [h1, e, map_one] at h3
  have h4 : X * r g * X⁻¹ = 1 := Units.ext (by rw [h3]; ext i j; fin_cases i <;> fin_cases j <;> rfl)
  calc r g = X⁻¹ * (X * r g * X⁻¹) * X := by group
    _ = 1 := by rw [h4]; group

theorem at_frob (q : IsQuadraticExtensionFld F M) (c : IsCMTypeCharacter F M θ) (m : Mon F M (fun g => um l (θ g)) r) {g : G} (hg : g ∈ Gal M)
    {a : ℤ} {Q : ZMod l} (hq : ((um l (ez l g) : (ZMod l)ˣ) : ZMod l) = Q)
    (hα : (um l (θ g) : ZMod l) ^ 2 - a * um l (θ g) + Q = 0) :
    (r g).val.trace = a ∧ (r g).val.det = Q ∧ ∀ m₀ : ZMod l, 2 * m₀ = a → m₀ ^ 2 = Q → (r g).val = m₀ • 1 := by
  obtain ⟨X, b, hb, -⟩ := mon_diag q c m
  obtain ⟨h1, h2⟩ := hb g hg
  have hαb : (um l (θ g) : ZMod l) * b g = Q := by rw [← hq, ← Units.val_mul, h2]
  have ne : (um l (θ g) : ZMod l) ≠ 0 := Units.ne_zero _
  have tr : (r g).val.trace = um l (θ g) + b g := by
    rw [← Matrix.trace_units_conj X, ← Units.val_mul, ← Units.val_mul, h1, Matrix.trace_fin_two]; simp
  have dt : (r g).val.det = Q := by
    rw [← hαb, ← Matrix.det_units_conj X, ← Units.val_mul, ← Units.val_mul, h1, Matrix.det_fin_two]; simp
  refine ⟨?_, dt, fun m₀ h2m hm => ?_⟩
  · rw [tr]; apply mul_left_cancel₀ ne; linear_combination hα + hαb
  · have e1 : (um l (θ g) : ZMod l) = m₀ := by
      have : ((um l (θ g) : ZMod l) - m₀) ^ 2 = 0 := by linear_combination hα - (um l (θ g) : ZMod l) * h2m + hm
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have e2 : (b g : ZMod l) = m₀ := by
      apply mul_left_cancel₀ ne; rw [hαb, e1, ← hm]; ring
    have h3 : (X * r g * X⁻¹).val = m₀ • 1 := by
      rw [h1, e1, e2]; ext i j; fin_cases i <;> fin_cases j <;> simp
    have : r g = X⁻¹ * (X * r g * X⁻¹) * X := by group
    rw [this, Units.val_mul, Units.val_mul, h3]
    simp

end EllipticTateModule.NonDihedralAuxiliaryChoice
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.NonDihedralAuxiliaryChoice
variable {l : ℕ} [Fact l.Prime] {F M : Fld} {θ : G → ℤ_[l]ˣ} {r : Rep 2 (ZMod l)} {W : WeierstrassCurve Qb}

theorem four_ne (h : 5 < l) : (4 : ZMod l) ≠ 0 := by
  have : ((4 : ℕ) : ZMod l) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro d; have := Nat.le_of_dvd (by norm_num) d; omega
  simpa using this

theorem l0 (hL1 : T.UnramifiedLocalIsomorphism) (hL2 : T.CharactersAgreeInertiaFrobenius) (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (l2 : l ≠ 2) (o : IsEllipticCurveOver F W)
    (q : IsQuadraticExtensionFld F M) (c : IsCMTypeCharacter F M θ) (m : Mon F M (fun g => um l (θ g)) r) (hz : IsOpenKernelHom (Gal F) r) {P : Ideal Zb}
    {φ : G} {a : ℤ} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hPM : loc F P ≤ Gal M) (hφ : IsFrob F P φ)
    (hφl : φ ∈ loc F P) (g : GoodAt F W P a)
    (hdisc : a ^ 2 ≠ 4 * normOfPlaceUnder F P → (a : ZMod l) ^ 2 ≠ 4 * (normOfPlaceUnder F P : ZMod l)) (hin : ∀ g ∈ Ine P ⊓ Gal F, θ g = 1)
    (hα : (um l (θ φ) : ZMod l) ^ 2 - a * um l (θ φ) + normOfPlaceUnder F P = 0) :
    TorIso F (loc F P) W r ∧ Cen (loc F P) r := by
  refine ⟨fun e ρ t => ?_, hL2.2.1 l F M _ r _ q m hPM⟩
  obtain ⟨u, ie, tr, dt, uq, sc⟩ := frob hX hT hD o t hP g hl hφ
  have ur : Unram F P r := mon_unram q c m fun g hg => ⟨hPM (mem_decomposition_of_mem_inertia_inf_gal hg), hin g hg, ie g hg⟩
  obtain ⟨tr', dt', sc'⟩ := at_frob q c m (hPM hφl) uq hα
  refine (hL1 l F P φ (md ρ) r l2 o.fd hP hφ (fz_res inf_le_right (isOpenKernelHom_modReduction_tate hX o t)) (fz_res inf_le_right hz) u ur).1
    (by rw [tr, tr']) (by rw [dt, dt']) ?_
  by_cases h : a ^ 2 = 4 * normOfPlaceUnder F P
  · right
    obtain ⟨m₀, hm₀⟩ : Even a := (Int.even_pow' two_ne_zero).1 ⟨2 * normOfPlaceUnder F P, by rw [h]; ring⟩
    have h2 : 2 * m₀ = a := by omega
    have h3 : m₀ ^ 2 = normOfPlaceUnder F P := by
      have : 4 * m₀ ^ 2 = 4 * normOfPlaceUnder F P := by rw [← h, ← h2]; ring
      linarith
    refine ⟨⟨m₀, sc m₀ h2 h3⟩, ⟨m₀, sc' m₀ ?_ ?_⟩⟩
    · have := congrArg (Int.cast : ℤ → ZMod l) h2; push_cast at this; exact this
    · have := congrArg (Int.cast : ℤ → ZMod l) h3; push_cast at this; exact this
  · left; rw [tr, dt]; exact hdisc h

theorem l2 (hL1 : T.UnramifiedLocalIsomorphism) (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (l5 : 5 < l) (o : IsEllipticCurveOver F W)
    (q : IsQuadraticExtensionFld F M) (c : IsCMTypeCharacter F M θ) (m : Mon F M (fun g => um l (θ g)) r) (hz : IsOpenKernelHom (Gal F) r)
    (hdet : ∀ g ∈ Gal F, (r g).val.det = um l (ez l g)) {P : Ideal Zb}
    {φ : G} {a : ℤ} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hφ : IsFrob F P φ) (hφM : φ ∉ Gal M)
    (g : GoodAt F W P a) (hin : ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal M ∧ θ g = 1) {e₀} {ρ₀ : Rep 2 ℤ_[l]}
    (t₀ : Tate F W e₀ ρ₀) (h0 : (md ρ₀ φ).val.trace = 0) :
    TorIso F (loc F P) W r ∧ Cen (loc F P) r := by
  have key : ∀ e ρ, Tate F W e ρ → Iso (loc F P) r (md ρ) ∧ Cen (loc F P) r := fun e ρ t => by
    obtain ⟨u, ie, tr, dt, uq, -⟩ := frob hX hT hD o t hP g hl hφ
    obtain ⟨-, -, tr0, -⟩ := frob hX hT hD o t₀ hP g hl hφ
    have ur : Unram F P r := mon_unram q c m fun g hg => ⟨(hin g hg).1, (hin g hg).2, ie g hg⟩
    obtain ⟨X, b, -, hb⟩ := mon_diag q c m
    have trr := hb φ hφ.1 hφM
    have a0 : (a : ZMod l) = 0 := by rw [← tr0, h0]
    have dtr : (r φ).val.det = normOfPlaceUnder F P := by rw [hdet φ hφ.1, uq]
    have := hL1 l F P φ r (md ρ) (by omega) o.fd hP hφ (fz_res inf_le_right hz) (fz_res inf_le_right (isOpenKernelHom_modReduction_tate hX o t)) ur u
    refine ⟨this.1 (by rw [trr, tr, a0]) (by rw [dtr, dt]) (Or.inl ?_), this.2 trr⟩
    rw [trr, dtr, ← uq]
    simpa [eq_comm] using mul_ne_zero (four_ne l5) (Units.ne_zero (um l (ez l φ)))
  exact ⟨fun e ρ t => iso_symm (key e ρ t).1, (key e₀ ρ₀ t₀).2⟩

theorem l1 (hL2 : T.CharactersAgreeInertiaFrobenius) (q : IsQuadraticExtensionFld F M) (c : IsCMTypeCharacter F M θ) (m : Mon F M (fun g => um l (θ g)) r)
    (fF : FiniteDimensional ℚ F) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal) (hφ : IsFrob F P φ)
    (hPM : loc F P ≤ Gal M) {χ χ' : G → (ZMod l)ˣ} {r₀ : Rep 2 (ZMod l)} (z : IsOpenKernelHom (Dec P) χ) (z' : IsOpenKernelHom (Dec P) χ')
    (hp : ∀ g ∈ Dec P, χ g * χ' g = um l (ez l g)) (h1 : ∀ g ∈ Ine P, χ' g = 1)
    (hr : ∀ g, (r₀ g).val = !![(χ g : ZMod l), 0; 0, χ' g]) (ti : TorIso F (Dec P) E₁ r₀)
    (hθ : ((∀ g ∈ Ine P ⊓ Gal M, θ g = ez l g) ∧ um l (θ φ) = χ φ) ∨
      ((∀ g ∈ Ine P ⊓ Gal M, θ g = 1) ∧ um l (θ φ) = χ' φ)) : TorIso F (loc F P) E₁ r := by
  obtain ⟨X, b, hb, -⟩ := mon_diag q c m
  have key : Iso (loc F P) r r₀ := by
    rcases hθ with ⟨hi, hf⟩ | ⟨hi, hf⟩
    · have eq := hL2.1 _ F P φ _ χ fF hP hφ (isOpenKernelHom_unitsToZMod_comp c.cz hPM) (fz_res inf_le_left z) (fun g hg => by
        rw [hi g ⟨hg.1, hPM (mem_decomposition_of_mem_inertia_inf_gal hg)⟩, ← hp g (Ine_le_Dec P hg.1), h1 g hg.1, mul_one]) hf
      refine ⟨X, fun g hg => Units.ext ?_⟩
      have hbg : b g = χ' g := mul_left_cancel (a := χ g) (by rw [hp g hg.1, ← (hb g (hPM hg)).2, eq g hg])
      rw [hr, (hb g (hPM hg)).1, eq g hg, hbg]
    · have eq := hL2.1 _ F P φ _ χ' fF hP hφ (isOpenKernelHom_unitsToZMod_comp c.cz hPM) (fz_res inf_le_left z') (fun g hg => by
        rw [hi g ⟨hg.1, hPM (mem_decomposition_of_mem_inertia_inf_gal hg)⟩, h1 g hg.1, map_one]) hf
      obtain ⟨w, hw, hw'⟩ : ∃ w : GL (Fin 2) (ZMod l), w.val = !![0, 1; 1, 0] ∧ (w⁻¹).val = !![0, 1; 1, 0] :=
        ⟨⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
          by simp [Matrix.one_fin_two]⟩, rfl, rfl⟩
      refine ⟨w * X, fun g hg => Units.ext ?_⟩
      have hbg : b g = χ g := mul_left_cancel (a := χ' g)
        (by rw [mul_comm (χ' g) (χ g), hp g hg.1, ← (hb g (hPM hg)).2, eq g hg])
      have e : w * X * r g * (w * X)⁻¹ = w * (X * r g * X⁻¹) * w⁻¹ := by group
      rw [e, Units.val_mul, Units.val_mul, (hb g (hPM hg)).1, eq g hg, hbg, hr, hw, hw']
      simp
  intro e ρ t
  obtain ⟨Y, hY⟩ := ti e ρ t
  exact iso_trans ⟨Y, fun g hg => hY g hg.1⟩ (iso_symm key)

end EllipticTateModule.NonDihedralAuxiliaryChoice
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.NonDihedralAuxiliaryChoice

theorem tr_bot : TR (⊥ : Fld) :=
  ⟨inferInstance, IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv⟩

structure ImaginaryQuadraticFieldPair (F E₀ M₀ : Fld) (d r b : ℕ) (δ' : Qb) (B₀ : Finset ℕ) : Prop where
  rb : b < r
  dp : d.Prime
  d7 : d % 8 = 7
  im : ∃ δ : Qb, δ ^ 2 = -(d : Qb) ∧ E₀ = IntermediateField.adjoin ℚ {δ}
  rp : r.Prime
  r3 : 3 < r
  r4 : r % 4 = 3
  rδ : δ' ^ 2 = -(r : Qb)
  eM : M₀ = IntermediateField.adjoin ℚ {δ'}
  spE : ∀ p ∈ B₀, p.Prime → SplC p E₀
  spM : ∀ p ∈ B₀, p.Prime → SplC p M₀
  inE : ∀ P : Ideal Zb, P.IsMaximal → (d : Zb) ∉ P → Ine P ≤ Gal E₀
  inM : ∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∉ P → Ine P ≤ Gal M₀
  s : ∃ g ∈ Gal (F ⊔ E₀), g ∉ Gal (F ⊔ M₀)
  qd : IsQuadraticExtensionFld F (F ⊔ M₀)
  qb : IsQuadraticExtensionFld ⊥ M₀
  cx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M₀
  roots : ∀ z ∈ F ⊔ M₀, ∀ n : ℕ, n ≠ 0 → z ^ n = 1 → z ^ 2 = 1
  fE : FiniteDimensional ℚ E₀
  fM : FiniteDimensional ℚ M₀

theorem fields (hS : T.SplitPrimesBoundedPPart) (hR : T.FrobeniusSqrtAndRootsOfUnity) {F : Fld} (h : TR F) (B₀ : Finset ℕ) (b : ℕ) :
    ∃ (E₀ M₀ : Fld) (d r : ℕ) (δ' : Qb), ImaginaryQuadraticFieldPair F E₀ M₀ d r b δ' B₀ := by
  have key : ∀ (N : Fld) (b : ℕ), FiniteDimensional ℚ N → ∃ (d : ℕ) (δ : Qb), d.Prime ∧ b < d ∧ d % 8 = 7 ∧
      δ ^ 2 = -(d : Qb) ∧ (∀ p ∈ B₀, p.Prime → SplC p (IntermediateField.adjoin ℚ {δ})) ∧
      (∃ g ∈ Gal N, g ∉ Gal (IntermediateField.adjoin ℚ {δ})) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (d : Zb) ∉ P → Ine P ≤ Gal (IntermediateField.adjoin ℚ {δ}) := by
    intro N b fN
    obtain ⟨d, δ, hd, hb, h8, h2, sp, ex, ine⟩ := hS.2 N B₀ b (-1) fN
    refine ⟨d, δ, hd, hb, ?_, ?_, sp, ex, ine⟩
    · simp at h8; omega
    · rw [h2]; simp
  obtain ⟨-, h2, h3⟩ := hR
  obtain ⟨-, -, NR, fNR, hNR⟩ := h2 F h
  obtain ⟨d, δ, dp, -, d7, dδ, spE, -, inE⟩ := key F 0 h.1
  have fE := fd_adj δ
  obtain ⟨r, δ', rp, r3, r7, rδ, spM, ⟨g, hg, hgM⟩, inM⟩ := key (F ⊔ IntermediateField.adjoin ℚ {δ} ⊔ NR) (b + 3) (fd_sup (fd_sup h.1 fE) fNR)
  have q := (h3 F r δ' h (by omega)).1 rδ
  have qb := (h3 ⊥ r δ' tr_bot (by omega)).1 rδ
  rw [gal_sup, gal_sup] at hg
  have nM : g ∉ Gal (F ⊔ IntermediateField.adjoin ℚ {δ'}) := fun x => hgM (Gal_anti le_sup_right x)
  refine ⟨_, _, d, r, δ', ⟨by omega, dp, d7, ⟨δ, dδ, rfl⟩, rp, by omega, by omega, rδ, rfl, spE, spM, inE, inM,
    ⟨g, by rw [gal_sup]; exact hg.1, nM⟩, q.1, by simpa using qb.1, qb.2, hNR _ q.1 ⟨g, by rw [gal_sup]; exact ⟨hg.1.1, hg.2⟩, nM⟩,
    fE, fd_adj δ'⟩⟩

variable {l : ℕ} [Fact l.Prime] {F M : Fld}

theorem exists_character_unramified_isSquare_locally (hP : T.ImaginaryQuadraticCMCharExists) {F E₀ M₀ : Fld} {d r b : ℕ} {δ' : Qb} {B₀ : Finset ℕ} (f : ImaginaryQuadraticFieldPair F E₀ M₀ d r b δ' B₀) (B : Finset ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (l : ℕ) [Fact l.Prime], SplC l N → l ≠ r → l ≠ 2 → l ∉ B →
    ∃ ψ : G → ℤ_[l]ˣ, IsCMTypeCharacter ⊥ M₀ ψ ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r : Zb) ∉ P →
        (∀ g ∈ Ine P ⊓ Gal M₀, ψ g = 1) ∧ (¬ Off B P → ∀ g ∈ AutomorphyLiftingStatement.loc M₀ P, IsSquare (ψ g)) := by
  rw [f.eM]; exact hP r δ' B f.rp f.r3 f.r4 f.rδ

def Tw (F M : Fld) (ψ : G → ℤ_[l]ˣ) (B : Finset ℕ) (θ : G → ℤ_[l]ˣ) (r : Rep 2 (ZMod l)) : Prop :=
  IsCMTypeCharacter F M θ ∧ (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → ∀ g ∈ Ine P ⊓ Gal M, θ g = ψ g) ∧ IsOpenKernelHom (Gal F) r ∧
    (∀ g ∈ Gal F, (r g).val.det = um l (ez l g)) ∧ Mon F M (fun g => um l (θ g)) r

def Cl (l₀ : ℕ) (F : Fld) (W A : WeierstrassCurve Qb) (r : Rep 2 (ZMod l)) (P : Ideal Zb) : Prop :=
  P.IsMaximal ∧ IsEllipticCurveOver F A ∧ (∃ a, GoodAt F A P a) ∧ (A = W ∨ loc F P ≤ Gal (tf F W l₀) ⊓ Gal (tf F A l₀)) ∧
    TorIso F (loc F P) A r ∧ Cen (loc F P) r

theorem c0 (hL1 : T.UnramifiedLocalIsomorphism) (hL2 : T.CharactersAgreeInertiaFrobenius) (hX : T.TateModuleExistence) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hI : T.AbelianInertiaImages) (l2 : l ≠ 2)
    {W : WeierstrassCurve Qb} (o : IsEllipticCurveOver F W) (q : IsQuadraticExtensionFld F M) {ψ : G → ℤ_[l]ˣ} {B : Finset ℕ} (l₀ : ℕ) {P : Ideal Zb} {a : ℤ}
    (hP : P.IsMaximal) (hB : ¬ Off B P) (hl : (l : Zb) ∉ P) (hPM : loc F P ≤ Gal M) (g : GoodAt F W P a)
    (hx : ∃ x : ZMod l, (x ^ 2) ^ 2 - a * x ^ 2 + normOfPlaceUnder F P = 0)
    (hdisc : a ^ 2 ≠ 4 * normOfPlaceUnder F P → (a : ZMod l) ^ 2 ≠ 4 * (normOfPlaceUnder F P : ZMod l))
    (hin : ∀ g ∈ Ine P ⊓ Gal F, ψ g = 1) (hsq : ∀ g ∈ loc F P, IsSquare (ψ g)) :
    ∃ (φ : G) (α : (ZMod l)ˣ), IsFrob F P φ ∧ IsSquare (α / um l (ψ φ)) ∧
      ∀ θ r, Tw F M ψ B θ r → um l (θ φ) = α → Cl l₀ F W W r P := by
  obtain ⟨φ, hφ⟩ := hI.2.2.1 F P o.fd hP
  have hφl := (hI.2.2.2 F F P φ o.fd o.fd hP hφ).1
  obtain ⟨-, -, -, -, hb⟩ := hX F W o
  obtain ⟨e, ρ, t⟩ := (hb l).1
  obtain ⟨-, -, -, -, uq, -⟩ := frob hX hT hD o t hP g hl hφ
  obtain ⟨x, hx⟩ := hx
  have x0 : x ≠ 0 := fun h => Units.ne_zero (um l (ez l φ)) (by rw [uq]; simpa [h] using hx)
  obtain ⟨y, hy⟩ := hsq φ hφl
  refine ⟨φ, Units.mk0 x x0 ^ 2, hφ, ⟨Units.mk0 x x0 / um l y, ?_⟩, fun θ r t e => ?_⟩
  · rw [hy, map_mul, div_mul_div_comm, pow_two]
  · obtain ⟨c, hψ, hz, -, m⟩ := t
    refine ⟨hP, o, ⟨a, g⟩, Or.inl rfl, l0 hL1 hL2 hX hT hD l2 o q c m hz hP hl hPM hφ hφl g hdisc ?_ ?_⟩
    · intro g hg; rw [hψ P hP hB g ⟨hg.1, hPM (mem_decomposition_of_mem_inertia_inf_gal hg)⟩, hin g hg]
    · rw [e]; simpa using hx

theorem c1 (hL2 : T.CharactersAgreeInertiaFrobenius) (hI : T.AbelianInertiaImages) {W : WeierstrassCurve Qb} (fF : FiniteDimensional ℚ F) (q : IsQuadraticExtensionFld F M) {ψ : G → ℤ_[l]ˣ}
    {B : Finset ℕ} (l₀ : ℕ) {P : Ideal Zb} (hP : P.IsMaximal) (hB : ¬ Off B P) (hPM : loc F P ≤ Gal M)
    (oE : IsEllipticCurveOver F E₁) (gE : ∃ a, GoodAt F E₁ P a) (hs : loc F P ≤ Gal (tf F W l₀) ⊓ Gal (tf F E₁ l₀))
    (ell : (∀ g ∈ Ine P, ψ g = ez l g) ∨ ∀ g ∈ Ine P, ψ g = 1)
    {χ χ' : G → (ZMod l)ˣ} {r₀ : Rep 2 (ZMod l)} (z : IsOpenKernelHom (Dec P) χ) (z' : IsOpenKernelHom (Dec P) χ')
    (hp : ∀ g ∈ Dec P, χ g * χ' g = um l (ez l g)) (h1 : ∀ g ∈ Ine P, χ' g = 1)
    (hr : ∀ g, (r₀ g).val = !![(χ g : ZMod l), 0; 0, χ' g]) (ti : TorIso F (Dec P) E₁ r₀) :
    ∃ (φ : G) (α : (ZMod l)ˣ), IsFrob F P φ ∧
      ∀ θ r, Tw F M ψ B θ r → um l (θ φ) = α → Cl l₀ F W E₁ r P := by
  obtain ⟨φ, hφ⟩ := hI.2.2.1 F P fF hP
  have fin : ∀ θ r, Tw F M ψ B θ r → (((∀ g ∈ Ine P ⊓ Gal M, θ g = ez l g) ∧ um l (θ φ) = χ φ) ∨
      ((∀ g ∈ Ine P ⊓ Gal M, θ g = 1) ∧ um l (θ φ) = χ' φ)) → Cl l₀ F W E₁ r P := fun θ r t h => by
    obtain ⟨c, -, -, -, m⟩ := t
    exact ⟨hP, oE, gE, Or.inr hs, l1 hL2 q c m fF hP hφ hPM z z' hp h1 hr ti h, hL2.2.1 l F M _ r _ q m hPM⟩
  rcases ell with h | h
  · exact ⟨φ, χ φ, hφ, fun θ r t e => fin θ r t (Or.inl ⟨fun g hg => by rw [t.2.1 P hP hB g hg, h g hg.1], e⟩)⟩
  · exact ⟨φ, χ' φ, hφ, fun θ r t e => fin θ r t (Or.inr ⟨fun g hg => by rw [t.2.1 P hP hB g hg, h g hg.1], e⟩)⟩

theorem tw (hTh : T.TwistToPrescribedValues) {ψ : G → ℤ_[l]ˣ} {B : Finset ℕ} {S : Finset (Ideal Zb)} {Q : Rep 2 (ZMod l) → Ideal Zb → Prop}
    (hF : TR F) (q : IsQuadraticExtensionFld F M) (cx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M) (rt : ∀ z ∈ M, z ^ (l - 1) = 1 → z ^ 2 = 1)
    (sp : SplC l M) (lB : l ∈ B) (c : IsCMTypeCharacter F M ψ)
    (h : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off B P ∧ loc F P ≤ Gal M ∧ (∀ P' ∈ S, Same F P P' → P = P') ∧
      ∃ (φ : G) (α : (ZMod l)ˣ), IsFrob F P φ ∧ (IsSquare (α / um l (ψ φ)) ∨ (l : Zb) ∈ P) ∧
        ∀ θ r, Tw F M ψ B θ r → um l (θ φ) = α → Q r P) :
    ∃ θ r, Tw F M ψ B θ r ∧ ∀ P ∈ S, Q r P := by
  have h' : ∀ P, ∃ (φ : G) (α : (ZMod l)ˣ), P ∈ S → IsFrob F P φ ∧ (IsSquare (α / um l (ψ φ)) ∨ (l : Zb) ∈ P) ∧
      ∀ θ r, Tw F M ψ B θ r → um l (θ φ) = α → Q r P := fun P => by
    by_cases hP : P ∈ S
    · obtain ⟨φ, α, a⟩ := (h P hP).2.2.2.2; exact ⟨φ, α, fun _ => a⟩
    · exact ⟨1, 1, fun x => absurd x hP⟩
  choose φ α hφ using h'
  obtain ⟨θ, r, a, b, d, e, f, g⟩ := hTh l F M ψ S φ α B hF q cx rt sp lB c fun P hP =>
    ⟨(h P hP).1, (h P hP).2.1, (h P hP).2.2.1, (hφ P hP).1, (hφ P hP).2.1, (h P hP).2.2.2.1⟩
  exact ⟨θ, r, ⟨a, b, e, f, g⟩, fun P hP => (hφ P hP).2.2 θ r ⟨a, b, e, f, g⟩ (d P hP)⟩

end EllipticTateModule.NonDihedralAuxiliaryChoice
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.NonDihedralAuxiliaryChoice

theorem disc {l : ℕ} [Fact l.Prime] {a : ℤ} {q : ℕ} (b : (a ^ 2 - 4 * q).natAbs < l) :
    a ^ 2 ≠ 4 * q → (a : ZMod l) ^ 2 ≠ 4 * (q : ZMod l) := fun h e => by
  have z : ((a ^ 2 - 4 * q : ℤ) : ZMod l) = 0 := by push_cast; rw [e]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at z
  have := Int.eq_zero_of_abs_lt_dvd z (by rw [Int.abs_eq_natAbs]; exact_mod_cast b)
  exact h (by linarith)

theorem pre (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hL2 : T.CharactersAgreeInertiaFrobenius) {C : ℕ} {k F F' E₀ M₀ : Fld}
    {W A' : WeierstrassCurve Qb} {Z : Finset (Ideal Zb)} {l l' : ℕ} [Fact l.Prime] [Fact l'.Prime] {e}
    {ρ : Rep 2 ℤ_[l]} {θ : G → ℤ_[l']ˣ} {r : Rep 2 (ZMod l')} {Y : Finset (Ideal Zb)} {P₂ : Ideal Zb} {φ₂ : G}
    (Cl : C < l) (Cl' : C < l') (ne : l ≠ l') (hk : k ≤ F) (ok : IsEllipticCurveOver k W) (hF : TR F) (t : Tate k W e ρ)
    (real : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ F ∧ x ^ 2 = m)
    (im : ∃ (d : ℕ) (δ : Qb), d % 8 = 7 ∧ δ ^ 2 = -(d : Qb) ∧ E₀ = IntermediateField.adjoin ℚ {δ})
    (fE : FiniteDimensional ℚ E₀)
    (q : IsQuadraticExtensionFld F (F ⊔ M₀)) (cx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal (F ⊔ M₀)) (c : IsCMTypeCharacter F (F ⊔ M₀) θ)
    (m : Mon F (F ⊔ M₀) (fun g => um l' (θ g)) r)
    (hFF : F ≤ F') (hF' : TR F') (oA : IsEllipticCurveOver F' A')
    (hY : ∀ P ∈ Y, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∃ a, GoodAt F' A' (g • P) a)
    (i1 : TorIso F' (Gal F') A' (md ρ)) (i2 : TorIso F' (Gal F') A' r)
    (gd : ∀ P ∈ Y, P.IsMaximal ∧ ∃ a, GoodAt F W P a)
    (ie : ∀ P ∈ Y, ∀ g ∈ Gal F, Ine (g • P) ≤ Gal E₀)
    (fin : ∃ B : Finset ℕ, ∀ P ∈ Y, ¬ Off B P)
    (cl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q)
    (cl' : ∀ P : Ideal Zb, P.IsMaximal → (l' : Zb) ∈ P → ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q)
    (sF : SplC l F) (sE : SplC l E₀) (sF' : SplC l' F) (sE' : SplC l' E₀) (sM' : SplC l' M₀)
    (h₂ : P₂ ∈ Y) (hφ₂ : φ₂ ∈ loc F P₂) (hE₂ : φ₂ ∈ Gal E₀) (nM : φ₂ ∉ Gal (F ⊔ M₀))
    (big : ∀ L, F ≤ L → FiniteDimensional ℚ L → SplC l L → HasBigImageWithConjugation L ρ)
    (hZ : ∀ P ∈ Z, (l : Zb) ∉ P ∧ (∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q) ∧ ∀ g ∈ Gal F, Dec (g • P) ≤ Gal E₀) :
    ∃ (l l' : ℕ) (_ : Fact l.Prime) (_ : Fact l'.Prime) (F' E₀ M : Fld) (A : WeierstrassCurve Qb) (e : ℕ → Fin 2 → Pt W)
    (ρ : Rep 2 ℤ_[l]) (ρ' : Rep 2 ℤ_[l']) (θ : G → ℤ_[l']ˣ) (S : Set (Ideal Zb)), C < l ∧ C < l' ∧
    Tate k W e ρ ∧ Pre F' E₀ M W A ρ ρ' θ S ∧ T.Fits l F F' E₀ Z S := by
  have fF := hF.1
  have fF' := hF'.1
  have oF' := isEllipticCurveOver_of_le ok (hk.trans hFF) fF'
  have oF := isEllipticCurveOver_of_le ok hk fF
  obtain ⟨-, -, -, -, hb⟩ := hX F' A' oA
  obtain ⟨e', ρ', t'⟩ := (hb l').1
  have hφ' : φ₂ ∈ Gal F' := (hY P₂ h₂ 1 (one_mem _)).1 (by rw [one_smul]; exact hφ₂)
  obtain ⟨q', h⟩ := hL2.2.2 l' F (F ⊔ M₀) F' θ q hFF fF' ⟨φ₂, hφ', nM⟩
  obtain ⟨c', hm⟩ := h c
  have mon := hm r (md ρ') m (i2 e' ρ' t')
  have splF : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal F' := fun P hP hl => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cl P hP hl
    exact fun x hx => (hY Q hQ g hg).1 ⟨hx, sF _ hP hl hx⟩
  have splF' : SplC l' F' := fun P hP hl => by
    obtain ⟨Q, hQ, g, hg, rfl⟩ := cl' P hP hl
    exact fun x hx => (hY Q hQ g hg).1 ⟨hx, sF' _ hP hl hx⟩
  refine ⟨l, l', inferInstance, inferInstance, F', E₀, F' ⊔ (F ⊔ M₀), A', e, ρ, ρ', θ,
    {P | ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q}, Cl, Cl', t, ?_, hFF, fun P hP => ⟨(hZ P hP).1, fun g hg => ?_⟩⟩
  · refine ⟨hF', ?_, im, ne, ⟨oF', oA⟩, ⟨⟨e, tate_mono t (hk.trans hFF)⟩, ⟨e', t'⟩⟩, i1, q',
      fun c hc h => cx c hc (Gal_anti le_sup_right h), c', mon, ⟨splitsCompletely_sup splF sE, splitsCompletely_sup (splitsCompletely_sup splF' sE')
      (splitsCompletely_sup splF' (splitsCompletely_sup sF' sM'))⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨m, x, a, b, c⟩ := real; exact ⟨m, x, a, hFF b, c⟩
    · intro P hP h
      have hS : ∃ Q ∈ Y, ∃ g ∈ Gal F, P = g • Q := by
        rcases h with h | h | h
        · exact h
        · exact cl P hP h
        · exact cl' P hP h
      obtain ⟨Q, hQ, g, hg, rfl⟩ := hS
      obtain ⟨a, ga⟩ := (gd Q hQ).2
      obtain ⟨-, hbd⟩ := hB F W oF
      have g2 := (hbd Q a (gd Q hQ).1 ga).2.1 g hg
      exact ⟨((hbd _ a hP g2).2.2.2 F' hFF fF').1, (hY Q hQ g hg).2⟩
    · rintro P ⟨Q, hQ, g, hg, rfl⟩
      exact ⟨max_smul g (gd Q hQ).1, inf_le_left.trans (ie Q hQ g hg)⟩
    · obtain ⟨B, hB'⟩ := fin
      refine ⟨B, ?_⟩
      rintro P ⟨Q, hQ, g, hg, rfl⟩ ho
      exact hB' Q hQ fun p a b c => ho p a b ((nat_smul g p).2 c)
    · rintro P ⟨Q, hQ, h, hh, rfl⟩ g hg
      exact ⟨Q, hQ, g * h, mul_mem (Gal_anti hFF hg) hh, (mul_smul _ _ _).symm⟩
    · exact ⟨P₂, ⟨P₂, h₂, 1, one_mem _, (one_smul _ _).symm⟩, φ₂, ⟨⟨hφ₂.1, hφ'⟩, hE₂⟩,
        fun x => nM (Gal_anti le_sup_right x)⟩
    · exact fun K hK fK sp _ => big (K ⊔ E₀) (hFF.trans (hK.trans le_sup_left)) (fd_sup fK fE) sp
  · obtain ⟨-, ⟨Q, hQ, h, hh, e⟩, -⟩ := hZ P hP
    have e2 : g • P = (g * h) • Q := by rw [e, mul_smul]
    exact ⟨(hZ P hP).2.2 g hg, by rw [e2]; exact (hY Q hQ _ (mul_mem hg hh)).1, Q, hQ, _, mul_mem hg hh, e2⟩

end EllipticTateModule.NonDihedralAuxiliaryChoice
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule.NonDihedralAuxiliaryChoice
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule

theorem auxiliaryChoices_nondihedral (hY : T.TwistedModularCurvePoint) (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hT : T.TateModuleGoodReduction) (hD : T.TateDeterminantCyclotomic) (hBig : T.EllipticBigImage₃) (hF : T.FullImagePersists)
    (hS : T.SplitPrimesBoundedPPart) (hI : T.AbelianInertiaImages) (hP : T.ImaginaryQuadraticCMCharExists) (hTh : T.TwistToPrescribedValues) (hE : T.E1S) (h1 : T.UnramifiedLocalIsomorphism) (h2 : T.CharactersAgreeInertiaFrobenius) (hR : T.FrobeniusSqrtAndRootsOfUnity)
    (hV : T.V2) : T.AuxiliaryChoicesOverSubfield False := by
  intro C k F W Z hTR ok hk real hDih hZ
  have fF := hTR.1
  have oF := isEllipticCurveOver_of_le ok hk fF
  have nD : ¬ IsDihedralCurve F W := fun h => hDih.1 h
  obtain ⟨CG, hBF⟩ := hF
  obtain ⟨CV, hV⟩ := hV
  obtain ⟨oE0, gE0, CE, NE, fNE, hE1⟩ := hE
  obtain ⟨B₀, hB₀⟩ : ∃ B₀ : Finset ℕ, ∀ P ∈ Z, ∃ p ∈ B₀, p.Prime ∧ (p : Zb) ∈ P := by
    have hz : ∀ P ∈ Z, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := fun P h => exP (hZ P h).1
    choose! pz hpz using hz
    exact ⟨Z.image pz, fun P h => ⟨pz P, Finset.mem_image_of_mem _ h, hpz P h⟩⟩
  have hsup : ∀ p ∈ B₀, p ≤ B₀.sup id := fun p h => Finset.le_sup (f := id) h
  obtain ⟨E₀, M₀, d, r, δ', f⟩ := fields hS hR hTR B₀ (B₀.sup id)
  have fE := f.fE
  have fM := f.fM
  have rb := f.rb
  have fN₁ : FiniteDimensional ℚ (F ⊔ E₀ ⊔ M₀ : Fld) := NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup fF fE) fM
  obtain ⟨l, il, bl, sl, gl, fl⟩ := hBig F (F ⊔ E₀ ⊔ M₀) W (C + CG + CV + CE + r + 5) hTR oF nD fN₁
  have slF : SplC l F := splitsCompletely_of_le₂ (le_sup_left.trans le_sup_left) sl
  have slE : SplC l E₀ := splitsCompletely_of_le₂ (le_sup_right.trans le_sup_left) sl
  have slM : SplC l M₀ := splitsCompletely_of_le₂ le_sup_right sl
  obtain ⟨-, -, -, -, hbk⟩ := hX k W ok
  obtain ⟨e, ρ, t⟩ := (hbk l).1
  have tF := tate_mono t hk
  have hB₁ : ∀ p ∈ insert l B₀, p.Prime → p ≤ l ∧ p ≠ r ∧ SplC p E₀ ∧ SplC p M₀ := by
    intro p hp pp
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; exact ⟨le_rfl, by omega, slE, slM⟩
    · have := hsup p h
      exact ⟨by omega, by omega, f.spE p h pp, f.spM p h pp⟩
  obtain ⟨S₀, s1, s2, s3⟩ := AutomorphyLiftingStatement.reps fF (fun P => P ∈ Z ∨ (P.IsMaximal ∧ (l : Zb) ∈ P)) (insert l B₀) (by
    rintro P (h | ⟨m, h⟩)
    · obtain ⟨p, a, b, c⟩ := hB₀ P h
      exact ⟨(hZ P h).1, fun o => o p (by simp [a]) b c⟩
    · exact ⟨m, fun o => o l (by simp) Fact.out h⟩)
  have hs0 : ∀ P ∈ S₀, P.IsMaximal ∧ (∃ a, GoodAt F W P a) ∧ ∃ p ∈ insert l B₀, p.Prime ∧ (p : Zb) ∈ P := by
    intro P hP
    rcases s1 P hP with h | ⟨m, h⟩
    · obtain ⟨p, a, b, c⟩ := hB₀ P h
      exact ⟨(hZ P h).1, (hZ P h).2, p, by simp [a], b, c⟩
    · obtain ⟨a, ga, -⟩ := gl P m h
      exact ⟨m, ⟨a, ga⟩, l, by simp, Fact.out, h⟩
  have ga' : ∀ P, ∃ a, P ∈ S₀ → GoodAt F W P a := fun P => by
    by_cases h : P ∈ S₀
    · obtain ⟨a, ga⟩ := (hs0 P h).2.1; exact ⟨a, fun _ => ga⟩
    · exact ⟨0, fun x => absurd x h⟩
  choose a ha using ga'
  choose Nq fNq hNq using fun P => hR.1 (a P) (normOfPlaceUnder F P)
  obtain ⟨Nψ, fNψ, hψ⟩ := exists_character_unramified_isSquare_locally hP f (insert l B₀)
  have oE := isEllipticCurveOver_of_le oE0 bot_le fF
  obtain ⟨-, -, -, ht1, hbF⟩ := hX F W oF
  obtain ⟨-, -, -, ht2, -⟩ := hX F E₁ oE
  have l0 : l ≠ 0 := by omega
  have fN₂ : FiniteDimensional ℚ (Nψ ⊔ S₀.sup Nq ⊔ tf F W l ⊔ tf F E₁ l ⊔ NE ⊔ (F ⊔ E₀ ⊔ M₀) : Fld) :=
    NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup (NonDihedralAuxiliaryChoice.fd_sup fNψ (finiteDimensional_finset_sup₂ _ _ fun P _ => fNq P)) (ht1 l l0).1) (ht2 l l0).1) fNE) fN₁
  obtain ⟨b₂, hb₂⟩ : ∃ b₂, ∀ P ∈ S₀, (a P ^ 2 - 4 * (normOfPlaceUnder F P : ℤ)).natAbs ≤ b₂ :=
    ⟨_, fun P h => Finset.le_sup (f := fun P => (a P ^ 2 - 4 * (normOfPlaceUnder F P : ℤ)).natAbs) h⟩
  obtain ⟨l', il', bl', sl', gl', fl'⟩ := hBig F _ W (l + C + CG + CV + CE + b₂) hTR oF nD fN₂
  have sψ : SplC l' Nψ := splitsCompletely_of_le₂ (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_left)))) sl'
  have sQ : SplC l' (S₀.sup Nq) := splitsCompletely_of_le₂ (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right)))) sl'
  have sW : SplC l' (tf F W l) := splitsCompletely_of_le₂ (le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))) sl'
  have sE1 : SplC l' (tf F E₁ l) := splitsCompletely_of_le₂ (le_sup_of_le_left (le_sup_of_le_left le_sup_right)) sl'
  have sNE : SplC l' NE := splitsCompletely_of_le₂ (le_sup_of_le_left le_sup_right) sl'
  have sF' : SplC l' F := splitsCompletely_of_le₂ (le_sup_of_le_right (le_sup_of_le_left le_sup_left)) sl'
  have sE' : SplC l' E₀ := splitsCompletely_of_le₂ (le_sup_of_le_right (le_sup_of_le_left le_sup_right)) sl'
  have sM' : SplC l' M₀ := splitsCompletely_of_le₂ (le_sup_of_le_right le_sup_right) sl'
  obtain ⟨e', ρ', t'⟩ := (hbF l').1
  have full' := fl' e' ρ' t'
  obtain ⟨BW, hBW⟩ := (hB F W oF).1
  obtain ⟨δ, e1, e2⟩ := f.im
  have imaginaryQuadratic₂ : ImaginaryQuadratic E₀ := ⟨d, δ, f.dp.pos, e1, e2⟩
  obtain ⟨P₂, φ₂, m₂, off₂, fr₂, φE, φM, tr₂⟩ := hV l' F E₀ (F ⊔ M₀) W e' ρ'
    (insert l' (insert 2 (insert r (insert d BW)))) (by omega) oF t' full' imaginaryQuadratic₂ f.qd f.s
  obtain ⟨p₂, pp₂, pm₂⟩ := exP m₂
  obtain ⟨a₂, g₂⟩ := hBW P₂ m₂ (fun p hp pp => off₂ p (by simp [hp]) pp)
  have hl'₂ : (l' : Zb) ∉ P₂ := off₂ l' (by simp) Fact.out
  have hr₂ : (r : Zb) ∉ P₂ := off₂ r (by simp) f.rp
  have hd₂ : (d : Zb) ∉ P₂ := off₂ d (by simp) f.dp
  obtain ⟨S₁, u1, u2, u3⟩ := AutomorphyLiftingStatement.reps fF (fun P => P.IsMaximal ∧ (l' : Zb) ∈ P) {l'}
    (fun P h => ⟨h.1, fun o => o l' (by simp) Fact.out h.2⟩)
  obtain ⟨ψ, cψ, hψ2⟩ := hψ l' sψ (by omega) (by omega) (fun h => by
    have := (hB₁ l' h Fact.out).1; omega)
  obtain ⟨g₀, hg₀, hg₀M⟩ := f.s
  have hg0F : g₀ ∈ Gal F := Gal_anti le_sup_left hg₀
  have cM := ((h2.2.2 l' ⊥ M₀ F ψ f.qb bot_le fF
    ⟨g₀, hg0F, fun x => hg₀M (by rw [gal_sup]; exact ⟨hg0F, x⟩)⟩).2 cψ).1
  have n0 : ∀ P ∈ S₀, (l' : Zb) ∉ P ∧ (r : Zb) ∉ P ∧ Dec P ≤ Gal E₀ ∧ Dec P ≤ Gal M₀ ∧ ¬ Off (insert l B₀) P := by
    intro P hP
    obtain ⟨m, -, p, hp, pp, pm⟩ := hs0 P hP
    obtain ⟨a1, a2, a3, a4⟩ := hB₁ p hp pp
    exact ⟨fun h => by have := prime_eq m pp Fact.out pm h; omega, fun h => a2 (prime_eq m pp f.rp pm h),
      a3 P m pm, a4 P m pm, fun o => o p hp pp pm⟩
  obtain ⟨B, hBd⟩ : ∃ B, B = insert l' (insert p₂ (insert l B₀)) := ⟨_, rfl⟩
  have offm : ∀ P, ¬ Off (insert l B₀) P → ¬ Off B P := fun P h o => h fun p hp pp => o p (by
    rw [hBd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)) pp
  have nB₁ : ∀ P : Ideal Zb, (l' : Zb) ∈ P → ¬ Off B P := fun P h o => o l' (by simp [hBd]) Fact.out h
  have nB₂ : ¬ Off B P₂ := fun o => o p₂ (by simp [hBd]) pp₂ pm₂
  have hPM : ∀ P, Dec P ≤ Gal M₀ → loc F P ≤ Gal (F ⊔ M₀) := fun P h x hx => by
    rw [gal_sup]; exact ⟨hx.2, h hx.1⟩
  have same : ∀ P ∈ S₀ ∪ S₁, ∀ P' ∈ S₀ ∪ S₁, Same F P P' → P = P' := by
    intro P hP P' hP' hs
    rcases Finset.mem_union.1 hP with h | h <;> rcases Finset.mem_union.1 hP' with h' | h'
    · exact s2 P h P' h' hs
    · obtain ⟨g, -, e⟩ := hs
      exact absurd ((nat_smul g l').1 (e ▸ (u1 P' h').2)) (n0 P h).1
    · obtain ⟨g, -, e⟩ := hs
      exact absurd ((nat_smul g l').2 (u1 P h).2) (e ▸ (n0 P' h').1)
    · exact u2 P h P' h' hs
  have c0' : ∀ P ∈ S₀, ∃ (φ : G) (α : (ZMod l')ˣ), IsFrob F P φ ∧ IsSquare (α / um l' (ψ φ)) ∧
      ∀ θ r, Tw F (F ⊔ M₀) ψ B θ r → um l' (θ φ) = α → Cl l F W W r P := fun P hP => by
    obtain ⟨n1, n2, -, n4, n5⟩ := n0 P hP
    have m := (hs0 P hP).1
    have := hb₂ P hP
    exact c0 h1 h2 hX hT hD hI (by omega) oF f.qd l m (offm P n5) n1 (hPM P n4) (ha P hP)
      (by obtain ⟨x, hx⟩ := hNq P l' (splitsCompletely_of_le₂ (Finset.le_sup hP) sQ); exact ⟨x, by simpa using hx⟩)
      (disc (by omega)) (fun g hg => (hψ2 P m n1 n2).1 g ⟨hg.1, n4 (Ine_le_Dec P hg.1)⟩)
      (fun g hg => (hψ2 P m n1 n2).2 n5 g ⟨hg.1, n4 hg.1⟩)
  have c1' : ∀ P ∈ S₁, ∃ (φ : G) (α : (ZMod l')ˣ), IsFrob F P φ ∧
      ∀ θ r, Tw F (F ⊔ M₀) ψ B θ r → um l' (θ φ) = α → Cl l F W E₁ r P := fun P hP => by
    obtain ⟨m, hl⟩ := u1 P hP
    obtain ⟨χ, χ', r₀, z, z', hp, hc1, hr, ti⟩ := hE1 l' F P (by omega) sNE sF' fF m hl
    have n2P : (2 : Zb) ∉ P := fun h => by
      have := prime_eq m Nat.prime_two Fact.out (by simpa using h) hl; omega
    obtain ⟨a0, ga0⟩ := gE0 P m n2P
    exact c1 h2 hI fF f.qd l m (nB₁ P hl) (hPM P (sM' P m hl)) oE
      (((hB ⊥ E₁ oE0).2 P a0 m ga0).2.2.2 F bot_le fF).1 (fun x hx => ⟨sW P m hl hx.1, sE1 P m hl hx.1⟩)
      (cM.ell P m hl) z z' hp hc1 hr ti
  obtain ⟨θ, r₁, tw₁, hQ⟩ := tw (F := F) (M := F ⊔ M₀) (ψ := ψ) (B := B) (S := S₀ ∪ S₁)
    (Q := fun r P => Cl l F W (if (l' : Zb) ∈ P then E₁ else W) r P) hTh hTR f.qd
    (fun c hc h => f.cx c hc (Gal_anti le_sup_right h)) (fun z hz h => f.roots z hz (l' - 1) (by omega) h)
    (splitsCompletely_sup sF' sM') (by simp [hBd]) cM (fun P hP => by
      rcases Finset.mem_union.1 hP with h | h
      · obtain ⟨n1, -, -, n4, n5⟩ := n0 P h
        obtain ⟨φ, α, x, y, z⟩ := c0' P h
        exact ⟨(hs0 P h).1, offm P n5, hPM P n4, same P hP, φ, α, x, Or.inl y, fun θ r t e => by
          show Cl l F W (if (l' : Zb) ∈ P then E₁ else W) r P
          rw [if_neg n1]; exact z θ r t e⟩
      · obtain ⟨m, hl⟩ := u1 P h
        obtain ⟨φ, α, x, z⟩ := c1' P h
        exact ⟨m, nB₁ P hl, hPM P (sM' P m hl), same P hP, φ, α, x, Or.inr hl, fun θ r t e => by
          show Cl l F W (if (l' : Zb) ∈ P then E₁ else W) r P
          rw [if_pos hl]; exact z θ r t e⟩)
  obtain ⟨c, hθψ, hz, hdet, m⟩ := tw₁
  have c₂ : Cl l F W W r₁ P₂ := ⟨m₂, oF, ⟨a₂, g₂⟩, Or.inl rfl, NonDihedralAuxiliaryChoice.l2 h1 hX hT hD (by omega) oF f.qd c m hz hdet m₂
    hl'₂ fr₂ φM g₂ (fun g hg => by
      have hM₀ := f.inM P₂ m₂ hr₂ hg.1
      have hM : g ∈ Gal (F ⊔ M₀) := by rw [gal_sup]; exact ⟨hg.2, hM₀⟩
      exact ⟨hM, by rw [hθψ P₂ m₂ nB₂ g ⟨hg.1, hM⟩]; exact (hψ2 P₂ m₂ hl'₂ hr₂).1 g ⟨hg.1, hM₀⟩⟩) t' tr₂⟩
  obtain ⟨F', A', hFF, hF', oA, hY', i1, i2⟩ := hY l l' F W e ρ r₁ (S₀ ∪ S₁ ∪ {P₂})
    (fun P => if (l' : Zb) ∈ P then E₁ else W) hTR oF (by omega) (by omega) (by omega) tF hz hdet (fun P hP => by
      rcases Finset.mem_union.1 hP with h | h
      · exact hQ P h
      · rw [Finset.mem_singleton] at h
        subst h
        show Cl l F W (if (l' : Zb) ∈ P then E₁ else W) r₁ P
        rw [if_neg hl'₂]; exact c₂)
  have hdec : ∀ p ∈ insert l' (insert l B₀), p.Prime → SplC p E₀ := fun p hp pp => by
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; exact sE'
    · exact (hB₁ p h pp).2.2.1
  refine pre hX hB h2 (by omega) (by omega) (by omega) hk ok hTR t real ⟨d, δ, f.d7, e1, e2⟩ fE f.qd
    (fun c hc h => f.cx c hc (Gal_anti le_sup_right h)) c m hFF hF' oA hY' i1 i2 ?_ ?_ ⟨B, ?_⟩
    (fun P a b => ?_) (fun P a b => ?_) slF slE sF' sE' sM' (P₂ := P₂) (by simp)
    (hI.2.2.2 F F P₂ φ₂ fF fF m₂ fr₂).1 φE φM
    (fun L hL fL sp => (hBF l F L W e ρ (by omega) oF tF (fl e ρ tF) hL fL sp).2) (fun P hP => ?_)
  · intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact ⟨(hs0 P h).1, (hs0 P h).2.1⟩
      · exact ⟨(u1 P h).1, by obtain ⟨a, ga, -⟩ := gl' P (u1 P h).1 (u1 P h).2; exact ⟨a, ga⟩⟩
    · rw [Finset.mem_singleton] at h; subst h; exact ⟨m₂, a₂, g₂⟩
  · intro P hP g hg
    rcases Finset.mem_union.1 hP with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨mP, -, p, hp, pp, pm⟩ := hs0 P h
        exact (Ine_le_Dec _).trans ((hB₁ p hp pp).2.2.1 _ (max_smul g mP) ((nat_smul g p).2 pm))
      · exact (Ine_le_Dec _).trans (sE' _ (max_smul g (u1 P h).1) ((nat_smul g l').2 (u1 P h).2))
    · rw [Finset.mem_singleton] at h; subst h
      exact f.inE _ (max_smul g m₂) (fun x => hd₂ ((nat_smul g d).1 x))
  · intro P hP
    rcases Finset.mem_union.1 hP with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact offm P (n0 P h).2.2.2.2
      · exact nB₁ P (u1 P h).2
    · rw [Finset.mem_singleton] at h; subst h; exact nB₂
  · obtain ⟨Q, hQ', g, hg, e3⟩ := s3 P (Or.inr ⟨a, b⟩)
    exact ⟨Q, by simp [hQ'], g, hg, e3⟩
  · obtain ⟨Q, hQ', g, hg, e3⟩ := u3 P ⟨a, b⟩
    exact ⟨Q, by simp [hQ'], g, hg, e3⟩
  · obtain ⟨p, hp, pp, pm⟩ := hB₀ P hP
    have := hsup p hp
    obtain ⟨Q, hQ', g, hg, e3⟩ := s3 P (Or.inl hP)
    exact ⟨fun h => by have := prime_eq (hZ P hP).1 pp Fact.out pm h; omega, ⟨Q, by simp [hQ'], g, hg, e3⟩,
      fun g hg => (hB₁ p (by simp [hp]) pp).2.2.1 _ (max_smul g (hZ P hP).1) ((nat_smul g p).2 pm)⟩

end EllipticTateModule

end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix
noncomputable section
namespace EllipticTateModule
namespace InertPlaceTraceZero

theorem hom_one {A : Type} [Group A] {H : Subgroup G} {r : G → A} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this; exact (mul_eq_left.1 this.symm)

theorem hom_pow {A : Type} [Group A] {H : Subgroup G} {r : G → A} (h : IsHom H r) {φ : G} (hφ : φ ∈ H)
    (m : ℕ) : r (φ ^ m) = r φ ^ m := by
  induction m with
  | zero => simpa using hom_one h
  | succ n ih => rw [pow_succ, pow_succ, h _ (H.pow_mem hφ n) _ hφ, ih]

theorem exists_frobenius_pow_mul_inertia (hI : T.AbelianInertiaImages) {A : Type} [Group A] {k : Fld} {P : Ideal Zb} {φ : G} (r r' : G → A)
    (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hφ : IsFrob k P φ)
    (h : IsOpenKernelHom (AutomorphyLiftingStatement.loc k P) r) (h' : IsOpenKernelHom (AutomorphyLiftingStatement.loc k P) r') : φ ∈ AutomorphyLiftingStatement.loc k P ∧ ∀ g ∈ AutomorphyLiftingStatement.loc k P,
      ∃ (m : ℕ) (i : G), i ∈ Ine P ⊓ Gal k ∧ r g = r φ ^ m * r i ∧ r' g = r' φ ^ m * r' i := by
  obtain ⟨hr, N, hN, hN1⟩ := h
  obtain ⟨hr', N', hN', hN1'⟩ := h'
  have := hI.2.2.2 k (N ⊔ N') P φ hk inferInstance hP hφ
  refine ⟨this.1, fun g hg => ?_⟩
  obtain ⟨m, i, h₀, hi, hh, rfl⟩ := this.2 g hg
  have il : i ∈ AutomorphyLiftingStatement.loc k P := ⟨Ine_le_Dec P hi.1, hi.2⟩
  have pl : φ ^ m * i ∈ AutomorphyLiftingStatement.loc k P := mul_mem (pow_mem this.1 m) il
  have hl : h₀ ∈ AutomorphyLiftingStatement.loc k P := by
    have := mul_mem (inv_mem pl) hg; rwa [inv_mul_cancel_left] at this
  have e1 := hN1 h₀ ⟨hl, Gal_anti le_sup_left hh⟩
  have e2 := hN1' h₀ ⟨hl, Gal_anti le_sup_right hh⟩
  refine ⟨m, i, hi, ?_, ?_⟩
  · rw [hr _ pl _ hl, e1, mul_one, hr _ (pow_mem this.1 m) _ il, hom_pow hr this.1]
  · rw [hr' _ pl _ hl, e2, mul_one, hr' _ (pow_mem this.1 m) _ il, hom_pow hr' this.1]

theorem pw (hI : T.AbelianInertiaImages) {A : Type} [Group A] {k : Fld} {P : Ideal Zb} {φ : G} (r r' : G → A)
    (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hφ : IsFrob k P φ)
    (h : IsOpenKernelHom (AutomorphyLiftingStatement.loc k P) r) (h' : IsOpenKernelHom (AutomorphyLiftingStatement.loc k P) r') (u : ∀ g ∈ Ine P ⊓ Gal k, r g = 1)
    (u' : ∀ g ∈ Ine P ⊓ Gal k, r' g = 1) :
    ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∃ m : ℕ, r g = r φ ^ m ∧ r' g = r' φ ^ m := fun g hg => by
  obtain ⟨m, i, hi, e, e'⟩ := (exists_frobenius_pow_mul_inertia hI r r' hk hP hφ h h').2 g hg
  exact ⟨m, by rw [e, u i hi, mul_one], by rw [e', u' i hi, mul_one]⟩

variable {K : Type} [Field K]

theorem comp (A : Matrix (Fin 2) (Fin 2) K) (h : A.trace ^ 2 ≠ 4 * A.det) :
    ∃ T : GL (Fin 2) K, A * T.val = T.val * !![0, -A.det; 1, A.trace] := by
  rw [Matrix.trace_fin_two, Matrix.det_fin_two] at *
  by_cases c : A 1 0 = 0
  · by_cases b : A 0 1 = 0
    · have hd : A 1 1 - A 0 0 ≠ 0 := fun e => h (by rw [b, c, sub_eq_zero.1 e]; ring)
      refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, A 0 0; 1, A 1 1]
        (by rw [Matrix.det_fin_two_of]; simpa using hd), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, b, c, Matrix.GeneralLinearGroup.mkOfDetNeZero] <;> ring
    · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, A 0 1; 1, A 1 1]
        (by rw [Matrix.det_fin_two_of]; simpa using b), ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, c, Matrix.GeneralLinearGroup.mkOfDetNeZero] <;> ring
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, A 0 0; 0, A 1 0]
      (by rw [Matrix.det_fin_two_of]; simpa using c), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.mkOfDetNeZero] <;> ring

theorem exists_conj_of_trace_eq_of_det_eq (two : (2 : K) ≠ 0) (a b : GL (Fin 2) K) (ht : a.val.trace = b.val.trace)
    (hd : a.val.det = b.val.det) (h : a.val.trace ^ 2 ≠ 4 * a.val.det ∨
      (∃ c : K, a.val = c • 1) ∧ ∃ c : K, b.val = c • 1) : ∃ X : GL (Fin 2) K, b * X = X * a := by
  rcases h with h | ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩
  · obtain ⟨T, hT⟩ := comp a.val h
    obtain ⟨T', hT'⟩ := comp b.val (by rwa [← ht, ← hd])
    refine ⟨T' * T⁻¹, Units.ext ?_⟩
    have e : T⁻¹.val * a.val = !![0, -a.val.det; 1, a.val.trace] * T⁻¹.val := by
      rw [← Matrix.mul_one (T⁻¹.val * a.val), ← T.mul_inv, ← Matrix.mul_assoc, Matrix.mul_assoc _ a.val, hT,
        ← Matrix.mul_assoc, T.inv_mul, Matrix.one_mul]
    simp only [Units.val_mul]
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT', ht, hd]
  · refine ⟨1, Units.ext ?_⟩
    have : c = c' := by
      have := ht; rw [hc, hc'] at this; simp at this
      exact this.resolve_right two
    simp [hc, hc', this]

theorem cen_of [Fintype K] (hl : Fintype.card K % 2 = 1) (a : GL (Fin 2) K) (ht : a.val.trace = 0) (d : Kˣ) :
    ∃ X : GL (Fin 2) K, X.val.det = d ∧ X * a = a * X := by
  have hD : a.val.det ≠ 0 := a.isUnit.map Matrix.detMonoidHom |>.ne_zero
  obtain ⟨x, y, hxy⟩ := FiniteField.exists_root_sum_quadratic
    (f := Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C 0)
    (g := Polynomial.C a.val.det * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C (-(d : K)))
    (Polynomial.degree_quadratic one_ne_zero) (Polynomial.degree_quadratic hD) hl
  simp at hxy
  rw [Matrix.trace_fin_two] at ht
  have e : (x • 1 + y • a.val).det = d := by
    rw [Matrix.det_fin_two] at hxy ⊢
    simp [Matrix.one_apply]
    linear_combination hxy + x * y * ht
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (e ▸ d.ne_zero), e, Units.ext ?_⟩
  simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, add_mul, mul_add]
end InertPlaceTraceZero
end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix
noncomputable section
namespace EllipticTateModule
namespace InertPlaceTraceZero

theorem li1 (hI : T.AbelianInertiaImages) : T.UnramifiedLocalIsomorphism := by
  intro l _ k P φ r r' hl hk hP hφ hr hr' u u'
  have hpw := pw hI r r' hk hP hφ hr hr' u u'
  have lp : l.Prime := Fact.out
  refine ⟨fun ht hd hc => ?_, fun ht d => ?_⟩
  · have two : (2 : ZMod l) ≠ 0 := fun h => hl ((Nat.prime_dvd_prime_iff_eq lp Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 l).1 (by exact_mod_cast h)))
    obtain ⟨X, hX⟩ := exists_conj_of_trace_eq_of_det_eq two (r φ) (r' φ) ht hd hc
    have hS : SemiconjBy X (r φ) (r' φ) := hX.symm
    refine ⟨X, fun g hg => ?_⟩
    obtain ⟨m, e, e'⟩ := hpw g hg
    rw [e, e', (hS.pow_right m).eq, mul_inv_cancel_right]
  · have hcard : Fintype.card (ZMod l) % 2 = 1 := by
      rw [ZMod.card]; exact Nat.odd_iff.1 (lp.odd_of_ne_two hl)
    obtain ⟨X, hdet, hc⟩ := cen_of hcard (r φ) ht d
    refine ⟨X, hdet, fun g hg => ?_⟩
    obtain ⟨m, e, -⟩ := hpw g hg
    rw [e]; exact (Commute.pow_right hc m).eq

theorem local_character_ext_of_inertia_frobenius (hI : T.AbelianInertiaImages) : ∀ (A : Type) [Group A] (k : Fld) (P : Ideal Zb) (φ : G) (χ χ' : G → A),
    FiniteDimensional ℚ k → P.IsMaximal → IsFrob k P φ → IsOpenKernelHom (AutomorphyLiftingStatement.loc k P) χ → IsOpenKernelHom (AutomorphyLiftingStatement.loc k P) χ' →
    (∀ g ∈ Ine P ⊓ Gal k, χ g = χ' g) → χ φ = χ' φ → ∀ g ∈ AutomorphyLiftingStatement.loc k P, χ g = χ' g := by
  intro A _ k P φ χ χ' hk hP hφ h h' hi he g hg
  obtain ⟨m, i, hi', e, e'⟩ := (exists_frobenius_pow_mul_inertia hI χ χ' hk hP hφ h h').2 g hg
  rw [e, e', he, hi i hi']

theorem monomial_centralizer_of_le : ∀ (l : ℕ) [Fact l.Prime] (F M : Fld) (θ : G → (ZMod l)ˣ) (r : Rep 2 (ZMod l)) (H : Subgroup G),
    IsQuadraticExtensionFld F M → Mon F M θ r → H ≤ Gal M → Cen H r := by
  intro l _ F M θ r H hQ ⟨X, s, hs, hsM, hX⟩ hH d
  let Dg : GL (Fin 2) (ZMod l) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(d : ZMod l), 0; 0, 1]
    (by simp [Matrix.det_fin_two_of])
  refine ⟨X⁻¹ * Dg * X, ?_, fun g hg => ?_⟩
  · rw [Units.val_mul, Units.val_mul, Matrix.det_units_conj']
    simp [Dg, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.det_fin_two_of]
  · have hg' := (hX g (Gal_anti hQ.le (hH hg))).1 (hH hg)
    have hc : Dg * (X * r g * X⁻¹) = (X * r g * X⁻¹) * Dg := Units.ext (by
      rw [Units.val_mul Dg (X * r g * X⁻¹), Units.val_mul (X * r g * X⁻¹) Dg, hg']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Dg, Matrix.GeneralLinearGroup.mkOfDetNeZero, mul_comm])
    calc X⁻¹ * Dg * X * r g = X⁻¹ * (Dg * (X * r g * X⁻¹)) * X := by group
      _ = X⁻¹ * ((X * r g * X⁻¹) * Dg) * X := by rw [hc]
      _ = r g * (X⁻¹ * Dg * X) := by group

theorem monomial_base_change : ∀ (l : ℕ) [Fact l.Prime] (F M F' : Fld) (θ : G → ℤ_[l]ˣ), IsQuadraticExtensionFld F M → F ≤ F' →
    FiniteDimensional ℚ F' → (∃ s ∈ Gal F', s ∉ Gal M) → IsQuadraticExtensionFld F' (F' ⊔ M) ∧ (IsCMTypeCharacter F M θ → IsCMTypeCharacter F' (F' ⊔ M) θ ∧
      ∀ r r' : Rep 2 (ZMod l), Mon F M (fun g => um l (θ g)) r → Iso (Gal F') r' r →
        Mon F' (F' ⊔ M) (fun g => um l (θ g)) r') := by
  intro l _ F M F' θ hQ hF hd ⟨s, hsF, hsM⟩
  have gF : Gal F' ≤ Gal F := Gal_anti hF
  have hle : Gal (F' ⊔ M) ≤ Gal M := Gal_anti le_sup_right
  have hle' : Gal (F' ⊔ M) ≤ Gal F' := Gal_anti le_sup_left
  have nm : ∀ {g}, g ∈ Gal F' → g ∉ Gal (F' ⊔ M) → g ∉ Gal M := fun hg hn hm => hn (mem_Gal_sup.2 ⟨hg, hm⟩)
  have := hQ.fd
  have sM : s ∉ Gal (F' ⊔ M) := fun h => hsM (hle h)
  refine ⟨⟨le_sup_left, inferInstance, fun g hg h hh a b => mem_Gal_sup.2 ⟨mul_mem hg hh,
    hQ.two g (gF hg) h (gF hh) (nm hg a) (nm hh b)⟩, s, hsF, sM⟩, fun hC => ⟨⟨⟨fun a ha b hb =>
    hC.cz.1 a (hle ha) b (hle hb), fun n => ?_⟩, fun s' hs' hs'M g hg => hC.nrm s' (gF hs') (nm hs' hs'M) g (hle hg),
    hC.ell, ?_⟩, ?_⟩⟩
  · obtain ⟨N, hN, h⟩ := hC.cz.2 n
    exact ⟨N, hN, fun g hg => h g ⟨hle hg.1, hg.2⟩⟩
  · obtain ⟨B, hB⟩ := hC.fin
    exact ⟨B, fun P hP hO g hg => hB P hP hO g ⟨hg.1, hle hg.2⟩⟩
  · intro r r' ⟨X, s₀, hs₀, hs₀M, hX⟩ ⟨Y, hY⟩
    have e : ∀ g ∈ Gal F', X * Y * r' g * (X * Y)⁻¹ = X * r g * X⁻¹ := fun g hg => by
      rw [hY g hg]; group
    refine ⟨X * Y, s, hsF, sM, fun g hg => ⟨fun hgM => ?_, fun hgM => ?_⟩⟩
    · have h1 : θ (s₀ * g * s₀⁻¹) = θ (s * g * s⁻¹) := mul_left_cancel
        ((hC.nrm s₀ hs₀ hs₀M g (hle hgM)).trans (hC.nrm s (gF hsF) hsM g (hle hgM)).symm)
      rw [e g hg, (hX g (gF hg)).1 (hle hgM)]; simp only [h1]
    · rw [e g hg]; exact (hX g (gF hg)).2 (nm hg hgM)
end InertPlaceTraceZero
end EllipticTateModule
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralAuxiliaryChoice

theorem max_smul {P : Ideal Zb} (hP : P.IsMaximal) (t : G) : (t • P).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_equiv _

theorem nat_smul {P : Ideal Zb} {n : ℕ} (t : G) : (n : Zb) ∈ t • P ↔ (n : Zb) ∈ P := by
  have e : t • (n : Zb) = n := map_natCast (MulSemiringAction.toRingHom G Zb t) n
  conv_lhs => rw [← e]
  exact Ideal.smul_mem_pointwise_smul_iff

theorem splitsCompletely_anti {l : ℕ} {N N' : Fld} (h : N' ≤ N) (s : SplC l N) : SplC l N' :=
  fun P hP hl => (s P hP hl).trans (Gal_anti h)

theorem splitsCompletely_sup_of_both {l : ℕ} {N N' : Fld} (a : SplC l N) (b : SplC l N') : SplC l (N ⊔ N') :=
  fun P hP hl => by rw [Gal_sup]; exact le_inf (a P hP hl) (b P hP hl)

theorem off_of {B : Finset ℕ} {l : ℕ} (hl : l.Prime) (hB : ∀ p ∈ B, p < l) {P : Ideal Zb} (hP : P.IsMaximal)
    (h : (l : Zb) ∈ P) : Off B P := by
  intro p hp pp hpP
  have hc : IsCoprime (p : ℤ) (l : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes pp hl).2 (hB p hp).ne)
  obtain ⟨a, b, hab⟩ := hc
  have h1 : (a : Zb) * p + b * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) hab
  exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ h)))

theorem off_smul {B : Finset ℕ} {P : Ideal Zb} (t : G) : Off B (t • P) ↔ Off B P := by
  simp only [Off, nat_smul]

theorem conj_mem_gal_of_isQuadraticExtension {F M : Fld} (h : IsQuadraticExtensionFld F M) : ∀ g ∈ Gal F, ∀ x ∈ Gal M, g * x * g⁻¹ ∈ Gal M := by
  intro g hg x hx
  by_cases hgM : g ∈ Gal M
  · exact mul_mem (mul_mem hgM hx) (inv_mem hgM)
  · have h1 : g * x ∉ Gal M := fun h' => hgM (by simpa using mul_mem h' (inv_mem hx))
    exact h.two _ (mul_mem hg (Gal_anti h.le hx)) _ (inv_mem hg) h1 (fun h' => hgM (by simpa using inv_mem h'))

theorem galover {F E M : Fld} (hE : IsQuadraticExtensionFld F (F ⊔ E)) (hM : IsQuadraticExtensionFld F M) : GalOver F (F ⊔ E ⊔ M) := by
  refine ⟨le_sup_left.trans le_sup_left, fun g hg x hx => ?_⟩
  rw [Gal_sup] at hx ⊢
  exact ⟨conj_mem_gal_of_isQuadraticExtension hE g hg x hx.1, conj_mem_gal_of_isQuadraticExtension hM g hg x hx.2⟩

theorem tate_mono {l : ℕ} [Fact l.Prime] {k F : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]}
    (h : Tate k W e ρ) (hk : k ≤ F) : Tate F W e ρ := ⟨h.1, fun g hg => h.2 g (Gal_anti hk hg)⟩

theorem isEllipticCurveOver_mono₂ {k F : Fld} {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver k W) (hk : k ≤ F) (fd : FiniteDimensional ℚ F) :
    IsEllipticCurveOver F W := ⟨fd, hk h.a₁, hk h.a₂, hk h.a₃, hk h.a₄, hk h.a₆, h.ne⟩

theorem torsion_iso_of_tate (hX : T.TateModuleExistence) {l : ℕ} [Fact l.Prime] {F : Fld} {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]}
    (hW : IsEllipticCurveOver F W) (h : Tate F W e ρ) : TorIso F (Gal F) W (md ρ) := by
  intro e' ρ' h'
  obtain ⟨X, hX⟩ := ((hX F W hW).2.2.2.2 l).2 e' ρ' h' |>.2.2.2 e ρ h
  refine ⟨Matrix.GeneralLinearGroup.map PadicInt.toZMod X, fun g hg => ?_⟩
  simp only [md, hX g hg, map_mul, map_inv]

end EllipticTateModule.DihedralAuxiliaryChoice
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralAuxiliaryChoice

theorem frob_pt (hCh : Chebotarev) (hI : T.AbelianInertiaImages) (hR : T.FrobeniusSqrtAndRootsOfUnity) {F M : Fld} (hF : TR F) (hQ : IsQuadraticExtensionFld F M)
    (hcx : ∀ c, IsComplexConjugation₄ c → c ∉ Gal M) {d : ℕ} {δ : Qb} (hd : 0 < d) (hδ : δ ^ 2 = -(d : Qb)) {t : G}
    (ht : t ∈ Gal M) (ht' : t ∉ Gal (IntermediateField.adjoin ℚ {δ})) (B : Finset ℕ) :
    ∃ P φ, P.IsMaximal ∧ Off B P ∧ φ ∈ loc F P ∧ φ ∈ Gal (IntermediateField.adjoin ℚ {δ}) ∧ φ ∉ Gal M := by
  obtain ⟨hE, hcE⟩ := (hR.2.2 F d δ hF hd).1 hδ
  obtain ⟨c, hcF, hc⟩ := (hR.2.1 F hF).1
  have htF : t ∈ Gal F := Gal_anti hQ.le ht
  have hct : c * t ∈ Gal (F ⊔ IntermediateField.adjoin ℚ {δ}) := hE.two c hcF t htF
    (fun h => hcE c hc (Gal_sup_le_right h)) (fun h => ht' (Gal_sup_le_right h))
  haveI := hQ.fd; haveI := hE.fd
  obtain ⟨P, hP, hB, -, φ, hφ, hN⟩ := hCh F _ inferInstance (galover hE hQ) (c * t) (mul_mem hcF htF)
    (B.filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  rw [mem_Gal_sup, mem_Gal_sup] at hN
  refine ⟨P, φ, hP, fun p hp pp => hB p (Finset.mem_filter.2 ⟨hp, pp⟩),
    (hI.2.2.2 F F P φ hF.1 hF.1 hP hφ).1, ?_, fun h => ?_⟩
  · simpa [mul_assoc] using mul_mem (Gal_sup_le_right hct) (inv_mem hN.1.2)
  · exact hcx c hc (by simpa [mul_assoc] using mul_mem (mul_mem h hN.2) (inv_mem ht))

end EllipticTateModule.DihedralAuxiliaryChoice
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralAuxiliaryChoice

theorem auxiliaryChoices_dihedral_aux (hCh : Chebotarev) (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hD : T.TateDeterminantCyclotomic) (hC : T.DihedralTateInducedCM) (hG : T.MonomialImageBigPersists)
    (hS : T.SplitPrimesBoundedPPart) (hI : T.AbelianInertiaImages) (hR : T.FrobeniusSqrtAndRootsOfUnity) : T.AuxiliaryChoicesOverSubfield True := by
  intro C k F W Z hF hk hkF hm hDih hZ
  have hWF : IsEllipticCurveOver F W := isEllipticCurveOver_mono₂ hk hkF hF.1
  obtain ⟨M, hQ, hcx, -, C₁, N₁, hN₁, hdih⟩ := hC F W hF hWF (hDih.2 trivial)
  obtain ⟨C₂, norms_le_uniformBound⟩ := hG
  obtain ⟨Bg, hBg⟩ := (hB F W hWF).1
  have hgood := (hB F W hWF).2
  choose! pZ hpZ hpZP using fun P (h : P ∈ Z) => @exists_prime_under P (hZ P h).1
  obtain ⟨d, δ, hdp, -, h8, hδ, hsplE, ⟨t, ht, ht'⟩, hun⟩ := hS.2 M (Z.image pZ) 0 (-1) hQ.fd
  have hδ' : δ ^ 2 = -(d : Qb) := by rw [hδ]; push_cast; ring
  have hd7 : d % 8 = 7 := by push_cast at h8; omega
  obtain ⟨P₂, φ, hP₂, hoff₂, hφl, hφE, hφM⟩ := frob_pt hCh hI hR hF hQ hcx hdp.pos hδ' ht ht' (insert d Bg)
  obtain ⟨p₂, hp₂, hp₂P⟩ := @exists_prime_under P₂ hP₂
  obtain ⟨hEq, -⟩ := (hR.2.2 F d δ hF hdp.pos).1 hδ'
  have := hQ.fd; have := hEq.fd; have := hF.1; have := hN₁
  obtain ⟨c₀, hc₀⟩ := hS.1 (N₁ ⊔ (F ⊔ IntermediateField.adjoin ℚ {δ} ⊔ M)) ∅ inferInstance
  obtain ⟨l, hl, hbl, hsl, -⟩ := hc₀ (C + C₁ + C₂ + Bg.sup id + (Z.image pZ).sup id)
  obtain ⟨l', hl', hbl', hsl', -⟩ := hc₀ (C + C₁ + C₂ + Bg.sup id + (Z.image pZ).sup id + l)
  have : Fact l.Prime := ⟨hl⟩
  have : Fact l'.Prime := ⟨hl'⟩
  have hlt : ∀ {B : Finset ℕ} {q p : ℕ}, B.sup id < q → p ∈ B → p < q := fun hq hp => by
    have := Finset.le_sup (f := id) hp; simp at this; omega
  obtain ⟨e, ρ, hT⟩ := ((hX k W hk).2.2.2.2 l).1
  obtain ⟨e', ρ', hT'⟩ := ((hX k W hk).2.2.2.2 l').1
  have hTF := tate_mono hT hkF
  have hTF' := tate_mono hT' hkF
  obtain ⟨θ, hθc, hθm, -⟩ := hdih l e ρ (by omega) (splitsCompletely_anti le_sup_left hsl) hTF
  obtain ⟨θ', hθc', hθm', -⟩ := hdih l' e' ρ' (by omega) (splitsCompletely_anti le_sup_left hsl') hTF'
  have hdec : ∀ P ∈ Z, ∀ g : G, Dec (g • P) ≤ Gal (IntermediateField.adjoin ℚ {δ}) := fun P hP g =>
    hsplE _ (Finset.mem_image_of_mem _ hP) (hpZ P hP) _ (max_smul (hZ P hP).1 g) ((nat_smul g).2 (hpZP P hP))
  have hgS : ∀ P, P ∈ Z ∨ P = P₂ → ∃ a, GoodAt F W P a := by
    rintro P (hP | rfl)
    · exact (hZ P hP).2
    · exact hBg _ hP₂ fun p hp => hoff₂ p (Finset.mem_insert_of_mem hp)
  refine ⟨l, l', ‹_›, ‹_›, F, _, M, W, e, ρ, ρ', θ', {Q | ∃ g ∈ Gal F, ∃ P, (P ∈ Z ∨ P = P₂) ∧ Q = g • P},
    by omega, by omega, hT, ⟨hF, hm, ⟨d, δ, hd7, hδ', rfl⟩, by omega, ⟨hWF, hWF⟩, ⟨⟨e, hTF⟩, ⟨e', hTF'⟩⟩,
    torsion_iso_of_tate hX hWF hTF, hQ, hcx, hθc', hθm',
    ⟨splitsCompletely_anti (le_sup_left.trans le_sup_right) hsl, splitsCompletely_anti le_sup_right hsl'⟩, ?_, ?_, ?_,
    fun Q ⟨g, hg, P, hP, hQ⟩ g' hg' => ⟨g' * g, mul_mem hg' hg, P, hP, by rw [hQ, mul_smul]⟩,
    ⟨P₂, ⟨1, one_mem _, P₂, Or.inr rfl, (one_smul _ _).symm⟩, φ, ⟨hφl, hφE⟩, hφM⟩, ?_⟩,
    le_rfl, fun P hP => ⟨fun h => ?_, fun g hg => ⟨hdec P hP g, inf_le_right, g, hg, P, Or.inl hP, rfl⟩⟩⟩
  · have key : ∀ P : Ideal Zb, P.IsMaximal → (P ∈ {Q | ∃ g ∈ Gal F, ∃ P, (P ∈ Z ∨ P = P₂) ∧ Q = g • P} ∨
        (l : Zb) ∈ P ∨ (l' : Zb) ∈ P) → ∃ a, GoodAt F W P a := by
      rintro P hP (⟨g, hg, P₀, hP₀, rfl⟩ | h | h)
      · obtain ⟨a, ha⟩ := hgS P₀ hP₀
        exact ⟨a, (hgood P₀ a (by simpa using max_smul hP g⁻¹) ha).2.1 g hg⟩
      · exact hBg P hP (off_of hl (fun p hp => hlt (by omega) hp) hP h)
      · exact hBg P hP (off_of hl' (fun p hp => hlt (by omega) hp) hP h)
    exact fun P hP h => ⟨key P hP h, key P hP h⟩
  · rintro _ ⟨g, hg, P, hP | rfl, rfl⟩
    · exact ⟨max_smul (hZ P hP).1 g, inf_le_left.trans ((Ine_le_Dec _).trans (hdec P hP g))⟩
    · exact ⟨max_smul hP₂ g, inf_le_left.trans (hun _ (max_smul hP₂ g)
        fun h => hoff₂ d (Finset.mem_insert_self _ _) hdp ((nat_smul g).1 h))⟩
  · refine ⟨insert p₂ (Z.image pZ), ?_⟩
    rintro _ ⟨g, hg, P, hP | rfl, rfl⟩ h <;> rw [off_smul] at h
    · exact h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hP)) (hpZ P hP) (hpZP P hP)
    · exact h _ (Finset.mem_insert_self _ _) hp₂ hp₂P
  · exact fun K hFK hK hs hsm => by
      have := hK
      have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {δ}) :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral δ)
      exact norms_le_uniformBound l F M _ ρ θ (by omega) hQ (((hX F W hWF).2.2.2.2 l).2 e ρ hTF).1
        (fun g hg => hD l F W e ρ hWF hTF g hg) hθc hθm (hFK.trans le_sup_left) inferInstance
        (splitsCompletely_sup_of_both hs (splitsCompletely_anti (le_sup_right.trans le_sup_right) hsl)) hsm
  · have h1 : pZ P < l := hlt (by omega) (Finset.mem_image_of_mem _ hP)
    exact off_of hl (B := {pZ P}) (by simpa using h1) (hZ P hP).1 h (pZ P) (by simp) (hpZ P hP) (hpZP P hP)

end EllipticTateModule.DihedralAuxiliaryChoice
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.BigImagePersistence
variable {l : ℕ} [Fact l.Prime]

theorem inertia_conj_diagonal_modCyclotomicCharacter {F M : Fld} {θ : G → ℤ_[l]ˣ} {r : Rep 2 (ZMod l)} {X : GL (Fin 2) (ZMod l)} {s : G}
    (cm : IsCMTypeCharacter F M θ) (sF : s ∈ Gal F) (sM : s ∉ Gal M)
    (hX : ∀ g ∈ Gal F, g ∈ Gal M →
      (X * r g * X⁻¹).val = !![(um l (θ g) : ZMod l), 0; 0, (um l (θ (s * g * s⁻¹)) : ZMod l)])
    {P : Ideal Zb} (hP : P.IsMaximal) (lP : (l : Zb) ∈ P) (iF : Ine P ≤ Gal F) (iM : Ine P ≤ Gal M) :
    (∀ h ∈ Ine P, (X * r h * X⁻¹).val = !![(modCyclotomicCharacter l h : ZMod l), 0; 0, 1]) ∨
      ∀ h ∈ Ine P, (X * r h * X⁻¹).val = !![1, 0; 0, (modCyclotomicCharacter l h : ZMod l)] := by
  rcases cm.ell P hP lP with e | e
  · left; intro h hh
    have n := cm.nrm s sF sM h (iM hh)
    rw [e h hh] at n
    have t1 : θ (s * h * s⁻¹) = 1 := by simpa using n
    rw [hX h (iF hh) (iM hh), e h hh, t1, um_ez_eq_modCyclotomicCharacter]; simp
  · right; intro h hh
    have n := cm.nrm s sF sM h (iM hh)
    rw [e h hh, one_mul] at n
    rw [hX h (iF hh) (iM hh), e h hh, n, um_ez_eq_modCyclotomicCharacter]; simp

theorem big_of_monomial_of_split {F M L : Fld} {ρ : Rep 2 ℤ_[l]} {θ : G → ℤ_[l]ˣ} (hI : T.AbelianInertiaImages) (hC : 3 < l)
    (hQ : IsQuadraticExtensionFld F M) (hom : IsHom (Gal F) ρ) (cm : IsCMTypeCharacter F M θ)
    (mon : Mon F M (fun g => um l (θ g)) (md ρ)) (hFL : F ≤ L) (spl : SplC l (L ⊔ M)) (s₀ : G)
    (s₀L : s₀ ∈ Gal L) (s₀M : s₀ ∉ Gal M) : HasBigImageWithConjugation L ρ := by
  obtain ⟨X, s, sF, sM, hX⟩ := mon
  have hX' : ∀ g ∈ Gal F, (g ∈ Gal M → (X * md ρ g * X⁻¹).val =
      !![(um l (θ g) : ZMod l), 0; 0, (um l (θ (s * g * s⁻¹)) : ZMod l)]) ∧
      (g ∉ Gal M → (X * md ρ g * X⁻¹).val 0 0 = 0 ∧ (X * md ρ g * X⁻¹).val 1 1 = 0) := hX
  have hp : l.Prime := Fact.out
  have hm := isHom_modReduction₂ hom
  have hLF : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
  have hMF : ∀ {g}, g ∈ Gal M → g ∈ Gal F := fun hg => Gal_anti hQ.le hg
  have iL : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal L := fun P hP lP g hg =>
    Gal_anti le_sup_left (spl P hP lP (Ideal.inertia_le_stabilizer P hg))
  have iM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal M := fun P hP lP g hg =>
    Gal_anti le_sup_right (spl P hP lP (Ideal.inertia_le_stabilizer P hg))
  obtain ⟨P, hP, lP⟩ := exists_over hp
  have cor : ∀ b : (ZMod l)ˣ, ∃ t ∈ Gal L, t ∉ Gal M ∧ modCyclotomicCharacter l t = b := fun b => by
    obtain ⟨u, hu⟩ := unitsToZMod_surjective ((modCyclotomicCharacter l s₀)⁻¹ * b)
    obtain ⟨i, iI, iu⟩ := hI.2.1 l P hP lP u
    refine ⟨s₀ * i, mul_mem s₀L (iL P hP lP iI), fun h => s₀M ?_, ?_⟩
    · have := mul_mem h (inv_mem (iM P hP lP iI)); simpa using this
    · rw [map_mul, ← um_ez_eq_modCyclotomicCharacter i, iu, hu]; simp
  let D : G → GL (Fin 2) (ZMod l) := fun g => X * md ρ g * X⁻¹
  have DM : ∀ a ∈ Gal F, ∀ b ∈ Gal F, D (a * b) = D a * D b := fun a ha b hb => by
    simp only [D, hm a ha b hb]; group
  obtain ⟨w, wL, wM, we⟩ := cor (-1)
  have cx := reduction_dualRep_trace_eq_zero_of_trace_eq_zero ρ (g := w) (by
    have h := (hX' w (hLF wL)).2 wM
    rw [← Matrix.trace_units_conj X, ← Units.val_mul, ← Units.val_mul, Matrix.trace_fin_two, h.1, h.2,
      add_zero]) we
  obtain ⟨t, tL, tM, te⟩ := cor 1
  have tT : t ∈ Gal L ⊓ Gal (cyc l) := ⟨tL, mem_cyc.2 te⟩
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n n0 nl h => by
    have := (ZMod.natCast_eq_zero_iff n l).1 h
    exact absurd (Nat.le_of_dvd n0 this) (by omega)
  have two0 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 (by omega) (by omega)
  have three : (3 : ZMod l) ≠ 0 := by exact_mod_cast nz 3 (by omega) (by omega)
  obtain ⟨u, hu⟩ := unitsToZMod_surjective (Units.mk0 (2 : ZMod l) two0)
  obtain ⟨h, hI', hu'⟩ := hI.2.1 l P hP lP u
  have eh : (modCyclotomicCharacter l h : ZMod l) = 2 := by rw [← um_ez_eq_modCyclotomicCharacter, hu', hu]; rfl
  have hF := hLF (iL P hP lP hI')
  have tF := hLF tL
  have h'I : t * h⁻¹ * t⁻¹ ∈ Ine (t • P) := conj_mem_inertia_smul₉ t (inv_mem hI')
  have h'M := iM _ (max_smul hP t) (nat_smul lP t) h'I
  have h'F := hMF h'M
  have rel : D (t * h⁻¹ * t⁻¹) * D t * D h = D t := by
    rw [← DM _ h'F _ tF, ← DM _ (mul_mem h'F tF) _ hF]; congr 1; group
  obtain ⟨p, q, hA, pq⟩ : ∃ p q : ZMod l, (D h).val = !![p, 0; 0, q] ∧ p ^ 2 ≠ q ^ 2 := by
    have n41 : (2 : ZMod l) ^ 2 ≠ 1 ^ 2 := fun e => three (by linear_combination e)
    rcases inertia_conj_diagonal_modCyclotomicCharacter cm sF sM (fun g hg hgM => (hX' g hg).1 hgM) hP lP (fun g hg => hLF (iL P hP lP hg))
      (iM P hP lP) with e | e
    · exact ⟨_, _, e h hI', by rw [eh]; exact n41⟩
    · exact ⟨_, _, e h hI', by rw [eh]; exact n41.symm⟩
  obtain ⟨p', q', hB⟩ : ∃ p' q' : ZMod l, (D (t * h⁻¹ * t⁻¹)).val = !![p', 0; 0, q'] :=
    ⟨_, _, (hX' _ h'F).1 h'M⟩
  obtain ⟨w0, w1⟩ := (hX' t tF).2 tM
  obtain ⟨n0, n1⟩ := anti_ne (D t) w0 w1
  have ne := comm_ne hA hB w0 w1 n0 n1 (by rw [← Units.val_mul, ← Units.val_mul, rel]) pq
  have cT : h * (t * h⁻¹ * t⁻¹) ∈ Gal L ⊓ Gal (cyc l) :=
    ⟨mul_mem (iL P hP lP hI') (iL _ (max_smul hP t) (nat_smul lP t) h'I), mem_cyc.2 (by simp [map_mul, te])⟩
  have hc : (D (h * (t * h⁻¹ * t⁻¹))).val = !![p * p', 0; 0, q * q'] := by
    rw [DM _ hF _ h'F, Units.val_mul, hA, hB]; simp
  have Yc : ∀ x, psi l X * AutomorphyLiftingStatement.red (du ρ) x * (psi l X)⁻¹ = psi l (D x) := fun x => by
    simp only [D, reduction_dualRep_eq, map_mul, map_inv]
  have homT : IsHom (Gal L ⊓ Gal (cyc l)) (AutomorphyLiftingStatement.red (du ρ)) := fun a ha b hb =>
    isHom_reduction_dualRep hom a (hLF ha.1) b (hLF hb.1)
  have irr : Irr (Gal L ⊓ Gal (cyc l)) (AutomorphyLiftingStatement.red (du ρ)) := fun V hV =>
    eq_bot_or_top_of_conj_diagonal_antidiagonal_stable (AutomorphyLiftingStatement.red (du ρ) _) (AutomorphyLiftingStatement.red (du ρ) t) (psi l X) (zmodCastToCharField l (p * p')⁻¹) (zmodCastToCharField l (q * q')⁻¹) V
      (fun e => ne (inv_injective ((zmodCastToCharField l).injective e))) (by rw [Yc]; exact psi_diag _ hc)
      (by rw [Yc]; exact (psi_anti _ w0 w1).1) (by rw [Yc]; exact (psi_anti _ w0 w1).2)
      (hV _ cT) (hV t tT)
  have ex : ∀ g ∈ Gal L ⊓ Gal (cyc l), AutomorphyLiftingStatement.red (du ρ) g ^ (2 * (l - 1)) = 1 := fun g hg => by
    have gF := hLF hg.1
    have g2 : g * g ∈ Gal M := by
      by_cases gM : g ∈ Gal M
      · exact mul_mem gM gM
      · exact hQ.two g gF g gF gM gM
    have e1 : (X * md ρ (g * g) * X⁻¹) ^ (l - 1) = 1 := diag_pow _ _ _ ((hX' _ (mul_mem gF gF)).1 g2)
    rw [hm g gF g gF, conj_pow, conj_eq_one_iff] at e1
    rw [reduction_dualRep_eq, ← map_pow, pow_mul, pow_two, e1, map_one]
  let φ : (Gal L ⊓ Gal (cyc l) : Subgroup G) →* GL (Fin 2) (kl l) :=
    MonoidHom.mk' (fun g => AutomorphyLiftingStatement.red (du ρ) g.1) (fun a b => homT a a.2 b b.2)
  have hU : ((φ.range : Subgroup _) : Set (GL (Fin 2) (kl l))) =
      AutomorphyLiftingStatement.red (du ρ) '' (Gal L ⊓ Gal (cyc l) : Subgroup G) := by
    ext x; simp [φ]
  have fin : Finite φ.range := by
    have := (Set.finite_range (psi l)).subset (t := (φ.range : Set (GL (Fin 2) (kl l))))
      (fun x ⟨g, hg⟩ => ⟨md ρ g.1, by rw [← hg]; exact (reduction_dualRep_eq ρ g.1).symm⟩)
    exact this.to_subtype
  have card : ¬ l ∣ Nat.card φ.range := fun dv => by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l dv
    obtain ⟨g, hg⟩ := x.2
    have e : x ^ (2 * (l - 1)) = 1 := Subtype.ext (by rw [Subgroup.coe_pow, ← hg]; exact ex g.1 g.2)
    have := orderOf_dvd_of_pow_eq_one e
    rw [hx] at this
    rcases (Nat.Prime.dvd_mul hp).1 this with h | h
    · exact absurd (Nat.le_of_dvd two_pos h) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  obtain ⟨_, _, _, ad, _⟩ := TameTaylorWilesSystems.adPrime 2 l (Gal L ⊓ Gal (cyc l)) (AutomorphyLiftingStatement.red (du ρ)) φ.range (by norm_num)
    homT irr hU card
  exact ⟨⟨irr, ad, fun e => by omega⟩, w, wL, cx⟩

end EllipticTateModule.BigImagePersistence
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
open BigImagePersistence
theorem fullImagePersists_of (hX : T.TateModuleExistence) (hD : T.TateDeterminantCyclotomic) (hI : T.AbelianInertiaImages) (hK : T.HalfCartanSubgroups) (hA : T.SL2Adequate) : T.FullImagePersists := by
  obtain ⟨C₁, hC₁⟩ := hK
  obtain ⟨C₂, hC₂⟩ := hA
  refine ⟨max 2 (max C₁ C₂), ?_⟩
  intro l _ F L W e ρ hC ov ta fu hFL fL spl
  have c0 : 2 < l := lt_of_le_of_lt (le_max_left _ _) hC
  have c1 : C₁ < l := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hC
  have c2 : C₂ < l := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hC
  have hom := (((hX F W ov).2.2.2.2 l).2 e ρ ta).1
  have dt := hD l F W e ρ ov ta
  obtain ⟨fl, cx⟩ := full_L hI c0.ne' (fun H => (hC₁ l H c1).2) hom dt fu hFL spl
  have hL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
  obtain ⟨i, a, -⟩ := hC₂ l L ρ c2 (fun a ha b hb => hom a (hL ha) b (hL hb)) fl fun g hg => by
    rw [det_e (dt g (hL hg.1)), mem_cyc.1 hg.2]; simp
  exact ⟨fl, ⟨i, a, fun h => absurd h c0.ne'⟩, cx⟩
end EllipticTateModule

namespace EllipticTateModule
theorem monomialImageBigPersists_of (hI : T.AbelianInertiaImages) : T.MonomialImageBigPersists :=
  ⟨3, fun _ _ _ _ _ _ _ hC hQ hom _ cm mon hFL _ spl ⟨s₀, s₀L, s₀M⟩ =>
    BigImagePersistence.big_of_monomial_of_split hI hC hQ hom cm mon hFL spl s₀ s₀L s₀M⟩
end EllipticTateModule

end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule.DihedralAuxiliaryChoice

theorem goodAt_map_iff_good_place (hBr : T.MinimalModelComparison) {F : Fld} [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (P : Ideal Zb)
    (hP : P.IsMaximal) : IsEllipticCurveOver F (W.map (algebraMap F Qb)) ∧ normOfPlaceUnder F P = TotallyRealModularity.q (TotallyRealModularity.pl F P hP) ∧
    (TotallyRealModularity.Good W (TotallyRealModularity.pl F P hP) → GoodAt F (W.map (algebraMap F Qb)) P (TotallyRealModularity.a W (TotallyRealModularity.pl F P hP))) ∧
    ∀ a, GoodAt F (W.map (algebraMap F Qb)) P a → TotallyRealModularity.Good W (TotallyRealModularity.pl F P hP) :=
  hBr F (algebraMap F Qb) F W (TotallyRealModularity.pl F P hP) P (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩)
    W.isUnit_Δ.ne_zero hP (fun x z hz => by
      have : z = algebraMap (𝓞 F) Zb x := Subtype.ext (hz.trans rfl)
      subst this; exact Iff.rfl)

theorem idx {F : Fld} {δ : Qb} {d : ℕ} (hδ : δ ^ 2 = (d : Qb)) : ∃ h ∈ Gal F, ∀ g ∈ Gal F,
    g ∈ Gal (F ⊔ IntermediateField.adjoin ℚ {δ}) ∨ g * h⁻¹ ∈ Gal (F ⊔ IntermediateField.adjoin ℚ {δ}) := by
  have pm : ∀ g : G, g δ = δ ∨ g δ = -δ := fun g => by
    have : (g δ) ^ 2 = δ ^ 2 := by rw [← map_pow, hδ, map_natCast]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 this
  by_cases hex : ∃ h ∈ Gal F, h ∉ Gal (F ⊔ IntermediateField.adjoin ℚ {δ})
  · obtain ⟨h, hF, hn⟩ := hex
    refine ⟨h, hF, fun g hg => or_iff_not_imp_left.2 fun hn' => ?_⟩
    simp only [Gal_sup, Subgroup.mem_inf, mem_Gal_adjoin, hg, hF, true_and] at hn hn' ⊢
    refine ⟨mul_mem hg (inv_mem hF), ?_⟩
    have h3 : h⁻¹ δ = -δ := (pm h⁻¹).resolve_left fun e => hn (by
      conv_lhs => rw [← e]
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
    rw [AlgEquiv.mul_apply, h3, map_neg, (pm g).resolve_left hn', neg_neg]
  · exact ⟨1, one_mem _, fun g hg => Or.inl (by_contra fun hn => hex ⟨g, hg, hn⟩)⟩

theorem er (hX : T.TateModuleExistence) (hBr : T.MinimalModelComparison) (hT : T.TateModuleGoodReduction) (hDU : T.DualReductionDictionary) {F : Fld} [NumberField F]
    (W : WeierstrassCurve F) [W.IsElliptic] {l : ℕ} [Fact l.Prime] {e} {ρ : Rep 2 ℤ_[l]}
    (hO : IsEllipticCurveOver F (W.map (algebraMap F Qb))) (hT' : Tate F (W.map (algebraMap F Qb)) e ρ) : TotallyRealModularity.IsEllipticCurveGaloisRep W (du ρ) := by
  have hh := ((hX F _ hO).2.2.2.2 l).2 e ρ hT'
  refine ⟨hh.2.1, fun P hP hl hG => ?_⟩
  obtain ⟨hun, hfr⟩ := hT l F _ e ρ P _ hO hT' hP ((goodAt_map_iff_good_place hBr W P hP).2.2.1 hG) hl
  refine ⟨fun g hg => ((hDU l (Gal F) ρ).1 g).2.2.1 (hun g hg), fun φ hφ => ?_⟩
  have hc := (hDU l (Gal F) ρ).2.1 hh.1 φ hφ.1 _ (normOfPlaceUnder F P) (hfr φ hφ).1 (by rw [(hfr φ hφ).2.1]; simp)
  apply Polynomial.map_injective _ (IsFractionRing.injective (Ol l) (Ql l))
  rw [← Matrix.charpoly_map]
  have e1 : (du ρ φ⁻¹).val.map (algebraMap (Ol l) (Ql l)) = (gen (du ρ) φ⁻¹).val := rfl
  rw [e1, hc]
  simp [TotallyRealModularity.HeckePolynomialOfCurve]
  rfl

end EllipticTateModule.DihedralAuxiliaryChoice
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Matrix Pointwise
noncomputable section
namespace EllipticTateModule
open DihedralAuxiliaryChoice

theorem auxiliaryChoices_dihedral (hCh : Chebotarev) (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hD : T.TateDeterminantCyclotomic) (hC : T.DihedralTateInducedCM) (hG : T.MonomialImageBigPersists)
    (hS : T.SplitPrimesBoundedPPart) (hI : T.AbelianInertiaImages) (hR : T.FrobeniusSqrtAndRootsOfUnity) : T.AuxiliaryChoicesOverSubfield True := auxiliaryChoices_dihedral_aux hCh hX hB hD hC hG hS hI hR

theorem setup_of (hN : T.AuxiliaryChoicesOverSubfield False) (hD' : T.AuxiliaryChoicesOverSubfield True) (hFin : T.FinalSolubleExtension) (hBr : T.MinimalModelComparison) (hS : T.SplitPrimesBoundedPPart)
    (hR : T.FrobeniusSqrtAndRootsOfUnity) (hX : T.TateModuleExistence) (hB : T.GoodReductionBasics) (hT : T.TateModuleGoodReduction) (hDU : T.DualReductionDictionary) : TotallyRealModularity.Setup := by
  intro C F _ W _ Z hF hZ
  obtain ⟨C₀, hfin⟩ := hFin
  have br := goodAt_map_iff_good_place hBr W
  obtain ⟨P₀, hP₀⟩ := Ideal.exists_maximal Zb
  have hO := (br P₀ hP₀).1
  choose! pZ hpZ hpZP using fun P (h : P ∈ Z) => @exists_prime_under P (hZ P h).1
  obtain ⟨d, δ, hdp, -, -, hδ, hsplE, -, -⟩ := hS.2 F (Z.image pZ) 0 1 hF.1
  have hδ' : δ ^ 2 = (d : Qb) := by rw [hδ]; simp
  have hF₁ : TR (F ⊔ IntermediateField.adjoin ℚ {δ}) := (hR.2.2 F d δ hF hdp.pos).2 hδ'
  obtain ⟨h, hhF, hh⟩ := idx (F := F) hδ'
  have hgF : ∀ P ∈ Z, ∀ g ∈ Gal F, ∃ a, GoodAt F (W.map (algebraMap F Qb)) (g • P) a := fun P hP g hg =>
    ⟨_, ((hB F _ hO).2 P _ (hZ P hP).1 ((br P (hZ P hP).1).2.2.1 (hZ P hP).2)).2.1 g hg⟩
  have hZ₁ : ∀ P ∈ Z ∪ Z.image (h • ·), P.IsMaximal ∧
      ∃ a, GoodAt (F ⊔ IntermediateField.adjoin ℚ {δ}) (W.map (algebraMap F Qb)) P a := by
    intro P hP
    obtain ⟨P', hP', g, hg, rfl⟩ : ∃ P' ∈ Z, ∃ g ∈ Gal F, P = g • P' := by
      rcases Finset.mem_union.1 hP with hP | hP
      · exact ⟨P, hP, 1, one_mem _, (one_smul _ _).symm⟩
      · obtain ⟨P', hP', rfl⟩ := Finset.mem_image.1 hP
        exact ⟨P', hP', h, hhF, rfl⟩
    obtain ⟨a, ha⟩ := hgF P' hP' g hg
    exact ⟨max_smul (hZ P' hP').1 g,
      (((hB F _ hO).2 _ a (max_smul (hZ P' hP').1 g) ha).2.2.2 _ le_sup_left hF₁.1).1⟩
  obtain ⟨b, hb, hbi⟩ : ∃ b, T.AuxiliaryChoicesOverSubfield b ∧
      (IsDihedralCurve (F ⊔ IntermediateField.adjoin ℚ {δ}) (W.map (algebraMap F Qb)) ↔ b) := by
    by_cases hd : IsDihedralCurve (F ⊔ IntermediateField.adjoin ℚ {δ}) (W.map (algebraMap F Qb))
    · exact ⟨True, hD', iff_true_intro hd⟩
    · exact ⟨False, hN, iff_false_intro hd⟩
  obtain ⟨l, l', i, i', F', E₀, M, A, e, ρ, ρ', θ, S, hl, hl', hTe, hPre, hF₁F', hFits⟩ :=
    hb (max C C₀) F _ _ (Z ∪ Z.image (h • ·)) hF₁ hO le_sup_left
      ⟨d, δ, Irreducible.not_isSquare hdp,
        (le_sup_right : _ ≤ F ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ δ), hδ'⟩ hbi hZ₁
  obtain ⟨K, U, hFK, hch, hKS⟩ := hfin C l l' F' E₀ M _ A ρ ρ' θ S (max_lt_iff.1 hl).2 (max_lt_iff.1 hl').2
    (max_lt_iff.1 hl).1 (max_lt_iff.1 hl').1 hPre
  refine ⟨l, l', i, i', K, E₀, U, du ρ, du ρ', (le_sup_left.trans hF₁F').trans hFK,
    er hX hBr hT hDU W hO hTe, hch, fun P hP => ⟨(hFits P (Finset.mem_union_left _ hP)).1, fun g hg => ?_⟩⟩
  obtain ⟨g₁, hg₁, P₁, hP₁, he⟩ : ∃ g₁ ∈ Gal (F ⊔ IntermediateField.adjoin ℚ {δ}),
      ∃ P₁ ∈ Z ∪ Z.image (h • ·), g • P = g₁ • P₁ := by
    rcases hh g hg with h1 | h1
    · exact ⟨g, h1, P, Finset.mem_union_left _ hP, rfl⟩
    · exact ⟨g * h⁻¹, h1, h • P, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP),
        by rw [mul_smul, inv_smul_smul]⟩
  obtain ⟨hdec, hloc, hS'⟩ := (hFits P₁ hP₁).2 g₁ hg₁
  rw [← he] at hdec hloc hS'
  have hl1 : loc F (g • P) ≤ loc (F ⊔ IntermediateField.adjoin ℚ {δ}) (g • P) :=
    le_inf inf_le_left (by
      rw [Gal_sup]
      exact le_inf inf_le_right (inf_le_left.trans (hsplE _ (Finset.mem_image_of_mem _ hP) (hpZ P hP) _
        (max_smul (hZ P hP).1 g) ((nat_smul g).2 (hpZP P hP)))))
  exact ⟨hdec, (le_inf inf_le_left (hl1.trans hloc)).trans (hKS _ hS').1, (hKS _ hS').2⟩

end EllipticTateModule
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Pointwise
noncomputable section
namespace EllipticTateModule
namespace ComplexConjugationCMFields
variable {l : ℕ} [Fact l.Prime]

theorem key {y : ℤ_[l]} (hl : l ≠ 2) (h1 : (l : ℤ_[l]) ∣ y - 1) {Q p : ℕ} (hQ : Q ≠ 0) (hp : p.Prime) (hpl : p ≠ l)
    (h : ∀ n : ℕ, ∃ b : ℕ, (l : ℤ_[l]) ^ n ∣ y ^ (Q * p ^ b) - 1) : y = 1 := by
  have pr : l.Prime := Fact.out
  have P : Prime (l : ℤ_[l]) := PadicInt.prime_p
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hQ l pr.ne_one
  by_contra hy
  have fin : FiniteMultiplicity (l : ℤ_[l]) (y - 1) := FiniteMultiplicity.of_prime_left P (sub_ne_zero.2 hy)
  obtain ⟨b, hb⟩ := h (multiplicity (l : ℤ_[l]) (y - 1) + a + 1)
  have nu : ∀ z : ℤ_[l], (l : ℤ_[l]) ∣ z - 1 → ¬ (l : ℤ_[l]) ∣ z := fun z hz h =>
    P.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub h hz))
  have hn : ¬ (l : ℤ_[l]) ∣ ((m * p ^ b : ℕ) : ℤ_[l]) := fun h => by
    have e := (PadicInt.pow_p_dvd_int_iff 1 ((m * p ^ b : ℕ) : ℤ)).1 (by simpa using h)
    have e' : l ∣ m * p ^ b := by simpa using (by exact_mod_cast e : l ^ 1 ∣ m * p ^ b)
    rcases pr.dvd_mul.1 e' with e' | e'
    · exact hm e'
    · exact hpl ((Nat.prime_dvd_prime_iff_eq pr hp).1 (pr.dvd_of_dvd_pow e')).symm
  have hz : (l : ℤ_[l]) ∣ y ^ (m * p ^ b) - 1 := h1.trans (by simpa using sub_dvd_pow_sub_pow y 1 (m * p ^ b))
  have e1 := emultiplicity_pow_sub_pow_of_prime P (x := y) (y := 1) h1 (nu y h1) hn
  have e2 := emultiplicity_pow_prime_pow_sub_pow_prime_pow (x := y ^ (m * p ^ b)) (y := 1) P
    (pr.odd_of_ne_two hl) (by simpa using hz) (nu _ hz) a
  rw [one_pow] at e1 e2
  rw [e1, show (y ^ (m * p ^ b)) ^ l ^ a = y ^ (l ^ a * m * p ^ b) by rw [← pow_mul]; congr 1; ring,
    fin.emultiplicity_eq_multiplicity] at e2
  have := pow_dvd_iff_le_emultiplicity.1 hb
  rw [e2] at this
  norm_cast at this
  omega

lemma dvd_sub_one_of_unitsToZMod_eq_one {u : ℤ_[l]ˣ} (h : um l u = 1) : (l : ℤ_[l]) ∣ (u : ℤ_[l]) - 1 := by
  have e : PadicInt.toZMod (u : ℤ_[l]) = 1 := congrArg Units.val h
  have : (u : ℤ_[l]) - 1 ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by simp [RingHom.mem_ker, e]
  rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this

theorem exP {P : Ideal Zb} (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  exact ⟨p, hp, by simpa [Ideal.mem_comap] using this⟩

theorem unr (hI : T.AbelianInertiaImages) (hl : l ≠ 2) {M : Fld} {θ : G → ℤ_[l]ˣ} (fd : FiniteDimensional ℚ M) (hc : IsContinuousPadicChar (Gal M) θ)
    {P : Ideal Zb} (hP : P.IsMaximal) (nl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P ⊓ Gal M) (h1 : um l (θ g) = 1) :
    θ g = 1 := by
  obtain ⟨p, hp, hpP⟩ := exP hP
  have hpl : p ≠ l := by rintro rfl; exact nl hpP
  have q2 : 2 ≤ normOfPlaceUnder M P := GaloisComparison.two_le_residueCard₄ fd hP
  refine Units.ext (key hl (dvd_sub_one_of_unitsToZMod_eq_one h1) (Q := normOfPlaceUnder M P - 1) (by omega) hp hpl fun n => ?_)
  have hz : ∀ u : ℤ_[l]ˣ, Units.map (PadicInt.toZModPow n).toMonoidHom u = 1 ↔ (l : ℤ_[l]) ^ n ∣ (u : ℤ_[l]) - 1 := fun u => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    exact Units.ext_iff
  obtain ⟨N, fN, hN⟩ := hc.2 n
  obtain ⟨b, hb⟩ := hI.1 M _ (fun g => Units.map (PadicInt.toZModPow n).toMonoidHom (θ g)) p P fd hp hP hpP
    ⟨fun a ha c hc' => by simp only [hc.1 a ha.2 c hc'.2, map_mul], N, fN, fun g' h' => (hz _).2 (hN g' ⟨h'.1.2, h'.2⟩)⟩ g hg
  refine ⟨b, ?_⟩
  rw [← map_pow] at hb
  simpa using (hz _).1 hb

def th (θ : G → ℤ_[l]ˣ) (g : G) : (Ol l)ˣ := Units.map (zO l).toMonoidHom (θ g)⁻¹

lemma th_hom {H : Subgroup G} {θ : G → ℤ_[l]ˣ} (h : IsHom H θ) : IsHom H (th θ) := fun a ha b hb => by
  simp only [th, h a ha b hb, mul_inv, map_mul]

lemma th_cont {M : Fld} {θ : G → ℤ_[l]ˣ} (hc : IsContinuousPadicChar (Gal M) θ) :
    ContinuousOn (fun g => ((th θ g : Ol l) : Ql l)) (Gal M) := by
  intro b hb
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show ‖(l : ℤ_[l])‖ < 1 by
    rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt))
  obtain ⟨N, fN, hN⟩ := hc.2 n
  have op : IsOpen {g : G | b⁻¹ * g ∈ Gal N} := (isOpen_Gal N).preimage (continuous_const.mul continuous_id)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (op.mem_nhds (by simp [one_mem])), self_mem_nhdsWithin] with g h1 h2
  obtain ⟨y, hy⟩ := hN _ ⟨(Gal M).mul_mem ((Gal M).inv_mem hb) h2, h1⟩
  have e := hc.1 b hb _ ((Gal M).mul_mem ((Gal M).inv_mem hb) h2)
  rw [mul_inv_cancel_left] at e
  have w : (((θ g)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) - ((θ b)⁻¹ : ℤ_[l]ˣ) =
      (l : ℤ_[l]) ^ n * (-((θ b)⁻¹ : ℤ_[l]ˣ) * ((θ (b⁻¹ * g))⁻¹ : ℤ_[l]ˣ) * y) := by
    rw [e, mul_inv]
    have u : (((θ (b⁻¹ * g))⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * (θ (b⁻¹ * g) : ℤ_[l]) = 1 := by simp
    push_cast
    linear_combination (-((θ b)⁻¹ : ℤ_[l]ˣ) * ((θ (b⁻¹ * g))⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * hy + ((θ b)⁻¹ : ℤ_[l]ˣ) * u
  have d : dist ((th θ g : Ol l) : Ql l) ((th θ b : Ol l) : Ql l) = ‖(((θ g)⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) - ((θ b)⁻¹ : ℤ_[l]ˣ)‖ := by
    rw [dist_eq_norm]
    refine (congrArg norm (map_sub (algebraMap ℚ_[l] (Ql l)) _ _).symm |>.trans ?_)
    rw [norm_algebraMap']
    rfl
  rw [d, w, norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans_lt hn

lemma padicCyclotomic_mul₂ (a b : G) : ez l (a * b) = ez l a * ez l b :=
  map_mul (cyclotomicCharacter Qb l) a.toRingEquiv b.toRingEquiv

lemma ez_eq_neg_one_of_Cc {c : G} (h : IsComplexConjugation₄ c) : ez l c = -1 := by
  have := AutomorphicRepresentationsGL.La.cyclotomic_complexConjugation (l := l) (c := c) h
  exact Units.ext (Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective (this.trans (by simp))))

lemma complexConjugation_mem_gal_of_totallyReal {K : Fld} (hK : TR K) {c : G} (h : IsComplexConjugation₄ c) : c ∈ Gal K := by
  obtain ⟨φ, hφ⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ?_
  have := hK.2
  have := hK.1
  rw [hφ]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp K.val.toRingHom)) ⟨x, hx⟩

end ComplexConjugationCMFields
end EllipticTateModule
end
end
