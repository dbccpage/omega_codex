import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.AdelicIdempotents
import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.GoodPlaces
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.HermitianMatricesLocalRing
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.PointsWithModels
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModelExistence
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace TwistedShimuraGeometry.TwistedShimuraModel
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PointsWithModels
export _root_.UnitaryShimuraModels.PointsWithModels (proper_of)
open AbS
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup

section ow
variable {k : Fld} [NumberField k] (w : HeightOneSpectrum (𝓞 k))
end ow


variable {c : TwistedCommonSetting} {T : TwistedShimuraCohomology.Tower c.C c.I} (L : ShimuraTowerIdentification c T)
def IsPointCompatibleIso {s₀ : 𝓞 c.k →+* c.k} {i : Lev c.D} (S : Sh i s₀) (e : T.S (c.b.K i) ≅ S.X) : Prop :=
  e.hom ≫ S.f = T.f _ ∧ ∀ p u, IsImageAtLevel₂ i p u → (T.pt (c.b.K i) (L.cls p)).1 ≫ e.hom ≫ S.c = S.pt (algebraMap c.k Qb) u
theorem iso_ex {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _) {i : Lev c.D} (S : Sh i s₀) : ∃ e, IsPointCompatibleIso L S e := by
  subst hs; exact L.iso i S
include L in
theorem smK (i : Lev c.D) : T.sm (c.b.K i) := (L.sm _).2 ⟨i, 1, by ext; simp [cj]⟩
theorem mem_K {i : Lev c.D} {a : c.D.G} : c.b.eG a ∈ c.b.K i ↔ a ∈ i.K :=
  Subgroup.mem_map_iff_mem c.b.eG.injective

theorem exists_heckeMap_eq_transition (gf : GenFib) (hm : HeckeMap) (gl : Glue) (en : Entry) {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _)
    {i j : Lev c.D} (Sj : Sh j s₀) (Si : Sh i s₀) {ej ei} (hj : IsPointCompatibleIso L Sj ej) (hi : IsPointCompatibleIso L Si ei)
    (g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup c.B c.C) (h₁ h₂ h₃) : ∃ a, IsHeckeMap₂ Sj Si (c.b.eG.symm g) a ∧ IsFinite a ∧ Etale a ∧
      ej.hom ≫ a = T.t g (c.b.K j) (c.b.K i) h₁ h₂ h₃ ≫ ei.hom := by
  subst hs
  obtain ⟨δ, rfl⟩ := c.b.eG.surjective g
  have inj : Function.Injective (algebraMap (𝓞 c.k) c.k) := RingOfIntegers.coe_injective
  have pr : ∀ (i : Lev c.D) (S : Sh i (algebraMap (𝓞 c.k) c.k)), IsProper S.f :=
    fun i S => proper_of (gf c _ _ inj i S)
  obtain ⟨a, a1, a2, a3, -⟩ := hm _ c.D _ _ inj pr j i δ Sj Si fun a ha => by
    have := h₃ _ (mem_K.2 ha)
    rwa [← map_inv, ← map_mul, ← map_mul, mem_K] at this
  rw [MulEquiv.symm_apply_apply]
  refine ⟨a, a1, a2, a3, ?_⟩
  rw [← Iso.eq_inv_comp]
  haveI := pr _ Sj
  haveI := pr _ Si
  haveI := Sj.red
  haveI := Si.cl
  refine (gl c.k Qb (algebraMap _ _) _ _ Sj.f Si.f).1 inferInstance _ _ a1.1 ?_ fun x hx => ?_
  · rw [Category.assoc, Category.assoc, hi.1, T.t_over, ← hj.1, Iso.inv_hom_id_assoc]
  · obtain ⟨y, hy⟩ := T.pt_surj _ h₁ ⟨x ≫ ej.inv, by rw [← hj.1, Category.assoc, Iso.inv_hom_id_assoc]; exact hx⟩
    obtain ⟨p, rfl⟩ := L.surj y
    obtain ⟨p', hp'⟩ := L.surj (T.act (L.cls p) (c.b.eG δ))
    obtain ⟨u, hu⟩ := en _ c.D _ _ j p
    obtain ⟨u', hu'⟩ := en _ c.D _ _ i p'
    have e1 : (T.pt (c.b.K j) (L.cls p)).1 = x ≫ ej.inv := congrArg Subtype.val hy
    have e2 := hj.2 p u hu
    rw [e1, Category.assoc, Iso.inv_hom_id_assoc] at e2
    have e3 := a1.2 Qb _ p p' u u' x ((L.rel _ _ _).1 hp') hu hu' e2
    rw [← cancel_mono Si.c, Category.assoc, e3, ← hi.2 p' u' hu', hp', ← T.pt_t _ _ _ h₁ h₂ h₃, e1]
    simp

theorem conj_iso {K' : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup c.B c.C)} (h₁ : T.sm K') : ∃ (j : Lev c.D) (h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup c.B c.C)
    (ε : T.S K' ≅ T.S (c.b.K j)), ε.hom ≫ T.f _ = T.f _ ∧ ∀ g K h₂ h₃, ∃ h₄,
      ε.hom ≫ T.t (h⁻¹ * g) _ K (smK L j) h₂ h₄ = T.t g K' K h₁ h₂ h₃ := by
  obtain ⟨j, h, rfl⟩ := (L.sm _).1 h₁
  have m1 : ∀ a ∈ cj h (c.b.K j), h⁻¹ * a * h ∈ c.b.K j := by
    rintro _ ⟨a, ha, rfl⟩; simpa [mul_assoc] using ha
  have m2 : ∀ a ∈ c.b.K j, h⁻¹⁻¹ * a * h⁻¹ ∈ cj h (c.b.K j) := fun a ha => ⟨a, ha, by simp⟩
  refine ⟨j, h, ⟨T.t h _ _ h₁ (smK L j) m1, T.t h⁻¹ _ _ (smK L j) h₁ m2, ?_, ?_⟩, T.t_over _ _ _ _ _ _,
    fun g K h₂ h₃ => ⟨fun a ha => ?_, ?_⟩⟩
  · rw [T.t_comp _ _ _ _ _ _ _ _ _ _ (by simp), T.t_mem _ _ _ _ (by simp)]
  · rw [T.t_comp _ _ _ _ _ _ _ _ _ _ (by simp), T.t_mem _ _ _ _ (by simp)]
  · have := h₃ _ (m2 a ha)
    simpa [mul_assoc] using this
  · rw [T.t_comp _ _ _ _ _ _ _ _ _ _ (by simpa using h₃)]
    congr 1; simp
end TwistedShimuraGeometry.TwistedShimuraModel

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (E_tend Eid adjoint_smul mul_cen integerToAdele trA_smul v_mem_pow val_zero)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

def AdelicLattice : AddSubgroup (Ad k ⊗[k] B) where
  carrier := {x | b.eV.symm x ∈ D.Λ}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by simpa using D.Λ.add_mem hx hy
  neg_mem' {x} hx := by simpa using D.Λ.neg_mem hx

theorem mem_Lh' {x} : x ∈ AdelicLattice b ↔ b.eV.symm x ∈ D.Λ := Iff.rfl
theorem mem_adelicLattice_iff (y : D.V) : b.eV y ∈ AdelicLattice b ↔ y ∈ D.Λ := by simp [mem_Lh']
theorem coe_adelicLattice : (AdelicLattice b : Set (Ad k ⊗[k] B)) = b.eV '' D.Λ := by
  ext x; constructor
  · intro h; exact ⟨b.eV.symm x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; exact (mem_adelicLattice_iff b y).2 hy
theorem isOpen_adelicLattice : IsOpen (AdelicLattice b : Set (Ad k ⊗[k] B)) := by rw [coe_adelicLattice]; exact b.Λ_open
theorem isCompact_adelicLattice : IsCompact (AdelicLattice b : Set (Ad k ⊗[k] B)) := by rw [coe_adelicLattice]; exact b.Λ_cpt
theorem isClosed_adelicLattice : IsClosed (AdelicLattice b : Set (Ad k ⊗[k] B)) := (isCompact_adelicLattice b).isClosed


def Act (a : Ad k) : Prop := ∀ x ∈ AdelicLattice b, a • x ∈ AdelicLattice b


theorem act_integerToAdele (z : D.Z) : Act b (integerToAdele (D.τ z)) := fun x hx => by
  have h2 := (mem_adelicLattice_iff b _).2 (D.Λ.smul_mem (z : D.O) hx)
  rw [b.eV_lin, AddEquiv.apply_symm_apply, b.orderEmbedding_center, mul_cen] at h2
  exact h2

theorem act_one : Act b 1 := fun x hx => by simpa using hx
theorem act_mul {a c : Ad k} (ha : Act b a) (hc : Act b c) : Act b (a * c) := fun x hx => by
  rw [mul_smul]; exact ha _ (hc _ hx)
theorem act_sub {a c : Ad k} (ha : Act b a) (hc : Act b c) : Act b (a - c) := fun x hx => by
  rw [sub_smul]; exact sub_mem (ha _ hx) (hc _ hx)
theorem act_pow {a : Ad k} (ha : Act b a) (n : ℕ) : Act b (a ^ n) := by
  induction n with
  | zero => simpa using act_one b
  | succ n h => rw [pow_succ]; exact act_mul b h ha

theorem act_lim {f : ℕ → Ad k} {a : Ad k} (h : Tendsto f atTop (𝓝 a)) {x : Ad k ⊗[k] B}
    (hx : ∀ᶠ n in atTop, f n • x ∈ AdelicLattice b) : a • x ∈ AdelicLattice b :=
  (isClosed_adelicLattice b).mem_of_tendsto (h.smul_const x) hx

theorem E_pow (z : D.Z) (j : ℕ) {x : Ad k ⊗[k] B} (h : integerToAdele (D.τ z) ^ j • x ∈ AdelicLattice b) :
    Eid (D.τ z) • x ∈ AdelicLattice b := by
  refine act_lim b (E_tend _) ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  have h1 : j ≤ n ! := hn.trans (Nat.self_le_factorial n)
  rw [← Nat.sub_add_cancel h1, pow_add, mul_smul]
  exact act_pow b (act_integerToAdele b z) _ _ h

theorem E_act (z : D.Z) : Act b (Eid (D.τ z)) := fun x hx => E_pow b z 0 (by simpa using hx)


theorem eq_zero_of_divisible_adelicLattice {x : Ad k ⊗[k] B} (h : ∀ n : ℕ, 0 < n → ∃ y ∈ AdelicLattice b, x = n • y) : x = 0 := by
  let e := Module.finBasis k B
  obtain ⟨M, hM, hMs⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (isCompact_adelicLattice b)
  refine (e.baseChange (Ad k)).ext_elem fun i => ?_
  rw [map_zero, Finsupp.zero_apply]
  refine FiniteAdeleRing.ext _ fun u => ?_
  obtain ⟨p, hp, hpu⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.ex_prime u
  have : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
  have key : ((M : Ew k u) * ((e.baseChange (Ad k)).repr x i) u) = 0 := by
    refine val_zero fun n => ?_
    obtain ⟨y, hy, hxy⟩ := h (p ^ n) (pow_pos hp.pos n)
    have h1 := hMs y hy i
    have hs : ∀ (m : ℕ) (r : Ad k), (m • r) u = (m : Ew k u) * r u := fun m r => by
      rw [nsmul_eq_mul, ad_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply]
    have hr : ∀ (m : ℕ) (y : Ad k ⊗[k] B), ((e.baseChange (Ad k)).repr (m • y)) i =
        m • ((e.baseChange (Ad k)).repr y) i := fun m y => by
      rw [map_nsmul, Finsupp.smul_apply]
    have h2 : (M : Ew k u) * ((e.baseChange (Ad k)).repr x i) u =
        ((p ^ n : ℕ) : Ew k u) * ((e.baseChange (Ad k)).repr (M • y) i) u := by
      rw [hxy, hr, hs, hr, hs]; ring
    have h3 : Valued.v ((p ^ n : ℕ) : Ew k u) ≤ WithZero.exp (-(n : ℤ)) := by
      have := v_mem_pow (u := u) (x := (p : 𝓞 k) ^ n) (m := n) (Ideal.pow_mem_pow hpu n)
      simpa using this
    rw [h2, map_mul]
    calc _ ≤ WithZero.exp (-(n : ℤ)) * 1 := mul_le_mul' h3 (h1 u)
      _ = _ := mul_one _
  rcases mul_eq_zero.1 key with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hM.ne')
  · exact h0

theorem add_zero' (f : (Ad k ⊗[k] B) →+ (Ad k ⊗[k] B)) (h : ∀ y, f y ∈ AdelicLattice b) (y) : f y = 0 :=
  eq_zero_of_divisible_adelicLattice b fun n hn => ⟨f (((n : k)⁻¹) • y), h _, by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]⟩

def AdelicTraceForm (x x' : Ad k ⊗[k] B) : Ad k := algebraMap k (Ad k) b.ξ * UnitaryShimuraModels.trA ((1 ⊗ₜ[k] (C.b0 : B)) * dg C x * x')
def TorsionValuedForm (x x' : Ad k ⊗[k] B) : UnitaryShimuraModels.RatModInt := b.χ (AdelicTraceForm b x x')

theorem Ps_eV (y y' : D.V) : TorsionValuedForm b (b.eV y) (b.eV y') = D.ψ y y' := (b.ψ_eq y y').symm


theorem Ps_sub_right (x x' x'' : Ad k ⊗[k] B) : TorsionValuedForm b x (x' - x'') = TorsionValuedForm b x x' - TorsionValuedForm b x x'' := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  obtain ⟨y'', rfl⟩ := b.eV.surjective x''
  simp only [← map_sub, Ps_eV b]

theorem Ps_skew (x x' : Ad k ⊗[k] B) : TorsionValuedForm b x x' = -TorsionValuedForm b x' x := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  simp only [Ps_eV b]; exact D.ψ_skew _ _

theorem Ps_adj (h x x' : Ad k ⊗[k] B) : TorsionValuedForm b (h * x) x' = TorsionValuedForm b x (dg C h * x') := by
  simp [TorsionValuedForm, AdelicTraceForm, twistedAdjoint_mul, mul_assoc]


theorem Ps_smul (a : Ad k) (x x' : Ad k ⊗[k] B) : TorsionValuedForm b (a • x) x' = TorsionValuedForm b x (C.c a • x') := by
  simp [TorsionValuedForm, AdelicTraceForm, twistedAdjoint_smul]


theorem adelicTraceForm_smul_right (a : Ad k) (x x' : Ad k ⊗[k] B) : AdelicTraceForm b x (a • x') = a * AdelicTraceForm b x x' := by
  simp only [AdelicTraceForm, mul_smul_comm, trA_smul]; ring

theorem adelicTraceForm_smul_left (a : Ad k) (x x' : Ad k ⊗[k] B) : AdelicTraceForm b (a • x) x' = C.c a * AdelicTraceForm b x x' := by
  simp only [AdelicTraceForm, twistedAdjoint_smul, mul_smul_comm, smul_mul_assoc, trA_smul]; ring

theorem perf {x : Ad k ⊗[k] B} : x ∈ AdelicLattice b ↔ ∀ x' ∈ AdelicLattice b, TorsionValuedForm b x x' = 0 := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  rw [mem_adelicLattice_iff b, D.perf]
  constructor
  · intro h x' hx'
    obtain ⟨y', rfl⟩ := b.eV.surjective x'
    rw [Ps_eV b]; exact h _ ((mem_adelicLattice_iff b _).1 hx')
  · intro h y' hy'
    rw [← Ps_eV b]; exact h _ ((mem_adelicLattice_iff b _).2 hy')

theorem perf' {x : Ad k ⊗[k] B} (h : ∀ x' ∈ AdelicLattice b, TorsionValuedForm b x' x = 0) : x ∈ AdelicLattice b :=
  (perf b).2 fun x' hx' => by rw [Ps_skew, h _ hx', neg_zero]


end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)





theorem eventually_smul_mem_of_tendsto_zero {f : ℕ → Ad k} (hf : Tendsto f atTop (𝓝 0)) {S : Set (Ad k ⊗[k] B)} (hS : S ∈ 𝓝 0) :
    ∀ᶠ n in atTop, ∀ y ∈ AdelicLattice b, f n • y ∈ S := by
  have : ∀ᶠ a in 𝓝 (0 : Ad k), ∀ y ∈ AdelicLattice b, a • y ∈ S :=
    (isCompact_adelicLattice b).eventually_forall_of_forall_eventually fun y _ => by
      have hc := (continuous_smul (M := Ad k) (X := Ad k ⊗[k] B)).tendsto (0, y)
      exact hc.eventually (by simpa using hS)
  exact hf this

theorem exM : ∃ M : ℕ, 0 < M ∧ M • (1 : Ad k ⊗[k] B) ∈ AdelicLattice b := by
  obtain ⟨n, hn, h⟩ := D.tors (b.eV.symm 1)
  exact ⟨n, hn, by simpa [map_nsmul] using (mem_adelicLattice_iff b _).2 h⟩

abbrev gv (g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : Ad k ⊗[k] B := (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
theorem adelicValue_mul (g h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : gv (g * h) = gv g * gv h := rfl
theorem adelicValue_one : gv (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) = 1 := rfl
theorem adelicValue_inv_mul (g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : gv g⁻¹ * gv g = 1 := by rw [← adelicValue_mul, inv_mul_cancel, adelicValue_one]
theorem adelicValue_mul_inv (g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : gv g * gv g⁻¹ = 1 := by rw [← adelicValue_mul, mul_inv_cancel, adelicValue_one]
theorem continuous_adelicValue : Continuous (gv : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C → Ad k ⊗[k] B) :=
  Units.continuous_val.comp continuous_subtype_val
theorem continuous_adelicValue_inv : Continuous (fun g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C => gv g⁻¹) := continuous_adelicValue.comp continuous_inv

theorem smul_eq_adelicValue_mul (δ : D.G) (y : D.V) : b.eV (δ • y) = gv (b.eG δ) * b.eV y := b.groupEquiv_smul δ y
theorem act_gv' (δ : D.G) (y : D.V) : b.eV (δ⁻¹ • y) = gv (b.eG δ)⁻¹ * b.eV y := by
  rw [smul_eq_adelicValue_mul b, map_inv]

def TwistedStabilisesAdelicLattice (g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) : Prop := (∀ x ∈ AdelicLattice b, gv g * x ∈ AdelicLattice b) ∧ ∀ x ∈ AdelicLattice b, gv g⁻¹ * x ∈ AdelicLattice b

theorem stab_iff (δ : D.G) : (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ↔ TwistedStabilisesAdelicLattice b (b.eG δ) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, rfl⟩ := b.eV.surjective x
      rw [← smul_eq_adelicValue_mul b, mem_adelicLattice_iff b, h]; exact (mem_adelicLattice_iff b _).1 hx
    · obtain ⟨y, rfl⟩ := b.eV.surjective x
      rw [← act_gv' b, mem_adelicLattice_iff b, ← h, smul_inv_smul]; exact (mem_adelicLattice_iff b _).1 hx
  · rintro ⟨h1, h2⟩ y
    constructor
    · intro hy
      have := h2 _ ((mem_adelicLattice_iff b _).2 hy)
      rwa [← act_gv' b, inv_smul_smul, mem_adelicLattice_iff b] at this
    · intro hy
      have := h1 _ ((mem_adelicLattice_iff b _).2 hy)
      rwa [← smul_eq_adelicValue_mul b, mem_adelicLattice_iff b] at this

theorem TwistedStabilisesAdelicLattice.inv {g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (h : TwistedStabilisesAdelicLattice b g) : TwistedStabilisesAdelicLattice b g⁻¹ := ⟨h.2, by simpa using h.1⟩
theorem TwistedStabilisesAdelicLattice.mul {g g' : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C} (h : TwistedStabilisesAdelicLattice b g) (h' : TwistedStabilisesAdelicLattice b g') : TwistedStabilisesAdelicLattice b (g * g') :=
  ⟨fun x hx => by rw [adelicValue_mul, mul_assoc]; exact h.1 _ (h'.1 _ hx),
   fun x hx => by rw [mul_inv_rev, adelicValue_mul, mul_assoc]; exact h'.2 _ (h.2 _ hx)⟩

def LevelFixedPoints (i : UnitaryShimuraModels.Lev D) : Set (Ad k ⊗[k] B) := b.eV '' {y | UnitaryShimuraModels.Lev.Pts i y}

theorem finite_levelFixedPoints (i : UnitaryShimuraModels.Lev D) : (LevelFixedPoints b i).Finite := by
  refine Set.Finite.image _ ?_
  have : {y | UnitaryShimuraModels.Lev.Pts i y} = Set.range (fun j => (i.n : ℚ)⁻¹ • D.e j) ∪ Set.range i.x := by
    ext y; simp [UnitaryShimuraModels.Lev.Pts, eq_comm]
  rw [this]
  exact (Set.finite_range _).union (Set.finite_range _)

theorem mem_K (i : UnitaryShimuraModels.Lev D) (g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) :
    g ∈ b.K i ↔ TwistedStabilisesAdelicLattice b g ∧ ∀ q ∈ LevelFixedPoints b i, gv g * q - q ∈ AdelicLattice b := by
  constructor
  · rintro ⟨δ, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨(stab_iff b δ).1 h1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change gv (b.eG δ) * b.eV y - b.eV y ∈ AdelicLattice b
    rw [← smul_eq_adelicValue_mul b, ← map_sub, mem_adelicLattice_iff b]
    rcases hy with ⟨j, rfl⟩ | ⟨s, rfl⟩
    · exact h2 j
    · exact h3 s
  · rintro ⟨h1, h2⟩
    refine ⟨b.eG.symm g, ⟨?_, fun j => ?_, fun s => ?_⟩, by simp⟩
    · rw [stab_iff b]; simpa using h1
    · have := h2 _ ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
      rw [← mem_adelicLattice_iff b, map_sub, smul_eq_adelicValue_mul b]; simpa using this
    · have := h2 _ ⟨_, Or.inr ⟨s, rfl⟩, rfl⟩
      rw [← mem_adelicLattice_iff b, map_sub, smul_eq_adelicValue_mul b]; simpa using this

theorem sub_one_mul_mem_adelicLattice_nhds_one {Q : Set (Ad k ⊗[k] B)} (hQ : IsCompact Q) : {h | ∀ q ∈ Q, (h - 1) * q ∈ AdelicLattice b} ∈ 𝓝 (1 : Ad k ⊗[k] B) :=
  hQ.eventually_forall_of_forall_eventually fun q _ => by
    have hc : Continuous fun z : (Ad k ⊗[k] B) × (Ad k ⊗[k] B) => (z.1 - 1) * z.2 := by fun_prop
    exact (hc.tendsto (1, q)).eventually ((isOpen_adelicLattice b).mem_nhds (by simp))

theorem K_open (i : UnitaryShimuraModels.Lev D) : IsOpen (b.K i : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) := by
  refine Subgroup.isOpen_of_mem_nhds (b.K i) (g := 1) ?_
  have T := sub_one_mul_mem_adelicLattice_nhds_one b ((isCompact_adelicLattice b).union (finite_levelFixedPoints b i).isCompact)
  have h1 := continuous_adelicValue.continuousAt.preimage_mem_nhds (x := (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) T
  have h2 := continuous_adelicValue_inv.continuousAt.preimage_mem_nhds (x := (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) (by rw [inv_one, adelicValue_one]; exact T)
  filter_upwards [h1, h2] with g a1 a2
  have e : ∀ (h x : Ad k ⊗[k] B), h * x = (h - 1) * x + x := fun h x => by rw [sub_mul, one_mul, sub_add_cancel]
  rw [SetLike.mem_coe, mem_K b]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun q hq => ?_⟩
  · rw [e]; exact add_mem (a1 x (Or.inl hx)) hx
  · rw [e]; exact add_mem (a2 x (Or.inl hx)) hx
  · have := a1 q (Or.inr hq)
    rw [sub_mul, one_mul] at this; exact this

end TwistedShimuraGeometry.Bd

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (K_tor RationalAdelicScalars isClosed_QS lvN nat_tend nsmul_cancel similitude_mul_eq_one_of_inverse)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

theorem similitude_mul_similitude_inv_eq_one {h h' : Ad k ⊗[k] B} (h1 : h * h' = 1) (h2 : h' * h = 1) {ν ν' : Ad k}
    (e : dg C h * h = ν ⊗ₜ[k] (1 : B)) (e' : dg C h' * h' = ν' ⊗ₜ[k] (1 : B)) : ν * ν' = 1 :=
  @_root_.UnitaryShimuraModels.Bd.similitude_mul_eq_one_of_inverse k _ _ B _ _ (twistedAdjointStarRing C) (smT C) _ (C : AdConj k) h h' h1 h2 ν ν' e e'

theorem K_cpt (i : UnitaryShimuraModels.Lev D) : IsCompact (b.K i : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) := by
  have hI : Topology.IsInducing (fun x : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C => (gv x, gv x⁻¹)) := TwistedShimuraCohomology.TwistedSimilitudeGroup.isInd
  rw [hI.isCompact_iff]
  obtain ⟨M, hM, hMl⟩ := exM b
  let Q₁ : Set (Ad k ⊗[k] B) := (fun x => ((M : k)⁻¹) • x) '' (AdelicLattice b : Set (Ad k ⊗[k] B))
  have hQ₁ : IsCompact Q₁ := (isCompact_adelicLattice b).image (by
    have : (fun x : Ad k ⊗[k] B => ((M : k)⁻¹) • x) = fun x => algebraMap k (Ad k) ((M : k)⁻¹) • x := by
      ext x; rw [algebraMap_smul]
    rw [this]; fun_prop)
  have sub₁ : ∀ h : Ad k ⊗[k] B, (∀ x ∈ AdelicLattice b, h * x ∈ AdelicLattice b) → h ∈ Q₁ := fun h hh => by
    refine ⟨M • h, ?_, ?_⟩
    · have := hh _ hMl
      rw [mul_smul_comm, mul_one] at this; exact this
    · simp only [← Nat.cast_smul_eq_nsmul k, smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]
  let Cl : Set ((Ad k ⊗[k] B) × (Ad k ⊗[k] B)) := {p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1} ∩
    {p | dg C p.1 * p.1 ∈ RationalAdelicScalars k B} ∩ {p | dg C p.2 * p.2 ∈ RationalAdelicScalars k B} ∩
    {p | ∀ x ∈ AdelicLattice b, p.1 * x ∈ AdelicLattice b} ∩ {p | ∀ x ∈ AdelicLattice b, p.2 * x ∈ AdelicLattice b} ∩
    {p | ∀ q ∈ LevelFixedPoints b i, p.1 * q - q ∈ AdelicLattice b}
  have hdag := cont_groupAlgebraAdjoint_t (B := B) C
  have hCl : IsClosed Cl := by
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
      (isClosed_eq (by fun_prop) continuous_const) (isClosed_eq (by fun_prop) continuous_const))
      (isClosed_QS.preimage ?_)) (isClosed_QS.preimage ?_)) ?_) ?_) ?_
    · exact (hdag.comp continuous_fst).mul continuous_fst
    · exact (hdag.comp continuous_snd).mul continuous_snd
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => (isClosed_adelicLattice b).preimage (by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => (isClosed_adelicLattice b).preimage (by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => (isClosed_adelicLattice b).preimage (by fun_prop)
  have hEq : (fun x : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C => (gv x, gv x⁻¹)) '' (b.K i : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) = Cl := by
    ext p; constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_K b i g).1 hg
      obtain ⟨ν, hν⟩ := TwistedShimuraCohomology.TwistedSimilitudeGroup.mem_twistedSimilitudeGroup.1 g.2
      obtain ⟨ν', hν'⟩ := TwistedShimuraCohomology.TwistedSimilitudeGroup.mem_twistedSimilitudeGroup.1 (g⁻¹).2
      exact ⟨⟨⟨⟨⟨⟨adelicValue_mul_inv g, adelicValue_inv_mul g⟩, ⟨_, (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2, hν⟩⟩, ⟨_, (ν' : UnitarySimilitudeShimura.RationalFiniteAdeles k).2, hν'⟩⟩, h1⟩, h2⟩, h3⟩
    · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, ⟨ν, hν, e⟩⟩, ⟨ν', hν', e'⟩⟩, a1⟩, a2⟩, a3⟩
      have hu := similitude_mul_similitude_inv_eq_one h1 h2 e e'
      let νu : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ := ⟨⟨ν, hν⟩, ⟨ν', hν'⟩, Subtype.ext hu, Subtype.ext (by rw [mul_comm] at hu; exact hu)⟩
      let x : UnitaryTraceComparison.FiniteAdelicUnits k B := ⟨p.1, p.2, h1, h2⟩
      let g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C := ⟨x, TwistedShimuraCohomology.TwistedSimilitudeGroup.mem_twistedSimilitudeGroup.2 ⟨νu, e⟩⟩
      refine ⟨g, ?_, rfl⟩
      rw [SetLike.mem_coe, mem_K b]
      exact ⟨⟨a1, a2⟩, a3⟩
  rw [hEq]
  refine (hQ₁.prod hQ₁).of_isClosed_subset hCl ?_
  rintro p ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, a1⟩, a2⟩, -⟩
  exact ⟨sub₁ _ a1, sub₁ _ a2⟩

theorem K_small (i : UnitaryShimuraModels.Lev D) {U : Subgroup (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)} (hU : IsOpen (U : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C))) :
    ∃ j : UnitaryShimuraModels.Lev D, b.K j ≤ b.K i ⊓ U ∧ ∀ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) → ∀ x ∈ j.K, a * x * a⁻¹ ∈ j.K := by
  have hI : Topology.IsInducing (fun x : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C => (gv x, gv x⁻¹)) := TwistedShimuraCohomology.TwistedSimilitudeGroup.isInd
  obtain ⟨M, hM, hMl⟩ := exM b
  have hU1 : (U : Set (TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C)) ∈ 𝓝 (1 : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) := hU.mem_nhds (one_mem U)
  rw [hI.nhds_eq_comap, Filter.mem_comap] at hU1
  obtain ⟨T, hT, hTU⟩ := hU1
  have hT' : T ∈ 𝓝 ((1 : Ad k ⊗[k] B), (1 : Ad k ⊗[k] B)) := by simpa [adelicValue_one] using hT
  obtain ⟨T₁, h₁, T₂, h₂, hTT⟩ := mem_nhds_prod_iff.1 hT'
  have hS : {y : Ad k ⊗[k] B | 1 + y ∈ T₁ ∩ T₂} ∈ 𝓝 0 := by
    have hc : Continuous fun y : Ad k ⊗[k] B => 1 + y := by fun_prop
    have h3 : (T₁ ∩ T₂) ∈ 𝓝 ((fun y : Ad k ⊗[k] B => 1 + y) 0) := by
      simp only [add_zero]; exact inter_mem h₁ h₂
    exact hc.continuousAt.preimage_mem_nhds h3
  obtain ⟨n₀, hn₀⟩ := (eventually_smul_mem_of_tendsto_zero b nat_tend hS).exists
  have hi : 0 < i.n := lt_of_lt_of_le (by norm_num) i.hn
  have hn₁ : 0 < n₀ ! := Nat.factorial_pos _
  set n₁ := n₀ ! with hn₁d
  have hc : 0 < i.m := i.hm
  let N := i.n * (M * n₁ * i.m)
  have hN : 3 ≤ N := i.hn.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hN0 : 0 < N := by positivity
  let j : UnitaryShimuraModels.Lev D := lvN N hN
  have key : ∀ δ ∈ j.K, gv (b.eG δ) ∈ T₁ ∩ T₂ := fun δ hδ => by
    let y₀ := b.eV.symm (M • (1 : Ad k ⊗[k] B))
    let y₁ := ((N : ℚ)⁻¹) • y₀
    have e1 : N • y₁ = y₀ := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN0.ne'), one_smul]
    have hz : δ • y₁ - y₁ ∈ D.Λ := K_tor hδ (by change N • y₁ ∈ D.Λ; rw [e1]; exact hMl)
    have e2 : N • (δ • y₁ - y₁) = δ • y₀ - y₀ := by rw [nsmul_sub, smul_comm, e1]
    set z := b.eV (δ • y₁ - y₁) with hzd
    have hy₀ : b.eV y₀ = M • (1 : Ad k ⊗[k] B) := by simp [y₀]
    have e3 : N • z = M • gv (b.eG δ) - M • (1 : Ad k ⊗[k] B) := by
      rw [hzd, ← map_nsmul, e2, map_sub, smul_eq_adelicValue_mul b, hy₀, mul_smul_comm, mul_one]
    have e4 : M • (n₁ • ((i.n * i.m) • z)) = M • (gv (b.eG δ) - 1) := by
      rw [smul_smul, smul_smul, smul_sub, ← e3]
      congr 1
      simp only [N]; ring
    have e5 := nsmul_cancel hM e4
    have hm : (i.n * i.m) • z ∈ AdelicLattice b := nsmul_mem ((mem_adelicLattice_iff b _).2 hz) _
    have := hn₀ _ hm
    rw [Nat.cast_smul_eq_nsmul] at this
    simp only [Set.mem_setOf_eq] at this
    rw [e5] at this
    simpa using this
  refine ⟨j, fun g hg => ?_, fun a ha x hx => ?_⟩
  · obtain ⟨δ, hδ, rfl⟩ := hg
    refine ⟨⟨δ, ⟨hδ.1, fun l => K_tor hδ ?_, fun s => K_tor hδ ?_⟩, rfl⟩, ?_⟩
    · change N • ((i.n : ℚ)⁻¹ • D.e l) ∈ D.Λ
      have hq : i.n • ((i.n : ℚ)⁻¹ • D.e l) = D.e l := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hi.ne'), one_smul]
      have : N • ((i.n : ℚ)⁻¹ • D.e l) = (M * n₁ * i.m) • D.e l := by
        calc N • ((i.n : ℚ)⁻¹ • D.e l) = ((M * n₁ * i.m) * i.n) • ((i.n : ℚ)⁻¹ • D.e l) := by
              simp only [N]; rw [mul_comm]
          _ = (M * n₁ * i.m) • (i.n • ((i.n : ℚ)⁻¹ • D.e l)) := mul_smul _ _ _
          _ = _ := by rw [hq]
      rw [this]; exact nsmul_mem (D.e_mem l) _
    · change N • i.x s ∈ D.Λ
      have : N • i.x s = (i.n * (M * n₁)) • (i.m • i.x s) := by rw [smul_smul]; simp only [N]; ring_nf
      rw [this]; exact nsmul_mem (i.hx s) _
    · have a1 := (key δ hδ).1
      have a2 := (key _ (inv_mem hδ)).2
      rw [map_inv] at a2
      exact hTU (hTT ⟨a1, a2⟩)
  · have ha' : ∀ y, a⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by rw [← ha, smul_inv_smul]
    refine ⟨fun y => ?_, fun l => ?_, fun s => s.elim0⟩
    · rw [mul_smul, mul_smul, ha, hx.1, ha']
    · set q := (N : ℚ)⁻¹ • D.e l with hq
      have e1 : N • q = D.e l := by
        rw [hq, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN0.ne'), one_smul]
      have h1 : x • a⁻¹ • q - a⁻¹ • q ∈ D.Λ := K_tor hx (by
        change N • a⁻¹ • q ∈ D.Λ
        rw [smul_comm, e1, ha']; exact D.e_mem l)
      have h2 := (ha _).2 h1
      rw [smul_sub, smul_inv_smul] at h2
      change (a * x * a⁻¹) • q - q ∈ D.Λ
      rwa [mul_smul, mul_smul]

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (IsIntegerLimit c_rat t1_smul isIntegerLimit_of_valued_le_one)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

theorem chi_surj : Function.Surjective b.χ := fun x => by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd : (Module.finrank ℚ k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨algebraMap k (Ad k) (algebraMap ℚ k (r / Module.finrank ℚ k)), ?_⟩
  rw [b.χ_rat, Algebra.trace_algebraMap]
  simp only [nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd]

theorem character_mul_eq_zero_of_profiniteInt₂ {ε : Ad k} (hε : IsIntegerLimit ε) {a : Ad k} (ha : b.χ a = 0) : b.χ (ε * a) = 0 := by
  obtain ⟨N, hN, hNa⟩ := den_ad a
  obtain ⟨m, r, hr, e⟩ := hε N hN
  have e1 : ε * a = m • a + r * (N • a) := by
    have : ε = (m : Ad k) + (N : Ad k) * r := by rw [← e]; ring
    rw [this, zsmul_eq_mul, nsmul_eq_mul]; ring
  rw [e1, map_add, map_zsmul, ha, smul_zero, zero_add]
  exact b.χ_int _ (mul_mem hr hNa)

theorem exists_F {ε : Ad k} (hε : IsIntegerLimit ε) : ∃ F : UnitaryShimuraModels.RatModInt →+ UnitaryShimuraModels.RatModInt, ∀ a, F (b.χ a) = b.χ (ε * a) := by
  let s := Function.surjInv (chi_surj b)
  have hs : ∀ x, b.χ (s x) = x := Function.surjInv_eq _
  have h0 : ∀ a c, b.χ a = b.χ c → b.χ (ε * a) = b.χ (ε * c) := fun a c h => by
    have := character_mul_eq_zero_of_profiniteInt₂ b hε (a := a - c) (by rw [map_sub, h, sub_self])
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  refine ⟨AddMonoidHom.mk' (fun x => b.χ (ε * s x)) fun x y => ?_, fun a => h0 _ _ (hs _)⟩
  rw [← map_add, ← mul_add]
  exact h0 _ _ (by rw [map_add, hs, hs, hs])

theorem exists_u {ε ε' : Ad k} (hε : IsIntegerLimit ε) (hε' : IsIntegerLimit ε') (h : ε * ε' = 1) :
    ∃ u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt, ∀ a, b.χ (ε * a) = u (b.χ a) := by
  obtain ⟨F, hF⟩ := exists_F b hε
  obtain ⟨F', hF'⟩ := exists_F b hε'
  refine ⟨{ toFun := F, invFun := F', left_inv := fun x => ?_, right_inv := fun x => ?_, map_add' := map_add F },
    fun a => (hF a).symm⟩
  · obtain ⟨a, rfl⟩ := chi_surj b x
    rw [hF, hF', ← mul_assoc, mul_comm ε', h, one_mul]
  · obtain ⟨a, rfl⟩ := chi_surj b x
    rw [hF', hF, ← mul_assoc, h, one_mul]

theorem eV_rat (c : ℚ) (y : D.V) : b.eV (c • y) = algebraMap k (Ad k) (c : k) • b.eV y := by
  rw [algebraMap_smul]
  simpa using map_ratCast_smul b.eV ℚ k c y

theorem Ps_g (g : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C) (x x' : Ad k ⊗[k] B) :
    TorsionValuedForm b (gv g * x) (gv g * x') = TorsionValuedForm b x ((dg C (gv g) * gv g) * x') := by
  rw [Ps_adj b, mul_assoc]

theorem sim_psi {δ : D.G} {c : ℚ} {u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt} :
    (∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (c • y) y')) ↔
    ∀ x x', TorsionValuedForm b x ((dg C (gv (b.eG δ)) * gv (b.eG δ)) * x') =
      u (TorsionValuedForm b (algebraMap k (Ad k) (c : k) • x) x') := by
  constructor
  · intro h x x'
    obtain ⟨y, rfl⟩ := b.eV.surjective x
    obtain ⟨y', rfl⟩ := b.eV.surjective x'
    rw [← Ps_g b, ← smul_eq_adelicValue_mul b, ← smul_eq_adelicValue_mul b, Ps_eV b, h, ← eV_rat b, Ps_eV b]
  · intro h y y'
    rw [← Ps_eV b, smul_eq_adelicValue_mul b, smul_eq_adelicValue_mul b, Ps_g b, h, ← eV_rat b, Ps_eV b]

theorem sim_of {δ : D.G} {c : ℚ} (hc : 0 < c) (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) (hs : TwistedShimuraCohomology.Sim C (C.b0 : B) (b.eG δ).1 ν)
    (hv : ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = Valued.v (c : Ew k u)) : D.Sim δ c := by
  have hc0 : (c : ℚ) ≠ 0 := hc.ne'
  set n1 : Ad k := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hn1
  set n2 : Ad k := (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hn2
  have h12 : n1 * n2 = 1 := by
    exact congrArg Subtype.val (Units.mul_inv ν)
  have hvc : ∀ u : Pl k, Valued.v (c : Ew k u) ≠ 0 := fun u => by
    have : (c : Ew k u) ≠ 0 := by
      have : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
      exact Rat.cast_ne_zero.2 hc0
    exact (Valuation.ne_zero_iff _).2 this
  have hv2 : ∀ u : Pl k, Valued.v (n2 u) = (Valued.v (c : Ew k u))⁻¹ := fun u => by
    have h := congrArg (fun x : Ad k => Valued.v (x u)) h12
    simp only [ad_mul, map_mul, hv u] at h
    have h1 : Valued.v ((1 : Ad k) u) = 1 := map_one _
    rw [h1] at h
    exact eq_inv_of_mul_eq_one_right h
  have hε : IsIntegerLimit (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * n1) := isIntegerLimit_of_valued_le_one (mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2)
    fun u => by
      rw [ad_mul, map_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, hv u, Rat.cast_inv, map_inv₀, inv_mul_cancel₀ (hvc u)]
  have hε' : IsIntegerLimit (algebraMap k (Ad k) (c : k) * n2) := isIntegerLimit_of_valued_le_one (mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) ((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k).2)
    fun u => by
      rw [ad_mul, map_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, hv2 u, mul_inv_cancel₀ (hvc u)]
  have hcc : algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * algebraMap k (Ad k) (c : k) = 1 := by
    rw [← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hc0]; simp
  have h1 : algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * n1 * (algebraMap k (Ad k) (c : k) * n2) = 1 := by
    calc _ = (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * algebraMap k (Ad k) (c : k)) * (n1 * n2) := by ring
      _ = 1 := by rw [hcc, h12, one_mul]
  obtain ⟨u, hu⟩ := exists_u b hε hε' h1
  refine ⟨u, (sim_psi b).2 fun x x' => ?_⟩
  have e : dg C (gv (b.eG δ)) * gv (b.eG δ) = n1 ⊗ₜ[k] (1 : B) := TwistedShimuraCohomology.TwistedSimilitudeGroup.sim_iff.1 hs
  rw [e, t1_smul]
  simp only [TorsionValuedForm]
  rw [adelicTraceForm_smul_right b, adelicTraceForm_smul_left b, c_rat, ← hu]
  congr 1
  calc n1 * AdelicTraceForm b x x' = (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * algebraMap k (Ad k) (c : k)) * (n1 * AdelicTraceForm b x x') := by
        rw [hcc, one_mul]
    _ = _ := by ring

end TwistedShimuraGeometry.Bd

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (AdelicScalarRetraction Lr_cont Lr_t c_nat isClosed_finR nat_inv_mul nat_tend nsmul_cancel similitude_mul_eq_one_of_inverse sim_inv smul_one_t uN)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

theorem Ps_zsmul_right (m : ℤ) (x x' : Ad k ⊗[k] B) : TorsionValuedForm b x (m • x') = m • TorsionValuedForm b x x' := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  rw [← map_zsmul, Ps_eV b, Ps_eV b, map_zsmul]

theorem Ps_nsmul_right (m : ℕ) (x x' : Ad k ⊗[k] B) : TorsionValuedForm b x (m • x') = m • TorsionValuedForm b x x' := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  rw [← map_nsmul, Ps_eV b, Ps_eV b, map_nsmul]





theorem sim_step {δ : D.G} {c : ℚ} (hc : 0 < c) {u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt}
    (H : ∀ x x', TorsionValuedForm b x ((dg C (gv (b.eG δ)) * gv (b.eG δ)) * x') =
      u (TorsionValuedForm b (algebraMap k (Ad k) (c : k) • x) x')) (n : ℕ) :
    ∃ (m : ℤ), ∃ y ∈ AdelicLattice b, dg C (gv (b.eG δ)) * gv (b.eG δ) -
      (algebraMap k (Ad k) (c : k) * (m : Ad k)) • 1 = ((n ! : ℕ) : Ad k) • y := by
  set X := dg C (gv (b.eG δ)) * gv (b.eG δ) with hX
  obtain ⟨M, hM, hMl⟩ := exM b
  set A := algebraMap k (Ad k) (c : k) with hA
  set d₀ := c.den with hd₀
  set a₀ := c.num.toNat with ha₀
  have hd0 : 0 < d₀ := c.den_pos
  have hcd : (c : ℚ) * d₀ = a₀ := by
    have h1 : ((a₀ : ℕ) : ℤ) = c.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hc.le)
    have h2 : ((a₀ : ℕ) : ℚ) = (c.num : ℚ) := by exact_mod_cast h1
    rw [h2]; exact Rat.mul_den_eq_num c
  have hAD : A * (d₀ : Ad k) = (a₀ : Ad k) := by
    have : (algebraMap k (Ad k) ((c * d₀ : ℚ) : k)) = (a₀ : Ad k) := by rw [hcd]; simp
    rw [← this, hA]; simp
  set N := M * d₀ * n ! with hNd
  have hN : 0 < N := by have := Nat.factorial_pos n; positivity
  obtain ⟨m, hm⟩ := uN u hN
  set s : Ad k := algebraMap k (Ad k) ((N : k)⁻¹) * (M : Ad k) with hs
  have hNs : (N : Ad k) * s = M := by
    rw [hs, ← mul_assoc, mul_comm (N : Ad k), nat_inv_mul hN, one_mul]
  set x' : Ad k ⊗[k] B := s • 1 with hx'
  have hNx : N • x' ∈ AdelicLattice b := by
    rw [← Nat.cast_smul_eq_nsmul (Ad k), hx', smul_smul, hNs, Nat.cast_smul_eq_nsmul]; exact hMl
  set z := (d₀ : Ad k) • (X * x') - ((m : Ad k) * (a₀ : Ad k)) • x' with hz
  have hzL : z ∈ AdelicLattice b := perf' b fun x₁ hx₁ => by
    have ha1 : (a₀ : Ad k) • x₁ ∈ AdelicLattice b := by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx₁ _
    set t := TorsionValuedForm b ((a₀ : Ad k) • x₁) x' with ht
    have htN : N • t = 0 := by
      rw [ht, ← Ps_nsmul_right b]; exact (perf b).1 ha1 _ hNx
    have e1 : TorsionValuedForm b x₁ ((d₀ : Ad k) • (X * x')) = u t := by
      rw [← c_nat (C := C) d₀, ← Ps_smul b, H, smul_smul, hAD]
    have e3 : TorsionValuedForm b x₁ (((m : Ad k) * (a₀ : Ad k)) • x') = m • t := by
      rw [mul_smul, Int.cast_smul_eq_zsmul, Ps_zsmul_right b, ht, Ps_smul b, c_nat]
    rw [hz, Ps_sub_right b, e1, e3, hm t htN, sub_self]
  refine ⟨m, z, hzL, ?_⟩
  have e : (M * d₀) • (X - (A * (m : Ad k)) • 1) = (M * d₀) • (((n ! : ℕ) : Ad k) • z) := by
    have e6 : z = ((d₀ : Ad k) * s) • X - ((m : Ad k) * (a₀ : Ad k) * s) • (1 : Ad k ⊗[k] B) := by
      rw [hz, hx', mul_smul_comm, mul_one, smul_smul, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul (Ad k), ← Nat.cast_smul_eq_nsmul (Ad k), smul_smul]
    have e3 : (((M * d₀ : ℕ) : Ad k) * ((n ! : ℕ) : Ad k)) = (N : Ad k) := by
      rw [hNd]; push_cast; ring
    rw [e3, e6, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    have e4 : (N : Ad k) * ((d₀ : Ad k) * s) = ((M * d₀ : ℕ) : Ad k) := by
      push_cast; rw [← hNs]; ring
    have e5 : (N : Ad k) * ((m : Ad k) * (a₀ : Ad k) * s) = ((M * d₀ : ℕ) : Ad k) * (A * (m : Ad k)) := by
      push_cast; rw [← hAD, ← hNs]; ring
    rw [e4, e5]
  exact nsmul_cancel (by positivity) e

theorem sim_core {δ : D.G} {c : ℚ} (hc : 0 < c) (h : D.Sim δ c) : ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k,
    dg C (gv (b.eG δ)) * gv (b.eG δ) = ν ⊗ₜ[k] (1 : B) ∧ algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * ν ∈ finiteIntegralAdeles k := by
  obtain ⟨u, hu⟩ := h
  have H := (sim_psi b).1 hu
  set X := dg C (gv (b.eG δ)) * gv (b.eG δ) with hX
  set A := algebraMap k (Ad k) (c : k) with hA
  choose m y hy e using fun n => sim_step b hc H n
  have T : Tendsto (fun n => ((n ! : ℕ) : Ad k) • y n) atTop (𝓝 0) := fun S hS =>
    (eventually_smul_mem_of_tendsto_zero b nat_tend hS).mono fun n h => h _ (hy n)
  have T2 : Tendsto (fun n => (A * (m n : Ad k)) ⊗ₜ[k] (1 : B)) atTop (𝓝 X) := by
    have := T.const_sub X
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [← e n, sub_sub_cancel, smul_one_t]
  have T3 : Tendsto (fun n => A * (m n : Ad k)) atTop (𝓝 (AdelicScalarRetraction k B X)) := by
    have := (Lr_cont.tendsto X).comp T2
    refine this.congr fun n => ?_
    simp [Lr_t]
  have hc0 : (c : ℚ) ≠ 0 := hc.ne'
  have hcc : algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * A = 1 := by
    rw [hA, ← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hc0]; simp
  refine ⟨AdelicScalarRetraction k B X, (Subring.isClosed_topologicalClosure _).mem_of_tendsto T3
    (Eventually.of_forall fun n => mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) (intCast_mem _ _)),
    tendsto_nhds_unique T2 (((cont_tmul (1 : B)).tendsto _).comp T3), ?_⟩
  refine isClosed_finR.mem_of_tendsto (T3.const_mul _) (Eventually.of_forall fun n => ?_)
  rw [SetLike.mem_coe, ← mul_assoc, hcc, one_mul]
  exact intCast_mem _ _


theorem sim_to {δ : D.G} {c : ℚ} (hc : 0 < c) (h : D.Sim δ c) : ∃ ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ, TwistedShimuraCohomology.Sim C (C.b0 : B) (b.eG δ).1 ν ∧
    ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = Valued.v (c : Ew k u) := by
  obtain ⟨ν, hν, e, h1⟩ := sim_core b hc h
  obtain ⟨ν', hν', e', h2⟩ := sim_core b (inv_pos.2 hc) (sim_inv hc.ne' h)
  rw [map_inv] at e'
  have hu := similitude_mul_similitude_inv_eq_one (adelicValue_mul_inv (b.eG δ)) (adelicValue_inv_mul (b.eG δ)) e e'
  let νu : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ := ⟨⟨ν, hν⟩, ⟨ν', hν'⟩, Subtype.ext hu, Subtype.ext (by rw [mul_comm] at hu; exact hu)⟩
  refine ⟨νu, TwistedShimuraCohomology.TwistedSimilitudeGroup.sim_iff.2 e, fun u => ?_⟩
  have hc0 : (c : ℚ) ≠ 0 := hc.ne'
  have hvc : Valued.v (c : Ew k u) ≠ 0 := by
    have : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
    exact (Valuation.ne_zero_iff _).2 (Rat.cast_ne_zero.2 hc0)
  have hp := h1 u
  have hq := h2 u
  rw [inv_inv] at hq h2
  have hpq : (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * ν) * (algebraMap k (Ad k) (c : k) * ν') = 1 := by
    calc _ = algebraMap k (Ad k) (((c⁻¹ * c : ℚ)) : k) * (ν * ν') := by
          rw [Rat.cast_mul, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hc0, hu]; simp
  have h3 := congrArg (fun x : Ad k => Valued.v (x u)) hpq
  simp only [ad_mul (_ * _), map_mul] at h3
  have h1' : Valued.v ((1 : Ad k) u) = 1 := map_one _
  rw [h1'] at h3
  have h4 : Valued.v ((algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * ν) u) = 1 := by
    refine le_antisymm hp ?_
    calc (1 : _) = _ := h3.symm
      _ ≤ Valued.v ((algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * ν) u) * 1 := mul_le_mul_right hq _
      _ = _ := mul_one _
  rw [ad_mul, map_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, Rat.cast_inv, map_inv₀] at h4
  change Valued.v (ν u) = _
  exact (inv_mul_eq_one₀ hvc).1 h4 |>.symm

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
def OtherPlacesAvoidTwist : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] (C : AdelicConjHermitianUnit k B) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (w : Pl k) (l : Loc D w) (u : Pl k), (l.p : 𝓞 k) ∈ u.asIdeal → u ≠ w →
  D.τ (l.b₀ : D.Z) ∉ u.asIdeal
def OppositePlacesDescription : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] (C : AdelicConjHermitianUnit k B) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (w : Pl k) (l : Loc D w), UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.SplitE E₀ w →
  D.τ l.π ∈ w.asIdeal ∧ D.τ l.π' ∉ w.asIdeal ∧ (∀ u : Pl k, (l.p : 𝓞 k) ∈ u.asIdeal → (D.τ l.π ∈ u.asIdeal ↔ D.τ l.π' ∉ u.asIdeal)) ∧
  ∀ u : Pl k, TwistedShimuraCohomology.Opp E₀ w u ↔ (l.p : 𝓞 k) ∈ u.asIdeal ∧ D.τ l.π' ∈ u.asIdeal
end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (E_tend Eid Eid_eq Eid_sq Ind mul_cen integerToAdele one_sub_Ind pr_Ind_smul)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)




theorem eV_Z (z : D.Z) (y : D.V) : b.eV ((z : D.O) • y) = integerToAdele (D.τ z) • b.eV y := by
  rw [b.eV_lin, b.orderEmbedding_center, mul_cen]; rfl

theorem mem_adelicLattice_of_smul_mem (z : D.Z) {y : Ad k ⊗[k] B} (h1 : integerToAdele (D.τ z) • y ∈ AdelicLattice b)
    (h2 : ∀ u : Pl k, D.τ z ∈ u.asIdeal → pr B u y = 0) : y ∈ AdelicLattice b := by
  have h3 := E_pow b z 1 (by simpa using h1)
  have : Eid (D.τ z) • y = y := ext_localComponent₂ fun u => by
    rw [Eid_eq, pr_Ind_smul]
    by_cases h : D.τ z ∈ u.asIdeal
    · simp [h, h2 u h]
    · simp [h]
  rwa [this] at h3

theorem act_E (z : D.Z) : Act b (Ind fun u => D.τ z ∉ u.asIdeal) := by
  rw [← Eid_eq]; exact E_act b z

theorem power_mem_aux (t : 𝓞 k) {z : Ad k ⊗[k] B} (h : ∀ u : Pl k, t ∉ u.asIdeal → pr B u z = 0) :
    ∀ᶠ n in atTop, integerToAdele t ^ (n !) • z ∈ AdelicLattice b := by
  have e : (1 - Eid t) • z = z := ext_localComponent₂ fun u => by
    rw [Eid_eq, one_sub_Ind, pr_Ind_smul]
    by_cases h' : t ∈ u.asIdeal
    · simp [h']
    · simp [h', h u h']
  have hT : Tendsto (fun n : ℕ => (integerToAdele t ^ (n !) * (1 - Eid t)) • z) atTop (𝓝 0) := by
    have := ((E_tend t).mul_const (1 - Eid t)).smul_const z
    rw [mul_sub, mul_one, Eid_sq, sub_self, zero_smul] at this
    exact this
  filter_upwards [hT ((isOpen_adelicLattice b).mem_nhds (zero_mem _))] with n hn
  have hn' : (integerToAdele t ^ (n !) * (1 - Eid t)) • z ∈ AdelicLattice b := hn
  rwa [mul_smul, e] at hn'

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
def AdelicDictionaryFourthClause : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] (C : AdelicConjHermitianUnit k B) (φ₀ : Qb →+* ℂ) (D : Dat k) (b : Br (B := B) D C E₀ φ₀),
  ∀ (i : UnitaryShimuraModels.Lev D) (h : D.G), ∃ R : Finset (Pl k), ∀ w ∉ R, ∀ (l : UnitaryShimuraModels.Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ →
    l.Good i ∧ UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw h) ∧ UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw h⁻¹)
def ChangeOfSplitting : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] (C : AdelicConjHermitianUnit k B) (N : ℕ) (w : Pl k) (ψ ψ' : Spl B N w), conjPlace k w ≠ w →
  ∃ h : TwistedShimuraCohomology.TwistedUnitarySimilitudeGroup B C, TwistedShimuraCohomology.IsTwistedLocalAtPlace w h ∧ ∀ δ, TwistedShimuraCohomology.cw ψ' (h * δ * h⁻¹) = TwistedShimuraCohomology.cw ψ δ
end TwistedShimuraGeometry.Bd

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.RationalValuationAtPlaces
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.RationalValuationAtPlaces
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels.Bd hiding DatumDictionaryFourthClause datumDictionaryFourthClause_holds ChangeOfSplitting
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {D : Dat k}









end TwistedShimuraGeometry.RationalValuationAtPlaces
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd
export _root_.UnitaryShimuraModels.Bd (PQv)
theorem adelicDictionaryFourthClause_holds : AdelicDictionaryFourthClause := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b i h
  obtain ⟨R, hR⟩ := RationalValuationAtPlaces.exists_finset_good_and_intM i h
  exact ⟨R, fun w hw l _ _ => hR w hw l⟩

end TwistedShimuraGeometry.Bd

end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Bd
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Bd

theorem changeOfSplitting_holds : ChangeOfSplitting := by
  intro k _ _ B _ _ _ _ _ C N w ψ ψ' hw
  obtain ⟨a, hinc, -, -, -⟩ := TwistedShimuraCohomology.TwistedSimilitudeGroup.splitW (C := C) w ψ' hw
  obtain ⟨y, hy⟩ := DefiniteUnitaryGroup.inner (ψ.symm.trans ψ')
  refine ⟨a y⁻¹, (hinc _).1, fun δ => ?_⟩
  have hc : TwistedShimuraCohomology.cwG ψ' (a y⁻¹) = y⁻¹ := (hinc _).2
  have hm : TwistedShimuraCohomology.cwG ψ' (a y⁻¹ * δ * (a y⁻¹)⁻¹) = y⁻¹ * TwistedShimuraCohomology.cwG ψ' δ * y := by
    rw [map_mul, map_mul, map_inv (TwistedShimuraCohomology.cwG ψ'), hc, inv_inv]
  have hδ : TwistedShimuraCohomology.cw ψ' δ * y.val = y.val * TwistedShimuraCohomology.cw ψ δ := by
    have := hy (TwistedShimuraCohomology.cw ψ δ)
    simpa [TwistedShimuraCohomology.cw] using this
  have hv : TwistedShimuraCohomology.cw ψ' (a y⁻¹ * δ * (a y⁻¹)⁻¹) = (y⁻¹).val * TwistedShimuraCohomology.cw ψ' δ * y.val :=
    congrArg Units.val hm
  rw [hv, mul_assoc, hδ, ← mul_assoc, Units.inv_mul, one_mul]
end TwistedShimuraGeometry.Bd

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace TwistedShimuraGeometry.TwistedShimuraModel
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PointsWithModels
export _root_.UnitaryShimuraModels.PointsWithModels (Fam Hy isAlgebraic_algebraicClosure_rat castInfiniteLevelPoint₂ localRing_dvr localRing_res toLocalRing_injective toK_comp_eq_algebraMap)
open AbS
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
variable {c : TwistedCommonSetting} {w : Pl c.k} (l : Loc c.D w) (v : UnitarySimilitudeShimura.Over c.k w)
structure Cx where
  𝒪 : ValuationSubring Qb
  e : UnitarySimilitudeShimura.ClosureValuationRing v.P ≃+* 𝒪
  val : ∀ x, ((e x : 𝒪) : Qb) = UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P x
  ov : l.LiesOverPlace₃ ((e.toRingHom.comp v.toO).comp (sW w))
  loc : IsLocalHom (e.toRingHom.comp v.toO)
  inj : Function.Injective (e.toRingHom.comp v.toO)
  eq : 𝒪.subtype.comp ((e.toRingHom.comp v.toO).comp (sW w)) = sQ c.k
variable {l v} (X : Cx l v) {i : Lev c.D} (hi : l.Good i) (S : Sh i (sW w)) (hp : IsProper S.f)
include hi S hp in
theorem nonempty_localSetting (h : ExistsLocalSetting) (v : UnitarySimilitudeShimura.Over c.k w) : Nonempty (Cx l v) := by
  obtain ⟨𝒪, e, h1, h2, h3, h4, -, -, h5⟩ := h c.k c.D w l i S v hi hp
  exact ⟨𝒪, e, h1, h2, h3, h4, h5⟩
namespace Cx
open _root_.UnitaryShimuraModels.PointsWithModels.Cx
export _root_.UnitaryShimuraModels.PointsWithModels.Cx (exists_integralPointModel)
abbrev r : UnitarySimilitudeShimura.LocalizedIntegers w →+* X.𝒪 := X.e.toRingHom.comp v.toO
abbrev ctx : Ctx where
  k := c.k
  D := c.D
  w := w
  l := l
  Ω := Qb
  alg := isAlgebraic_algebraicClosure_rat
  𝒪 := X.𝒪
  s := X.r.comp (sW w)
  ov := X.ov
  t := i.t
  ht := hi.2.1
abbrev shimuraLocalData : ProjectiveModelSetting (X.ctx hi) where
  i := i
  ht := rfl
  good := hi
  R := UnitarySimilitudeShimura.LocalizedIntegers w
  dvr := localRing_dvr w
  s₀ := sW w
  r := X.r
  loc := X.loc
  inj := X.inj
  inj₀ := toLocalRing_injective w
  alg := fun x => ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (isAlgebraic_algebraicClosure_rat x)).extendScalars (RingHom.injective_int _)
  hs := rfl
  res := localRing_res w
  S := S
  proper := hp
theorem r_toQ : X.𝒪.subtype.comp X.r = UnitarySimilitudeShimura.LocalizedIntegers.toQ w := by
  apply IsLocalization.ringHom_ext w.asIdeal.primeCompl
  exact X.eq.trans (congrArg (algebraMap c.k Qb).comp (toK_comp_eq_algebraMap w)).symm
def ρ : ResidueField X.𝒪 ≃+* UnitarySimilitudeShimura.primeResidueField v.P := ResidueField.mapEquiv X.e.symm
theorem ρ_res : X.ρ.toRingHom.comp (residue _) = (residue _).comp X.e.symm.toRingHom := rfl
theorem er : X.e.symm.toRingHom.comp X.r = v.toO := by ext1 x; simp
theorem ρ_r : X.ρ.toRingHom.comp ((residue _).comp X.r) = v.toRes := by
  rw [← RingHom.comp_assoc, ρ_res, RingHom.comp_assoc, er]; rfl
theorem ρ1 : spm X.ρ.symm.toRingHom ≫ spm X.ρ.toRingHom = 𝟙 _ := by
  rw [← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext1; simp
theorem ρ2 : spm X.ρ.toRingHom ≫ spm X.ρ.symm.toRingHom = 𝟙 _ := by
  rw [← specMap_comp₂₈, ← specMap_id₁₀]; congr 1; ext1; simp
theorem toQ_e : (UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P).comp X.e.symm.toRingHom = X.𝒪.subtype := by
  ext1 x; rw [RingHom.comp_apply, ← X.val]; simp

variable {T : TwistedShimuraCohomology.Tower c.C c.I} (L : ShimuraTowerIdentification c T) (H : Hy)
  (hN : ∀ a : c.D.G, (∀ y, a • y ∈ c.D.Λ ↔ y ∈ c.D.Λ) → l.InP a → (∀ y, l.Et y → a • y - y ∈ c.D.Λ) →
      (∀ i j, i ≠ 0 → j ≠ 0 → l.cw a i j = if i = j then 1 else 0) → l.InMirabolicUnitSubgroup a)
abbrev sec (L : ShimuraTowerIdentification c T) (x : T.Pt) : InfiniteLevelPoint₂ c.D (sQ c.k) := Function.surjInv L.surj x
theorem cls_sec (x : T.Pt) : L.cls (sec L x) = x := Function.surjInv_eq _ _
def fam : Fam (X.shimuraLocalData hi S hp) where
  X := T.Pt
  act x δ := T.act x (c.b.eG δ)
  act_one x := by rw [map_one, T.act_one]
  act_mul x a b := by rw [map_mul, T.act_mul]
  P x := castInfiniteLevelPoint₂ X.eq.symm (sec L x)
  B x := (exists_integralPointModel (X.shimuraLocalData hi S hp) H _).choose
  M x := (exists_integralPointModel (X.shimuraLocalData hi S hp) H _).choose_spec.some
  z x := ((H.rc _ (X.shimuraLocalData hi S hp)).1 _).exists.choose
  hz x := ((H.rc _ (X.shimuraLocalData hi S hp)).1 _).exists.choose_spec
  rel x x' δ := by
    have := L.rel (sec L x) (sec L x') δ
    rw [cls_sec, cls_sec] at this
    exact this
  surj p := ⟨L.cls (castInfiniteLevelPoint₂ X.eq p), (L.rel _ (castInfiniteLevelPoint₂ X.eq p) 1).1 (by rw [cls_sec, map_one, T.act_one])⟩
  hN := hN

theorem z_over (x : T.Pt) : (spm X.ρ.toRingHom ≫ (fam X hi S hp L H hN).z x) ≫ S.f = spm v.toRes := by
  obtain ⟨u, y, -, h1, -, h3⟩ := (fam X hi S hp L H hN).hz x
  have h1' : y ≫ S.f = spm X.r := h1
  rw [← h3, Category.assoc, Category.assoc, h1', ← X.ρ_r, ← specMap_comp₂₈, ← specMap_comp₂₈]
def red (x : T.Pt) : UnitarySimilitudeShimura.Pts S.f v.toRes := ⟨_, z_over X hi S hp L H hN x⟩
theorem red_iff (x x' : T.Pt) : red X hi S hp L H hN x = red X hi S hp L H hN x' ↔ (fam X hi S hp L H hN).z x = (fam X hi S hp L H hN).z x' := by
  refine ⟨fun e => ?_, fun e => Subtype.ext (congrArg (spm X.ρ.toRingHom ≫ ·) e)⟩
  have := congrArg (fun z => spm X.ρ.symm.toRingHom ≫ z.1) e
  simp only [red] at this
  rwa [← Category.assoc, ← Category.assoc, ρ1, Category.id_comp, Category.id_comp] at this
theorem red_surj : Function.Surjective (red X hi S hp L H hN) := fun z => by
  obtain ⟨x, hx⟩ := (fam X hi S hp L H hN).z_surj H (spm X.ρ.symm.toRingHom ≫ z.1) (by
    show _ ≫ S.f = spm ((residue _).comp X.r)
    rw [Category.assoc, z.2, ← X.ρ_r]
    refine (congrArg (_ ≫ ·) (specMap_comp₂₈ ((residue _).comp X.r) X.ρ.toRingHom)).trans ?_
    show spm _ ≫ spm _ ≫ spm _ = _
    rw [← Category.assoc, ρ1, Category.id_comp])
  exact ⟨x, Subtype.ext (by
    show spm X.ρ.toRingHom ≫ _ = _
    rw [hx, ← Category.assoc, ρ2, Category.id_comp])⟩
theorem red_spec (j : T.S (c.b.K i) ⟶ S.X)
    (hj : ∀ p u, IsImageAtLevel₂ i p u → (T.pt (c.b.K i) (L.cls p)).1 ≫ j ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) (p : T.Pt)
    (x : UnitarySimilitudeShimura.Pts S.f (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) (hx : x.1 = (T.pt _ p).1 ≫ j) : v.Red x (red X hi S hp L H hN p) := by
  obtain ⟨u, y, h0, h1, h2, h3⟩ := (fam X hi S hp L H hN).hz p
  have h1' : y ≫ S.f = spm X.r := h1
  have h2' : spm X.𝒪.subtype ≫ y ≫ S.c = S.pt (X.𝒪.subtype.comp X.r) u := h2
  have h4 := hj (sec L p) u h0
  haveI := S.cl
  refine ⟨⟨spm X.e.symm.toRingHom ≫ y, by rw [Category.assoc, h1', ← specMap_comp₂₈, er]⟩, ?_, ?_⟩
  · show spm _ ≫ spm _ ≫ y = _
    rw [← Category.assoc, ← specMap_comp₂₈, toQ_e, hx, ← cancel_mono S.c, Category.assoc, h2', r_toQ, ← h4, cls_sec,
      Category.assoc]
  · show spm _ ≫ spm _ ≫ y = spm X.ρ.toRingHom ≫ _
    rw [← h3, ← Category.assoc, ← Category.assoc, ← specMap_comp₂₈, ← specMap_comp₂₈, ρ_res]
theorem red_frob {x δ} {a : ℕ} (hδ : l.FrT δ a)
    (hW : ∀ y, IntV y → ∃ y', IntV y' ∧ l.cw δ *ᵥ y - y' ∈ (fam X hi S hp L H hN).W x) :
    v.Fr a (red X hi S hp L H hN x) (red X hi S hp L H hN (T.act x (c.b.eG δ))) := by
  obtain ⟨σ, h1, h2⟩ := (fam X hi S hp L H hN).frob H (x := x) (δ := δ) hδ hW
  refine ⟨X.ρ.toRingHom.comp (σ.comp X.ρ.symm.toRingHom), fun y => ?_, ?_⟩
  · show X.ρ (σ (X.ρ.symm y)) = _
    rw [h1, map_pow, RingEquiv.apply_symm_apply]; rfl
  · show spm X.ρ.toRingHom ≫ (fam X hi S hp L H hN).z ((fam X hi S hp L H hN).act x δ) = spm _ ≫ spm X.ρ.toRingHom ≫ _
    rw [h2, specMap_comp₂₈, specMap_comp₂₈, Category.assoc, Category.assoc, ← Category.assoc (spm X.ρ.symm.toRingHom), ρ1,
      Category.id_comp]

theorem val_iff (lam μ : Qb) (m : ℕ) (hm : 0 < m) (e : μ * lam = m) (t : Kw w) :
    (∀ a b : 𝓞 c.k, b ≠ 0 → Valued.v (integersToCompletion w a) = Valued.v (integersToCompletion w b * t) →
      X.𝒪.valuation (μ * (X.r.comp (sW w)) a) = X.𝒪.valuation (m * (X.r.comp (sW w)) b)) ↔
    ∀ a : c.k, Valued.v (algebraMap c.k (Ew c.k w) a) = Valued.v t →
      ∃ u : (UnitarySimilitudeShimura.ClosureValuationRing v.P)ˣ, lam = a * UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P u := by
  have hs : ∀ a : 𝓞 c.k, (((X.r.comp (sW w)) a : X.𝒪) : Qb) = ((a : c.k) : Qb) := fun a => RingHom.congr_fun X.eq a
  have hμ : X.𝒪.valuation μ ≠ 0 := by
    rw [Valuation.ne_zero_iff]; rintro rfl
    rw [zero_mul] at e; exact hm.ne' (by exact_mod_cast e.symm)
  have k1 : ∀ a : Qb, (∃ u : (UnitarySimilitudeShimura.ClosureValuationRing v.P)ˣ, lam = a * UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P u) ↔ X.𝒪.valuation lam = X.𝒪.valuation a :=
    fun a => by
      rw [ValuationSubring.valuation_eq_iff]
      constructor
      · rintro ⟨u, hu⟩
        exact ⟨Units.map X.e.toRingHom.toMonoidHom u, by rw [hu, mul_comm, ← X.val]; rfl⟩
      · rintro ⟨u, hu⟩
        exact ⟨Units.map X.e.symm.toRingHom.toMonoidHom u, by rw [← hu, mul_comm, ← X.val]; simp⟩
  have k2 : ∀ a b : 𝓞 c.k, b ≠ 0 → (Valued.v (integersToCompletion w a) = Valued.v (integersToCompletion w b * t) ↔
      Valued.v (algebraMap c.k (Ew c.k w) ((a : c.k) / b)) = Valued.v t) := fun a b hb => by
    have : Valued.v (integersToCompletion w b) ≠ 0 := by
      rw [Valuation.ne_zero_iff, integersToCompletion, RingHom.comp_apply, map_ne_zero]
      exact fun h => hb (RingOfIntegers.coe_injective (by simpa using h))
    rw [map_div₀, map_div₀, map_mul, mul_comm]
    exact (div_eq_iff this).symm
  have k3 : ∀ a b : 𝓞 c.k, b ≠ 0 →
      (X.𝒪.valuation (μ * (X.r.comp (sW w)) a) = X.𝒪.valuation (m * (X.r.comp (sW w)) b) ↔
        X.𝒪.valuation lam = X.𝒪.valuation (((a : c.k) / b : c.k) : Qb)) := fun a b hb => by
    have : X.𝒪.valuation ((b : c.k) : Qb) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact fun h => hb (RingOfIntegers.coe_injective (by simpa using h))
    rw [hs, hs, ← e, mul_assoc, map_mul, map_mul _ μ, mul_right_inj' hμ, map_mul, IntermediateField.coe_div,
      map_div₀, eq_div_iff this, eq_comm]
  constructor
  · intro h a ha
    obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 c.k) a
    have hy' := nonZeroDivisors.ne_zero hy
    exact (k1 _).2 ((k3 x y hy').1 (h x y hy' ((k2 x y hy').2 ha)))
  · intro h a b hb ha
    exact (k3 a b hb).2 ((k1 _).1 (h _ ((k2 a b hb).1 ha)))

theorem lie (lm : LieConditionConnectedLine) (ls : LieScalEx) (tp : TowerPointCalculus) (ui : UniformisationRelIffHom) (x : T.Pt) (τ : TwistedShimuraCohomology.Tri c.C c.I) (γ) (lam : Qb)
    (δ : c.D.G) (hu : T.Un x τ) (hh : τ.Hom τ γ (c.I.φ lam) (c.b.eG δ).1) (hδ : l.Slope δ) :
    (fam X hi S hp L H hN).Std x ↔ ∀ a : c.k, Valued.v (algebraMap c.k (Ew c.k w) a) = Valued.v (l.cw δ 0 0) →
      ∃ u : (UnitarySimilitudeShimura.ClosureValuationRing v.P)ˣ, lam = a * UnitarySimilitudeShimura.ClosureValuationRing.toQ v.P u := by
  have r : Rel δ ((fam X hi S hp L H hN).P x) ((fam X hi S hp L H hN).P x) := ((fam X hi S hp L H hN).rel _ _ _).1 ((T.un_iff x τ x τ _ hu hu).2 ⟨γ, _, hh⟩)
  obtain ⟨p', b, u⟩ := (L.un (sec L x) τ).1 (by rwa [cls_sec])
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  have t := tp _ c.D Qb ℂ (X.𝒪.subtype.comp (X.r.comp (sW w))) (sC c.k c.I.φ) c.I.φ (by rw [X.eq])
    (ReductionValuativeLifting.isUnit_subtype_comp_discriminant (c := X.ctx hi))
  have b' : InfiniteLevelPoint₂.IsInfiniteLevelPointBaseChange c.I.φ ((fam X hi S hp L H hN).P x) p' := b
  have r' := (t.2.1 _ _ _ _ δ b' b').1 r
  obtain ⟨φ, o, -, f, -⟩ := (H.rd.rc _ c.D Qb _).2.2.2.2.1 δ _ _ m r hm hΛ
  obtain ⟨φ', o', -, f', -⟩ := (H.rd.rc _ c.D ℂ _).2.2.2.2.1 δ _ _ m r' hm hΛ
  have i1 : Function.Injective (sQ c.k) := (algebraMap c.k Qb).injective.comp RingOfIntegers.coe_injective
  obtain ⟨μ, hμ⟩ := ls _ c.D w l Qb _ _ φ (by rw [show X.𝒪.subtype.comp (X.ctx hi).s = _ from X.eq]; exact i1) o
  obtain ⟨μ', hμ'⟩ := ls _ c.D w l ℂ _ _ φ' (c.I.φ.injective.comp i1) o'
  have e1 := t.2.2.2.2 _ _ δ m φ φ' μ μ' b' f f' hμ hμ'
  have e2 := (ui c).2.2.2 p' τ γ _ δ m φ' μ' u hh f' hμ'
  have e3 : μ * lam = m := c.I.φ.injective (by rw [map_mul, ← e1, e2, map_natCast])
  rw [← val_iff X lam μ m hm e3]
  exact lm (X.ctx hi) _ _ ((fam X hi S hp L H hN).M x) δ m φ μ hm o f hμ hδ
end Cx
end TwistedShimuraGeometry.TwistedShimuraModel

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
namespace TwistedShimuraGeometry.TwistedShimuraModel
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.PointsWithModels
export _root_.UnitaryShimuraModels.PointsWithModels (localRingAlgebra₂ dis_ne_zero fe_bcMap_of_finite_etale over_ex charZero_ow localRing_dvr auxiliary_finiteness localRing_frac ok_of_good₂ localRing_unit proper_of toLocalRing_injective slope_r toK_comp_eq_algebraMap)
open AbS
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
variable {c : TwistedCommonSetting} {w : Pl c.k} {l : Loc c.D w} {i : Lev c.D} (hi : l.Good i) (S : Sh i (sW w))
  {T : TwistedShimuraCohomology.Tower c.C c.I} (L : ShimuraTowerIdentification c T)
include hi in
theorem proj (sp : ShProj) (far : UnitarySimilitudeShimura.Far c.S w) : IsProj S.f := by
  obtain ⟨s, hs, h⟩ := far
  obtain ⟨dv, hd⟩ := c.div s hs
  haveI := localRing_dvr w
  haveI := charZero_ow w
  haveI := auxiliary_finiteness w
  refine sp _ c.D dv i _ _ S (toLocalRing_injective w) (ok_of_good₂ w l hi) ?_
  simpa using localRing_unit w fun hw => h dv.l dv.prime hw hd
include hi in
theorem gen_ex (sh : ShEx) : ∃ (S' : Sh i ((UnitarySimilitudeShimura.LocalizedIntegers.toK w).comp (sW w))) (j : S'.X ⟶ S.X),
    IsPullback j S'.f S.f (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) ∧ ∀ (A : Type) [CommRing A] (s : c.k →+* A) (u : NaiveModuliObject₂ i A)
      (x : Sp A ⟶ S'.X), x ≫ S'.c = S'.pt s u → x ≫ j ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u := by
  letI := localRingAlgebra₂ w
  haveI := localRing_frac w
  haveI := localRing_dvr w
  obtain ⟨S', jM, j, h1, h2, h3⟩ := ((sh _ c.D i _ _ (toLocalRing_injective w) (ok_of_good₂ w l hi)).2 S).1 c.k (nonZeroDivisors _)
  exact ⟨S', j, h1, fun A _ s u x hx => by rw [h2, ← Category.assoc, hx]; exact h3 A s u⟩
theorem pure (gp : GenPure) {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _) (S' : Sh i s₀) :
    ∀ Z ∈ irreducibleComponents S'.X, ((c.D.N - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
  subst hs; exact gp c i S'
theorem sh_k (sh : ShEx) {s₀ : 𝓞 c.k →+* c.k} (hs : s₀ = algebraMap _ _) (j : Lev c.D) : Nonempty (Sh j s₀) := by
  subst hs
  have h1 := j.hn
  have h2 := j.ht
  refine (sh _ c.D j _ _ RingOfIntegers.coe_injective ⟨?_, ?_, ?_⟩).1
  · exact (Nat.cast_ne_zero.2 (by omega)).isUnit
  · exact (Nat.cast_ne_zero.2 (by omega)).isUnit
  · exact ((map_ne_zero_iff _ RingOfIntegers.coe_injective).2 (dis_ne_zero c.D)).isUnit

include hi in
theorem corr {v : UnitarySimilitudeShimura.Over c.k w} (X : Cx l v) (hp : IsProper S.f) (hsm : Smooth S.f) (sh : ShEx) (gf : GenFib)
    (hm : HeckeMap) (gl : Glue) (en : Entry) (ce : HeckeCorrespondenceExists₂) (S' : Sh i ((UnitarySimilitudeShimura.LocalizedIntegers.toK w).comp (sW w))) (j : S'.X ⟶ S.X)
    (pb : IsPullback j S'.f S.f (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)))
    (hj : ∀ (A : Type) [CommRing A] (s : c.k →+* A) (u : NaiveModuliObject₂ i A)
      (x : Sp A ⟶ S'.X), x ≫ S'.c = S'.pt s u → x ≫ j ≫ S.c = S.pt (s.comp (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) u)
    {ε} (hε : IsPointCompatibleIso L S' ε) (g K' h₁ h₂ h₃ h₄) : ∃ (C : UnitarySimilitudeShimura.IntegralCorrespondence S.f) (j' : T.S K' ⟶ C.C),
    IsPullback j' (T.f K') C.g (spm (UnitarySimilitudeShimura.LocalizedIntegers.toK w)) ∧ j' ≫ C.c₂ = T.t 1 K' _ h₁ h₂ h₃ ≫ ε.hom ≫ j ∧
      j' ≫ C.c₁ = T.t g K' _ h₁ h₂ h₄ ≫ ε.hom ≫ j := by
  obtain ⟨n, h, η, e0, e1⟩ := conj_iso L h₁
  obtain ⟨Sn⟩ := sh_k sh (toK_comp_eq_algebraMap w) n
  obtain ⟨εn, hn⟩ := iso_ex L (toK_comp_eq_algebraMap w) Sn
  obtain ⟨k1, f1⟩ := e1 g _ h₂ h₄
  obtain ⟨k2, f2⟩ := e1 1 _ h₂ h₃
  obtain ⟨a₁, p1, -, -, q1⟩ := exists_heckeMap_eq_transition L gf hm gl en (toK_comp_eq_algebraMap w) Sn S' hn hε _ (smK L n) h₂ k1
  obtain ⟨a₂, p2, fi, et, q2⟩ := exists_heckeMap_eq_transition L gf hm gl en (toK_comp_eq_algebraMap w) Sn S' hn hε _ (smK L n) h₂ k2
  letI := localRingAlgebra₂ w
  haveI := localRing_frac w
  obtain ⟨C, g', c₁, c₂, j', r1, r2, r3, -, r5, r6, r7⟩ :=
    ce (X.ctx hi) (X.shimuraLocalData hi S hp) c.k n Sn S' j _ _ a₁ a₂ pb hj p1 p2 fi et hsm
  refine ⟨⟨C, g', c₁, c₂, r1, r2, r3, fe_bcMap_of_finite_etale r2 pb r5 p2.1 r6 fi et⟩, (η ≪≫ εn).hom ≫ j', ?_, ?_, ?_⟩
  · have := (IsPullback.of_horiz_isIso (fst := (η ≪≫ εn).hom) (snd := T.f K') (f := Sn.f) (g := 𝟙 _)
      ⟨by rw [Iso.trans_hom, Category.assoc, hn.1, e0, Category.comp_id]⟩).paste_horiz r5
    rwa [Category.id_comp] at this
  · show ((η.hom ≫ εn.hom) ≫ j') ≫ c₂ = _
    rw [Category.assoc, r6, Category.assoc, ← Category.assoc εn.hom, q2, ← f2]; simp
  · show ((η.hom ≫ εn.hom) ≫ j') ≫ c₁ = _
    rw [Category.assoc, r7, Category.assoc, ← Category.assoc εn.hom, q1, ← f1]; simp
end TwistedShimuraGeometry.TwistedShimuraModel

namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS FlatClosureGenericFibre HeckeCorrespondenceExists₂ ExistsLocalSetting ModelUniquenessDescent Entry Glue HeckeMap IgusaCalculus IgusaOfEqualReduction IsProj Lev LieConditionConnectedLine LieScalEx LiftEx LiftUniq Loc LocAlg LevelStructureCalculus NaiveModuliObject₂ ModuliObjectBaseChange RedCalc RelCalc Sh ShEx)
export _root_.UnitaryShimuraModels (ShProj ShSmooth Sp SpecialPointIsReduction TowerPointCalculus SpecialisationMapProperties sW spm tp)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.TwistedShimuraModel
open _root_.UnitaryShimuraModels.PointsWithModels hiding Cx IsTowerModelIso conj_iso corr nonempty_of_existsLocalSetting gen_ex exists_heckeMap_eq_transition₂ iso_ex mem_K proj pure sh_k smK
open AbS CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option maxHeartbeats 1000000 in
theorem ModelEx_of (H : PointsWithModels.Hy) (cx : ExistsLocalSetting) (sp : ShProj) (ss : ShSmooth) (gp : GenPure) (gf : GenFib)
    (hm : HeckeMap) (gl : Glue) (bd : PELDatumDictionary) (ce : HeckeCorrespondenceExists₂) (lm : LieConditionConnectedLine) (ls : LieScalEx) (tp : TowerPointCalculus)
    (ui : UniformisationRelIffHom) : ModelEx := by
  intro c T L w l ψ i S loc spl far hi
  have hpj := proj hi S sp far
  have hp := proper_of hpj
  have X : ∀ v, Cx l v := fun v => (nonempty_localSetting hi S hp cx v).some
  obtain ⟨v₀⟩ := over_ex w
  obtain ⟨S', j, pb, hj⟩ := gen_ex hi S H.rd.sh
  obtain ⟨ε, hε⟩ := iso_ex L (toK_comp_eq_algebraMap w) S'
  have hsm : SmoothOfRelativeDimension (c.D.N - 1) S.f := by
    letI := localRingAlgebra₂ w
    haveI := localRing_frac w
    exact ss ((X v₀).ctx hi) ((X v₀).shimuraLocalData hi S hp) c.k _ S'.f j (auxiliary_finiteness w) pb (pure gp (toK_comp_eq_algebraMap w) S')
  have hsm' : Smooth S.f := SmoothOfRelativeDimension.smooth (c.D.N - 1) _
  obtain ⟨-, dN, hN, dF, -⟩ := (bd c.k c.E₀ c.B c.C c.I.φ c.D c.b c.base).2.2.2.2 w l ψ loc spl
  have cw := loc.1
  have dP : ∀ δ, l.InP δ ↔ TwistedShimuraCohomology.InP ψ (c.b.eG δ) := fun δ => by rw [Loc.InP, cw]; rfl
  have dS : ∀ δ, l.Slope δ ↔ TwistedShimuraCohomology.Slope ψ (c.b.eG δ) := fun δ => by rw [Loc.Slope, dP, cw]; rfl
  have gpr : ∀ (K : Type) [Field K] [Algebra (UnitarySimilitudeShimura.LocalizedIntegers w) K] [IsFractionRing (UnitarySimilitudeShimura.LocalizedIntegers w) K] (j : Lev c.D)
      (T : Sh j ((algebraMap (UnitarySimilitudeShimura.LocalizedIntegers w) K).comp (sW w))), IsProper T.f := fun K _ _ _ j T => by
    haveI := charZero_ow w
    have inj := IsFractionRing.injective (UnitarySimilitudeShimura.LocalizedIntegers w) K
    haveI : CharZero K := charZero_of_injective_ringHom inj
    exact proper_of (gf c K _ (inj.comp (toLocalRing_injective w)) j T)
  let F := fun v => Cx.fam (X v) hi S hp L H hN
  refine ⟨{
    X := S.X
    f := S.f
    sp := ⟨hsm, hpj⟩
    j := ε.hom ≫ j
    pb := ?_
    corr := corr hi S L (X v₀) hp hsm' H.rd.sh gf hm gl H.rd.ent ce S' j pb hj hε
    red := fun v => Cx.red (X v) hi S hp L H hN
    red_spec := fun v p x hx => Cx.red_spec (X v) hi S hp L H hN _ (fun p u h => ?_) p x hx
    red_surj := fun v => Cx.red_surj (X v) hi S hp L H hN
    W := fun v p => (F v).W p
    W_act := fun v p δ => ?_
    W_ne := fun v p => (F v).W_ne H p
    W_red := fun v p p' e => (F v).W_red H ((Cx.red_iff (X v) hi S hp L H hN p p').1 e)
    frob := fun v p δ c' a h1 h2 h3 h4 h5 => ?_
    Ig := fun v p p' => (F v).IsSameIgusaPointInFamily p p'
    igusa_standard_line := fun v p p' h => ⟨h.1, (show (F v).W p' = _ from h.2.1).trans (show (F v).W p = _ from h.1).symm⟩
    ig_N := fun v p δ h1 h2 => ?_
    ig_symm := fun v p p' => (F v).isSameIgusaPoint_symm
    ig_trans := fun v p p' p'' => (F v).isSameIgusaPoint_trans
    ig_act := fun v p p' δ h1 h2 => ?_
    ig_red := fun v p p' h1 h2 => ?_
    ig_free := fun v p a h1 h2 => ?_
    lift := fun v p δ h1 h2 => ?_
    lift_uniq := fun v p p' δ n n' h1 h2 h3 h4 h5 h6 => ?_
    lie := fun v p τ γ lam δ h1 h2 h3 => ?_ }, fun oa v => ?_⟩
  · have := (IsPullback.of_horiz_isIso (fst := ε.hom) (snd := T.f _) (f := S'.f) (g := 𝟙 _)
      ⟨by rw [hε.1, Category.comp_id]⟩).paste_horiz pb
    rwa [Category.id_comp] at this
  · have := hj Qb (algebraMap c.k Qb) u (_ ≫ ε.hom) ((Category.assoc _ _ _).trans (hε.2 p u h))
    rw [Category.assoc] at this ⊢
    exact this
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    rw [← cw]; exact (F v).W_act H p δ
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨c', rfl⟩ := c.b.eG.surjective c'
    rw [← map_inv, ← cw] at h2
    rw [← cw] at h3 h4
    obtain ⟨e1, e2⟩ := dF δ c' a h1 h2 h4 h5
    rw [← map_mul]
    exact Cx.red_frob (X v) hi S hp L H hN e1 (by rw [e2]; exact h3)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    exact (F v).isSameIgusaPoint_act_of_inN H h1 ((dN δ).2 h2)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    exact (F v).isSameIgusaPoint_act H h1 ((dP δ).2 h2)
  · refine (Cx.red_iff (X v) hi S hp L H hN p p').trans (((F v).reduction_eq_iff_isSameIgusaPoint H h1.1 h2.1).trans ⟨?_, ?_⟩)
    · rintro ⟨a, a1, a2, a3⟩
      exact ⟨_, mem_K.2 a1, (dP a).1 a2, a3⟩
    · rintro ⟨a, a1, a2, a3⟩
      obtain ⟨a, rfl⟩ := c.b.eG.surjective a
      exact ⟨a, mem_K.1 a1, (dP a).2 a2, a3⟩
  · obtain ⟨a, rfl⟩ := c.b.eG.surjective a
    exact (dN a).1 ((F v).inN_of_isSameIgusaPoint_act H (mem_K.1 h1) h2)
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨p', n, a1, a2, a3⟩ := (F v).lift H (auxiliary_finiteness w) hsm' gpr ((dP δ).2 h1.1) h2
    exact ⟨p', c.b.eG n, a1, (dN n).1 a2, by rw [← map_mul]; exact a3⟩
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    obtain ⟨n, rfl⟩ := c.b.eG.surjective n
    obtain ⟨n', rfl⟩ := c.b.eG.surjective n'
    rw [← map_mul] at h5 h6
    obtain ⟨m, a1, a2⟩ := (F v).uniq H (slope_r ((dS δ).2 h1) ((dN n).2 h3)) (slope_r ((dS δ).2 h1) ((dN n').2 h4))
      h5 h6 h2
    exact ⟨_, (dN m).1 a1, a2⟩
  · obtain ⟨δ, rfl⟩ := c.b.eG.surjective δ
    rw [← cw]
    exact Cx.lie (X v) hi S hp L H hN lm ls tp ui p τ γ lam δ h1 h2 ((dS δ).2 h3)
  · obtain ⟨U, h1, h2⟩ := oa v
    refine ⟨U, h1, fun p hU => (F v).aff H p (X v).ρ fun o ho => h2 _ o ?_ hU⟩
    exact ho.trans (congrArg (S.pt · o) (X v).ρ_r)

theorem exists_model₂ (ob : ModuliObjectBaseChange) (sh : ShEx) (lv : LevelStructureCalculus) (ent : Entry) (rl : RelCalc) (db : ModelUniquenessDescent) (sl : SpecialPointIsReduction)
    (cl : FlatClosureGenericFibre) (rc : RedCalc) (ws : SpecialisationMapProperties) (ig : IgusaCalculus) (ir : IgusaOfEqualReduction) (lu : LiftUniq) (le : LiftEx) (la : LocAlg)
    (cx : ExistsLocalSetting) (sp : ShProj) (ss : ShSmooth) (gp : GenPure) (gf : GenFib) (hm : HeckeMap) (gl : Glue)
    (bd : PELDatumDictionary) (ce : HeckeCorrespondenceExists₂) (lm : LieConditionConnectedLine) (ls : LieScalEx) (tp : TowerPointCalculus) (ui : UniformisationRelIffHom) : ModelEx :=
  ModelEx_of ⟨⟨ob, sh, lv, ent, rl, db, sl, cl⟩, rc, ws, ig, ir, lu, le, la⟩ cx sp ss gp gf hm gl bd ce lm ls tp ui
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
