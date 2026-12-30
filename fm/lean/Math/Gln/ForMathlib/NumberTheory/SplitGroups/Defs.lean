import Gln.ForMathlib.NumberTheory.Buildings.Defs
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Defs
import Gln.ForMathlib.NumberTheory.SplitGroups.Roots.Defs

open scoped Pointwise commutatorElement

noncomputable section

namespace Science.SplitGroups

section Tits

variable {G W S : Type*} [Group G] [Group W]

structure IsTitsSystem (B N : Subgroup G) (π : N →* W) (s : S → W) : Prop where
  surjective : Function.Surjective π
  ker_eq : π.ker = B.subgroupOf N
  injective : Function.Injective s
  closure_range : Subgroup.closure (Set.range s) = ⊤
  mul_self : ∀ i, s i * s i = 1
  mul_mem : ∀ i (m n : N), π m = s i → ∀ b ∈ B, (m * b * n : G) ∈
    DoubleCoset.doubleCoset (n : G) B B ∪ DoubleCoset.doubleCoset (m * n : G) B B
  not_conj_mem : ∀ i (m : N), π m = s i → ∃ b ∈ B, (m * b * m⁻¹ : G) ∉ B

def parabolic (B N : Subgroup G) (π : N →* W) (s : S → W) (J : Set S) : Subgroup G :=
  B ⊔ ((Subgroup.closure (s '' J)).comap π).map N.subtype

def cosetComplex (B N : Subgroup G) (π : N →* W) (s : S → W) (Γ : Set G) :
    PreAbstractSimplicialComplex ((i : S) × (G ⧸ parabolic B N π s {i}ᶜ)) where
  faces := {f | f.Nonempty ∧ ∃ g ∈ Γ, ∀ v ∈ f, v.2 = QuotientGroup.mk g}
  isRelLowerSet_faces := fun _ ⟨hf, g, hg, h⟩ =>
    ⟨hf, fun _ hts ht => ⟨ht, g, hg, fun v hv => h v (hts hv)⟩⟩

end Tits

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

def ExtendedWeyl : Type _ :=
  Multiplicative Y ⋊[(MulAutMultiplicative Y).symm.toMonoidHom.comp
    (DistribMulAction.toAddAut P.flip.weylGroup Y)] P.flip.weylGroup

def Apartment (_ : RootDatum ι X Y) : Type _ := X →ₗ[ℤ] ℝ

namespace Apartment

instance instAddCommGroup : AddCommGroup (Apartment P) := inferInstanceAs (AddCommGroup (X →ₗ[ℤ] ℝ))
instance : Module ℝ (Apartment P) := inferInstanceAs (Module ℝ (X →ₗ[ℤ] ℝ))
instance : FunLike (Apartment P) X ℝ := inferInstanceAs (FunLike (X →ₗ[ℤ] ℝ) X ℝ)
instance : LinearMapClass (Apartment P) ℤ X ℝ := inferInstanceAs (LinearMapClass (X →ₗ[ℤ] ℝ) ℤ X ℝ)

variable {P}

def eval (x : Apartment P) (α : ι × ℤ) : ℝ := x (P.root α.1) + α.2

variable (P) in
def ofCoweight (y : Y) : Apartment P :=
  (Int.castAddHom ℝ).toIntLinearMap ∘ₗ P.toLinearMap.flip y

end Apartment

namespace ExtendedWeyl

instance instGroup : Group (ExtendedWeyl P) := inferInstanceAs (Group (_ ⋊[_] _))

variable {P}

def linear : ExtendedWeyl P →* P.flip.weylGroup := SemidirectProduct.rightHom

def shift (w : ExtendedWeyl P) : Y := w.left.toAdd

variable (P) in
def translation (μ : Y) : ExtendedWeyl P := SemidirectProduct.inl (.ofAdd μ)

variable (P) in
def reflection (α : ι × ℤ) : ExtendedWeyl P :=
  ⟨.ofAdd (-α.2 • P.coroot α.1), RootPairing.weylGroup.ofIdx P.flip α.1⟩

theorem shift_mul (v w : ExtendedWeyl P) : (v * w).shift = v.shift + linear v • w.shift := rfl

instance : MulAction (ExtendedWeyl P) (Apartment P) where
  smul w x := (show Apartment P from x ∘ₗ (linear w).1.coweightMap) +
    Apartment.ofCoweight P w.shift
  one_smul x := LinearMap.ext fun χ => by
    change x χ + ((P.toLinearMap χ 0 : ℤ) : ℝ) = x χ
    simp
  mul_smul v w x := LinearMap.ext fun χ => by
    change x ((linear w).1.coweightMap ((linear v).1.coweightMap χ)) +
      ((P.toLinearMap χ (v.shift + linear v • w.shift) : ℤ) : ℝ) =
      x ((linear w).1.coweightMap ((linear v).1.coweightMap χ)) +
      ((P.toLinearMap ((linear v).1.coweightMap χ) w.shift : ℤ) : ℝ) +
      ((P.toLinearMap χ v.shift : ℤ) : ℝ)
    rw [map_add, Subgroup.smul_def, aut_pairing_smul, Int.cast_add]
    ring

instance : MulAction (ExtendedWeyl P) (ι × ℤ) where
  smul w α := ((linear w).1 • α.1, α.2 - P.toLinearMap (P.root ((linear w).1 • α.1)) w.shift)
  one_smul α := Prod.ext rfl <| by
    change α.2 - P.toLinearMap _ 0 = _
    simp
  mul_smul v w α := Prod.ext rfl <| by
    change α.2 - P.toLinearMap (P.root ((linear v).1 • (linear w).1 • α.1))
      (v.shift + linear v • w.shift) = α.2 - P.toLinearMap (P.root ((linear w).1 • α.1)) w.shift -
      P.toLinearMap (P.root ((linear v).1 • (linear w).1 • α.1)) v.shift
    rw [map_add, Subgroup.smul_def, aut_pairing_smul, aut_coweightMap_root]
    ring

theorem eval_smul (w : ExtendedWeyl P) (x : Apartment P) (α : ι × ℤ) :
    (w • x).eval (w • α) = x.eval α := by
  change x ((linear w).1.coweightMap (P.root ((linear w).1 • α.1))) +
    ((P.toLinearMap (P.root ((linear w).1 • α.1)) w.shift : ℤ) : ℝ) +
    ((α.2 - P.toLinearMap (P.root ((linear w).1 • α.1)) w.shift : ℤ) : ℝ) = x (P.root α.1) + α.2
  rw [aut_coweightMap_root, Int.cast_sub]
  ring

end ExtendedWeyl

def affineWeyl : Subgroup (ExtendedWeyl P) := Subgroup.closure (Set.range (ExtendedWeyl.reflection P))

structure EuclideanForm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  coord : V ≃ₗ[ℝ] Apartment P
  norm_reflection (a : ι) (x : V) :
    ‖coord.symm (ExtendedWeyl.reflection P (a, 0) • coord x)‖ = ‖x‖

variable {P} (b : P.Base)

def IsPosAffine (α : ι × ℤ) : Prop := 0 < α.2 ∨ α.2 = 0 ∧ b.IsPos α.1

def SimpleAffine : Type _ :=
  {α : ι × ℤ // IsPosAffine b α ∧
    ∀ β, IsPosAffine b β → β ≠ α → IsPosAffine b (ExtendedWeyl.reflection P α • β)}

def SimpleAffine.reflection (α : SimpleAffine b) : affineWeyl P :=
  ⟨.reflection P α.1, Subgroup.subset_closure ⟨_, rfl⟩⟩

section Characters

structure IsScaling (P : RootDatum ι X Y) (e : ι → ℕ) : Prop where
  pos (a : ι) : 0 < e a
  reflectionPerm (a c : ι) : e (P.reflectionPerm a c) = e c
  dvd (a : ι) (y : Y) : (e a : ℤ) ∣ P.toLinearMap (P.root a) y

def scale (q : ι × ℤ → ℕ) (a : ι) : ℕ := if q (a, 0) = q (a, 1) then 1 else 2

def cNumerator {C A : Type*} [Field C] [CommRing A] [Algebra C A] (rt : ℕ → C) (q : ι × ℤ → ℕ) (a : ι)
    (x : A) : A :=
  if q (a, 0) = q (a, 1) then 1 - (q (a, 0) : C)⁻¹ • x
  else (1 - (rt (q (a, 0)) * rt (q (a, 1)))⁻¹ • x) * (1 + (rt (q (a, 1)) / rt (q (a, 0))) • x)

open AddMonoidAlgebra

variable [Fintype ι]

variable {C : Type*} [Field C] (e : ι → ℕ)

variable (C) in
def denominator : AddMonoidAlgebra C Y := ∏ a ∈ posRoots b, (1 - single (-(e a • P.coroot a)) 1)

def alternant (f : AddMonoidAlgebra C Y) : AddMonoidAlgebra C Y :=
  ∑ᶠ w : P.flip.weylGroup,
    single (-∑ a ∈ inversions b w, e a • P.coroot a) ((-1) ^ (inversions b w).card) *
      domCongr C C (DistribMulAction.toAddEquiv Y w) f

def symmetrize (f : AddMonoidAlgebra C Y) : AddMonoidAlgebra C Y :=
  Function.invFun (denominator b C e * ·) (alternant b e f)

variable (C) in
def weylCharacter (l : Y) : AddMonoidAlgebra C Y := symmetrize b e (single l 1)

variable (rt : ℕ → C) (q : ι × ℤ → ℕ)

variable (C) in
def poincare : C := ∑ᶠ w : P.flip.weylGroup, ∏ a ∈ inversions b w, (q (a, 0) : C)⁻¹

def halfModulus (l : Y) : C := ∏ a ∈ posRoots b,
  if q (a, 0) = q (a, 1) then rt (q (a, 0)) ^ (-P.toLinearMap (P.root a) l)
  else (rt (q (a, 0)) * rt (q (a, 1))) ^ (-P.toLinearMap (P.root a) l / 2)

def macdonaldSum (l : Y) : AddMonoidAlgebra C Y :=
  symmetrize b (scale q) (single l 1 * ∏ a ∈ posRoots b, cNumerator rt q a (single (-P.coroot a) 1))

end Characters

def evalAt {C A : Type*} [Field C] [CommRing A] [Algebra C A] (z : AddChar Y A) : AddMonoidAlgebra C Y →ₐ[C] A :=
  AddMonoidAlgebra.lift C A Y z.toMonoidHom

section Hecke

variable (C : Type*) [Field C] {G : Type*} [Group G] (H : Subgroup G)

abbrev HeckeAlgebra : Type _ :=
  (Representation.ofMulAction C G (G ⧸ H)).IntertwiningMap (Representation.ofMulAction C G (G ⧸ H))

variable {C H} in
def HeckeAlgebra.coeff (T : HeckeAlgebra C H) : G ⧸ H →₀ C :=
  (T (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1)).coeff

def mean {A : Type*} [CommRing A] [Algebra C A] (φ : G → A) (g : G) : A :=
  (Nat.card (MulAction.orbit H (g : G ⧸ H)) : C)⁻¹ • SphericalFunctions.heckeOperator H g φ 1

end Hecke

def HasConductor (R : Type*) {K C : Type*} [CommRing R] [Field K] [Algebra R K] [Monoid C]
    (ψ : AddChar K C) : Prop :=
  ∀ x : K, (∀ a : R, ψ (algebraMap R K a * x) = 1) ↔ x ∈ (algebraMap R K).range

structure ValuedRootDatum (G : Type*) [Group G] where
  U : ι × ℤ → Subgroup G
  N : Subgroup G
  ν : N →* ExtendedWeyl P
  surjective : Function.Surjective ν
  succ_lt (a : ι) (k : ℤ) : U (a, k + 1) < U (a, k)
  iInf_eq_bot (a : ι) : ⨅ k, U (a, k) = ⊥
  conj_mem (n : N) (α : ι × ℤ) : ∀ u ∈ U α, (n * u * n⁻¹ : G) ∈ U (ν n • α)
  commutator_le (α β : ι × ℤ) : P.root α.1 ≠ -P.root β.1 → ⁅U α, U β⁆ ≤
    ⨆ (γ : ι × ℤ) (_ : ∃ p q r : ℕ, 0 < p ∧ 0 < q ∧ 0 < r ∧
      r • P.root γ.1 = p • P.root α.1 + q • P.root β.1 ∧ p * α.2 + q * β.2 ≤ r * γ.2), U γ
  exists_reflection (a : ι) (k : ℤ) : ∀ u ∈ U (a, k), u ∉ U (a, k + 1) →
    ∃ v ∈ U (P.reflectionPerm a a, -k), ∃ v' ∈ U (P.reflectionPerm a a, -k), ∃ m : N,
      (m : G) = v * u * v' ∧ ν m = .reflection P (a, k)
  eq_one (t : N) : ExtendedWeyl.linear (ν t) = 1 → ∀ u ∈ ⨆ (α : ι × ℤ) (_ : b.IsPos α.1), U α,
    (t * u : G) ∈ ⨆ (α : ι × ℤ) (_ : ¬b.IsPos α.1), U α → (t * u : G) = 1
  sup_eq_top : N ⊔ ⨆ α, U α = ⊤

namespace ValuedRootDatum

variable {b} {G : Type*} [Group G] (D : ValuedRootDatum b G)

def unipotent : Subgroup G := ⨆ (α : ι × ℤ) (_ : b.IsPos α.1), D.U α

def torus : Subgroup G := (ExtendedWeyl.linear.comp D.ν).ker.map D.N.subtype

def compactTorus : Subgroup G := D.ν.ker.map D.N.subtype

def IsTorusPower (l : Y) (t : G) : Prop := ∃ h : t ∈ D.N, D.ν ⟨t, h⟩ = .translation P (-l)

def iwahori : Subgroup G := D.compactTorus ⊔ ⨆ (α : ι × ℤ) (_ : IsPosAffine b α), D.U α

def parahoric (x : Apartment P) : Subgroup G :=
  D.compactTorus ⊔ ⨆ (α : ι × ℤ) (_ : 0 ≤ x.eval α), D.U α

def hyperspecial : Subgroup G := D.parahoric 0

def fixer (Ω : Set (Apartment P)) : Subgroup G :=
  ((fixingSubgroup (ExtendedWeyl P) Ω).comap D.ν).map D.N.subtype ⊔
    ⨆ (α : ι × ℤ) (_ : ∀ x ∈ Ω, 0 ≤ x.eval α), D.U α

def affineN : Subgroup G := ((affineWeyl P).comap D.ν).map D.N.subtype

def affineν : D.affineN →* affineWeyl P :=
  (D.ν.comp (Subgroup.inclusion (Subgroup.map_subtype_le _))).codRestrict _
    fun ⟨_, _, hn, rfl⟩ => hn

def q (α : ι × ℤ) : ℕ := (D.U (α.1, α.2 + 1)).relIndex (D.U α)

def IsLocallyFinite : Prop := ∀ α, D.q α ≠ 0

structure Filtration where
  piece : X → ℝ → Subgroup G
  antitone (χ : X) : Antitone (piece χ)
  finite_piece : {χ | ∃ s, piece χ s ≠ ⊥}.Finite
  piece_zero (s : ℝ) : s ≤ 0 → piece 0 s = D.compactTorus
  iInf_piece_zero : ⨅ s, piece 0 s = ⊥
  piece_eq_bot (χ : X) (s : ℝ) : χ ≠ 0 →
    (∀ a, ∀ i j : ℕ, 0 < i → 0 < j → j • χ ≠ i • P.root a) → piece χ s = ⊥
  piece_le (χ : X) (s : ℝ) (a : ι) (i j : ℕ) : 0 < i → 0 < j → j • χ = i • P.root a →
    piece χ s ≤ D.U (a, ⌈j * s / i⌉)
  U_le (a : ι) (k : ℤ) :
    D.U (a, k) ≤ ⨆ (χ : X) (i : ℕ) (j : ℕ) (_ : 0 < i ∧ 0 < j ∧ j • χ = i • P.root a), piece χ (i * k / j)
  conj_mem (n : D.N) (χ : X) (s : ℝ) : ∀ u ∈ piece ((ExtendedWeyl.linear (D.ν n)).1.coweightMap χ) s,
    (n * u * n⁻¹ : G) ∈ piece χ (s - P.toLinearMap χ (D.ν n).shift)
  commutator_le (χ χ' : X) (s s' : ℝ) :
    (∀ p q : ℕ, 0 < p → 0 < q → p • χ + q • χ' = 0 → 0 < p * s + q * s') → ⁅piece χ s, piece χ' s'⁆ ≤
      ⨆ (p : ℕ) (q : ℕ) (_ : 0 < p ∧ 0 < q), piece (p • χ + q • χ') (p * s + q * s')
  mul_mem (a : ι) (x : Apartment P) (r : ℝ) : 0 < r →
    ∀ u ∈ ⨆ (χ : X) (_ : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ j • χ = i • P.root a), piece χ (r - x χ),
    ∀ v ∈ ⨆ (χ : X) (_ : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ j • χ = -(i • P.root a)), piece χ (r - x χ),
    ∃ u' ∈ ⨆ (χ : X) (_ : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ j • χ = i • P.root a), piece χ (r - x χ),
    ∃ v' ∈ ⨆ (χ : X) (_ : ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ j • χ = -(i • P.root a)), piece χ (r - x χ),
    ∃ h ∈ piece 0 r, u * v = v' * h * u'

def Filtration.moyPrasad {D : ValuedRootDatum b G} (F : D.Filtration) (x : Apartment P) (r : ℝ) :
    Subgroup G := ⨆ χ, F.piece χ (r - x χ)

theorem conj_mem_fixer (n : D.N) {Ω : Set (Apartment P)} {g : G} (hg : g ∈ D.fixer Ω) :
    (n * g * n⁻¹ : G) ∈ D.fixer (D.ν n • Ω) := by
  change g ∈ (D.fixer (D.ν n • Ω)).comap (MulAut.conj (n : G)).toMonoidHom
  refine (sup_le ?_ (iSup₂_le fun α hα u hu => ?_) : D.fixer Ω ≤ _) hg
  · rintro _ ⟨m, hm, rfl⟩
    refine Subgroup.mem_sup_left ⟨n * m * n⁻¹, (mem_fixingSubgroup_iff _).2 ?_, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    simp only [map_mul, map_inv, mul_smul, inv_smul_smul]
    rw [(mem_fixingSubgroup_iff _).1 hm x hx]
  · refine Subgroup.mem_sup_right (Subgroup.mem_iSup_of_mem (D.ν n • α)
      (Subgroup.mem_iSup_of_mem ?_ (D.conj_mem n α u hu)))
    rintro _ ⟨x, hx, rfl⟩
    exact (ExtendedWeyl.eval_smul _ x α).symm ▸ hα x hx

def buildingSetoid : Setoid (G × Apartment P) where
  r p q := ∃ n : D.N, q.2 = D.ν n • p.2 ∧ p.1⁻¹ * q.1 * n ∈ D.fixer {p.2}
  iseqv :=
    { refl p := ⟨1, by simp, by simp⟩
      symm := fun ⟨n, e, h⟩ => ⟨n⁻¹, by simp [e], by
        simpa [e, mul_assoc] using D.conj_mem_fixer n (inv_mem h)⟩
      trans := fun ⟨n, e, h⟩ ⟨m, e', h'⟩ => ⟨m * n, by simp [e, e', mul_smul], by
        have := D.conj_mem_fixer n⁻¹ h'
        rw [Set.smul_set_singleton, e, map_inv, inv_smul_smul] at this
        simpa [mul_assoc] using mul_mem h this⟩ }

def Building : Type _ := Quotient D.buildingSetoid

instance : MulAction G D.Building where
  smul g := Quotient.map' (fun p => (g * p.1, p.2)) fun _ _ ⟨n, e, h⟩ =>
    ⟨n, e, by simpa [mul_assoc] using h⟩
  one_smul p := Quotient.inductionOn' p fun p => congrArg Quotient.mk'' (by simp)
  mul_smul g h p := Quotient.inductionOn' p fun p => congrArg Quotient.mk'' (by simp [mul_assoc])

def embed (x : Apartment P) : D.Building := Quotient.mk'' (1, x)

def buildingDist {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (E : EuclideanForm P V)
    (p q : D.Building) : ℝ :=
  sInf {r | ∃ (g : G) (x y : V), p = g • D.embed (E.coord x) ∧ q = g • D.embed (E.coord y) ∧
    r = dist x y}

open SphericalFunctions (heckeOperator)

variable {C : Type*} [Field C]

def iwasawaExponent (g : G) : Y :=
  Classical.epsilon fun m => ∃ u ∈ D.unipotent, ∃ t, D.IsTorusPower m t ∧ ∃ k ∈ D.hyperspecial,
    g = u * t * k

structure IsUnramifiedGeneric (ψ : D.unipotent →* C) : Prop where
  eq_one_of_notMem : ∀ α : ι × ℤ, α.1 ∉ b.support → ∀ u : D.unipotent, u.1 ∈ D.U α → ψ u = 1
  eq_one : ∀ a ∈ b.support, ∀ u : D.unipotent, u.1 ∈ D.U (a, 1 - scale D.q a) → ψ u = 1
  exists_ne_one : ∀ a ∈ b.support, ∃ u : D.unipotent, u.1 ∈ D.U (a, -scale D.q a) ∧ ψ u ≠ 1

variable {A : Type*} [CommRing A] [Algebra C A]

def IsWhittaker (ψ : D.unipotent →* C) (W : G → A) : Prop :=
  ∀ (u : D.unipotent), ∀ k ∈ D.hyperspecial, ∀ g, W (u * g * k) = ψ u • W g

variable [Fintype ι] (rt : ℕ → C)

def sphericalVector (z : AddChar Y A) (g : G) : A :=
  halfModulus b rt D.q (D.iwasawaExponent g) • z (D.iwasawaExponent g)

def sphericalFunction (z : AddChar Y A) : G → A :=
  mean C D.hyperspecial (D.sphericalVector rt z)

def IsHeckeEigenfunction (z : AddChar Y A) (W : G → A) : Prop :=
  ∀ a g, heckeOperator D.hyperspecial a W g =
    heckeOperator D.hyperspecial a (D.sphericalVector rt z) 1 * W g

def satakeTransform (T : HeckeAlgebra C D.hyperspecial) : AddMonoidAlgebra C Y :=
  T.coeff.sum fun y c => AddMonoidAlgebra.single (D.iwasawaExponent y.out)
    (c * halfModulus b rt D.q (D.iwasawaExponent y.out))

omit [Fintype ι] in
def jacquetIntegral (ψ : D.unipotent →* C) (n : G) (f : G → A) (x : Apartment P) (g : G) : A :=
  let J := (D.parahoric x).subgroupOf D.unipotent
  let S := (MulAction.stabilizer D.unipotent (g : G ⧸ D.hyperspecial)).subgroupOf J
  (((D.hyperspecial.subgroupOf D.unipotent).relIndex J : C) / S.index) •
    ∑ᶠ u : J ⧸ S, ψ u.out.1⁻¹ • f (n * u.out.1 * g)

end ValuedRootDatum

def cocharacter (P : RootDatum ι X Y) {K : Type*} [Field K] (l : Y) (c : Kˣ) : AddChar X Kˣ where
  toFun χ := c ^ P.toLinearMap χ l
  map_zero_eq_one' := by simp
  map_add_eq_mul' χ χ' := by simp [zpow_add]

def weylElement (P : RootDatum ι X Y) {K G : Type*} [Field K] [Group G] (x : ι → AddChar K G) (a : ι)
    (c : Kˣ) : G :=
  x a c * x (P.reflectionPerm a a) (-(c⁻¹ : Kˣ)) * x a c

structure Pinning (R K G : Type*) [CommRing R] [Field K] [Algebra R K] [Group G] where
  x : ι → AddChar K G
  h : AddChar X Kˣ →* G
  x_injective (a : ι) : Function.Injective (x a)
  h_injective : Function.Injective h
  h_mul_x (t : AddChar X Kˣ) (a : ι) (c : K) : h t * x a c = x a (t (P.root a) * c) * h t
  commutator_mem (a a' : ι) (c c' : K) : P.root a ≠ -P.root a' → ⁅x a c, x a' c'⁆ ∈
    Subgroup.closure {g | ∃ (e : ι) (p q : ℕ) (r : R), 0 < p ∧ 0 < q ∧
      P.root e = p • P.root a + q • P.root a' ∧ g = x e (algebraMap R K r * c ^ p * c' ^ q)}
  weylElement_eq (a : ι) (c : Kˣ) :
    weylElement P x a c = h (cocharacter P (P.coroot a) c) * weylElement P x a 1
  weylElement_mul_x (a a' : ι) : ∃ η : Rˣ, ∀ c, weylElement P x a 1 * x a' c =
    x (P.reflectionPerm a a') (algebraMap R K η * c) * weylElement P x a 1
  weylElement_mul_x_self (a : ι) (c : K) :
    weylElement P x a 1 * x a c = x (P.reflectionPerm a a) (-c) * weylElement P x a 1
  eq_one (t : AddChar X Kˣ) : ∀ u ∈ Subgroup.closure {g | ∃ a c, b.IsPos a ∧ g = x a c},
    h t * u ∈ Subgroup.closure {g | ∃ a c, ¬b.IsPos a ∧ g = x a c} → h t * u = 1
  closure_eq_top : h.range ⊔ Subgroup.closure {g | ∃ a c, g = x a c} = ⊤

structure Pinning.Induces {b : P.Base} {R K G : Type*} [CommRing R] [Field K] [Algebra R K] [Group G]
    (p : Pinning b R K G) (ϖ : Kˣ) (D : ValuedRootDatum b G) : Prop where
  mem_U (a : ι) (k : ℤ) (g : G) :
    g ∈ D.U (a, k) ↔ ∃ r : R, g = p.x a (algebraMap R K r * (ϖ ^ k : Kˣ))
  N_eq : D.N = p.h.range ⊔ Subgroup.closure (Set.range fun a => weylElement P p.x a 1)
  torus_eq : D.torus = p.h.range
  mem_compactTorus (t : AddChar X Kˣ) :
    p.h t ∈ D.compactTorus ↔ ∀ χ, (t χ : K) ∈ (algebraMap R K).range
  isTorusPower (l : Y) : D.IsTorusPower l (p.h (cocharacter P l ϖ))

end Science.SplitGroups
