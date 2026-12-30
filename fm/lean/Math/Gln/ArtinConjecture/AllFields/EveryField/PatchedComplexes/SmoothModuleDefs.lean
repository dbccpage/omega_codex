import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory Limits Topology _root_.ArtinAllFields.OperatorCalculus
variable {R R' G H ι : Type} [CommRing R] [CommRing R'] [Group G] [Group H]

variable (R G) in
abbrev RepCochainComplex := CochainComplex (Rep.{0} R G) ℤ

abbrev one : Rep.{0} R G ⥤ RepCochainComplex R G := HomologicalComplex.single _ _ 0

def lin (V V' : Rep.{0} R G) (f : V → V') : V ⟶ V' := if h : ∃ φ : V ⟶ V', ⇑φ.hom = f then h.choose else 0

def gen (V : Rep.{0} R G) (A : Set V) : Submodule R V := .span R (⋃ g, V.ρ g '' A)

abbrev quo (V : Rep.{0} R G) (A : Set V) : Rep.{0} R G := .of <| V.ρ.quotient (gen V A) fun g => Submodule.span_le.2 <| by
  rintro _ ⟨_, ⟨h, rfl⟩, a, ha, rfl⟩
  exact Submodule.subset_span (Set.mem_iUnion.2 ⟨g * h, a, ha, by simp⟩)

variable (R) in
abbrev perm (J : Subgroup G) : Rep.{0} R G := .of (X := G ⧸ J →₀ R)
  ⟨⟨fun g => Finsupp.lmapDomain R R (g • ·), by ext; simp⟩, fun _ _ => by ext; simp [mul_smul]⟩

structure Semi (φ : R →+* R') (V : Rep.{0} R G) (V' : Rep.{0} R' G) where
  f : V →ₛₗ[φ] V'
  eqv : ∀ g v, f (V.ρ g v) = V'.ρ g (f v)

def IsBC {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M'] {φ : R →+* R'} (f : M →ₛₗ[φ] M') : Prop :=
  ∃ (ι : Type) (b : Module.Basis ι R M) (b' : Module.Basis ι R' M'), ∀ k, f (b k) = b' k

structure ComplexBaseChangeData (φ : R →+* R') (V : RepCochainComplex R G) (V' : RepCochainComplex R' G) where
  η : ∀ i, Semi φ (V.X i) (V'.X i)
  d : ∀ i j v, (η j).f ((V.d i j).hom v) = (V'.d i j).hom ((η i).f v)
  bc : ∀ i, IsBC (η i).f

section
variable [TopologicalSpace G]

def IsSmoothRep : ObjectProperty (Rep.{0} R G) := fun V => ∀ v, ∀ᶠ g in 𝓝 1, V.ρ g v = v

variable (𝔅 : Set (G × H × R))

def indSub (V : Rep.{0} R H) : Submodule R (G → V) where
  carrier := {f | (∀ b ∈ 𝔅, ∀ g, b.2.2 • V.ρ b.2.1 (f (g * b.1)) = f g) ∧ (∀ᶠ x in 𝓝 1, ∀ g, f (x * g) = f g) ∧
    ∃ C, IsCompact C ∧ ∀ g, (∀ b ∈ 𝔅, g * b.1 ∉ C) → f g = 0}
  zero_mem' := ⟨by simp, by simp, ∅, by simp⟩
  add_mem' := fun ⟨a, c, C, k, e⟩ ⟨a', c', C', k', e'⟩ => ⟨fun b h _ => by simp [a b h, a' b h],
    (c.and c').mono fun _ h _ => by simp [h.1, h.2], _, k.union k', fun g h => by
      simp [e g fun b m n => h b m (.inl n), e' g fun b m n => h b m (.inr n)]⟩
  smul_mem' := fun r _ ⟨a, c, C, k, e⟩ => ⟨fun b h _ => by simp only [Pi.smul_apply, map_smul, ← smul_comm r, a b h],
    c.mono fun _ h _ => by simp [h], _, k, fun g h => by simp [e g h]⟩

variable [IsTopologicalGroup G]

variable {𝔅} in
theorem left_mem {V f} (h : f ∈ indSub 𝔅 V) (x : G) : (fun g => f (x⁻¹ * g)) ∈ indSub 𝔅 V := by
  obtain ⟨a, c, C, k, e⟩ := h
  have t : Filter.Tendsto (x⁻¹ * · * x) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact ⟨fun b h g => by simpa only [mul_assoc] using a b h (x⁻¹ * g), (t.eventually c).mono fun _ h g => by simpa [mul_assoc] using h (x⁻¹ * g),
    _, k.image (continuous_const_mul x), fun g h => e _ fun b m n => h b m ⟨_, n, by simp [mul_assoc]⟩⟩

def indRho (V : Rep.{0} R H) : Representation R G (indSub 𝔅 V) where
  toFun x := (LinearMap.funLeft R V (x⁻¹ * ·)).restrict fun _ h => left_mem h x
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (by simp))
  map_mul' _ _ := LinearMap.ext fun f => Subtype.ext (funext fun g => congrArg f.1 (by simp [mul_assoc]))

@[simp] theorem indRho_apply (V x f g) : (indRho 𝔅 V x f).1 g = f.1 (x⁻¹ * g) := rfl

def indMap {V V' : Rep.{0} R H} (φ : V ⟶ V') : (indRho 𝔅 V).IntertwiningMap (indRho 𝔅 V') :=
  ⟨(φ.hom.toLinearMap.compLeft G).restrict fun f ⟨a, c, C, k, e⟩ => ⟨fun b h g => by
      simpa [Rep.hom_comm_apply] using congrArg φ.hom (a b h g),
    c.mono fun _ h g => congrArg φ.hom (h g), C, k, fun g h => by simp [e g h]⟩, fun _ => rfl⟩

@[simp] theorem indMap_apply {V V' : Rep.{0} R H} (φ : V ⟶ V') (f g) : (indMap 𝔅 φ f).1 g = φ.hom (f.1 g) := rfl

@[reducible] def ind : Rep.{0} R H ⥤ Rep.{0} R G where
  obj V := .of (indRho 𝔅 V)
  map φ := Rep.ofHom (indMap 𝔅 φ)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (ind 𝔅).Additive := ⟨rfl⟩
instance : (ind 𝔅).Linear R := ⟨fun _ _ => rfl⟩
end

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Preadditive 𝒞] [Category 𝒟] [Preadditive 𝒟]

def Within (b : ℕ) (V : CochainComplex 𝒞 ℤ) : Prop := ∀ i : ℤ, b < i.natAbs → IsZero (V.X i)

abbrev onComplexes (Φ : 𝒞 ⥤ 𝒟) [Φ.Additive] : CochainComplex 𝒞 ℤ ⥤ CochainComplex 𝒟 ℤ := Φ.mapHomologicalComplex _

variable (𝒞 ι) in
structure Kos where
  C : CochainComplex 𝒞 ℤ
  U : ι → (C ⟶ C)
  comm : ∀ i j, U i ≫ U j = U j ≫ U i

instance : Category (Kos ι 𝒞) where
  Hom A B := {f : A.C ⟶ B.C // ∀ i, A.U i ≫ f = f ≫ B.U i}
  id _ := ⟨𝟙 _, by simp⟩
  comp f g := ⟨f.1 ≫ g.1, fun i => by rw [reassoc_of% f.2 i, g.2, Category.assoc]⟩

def Kos.of (C : CochainComplex 𝒞 ℤ) (U : ι → (C ⟶ C)) : Kos ι 𝒞 :=
  ⟨C, if ∀ i j, U i ≫ U j = U j ≫ U i then U else 0, by split_ifs with h; exacts [h, fun _ _ => rfl]⟩

section
variable [HasBinaryBiproducts 𝒞]
open CochainComplex

def Kos.cone (k : ι) : Kos ι 𝒞 ⥤ Kos ι 𝒞 where
  obj A := ⟨mappingCone (A.U k), fun i => mappingCone.map _ _ _ _ (A.comm k i), fun i j => by simp only [← mappingCone.map_comp, A.comm i j]⟩
  map f := ⟨mappingCone.map _ _ _ _ (f.2 k), fun i => by simp only [← mappingCone.map_comp, f.2 i]⟩
  map_id _ := Subtype.ext (mappingCone.map_id _)
  map_comp f g := Subtype.ext (mappingCone.map_comp _ _ _ _ _ (f.2 k) _ _ (g.2 k))

def Kos.cones : List ι → Kos ι 𝒞 ⥤ Kos ι 𝒞
  | [] => 𝟭 _
  | k :: l => cones l ⋙ cone k

def kos [Fintype ι] : Kos ι 𝒞 ⥤ CochainComplex 𝒞 ℤ := Kos.cones Finset.univ.toList ⋙ { obj := Kos.C, map := Subtype.val }

def Kos.incl (A : Kos ι 𝒞) : ∀ l, A.C ⟶ ((cones l).obj A).C
  | [] => 𝟙 _
  | _ :: l => A.incl l ≫ mappingCone.inr _
end

def tot (Φ : 𝒞 ⥤ OperatorCalculus.Cx R) [Φ.Additive] : CochainComplex 𝒞 ℤ ⥤ OperatorCalculus.Cx R := onComplexes Φ ⋙ HomologicalComplex₂.totalFunctor _ _ _ _

def totMap {Φ Ψ : 𝒞 ⥤ OperatorCalculus.Cx R} [Φ.Additive] [Ψ.Additive] (T : Φ ⟶ Ψ) : tot Φ ⟶ tot Ψ :=
  Functor.whiskerRight (NatTrans.mapHomologicalComplex T _) _

def NaturallyHomotopic {Φ Ψ : 𝒞 ⥤ OperatorCalculus.Cx R} (T T' : Φ ⟶ Ψ) : Prop :=
  ∃ h : ∀ V, Homotopy (T.app V) (T'.app V), ∀ V V' (f : V ⟶ V') i j, (Φ.map f).f i ≫ (h V').hom i j = (h V).hom i j ≫ (Ψ.map f).f j

def Betti (u : R) (Y : OperatorCalculus.Cx R) (r : ℤ → ℕ) : Prop := ∀ i, ∃ k : ℕ, RankAt (.id R) (u ^ k • 𝟙 Y) i (r i)

def Perf (u : R) (Y : OperatorCalculus.Cx R) : Prop := ∃ r : ℤ →₀ ℕ, Betti u Y r

def Isog (u : R) {Y Y' : OperatorCalculus.Cx R} (f : Y ⟶ Y') : Prop := ∃ g, Htpy (f ≫ g) (u • 𝟙 _) ∧ Htpy (g ≫ f) (u • 𝟙 _)

def IsIsogenyQuasiIsoUpToScalar (u : R) {V V' : RepCochainComplex R G} (f : V ⟶ V') : Prop := ∀ i (x : V.X (i + 1)) (y : V'.X i), (V.d _ (i + 1 + 1)).hom x = 0 →
  (f.f _).hom x = (V'.d _ _).hom y → ∃ (a : V.X i) (b : V'.X (i - 1)), u • x = (V.d _ _).hom a ∧ u • y = (f.f _).hom a + (V'.d _ _).hom b

def Near (x : R →+* R') {Y Y' : OperatorCalculus.Cx R} (f : Y ⟶ Y') : Prop := Null x (𝟙 (CochainComplex.mappingCone f))

end ArtinAllFields.EF.Sh
