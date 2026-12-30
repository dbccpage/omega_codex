import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.Statements
import Gln.Functoriality.SmallRank.ModuliSpaces.PELLocalTheory.PlacesAsIdeals
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.EndomorphismBaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.UnramifiedAlgebraPoints
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.Schemes.Frobenius
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.DerivationMonomials
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension
variable {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g}
section tan
variable {T C : Type} [CommRing T] [Algebra κ T] [AddCommGroup C] [Module κ C]
theorem tau_app (d : X.Lie) (I : Ideal T) (hI : I * I = ⊥) (s : T →ₐ[κ] DualNumber κ) (f : I →ₗ[κ] κ)
    (hs : ∀ a : I, s a = TrivSqZeroExt.inr (f a)) (z : I ⊗[κ] d.V) :
    P.map X s (d.τ T I hI z) = tv d (TensorProduct.lid κ d.V (LinearMap.rTensor d.V f z)) := by
  induction z with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    have h1 : s a ∈ dualNumberEpsIdeal κ := by
      change (s a).fst = 0
      rw [hs]; rfl
    have he : (DualNumber.eps : DualNumber κ) ∈ dualNumberEpsIdeal κ := rfl
    rw [d.nat _ _ s _ (dualNumberEpsIdeal κ) hI dualNumberEpsIdeal_mul_self₂ a ⟨s a, h1⟩ v rfl, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, tangentVector_smul]
    refine (d.nat _ _ (sc (f a)) _ _ dualNumberEpsIdeal_mul_self₂ dualNumberEpsIdeal_mul_self₂ ⟨DualNumber.eps, he⟩ ⟨s a, h1⟩ v ?_).symm
    change sc (f a) DualNumber.eps = s a
    rw [hs]
    ext <;> simp [sc]
theorem tan_lin (d : X.Lie) (I : Ideal T) (hI : I * I = ⊥) (y : X.P T) (hy : P.map X (Ideal.Quotient.mkₐ κ I) y = 0)
    (s : C → T →ₐ[κ] DualNumber κ) (f : C →ₗ[κ] (I →ₗ[κ] κ)) (hs : ∀ c (a : I), s c a = TrivSqZeroExt.inr (f c a)) :
    ∃ L : C →ₗ[κ] d.V, ∀ c, P.map X (s c) y = tv d (L c) := by
  obtain ⟨z, rfl⟩ := (d.range T I hI y).2 hy
  exact ⟨(TensorProduct.lid κ d.V).toLinearMap ∘ₗ (LinearMap.applyₗ z) ∘ₗ (LinearMap.rTensorHom d.V) ∘ₗ f,
    fun c => tau_app d I hI (s c) (f c) (hs c) z⟩
end tan
section dn
variable {R R' : Type} [CommRing R] [Algebra κ R] [CommRing R'] [Algebra κ R']
def dn (φ : R →ₐ[κ] R') : DualNumber R →ₐ[κ] DualNumber R' where
  toFun t := TrivSqZeroExt.inl (φ t.fst) + TrivSqZeroExt.inr (φ t.snd)
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · simp
    · simp [TrivSqZeroExt.snd_mul]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' c := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
@[simp] theorem dn_fst (φ : R →ₐ[κ] R') (t) : (dn φ t).fst = φ t.fst := by simp [dn]
@[simp] theorem dn_snd (φ : R →ₐ[κ] R') (t) : (dn φ t).snd = φ t.snd := by simp [dn]
def derOf (h : R →ₐ[κ] DualNumber R) (hf : ∀ u, (h u).fst = u) : Derivation κ R R :=
  Derivation.mk' ((TrivSqZeroExt.sndHom R R).restrictScalars κ ∘ₗ h.toLinearMap) fun a b => by
    simp [TrivSqZeroExt.snd_mul, hf, mul_comm]
theorem derOf_apply (h : R →ₐ[κ] DualNumber R) (hf : ∀ u, (h u).fst = u) (u : R) : derOf h hf u = (h u).snd := rfl
end dn
end DerivedPatching.DerivationMonomials
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace DerivedPatching.DerivationMonomials
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension
variable {κ : Type} [Field κ] {g : ℕ} {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A]
theorem sub_of_grp {S : MiddleDegreeVanishing.PointSubfunctor₂ X} (h : S.IsGrp) : Sub (X := X) S where
  zero T _ _ := (h T).1
  add T _ _ x y hx hy := by
    have := (h T).2 x (-y) hx (by simpa using (h T).2 0 y (h T).1 hy)
    simpa using this
  neg T _ _ x hx := by simpa using (h T).2 0 x (h T).1 hx
theorem der_ex {S : Fn X} {x₀ : X.P A} (r : Rep X S A x₀) (hS : Sub S) (ε : A →ₐ[κ] κ) (hε : P.map X ε x₀ = 0)
    (d : X.Lie) (v : d.V) (hv : S _ (tv d v)) : ∃ h : A →ₐ[κ] DualNumber A, (∀ u, (h u).fst = u) ∧
      P.map X ((dn ε).comp h) x₀ = tv d v := by
  let inc : A →ₐ[κ] DualNumber A := TrivSqZeroExt.inlAlgHom κ A A
  let js : DualNumber κ →ₐ[κ] DualNumber A := dn (Algebra.ofId κ A)
  have hz : P.map X (TrivSqZeroExt.fstHom κ κ κ) (tv d v) = 0 := (exists_tv_eq_iff_map_fst_eq_zero d _).1 ⟨v, rfl⟩
  obtain ⟨h, hh⟩ := r.ex (hS.add _ _ _ (r.mem inc) (r.nat hv js))
  have e1 : (TrivSqZeroExt.fstHom κ A A).comp js = (Algebra.ofId κ A).comp (TrivSqZeroExt.fstHom κ κ κ) :=
    AlgHom.ext fun t => by simp [js]
  have e2 : (TrivSqZeroExt.fstHom κ A A).comp inc = AlgHom.id κ A := AlgHom.ext fun t => by simp [inc]
  have e3 : (dn ε).comp js = AlgHom.id κ _ := AlgHom.ext fun t => by
    ext <;> simp [js, Algebra.ofId_apply]
  have e4 : (dn ε).comp inc = (TrivSqZeroExt.inlAlgHom κ κ κ).comp ε := AlgHom.ext fun t => by
    ext <;> simp [inc]
  refine ⟨h, ?_, ?_⟩
  · have : (TrivSqZeroExt.fstHom κ A A).comp h = AlgHom.id κ A := r.inj (by
      rw [← map_map, hh, map_add, map_map, map_map, e1, e2, ← map_map, hz, map_zero, add_zero, map_id])
    exact fun u => DFunLike.congr_fun this u
  · rw [← map_map, hh, map_add, map_map, map_map, e3, e4, ← map_map, hε, map_zero, zero_add, map_id]
def kk {r : ℕ} (ε : A →ₐ[κ] κ) (D : Fin r → Derivation κ A A) : A →ₐ[κ] TrivSqZeroExt κ (Fin r → κ) where
  toFun u := TrivSqZeroExt.inl (ε u) + TrivSqZeroExt.inr (fun i => ε (D i u))
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext i
    · simp
    · simp [TrivSqZeroExt.snd_mul, add_comm]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp
  commutes' c := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]
section
variable {r : ℕ}
abbrev sI (κ : Type) [Field κ] (r : ℕ) : Ideal (TrivSqZeroExt κ (Fin r → κ)) := RingHom.ker (TrivSqZeroExt.fstHom κ κ (Fin r → κ))
theorem squareZeroIdeal_mul_self : sI κ r * sI κ r = ⊥ := by
  refine le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => ?_)
  have h1 : a.fst = 0 := ha
  have h2 : b.fst = 0 := hb
  rw [Ideal.mem_bot]
  ext <;> simp [h1, h2]
def sJ : ((Fin r → κ) →ₗ[κ] κ) →ₗ[κ] (sI κ r →ₗ[κ] κ) :=
  LinearMap.lcomp κ κ ((TrivSqZeroExt.sndHom κ (Fin r → κ)) ∘ₗ (sI κ r).subtype.restrictScalars κ) 
theorem indep_fun {x₀ : X.P A} (ε : A →ₐ[κ] κ) (hε : P.map X ε x₀ = 0)
    (d : X.Lie) (b : Fin r → d.V) (hb : LinearIndependent κ b) (D : Fin r → Derivation κ A A)
    (hD : ∀ i, P.map X ((TrivSqZeroExt.map (LinearMap.proj i : (Fin r → κ) →ₗ[κ] κ)).comp (kk ε D)) x₀ = tv d (b i)) :
    LinearIndependent κ fun i => ε.toLinearMap ∘ₗ (D i).toLinearMap := by
  have hy : P.map X (T' := TrivSqZeroExt κ (Fin r → κ) ⧸ sI κ r) (Ideal.Quotient.mkₐ κ (sI κ r)) (P.map X (kk ε D) x₀) = 0 := by
    have : (Ideal.Quotient.mkₐ κ (sI κ r)).comp (kk ε D) = (Algebra.ofId κ _).comp ε := by
      refine AlgHom.ext fun t => Ideal.Quotient.eq.2 ?_
      simp [RingHom.mem_ker, TrivSqZeroExt.algebraMap_eq_inl, kk]
    rw [map_map, this, ← map_map, hε, map_zero]
  obtain ⟨L, hL⟩ := tan_lin d (sI κ r) squareZeroIdeal_mul_self _ hy (fun c => TrivSqZeroExt.map c) sJ (fun c a => by
    have : (a : TrivSqZeroExt κ (Fin r → κ)).fst = 0 := a.2
    ext <;> simp [this, sJ])
  have hLi : ∀ i, L (LinearMap.proj i) = b i := fun i => tangentVector_injective d (by rw [← hL, map_map, hD])
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let cc : (Fin r → κ) →ₗ[κ] κ := ∑ i, c i • LinearMap.proj i
  have h1 : (TrivSqZeroExt.map cc).comp (kk ε D) = (TrivSqZeroExt.inlAlgHom κ κ κ).comp ε := AlgHom.ext fun u => by
    have := congrArg (fun l => l u) hc
    ext
    · simp [kk]
    · simpa [kk, cc] using this
  have h2 : L cc = 0 := tangentVector_injective d (by rw [← hL, map_map, h1, ← map_map, hε, map_zero, map_zero])
  have h3 : ∑ i, c i • b i = 0 := by
    rw [← h2]; simp [cc, hLi]
  exact Fintype.linearIndependent_iff.1 hb c h3
end
end DerivedPatching.DerivationMonomials
namespace DerivedPatching
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension DerivationMonomials
theorem tangent_lowerBound_holds : TanLow := by
  intro κ _ p g n r X d S b hp hp0 hS hO hb hT
  have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  obtain ⟨A, _, _, x₀, _, hn, hr⟩ := ord_rep hO
  have hs : Sub (X := X) S := sub_of_grp hS
  obtain ⟨ε, hε⟩ := hr.ex (hs.zero κ)
  have hv : ∀ i, S _ (tv d (b i)) := fun i => by
    have := hT i MiddleDegreeVanishing.DifferentialTangentAction.span_sq
    rwa [MiddleDegreeVanishing.DifferentialTangentAction.tan_eq] at this
  choose h hf hE using fun i => der_ex hr hs ε hε d (b i) (hv i)
  have hi := indep_fun ε hε d b hb (fun i => derOf (h i) (hf i)) (fun i => by
    rw [← hE i]
    congr 2
    refine AlgHom.ext fun u => ?_
    ext
    · simp [kk, hf]
    · simp [kk, derOf_apply])
  have := lower_alg (p := p) ε _ hi
  simpa [hn] using this
end DerivedPatching
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing
namespace FrobeniusKernelRepresentation
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder DerivationCotangentSquare CotangentRankSurjectivity

variable {κ : Type} [Field κ] {g g' : ℕ} {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A]

def RepBy (S : PointSubfunctor₂ X) (x₀ : X.P A) : Prop := ∀ (T : Type) [CommRing T] [Algebra κ T] (x : X.P T),
  (S T x ↔ ∃ h : A →ₐ[κ] T, P.map X h x₀ = x) ∧ ∀ h h' : A →ₐ[κ] T, P.map X h x₀ = P.map X h' x₀ → h = h'

theorem app_map {Y : AbS κ g'} (φ : Hom X Y) {T : Type} [CommRing T] [Algebra κ T] (u : A →ₐ[κ] T) (x : X.P A) :
    Hom.app φ _ (P.map X u x) = P.map Y u (Hom.app φ _ x) := Hom.app_res φ _ _ x

theorem ker_ideal {Y : AbS κ g'} (z : Y.P A) : ∃ J : Ideal A, ∀ (T : Type) [CommRing T] [Algebra κ T]
    (u : A →ₐ[κ] T), P.map Y u z = 0 ↔ J ≤ RingHom.ker u := by
  haveI : IsProper Y.f := Y.bundle.proper
  obtain ⟨J, hJ⟩ := UnitaryShimuraModels.Md.IsClosedCondition.eq Y.f z.1 (0 : Y.P A).1 (z.2.trans (0 : Y.P A).2.symm)
  refine ⟨J, fun T _ _ u => ?_⟩
  have e : (P.map Y u z = 0) ↔ spm u.toRingHom ≫ z.1 = spm u.toRingHom ≫ (0 : Y.P A).1 := by
    constructor
    · intro h
      exact congrArg Subtype.val (h.trans (map_zero (P.map Y u)).symm)
    · intro h
      exact (Subtype.ext h).trans (map_zero (P.map Y u))
  exact e.trans (hJ T u.toRingHom)

theorem representedBy_quotient₂ {S S' : PointSubfunctor₂ X} {x₀ : X.P A} (hr : RepBy S x₀) (J : Ideal A)
    (hS : ∀ (T : Type) [CommRing T] [Algebra κ T] (u : A →ₐ[κ] T), S' T (P.map X u x₀) ↔ J ≤ RingHom.ker u)
    (hle : S'.le S) : RepBy S' (P.map X (Ideal.Quotient.mkₐ κ J) x₀) := by
  intro T _ _ x
  refine ⟨⟨fun hx => ?_, ?_⟩, fun h h' e => ?_⟩
  · obtain ⟨u, rfl⟩ := ((hr T x).1).1 (hle T x hx)
    refine ⟨Ideal.Quotient.liftₐ J u fun a ha => (hS T u).1 hx ha, ?_⟩
    rw [pmap_comp]
    congr 1
  · rintro ⟨u, rfl⟩
    rw [pmap_comp]
    refine (hS T _).2 fun a ha => ?_
    have : Ideal.Quotient.mk J a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 ha
    show u (Ideal.Quotient.mk J a) = 0
    rw [this, map_zero]
  · rw [pmap_comp, pmap_comp] at e
    have := (hr T x).2 _ _ e
    refine AlgHom.ext fun q => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact DFunLike.congr_fun this a

theorem ord_ker {S : PointSubfunctor₂ X} {n : ℕ} (h : Ord X S n) {Y : AbS κ g'} (φ : Hom X Y) :
    ∃ n', n' ≤ n ∧ Ord X (S.ker φ) n' := by
  obtain ⟨A, _, _, x₀, hf, _, hn, hr⟩ := h
  obtain ⟨J, hJ⟩ := ker_ideal (Hom.app φ _ x₀)
  have hfin : Module.Finite κ (A ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ κ J).toLinearMap (Ideal.Quotient.mkₐ_surjective κ J)
  refine ⟨Module.finrank κ (A ⧸ J), ?_, A ⧸ J, inferInstance, inferInstance, _, hfin, inferInstance, rfl,
    representedBy_quotient₂ (S := S) hr J ?_ fun T _ _ x hx => hx.1⟩
  · have := LinearMap.finrank_range_le (Ideal.Quotient.mkₐ κ J).toLinearMap
    rw [LinearMap.range_eq_top.2 (Ideal.Quotient.mkₐ_surjective κ J), finrank_top, hn] at this
    exact this
  · intro T _ _ u
    constructor
    · rintro ⟨-, h⟩
      rw [app_map] at h
      exact (hJ T u).1 h
    · intro h
      exact ⟨((hr T _).1).2 ⟨u, rfl⟩, by rw [app_map]; exact (hJ T u).2 h⟩

def ptsEquiv {S : PointSubfunctor₂ X} {x₀ : X.P A} (hr : RepBy S x₀) : (A →ₐ[κ] κ) ≃ {x : X.P κ // S κ x} :=
  Equiv.ofBijective (fun f => ⟨P.map X f x₀, ((hr κ _).1).2 ⟨f, rfl⟩⟩)
    ⟨fun f f' e => (hr κ (0 : X.P κ)).2 f f' (congrArg Subtype.val e), fun x => by
      obtain ⟨f, hf⟩ := ((hr κ x.1).1).1 x.2
      exact ⟨f, Subtype.ext hf⟩⟩

theorem frob_eq {Y Y' : AbS κ g'} {gA : Y'.A ⟶ Y.A} {F : Hom Y Y'} {σ₀ : κ →+* κ} {Q : ℕ} (hb : IsBC σ₀ Y Y' gA)
    (hF : IsFrob gA Q F) (T : Type) [CommRing T] [Algebra κ T] (σ : T →+* T) (hσ : ∀ y, σ y = y ^ Q)
    (y y' : Y.P T) (e : spm σ ≫ y.1 = spm σ ≫ y'.1) : Hom.app F _ y = Hom.app F _ y' := by
  apply Subtype.ext
  exact hb.pb.hom_ext (by rw [hF T σ y hσ, hF T σ y' hσ, e]) (by rw [(Hom.app F _ y).2, (Hom.app F _ y').2])

theorem char_alg (T : Type) [CommRing T] [Algebra κ T] {p : ℕ} (h : (p : κ) = 0) : (p : T) = 0 := by
  rw [← map_natCast (algebraMap κ T), h, map_zero]

theorem frob_kills [IsAlgClosed κ] [Module.Finite κ A] {S : PointSubfunctor₂ X} {x₀ : X.P A} (hr : RepBy S x₀)
    {Y Y' : AbS κ g'} {gA : Y'.A ⟶ Y.A} {F : Hom Y Y'} {σ₀ : κ →+* κ} {p f : ℕ} (hp : p.Prime) (hp0 : (p : κ) = 0)
    (hb : IsBC σ₀ Y Y' gA) (hF : IsFrob gA (p ^ f) F) (φ : Hom X Y) (hQ : Module.finrank κ A ≤ p ^ f)
    (hz : ∀ x, S κ x → Hom.app φ _ x = 0) (T : Type) [CommRing T] [Algebra κ T] (x : X.P T) (hx : S T x) :
    Hom.app F _ (Hom.app φ _ x) = 0 := by
  obtain ⟨u, rfl⟩ := ((hr T x).1).1 hx
  obtain ⟨J, hJ⟩ := ker_ideal (Hom.app φ _ x₀)
  have hT : (p : T) = 0 := char_alg T hp0
  let σ := powCharRingHom T p f hp hT
  have hσ : ∀ y, σ y = y ^ p ^ f := fun y => rfl
  have hn : ∀ y ∈ J, y ^ p ^ f = 0 := fun y hy => pow_eq_zero_of_le hQ (pow_fin (κ := κ) y (nil_of_pts y fun t => by
    have : J ≤ RingHom.ker t := (hJ κ t).1 (by rw [← app_map]; exact hz _ (((hr κ _).1).2 ⟨t, rfl⟩))
    exact this hy))
  let ι : A ⧸ J →+* T := Ideal.Quotient.lift J (σ.comp u.toRingHom) fun a ha => by
    show σ (u a) = 0
    rw [hσ, ← map_pow, hn a ha, map_zero]
  have hc : spm σ ≫ spm u.toRingHom = spm ι ≫ spm (Ideal.Quotient.mkₐ κ J).toRingHom := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    rfl
  have hm : spm (Ideal.Quotient.mkₐ κ J).toRingHom ≫ (Hom.app φ _ x₀).1 =
      spm (Ideal.Quotient.mkₐ κ J).toRingHom ≫ (0 : Y.P A).1 := by
    have h0 : P.map Y (Ideal.Quotient.mkₐ κ J) (Hom.app φ _ x₀) = 0 := (hJ _ _).2 fun a ha => by
      exact Ideal.Quotient.eq_zero_iff_mem.2 ha
    exact congrArg Subtype.val (h0.trans (map_zero (P.map Y (Ideal.Quotient.mkₐ κ J))).symm)
  rw [app_map, ← map_zero (Hom.app F _)]
  apply frob_eq hb hF T σ hσ
  rw [← map_zero (P.map Y u)]
  show spm σ ≫ spm u.toRingHom ≫ _ = spm σ ≫ spm u.toRingHom ≫ _
  rw [← Category.assoc, ← Category.assoc, hc, Category.assoc, Category.assoc, hm]

theorem hom_eq_of {S : PointSubfunctor₂ X} {x₀ : X.P A} (hr : RepBy S x₀) {T : Type} [CommRing T] (ρ : κ →+* T) (a b : A →+* T)
    (ha : a.comp (algebraMap κ A) = ρ) (hb : b.comp (algebraMap κ A) = ρ) (e : spm a ≫ x₀.1 = spm b ≫ x₀.1) :
    a = b := by
  letI : Algebra κ T := ρ.toAlgebra
  let a' : A →ₐ[κ] T := { a with commutes' := fun r => RingHom.congr_fun ha r }
  let b' : A →ₐ[κ] T := { b with commutes' := fun r => RingHom.congr_fun hb r }
  have := (hr T (P.map X a' x₀)).2 a' b' (Subtype.ext e)
  exact RingHom.ext fun y => DFunLike.congr_fun this y

end FrobeniusKernelRepresentation
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing
namespace DualNumberDerivations
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder DerivationCotangentSquare CotangentRankSurjectivity FrobeniusKernelRepresentation

variable {κ T : Type} [Field κ] [CommRing T] [Algebra κ T]

structure EpsData (I : Ideal T) (e : I) (q : T →ₐ[κ] κ) (sn : T →ₗ[κ] κ) : Prop where
  sq : I * I = ⊥
  dec : ∀ y, y = algebraMap κ T (q y) + sn y • (e : T)
  mapIdealZero : ∀ a : I, q a = 0
  se : sn e = 1
  sa : ∀ c, sn (algebraMap κ T c) = 0

variable {I : Ideal T} {e : I} {q : T →ₐ[κ] κ} {sn : T →ₗ[κ] κ}

theorem eps_sq (E : EpsData I e q sn) : (e : T) * e = 0 := by
  have := Ideal.mul_mem_mul e.2 e.2
  rw [E.sq] at this
  exact this

theorem ext_of (E : EpsData I e q sn) {y y' : T} (h : q y = q y') (h' : sn y = sn y') : y = y' := by
  rw [E.dec y, E.dec y', h, h']

theorem epsilonCoeff_mul₂ (E : EpsData I e q sn) (y y' : T) : sn (y * y') = q y * sn y' + q y' * sn y := by
  have h : y * y' = algebraMap κ T (q y * q y') + (q y * sn y' + q y' * sn y) • (e : T) := by
    calc y * y' = (algebraMap κ T (q y) + sn y • (e : T)) * (algebraMap κ T (q y') + sn y' • (e : T)) :=
          congrArg₂ (· * ·) (E.dec y) (E.dec y')
      _ = _ := by
          simp only [Algebra.smul_def, map_add, map_mul]
          linear_combination (algebraMap κ T (sn y) * algebraMap κ T (sn y')) * eps_sq E
  rw [h, map_add, map_smul, E.sa, E.se]
  simp

theorem mem_I (E : EpsData I e q sn) (a : I) : ∃ c : κ, a = c • e := by
  refine ⟨sn a, Subtype.ext ?_⟩
  have := E.dec a
  rw [E.mapIdealZero, map_zero, zero_add] at this
  exact this

theorem tens_pure {V : Type} [AddCommGroup V] [Module κ V] (E : EpsData I e q sn) (w : I ⊗[κ] V) :
    ∃ v, w = e ⊗ₜ[κ] v := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a v =>
    obtain ⟨c, rfl⟩ := mem_I E a
    exact ⟨c • v, by rw [TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨v', rfl⟩ := hy
    exact ⟨v + v', by rw [TensorProduct.tmul_add]⟩

theorem tmul_inj {V : Type} [AddCommGroup V] [Module κ V] (E : EpsData I e q sn) (v : V) (h : e ⊗ₜ[κ] v = 0) :
    v = 0 := by
  let s : I →ₗ[κ] κ := { toFun := fun a => sn a, map_add' := fun a b => map_add sn _ _,
                         map_smul' := fun c a => map_smul sn c (a : T) }
  have := congrArg (fun w => TensorProduct.lid κ V (LinearMap.rTensor V s w)) h
  have h1 : s e = 1 := E.se
  simpa [h1] using this

variable {g : ℕ} {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A]

theorem tau_inj (E : EpsData I e q sn) (d : X.Lie) (v : d.V) (h : d.τ T I E.sq (e ⊗ₜ v) = 0) : v = 0 :=
  tmul_inj E v (d.inj _ _ E.sq (h.trans (map_zero _).symm))

theorem q_tau (E : EpsData I e q sn) (d : X.Lie) (v : d.V) : P.map X q (d.τ T I E.sq (e ⊗ₜ v)) = 0 := by
  have := d.nat T κ q I ⊥ E.sq (by simp) e 0 v (by simpa using E.mapIdealZero e)
  rw [this, TensorProduct.zero_tmul, map_zero]

theorem exists_tau (E : EpsData I e q sn) (d : X.Lie) (x : X.P T) (h : P.map X q x = 0) :
    ∃ v, x = d.τ T I E.sq (e ⊗ₜ v) := by
  have hq : P.map X (Ideal.Quotient.mkₐ κ I) x = 0 := by
    have e1 : Ideal.Quotient.mkₐ κ I = (Algebra.ofId κ (T ⧸ I)).comp q := by
      refine AlgHom.ext fun y => (Ideal.Quotient.mk_eq_mk_iff_sub_mem y (algebraMap κ T (q y))).2 ?_
      have h1 : y - algebraMap κ T (q y) = sn y • (e : T) := by
        nth_rewrite 1 [E.dec y]
        abel
      rw [h1]
      exact Submodule.smul_of_tower_mem _ _ e.2
    rw [e1, ← pmap_comp, h, map_zero]
  obtain ⟨w, rfl⟩ := (d.range _ _ E.sq x).2 hq
  obtain ⟨v, rfl⟩ := tens_pure E w
  exact ⟨v, rfl⟩

def derMap (E : EpsData I e q sn) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) : A →ₐ[κ] T where
  toFun y := algebraMap κ T (t y) + φ y • (e : T)
  map_one' := by simp [der_one h]
  map_mul' y y' := by
    simp only [map_mul, h y y', Algebra.smul_def, map_add]
    linear_combination (-algebraMap κ T (φ y) * algebraMap κ T (φ y')) * eps_sq E
  map_zero' := by simp
  map_add' y y' := by simp only [map_add, add_smul]; abel
  commutes' r := by
    have : φ (algebraMap κ A r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, der_one h, smul_zero]
    simp [this]

theorem augmentation_comp_derMap₂ (E : EpsData I e q sn) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) : q.comp (derMap E t φ h) = t :=
  AlgHom.ext fun y => by
    have := E.mapIdealZero e
    simp [derMap, this]

theorem epsilonCoeff_derMap₂ (E : EpsData I e q sn) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) (y : A) :
    sn (derMap E t φ h y) = φ y := by
  have := E.se
  simp [derMap, E.sa, this]

theorem isDer_smul_epsilonCoeff (E : EpsData I e q sn) (c : κ) : IsDer q (c • sn) := fun y y' => by
  simp only [LinearMap.smul_apply, epsilonCoeff_mul₂ E, smul_eq_mul]; ring

def scaleMap (E : EpsData I e q sn) (c : κ) : T →ₐ[κ] T := derMap E q (c • sn) (isDer_smul_epsilonCoeff E c)

theorem tau_scale (E : EpsData I e q sn) (d : X.Lie) (c : κ) (v : d.V) : P.map X (scaleMap E c) (d.τ T I E.sq (e ⊗ₜ v)) =
    d.τ T I E.sq (e ⊗ₜ (c • v)) := by
  have h1 : scaleMap E c e = ((c • e : I) : T) := by
    have h2 := E.se
    have h3 := E.mapIdealZero e
    simp [scaleMap, derMap, h2, h3]
  rw [d.nat _ _ (scaleMap E c) I I E.sq E.sq e (c • e) v h1, TensorProduct.smul_tmul]

theorem der_smul {t : A →ₐ[κ] κ} {φ : A →ₗ[κ] κ} (h : IsDer t φ) (c : κ) : IsDer t (c • φ) := fun y y' => by
  simp [h y y']; ring

theorem scaleMap_comp_derMap₂ (E : EpsData I e q sn) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) (c : κ) :
    (scaleMap E c).comp (derMap E t φ h) = derMap E t (c • φ) (der_smul h c) :=
  AlgHom.ext fun y => by
    have h1 := DFunLike.congr_fun (augmentation_comp_derMap₂ E t φ h) y
    have h2 := epsilonCoeff_derMap₂ E t φ h y
    simp only [AlgHom.comp_apply] at h1 ⊢
    refine ext_of E ?_ ?_
    · have h3 := DFunLike.congr_fun (augmentation_comp_derMap₂ E q (c • sn) (isDer_smul_epsilonCoeff E c)) (derMap E t φ h y)
      have h4 := DFunLike.congr_fun (augmentation_comp_derMap₂ E t (c • φ) (der_smul h c)) y
      simp only [AlgHom.comp_apply] at h3 h4
      rw [scaleMap, h3, h4, h1]
    · rw [scaleMap, epsilonCoeff_derMap₂, epsilonCoeff_derMap₂, LinearMap.smul_apply, LinearMap.smul_apply, h2]

end DualNumberDerivations
end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
noncomputable section
namespace MiddleDegreeVanishing
namespace DerivationTangentRank
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder DerivationCotangentSquare CotangentRankSurjectivity FrobeniusKernelRepresentation DualNumberDerivations

variable {κ T : Type} [Field κ] [CommRing T] [Algebra κ T]
variable {I : Ideal T} {e : I} {q : T →ₐ[κ] κ} {sn : T →ₗ[κ] κ}
variable {g : ℕ} {X : AbS κ g} {A : Type} [CommRing A] [Algebra κ A] {S : PointSubfunctor₂ X} {x₀ : X.P A}

theorem der_tan (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ)
    (h0 : P.map X t x₀ = 0) :
    ∃ v, P.map X (derMap E t φ h) x₀ = d.τ T I E.sq (e ⊗ₜ v) ∧ S T (d.τ T I E.sq (e ⊗ₜ v)) := by
  have hf : P.map X q (P.map X (derMap E t φ h) x₀) = 0 := by rw [pmap_comp, augmentation_comp_derMap₂, h0]
  obtain ⟨v, hv⟩ := exists_tau E d _ hf
  refine ⟨v, hv, ?_⟩
  rw [← hv]
  exact ((hr _ _).1).2 ⟨_, rfl⟩

theorem der_eq (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie) (t : A →ₐ[κ] κ) (φ φ' : A →ₗ[κ] κ) (h : IsDer t φ)
    (h' : IsDer t φ') (v v' : d.V) (hv : P.map X (derMap E t φ h) x₀ = d.τ T I E.sq (e ⊗ₜ v))
    (hv' : P.map X (derMap E t φ' h') x₀ = d.τ T I E.sq (e ⊗ₜ v')) (c : κ) (ev : v' = c • v) : φ' = c • φ := by
  have e1 : P.map X (derMap E t (c • φ) (der_smul h c)) x₀ = P.map X (derMap E t φ' h') x₀ := by
    rw [← scaleMap_comp_derMap₂ E t φ h c, ← pmap_comp, hv, tau_scale, hv', ev]
  have e2 := (hr _ (0 : X.P T)).2 _ _ e1
  refine LinearMap.ext fun y => ?_
  rw [← epsilonCoeff_derMap₂ E t φ' h', ← e2, epsilonCoeff_derMap₂]

theorem der_dep (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie) (t : A →ₐ[κ] κ) (h0 : P.map X t x₀ = 0)
    (hT : ∀ v v', S T (d.τ T I E.sq (e ⊗ₜ v)) → S T (d.τ T I E.sq (e ⊗ₜ v')) → ¬ LinearIndependent κ ![v, v'])
    (φ φ' : A →ₗ[κ] κ) (h : IsDer t φ) (h' : IsDer t φ') :
    ∃ a b : κ, (a ≠ 0 ∨ b ≠ 0) ∧ a • φ + b • φ' = 0 := by
  obtain ⟨v, hv, tv⟩ := der_tan E hr d t φ h h0
  obtain ⟨v', hv', tv'⟩ := der_tan E hr d t φ' h' h0
  have hn := hT v v' tv tv'
  rw [LinearIndependent.pair_iff] at hn
  push Not at hn
  obtain ⟨s, r, es, hne⟩ := hn
  by_cases hr0 : r = 0
  · have hs : s ≠ 0 := fun h => hne h hr0
    subst hr0
    refine ⟨s, 0, Or.inl hs, ?_⟩
    have e1 : v = (0 : κ) • v' := by simpa [hs] using es
    rw [der_eq E hr d t φ' φ h' h v' v hv' hv _ e1]
    simp
  · refine ⟨s, r, Or.inr hr0, ?_⟩
    have e1 : v' = (-s / r) • v := by
      have : r • v' = (-s) • v := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right es
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    rw [der_eq E hr d t φ φ' h h' v v' hv hv' _ e1, smul_smul, mul_div_cancel₀ _ hr0]
    simp

theorem der_zero_tan (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie) (hG : S.IsGrp)
    (hV : ∀ v, S T (d.τ T I E.sq (e ⊗ₜ v)) → v = 0) (t : A →ₐ[κ] κ) (φ : A →ₗ[κ] κ) (h : IsDer t φ) : φ = 0 := by
  have hz : IsDer t (0 : A →ₗ[κ] κ) := fun y y' => by simp
  have s₁ : S T (P.map X (derMap E t φ h) x₀) := ((hr _ _).1).2 ⟨_, rfl⟩
  have s₂ : S T (P.map X (derMap E t 0 hz) x₀) := ((hr _ _).1).2 ⟨_, rfl⟩
  have hs := (hG T).2 _ _ s₁ s₂
  have hf : P.map X q (P.map X (derMap E t φ h) x₀ - P.map X (derMap E t 0 hz) x₀) = 0 := by
    rw [map_sub, pmap_comp, pmap_comp, augmentation_comp_derMap₂, augmentation_comp_derMap₂, sub_self]
  obtain ⟨v, hv⟩ := exists_tau E d _ hf
  rw [hv] at hs
  rw [hV v hs, TensorProduct.tmul_zero, map_zero, sub_eq_zero] at hv
  have e2 := (hr _ (0 : X.P T)).2 _ _ hv
  refine LinearMap.ext fun y => ?_
  rw [← epsilonCoeff_derMap₂ E t φ h, e2, epsilonCoeff_derMap₂]

theorem tan_zero [IsAlgClosed κ] [Module.Finite κ A] (E : EpsData I e q sn) (hr : RepBy S x₀) (d : X.Lie)
    (hred : ∀ y : A, IsNilpotent y → y = 0) (v : d.V) (hv : S T (d.τ T I E.sq (e ⊗ₜ v))) : v = 0 := by
  obtain ⟨u, hu⟩ := ((hr _ _).1).1 hv
  have hd : IsDer (q.comp u) (sn ∘ₗ u.toLinearMap) := fun y y' => by
    simp [map_mul, epsilonCoeff_mul₂ E]
  have h0 := der_zero_of_red hred _ _ hd
  have hu0 : u = (Algebra.ofId κ T).comp (q.comp u) := AlgHom.ext fun y => by
    have h1 : sn (u y) = 0 := LinearMap.congr_fun h0 y
    have h2 := E.dec (u y)
    rw [h1, zero_smul, add_zero] at h2
    exact h2
  have ht : P.map X (q.comp u) x₀ = 0 := by
    rw [← pmap_comp, hu]; exact q_tau E d v
  refine tau_inj E d v ?_
  rw [← hu, hu0, ← pmap_comp, ht, map_zero]

theorem eps_dn : EpsData (κ := κ) (T := DualNumber κ) (Ideal.span {(DualNumber.eps : DualNumber κ)})
    ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ (TrivSqZeroExt.fstHom κ κ κ) (TrivSqZeroExt.sndHom κ κ) where
  sq := by rw [Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps]; simp
  dec y := by ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl']
  mapIdealZero a := by
    obtain ⟨a, ha⟩ := a
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp
  se := by simp
  sa c := by simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem sub_ideal {S₁ : PointSubfunctor₂ X} {n₁ : ℕ} (hr : RepBy S x₀) (o₁ : Ord X S₁ n₁) (hle : S₁.le S) :
    ∃ J : Ideal A, ∀ (T : Type) [CommRing T] [Algebra κ T] (u : A →ₐ[κ] T),
      S₁ T (P.map X u x₀) ↔ J ≤ RingHom.ker u := by
  obtain ⟨B, _, _, x₁, hfB, _, _, hr₁⟩ := o₁
  have hs : S₁ B x₁ := ((hr₁ B x₁).1).2 ⟨AlgHom.id κ B, pmap_id X x₁⟩
  obtain ⟨w, hw⟩ := ((hr B x₁).1).1 (hle B x₁ hs)
  have surj := surj_of_epi w fun T _ _ a b ec => (hr₁ T (P.map X a x₁)).2 a b (by
    rw [← hw, pmap_comp, pmap_comp, ec])
  refine ⟨RingHom.ker w, fun T _ _ u => ⟨fun hS => ?_, fun hk => ?_⟩⟩
  · obtain ⟨a, ha⟩ := ((hr₁ T _).1).1 hS
    have : a.comp w = u := (hr T (P.map X u x₀)).2 _ _ (by rw [← pmap_comp, hw, ha])
    intro y hy
    have hy' : w y = 0 := hy
    show u y = 0
    rw [← this, AlgHom.comp_apply, hy', map_zero]
  · let a : B →ₐ[κ] T := (Ideal.Quotient.liftₐ (RingHom.ker w.toRingHom) u fun y hy => hk hy).comp
      (Ideal.quotientKerAlgEquivOfSurjective surj).symm.toAlgHom
    have hc : a.comp w = u := AlgHom.ext fun y => by
      have h1 : (Ideal.quotientKerAlgEquivOfSurjective surj).symm (w y) = Ideal.Quotient.mk _ y :=
        (AlgEquiv.symm_apply_eq _).2 rfl
      have h2 : a (w y) = Ideal.Quotient.liftₐ (RingHom.ker w.toRingHom) u (fun y hy => hk hy)
          ((Ideal.quotientKerAlgEquivOfSurjective surj).symm (w y)) := rfl
      show a (w y) = u y
      rw [h2, h1]
      rfl
    rw [← hc, ← pmap_comp, hw]
    exact ((hr₁ T _).1).2 ⟨a, rfl⟩

theorem app_id_apply (x : X.P T) : Hom.app (Hom.id X) _ x = x := Subtype.ext (Category.comp_id _)

theorem rank_of_frob [IsAlgClosed κ] [Module.Finite κ A] (hr : RepBy S x₀) (t₀ : A →ₐ[κ] κ) (ht : P.map X t₀ x₀ = 0)
    (π : A) (hπ : RingHom.ker t₀ = Ideal.span {π}) {p f : ℕ} (hp : p.Prime) (hp0 : (p : κ) = 0)
    {X' : AbS κ g} {gA : X'.A ⟶ X.A} {F : Hom X X'} (hF : IsFrob gA (p ^ f) F) (hF0 : Hom.app F _ x₀ = 0) :
    Module.finrank κ A ≤ p ^ f := by
  refine rank_le t₀ π hπ _ ?_
  let σ := powCharRingHom A p f hp (char_alg A hp0)
  have hσ : ∀ y, σ y = y ^ p ^ f := fun y => rfl
  let ct : A →ₐ[κ] A := (Algebra.ofId κ A).comp t₀
  have h0 : P.map X ct x₀ = 0 := by rw [← pmap_comp, ht, map_zero]
  have a1 := hF A σ x₀ hσ
  have a2 := hF A σ 0 hσ
  rw [map_zero] at a2
  rw [hF0] at a1
  have e1 : spm σ ≫ x₀.1 = spm σ ≫ (0 : X.P A).1 := a1.symm.trans a2
  have e2 : spm (σ.comp ct.toRingHom) ≫ x₀.1 = spm σ ≫ (0 : X.P A).1 := by
    have : spm (σ.comp ct.toRingHom) = spm σ ≫ spm ct.toRingHom := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [this, Category.assoc, ← h0]
    rfl
  have e3 := hom_eq_of hr (σ.comp (algebraMap κ A)) σ (σ.comp ct.toRingHom) rfl
    (RingHom.ext fun r => by
      show σ (ct (algebraMap κ A r)) = σ (algebraMap κ A r)
      rw [AlgHom.commutes]) (e1.trans e2.symm)
  have hπk : t₀ π = 0 := by
    have : π ∈ RingHom.ker t₀ := hπ ▸ Ideal.mem_span_singleton_self π
    exact this
  have e4 := RingHom.congr_fun e3 π
  have e5 : ct π = 0 := by
    show algebraMap κ A (t₀ π) = 0
    rw [hπk, map_zero]
  rw [hσ] at e4
  rw [e4]
  show σ (ct π) = 0
  rw [e5, map_zero]

end DerivationTangentRank

open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.FiniteSubgroupOrder DerivationCotangentSquare CotangentRankSurjectivity FrobeniusKernelRepresentation DualNumberDerivations DerivationTangentRank in
theorem finSub_holds₂ : FinSub := by
  intro κ _ _ g X d S n h
  have hord := h
  obtain ⟨A, _, _, x₀, hf, _, hn, hr₀⟩ := h
  have hr : RepBy S x₀ := hr₀
  have E := eps_dn (κ := κ)
  have hfin := pts_finite (κ := κ) (A := A)
  refine ⟨fun g' Y φ => ord_ker hord φ, Finite.of_equiv _ (ptsEquiv hr), ?_, fun hG => ⟨fun hc v hv => ?_, fun hV => ?_⟩,
    fun h0 hu => ?_, fun p f σ g' Y Y' gA F φ hp hp0 _ hb hF hQ hz T _ _ x hx => ⟨hx, ?_⟩⟩
  · rw [← Nat.card_congr (ptsEquiv hr), ← hn]
    exact card_pts_le
  · rw [← Nat.card_congr (ptsEquiv hr), ← hn] at hc
    exact tan_zero E hr d (red_of_card hc) v (hv E.sq)
  · rw [← Nat.card_congr (ptsEquiv hr), ← hn]
    exact card_of_red (red_of_der fun t φ hd => der_zero_tan E hr d hG (fun v hs => hV v fun _ => hs) t φ hd)
  · obtain ⟨t₀, ht₀⟩ := ((hr κ 0).1).1 h0
    have hU : ∀ t' : A →ₐ[κ] κ, t' = t₀ := fun t' =>
      (hr κ 0).2 _ _ (by rw [ht₀]; exact hu _ (((hr κ _).1).2 ⟨t', rfl⟩))
    have hP : (∀ v v', TanIn d S v → TanIn d S v' → ¬ LinearIndependent κ ![v, v']) →
        ∃ π, RingHom.ker t₀ = Ideal.span {π} := fun hT =>
      ker_span t₀ hU (der_dep E hr d t₀ ht₀ fun v v' s s' => hT v v' (fun _ => s) fun _ => s')
    refine ⟨fun hT S₁ S₂ n₁ n₂ o₁ o₂ l₁ l₂ => ?_, fun p f σ X' gA F hp hp0 _ hb hF => ⟨fun hQ T _ _ x hx => ⟨hx, ?_⟩,
      fun hT hle => ?_⟩⟩
    · obtain ⟨J₁, hJ₁⟩ := sub_ideal hr o₁ l₁
      obtain ⟨J₂, hJ₂⟩ := sub_ideal hr o₂ l₂
      obtain ⟨π, hπ⟩ := hP hT
      rcases total t₀ hU π hπ J₁ J₂ with hl | hl
      · right
        intro T _ _ x hx
        obtain ⟨u, rfl⟩ := ((hr T x).1).1 (l₂ T x hx)
        exact (hJ₁ T u).2 (hl.trans ((hJ₂ T u).1 hx))
      · left
        intro T _ _ x hx
        obtain ⟨u, rfl⟩ := ((hr T x).1).1 (l₁ T x hx)
        exact (hJ₂ T u).2 (hl.trans ((hJ₁ T u).1 hx))
    · have := frob_kills hr hp hp0 hb hF (Hom.id X) (hn ▸ hQ) (fun y hy => by rw [app_id_apply]; exact hu y hy) T x hx
      rwa [app_id_apply] at this
    · obtain ⟨π, hπ⟩ := hP hT
      have hx₀ : S A x₀ := ((hr A x₀).1).2 ⟨AlgHom.id κ A, pmap_id X x₀⟩
      rw [← hn]
      exact rank_of_frob hr t₀ ht₀ π hπ hp hp0 hF (hle A x₀ hx₀).2
  · rw [Hom.comp_app]
    exact frob_kills hr hp hp0 hb hF φ (hn ▸ hQ) hz T x hx

end MiddleDegreeVanishing
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing.FrobeniusKernelOrder
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension
variable {κ : Type} [Field κ] {g : ℕ} {X Y : AbS κ g} {T : Type} [CommRing T] [Algebra κ T]
  {σ : κ →+* κ} {gA : Y.A ⟶ X.A} {Q : ℕ} {F : Hom X Y}
theorem frob_ex {p : ℕ} (hp : p.Prime) (hl : (p : κ) = 0) (T : Type) [CommRing T] [Algebra κ T] :
    ∃ σ' : T →+* T, ∀ y, σ' y = y ^ p := by
  rcases subsingleton_or_nontrivial T with h | h
  · exact ⟨RingHom.id T, fun _ => Subsingleton.elim _ _⟩
  · have : CharP κ p := (CharP.charP_iff_prime_eq_zero hp).2 hl
    have := charP_of_injective_algebraMap (algebraMap κ T).injective p
    have := Fact.mk hp
    exact ⟨frobenius T p, fun y => frobenius_def _ y⟩
theorem frob_iff (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (h : ∀ y, σ' y = y ^ Q) (x : X.P T) :
    Hom.app F _ x = 0 ↔ spm σ' ≫ x.1 = spm σ' ≫ (0 : X.P T).1 := by
  rw [← hF T σ' x h, ← hF T σ' 0 h, map_zero]
  refine ⟨fun e => by rw [e], fun e => Subtype.ext (bc.pb.hom_ext e ?_)⟩
  rw [(Hom.app F _ x).2, (0 : Y.P T).2]
theorem frob_tau (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (h : ∀ y, σ' y = y ^ Q)
    (d : X.Lie) (I : Ideal T) (hI : I * I = ⊥) (hker : ∀ t ∈ I, σ' t = 0) (z : I ⊗[κ] d.V) :
    Hom.app F _ (d.τ T I hI z) = 0 := by
  rw [frob_iff bc hF h]
  have e1 : spm σ' = spm (Ideal.Quotient.lift I σ' hker) ≫ spm (Ideal.Quotient.mk I) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.lift_comp_mk]
  have e2 : spm (Ideal.Quotient.mk I) ≫ (d.τ T I hI z).1 = spm (Ideal.Quotient.mk I) ≫ (0 : X.P T).1 := by
    change (P.map X (Ideal.Quotient.mkₐ κ I) (d.τ T I hI z)).1 = (P.map X (Ideal.Quotient.mkₐ κ I) 0).1
    rw [(d.range T I hI _).1 ⟨z, rfl⟩, map_zero]
  rw [e1, Category.assoc, Category.assoc, e2]
theorem rep_inj {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] {x₀ : X.P A} (r : Rep X S A x₀)
    {T : Type} [CommRing T] (f f' : A →+* T) (hc : ∀ a, f' (algebraMap κ A a) = f (algebraMap κ A a))
    (e : spm f ≫ x₀.1 = spm f' ≫ x₀.1) : f = f' := by
  let := (f.comp (algebraMap κ A)).toAlgebra
  exact congrArg AlgHom.toRingHom (r.inj (h := ⟨f, fun _ => rfl⟩) (h' := ⟨f', hc⟩) (Subtype.ext e))
theorem frob_rep (bc : IsBC σ X Y gA) (hF : IsFrob gA Q F) {σ' : T →+* T} (hσ : ∀ y, σ' y = y ^ Q)
    {S : Fn X} {A : Type} [CommRing A] [Algebra κ A] {x₀ : X.P A} (r : Rep X S A x₀) {ε : A →ₐ[κ] κ}
    (hε : P.map X ε x₀ = 0) (h : A →ₐ[κ] T) :
    Hom.app F _ (P.map X h x₀) = 0 → ∀ u, ε u = 0 → h u ^ Q = 0 := by
  have h0 : P.map X ((Algebra.ofId κ T).comp ε) x₀ = 0 := by rw [← map_map, hε, map_zero]
  have hh : ∀ h : A →ₐ[κ] T, spm σ' ≫ (P.map X h x₀).1 = spm (σ'.comp h.toRingHom) ≫ x₀.1 := fun h => by
    change spm σ' ≫ spm h.toRingHom ≫ x₀.1 = _
    rw [← Category.assoc, ← Spec.map_comp]; rfl
  rw [frob_iff bc hF hσ, ← h0, hh, hh]
  intro e u hu
  have := DFunLike.congr_fun (rep_inj r _ _ (by simp) e) u
  rw [← hσ]
  simpa [hu] using this
end MiddleDegreeVanishing.FrobeniusKernelOrder
namespace MiddleDegreeVanishing
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS
namespace FrobeniusKernelOrder
open UnitaryShimuraModels.FiniteAlgebraDimension DifferentialTangentAction
variable {κ : Type} [Field κ] {g : ℕ} {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W)
theorem primaryAt_sub₂ (X : AbelianSchemeWithAction₂ O κ g) (w : W) {T : Type} [CommRing T] [Algebra κ T] {x y : X.X.P T}
    (hx : L.IsPrimaryPoint₂ X w x) (hy : L.IsPrimaryPoint₂ X w y) : L.IsPrimaryPoint₂ X w (x - y) := by
  obtain ⟨n, h1, h2⟩ := hx
  obtain ⟨n', h1', h2'⟩ := hy
  refine ⟨n + n', ?_, ?_⟩
  · have ex' : L.l ^ (n + n') • x = 0 := by rw [add_comm, pow_add, mul_smul, h1, smul_zero]
    have ey' : L.l ^ (n + n') • y = 0 := by rw [pow_add, mul_smul, h1', smul_zero]
    rw [smul_sub, ex', ey', sub_self]
  · have ex : ∀ z : X.X.P T, orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) z =
        orderActionOnPoints X.i ((1 - L.e w) ^ n') (orderActionOnPoints X.i ((1 - L.e w) ^ n) z) := fun z => by
      rw [← OrderActionQuasiInverse.pt_mul, ← pow_add, add_comm]
    have ey : orderActionOnPoints X.i ((1 - L.e w) ^ (n + n')) y =
        orderActionOnPoints X.i ((1 - L.e w) ^ n) (orderActionOnPoints X.i ((1 - L.e w) ^ n') y) := by
      rw [← OrderActionQuasiInverse.pt_mul, ← pow_add]
    simp only [orderActionOnPoints] at ex ey h2 h2' ⊢
    rw [map_sub, ex, ey, h2, h2', map_zero, map_zero, sub_self]
theorem kernelAt_isGroup (X : AbelianSchemeWithAction₂ O κ g) (w : W) {Y : AbS κ g} (f : Hom X.X Y) : (L.KernelAtPlace₂ w f).IsGrp := fun T _ _ =>
  ⟨⟨map_zero _, 0, by simp, by simp [orderActionOnPoints]⟩, fun x y hx hy => ⟨by rw [map_sub, hx.1, hy.1, sub_self],
    primaryAt_sub₂ L X w hx.2 hy.2⟩⟩
theorem ker_grp {X : AbS κ g} {S : PointSubfunctor₂ X} (hS : S.IsGrp) {g' : ℕ} {Y : AbS κ g'} (h : Hom X Y) :
    (S.ker h).IsGrp := fun T _ _ =>
  ⟨⟨(hS T).1, map_zero _⟩, fun x y hx hy => ⟨(hS T).2 x y hx.1 hy.1, by rw [map_sub, hx.2, hy.2, sub_self]⟩⟩
variable (hl : (L.l : κ) = 0)
include hl
theorem frobenius_app_tangentVector_eq_zero {X X' : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ 1 X X') (d : X.X.Lie) (v : d.V) : Hom.app τ.F _ (tv d v) = 0 := by
  obtain ⟨σ', hσ'⟩ := frob_ex L.prime hl (DualNumber κ)
  refine frob_tau τ.bc τ.frob (σ' := σ') (fun y => by rw [pow_one]; exact hσ' y) d (dualNumberEpsIdeal κ) dualNumberEpsIdeal_mul_self₂
    (fun t ht => ?_) _
  have h2 : t * t = 0 := by
    have := Ideal.mul_mem_mul ht ht
    rwa [dualNumberEpsIdeal_mul_self₂, Ideal.mem_bot] at this
  rw [hσ', ← Nat.sub_add_cancel L.prime.two_le, pow_add, pow_two, h2, mul_zero]
theorem tangent_mem_kernelAt_frobenius {X X' : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ 1 X X') (d : X.X.Lie) (w : W) {v : d.V} (hv : v ∈ L.LieAtPlace w X d) :
    TanIn d (L.KernelAtPlace₂ w τ.F) v := by
  refine (mem_tangentKernel_iff_tanIn L hl X d τ.F w v).1 (Submodule.mem_inf.2 ⟨hv, ?_⟩)
  refine (Submodule.mem_iInf _).2 fun d' => (Submodule.mem_iInf _).2 fun D => (Submodule.mem_iInf _).2 fun hD => ?_
  exact tangentVector_injective d' (by rw [← app_tv_eq_tv_of_isD hD, frobenius_app_tangentVector_eq_zero L hl τ d v, map_zero])
theorem degreeAt_frobenius_eq_finrank_lie₂ [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (tl : DerivedPatching.TanLow)
    (w : W) (X X' : AbelianSchemeWithAction₂ O κ g) (τ : L.FrobeniusTwist₂ 1 X X') (d : X.X.Lie) :
    L.HasDegreeAtPlace w τ.F (Module.finrank κ (L.LieAtPlace w X d)) := by
  have hQ : IsLinearWithQuasiInverse τ.F := ((tw O W L g κ hl).2.2 1 X X' τ).1
  obtain ⟨⟨dd, hdd⟩, -⟩ := dg O W L g κ w X X' X τ.F hQ
  obtain ⟨A, _, _, x₀, _, hA, r⟩ := ord_rep (S := L.KernelAtPlace₂ w τ.F) hdd
  have h0 : L.KernelAtPlace₂ w τ.F κ 0 := ((kernelAt_isGroup L X w τ.F) κ).1
  obtain ⟨ε, hε⟩ := r.ex h0
  obtain ⟨σ', hσ'⟩ := frob_ex L.prime hl A
  have hσ1 : ∀ y, σ' y = y ^ L.l ^ 1 := fun y => by rw [pow_one]; exact hσ' y
  have hq : ∀ u, ε u = 0 → u ^ L.l = 0 := fun u hu => by
    have := frob_rep τ.bc τ.frob hσ1 r hε (AlgHom.id κ A) (by rw [map_id]; exact r.self.1) u hu
    simpa using this
  have hU : ∀ v, L.KernelAtPlace₂ w τ.F (DualNumber κ) (tv d v) → v ∈ L.LieAtPlace w X d := fun v hv =>
    (mem_lieAtPlace_iff L hl X d w (actionDifferential₂ X.i d) (isDifferential_actionDifferential₂ X.i d) v).2 ((primary_tangentVector_iff₂ L hl X d w v).1 hv.2)
  have hup := DualNumberTangentRankBound.upper d r ε hε L.prime.pos hq _ hU
  let bs := Module.finBasis κ (L.LieAtPlace w X d)
  have hli : LinearIndependent κ (fun i => (bs i : d.V)) :=
    bs.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hlow := tl κ L.l g _ _ X.X d (L.KernelAtPlace₂ w τ.F) (fun i => (bs i : d.V)) L.prime hl (kernelAt_isGroup L X w τ.F) hdd
    hli (fun i => tangent_mem_kernelAt_frobenius L hl τ d w (bs i).2)
  rw [hA] at hup
  have h1 := L.prime.one_lt
  have : dd = Module.finrank κ (L.LieAtPlace w X d) :=
    le_antisymm ((Nat.pow_le_pow_iff_right h1).1 hup) ((Nat.pow_le_pow_iff_right h1).1 hlow)
  rw [← this]; exact hdd
end FrobeniusKernelOrder
end MiddleDegreeVanishing
namespace MiddleDegreeVanishing.FrobeniusKernelOrder
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS UnitaryShimuraModels.FiniteAlgebraDimension DifferentialTangentAction
variable {κ : Type} [Field κ] {g : ℕ} {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W]
  (L : SplitPlaceIdempotents₂ O W) (hl : (L.l : κ) = 0)
include hl
theorem mem_tangentKernel_iff₃ {X : AbelianSchemeWithAction₂ O κ g} {Y : AbS κ g} (d : X.X.Lie) (h : Hom X.X Y) (w : W) {v : d.V} :
    v ∈ L.TangentKernelAtPlace₂ w X d h ↔ v ∈ L.LieAtPlace w X d ∧ ∀ (d' : Y.Lie) (D : d.V →ₗ[κ] d'.V), Lie.IsDifferentialOf d d' h D → D v = 0 := by
  simp only [SplitPlaceIdempotents₂.TangentKernelAtPlace₂, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
theorem tangentKernel_eq_lie_of_frobenius_dividesAt {X X' Y : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ 1 X X') (d : X.X.Lie) (w : W) (h : Hom X.X Y.X)
    (hdv : L.DividesAtPlace₂ w τ.F h) : L.TangentKernelAtPlace₂ w X d h = L.LieAtPlace w X d := by
  refine le_antisymm inf_le_left fun v hv => (mem_tangentKernel_iff₃ L hl d h w).2 ⟨hv, fun d' D hD => tangentVector_injective d' ?_⟩
  obtain ⟨b, ρ, hb, hc⟩ := hdv
  obtain ⟨c, hc0, hcb⟩ := proj_unit L hl (actionDifferential₂ X.i d) hb
  have hP := (mem_lieAtPlace_iff L hl X d w (actionDifferential₂ X.i d) (isDifferential_actionDifferential₂ X.i d) v).1 hv
  have hv' : actionDifferential₂ X.i d b (c⁻¹ • v) = v := by
    rw [map_smul, ← hP, ← Module.End.mul_apply, hcb, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hc0,
      one_smul]
  rw [map_zero, ← app_tv_eq_tv_of_isD hD, ← hv', ← actP_tangentVector, orderActionOnPoints, ← Hom.comp_app, hc, Hom.comp_app, frobenius_app_tangentVector_eq_zero L hl τ d, map_zero]
theorem act_eq_self_of_primary_torsion {X : AbelianSchemeWithAction₂ O κ g} (w : W) {b b' b'' : O} {n : ℕ}
    (hb1 : b - 1 = (L.l : O) ^ (n + 1) * b' + (1 - L.e w) ^ (n + 1) * b'') {T : Type} [CommRing T] [Algebra κ T]
    {x : X.X.P T} (hn1 : L.l ^ n • x = 0) (hn2 : orderActionOnPoints X.i ((1 - L.e w) ^ n) x = 0) : orderActionOnPoints X.i b x = x := by
  have hb : b = 1 + ((b' * (L.l : O)) * ((L.l ^ n : ℕ) : O) + (b'' * (1 - L.e w)) * (1 - L.e w) ^ n) := by
    push_cast; linear_combination hb1
  have t1 : orderActionOnPoints X.i ((L.l ^ n : ℕ) : O) x = 0 := by rw [OrderActionQuasiInverse.pt_nat, hn1]
  rw [hb, OrderActionQuasiInverse.pt_add, OrderActionQuasiInverse.pt_one, OrderActionQuasiInverse.pt_add, OrderActionQuasiInverse.pt_mul X.i (b' * (L.l : O)) _ x,
    OrderActionQuasiInverse.pt_mul X.i (b'' * (1 - L.e w)) _ x, t1, hn2]
  simp [orderActionOnPoints]
theorem dif_b {V : Type} [AddCommGroup V] [Module κ V] (D : O →+* Module.End κ V) (w : W) {b b' b'' : O} (n : ℕ)
    (hb1 : b - 1 = (L.l : O) ^ (n + 1) * b' + (1 - L.e w) ^ (n + 1) * b'')
    (hbu : ∀ u, u ≠ w → ∃ b₁ b₂, b = (L.l : O) ^ (n + 1) * b₁ + (1 - L.e u) ^ (n + 1) * b₂) :
    D b = D (L.e w) := by
  have key : ∀ u (b₁ b₂ : O), D ((L.l : O) ^ (n + 1) * b₁ * L.e u + (1 - L.e u) ^ (n + 1) * L.e u * b₂) = 0 := by
    intro u b₁ b₂
    have hi : IsIdempotentElem (D (L.e u)) := proj_idem L hl D u
    have e1 : (L.l : O) ^ (n + 1) * b₁ * L.e u = (L.l : O) * ((L.l : O) ^ n * b₁ * L.e u) := by ring
    have e2 : D ((1 - L.e u) ^ (n + 1) * L.e u * b₂) = 0 := by
      rw [map_mul, map_mul, map_pow, map_sub, map_one, hi.one_sub.pow_succ_eq n, sub_mul, one_mul, hi.eq, sub_self,
        zero_mul]
    rw [map_add, e1, differential_prime_mul_eq_zero₂ L hl D, e2, add_zero]
  have hu : ∀ u, u ≠ w → D b * D (L.e u) = 0 := by
    intro u hu
    obtain ⟨b₁, b₂, h⟩ := hbu u hu
    rw [← map_mul, h, show ((L.l : O) ^ (n + 1) * b₁ + (1 - L.e u) ^ (n + 1) * b₂) * L.e u =
      (L.l : O) ^ (n + 1) * b₁ * L.e u + (1 - L.e u) ^ (n + 1) * L.e u * b₂ by ring, key]
  have hw : D b * D (L.e w) = D (L.e w) := by
    rw [← map_mul, show b * L.e w = L.e w + ((L.l : O) ^ (n + 1) * b' * L.e w + (1 - L.e w) ^ (n + 1) * L.e w * b'')
      by linear_combination (L.e w) * hb1, map_add, key, add_zero]
  calc D b = D b * ∑ u, D (L.e u) := by rw [proj_sum L hl D, mul_one]
    _ = D b * D (L.e w) := by rw [Finset.mul_sum, Finset.sum_eq_single w (fun u _ h => hu u h) (by simp)]
    _ = _ := hw
theorem frobenius_dividesAt_of_tangentKernel_eq [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] [IsAlgClosed κ] (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus)
    (tw : TwCalc) (fs : FinSub) (tl : DerivedPatching.TanLow) (w : W) {X X' Y : AbelianSchemeWithAction₂ O κ g} (τ : L.FrobeniusTwist₂ 1 X X') (d : X.X.Lie)
    (h : Hom X.X Y.X) (hlin : IsOrderLinearHom X.i Y.i h) (heq : L.TangentKernelAtPlace₂ w X d h = L.LieAtPlace w X d) : L.DividesAtPlace₂ w τ.F h := by
  have hQ : IsLinearWithQuasiInverse τ.F := ((tw O W L g κ hl).2.2 1 X X' τ).1
  rw [((dv O W L g κ).2.2.2.2.2 w X X' Y τ.F h hQ hlin).1]
  have hdg := degreeAt_frobenius_eq_finrank_lie₂ L hl dg tw tl w X X' τ d
  obtain ⟨A, _, _, x₀, _, hA, r⟩ := ord_rep (S := L.KernelAtPlace₂ w τ.F) hdg
  obtain ⟨d'⟩ := (UnitaryShimuraModels.lieEx_holds κ g Y.X).1
  obtain ⟨Dh, hDh⟩ := exists_isDifferential₃ d d' h
  have hz : ∀ v, Dh (actionDifferential₂ X.i d (L.e w) v) = 0 := fun v => by
    have hv : actionDifferential₂ X.i d (L.e w) v ∈ L.LieAtPlace w X d := by
      rw [lieAtPlace_eq_range₂ L X d w _ (isDifferential_actionDifferential₂ X.i d)]; exact ⟨v, rfl⟩
    rw [← heq] at hv
    exact ((mem_tangentKernel_iff₃ L hl d h w).1 hv).2 d' Dh hDh
  intro T _ _ x hx
  obtain ⟨hFx, hPr⟩ := hx
  refine ⟨?_, hPr⟩
  obtain ⟨n, hn1, hn2⟩ := hPr
  obtain ⟨b, -, ⟨b', b'', hb1⟩, hbu⟩ := ((dv O W L g κ).1 w).2.2.2.2.2.2 (n + 1)
  have hD'' : Lie.IsDifferentialOf d d' (Hom.comp h (End.h (X.i b))) 0 := by
    have := isDifferential_comp₆ (isDifferential_actionDifferential₂ X.i d b) hDh
    rwa [dif_b L hl (actionDifferential₂ X.i d) w n hb1 hbu, show Dh ∘ₗ actionDifferential₂ X.i d (L.e w) = 0 from LinearMap.ext hz] at this
  let bs := Module.finBasis κ (L.LieAtPlace w X d)
  have hli : LinearIndependent κ (fun i => (bs i : d.V)) :=
    bs.linearIndependent.map' _ (Submodule.ker_subtype _)
  obtain ⟨n', hn', hord'⟩ := (fs κ g X.X d (L.KernelAtPlace₂ w τ.F) _ hdg).1 g Y.X (Hom.comp h (End.h (X.i b)))
  have hlow := tl κ L.l g n' _ X.X d ((L.KernelAtPlace₂ w τ.F).ker (Hom.comp h (End.h (X.i b)))) (fun i => (bs i : d.V))
    L.prime hl (ker_grp (kernelAt_isGroup L X w τ.F) _) hord' hli (fun i hh =>
      ⟨tangent_mem_kernelAt_frobenius L hl τ d w (bs i).2 hh, by rw [tan_eq, app_tv_eq_tv_of_isD hD'', LinearMap.zero_apply, map_zero]⟩)
  obtain ⟨B, _, _, y₀, _, hB, r'⟩ := ord_rep hord'
  have hx' := r.le_of_rank r' (r'.self).1 (by rw [hA, hB]; exact le_antisymm hlow hn') ⟨hFx, n, hn1, hn2⟩
  rw [← act_eq_self_of_primary_torsion L hl w hb1 hn1 hn2, orderActionOnPoints, ← Hom.comp_app]
  exact hx'.2
end MiddleDegreeVanishing.FrobeniusKernelOrder
namespace MiddleDegreeVanishing
open DifferentialTangentAction FrobeniusKernelOrder
theorem differentialZero_of_tangent_lowerBound (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (fs : FinSub) (tl : DerivedPatching.TanLow) : ZeroDifferentialFrobeniusDegree₂ := by
  intro O _ _ _ _ _ W _ L g κ _ _ hl w X X' τ d
  exact ⟨degreeAt_frobenius_eq_finrank_lie₂ L hl dg tw tl w X X' τ d, fun Y h hlin => ⟨fun v => mem_tangentKernel_iff_tanIn L hl X d h w v,
    ⟨tangentKernel_eq_lie_of_frobenius_dividesAt L hl τ d w h, frobenius_dividesAt_of_tangentKernel_eq L hl dv dg tw fs tl w τ d h hlin⟩⟩,
    fun D hD => ⟨lieAtPlace_eq_range₂ L X d w D hD, fun v => mem_lieAtPlace_iff L hl X d w D hD v⟩⟩
theorem differentialZero_of_placeCalculus (dv : DivisibilityAtPlaceCalculus) (dg : DegreeAtPlaceCalculus) (tw : TwCalc) (fs : FinSub) : ZeroDifferentialFrobeniusDegree₂ :=
  differentialZero_of_tangent_lowerBound dv dg tw fs DerivedPatching.tangent_lowerBound_holds
end MiddleDegreeVanishing
end
end
