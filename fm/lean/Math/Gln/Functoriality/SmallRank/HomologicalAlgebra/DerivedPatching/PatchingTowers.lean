import Gln.Functoriality.SmallRank.HomologicalAlgebra.DerivedPatching.FreeComplexes
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesGroupRings
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.th1 Filter

namespace DerivedPatching
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
noncomputable def aN (E : Cf l) (h r : ℕ) [IsLocalRing (PS E h)] : Ideal (PS E h) :=
  Ideal.span (Set.range MvPowerSeries.X) ⊔ maximalIdeal (PS E h) ^ r
abbrev PowerSeriesModMaximalPow (E : Cf l) (h N : ℕ) [IsLocalRing (PS E h)] : Type := PS E h ⧸ maximalIdeal (PS E h) ^ N
def EigensystemOccurs₂ {W : Type} (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E))) (u : W → Ql l) (j : ℕ) : Prop :=
  ∀ f, (∀ r, f ∈ 𝔞 j r) → MvPolynomial.aeval u f = 0
def OccursInAmplitude {W : Type} (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E))) (u : W → Ql l) (a d₀ : ℕ) : Prop :=
  (∃ j, EigensystemOccurs₂ 𝔞 u j) ∧ ∀ j, EigensystemOccurs₂ 𝔞 u j → a ≤ j ∧ j ≤ a + d₀

structure Fl (P R R₀ : CompleteNoetherianLocalAlgebra E) (J : Bool → Ideal R.R) (h n δ N : ℕ) [IsLocalRing (PS E h)]
    (σ : PS E h →ₐ[OE E] P.R) (dg : Fin n → ℕ) (W : Type) : Type where
  θ : P.R →ₐ[OE E] R.R
  π : R.R →ₐ[OE E] R₀.R
  d : Bool → SquareMatrix₉ n (PowerSeriesModMaximalPow E h N)
  τ : Bool → P.R → SquareMatrix₉ n (PowerSeriesModMaximalPow E h N)
  ρ : MvPolynomial W (OE E) → SquareMatrix₉ n (PowerSeriesModMaximalPow E h N)
  c : W → P.R
  θs : Function.Surjective θ
  πs : Function.Surjective π
  aug : ∀ i, π (θ (σ (MvPowerSeries.X i))) = 0
  act : ∀ k, Act (σ : PS E h →+* P.R) (Ideal.Quotient.mk _) dg (d k) (τ k)
  cong : Cong (maximalIdealExtension₂ E _) dg (d true) (d false) (τ true) (τ false)
  nil : ∀ k f, θ f ∈ J k → IsMatrixNullHomotopic dg (d k) (τ k f ^ δ)
  nil₀ : ∀ f, π (θ f) = 0 → IsMatrixNullHomotopic dg ((d true).map (Ideal.Quotient.factor (le_sup_right : _ ≤ aN E h N)))
    ((τ true f ^ δ).map (Ideal.Quotient.factor (le_sup_right : _ ≤ aN E h N)))
  actT : Act (algebraMap (OE E) (MvPolynomial W (OE E))) (algebraMap (OE E) _) dg (d true) ρ
  comm : ∀ f g, IsMatrixNullHomotopic dg (d true) (ρ f * τ true g - τ true g * ρ f)

structure TaylorWilesTowerLevel (R R₀ : CompleteNoetherianLocalAlgebra E) (J : Bool → Ideal R.R) (q h₀ δ N : ℕ) (W : Type) (c : ℕ → ℕ) : Type 1 where
  T : Type
  [cr : CommRing T]
  [alg : Algebra (OE E) T]
  s : DiamondGroupRing E q N →ₐ[OE E] T
  𝔪 : Ideal T
  [mx : 𝔪.IsMaximal]
  C : Bool → Cx T
  η : W → T
  RN : CompleteNoetherianLocalAlgebra E
  κ : T →ₐ[OE E] RN.R
  p : R.R →ₐ[OE E] (psC RN h₀).R
  a : RN.R →ₐ[OE E] R₀.R
  pf : ∀ k, (C k).HasProductTerms (s : DiamondGroupRing E q N →+* T)
  eqv : (C true).Eqv (C false) (maximalIdealExtension₂ E T)
  loc : 𝔪 = (maximalIdeal RN.R).comap κ
  dn : IsTopologicallyGeneratedBy RN (Set.range κ)
  ps : Function.Surjective p
  as : Function.Surjective a
  ker : RingHom.ker a = Ideal.span (Set.range fun i => κ (s (gn E q N i) - 1))
  rk : ∀ j, Finite ((C true).LocalizedQuotientCohomology 𝔪 (Ideal.span (Set.range fun i => s (gn E q N i) - 1) ⊔ maximalIdealExtension₂ E T) j) ∧
    Nat.card ((C true).LocalizedQuotientCohomology 𝔪 (Ideal.span (Set.range fun i => s (gn E q N i) - 1) ⊔ maximalIdealExtension₂ E T) j) = c j
  gal : ∀ k, ∃ 𝔧 : Ideal RN.R, Finite (RN.R ⧸ 𝔧) ∧ (J k).map p ≤ 𝔧.map (constPowerSeriesAlgHom RN h₀) ∧
    ∀ j, ((𝔧.comap κ ^ δ : Ideal T) : Set T) ⊆ (C k).Ann 𝔪 (maximalIdealExtension₂ E T ^ N) j
attribute [instance] TaylorWilesTowerLevel.cr TaylorWilesTowerLevel.alg TaylorWilesTowerLevel.mx
def TaylorWilesTowerLevel.Ann {R R₀ : CompleteNoetherianLocalAlgebra E} {J q h₀ δ N W c} (L : TaylorWilesTowerLevel R R₀ J q h₀ δ N W c) (j r : ℕ) : Set L.T :=
  (L.C true).Ann L.𝔪 (Ideal.span (Set.range fun i => L.s (gn E q N i) - 1) ⊔ maximalIdealExtension₂ E L.T ^ r) j

namespace C
def DerivedPatchingTheorem : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (P R R₀ : CompleteNoetherianLocalAlgebra E) (J : Bool → Ideal R.R)
  (h n δ e d₀ a : ℕ) [IsLocalRing (PS E h)] (σ : PS E h →ₐ[OE E] P.R) (dg : Fin n → ℕ) (W : Type)
  (t : W → R₀.R) (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E))) (L : ∀ N, Fl P R R₀ J h n δ N σ dg W) (z₀ z : Pt R₀),
  FiniteDimensional ℚ_[l] E → e + d₀ ≤ h → IharaAvoidance R J e → IsTopologicallyGeneratedBy R₀ (Set.range t) →
  (∀ w, ∀ᶠ N in atTop, (L N).π ((L N).θ ((L N).c w)) = t w ∧
    IsMatrixNullHomotopic dg ((L N).d true) (((L N).ρ (MvPolynomial.X w) - (L N).τ true ((L N).c w)) ^ δ)) →
  (∀ f j r, ∀ᶠ N in atTop, ∀ hr : maximalIdeal (PS E h) ^ N ≤ aN E h r,
    f ∈ Ann (Ideal.Quotient.factor hr) dg ((L N).d true) (L N).ρ j ↔ f ∈ 𝔞 j r) →
  OccursInAmplitude 𝔞 (fun w => z₀ (t w)) a d₀ → (∀ N, z.comp (L N).π ∈ V R (J true)) → ∃ j, EigensystemOccurs₂ 𝔞 (fun w => z (t w)) j
def TowerPatchingStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R R₀ : CompleteNoetherianLocalAlgebra E) (J : Bool → Ideal R.R)
  (q h₀ δ e d₀ a m : ℕ) (W : Type) (c : ℕ → ℕ) (t : W → R₀.R) (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E)))
  (L : ∀ N, TaylorWilesTowerLevel R R₀ J q h₀ δ N W c) (z₀ z : Pt R₀),
  FiniteDimensional ℚ_[l] E → e + d₀ ≤ q + h₀ → IharaAvoidance R J e → IsTopologicallyGeneratedBy R₀ (Set.range t) → (∀ j, m < j → c j = 1) →
  (∀ w, ∀ᶠ N in atTop, (L N).a ((L N).κ ((L N).η w)) = t w) →
  (∀ f j r, ∀ᶠ N in atTop, MvPolynomial.aeval (L N).η f ∈ (L N).Ann j r ↔ f ∈ 𝔞 j r) →
  OccursInAmplitude 𝔞 (fun w => z₀ (t w)) a d₀ →
  (∀ N, ∀ f ∈ J true, z ((L N).a (MvPowerSeries.constantCoeff (R := (L N).RN.R) ((L N).p f))) = 0) →
  ∃ j, EigensystemOccurs₂ 𝔞 (fun w => z (t w)) j
def IharaCompletedTensor : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (ι : Type) [Fintype ι] (Rv : ι → CompleteNoetherianLocalAlgebra E)
  (g : ℕ) R f x (I : Bool → ∀ v, Ideal (Rv v).R) (e : ι → ℕ), FiniteDimensional ℚ_[l] E → IsCop Rv g R f x →
  (∀ k v, quotientKrullDim (Rv v) (I k v ⊔ lam _) ≤ e v) → (∀ v, IsGeometricallyIrreducibleSet _ (V _ (I false v))) →
  (∀ v, quotientKrullDim (Rv v) (van _ (V _ (I false v)) ⊔ lam _) ≤ e v) →
  (∀ v, ∀ y ∈ V _ (I true v), IharaAvoidanceHypotheses (Rv v) (I true v) (van _ (V _ (I false v))) (e v) y) →
  IharaAvoidance R (fun k => loI f (I k)) (g + ∑ v, e v)
end C
end DerivedPatching
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.th1 Filter

namespace DerivedPatching
variable {l : ℕ} [Fact l.Prime] {E : Cf l}
structure Lw (R R₀ : CompleteNoetherianLocalAlgebra E) (J : Bool → Ideal R.R) (q h₀ δ N : ℕ) (W : Type) (c : ℕ → ℕ) : Type 1 where
  T₀ : Type
  [cr₀ : CommRing T₀]
  [alg₀ : Algebra (OE E) T₀]
  T : Type
  [cr : CommRing T]
  [alg : Algebra (OE E) T]
  ι : T₀ →ₐ[OE E] T
  s : DiamondGroupRing E q N →ₐ[OE E] T₀
  𝔪 : Ideal T
  [mx : 𝔪.IsMaximal]
  C : Bool → Cx T
  η : W → T₀
  RN : CompleteNoetherianLocalAlgebra E
  κ : T₀ →ₐ[OE E] RN.R
  p : R.R →ₐ[OE E] (psC RN h₀).R
  a : RN.R →ₐ[OE E] R₀.R
  pf : ∀ k, (C k).HasProductTerms (ι.comp s : DiamondGroupRing E q N →+* T)
  eqv : (C true).Eqv (C false) (maximalIdealExtension₂ E T)
  loc : 𝔪.comap ι = (maximalIdeal RN.R).comap κ
  dn : IsTopologicallyGeneratedBy RN (Set.range κ)
  ps : Function.Surjective p
  as : Function.Surjective a
  ker : RingHom.ker a = Ideal.span (Set.range fun i => κ (s (gn E q N i) - 1))
  rk : ∀ j, Finite ((C true).LocalizedQuotientCohomology 𝔪 (Ideal.span (Set.range fun i => ι (s (gn E q N i)) - 1) ⊔ maximalIdealExtension₂ E T) j) ∧
    Nat.card ((C true).LocalizedQuotientCohomology 𝔪 (Ideal.span (Set.range fun i => ι (s (gn E q N i)) - 1) ⊔ maximalIdealExtension₂ E T) j) = c j
  gal : ∀ k, ∃ 𝔧 : Ideal RN.R, Finite (RN.R ⧸ 𝔧) ∧ (J k).map p ≤ 𝔧.map (constPowerSeriesAlgHom RN h₀) ∧
    ∀ j, ∀ f ∈ 𝔧.comap κ ^ δ, ι f ∈ (C k).Ann 𝔪 (maximalIdealExtension₂ E T ^ N) j
attribute [instance] Lw.cr₀ Lw.alg₀ Lw.cr Lw.alg Lw.mx
def Lw.Ann {R R₀ : CompleteNoetherianLocalAlgebra E} {J q h₀ δ N W c} (L : Lw R R₀ J q h₀ δ N W c) (j r : ℕ) : Set L.T :=
  (L.C true).Ann L.𝔪 (Ideal.span (Set.range fun i => L.ι (L.s (gn E q N i)) - 1) ⊔ maximalIdealExtension₂ E L.T ^ r) j

namespace C
def TowerPatching₂ : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (R R₀ : CompleteNoetherianLocalAlgebra E) (J : Bool → Ideal R.R)
  (q h₀ δ e d₀ a m : ℕ) (W : Type) (c : ℕ → ℕ) (t : W → R₀.R) (𝔞 : ℕ → ℕ → Set (MvPolynomial W (OE E)))
  (L : ∀ N, Lw R R₀ J q h₀ δ N W c) (z₀ z : Pt R₀),
  FiniteDimensional ℚ_[l] E → e + d₀ ≤ q + h₀ → IharaAvoidance R J e → IsTopologicallyGeneratedBy R₀ (Set.range t) → (∀ j, m < j → c j = 1) →
  (∀ w, ∀ᶠ N in atTop, (L N).a ((L N).κ ((L N).η w)) = t w) →
  (∀ f j r, ∀ᶠ N in atTop, (L N).ι (MvPolynomial.aeval (L N).η f) ∈ (L N).Ann j r ↔ f ∈ 𝔞 j r) →
  OccursInAmplitude 𝔞 (fun w => z₀ (t w)) a d₀ →
  (∀ N, ∀ f ∈ J true, z ((L N).a (MvPowerSeries.constantCoeff (R := (L N).RN.R) ((L N).p f))) = 0) →
  ∃ j, EigensystemOccurs₂ 𝔞 (fun w => z (t w)) j
end C
end DerivedPatching
end
section

open scoped Matrix
open DerivedPatching.GradedMatrixComplexes

namespace DerivedPatching.At
variable {A B B' T P : Type} [CommRing A] [CommRing B] [CommRing B'] [CommRing T] [CommRing P] {n : ℕ}
  {dg : Fin n → ℕ}

def CongruentPairSubring (dg : Fin n → ℕ) (d : Bool → SquareMatrix₉ n B) (g : B →+* B') (hd : (d true).map g = (d false).map g) :
    Subring (Bool → SquareMatrix₉ n B) where
  carrier := {X | (∀ k, IsMatrixChainMap dg (d k) (X k)) ∧ IsMatrixNullHomotopic dg ((d true).map g) ((X true - X false).map g)}
  mul_mem' := fun {X Y} a b => ⟨fun k => isMatrixChainMap_mul (a.1 k) (b.1 k), by
    have := isMatrixNullHomotopic_add (isMatrixNullHomotopic_mul_left (isMatrixChainMap_map g (a.1 true)) b.2) (isMatrixNullHomotopic_mul_right (hd ▸ isMatrixChainMap_map g (b.1 false)) a.2)
    convert this using 1
    simp only [← RingHom.mapMatrix_apply, ← map_mul, ← map_add, Pi.mul_apply]
    congr 1; noncomm_ring⟩
  one_mem' := ⟨fun _ => isMatrixChainMap_one, by simpa using isMatrixNullHomotopic_zero⟩
  add_mem' := fun {X Y} a b => ⟨fun k => isMatrixChainMap_add (a.1 k) (b.1 k), by
    convert isMatrixNullHomotopic_add a.2 b.2 using 1
    simp only [← RingHom.mapMatrix_apply, ← map_add, Pi.add_apply]
    congr 1; abel⟩
  zero_mem' := ⟨fun _ => by simpa using isMatrixChainMap_scalar (0 : B), by simpa using isMatrixNullHomotopic_zero⟩
  neg_mem' := fun {X} a => ⟨fun k => ⟨gr_neg (a.1 k).1, by simp [(a.1 k).2]⟩, by
    convert isMatrixNullHomotopic_neg a.2 using 1
    simp only [← RingHom.mapMatrix_apply, ← map_neg, Pi.neg_apply]
    congr 1; abel⟩
def Nls {d : Bool → SquareMatrix₉ n B} {g : B →+* B'} (hd) : TwoSidedIdeal (CongruentPairSubring dg d g hd) :=
  .mk' {X | ∀ k, IsMatrixNullHomotopic dg (d k) (X.1 k)} (fun _ => isMatrixNullHomotopic_zero) (fun a b k => isMatrixNullHomotopic_add (a k) (b k))
    (fun a k => isMatrixNullHomotopic_neg (a k)) (fun {x _} b k => isMatrixNullHomotopic_mul_left (x.2.1 k) (b k))
    (fun {_ y} a k => isMatrixNullHomotopic_mul_right (y.2.1 k) (a k))
theorem nullHomotopic_quotient_mk_eq_iff {d : Bool → SquareMatrix₉ n B} {g : B →+* B'} {hd} {X Y : CongruentPairSubring dg d g hd} :
    (Nls hd).ringCon.mk' X = (Nls hd).ringCon.mk' Y ↔ ∀ k, IsMatrixNullHomotopic dg (d k) (X.1 k - Y.1 k) :=
  (RingCon.eq _).trans ((TwoSidedIdeal.rel_iff _ _ _).trans (TwoSidedIdeal.mem_mk' ..))

theorem hom_ring [Finite B] {s : A →+* T} {ω : A →+* B} {d : Bool → SquareMatrix₉ n B} {τ : Bool → T → SquareMatrix₉ n B}
    {𝔩 : Ideal B} (act : ∀ k, Act s ω dg (d k) (τ k)) (cg : Cong 𝔩 dg (d true) (d false) (τ true) (τ false)) :
    ∃ (D : Type) (_ : CommRing D) (_ : Finite D) (φ : T →+* D) (β : B →+* D) (μ : Bool → D → SquareMatrix₉ n B),
      (∀ a, φ (s a) = β (ω a)) ∧ (∀ k, Act β (RingHom.id B) dg (d k) (μ k)) ∧
      Cong 𝔩 dg (d true) (d false) (μ true) (μ false) ∧ (∀ k t, IsMatrixNullHomotopic dg (d k) (μ k (φ t) - τ k t)) ∧
      ∀ x, (∀ k, IsMatrixNullHomotopic dg (d k) (μ k x)) → x = 0 := by
  let Q := (Nls (dg := dg) cg.1).ringCon.Quotient
  let mk : CongruentPairSubring dg d _ cg.1 →+* Q := (Nls cg.1).ringCon.mk'
  have sj : Function.Surjective mk := RingCon.mk'_surjective _
  have : Finite Q := .of_surjective _ sj
  choose o ho using sj
  let t : T → CongruentPairSubring dg d _ cg.1 := fun f => ⟨fun k => τ k f, fun k => (act k).chn f, cg.2 f⟩
  let φ : T →+* Q := RingHom.mk' ⟨⟨fun f => mk (t f), nullHomotopic_quotient_mk_eq_iff.2 fun k => act_one (act k)⟩,
    fun f g => nullHomotopic_quotient_mk_eq_iff.2 fun k => (act k).mul f g⟩ fun f g => nullHomotopic_quotient_mk_eq_iff.2 fun k => (act k).add f g
  let b : B →+* CongruentPairSubring dg d _ cg.1 := (RingHom.pi fun _ => Matrix.scalar (Fin n)).codRestrict _ fun a =>
    ⟨fun _ => isMatrixChainMap_scalar a, by simpa using isMatrixNullHomotopic_zero⟩
  have hb : ∀ a x, mk (b a) * x = x * mk (b a) := fun a x => by
    rw [← ho x, ← map_mul, ← map_mul]
    exact congrArg mk (Subtype.ext (funext fun k => Matrix.scalar_commute a (mul_comm a) _))
  let D := Subring.closure (Set.range φ ∪ Set.range (mk.comp b))
  let cr : CommRing D := Subring.closureCommRingOfComm (by
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩) _ (⟨y, rfl⟩ | ⟨y, rfl⟩) _ <;> refine (commute_iff_eq _ _).2 ?_
    · rw [← map_mul, mul_comm, map_mul]
    · exact (hb _ _).symm
    · exact hb _ _
    · exact hb _ _)
  refine ⟨D, cr, inferInstance, φ.codRestrict D fun x => Subring.subset_closure (.inl ⟨x, rfl⟩),
    (mk.comp b).codRestrict D fun x => Subring.subset_closure (.inr ⟨x, rfl⟩), fun k x => (o x).1 k,
    fun a => Subtype.ext (nullHomotopic_quotient_mk_eq_iff.2 fun k => (act k).sc a), fun k => ⟨(act k).dif, fun f => (o f).2.1 k,
      fun f g => nullHomotopic_quotient_mk_eq_iff.1 (?_ : mk _ = mk (o f + o g)) k, fun f g => nullHomotopic_quotient_mk_eq_iff.1 (?_ : mk _ = mk (o f * o g)) k,
      fun a => nullHomotopic_quotient_mk_eq_iff.1 (ho _ : _ = mk (b a)) k⟩, ⟨cg.1, fun f => (o f).2.2⟩,
    fun k f => nullHomotopic_quotient_mk_eq_iff.1 (ho _ : _ = mk (t f)) k, fun x hx => Subtype.ext ((ho _).symm.trans
      (nullHomotopic_quotient_mk_eq_iff.2 (fun k => by simpa using hx k) : _ = mk 0))⟩
  · simp [ho]
  · simp [ho]

variable {σ : A →+* P} {s : A →+* B} {d X Y : SquareMatrix₉ n B} {τ : P → SquareMatrix₉ n B}
def NullHomotopicIdeal₂ (h : Act σ s dg d τ) : Ideal P where
  carrier := {x | IsMatrixNullHomotopic dg d (τ x)}
  add_mem' := fun a b => isMatrixNullHomotopic_of_sub (isMatrixNullHomotopic_add a b) (h.add _ _)
  zero_mem' := act_zero h
  smul_mem' := fun c _ a => isMatrixNullHomotopic_of_sub (isMatrixNullHomotopic_mul_left (h.chn c) a) (h.mul _ _)
theorem isMatrixNullHomotopic_sub_symm (h : IsMatrixNullHomotopic dg d (X - Y)) : IsMatrixNullHomotopic dg d (Y - X) := by simpa using isMatrixNullHomotopic_neg h
theorem isMatrixNullHomotopic_sub_trans {Z} (h : IsMatrixNullHomotopic dg d (X - Y)) (h' : IsMatrixNullHomotopic dg d (Y - Z)) : IsMatrixNullHomotopic dg d (X - Z) := by
  simpa using isMatrixNullHomotopic_add h h'
theorem isMatrixNullHomotopic_pow_sub_pow (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) (h : IsMatrixNullHomotopic dg d (X - Y)) (r : ℕ) :
    IsMatrixNullHomotopic dg d (X ^ r - Y ^ r) := by
  induction r with
  | zero => simpa using isMatrixNullHomotopic_zero
  | succ r ih =>
    convert isMatrixNullHomotopic_add (isMatrixNullHomotopic_mul_right hX ih) (isMatrixNullHomotopic_mul_left (isMatrixChainMap_pow hY r) h) using 1
    simp only [pow_succ]; noncomm_ring
theorem isMatrixNullHomotopic_pow_of_mem_ideal (h : Act σ s dg d τ) {f r} (e : f ^ r ∈ NullHomotopicIdeal₂ h) : IsMatrixNullHomotopic dg d (τ f ^ r) :=
  isMatrixNullHomotopic_of_sub e (isMatrixNullHomotopic_sub_symm (act_pow h f r))
theorem act_sub (h : Act σ s dg d τ) (f g) : IsMatrixNullHomotopic dg d (τ (f - g) - (τ f - τ g)) := by
  have := isMatrixNullHomotopic_neg (h.add (f - g) g)
  rw [sub_add_cancel] at this
  convert this using 1; abel
theorem act_comp {A' P' : Type} [CommRing A'] [CommRing P'] (h : Act σ s dg d τ) (α : P' →+* P)
    {σ' : A' →+* P'} (u : A' →+* A) {s'} (e : ∀ a, α (σ' a) = σ (u a)) (e' : ∀ a, s' a = s (u a)) :
    Act σ' s' dg d fun f => τ (α f) :=
  ⟨h.dif, fun _ => h.chn _, fun _ _ => by simpa using h.add _ _, fun _ _ => by simpa using h.mul _ _,
    fun a => by simpa [e, e'] using h.sc _⟩
theorem act_prod (h : Act σ s dg d τ) (L : List P) :
    IsMatrixChainMap dg d (L.map τ).prod ∧ IsMatrixNullHomotopic dg d (τ L.prod - (L.map τ).prod) := by
  induction L with
  | nil => exact ⟨isMatrixChainMap_one, act_one h⟩
  | cons a L ih =>
    exact ⟨isMatrixChainMap_mul (h.chn a) ih.1, isMatrixNullHomotopic_sub_trans (h.mul _ _) (by have := isMatrixNullHomotopic_mul_left (h.chn a) ih.2; rwa [mul_sub] at this)⟩
theorem ghost (hG : C.Ghost) (h : Act σ s dg d τ) {m} (hm : ∀ i, dg i ≤ m) {𝔠 : Ideal P}
    (hc : ∀ f ∈ 𝔠, ∀ j, KillsCohomology₃ dg d (τ f) j) : 𝔠 ^ (m + 1) ≤ NullHomotopicIdeal₂ h := by
  rw [Submodule.pow_eq_span_pow_set, Submodule.span_le]
  intro x hx
  obtain ⟨f, rfl⟩ := Set.mem_pow.1 hx
  refine isMatrixNullHomotopic_of_sub ?_ (act_prod h _).2
  rw [List.map_ofFn]
  exact hG _ _ _ _ _ _ h.dif hm fun i => ⟨h.chn _, hc _ (f i).2⟩
theorem killsCohomology_congr_homotopic (h : IsMatrixNullHomotopic dg d (X - Y)) {j} (e : KillsCohomology₃ dg d Y j) : KillsCohomology₃ dg d X j := fun v a b => by
  obtain ⟨u, hu⟩ := e v a b
  obtain ⟨w, hw⟩ := exists_coboundary_of_isMatrixNullHomotopic h b
  exact ⟨w + u, by rw [Matrix.mulVec_add, ← hu, ← hw, Matrix.sub_mulVec, sub_add_cancel]⟩
theorem kil_map_ringEquiv (e : B ≃+* B') {j} (h : KillsCohomology₃ dg d X j) :
    KillsCohomology₃ dg (d.map (e : B →+* B')) (X.map (e : B →+* B')) j := fun v a b => by
  have k : ∀ (Z : SquareMatrix₉ n B) w, Z.map (e : B →+* B') *ᵥ (e ∘ w) = e ∘ (Z *ᵥ w) := fun Z w =>
    funext fun i => (RingHom.map_mulVec (e : B →+* B') Z w i).symm
  obtain ⟨w, rfl⟩ : ∃ w, v = e ∘ w := ⟨e.symm ∘ v, by ext; simp⟩
  obtain ⟨u, hu⟩ := h w (fun i hi => by simpa using a i hi)
    (funext fun i => by simpa using congrFun ((k d w).symm.trans b) i)
  exact ⟨e ∘ u, by rw [k, k, hu]⟩
theorem killsCohomology_map_coe_ringEquiv_iff (e : B ≃+* B') {j} :
    KillsCohomology₃ dg (d.map (e : B →+* B')) (X.map (e : B →+* B')) j ↔ KillsCohomology₃ dg d X j :=
  ⟨fun h => by simpa [Matrix.map_map, Function.comp_def] using kil_map_ringEquiv e.symm h, kil_map_ringEquiv e⟩
end DerivedPatching.At
end
section

open scoped Matrix TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation PolarisedDeformation.th1 PolarisedDeformation.ca1 PolarisedDeformation.ca2 DerivedPatching.GradedMatrixComplexes

namespace DerivedPatching.DerivedPatchingTowers
section
variable {A A' : Type} [CommRing A] [CommRing A'] {n : ℕ} {dg : Fin n → ℕ} {d X Y : SquareMatrix₉ n A}

theorem isMatrixNullHomotopic_pow_of_homotopic (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) (h : IsMatrixNullHomotopic dg d (X - Y)) (k : ℕ)
    (hk : IsMatrixNullHomotopic dg d (Y ^ k)) : IsMatrixNullHomotopic dg d (X ^ k) := by
  refine isMatrixNullHomotopic_of_sub hk ?_
  clear hk
  induction k with
  | zero => simpa using isMatrixNullHomotopic_zero
  | succ k ih =>
    have := isMatrixNullHomotopic_add (isMatrixNullHomotopic_mul_left hX ih) (isMatrixNullHomotopic_mul_right (isMatrixChainMap_pow hY k) h)
    rwa [show X * (X ^ k - Y ^ k) + (X - Y) * Y ^ k = X ^ (k + 1) - Y ^ (k + 1) by
      rw [pow_succ', pow_succ']; noncomm_ring] at this
theorem cohomologyMap_eq_zero_iff_killsCohomology (hX : IsMatrixChainMap dg d X) (j : ℕ) : qm hX j = 0 ↔ KillsCohomology₃ dg d X j :=
  ⟨fun h v h1 h2 => (Submodule.Quotient.mk_eq_zero _).1
    (LinearMap.congr_fun h (Submodule.Quotient.mk ⟨v, h1, h2⟩)), fun h => by
      ext z; exact (Submodule.Quotient.mk_eq_zero _).2 (h z z.2.1 z.2.2)⟩
theorem isNilpotent_qm_of_nul_pow (hX : IsMatrixChainMap dg d X) (j k : ℕ) (h : IsMatrixNullHomotopic dg d (X ^ k)) : IsNilpotent (qm hX j) := by
  refine ⟨k, Eq.trans ?_ ((cohomologyMap_eq_zero_iff_killsCohomology (isMatrixChainMap_pow hX k) j).2 (killsCohomology_of_isMatrixNullHomotopic h j))⟩
  clear h
  induction k with
  | zero => simpa using (cohomologyMap_one₂ j).symm
  | succ k ih => rw [pow_succ, ih, ← cohomologyMap_mul₂]; simp only [pow_succ]
theorem qm_chainMap_sub (hX : IsMatrixChainMap dg d X) (hY : IsMatrixChainMap dg d Y) (j : ℕ) :
    qm (isMatrixChainMap_sub hX hY) j = qm hX j - qm hY j := by
  rw [eq_sub_iff_add_eq, ← qm_chainMap_add]; simp only [sub_add_cancel]
theorem killsCohomology_of_sub_nullHomotopic {j} (h : IsMatrixNullHomotopic dg d (X - Y)) (hY : KillsCohomology₃ dg d Y j) : KillsCohomology₃ dg d X j := fun v h1 h2 => by
  obtain ⟨u, hu⟩ := exists_coboundary_of_isMatrixNullHomotopic h h2
  obtain ⟨w, hw⟩ := hY v h1 h2
  exact ⟨u + w, by rw [Matrix.mulVec_add, ← hu, ← hw, ← Matrix.add_mulVec, sub_add_cancel]⟩
theorem map_mv (φ : A →+* A') (X : SquareMatrix₉ n A) (v : Fin n → A) :
    X.map φ *ᵥ (φ ∘ v) = φ ∘ (X *ᵥ v) := funext fun i => (φ.map_mulVec X v i).symm
theorem ker_vec {φ : A →+* A'} {a : A} (ha : RingHom.ker φ = Ideal.span {a}) {v : Fin n → A}
    (h : φ ∘ v = 0) : ∃ w, v = a • w ∧ ∀ i, v i = 0 → w i = 0 := by
  have : ∀ i, ∃ w, v i = a * w ∧ (v i = 0 → w = 0) := fun i => by
    by_cases e : v i = 0
    · exact ⟨0, by simp [e], fun _ => rfl⟩
    · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (ha.le (congrFun h i))
      exact ⟨w, hw, fun e' => (e e').elim⟩
  choose w hw using this
  exact ⟨w, funext fun i => (hw i).1, fun i => (hw i).2⟩
theorem gr_vec {e : ℤ} (hX : RaisesDegreeBy dg e X) (v : Fin n → A) (i) (h : ∀ k, (dg i : ℤ) = dg k + e → v k = 0) :
    (X *ᵥ v) i = 0 := by
  refine (Finset.sum_eq_zero fun k _ => ?_ : ∑ k, X i k * v k = 0)
  by_cases hk : (dg i : ℤ) = dg k + e
  · rw [h k hk, mul_zero]
  · rw [hX i k hk, zero_mul]
theorem torsion_kil_map_mul_universal_coefficients [IsDomain A] {φ : A →+* A'} (hφ : Function.Surjective φ) {a : A}
    (ha : RingHom.ker φ = Ideal.span {a}) (hd : Dif dg d) (cX : IsMatrixChainMap dg d X) {j}
    (hX : KillsCohomology₃ dg d X (j + 1)) (hY : KillsCohomology₃ dg d Y j) : KillsCohomology₃ dg (d.map φ) ((Y * X).map φ) j := by
  intro v h1 h2
  have : ∀ i, ∃ b, φ b = v i ∧ (dg i ≠ j → b = 0) := fun i => by
    by_cases e : dg i = j
    · exact (hφ (v i)).imp fun b hb => ⟨hb, fun e' => (e' e).elim⟩
    · exact ⟨0, by simp [h1 i e], fun _ => rfl⟩
  choose b hb using this
  obtain rfl : v = φ ∘ b := funext fun i => (hb i).1.symm
  obtain ⟨w, hw, w0⟩ := ker_vec ha ((map_mv φ d b).symm.trans h2)
  have dw : d *ᵥ w = 0 := by
    by_cases e : a = 0
    · rw [show w = 0 from funext fun i => w0 i (by simp [hw, e]), Matrix.mulVec_zero]
    · refine (smul_eq_zero.1 ?_).resolve_left e
      rw [← Matrix.mulVec_smul, ← hw, Matrix.mulVec_mulVec, hd.2, Matrix.zero_mulVec]
  have wd : ∀ i, dg i ≠ j + 1 → w i = 0 := fun i hi =>
    w0 i (gr_vec hd.1 b i fun k hk => (hb k).2 (by omega))
  obtain ⟨u, hu⟩ := hX w wd dw
  let u' : Fin n → A := fun i => if dg i = j then u i else 0
  have hu' : X *ᵥ w = d *ᵥ u' := funext fun i => by
    by_cases e : dg i = j + 1
    · rw [hu, ← sub_eq_zero, ← Pi.sub_apply, ← Matrix.mulVec_sub]
      exact gr_vec hd.1 _ i fun k hk => by simp [u', show dg k = j by omega]
    · rw [gr_vec cX.1 w i fun k hk => wd k (by omega),
        gr_vec hd.1 u' i fun k hk => if_neg (by omega)]
  obtain ⟨p, hp⟩ := hY (X *ᵥ b - a • u') (fun i hi => by
    simp [u', hi, gr_vec cX.1 b i fun k hk => (hb k).2 (by omega)]) (by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← cX.2, ← Matrix.mulVec_mulVec, hw,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hu', sub_self])
  have a0 : φ a = 0 := RingHom.mem_ker.1 (ha ▸ Ideal.mem_span_singleton_self a)
  refine ⟨φ ∘ p, ?_⟩
  rw [map_mv, map_mv, ← hp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_smul]
  ext i; simp [a0]
theorem kil_of_forall_kil_map [IsLocalRing A] [IsNoetherianRing A] {Q : ℕ → Type} [∀ r, CommRing (Q r)]
    (φ : ∀ r, A →+* Q r) (hφ : ∀ r, Function.Surjective (φ r))
    (ha : ∀ r, ∃ a ∈ maximalIdeal A ^ r, RingHom.ker (φ r) = Ideal.span {a}) {j}
    (h : ∀ r, KillsCohomology₃ dg (d.map (φ r)) (X.map (φ r)) j) : KillsCohomology₃ dg d X j := fun v h1 h2 => by
  have h3 := (maximalIdeal A).iInf_pow_smul_eq_bot_of_le_jacobson
    (M := (Fin n → A) ⧸ LinearMap.range d.mulVecLin) (maximalIdeal_le_jacobson _)
  suffices (LinearMap.range d.mulVecLin).mkQ (X *ᵥ v) = 0 from
    ((Submodule.Quotient.mk_eq_zero _).1 this).imp fun u hu => hu.symm
  rw [← Submodule.mem_bot A, ← h3, Submodule.mem_iInf]
  intro r
  obtain ⟨a, a1, a2⟩ := ha r
  obtain ⟨u, hu⟩ := h r (φ r ∘ v) (fun i hi => by simp [h1 i hi]) (by rw [map_mv, h2]; ext; simp)
  obtain ⟨u, rfl⟩ := (hφ r).comp_left u
  obtain ⟨w, hw, -⟩ := ker_vec a2 (v := X *ᵥ v - d *ᵥ u) (funext fun i => by
    simpa [map_mv, sub_eq_zero] using congrFun hu i)
  rw [eq_add_of_sub_eq hw, map_add, map_smul, show (LinearMap.range d.mulVecLin).mkQ (d *ᵥ u) = 0 from
    (Submodule.Quotient.mk_eq_zero _).2 ⟨u, rfl⟩, add_zero]
  exact Submodule.smul_mem_smul a1 trivial
theorem act_cont {B P : Type} [CommRing B] [CommRing P] [IsLocalRing P] [IsNoetherianRing P] [Finite A]
    {σ : B →+* P} {s : B →+* A} {τ : P → SquareMatrix₉ n A} (h : Act σ s dg d τ) {f g : P}
    (e : f - g ∈ maximalIdeal P ^ Nat.card (SquareMatrix₉ n A)) : IsMatrixNullHomotopic dg d (τ f - τ g) := by
  let K : Ideal P :=
    { carrier := {f | IsMatrixNullHomotopic dg d (τ f)}
      add_mem' := fun ha hb => isMatrixNullHomotopic_of_sub (isMatrixNullHomotopic_add ha hb) (h.add _ _)
      zero_mem' := act_zero h
      smul_mem' := fun c _ ha => isMatrixNullHomotopic_of_sub (isMatrixNullHomotopic_mul_left (h.chn c) ha) (h.mul _ _) }
  have hK : ∀ f g, f - g ∈ K ↔ IsMatrixNullHomotopic dg d (τ f - τ g) := fun f g => by
    have := h.add (f - g) g
    rw [sub_add_cancel] at this
    exact ⟨fun e => by convert isMatrixNullHomotopic_add this e using 1; abel,
      fun e => by convert isMatrixNullHomotopic_sub e this using 1; simp [K]⟩
  have inj : Function.Injective fun x : P ⧸ K => τ x.out := fun x y e => by
    rw [← x.out_eq, ← y.out_eq]
    exact Ideal.Quotient.eq.2 ((hK _ _).2 (by simpa [show τ x.out = τ y.out from e] using isMatrixNullHomotopic_zero))
  have := Finite.of_injective _ inj
  exact (hK _ _).1 (Ideal.Quotient.eq.1 (pow_ker (Ideal.Quotient.mk K)
    (Ideal.pow_le_pow_right (Nat.card_le_card_of_injective _ inj) e)))
end

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {P R : CompleteNoetherianLocalAlgebra E}
theorem lift_pow (θ : P.R →ₐ[OE E] R.R) (hθ : Function.Surjective θ) {s : ℕ} {x : R.R}
    (h : x ∈ maximalIdeal R.R ^ s) : ∃ y ∈ maximalIdeal P.R ^ s, θ y = x := by
  rwa [← map_maximalIdeal_of_surjective (θ : P.R →+* R.R) hθ, ← Ideal.map_pow,
    Ideal.mem_map_iff_of_surjective (θ : P.R →+* R.R) hθ] at h
theorem iharaAvoidance_comap (θ : P.R →ₐ[OE E] R.R) (hθ : Function.Surjective θ) {J : Bool → Ideal R.R} {e : ℕ}
    (h : IharaAvoidance R J e) : IharaAvoidance P (fun k => (J k).comap θ) e := by
  have kd1 : ∀ I : Ideal R.R, quotientKrullDim P (I.comap θ) = quotientKrullDim R I := fun I => ringKrullDim_eq_of_ringEquiv
    (RingEquiv.ofBijective (Ideal.quotientMap I (θ : P.R →+* R.R) le_rfl)
      ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hθ⟩)
  have pr : ∀ (I : Ideal R.R) (p : Ideal P.R), p.IsPrime → I.comap θ ≤ p →
      ∃ q : Ideal R.R, q.IsPrime ∧ p = q.comap θ := fun I p hp hI =>
    have h0 : RingHom.ker θ ≤ p := (Ideal.comap_mono bot_le).trans hI
    ⟨p.map θ, Ideal.map_isPrime_of_surjective hθ h0, by
      rw [Ideal.comap_map_of_surjective _ hθ]; exact (sup_eq_left.2 h0).symm⟩
  have le : ∀ {I I' : Ideal R.R}, I.comap θ ≤ I'.comap θ ↔ I ≤ I' :=
    Ideal.comap_le_comap_iff_of_surjective θ hθ _ _
  have lm : ∀ I : Ideal R.R, I.comap θ ⊔ lam P = (I ⊔ lam R).comap θ := fun I => by
    conv_rhs => rw [← lam_map θ, ← Ideal.map_comap_of_surjective θ hθ I, ← Ideal.map_sup,
      Ideal.comap_map_of_surjective _ hθ]
    exact (sup_eq_left.2 (le_sup_of_le_left (Ideal.comap_mono bot_le))).symm
  have hV : ∀ I : Ideal R.R, V P (I.comap θ) = (fun x => x.comp θ) '' V R I := fun I => by
    refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
    · have h0 : RingHom.ker θ ≤ RingHom.ker y := (Ideal.comap_mono bot_le).trans hy
      refine ⟨AlgHom.liftOfSurjective θ hθ y h0, fun x hx => ?_, AlgHom.ext fun x =>
        AlgHom.liftOfSurjective_apply θ hθ y h0 x⟩
      obtain ⟨x, rfl⟩ := hθ x
      exact (AlgHom.liftOfSurjective_apply θ hθ y h0 x).trans (hy hx)
    · rintro ⟨y, hy, rfl⟩ x hx
      exact hy hx
  obtain ⟨x, x1, x2, x3, x4⟩ := h.ex
  refine ⟨fun k => by rw [lm, kd1]; exact h.dim k, x.comap θ, x1.comap _, by simpa using x2,
    fun p hp h1 h2 => ?_, fun y hy => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := pr _ p hp h1
    rw [x3 q hq (le.1 h1) (kd1 q ▸ h2)]
  rw [hV] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨D, d1, d2, d3, d4, d5, d6⟩ := x4 y hy
  refine ⟨D.comap θ, d1.comap _, le.2 d2, fun _ h => d3 h, hV D ▸ girr_image_comp θ d4, kd1 D ▸ d5,
    fun p hp h1 h2 => ?_⟩
  rw [lm] at h1
  obtain ⟨q, hq, rfl⟩ := pr _ p hp h1
  obtain ⟨d7, d8⟩ := d6 q hq (le.1 h1) (kd1 q ▸ h2)
  refine ⟨le.2 d7, fun p hp h3 h4 h5 => ?_⟩
  obtain ⟨q', hq', rfl⟩ := pr _ p hp h3
  rw [d8 q' hq' (le.1 h3) (le.1 h4) (kd1 q' ▸ h5)]
theorem sub_all {W C : Type} [CommRing C] [Algebra (OE E) C] (I : Ideal C)
    (a b : MvPolynomial W (OE E) →ₐ[OE E] C) (h : ∀ w, a (.X w) - b (.X w) ∈ I) (f) : a f - b f ∈ I :=
  Ideal.Quotient.eq.1 (AlgHom.congr_fun (MvPolynomial.algHom_ext (f := (Ideal.Quotient.mkₐ _ I).comp a)
    (g := (Ideal.Quotient.mkₐ _ I).comp b) fun w => Ideal.Quotient.eq.2 (h w)) f)
theorem ker_iff (fd : FiniteDimensional ℚ_[l] E) (κ : P.R →ₐ[OE E] R.R) (hκ : Function.Surjective κ)
    {W : Type} {t : W → R.R} {c : W → P.R} (hc : ∀ w, κ (c w) = t w) (dn : IsTopologicallyGeneratedBy R (Set.range t))
    {D : Type} [Ring D] [Algebra (OE E) D] [Module.Finite (OE E) D] (α : P.R →ₐ[OE E] D)
    (β : MvPolynomial W (OE E) →ₐ[OE E] D) (hcm : ∀ f g, Commute (β f) (α g))
    (h0 : ∀ f, κ f = 0 → IsNilpotent (α f))
    (h1 : ∀ w, IsNilpotent (β (.X w) - α (c w))) (z : Pt R) :
    (∀ f, α f = 0 → z (κ f) = 0) ↔ ∀ f, β f = 0 → MvPolynomial.aeval (fun w => z (t w)) f = 0 := by
  have := noethO fd
  let γ := Algebra.TensorProduct.lift β α hcm
  have hr : ∀ x, x ∈ (RingHom.ker γ).radical ↔ IsNilpotent (γ x) := fun x =>
    exists_congr fun k => by rw [RingHom.mem_ker, map_pow]
  have key : ∀ f, IsNilpotent (β f - α (MvPolynomial.aeval c f)) := fun f => by
    have e := sub_all (C := MvPolynomial W (OE E) ⊗[OE E] P.R) (RingHom.ker γ).radical
      (Algebra.TensorProduct.includeLeft : _ →ₐ[OE E] MvPolynomial W (OE E) ⊗[OE E] P.R)
      ((Algebra.TensorProduct.includeRight : P.R →ₐ[OE E] _).comp (MvPolynomial.aeval c))
      (fun w => (hr _).2 (by simpa [γ] using h1 w)) f
    simpa [γ] using (hr _).1 e
  have ev : ∀ f, κ (MvPolynomial.aeval c f) = MvPolynomial.aeval t f := fun f => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, funext hc]
  have ev' : ∀ f, MvPolynomial.aeval (fun w => z (t w)) f = z (MvPolynomial.aeval t f) := fun f => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine ⟨fun h f hf => ?_, fun h => ?_⟩
  · obtain ⟨k, hk⟩ : IsNilpotent (α (MvPolynomial.aeval c f)) := by simpa [hf] using key f
    have := h _ ((map_pow α _ _).trans hk)
    rw [map_pow, map_pow, ev, ← ev'] at this
    exact eq_zero_of_pow_eq_zero this
  let I := (RingHom.ker α).radical
  have hI : ∀ x, x ∈ I ↔ IsNilpotent (α x) := fun x =>
    exists_congr fun k => by rw [RingHom.mem_ker, map_pow]
  have : Module.Finite (OE E) (P.R ⧸ RingHom.ker α) :=
    .of_injective (Ideal.kerLiftAlg α).toLinearMap (Ideal.kerLiftAlg_injective α)
  have : Module.Finite (OE E) (P.R ⧸ I) := .of_surjective
    (Ideal.Quotient.factorₐ (OE E) (Ideal.le_radical : _ ≤ I)).toLinearMap
    (Ideal.Quotient.factor_surjective (Ideal.le_radical : _ ≤ I))
  let ψ := (Ideal.Quotient.mkₐ (OE E) I).comp (MvPolynomial.aeval c)
  have hψ : Function.Surjective ψ := by
    have : Finite (OE E ⧸ maximalIdeal (OE E)) := pow_one (maximalIdeal (OE E)) ▸ fin_pow fd (integersCompleteLocal E fd) 1
    have f1 := Submodule.finite_quotient_smul (N := (⊤ : Submodule (OE E) (P.R ⧸ I)))
      (maximalIdeal (OE E)) Module.Finite.fg_top
    rw [Ideal.smul_top_eq_map] at f1
    have : Finite ((P.R ⧸ I) ⧸ (maximalIdeal (OE E)).map (algebraMap _ (P.R ⧸ I))) := f1
    refine LinearMap.range_eq_top.1 (top_le_iff.1 (Submodule.le_of_le_smul_of_le_jacobson_bot
      (N := LinearMap.range ψ.toLinearMap) Module.Finite.fg_top (maximalIdeal_le_jacobson _) fun g _ => ?_))
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
    obtain ⟨b, hb, h2⟩ := dn (κ g) _
    obtain ⟨f, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval _ t).le hb
    obtain ⟨m, h3, h4⟩ := lift_pow κ hκ h2
    have h5 := pow_ker ((Ideal.Quotient.mk ((maximalIdeal (OE E)).map (algebraMap _ (P.R ⧸ I)))).comp
      (Ideal.Quotient.mk I)) (s := 0) (by rwa [sub_zero])
    refine Submodule.mem_sup.2 ⟨_, ⟨f, rfl⟩, Ideal.Quotient.mk I m, ?_, Ideal.Quotient.eq.2
      ((hI _).2 (h0 (MvPolynomial.aeval c f + m - g) (by simp [h4, ev])))⟩
    rw [Ideal.smul_top_eq_map]
    exact Ideal.Quotient.eq_zero_iff_mem.1 (h5.trans (map_zero _))
  have h2 : RingHom.ker ψ ≤ RingHom.ker (MvPolynomial.aeval fun w => z (t w)) := fun f hf => by
    obtain ⟨k, hk⟩ : IsNilpotent (β f) := by
      simpa using ((hcm f _).sub_left (.refl _)).isNilpotent_add (key f)
        ((hI _).1 (Ideal.Quotient.eq_zero_iff_mem.1 hf))
    exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans (h _ ((map_pow β _ _).trans hk)))
  let y := (AlgHom.liftOfSurjective ψ hψ _ h2).comp (Ideal.Quotient.mkₐ _ I)
  have y0 : ∀ f ∈ I, y f = 0 := fun f hf => by simp [y, Ideal.Quotient.eq_zero_iff_mem.2 hf]
  have h3 : RingHom.ker κ.toRingHom ≤ RingHom.ker y.toRingHom := fun f hf => y0 f ((hI f).2 (h0 f hf))
  have e : AlgHom.liftOfSurjective κ hκ y h3 = z :=
    dn.pt_ext (by
      rintro _ ⟨w, rfl⟩
      rw [← hc, AlgHom.liftOfSurjective_apply, hc]
      simpa [ψ, y] using AlgHom.liftOfSurjective_apply ψ hψ _ h2 (.X w))
  intro f hf
  rw [← e, AlgHom.liftOfSurjective_apply]
  exact y0 f (Ideal.le_radical hf)
end DerivedPatching.DerivedPatchingTowers
end
