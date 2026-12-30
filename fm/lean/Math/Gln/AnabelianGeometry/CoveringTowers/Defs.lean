import Gln.AnabelianGeometry.CoveringTowers.Statement

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

open Matrix

variable (p : ℕ) [Fact p.Prime]

section Iwasawa

variable (H : Type) [Group H] [TopologicalSpace H] {H' : Type} [Group H'] [TopologicalSpace H']

def compatibleSystems :
    Subalgebra ℤ_[p] (∀ N : OpenNormalSubgroup H, MonoidAlgebra ℤ_[p] (H ⧸ N.toSubgroup)) where
  carrier := {a | ∀ (N N' : OpenNormalSubgroup H) (h : N.toSubgroup ≤ N'.toSubgroup),
    MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p] (QuotientGroup.map _ _ (.id H) h) (a N) = a N'}
  mul_mem' ha hb N N' h := by simp only [Pi.mul_apply, map_mul, ha N N' h, hb N N' h]
  add_mem' ha hb N N' h := by simp only [Pi.add_apply, map_add, ha N N' h, hb N N' h]
  algebraMap_mem' c _ _ _ := AlgHom.commutes _ c

def Iwasawa : Type := compatibleSystems p H

namespace Iwasawa

instance instRing : Ring (Iwasawa p H) := inferInstanceAs (Ring (compatibleSystems p H))

instance instAlgebraPadicInt : Algebra ℤ_[p] (Iwasawa p H) := inferInstanceAs (Algebra ℤ_[p] (compatibleSystems p H))

variable {H}

def proj (N : OpenNormalSubgroup H) : Iwasawa p H →ₐ[ℤ_[p]] MonoidAlgebra ℤ_[p] (H ⧸ N.toSubgroup) :=
  (Pi.evalAlgHom _ _ N).comp (compatibleSystems p H).val

variable {p} in
@[ext]
theorem ext {a b : Iwasawa p H} (h : ∀ N, proj p N a = proj p N b) : a = b :=
  Subtype.ext (funext h)

variable {p} in
theorem mapDomain_proj {N N' : OpenNormalSubgroup H} (h : N.toSubgroup ≤ N'.toSubgroup)
    (a : Iwasawa p H) :
    MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p] (QuotientGroup.map _ _ (.id H) h) (proj p N a) =
      proj p N' a :=
  a.2 N N' h

instance instCommRing (T : Type) [CommGroup T] [TopologicalSpace T] : CommRing (Iwasawa p T) where
  mul_comm a b := ext fun N => by rw [map_mul, map_mul, mul_comm]

instance instTopologicalSpace : TopologicalSpace (Iwasawa p H) :=
  .induced (fun a (N : OpenNormalSubgroup H) x => (proj p N a).coeff x) Pi.topologicalSpace

def of : H →* Iwasawa p H where
  toFun x := ⟨fun N => MonoidAlgebra.of _ _ (x : H ⧸ N.toSubgroup), fun _ _ _ => by simp; rfl⟩
  map_one' := rfl
  map_mul' x y := ext fun N => (MonoidAlgebra.of ℤ_[p] (H ⧸ N.toSubgroup)).map_mul x y

def preimage (f : H →ₜ* H') (N : OpenNormalSubgroup H') : OpenNormalSubgroup H :=
  ⟨⟨N.toSubgroup.comap f.toMonoidHom, N.isOpen.preimage f.continuous⟩, Subgroup.normal_comap _⟩

def map (f : H →ₜ* H') : Iwasawa p H →ₐ[ℤ_[p]] Iwasawa p H' :=
  (AlgHom.pi fun N : OpenNormalSubgroup H' => (MonoidAlgebra.mapDomainAlgHom ℤ_[p] ℤ_[p]
    (QuotientGroup.map (preimage f N).toSubgroup N.toSubgroup f.toMonoidHom le_rfl)).comp
      (proj p (preimage f N))).codRestrict (compatibleSystems p H') fun a N N' h => by
    simp only [AlgHom.pi_apply, AlgHom.comp_apply]
    rw [← mapDomain_proj (N := preimage f N) (N' := preimage f N') (Subgroup.comap_mono h)]
    generalize proj p (preimage f N) a = b
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ← MonoidAlgebra.mapDomainAlgHom_comp,
      ← MonoidAlgebra.mapDomainAlgHom_comp]
    congr 2
    ext
    rfl

def eval {R : Type*} [Ring R] [Algebra ℤ_[p] R] (χ : H →* R) (hχ : IsOpen (χ.ker : Set H)) :
    Iwasawa p H →ₐ[ℤ_[p]] R :=
  (MonoidAlgebra.lift ℤ_[p] R (H ⧸ χ.ker) (QuotientGroup.lift χ.ker χ le_rfl)).comp
    (proj p ⟨⟨χ.ker, hχ⟩, χ.normal_ker⟩)

variable (H)

def augmentation : Iwasawa p H →ₐ[ℤ_[p]] ℤ_[p] := eval p 1 (by simp)

def augmentationIdeal : Ideal (Iwasawa p H) := RingHom.ker (augmentation p H)

end Iwasawa

end Iwasawa

section Crowell

variable {T T₀ : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T₀] [TopologicalSpace T₀]

def IsBasis {ι : Type} [DecidableEq ι] (x : ι → T) : Prop :=
  ∃ e : T ≃ₜ* Multiplicative (ι → ℤ_[p]), ∀ i, e (x i) = .ofAdd (Pi.single i 1)

variable (T) in
class IsFree : Prop where
  exists_basis : ∃ (d : ℕ) (x : Fin d → T), IsBasis p x

variable (T) in
structure Crowell where
  rank : ℕ
  four_le : 4 ≤ rank
  basis : Fin rank → T
  isBasis : IsBasis p basis
  relation : Fin rank → Iwasawa p T
  sum_relation : ∑ i, relation i * (Iwasawa.of p (basis i) - 1) = 0
  span_relation : Ideal.span (Set.range relation) = Iwasawa.augmentationIdeal p T

variable {p}

def IsPowerMap (m : ℤ_[p]) (f : T →ₜ* T) : Prop :=
  ∀ (φ : T →ₜ* Multiplicative ℤ_[p]) (x : T), (φ (f x)).toAdd = m * (φ x).toAdd

def HasTrace {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : Module.End R M) (t : R) :
    Prop :=
  LinearMap.trace (FractionRing R) _ (f.baseChange (FractionRing R)) = algebraMap R _ t

def IsPseudocharacter {C R : Type} [Group C] [CommRing R] (n : ℕ) (τ : C → R) : Prop :=
  ∃ (Ω : Type) (_ : Field Ω) (i : R →+* Ω) (r : C →* Matrix (Fin n) (Fin n) Ω),
    Function.Injective i ∧ ∀ c, (r c).trace = i (τ c)

namespace Crowell

variable (K : Crowell p T)

def cycles : Submodule (Iwasawa p T) (Fin K.rank → Iwasawa p T) :=
  LinearMap.ker (Fintype.linearCombination (Iwasawa p T) fun i => Iwasawa.of p (K.basis i) - 1)

def boundaries : Submodule (Iwasawa p T) K.cycles :=
  Submodule.span _ {⟨K.relation, K.sum_relation⟩}

def module : Type := K.cycles ⧸ K.boundaries

instance instAddCommGroupModule : AddCommGroup K.module := inferInstanceAs (AddCommGroup (K.cycles ⧸ K.boundaries))

instance instModuleIwasawaModule : Module (Iwasawa p T) K.module :=
  inferInstanceAs (Module (Iwasawa p T) (K.cycles ⧸ K.boundaries))

instance instModulePadicIntModule : Module ℤ_[p] K.module := inferInstanceAs (Module ℤ_[p] (K.cycles ⧸ K.boundaries))

instance instIsScalarTowerPadicIntIwasawaModule : IsScalarTower ℤ_[p] (Iwasawa p T) K.module :=
  inferInstanceAs (IsScalarTower ℤ_[p] (Iwasawa p T) (K.cycles ⧸ K.boundaries))

instance instTopologicalSpaceModule : TopologicalSpace K.module := inferInstanceAs (TopologicalSpace (K.cycles ⧸ K.boundaries))

def mkQ : K.cycles →ₗ[Iwasawa p T] K.module := K.boundaries.mkQ

def IsGood (S : Set (Module.End (Iwasawa p T) K.module)) : Prop :=
  ∀ q : Ideal (Iwasawa p T), q.IsPrime → (p : Iwasawa p T) ∈ q → q.height ≤ 4 →
    ∀ (j : ℕ) (f : Module.End (Iwasawa p T) K.module), ∃ s ∉ q,
      ∃ f' : Module.End (Iwasawa p T) K.module, s ^ p ^ j • f + p • f' ∈
        AddSubgroup.closure {x | ∃ a : Iwasawa p T, ∃ y ∈ S, x = a ^ p ^ j • y}

structure Transition (K₀ : Crowell p T₀) (j : T →ₜ* T₀) where
  hom : K.module →ₗ[ℤ_[p]] K₀.module
  semilinear : ∀ (a : Iwasawa p T) v, hom (a • v) = Iwasawa.map p j a • hom v
  finite : Module.Finite ℤ_[p] (K₀.module ⧸ LinearMap.range hom)

structure Action {H : Type} [Group H] [TopologicalSpace H] (α : H → T →ₜ* T) where
  rep : Representation ℤ_[p] H K.module
  semilinear : ∀ h (a : Iwasawa p T) v, rep h (a • v) = Iwasawa.map p (α h) a • rep h v
  continuous : ∀ v, Continuous fun h => rep h v

def HasFibreTrace (f : K.module → K.module) (χ : T →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set T))
    (t : PadicAlgCl p) : Prop :=
  ∃ (q : K.module →+ Fin (K.rank - 2) → PadicAlgCl p)
    (B : Matrix (Fin (K.rank - 2)) (Fin (K.rank - 2)) (PadicAlgCl p)),
    (∀ (a : Iwasawa p T) v, q (a • v) = Iwasawa.eval p χ hχ a • q v) ∧
      Submodule.span (PadicAlgCl p) (Set.range q) = ⊤ ∧ (∀ v, q (f v) = B *ᵥ q v) ∧ B.trace = t

end Crowell

variable (p) in
structure CyclicCover (r : ℕ) (j : T →ₜ* T₀) (σ : T →ₜ* T) where
  up : Fin 2 ⊕ Fin r × ZMod p → T
  down : Fin 2 ⊕ Fin r → T₀
  isBasis_up : IsBasis p up
  isBasis_down : IsBasis p down
  deck_inl : ∀ i, σ (up (.inl i)) = up (.inl i)
  deck_inr : ∀ l i, σ (up (.inr (l, i))) = up (.inr (l, i + 1))
  map_zero : j (up (.inl 0)) = down (.inl 0) ^ p
  map_one : j (up (.inl 1)) = down (.inl 1)
  map_inr : ∀ l i, j (up (.inr (l, i))) = down (.inr l)

end Crowell

section Layers

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

variable (E) in
def large : Filter E :=
  ⨅ (n : ℕ) (r : E →ₜ* Matrix (Fin n) (Fin n) ℤ_[p]) (j : ℕ),
    Filter.principal (derived r.toMonoidHom.ker j : Set E)

def Layer (U : Subgroup E) : Type := TopologicalAbelianization U

namespace Layer

variable (U : Subgroup E)

instance instCommGroup : CommGroup (Layer U) := inferInstanceAs (CommGroup (TopologicalAbelianization U))

instance instTopologicalSpace : TopologicalSpace (Layer U) :=
  inferInstanceAs (TopologicalSpace (TopologicalAbelianization U))

instance instIsTopologicalGroup : IsTopologicalGroup (Layer U) :=
  inferInstanceAs (IsTopologicalGroup (TopologicalAbelianization U))

def mk : U →ₜ* Layer U := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩

variable {U} {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {U' : Subgroup E'}

def map (f : U →ₜ* U') : Layer U →ₜ* Layer U' where
  toMonoidHom := QuotientGroup.map (commutator U).topologicalClosure
    (commutator U').topologicalClosure f.toMonoidHom <|
      Subgroup.topologicalClosure_minimal _
        (fun x hx => (QuotientGroup.eq_one_iff (f x)).1
          (Abelianization.commutator_subset_ker ((mk U').comp f).toMonoidHom hx))
        ((Subgroup.isClosed_topologicalClosure _).preimage f.continuous)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ((mk U').comp f).continuous

@[simp]
theorem map_mk (f : U →ₜ* U') (x : U) : map f (mk U x) = mk U' (f x) := rfl

def inclusion {U₀ : Subgroup E} (h : U ≤ U₀) : Layer U →ₜ* Layer U₀ :=
  map ⟨Subgroup.inclusion h, continuous_inclusion h⟩

def conjugate {U₀ : Subgroup E} (e : E) (h : ∀ x ∈ U, e * x * e⁻¹ ∈ U₀) : Layer U →ₜ* Layer U₀ :=
  map ⟨.mk' (fun x => ⟨e * x * e⁻¹, h x x.2⟩) fun _ _ => Subtype.ext (by simp),
    Continuous.subtype_mk (by fun_prop : Continuous fun x : U => e * x * e⁻¹) _⟩

variable (U) in
def act (e : Subgroup.normalizer (U : Set E)) : Layer U →ₜ* Layer U :=
  conjugate e fun x => (e.2 x).1

end Layer

variable {p}

def Family.Interpolates (V : Family p E) (U : Subgroup E) (e : E) (a : Iwasawa p (Layer U)) : Prop :=
  ∀ (χ : Layer U →* PadicAlgCl p) (hχ : IsOpen (χ.ker : Set (Layer U))), χ ≠ 1 →
    e ∈ characterStabilizer (χ.comp (Layer.mk U).toMonoidHom) →
      Iwasawa.eval p χ hχ a = V.member (χ.comp (Layer.mk U).toMonoidHom) e

def Family.interpolant (V : Family p E) (U : Subgroup E) (e : E) : Iwasawa p (Layer U) :=
  Classical.epsilon (V.Interpolates U e)

structure Realization {T : Type} [CommGroup T] [TopologicalSpace T] (τ : E → Iwasawa p T) where
  complex : Crowell p T
  domain : Subgroup E
  normal : domain.Normal
  isClosed : IsClosed (domain : Set E)
  mem_large : (domain : Set E) ∈ large p E
  rep : domain →* Module.End (Iwasawa p T) complex.module
  continuous : ∀ v, Continuous fun n => rep n v
  hasTrace : ∀ n, HasTrace (rep n) (τ n)
  good : ∀ s ∈ large p E, complex.IsGood (rep '' (Subtype.val ⁻¹' s))

end Layers

variable {p} {g k : ℕ} {G : ProfiniteGrp.{0}}

structure Standing (ρ : FullRepresentation p g G) (X : Level p g k G) : Prop where
  genus : 2 ≤ g
  prime : 4 * g - 1 ≤ p
  depth : 1 ≤ k
  liesOver : X.LiesOver ρ

variable {X : Level p g k G}

theorem Standing.odd {ρ : FullRepresentation p g G} (h : Standing ρ X) : Odd p :=
  (Fact.out : p.Prime).odd_of_ne_two (by have := h.genus; have := h.prime; omega)

abbrev Cover.normalizer (U : Cover X) : Subgroup X.group := .normalizer (U.subgroup : Set X.group)

variable (X) in
structure System where
  complex (U : Cover X) : Crowell p (Layer U.subgroup)
  action (U : Cover X) : (complex U).Action (Layer.act U.subgroup)
  inner : ∀ (U : Cover X) (x : U.subgroup) v, (action U).rep ⟨x, Subgroup.le_normalizer x.2⟩ v =
    Iwasawa.of p (Layer.mk U.subgroup x) • v
  transition : ∀ (U U₀ : Cover X) (h : U.subgroup ≤ U₀.subgroup),
    ∃ f : (complex U).Transition (complex U₀) (Layer.inclusion h),
      ∀ (e : X.group) (he : e ∈ U.normalizer) (he₀ : e ∈ U₀.normalizer) v,
        f.hom ((action U).rep ⟨e, he⟩ v) = (action U₀).rep ⟨e, he₀⟩ (f.hom v)

def System.HasTraces (S : System X) (τ : ∀ U : Subgroup X.group, X.group → Iwasawa p (Layer U)) :
    Prop :=
  ∀ U : Cover X, ∀ᶠ n in large p X.group,
    ∃ (hn : n ∈ U.normalizer) (f : Module.End (Iwasawa p (Layer U.subgroup)) (S.complex U).module),
      (∀ v, f v = (S.action U).rep ⟨n, hn⟩ v) ∧ HasTrace f (τ U.subgroup n)

def System.SimilarAt (S S' : System X) (U : Cover X) : Prop :=
  ∃ (f : (S.complex U).module ≃ₗ[Iwasawa p (Layer U.subgroup)] (S'.complex U).module)
    (ψ : U.normalizer →ₜ* ℤ_[p]), ∀ e v, f ((S.action U).rep e v) = ψ e • (S'.action U).rep e (f v)

def System.IsAlexander (S : System X) (L : Lift X) : Prop :=
  ∀ U : Cover X,
    ∃ q : derived (U.subgroup.comap L.down.hom.toMonoidHom) 1 →ₜ* Multiplicative (S.complex U).module,
      Function.Surjective q ∧
      (∀ x, q x = 1 ↔ x.1 ∈ derived (U.subgroup.comap L.down.hom.toMonoidHom) 2) ∧
      ∀ (y : L.level.group) (hy : L.down.hom y ∈ U.normalizer) x x', x'.1 = y * x.1 * y⁻¹ →
        (q x').toAdd = (S.action U).rep ⟨_, hy⟩ (q x).toAdd

variable (X) in
def IsAdamsImage (m : ℤ_[p]) (τ τ' : ∀ U : Subgroup X.group, X.group → Iwasawa p (Layer U)) : Prop :=
  ∀ U : Cover X, ∃ f : Layer U.subgroup →ₜ* Layer U.subgroup, IsPowerMap m f ∧
    ∀ᶠ n in large p X.group, τ U.subgroup n = Iwasawa.map p f (τ' U.subgroup n)

end MainClauses.AnabelianReciprocity.Tower
