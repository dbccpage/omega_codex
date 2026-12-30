import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalGlobalTorsion.Statements
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.ParahoricOrders
import Gln.Functoriality.SmallRank.PadicGroups.FintzenShin.DegreeOneReduction
section
open NumberField MvPolynomial Matrix
open scoped Classical
open UnitaryLift (cP)
open AdelicSymplecticBasics (Pl)
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
def Level.chi {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) (g : 𝒢) : S := if h : g ∈ L.K then (L.χ ⟨g, h⟩ : S) else 1
def Level.hk {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H] (L : Level S 𝒢) (j : H →* 𝒢) (J : Subgroup H) (δ : H) :
    MonoidAlgebra S 𝒢 := ∑ᶠ x : J ⧸ TameTaylorWilesSystems.cap J J δ, MonoidAlgebra.single (j ((x.out : J) * δ)) (L.chi (j (x.out : J)⁻¹.val))
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
structure Shape (F : Type) [Field F] [NumberField F] [IsCMField F] where
  Y : Finset (Pl F)
  Z : Finset (Pl F)
  J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 4)
  ϖ : ∀ w : Pl F, (Fv w)ˣ
  I : Set (Pl F × ℕ)
  j : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 →* UUa F
structure Shape.Ok (D : Shape F) : Prop where
  cj : (∀ w ∈ D.Y, cP (E := F) w ∈ D.Y ∧ cP (E := F) w ≠ w ∧ w ∉ D.Z) ∧ ∀ w ∈ D.Z, cP (E := F) w ∈ D.Z ∧ cP (E := F) w ≠ w
  iw : ∀ w ∈ D.Y, D.J w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 4
  mx : ∀ w ∉ D.Y ∪ D.Z, D.J w = TameTaylorWilesSystems.Kx w 4
  op : ∀ w, IsOpen (D.J w : Set (TameTaylorWilesSystems.Gv w 4)) ∧ D.J w ≤ TameTaylorWilesSystems.Kx w 4
  unif : ∀ w, TameTaylorWilesSystems.Unif (D.ϖ w)
  idx : ∀ x ∈ D.I, x.1 ∉ D.Z ∧ cP (E := F) x.1 ≠ x.1 ∧ 1 ≤ x.2 ∧ x.2 ≤ 4
  loc : ∀ w, cP (E := F) w ≠ w → IsUnitaryLocalEmbedding w (D.j w)
structure UnitaryHeckeSystem (D : Shape F) (S : Type) [CommRing S] (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → S) : Type where
  L : Level S (UUa F)
  hK : L.K = unitaryProductLevel₃ D.J
  hχ : ∀ k : L.K, (L.χ k : S) = ∏ w ∈ D.Y ∪ D.Z, κ w (unitaryComponent w k.1)
  a : L.Act (MvPolynomial D.I S)
  hop : ∀ x : D.I, a.op (X x) - L.hk (D.j x.1.1) (D.J x.1.1) (TameTaylorWilesSystems.diagonalPowerOnSet (D.ϖ x.1.1) (TameTaylorWilesSystems.firstS 4 x.1.2)) ∈ L.ideal
def UnitaryHeckeSystem.Eig {D : Shape F} {S : Type} [CommRing S] {κ} (Y : UnitaryHeckeSystem D S κ) (u : D.I → S) (n : ℕ) : Prop :=
  ∃ x : coh Y.a S (unitaryRationalToAdelic F) n, x ≠ 0 ∧ ∀ i : D.I, (X i : MvPolynomial D.I S) • x = (C (u i) : MvPolynomial D.I S) • x
def IsTameDiagonalCharacter (D : Shape F) {S : Type} [CommRing S] (κ : ∀ w : Pl F, TameTaylorWilesSystems.Gv w 4 → S) (e : ∀ w : Pl F, Fin 2 → Fv w → S) : Prop :=
  ∀ w ∈ D.Y, (∀ i, TameTaylorWilesSystems.IsTameChar w (e w i)) ∧ ∀ g, κ w g = e w 0 (g.val 0 0) * e w 1 (g.val 1 1)
def fsPos : Fin 4 → ℤ := ![0, 2, 1, 3]
def InP (w : Pl F) (r : ℤ) (x : Matrix (Fin 4) (Fin 4) (Fv w)) : Prop :=
  ∀ a b, ∀ n : ℤ, 4 * (n - 1) < r + fsPos a - fsPos b → Valued.v (x a b) ≤ WithZero.exp (-n)
structure FSPair (w : Pl F) (n : ℕ) (J : Subgroup (TameTaylorWilesSystems.Gv w 4)) (lam : J →* Multiplicative (ZMod n)) : Prop where
  op : IsOpen (J : Set (TameTaylorWilesSystems.Gv w 4)) ∧ J ≤ TameTaylorWilesSystems.Kx w 4 ∧ IsOpen (lam.ker.map J.subtype : Set (TameTaylorWilesSystems.Gv w 4))
  cusp : ∀ y : Multiplicative (ZMod n) →* ℂˣ, y ≠ 1 → ∀ (g : TameTaylorWilesSystems.Gv w 4) (c : ℕ), 0 < c → c < 4 →
    ∃ u : J, (∀ a b : Fin 4, ¬ (a.val < c ∧ c ≤ b.val) → (g⁻¹ * u * g).val a b = (1 : Matrix (Fin 4) (Fin 4) (Fv w)) a b) ∧
      y (lam u) ≠ 1
def seqAt {D : Shape F} {A : Type} [CommRing A] (u : D.I → A) (w : Pl F) (i : ℕ) : A :=
  if h : (w, i) ∈ D.I then u ⟨(w, i), h⟩ else 1
abbrev GeometricSumRing (S : Type) [CommRing S] (n : ℕ) : Type := AdjoinRoot (∑ i ∈ Finset.range n, Polynomial.X ^ i : Polynomial S)
def GeometricSumRing.red {S Λ : Type} [CommRing S] [CommRing Λ] [Algebra S Λ] {n : ℕ} (h : (n : Λ) = 0) : GeometricSumRing S n →+* Λ :=
  AdjoinRoot.lift (algebraMap S Λ) 1 (by simpa [Polynomial.eval₂_finsetSum] using h)
def polyOp {S I R : Type} [CommRing S] [Ring R] [Algebra S R] (o : I → R) (f : MvPolynomial I S) : R :=
  ∑ e ∈ f.support, coeff e f • (e.support.toList.map fun i => o i ^ e i).prod
def ActMk : Prop := ∀ (S 𝒢 I : Type) [CommRing S] [Group 𝒢] (L : Level S 𝒢),
  (∀ o : I → MonoidAlgebra S 𝒢, (∀ i, o i ∈ L.hecke) → (∀ i j, o i * o j - o j * o i ∈ L.ideal) →
    ∃ a : L.Act (MvPolynomial I S), a.op = polyOp o ∧ ∀ i, a.op (X i) = o i) ∧
  (∀ a b : L.Act (MvPolynomial I S), (∀ i, a.op (X i) - b.op (X i) ∈ L.ideal) → ∀ t, a.op t - b.op t ∈ L.ideal) ∧
  (∀ (o : I → MonoidAlgebra S 𝒢) (H : Subgroup 𝒢), (∀ i, ∀ h ∈ (o i).coeff.support, h ∈ H) →
    ∀ t : MvPolynomial I S, ∀ h ∈ (polyOp o t).coeff.support, h ∈ H) ∧
  (∀ (𝒢' : Type) [Group 𝒢'] (p : 𝒢 →* 𝒢') (o : I → MonoidAlgebra S 𝒢) (t : MvPolynomial I S),
    MonoidAlgebra.mapDomain p (polyOp o t) = polyOp (fun i => MonoidAlgebra.mapDomain p (o i)) t) ∧
  ∀ (T Γ : Type) [CommRing T] [Algebra S T] [Group Γ] (a b : L.Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module S N]
    (n : ℕ), (∀ t, a.op t - b.op t ∈ L.ideal) → Nonempty (coh a N ι n ≃ₗ[T] coh b N ι n)
def LocGlob : Prop := ∀ (S H 𝒢 : Type) [CommRing S] [Group H] [Group 𝒢] (L : Level S 𝒢) (j : H →* 𝒢),
  (∀ x ∈ L.K, ∃ k, j k ∈ L.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h)) →
  (∀ t ∈ (L.res j).ideal, MonoidAlgebra.mapDomain j t ∈ L.ideal) ∧
  (∀ t ∈ (L.res j).hecke, MonoidAlgebra.mapDomain j t ∈ L.hecke) ∧
  ∀ δ, L.hk j (L.res j).K δ = MonoidAlgebra.mapDomain j ((L.res j).hk (MonoidHom.id H) (L.res j).K δ)
def Induces {T T' Γ Γ' : Type} [CommRing T] [CommRing T'] [Group Γ] [Group Γ'] (π : Γ →* Γ') (M' : Rep T' Γ') (M : Rep T Γ)
    (b : M'.V →+ M.V) (n : ℕ) (β : groupCohomology M' n →+ groupCohomology M n) : Prop :=
  ∀ z : groupCohomology.cocycles M' n, ∃ z' : groupCohomology.cocycles M n,
    (∀ γ, (groupCohomology.iCocycles M n z' : (Fin n → Γ) → M.V) γ =
      b ((groupCohomology.iCocycles M' n z : (Fin n → Γ') → M'.V) fun i => π (γ i))) ∧
    β (groupCohomology.π _ _ z) = groupCohomology.π _ _ z'
def SemiMap : Prop := ∀ (T T' Γ Γ' : Type) [CommRing T] [CommRing T'] [Group Γ] [Group Γ'] (π : Γ →* Γ') (M' : Rep T' Γ')
  (M : Rep T Γ) (b : M'.V →+ M.V) (n : ℕ), (∀ γ x, b (M'.ρ (π γ) x) = M.ρ γ (b x)) → ∃ β, Induces π M' M b n β ∧
    (∀ (t : T) (t' : T'), (∀ x, b (t' • x) = t • b x) → ∀ x, β (t' • x) = t • β x) ∧
    ((∀ z, IsCoc M' n z → IsCob M n (fun γ => b (z fun i => π (γ i))) → IsCob M' n z) ↔ Function.Injective β)
end ArithmeticGroupCohomology
end
end
section
open MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PolynomialOperatorMap₂
section poly
variable {S I : Type} [CommRing S]
theorem polyOp_map {R R' : Type} [Ring R] [Ring R'] [Algebra S R] [Algebra S R'] (φ : R →ₐ[S] R') (o : I → R)
    (t : MvPolynomial I S) : φ (polyOp o t) = polyOp (fun i => φ (o i)) t := by
  unfold polyOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun i _ => ?_
  simp
theorem polyOp_mem {R : Type} [Ring R] [Algebra S R] (B : Subalgebra S R) (o : I → R) (h : ∀ i, o i ∈ B)
    (t : MvPolynomial I S) : polyOp o t ∈ B := by
  refine sum_mem fun e _ => B.smul_mem (list_prod_mem fun x hx => ?_) _
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact pow_mem (h i) _
theorem polyOp_comm {C : Type} [CommRing C] [Algebra S C] (o : I → C) (t : MvPolynomial I S) :
    polyOp o t = aeval o t := by
  rw [aeval_def, eval₂_eq]
  unfold polyOp
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.prod_map_toList, Algebra.smul_def]
theorem polyOp_X {R : Type} [Ring R] [Algebra S R] (o : I → R) (i : I) : polyOp o (X i : MvPolynomial I S) = o i := by
  classical
  rcases subsingleton_or_nontrivial S with h | h
  · have : Subsingleton R := Module.subsingleton S R
    exact Subsingleton.elim _ _
  · simp [polyOp, support_X, coeff_X]
theorem exists_algHom {R : Type} [Ring R] [Algebra S R] (g : I → R) (hc : ∀ i j, g i * g j = g j * g i) :
    ∃ Φ : MvPolynomial I S →ₐ[S] R, ∀ t, Φ t = polyOp g t := by
  have hs : ∀ a ∈ Set.range g, ∀ b ∈ Set.range g, a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hc i j
  let _ : CommRing (Algebra.adjoin S (Set.range g)) := Algebra.adjoinCommRingOfComm S (fun a ha b hb _ => hs a ha b hb)
  let g' : I → Algebra.adjoin S (Set.range g) := fun i => ⟨g i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  refine ⟨(Algebra.adjoin S (Set.range g)).val.comp (aeval g'), fun t => ?_⟩
  rw [AlgHom.comp_apply, ← polyOp_comm, polyOp_map]
  rfl
end poly
section quot
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢)
def heckeCon : RingCon L.hecke where
  r a b := a.1 - b.1 ∈ L.ideal
  iseqv := ⟨fun a => by simp, fun {a b} h => by simpa using L.ideal.neg_mem h,
    fun {a b c} h k => by simpa using add_mem h k⟩
  mul' {a b c d} h k := by
    have e : (a * c).1 - (b * d).1 = a.1 * (c.1 - d.1) + (a.1 - b.1) * d.1 := by
      show a.1 * c.1 - b.1 * d.1 = _
      noncomm_ring
    rw [e]
    exact add_mem (L.ideal.mul_mem_left _ k) (d.2 _ h)
  add' {a b c d} h k := by
    have e : (a + c).1 - (b + d).1 = (a.1 - b.1) + (c.1 - d.1) := by
      show a.1 + c.1 - (b.1 + d.1) = _
      abel
    rw [e]
    exact add_mem h k
def heckeQuotientMap : L.hecke →ₐ[S] (heckeCon L).Quotient := (heckeCon L).mkₐ (α := S)
theorem heckeQuotientMap_eq_iff {a b : L.hecke} : heckeQuotientMap L a = heckeQuotientMap L b ↔ a.1 - b.1 ∈ L.ideal := (heckeCon L).eq
variable {L}
def actToQ {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) : T →ₐ[S] (heckeCon L).Quotient where
  toFun t := heckeQuotientMap L ⟨a.op t, a.mem t⟩
  map_mul' s t := by rw [← map_mul]; exact (heckeQuotientMap_eq_iff L).2 (a.mul s t)
  map_add' s t := by rw [← map_add]; exact (heckeQuotientMap_eq_iff L).2 (a.add s t)
  map_one' := by
    rw [← map_one (heckeQuotientMap L)]
    exact (heckeQuotientMap_eq_iff L).2 (by have := a.alg 1; rwa [map_one, map_one] at this)
  map_zero' := by
    rw [← map_zero (heckeQuotientMap L)]
    exact (heckeQuotientMap_eq_iff L).2 (by simpa using a.alg 0)
  commutes' s := by rw [← AlgHom.commutes (heckeQuotientMap L)]; exact (heckeQuotientMap_eq_iff L).2 (a.alg s)
theorem toQ_apply {T : Type} [CommRing T] [Algebra S T] (a : L.Act T) (t : T) : actToQ a t = heckeQuotientMap L ⟨a.op t, a.mem t⟩ := rfl
variable {I : Type}
theorem act_of {T : Type} [CommRing T] [Algebra S T] (op : T → MonoidAlgebra S 𝒢) (mem : ∀ t, op t ∈ L.hecke)
    (Φ : T →ₐ[S] (heckeCon L).Quotient) (key : ∀ t, heckeQuotientMap L ⟨op t, mem t⟩ = Φ t) : ∃ a : L.Act T, a.op = op := by
  refine ⟨⟨op, mem, fun s t => ?_, fun s t => ?_, fun s => ?_⟩, rfl⟩
  · have e : heckeQuotientMap L ⟨op (s + t), mem (s + t)⟩ = heckeQuotientMap L (⟨op s, mem s⟩ + ⟨op t, mem t⟩) := by
      rw [map_add, key, key, key, map_add]
    exact (heckeQuotientMap_eq_iff L).1 e
  · have e : heckeQuotientMap L ⟨op (s * t), mem (s * t)⟩ = heckeQuotientMap L (⟨op s, mem s⟩ * ⟨op t, mem t⟩) := by
      rw [map_mul, key, key, key, map_mul]
    exact (heckeQuotientMap_eq_iff L).1 e
  · have e : heckeQuotientMap L ⟨op (algebraMap S _ s), mem _⟩ = heckeQuotientMap L (algebraMap S L.hecke s) := by
      rw [key, AlgHom.commutes, AlgHom.commutes]
    exact (heckeQuotientMap_eq_iff L).1 e
theorem act_mk (o : I → MonoidAlgebra S 𝒢) (hm : ∀ i, o i ∈ L.hecke) (hc : ∀ i j, o i * o j - o j * o i ∈ L.ideal) :
    ∃ a : L.Act (MvPolynomial I S), a.op = polyOp o ∧ ∀ i, a.op (X i) = o i := by
  let p : I → L.hecke := fun i => ⟨o i, hm i⟩
  obtain ⟨Φ, hΦ⟩ := exists_algHom (S := S) (fun i => heckeQuotientMap L (p i)) (fun i j => by
    rw [← map_mul, ← map_mul]
    exact (heckeQuotientMap_eq_iff L).2 (hc i j))
  have hv : ∀ t : MvPolynomial I S, (polyOp p t).1 = polyOp o t := fun t => polyOp_map L.hecke.val p t
  have mem : ∀ t : MvPolynomial I S, polyOp o t ∈ L.hecke := fun t => polyOp_mem _ _ hm t
  have key : ∀ t : MvPolynomial I S, heckeQuotientMap L ⟨polyOp o t, mem t⟩ = Φ t := fun t => by
    rw [hΦ, ← polyOp_map]
    congr 1
    exact Subtype.ext (hv t).symm
  obtain ⟨a, ha⟩ := act_of (polyOp o) mem Φ key
  exact ⟨a, ha, fun i => by rw [ha]; exact polyOp_X o i⟩
theorem act_unique (a b : L.Act (MvPolynomial I S)) (h : ∀ i, a.op (X i) - b.op (X i) ∈ L.ideal) (t : MvPolynomial I S) :
    a.op t - b.op t ∈ L.ideal := by
  have e : actToQ a = actToQ b := MvPolynomial.algHom_ext fun i => (heckeQuotientMap_eq_iff L).2 (h i)
  exact (heckeQuotientMap_eq_iff L).1 (congr($e t))
end quot
section supp
variable {S 𝒢 I : Type} [CommRing S] [Group 𝒢]
theorem mem_range_iff (H : Subgroup 𝒢) (x : MonoidAlgebra S 𝒢) :
    x ∈ (MonoidAlgebra.mapDomainAlgHom S S H.subtype).range ↔ ∀ h ∈ x.coeff.support, h ∈ H := by
  classical
  constructor
  · rintro ⟨y, rfl⟩ h hh
    have := Finsupp.mapDomain_support hh
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 this
    exact u.2
  · intro hx
    rw [← MonoidAlgebra.sum_coeff_single x]
    refine sum_mem fun h hh => ⟨MonoidAlgebra.single ⟨h, hx h hh⟩ (x.coeff h), ?_⟩
    simp
theorem polyOp_supp (o : I → MonoidAlgebra S 𝒢) (H : Subgroup 𝒢) (h : ∀ i, ∀ x ∈ (o i).coeff.support, x ∈ H)
    (t : MvPolynomial I S) : ∀ x ∈ (polyOp o t).coeff.support, x ∈ H :=
  (mem_range_iff H _).1 (polyOp_mem _ o (fun i => (mem_range_iff H _).2 (h i)) t)
theorem polyOp_dom {𝒢' : Type} [Group 𝒢'] (p : 𝒢 →* 𝒢') (o : I → MonoidAlgebra S 𝒢) (t : MvPolynomial I S) :
    MonoidAlgebra.mapDomain p (polyOp o t) = polyOp (fun i => MonoidAlgebra.mapDomain p (o i)) t :=
  polyOp_map (MonoidAlgebra.mapDomainAlgHom S S p) o t
end supp
section coh
variable {S 𝒢 T Γ : Type} [CommRing S] [Group 𝒢] [CommRing T] [Algebra S T] [Group Γ] {L : Level S 𝒢}
theorem coh_iso (a b : L.Act T) (ι : Γ →* 𝒢) (N : Type) [AddCommGroup N] [Module S N] (n : ℕ)
    (h : ∀ t, a.op t - b.op t ∈ L.ideal) : Nonempty (coh a N ι n ≃ₗ[T] coh b N ι n) := by
  let e : Fn a N ≃ₗ[T] Fn b N :=
    { toFun := fun f => f
      invFun := fun f => f
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun t f => Fn.ext (a := b) (N := N) fun g => congrFun (Level.Act.congr N (h t) f.2) g }
  let E : (Fn.rho a N ι).Equiv (Fn.rho b N ι) := { e with isIntertwining' := fun g => LinearMap.ext fun f => rfl }
  exact ⟨((groupCohomology.functor T Γ n).mapIso (Rep.mkIso E)).toLinearEquiv⟩
end coh
end PolynomialOperatorMap₂
end ArithmeticGroupCohomology
end
end
section
open MonoidAlgebra
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PolynomialOperatorMap₂
theorem ring_id {R : Type} [Ring R] (a d uc uh τ : R) (h1 : τ * a = a * τ) (h2 : uh * a = a * uh)
    (h3 : uh * τ * uc = uc * uh * τ) : (a * d - uc * uh) * τ = a * ((d - uh) * τ) + uh * τ * (a - uc) := by
  have h4 : uh * τ * a = a * (uh * τ) := by rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]
  rw [mul_sub (uh * τ), h4, h3, sub_mul, sub_mul, mul_sub, mul_assoc a d τ]
  abel
section loc
variable {S H 𝒢 : Type} [CommRing S] [Group H] [Group 𝒢] (L : Level S 𝒢) (j : H →* 𝒢)
theorem gen_mem (k : L.K) : single k.1 (1 : S) - single 1 (L.χ k).val ∈ L.ideal := Ideal.subset_span ⟨k, rfl⟩
theorem ideal_map {t : MonoidAlgebra S H} (ht : t ∈ (L.res j).ideal) : mapDomain j t ∈ L.ideal := by
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have e : mapDomain j (single k.1 (1 : S) - single 1 ((L.res j).χ k).val) =
        single (j k.1) (1 : S) - single 1 (L.χ ⟨j k.1, k.2⟩).val := by
      refine (map_sub (mapDomainAlgHom S S j) _ _).trans ?_
      simp only [mapDomainAlgHom_apply, mapDomain_single, map_one]
      rfl
    rw [e]
    exact gen_mem L ⟨j k.1, k.2⟩
  | zero =>
    rw [show mapDomain j (0 : MonoidAlgebra S H) = 0 from map_zero (mapDomainAlgHom S S j)]
    exact L.ideal.zero_mem
  | add x y _ _ hx hy => rw [mapDomain_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mapDomain_mul j]; exact L.ideal.mul_mem_left _ hx
theorem comm_map {c : 𝒢} (hc : ∀ h, Commute c (j h)) (t : MonoidAlgebra S H) :
    mapDomain j t * single c (1 : S) = single c (1 : S) * mapDomain j t := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => rw [show mapDomain j (0 : MonoidAlgebra S H) = 0 from map_zero (mapDomainAlgHom S S j)]; simp
  | add x y hx hy => rw [mapDomain_add, add_mul, mul_add, hx, hy]
  | single h s => simp [mapDomain_single, single_mul_single, (hc h).eq]
theorem hecke_map (hyp : ∀ x ∈ L.K, ∃ k, j k ∈ L.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h)) {t : MonoidAlgebra S H}
    (ht : t ∈ (L.res j).hecke) : mapDomain j t ∈ L.hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    obtain ⟨h, hh, hc⟩ := hyp k.1 k.2
    let kc : L.K := ⟨k.1 * (j h)⁻¹, mul_mem k.2 (inv_mem hh)⟩
    let kh : L.K := ⟨j h, hh⟩
    let kr : (L.res j).K := ⟨h, hh⟩
    have ek : k = kc * kh := Subtype.ext (by simp [kc, kh])
    have eU : ∀ s : S, single (1 : 𝒢) s = algebraMap S (MonoidAlgebra S 𝒢) s := fun s => rfl
    have e1 : single k.1 (1 : S) = single kc.1 (1 : S) * single kh.1 1 := by
      rw [single_mul_single, mul_one]
      exact congrArg (fun g => single (Subtype.val g) (1 : S)) ek
    have e2 : single (1 : 𝒢) (L.χ k).val =
        algebraMap S (MonoidAlgebra S 𝒢) (L.χ kc).val * algebraMap S (MonoidAlgebra S 𝒢) (L.χ kh).val := by
      rw [← map_mul, ← Units.val_mul, ← map_mul, ← ek]
      rfl
    have e3 : (single kh.1 (1 : S) - algebraMap S (MonoidAlgebra S 𝒢) (L.χ kh).val) * mapDomain j t =
        mapDomain j ((single h (1 : S) - single 1 ((L.res j).χ kr).val) * t) := by
      rw [mapDomain_mul j]
      congr 1
      refine Eq.trans ?_ (map_sub (mapDomainAlgHom S S j) _ _).symm
      simp only [mapDomainAlgHom_apply, mapDomain_single, map_one]
      rfl
    show (single k.1 (1 : S) - single 1 (L.χ k).val) * mapDomain j t ∈ L.ideal
    rw [e1, e2, ring_id _ _ _ _ _ (comm_map j hc t) (Algebra.commutes _ _) (by
      rw [mul_assoc, ← Algebra.commutes _ (mapDomain j t), ← mul_assoc, Algebra.commutes]), e3]
    refine add_mem (L.ideal.mul_mem_left _ (ideal_map L j (ht _ (Ideal.subset_span ⟨kr, rfl⟩)))) ?_
    exact L.ideal.mul_mem_left _ (by rw [← eU]; exact gen_mem L kc)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_eq_mul, mul_assoc]; exact L.ideal.mul_mem_left _ hx
theorem chi_res (y : (L.res j).K) : L.chi (j y.1) = (L.res j).chi y.1 := by
  have h1 : j y.1 ∈ L.K := y.2
  unfold Level.chi
  rw [dif_pos h1, dif_pos y.2]
  rfl
theorem hecke_eq_mapDomain_hecke_res (δ : H) : L.hk j (L.res j).K δ = mapDomain j ((L.res j).hk (MonoidHom.id H) (L.res j).K δ) := by
  unfold Level.hk
  let Jm : MonoidAlgebra S H →+ MonoidAlgebra S 𝒢 := (mapDomainAlgHom S S j).toLinearMap.toAddMonoidHom
  let F : (L.res j).K ⧸ TameTaylorWilesSystems.cap (L.res j).K (L.res j).K δ → MonoidAlgebra S H := fun x =>
    single ((MonoidHom.id H) ((x.out : (L.res j).K) * δ)) ((L.res j).chi ((MonoidHom.id H) (x.out : (L.res j).K)⁻¹.val))
  have term : ∀ x : (L.res j).K ⧸ TameTaylorWilesSystems.cap (L.res j).K (L.res j).K δ,
      single (j ((x.out : (L.res j).K) * δ)) (L.chi (j (x.out : (L.res j).K)⁻¹.val)) = Jm (F x) := fun x => by
    show _ = mapDomain j (F x)
    simp only [F, mapDomain_single, MonoidHom.id_apply]
    rw [chi_res L j]
  simp only [term]
  show _ = Jm (∑ᶠ x, F x)
  by_cases hf : (Function.support F).Finite
  · exact (Jm.map_finsum hf).symm
  · have hs : Function.support (fun x => Jm (F x)) = Function.support F := by
      ext x
      simp only [Function.mem_support, ne_eq, not_iff_not]
      show mapDomain j (F x) = 0 ↔ F x = 0
      simp [F, mapDomain_single]
    rw [finsum_of_infinite_support hf, map_zero, finsum_of_infinite_support (by rwa [hs])]
end loc
end PolynomialOperatorMap₂
end ArithmeticGroupCohomology
end
end
section
open groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace PolynomialOperatorMap₂
section semi
variable {T T' Γ Γ' : Type} [CommRing T] [CommRing T'] [Group Γ] [Group Γ'] (p : Γ →* Γ') (M' : Rep T' Γ')
  (M : Rep T Γ) (b : M'.V →+ M.V)
def pull {n : ℕ} (f : (Fin n → Γ') → M'.V) : (Fin n → Γ) → M.V := fun γ => b (f fun i => p (γ i))
variable {M' M b}
theorem neg_pow_smul {k : Type} {A : Type*} [CommRing k] [AddCommGroup A] [Module k A] (m : ℕ) (x : A) :
    ((-1 : k) ^ m) • x = ((-1 : ℤ) ^ m) • x := by
  rcases Nat.even_or_odd m with e | e <;> simp [e.neg_one_pow]
theorem contract_map {n : ℕ} (j : Fin (n + 1)) (γ : Fin (n + 1) → Γ) :
    (fun i => p (Fin.contractNth j (· * ·) γ i)) = Fin.contractNth j (· * ·) (fun i => p (γ i)) := by
  funext i
  unfold Fin.contractNth
  split_ifs <;> simp
theorem pull_d (hb : ∀ γ x, b (M'.ρ (p γ) x) = M.ρ γ (b x)) {n : ℕ} (f : (Fin n → Γ') → M'.V) :
    (inhomogeneousCochains.d M n).hom (pull p M' M b f) = pull p M' M b ((inhomogeneousCochains.d M' n).hom f) := by
  funext γ
  simp only [pull, inhomogeneousCochains.d_hom_apply, map_add, map_sum, hb, contract_map]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow_smul (k := T), neg_pow_smul (k := T'), map_zsmul]
theorem pull_zero {n : ℕ} : pull p M' M b (0 : (Fin n → Γ') → M'.V) = 0 := by
  funext γ
  exact map_zero b
theorem isCoc_pull (hb : ∀ γ x, b (M'.ρ (p γ) x) = M.ρ γ (b x)) {n : ℕ} {z : (Fin n → Γ') → M'.V} (hz : IsCoc M' n z) :
    IsCoc M n (pull p M' M b z) := by
  unfold IsCoc at hz ⊢
  rw [pull_d p hb, hz]
  exact pull_zero p
theorem pull_cob (hb : ∀ γ x, b (M'.ρ (p γ) x) = M.ρ γ (b x)) {n : ℕ} {z : (Fin n → Γ') → M'.V} (hz : IsCob M' n z) :
    IsCob M n (pull p M' M b z) := by
  cases n with
  | zero =>
    have e : z = 0 := hz
    rw [e]
    exact pull_zero p
  | succ n =>
    obtain ⟨g, rfl⟩ := hz
    exact ⟨pull p M' M b g, pull_d p hb g⟩
theorem i_inj {k G : Type} [CommRing k] [Group G] (A : Rep k G) (n : ℕ) : Function.Injective (iCocycles A n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance
variable (b) in
def cocyclePullback (hb : ∀ γ x, b (M'.ρ (p γ) x) = M.ρ γ (b x)) {n : ℕ} (z : cocycles M' n) : cocycles M n :=
  cocyclesMk (pull p M' M b (iCocycles M' n z)) (isCoc_pull p hb (CupProductInjectivity₂.d_cocycle M' n z))
theorem iCocycles_cocyclePullback (hb : ∀ γ x, b (M'.ρ (p γ) x) = M.ρ γ (b x)) {n : ℕ} (z : cocycles M' n) :
    iCocycles M n (cocyclePullback p b hb z) = pull p M' M b (iCocycles M' n z) :=
  iCocycles_mk (pull p M' M b (iCocycles M' n z)) (isCoc_pull p hb (CupProductInjectivity₂.d_cocycle M' n z))
def pullbackCocycleClass (hb : ∀ γ x, b (M'.ρ (p γ) x) = M.ρ γ (b x)) (n : ℕ) : cocycles M' n →+ groupCohomology M n where
  toFun z := π M n (cocyclePullback p b hb z)
  map_zero' := by
    have e : cocyclePullback p b hb (0 : cocycles M' n) = 0 := i_inj M n (by
      rw [iCocycles_cocyclePullback, map_zero, map_zero]
      exact pull_zero p)
    rw [e, map_zero]
  map_add' z w := by
    have e : cocyclePullback p b hb (z + w) = cocyclePullback p b hb z + cocyclePullback p b hb w := i_inj M n (by
      rw [map_add, iCocycles_cocyclePullback, iCocycles_cocyclePullback, iCocycles_cocyclePullback, map_add]
      funext γ
      exact map_add b _ _)
    rw [e, map_add]
theorem semi_map (hb : ∀ γ x, b (M'.ρ (p γ) x) = M.ρ γ (b x)) (n : ℕ) : ∃ β, Induces p M' M b n β ∧
    (∀ (t : T) (t' : T'), (∀ x, b (t' • x) = t • b x) → ∀ x, β (t' • x) = t • β x) ∧
    ((∀ z, IsCoc M' n z → IsCob M n (fun γ => b (z fun i => p (γ i))) → IsCob M' n z) ↔ Function.Injective β) := by
  let P : cocycles M' n →+ groupCohomology M' n := (π M' n).hom.toAddMonoidHom
  have hP : Function.Surjective P := CupProductInjectivity₂.pi_surj M' n
  have hk : P.ker ≤ (pullbackCocycleClass p hb n).ker := fun z hz => by
    have h1 : π M' n z = 0 := hz
    refine (CupProductInjectivity₂.pi_zero_iff M n _).2 ?_
    rw [iCocycles_cocyclePullback]
    exact pull_cob p hb ((CupProductInjectivity₂.pi_zero_iff M' n z).1 h1)
  let β := P.liftOfSurjective hP ⟨pullbackCocycleClass p hb n, hk⟩
  have hβ : ∀ z, β (π M' n z) = π M n (cocyclePullback p b hb z) := fun z =>
    AddMonoidHom.liftOfRightInverse_comp_apply P _ _ ⟨pullbackCocycleClass p hb n, hk⟩ z
  refine ⟨β, fun z => ⟨cocyclePullback p b hb z, fun γ => congrFun (iCocycles_cocyclePullback p hb z) γ, hβ z⟩, fun t t' h x => ?_, ?_, ?_⟩
  · obtain ⟨z, rfl⟩ := CupProductInjectivity₂.pi_surj M' n x
    have e : cocyclePullback p b hb (t' • z) = t • cocyclePullback p b hb z := i_inj M n (by
      rw [map_smul, iCocycles_cocyclePullback, iCocycles_cocyclePullback, map_smul]
      funext γ
      exact h _)
    rw [← map_smul, hβ, hβ, e, map_smul]
  · intro H
    refine (injective_iff_map_eq_zero β).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := CupProductInjectivity₂.pi_surj M' n x
    rw [hβ, CupProductInjectivity₂.pi_zero_iff, iCocycles_cocyclePullback] at hx
    exact (CupProductInjectivity₂.pi_zero_iff M' n z).2 (H _ (CupProductInjectivity₂.d_cocycle M' n z) hx)
  · intro H z hz hc
    have e := iCocycles_mk (A := M') z hz
    set y := cocyclesMk (A := M') z hz
    have h1 : β (π M' n y) = 0 := by
      rw [hβ, CupProductInjectivity₂.pi_zero_iff, iCocycles_cocyclePullback, e]
      exact hc
    have h2 : π M' n y = 0 := H (h1.trans (map_zero β).symm)
    have h3 := (CupProductInjectivity₂.pi_zero_iff M' n y).1 h2
    rwa [e] at h3
end semi
end PolynomialOperatorMap₂
end ArithmeticGroupCohomology
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
theorem actMk : ActMk := fun _ _ _ _ _ _ =>
  ⟨PolynomialOperatorMap₂.act_mk, PolynomialOperatorMap₂.act_unique, PolynomialOperatorMap₂.polyOp_supp, fun _ _ => PolynomialOperatorMap₂.polyOp_dom,
    fun _ _ _ _ _ a b ι N _ _ n h => PolynomialOperatorMap₂.coh_iso a b ι N n h⟩
theorem locGlob : LocGlob := fun _ _ _ _ _ _ L j hyp =>
  ⟨fun _ ht => PolynomialOperatorMap₂.ideal_map L j ht, fun _ ht => PolynomialOperatorMap₂.hecke_map L j hyp ht, PolynomialOperatorMap₂.hecke_eq_mapDomain_hecke_res L j⟩
theorem semiMap : SemiMap := fun _ _ _ _ _ _ _ _ p _ _ _ n hb => PolynomialOperatorMap₂.semi_map p hb n
end ArithmeticGroupCohomology
end
end
section
open MvPolynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ReversedDiagonalTranspose
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢] (K : Subgroup 𝒢)
theorem cc_eq (t : MonoidAlgebra S 𝒢) (x : 𝒢) :
    cosetCoef K t x = t.coeff.sum fun h c => if x⁻¹ * h ∈ K then c else 0 := by
  unfold cosetCoef Finsupp.sum
  rw [Finset.sum_filter]
theorem cc_add (s t : MonoidAlgebra S 𝒢) (x : 𝒢) :
    cosetCoef K (s + t) x = cosetCoef K s x + cosetCoef K t x := by
  simp only [cc_eq, MonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by intro h; split_ifs <;> rfl) (by intro h a b; split_ifs <;> simp)
theorem cc_zero (x : 𝒢) : cosetCoef K (0 : MonoidAlgebra S 𝒢) x = 0 := by simp [cc_eq]
theorem cc_single (h : 𝒢) (c : S) (x : 𝒢) :
    cosetCoef K (MonoidAlgebra.single h c) x = if x⁻¹ * h ∈ K then c else 0 := by
  rw [cc_eq, MonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by split_ifs <;> rfl)
theorem cc_sum {ι : Type} (s : Finset ι) (f : ι → MonoidAlgebra S 𝒢) (x : 𝒢) :
    cosetCoef K (∑ i ∈ s, f i) x = ∑ i ∈ s, cosetCoef K (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp [cc_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cc_add, ih]
theorem cc_smul (c : S) (t : MonoidAlgebra S 𝒢) (x : 𝒢) :
    cosetCoef K (c • t) x = c * cosetCoef K t x := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp [cc_zero]
  | add s t hs ht => rw [smul_add, cc_add, cc_add, hs, ht, mul_add]
  | single h d =>
    rw [MonoidAlgebra.smul_single', cc_single, cc_single]
    split_ifs <;> simp
theorem cc_sub (s t : MonoidAlgebra S 𝒢) (x : 𝒢) :
    cosetCoef K (s - t) x = cosetCoef K s x - cosetCoef K t x := by
  have h : s - t = s + (-1 : S) • t := by simp [sub_eq_add_neg]
  rw [h, cc_add, cc_smul]; ring
theorem cc_single_mul (g : 𝒢) (c : S) (t : MonoidAlgebra S 𝒢) (x : 𝒢) :
    cosetCoef K (MonoidAlgebra.single g c * t) x = c * cosetCoef K t (g⁻¹ * x) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp [cc_zero]
  | add s t hs ht => rw [mul_add, cc_add, cc_add, hs, ht, mul_add]
  | single h d =>
    rw [MonoidAlgebra.single_mul_single, cc_single, cc_single]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    split_ifs <;> simp
theorem cc_mul (s t : MonoidAlgebra S 𝒢) (x : 𝒢) :
    cosetCoef K (s * t) x = ∑ g ∈ s.coeff.support, s.coeff g * cosetCoef K t (g⁻¹ * x) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single s]
  unfold Finsupp.sum
  rw [Finset.sum_mul, cc_sum]
  exact Finset.sum_congr rfl fun g _ => cc_single_mul K g _ t x
def TrRel (t t' : MonoidAlgebra S 𝒢) : Prop := ∀ x, cosetCoef K t x = cosetCoef K t' x⁻¹
variable {K}
theorem tr_mul {s s' t t' : MonoidAlgebra S 𝒢} (hs : TrRel K s s') (ht : TrRel K t t') :
    TrRel K (t * s) (s' * t') := by
  intro x
  rw [cc_mul, cc_mul]
  have e1 : ∀ h, cosetCoef K s (h⁻¹ * x) = cosetCoef K s' (x⁻¹ * h) := fun h => by
    rw [hs]; simp
  have e2 : ∀ g, cosetCoef K t' (g⁻¹ * x⁻¹) = cosetCoef K t (x * g) := fun g => by
    rw [ht]; simp
  simp only [e1, e2, cc_eq, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
  have e : (x⁻¹ * h)⁻¹ * g ∈ K ↔ (x * g)⁻¹ * h ∈ K := by
    rw [← K.inv_mem_iff]; simp [mul_assoc]
  simp only [e]
  split_ifs <;> simp [mul_comm]
theorem tr_one : TrRel K (1 : MonoidAlgebra S 𝒢) 1 := by
  intro x
  rw [MonoidAlgebra.one_def, cc_single, cc_single]
  simp
theorem tr_add {s s' t t' : MonoidAlgebra S 𝒢} (hs : TrRel K s s') (ht : TrRel K t t') :
    TrRel K (s + t) (s' + t') := fun x => by rw [cc_add, cc_add, hs, ht]
theorem tr_smul (c : S) {s s' : MonoidAlgebra S 𝒢} (hs : TrRel K s s') : TrRel K (c • s) (c • s') :=
  fun x => by rw [cc_smul, cc_smul, hs]
theorem tr_sum {ι : Type} (A : Finset ι) {f f' : ι → MonoidAlgebra S 𝒢} (h : ∀ i ∈ A, TrRel K (f i) (f' i)) :
    TrRel K (∑ i ∈ A, f i) (∑ i ∈ A, f' i) := fun x => by
  rw [cc_sum, cc_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi x
theorem tr_pow {s s' : MonoidAlgebra S 𝒢} (hs : TrRel K s s') (n : ℕ) : TrRel K (s ^ n) (s' ^ n) := by
  induction n with
  | zero => simpa using tr_one
  | succ n ih =>
    have := tr_mul hs ih
    rwa [← pow_succ, ← pow_succ'] at this
theorem triv_chi (q : (Level.triv S K).K) : ((Level.triv S K).χ q : S) = 1 := rfl
theorem cc_ideal {x : MonoidAlgebra S 𝒢} (hx : x ∈ (Level.triv S K).ideal) (y : 𝒢) : cosetCoef K x y = 0 := by
  revert y
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    intro y
    have hk : (k : 𝒢) ∈ K := k.2
    have e : y⁻¹ * (k : 𝒢) ∈ K ↔ y⁻¹ ∈ K := Subgroup.mul_mem_cancel_right K hk
    show cosetCoef K (MonoidAlgebra.single (k : 𝒢) (1 : S) - MonoidAlgebra.single 1 (1 : S)) y = 0
    rw [cc_sub, cc_single, cc_single]
    have e2 : y⁻¹ * (k : 𝒢) ∈ K ↔ y⁻¹ * 1 ∈ K := by rw [mul_one]; exact e
    simp only [e2, sub_self]
  | zero => exact cc_zero K
  | add a b _ _ ha hb => exact fun y => by rw [cc_add, ha, hb, add_zero]
  | smul a b _ hb =>
    intro y
    rw [smul_eq_mul, cc_mul]
    exact Finset.sum_eq_zero fun g _ => by rw [hb, mul_zero]
theorem cc_congr {x y : MonoidAlgebra S 𝒢} (h : x - y ∈ (Level.triv S K).ideal) (z : 𝒢) :
    cosetCoef K x z = cosetCoef K y z := by
  have := cc_ideal h z
  rwa [cc_sub, sub_eq_zero] at this
theorem cc_left {t : MonoidAlgebra S 𝒢} (ht : t ∈ (Level.triv S K).hecke) {k : 𝒢} (hk : k ∈ K) (y : 𝒢) :
    cosetCoef K t (k * y) = cosetCoef K t y := by
  have h0 : MonoidAlgebra.single k⁻¹ (1 : S) - MonoidAlgebra.single 1 (1 : S) ∈ (Level.triv S K).ideal :=
    Ideal.subset_span ⟨⟨k⁻¹, K.inv_mem hk⟩, by simp only [triv_chi]⟩
  have h1 := ht _ h0
  rw [sub_mul] at h1
  have h2 := cc_congr h1 y
  rw [cc_single_mul, cc_single_mul] at h2
  simpa using h2
variable (L : Level S 𝒢)
theorem cm_mul {a b c : MonoidAlgebra S 𝒢} (h1 : a * b - b * a ∈ L.ideal) (h2 : a * c - c * a ∈ L.ideal)
    (hc : c ∈ L.hecke) : a * (b * c) - b * c * a ∈ L.ideal := by
  have e : a * (b * c) - b * c * a = (a * b - b * a) * c + b * (a * c - c * a) := by noncomm_ring
  rw [e]
  exact add_mem (hc _ h1) (L.ideal.mul_mem_left _ h2)
theorem cm_pow {a b : MonoidAlgebra S 𝒢} (h : a * b - b * a ∈ L.ideal) (hb : b ∈ L.hecke) (n : ℕ) :
    a * b ^ n - b ^ n * a ∈ L.ideal := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact cm_mul L ih h hb
theorem cm_symm {a b : MonoidAlgebra S 𝒢} (h : a * b - b * a ∈ L.ideal) : b * a - a * b ∈ L.ideal := by
  have := L.ideal.neg_mem h
  rwa [neg_sub] at this
theorem cm_list {I : Type} {a : MonoidAlgebra S 𝒢} (g : I → MonoidAlgebra S 𝒢) (hg : ∀ i, g i ∈ L.hecke)
    (l : List I) (h : ∀ i ∈ l, a * g i - g i * a ∈ L.ideal) :
    a * (l.map g).prod - (l.map g).prod * a ∈ L.ideal := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons]
    exact cm_mul L (h i (by simp)) (ih fun x hx => h x (by simp [hx]))
      (list_prod_mem fun x hx => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hx; exact hg y)
theorem tr_list {I : Type} (g g' : I → MonoidAlgebra S 𝒢) (hg : ∀ i, g i ∈ (Level.triv S K).hecke)
    (hc : ∀ i j, g i * g j - g j * g i ∈ (Level.triv S K).ideal) (ht : ∀ i, TrRel K (g i) (g' i)) (l : List I) :
    TrRel K (l.map g).prod (l.map g').prod := by
  induction l with
  | nil => simpa using tr_one
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    have h1 := tr_mul (ht i) ih
    intro x
    rw [cc_congr (cm_list _ g hg l fun j _ => hc i j) x]
    exact h1 x
theorem tr_poly {I : Type} (o o' : I → MonoidAlgebra S 𝒢) (hm : ∀ i, o i ∈ (Level.triv S K).hecke)
    (hc : ∀ i j, o i * o j - o j * o i ∈ (Level.triv S K).ideal) (ht : ∀ i, TrRel K (o i) (o' i))
    (f : MvPolynomial I S) : TrRel K (polyOp o f) (polyOp o' f) := by
  unfold polyOp
  refine tr_sum _ fun e _ => tr_smul _ ?_
  refine tr_list (fun i => o i ^ e i) (fun i => o' i ^ e i) (fun i => pow_mem (hm i) _) (fun i j => ?_)
    (fun i => tr_pow (ht i) _) _
  exact cm_pow _ (cm_symm _ (cm_pow _ (cm_symm _ (hc i j)) (hm i) _)) (hm j) _
theorem transp_of_ops {I : Type} (a a' : (Level.triv S K).Act (MvPolynomial I S)) (o o' : I → MonoidAlgebra S 𝒢)
    (ha : a.op = polyOp o) (ha' : a'.op = polyOp o') (ht : ∀ i, TrRel K (o i) (o' i)) : Transp a a' := by
  have hX : ∀ i, a.op (X i) = o i := fun i => by rw [ha]; exact PolynomialOperatorMap₂.polyOp_X o i
  have hm : ∀ i, o i ∈ (Level.triv S K).hecke := fun i => hX i ▸ a.mem (X i)
  have hc : ∀ i j, o i * o j - o j * o i ∈ (Level.triv S K).ideal := fun i j => by
    have h1 := a.mul (X i) (X j)
    have h2 := a.mul (X j) (X i)
    rw [mul_comm (X j) (X i), hX, hX] at h2
    rw [hX, hX] at h1
    have := sub_mem h2 h1
    simpa using this
  intro t x
  rw [ha, ha']
  exact tr_poly o o' hm hc ht t x
end ReversedDiagonalTranspose
end ArithmeticGroupCohomology
end
end
section
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ReversedDiagonalTranspose
variable {S 𝒢 H H' : Type} [CommRing S] [Group 𝒢] [Group H] [Group H'] {K : Subgroup 𝒢}
theorem orbit_finite (Kw : Subgroup H) (δ : H) (hf : Finite (Kw ⧸ TameTaylorWilesSystems.cap Kw Kw δ)) :
    (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite := by
  refine (Set.finite_range fun q : Kw ⧸ TameTaylorWilesSystems.cap Kw Kw δ => ((q.out : Kw) • ((δ : H) : H ⧸ Kw))).subset ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨(k : Kw ⧸ TameTaylorWilesSystems.cap Kw Kw δ), ?_⟩
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul (TameTaylorWilesSystems.cap Kw Kw δ) k
  show ((k : Kw ⧸ TameTaylorWilesSystems.cap Kw Kw δ).out : Kw) • ((δ : H) : H ⧸ Kw) = k • ((δ : H) : H ⧸ Kw)
  rw [hc, mul_smul]
  congr 1
  have h2 : ((c : Kw) : H) ∈ Kw.map (MulAut.conj δ).toMonoidHom := c.2
  obtain ⟨m, hm, e⟩ := h2
  show (((((c : Kw) : H) * δ : H)) : H ⧸ Kw) = δ
  rw [QuotientGroup.eq, ← e]
  simpa [mul_assoc] using Kw.inv_mem hm
theorem out_orbit (Kw : Subgroup H) (δ : H) {q : H ⧸ Kw} (hq : q ∈ MulAction.orbit Kw (δ : H ⧸ Kw)) :
    ∃ a ∈ Kw, ∃ b ∈ Kw, q.out = a * δ * b := by
  obtain ⟨k, rfl⟩ := hq
  obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul Kw (((k : Kw) : H) * δ)
  exact ⟨k, k.2, c, c.2, hc⟩
theorem cc_dbl (j : H →* 𝒢) (Kw : Subgroup H) (δ : H) (hf : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite)
    (hj : ∀ k ∈ Kw, j k ∈ K) (hi : ∀ h, j h ∈ K → h ∈ Kw) (y : 𝒢) :
    cosetCoef K (dbl S j Kw δ) y = if ∃ a ∈ Kw, ∃ b ∈ Kw, y⁻¹ * j (a * δ * b) ∈ K then 1 else 0 := by
  unfold dbl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, cc_sum]
  simp only [cc_single]
  split_ifs with hP
  · obtain ⟨a, ha, b, hb, hy⟩ := hP
    have hq : (((a * δ : H)) : H ⧸ Kw) ∈ hf.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨a, ha⟩, rfl⟩
    have hout : y⁻¹ * j ((((a * δ : H)) : H ⧸ Kw).out) ∈ K := by
      obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul Kw (a * δ)
      rw [hc]
      have h0 : a * δ * (c : H) = a * δ * b * (b⁻¹ * c) := by group
      have : y⁻¹ * j (a * δ * (c : H)) = y⁻¹ * j (a * δ * b) * j (b⁻¹ * c) := by
        rw [h0, map_mul]
        exact (mul_assoc _ _ _).symm
      rw [this]
      exact K.mul_mem hy (hj _ (Kw.mul_mem (Kw.inv_mem hb) c.2))
    rw [Finset.sum_eq_single_of_mem _ hq, if_pos hout]
    intro q _ hne
    rw [if_neg]
    intro hq'
    apply hne
    have h3 : j ((((a * δ : H)) : H ⧸ Kw).out⁻¹ * q.out) ∈ K := by
      have := K.mul_mem (K.inv_mem hout) hq'
      simpa [mul_assoc] using this
    have h4 := hi _ h3
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' (((a * δ : H)) : H ⧸ Kw)]
    exact (QuotientGroup.eq.2 h4).symm
  · refine Finset.sum_eq_zero fun q hq => if_neg fun h => hP ?_
    obtain ⟨a, ha, b, hb, e⟩ := out_orbit Kw δ ((Set.Finite.mem_toFinset hf).1 hq)
    exact ⟨a, ha, b, hb, e ▸ h⟩
theorem tr_dbl [Nontrivial S] (j : H →* 𝒢) (j' : H' →* 𝒢) (Kw : Subgroup H) (Kc : Subgroup H') (δ : H) (δc : H')
    (τ : H →* H') (hτ : ∀ h, j' (τ h) = j h) (hs : ∀ k ∈ Kc, ∃ m ∈ Kw, τ m = k) (hm : ∀ k ∈ Kw, τ k ∈ Kc)
    {k₁ k₂ : H'} (h₁ : k₁ ∈ Kc) (h₂ : k₂ ∈ Kc) (hδ : δc = k₁ * τ δ⁻¹ * k₂)
    (hf : (MulAction.orbit Kw (δ : H ⧸ Kw)).Finite) (hf' : (MulAction.orbit Kc (δc : H' ⧸ Kc)).Finite)
    (hj : ∀ k ∈ Kw, j k ∈ K) (hi : ∀ h, j h ∈ K → h ∈ Kw) (hi' : ∀ h, j' h ∈ K → h ∈ Kc)
    (hl : (dbl S j Kw δ) ∈ (Level.triv S K).hecke) (hl' : (dbl S j' Kc δc) ∈ (Level.triv S K).hecke) :
    TrRel K (dbl S j Kw δ) (dbl S j' Kc δc) := by
  have hj' : ∀ k ∈ Kc, j' k ∈ K := fun k hk => by
    obtain ⟨m, hm', rfl⟩ := hs k hk
    rw [hτ]; exact hj m hm'
  have cP := cc_dbl (S := S) j Kw δ hf hj hi
  have cQ := cc_dbl (S := S) j' Kc δc hf' hj' hi'
  have key : ∀ (P : Prop), (if P then (1 : S) else 0) = 1 ↔ P := fun P => by
    split_ifs with h <;> simp [h]
  have iP : ∀ k ∈ K, ∀ y, (∃ a ∈ Kw, ∃ b ∈ Kw, y⁻¹ * j (a * δ * b) ∈ K) →
      ∃ a ∈ Kw, ∃ b ∈ Kw, (k * y)⁻¹ * j (a * δ * b) ∈ K := fun k hk y h => by
    have h1 := cc_left hl hk y
    rw [cP, cP] at h1
    exact (key _).1 (h1.trans ((key _).2 h))
  have iQ : ∀ k ∈ K, ∀ y, (∃ a ∈ Kc, ∃ b ∈ Kc, y⁻¹ * j' (a * δc * b) ∈ K) →
      ∃ a ∈ Kc, ∃ b ∈ Kc, (k * y)⁻¹ * j' (a * δc * b) ∈ K := fun k hk y h => by
    have h1 := cc_left hl' hk y
    rw [cQ, cQ] at h1
    exact (key _).1 (h1.trans ((key _).2 h))
  intro y
  rw [cP, cQ]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨a, ha, b, hb, hy⟩
    have hz : ∃ a' ∈ Kc, ∃ b' ∈ Kc, (j (b⁻¹ * δ⁻¹ * a⁻¹))⁻¹ * j' (a' * δc * b') ∈ K := by
      refine ⟨τ b⁻¹ * k₁⁻¹, Kc.mul_mem (hm _ (Kw.inv_mem hb)) (Kc.inv_mem h₁), k₂⁻¹ * τ a⁻¹,
        Kc.mul_mem (Kc.inv_mem h₂) (hm _ (Kw.inv_mem ha)), ?_⟩
      have e : τ b⁻¹ * k₁⁻¹ * δc * (k₂⁻¹ * τ a⁻¹) = τ (b⁻¹ * δ⁻¹ * a⁻¹) := by
        rw [hδ]; simp only [map_mul]; group
      rw [e, hτ, inv_mul_cancel]
      exact K.one_mem
    have h2 := iQ _ hy _ hz
    have e : y⁻¹ * j (a * δ * b) * j (b⁻¹ * δ⁻¹ * a⁻¹) = y⁻¹ := by
      rw [mul_assoc, ← map_mul]
      simp [mul_assoc]
    rwa [e] at h2
  · rintro ⟨a, ha, b, hb, hy⟩
    rw [inv_inv] at hy
    obtain ⟨m₁, hm₁, e₁⟩ := hs (b⁻¹ * k₂⁻¹) (Kc.mul_mem (Kc.inv_mem hb) (Kc.inv_mem h₂))
    obtain ⟨m₂, hm₂, e₂⟩ := hs (k₁⁻¹ * a⁻¹) (Kc.mul_mem (Kc.inv_mem h₁) (Kc.inv_mem ha))
    have e : (a * δc * b)⁻¹ = τ (m₁ * δ * m₂) := by
      rw [hδ, map_mul, map_mul, e₁, e₂, map_inv]; group
    have hz : ∃ a' ∈ Kw, ∃ b' ∈ Kw, (j (m₁ * δ * m₂))⁻¹ * j (a' * δ * b') ∈ K :=
      ⟨m₁, hm₁, m₂, hm₂, by rw [inv_mul_cancel]; exact K.one_mem⟩
    have h2 := iP _ hy _ hz
    have e2 : y * j' (a * δc * b) * j (m₁ * δ * m₂) = y := by
      rw [← hτ, ← e, mul_assoc, ← map_mul]; simp
    rwa [e2] at h2
end ReversedDiagonalTranspose
end ArithmeticGroupCohomology
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology
namespace ShrunkenLevelCoefficientChange
variable {S 𝒢 : Type} [CommRing S] [Group 𝒢]

section theta
variable [IsLocalRing S] (L : Level S 𝒢)

def resChi : L.K →* (IsLocalRing.ResidueField S)ˣ :=
  (Units.map (IsLocalRing.residue S).toMonoidHom).comp L.χ

def Lth : Level S 𝒢 :=
  ⟨(resChi L).ker.map L.K.subtype, L.χ.comp (Subgroup.inclusion (by
    rintro _ ⟨x, -, rfl⟩; exact x.2))⟩

theorem Lth_le : (Lth L).K ≤ L.K := by
  rintro _ ⟨x, -, rfl⟩; exact x.2

theorem Lth_chi (k : (Lth L).K) : ((Lth L).χ k : S) = L.χ ⟨k.1, Lth_le L k.2⟩ := rfl

theorem Lth_sub : (Lth L).K.subgroupOf L.K = (resChi L).ker := by
  ext x
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨y, hy, e⟩
    have : y = x := Subtype.ext e
    rwa [← this]
  · intro h
    exact ⟨x, h, rfl⟩

theorem Lth_normal : ((Lth L).K.subgroupOf L.K).Normal := by
  rw [Lth_sub]; infer_instance

theorem Lth_res (k : (Lth L).K) : ((Lth L).χ k : S) - 1 ∈ IsLocalRing.maximalIdeal S := by
  obtain ⟨_, ⟨x, hx, rfl⟩⟩ := k
  have h : resChi L x = 1 := hx
  have h2 : IsLocalRing.residue S (L.χ x : S) = 1 := congrArg Units.val h
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
  exact h2

theorem le_Lth {K₀ : Subgroup 𝒢} (h0 : K₀ ≤ L.K) (h1 : ∀ k (hk : k ∈ K₀), L.χ ⟨k, h0 hk⟩ = 1) : K₀ ≤ (Lth L).K := by
  intro k hk
  refine ⟨⟨k, h0 hk⟩, ?_, rfl⟩
  show resChi L _ = 1
  simp [resChi, h1 k hk]

theorem card_units_ne {k : Type} [Field k] (H : Subgroup kˣ) [Finite H] : (Nat.card H : k) ≠ 0 := by
  intro h0
  obtain ⟨p, hp⟩ := CharP.exists k
  have hn : Nat.card H ≠ 0 := Nat.card_pos.ne'
  have hd : p ∣ Nat.card H := (CharP.cast_eq_zero_iff k p _).1 h0
  have pp : p.Prime := by
    rcases CharP.char_is_prime_or_zero k p with h | h
    · exact h
    · subst h; exact absurd (Nat.eq_zero_of_zero_dvd hd) hn
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  have hx1 : (x : kˣ) ^ p = 1 := by
    have := pow_orderOf_eq_one x
    rw [hx] at this
    exact congrArg Subtype.val this
  have hx2 : ((x : kˣ) : k) ^ p = 1 := by
    have := congrArg Units.val hx1
    simpa using this
  have hx3 : (((x : kˣ) : k) - 1) ^ p = 0 := by
    rw [sub_pow_char, hx2, one_pow, sub_self]
  have hx4 : ((x : kˣ) : k) = 1 := sub_eq_zero.1 (pow_eq_zero_iff pp.ne_zero |>.1 hx3)
  have hx5 : x = 1 := Subtype.ext (Units.ext hx4)
  rw [hx5, orderOf_one] at hx
  exact pp.one_lt.ne hx

theorem Lth_unit (hf : ((Lth L).K.subgroupOf L.K).FiniteIndex) : IsUnit (((Lth L).K.subgroupOf L.K).index : S) := by
  rw [Lth_sub] at hf ⊢
  have e : (resChi L).ker.index = Nat.card (resChi L).range := Subgroup.index_ker _
  have : Finite (resChi L).range := by
    have h0 : (resChi L).ker.index ≠ 0 := hf.index_ne_zero
    rw [e] at h0
    exact Nat.finite_of_card_ne_zero h0
  rw [e]
  have h := card_units_ne (resChi L).range
  by_contra hu
  apply h
  have := (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hu)
  simpa using this
end theta

section comm
theorem hecke_of_comm (L : Level S 𝒢) {y : MonoidAlgebra S 𝒢}
    (h : ∀ k : L.K, MonoidAlgebra.single k.1 1 * y - y * MonoidAlgebra.single k.1 1 ∈ L.ideal) : y ∈ L.hecke := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have e : (MonoidAlgebra.single k.1 (1 : S) - MonoidAlgebra.single 1 (L.χ k).val) * y =
        (MonoidAlgebra.single k.1 1 * y - y * MonoidAlgebra.single k.1 1) +
          y * (MonoidAlgebra.single k.1 1 - MonoidAlgebra.single 1 (L.χ k).val) := by
      have c : MonoidAlgebra.single (1 : 𝒢) (L.χ k).val * y = y * MonoidAlgebra.single 1 (L.χ k).val := by
        have := Algebra.commutes (R := S) (L.χ k).val y
        simpa [MonoidAlgebra.coe_algebraMap] using this
      rw [sub_mul, c, mul_sub]
      abel
    rw [e]
    exact add_mem (h k) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hx

theorem triv_ideal_le (L : Level S 𝒢) {K₀ : Subgroup 𝒢} (h0 : K₀ ≤ L.K) (h1 : ∀ k (hk : k ∈ K₀), L.χ ⟨k, h0 hk⟩ = 1) :
    (Level.triv S K₀).ideal ≤ L.ideal := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨k, rfl⟩
  refine Ideal.subset_span ⟨⟨k.1, h0 k.2⟩, ?_⟩
  simp [Level.triv, h1 k.1 k.2]
  rfl

def heckeCentraliser (K₀ K : Subgroup 𝒢) : Subalgebra S (MonoidAlgebra S 𝒢) where
  carrier := {m | m ∈ (Level.triv S K₀).hecke ∧ ∀ k ∈ K, MonoidAlgebra.single k (1 : S) * m - m * MonoidAlgebra.single k 1 ∈
    (Level.triv S K₀).ideal}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, fun k hk => by
    have e : MonoidAlgebra.single k (1 : S) * (a * b) - a * b * MonoidAlgebra.single k 1 =
        (MonoidAlgebra.single k 1 * a - a * MonoidAlgebra.single k 1) * b +
          a * (MonoidAlgebra.single k 1 * b - b * MonoidAlgebra.single k 1) := by noncomm_ring
    rw [e]
    exact add_mem (hb.1 _ (ha.2 k hk)) (Ideal.mul_mem_left _ _ (hb.2 k hk))⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, fun k hk => by
    have e : MonoidAlgebra.single k (1 : S) * (a + b) - (a + b) * MonoidAlgebra.single k 1 =
        (MonoidAlgebra.single k 1 * a - a * MonoidAlgebra.single k 1) +
          (MonoidAlgebra.single k 1 * b - b * MonoidAlgebra.single k 1) := by noncomm_ring
    rw [e]
    exact add_mem (ha.2 k hk) (hb.2 k hk)⟩
  algebraMap_mem' s := ⟨(Level.triv S K₀).hecke.algebraMap_mem s, fun k _ => by
    rw [Algebra.commutes, sub_self]
    exact zero_mem _⟩

theorem polyOp_mem {I R : Type} [Ring R] [Algebra S R] (A : Subalgebra S R) (o : I → R) (h : ∀ i, o i ∈ A)
    (f : MvPolynomial I S) : polyOp o f ∈ A := by
  refine Subalgebra.sum_mem _ fun e _ => Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ ?_) _
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact pow_mem (h i) _
end comm
end ShrunkenLevelCoefficientChange
end ArithmeticGroupCohomology
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped Classical
open TameTaylorWilesSystems (Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticGroupCohomology.FintzenShinCharacter
variable {F : Type} [Field F] [NumberField F] {w : HeightOneSpectrum (𝓞 F)}

def fsPosN : Fin 4 → ℕ := ![0, 2, 1, 3]
theorem fsPosN_cast (a : Fin 4) : (fsPosN a : ℤ) = fsPos a := by
  fin_cases a <;> rfl
theorem fsPos_le (a : Fin 4) : 0 ≤ fsPos a ∧ fsPos a ≤ 3 := by
  fin_cases a <;> simp [fsPos]
theorem fsPos_inj {a b : Fin 4} (h : fsPos a = fsPos b) : a = b := by
  revert a b; decide

theorem mem_filtration_iff_valued_le {r : ℤ} {x : Matrix (Fin 4) (Fin 4) (Fv w)} : InP w r x ↔
    ∀ a b, Valued.v (x a b) ≤ WithZero.exp (-((r + fsPos a - fsPos b + 3) / 4)) := by
  refine ⟨fun h a b => h a b _ (by omega), fun h a b n hn => (h a b).trans ?_⟩
  exact WithZero.exp_le_exp.2 (by omega)

theorem InP.filtration_mul {r s : ℤ} {x y : Matrix (Fin 4) (Fin 4) (Fv w)} (hx : InP w r x) (hy : InP w s y) :
    InP w (r + s) (x * y) := by
  rw [mem_filtration_iff_valued_le] at hx hy ⊢
  intro a b
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun c _ => ?_
  rw [map_mul]
  refine (mul_le_mul' (hx a c) (hy c b)).trans ?_
  rw [← WithZero.exp_add, WithZero.exp_le_exp]
  omega

theorem InP.filtration_add₂ {r : ℤ} {x y : Matrix (Fin 4) (Fin 4) (Fv w)} (hx : InP w r x) (hy : InP w r y) :
    InP w r (x + y) := fun a b n hn => Valuation.map_add_le _ (hx a b n hn) (hy a b n hn)

theorem InP.filtration_neg {r : ℤ} {x : Matrix (Fin 4) (Fin 4) (Fv w)} (hx : InP w r x) : InP w r (-x) :=
  fun a b n hn => by rw [Matrix.neg_apply, Valuation.map_neg]; exact hx a b n hn

theorem InP.mono {r s : ℤ} {x : Matrix (Fin 4) (Fin 4) (Fv w)} (hx : InP w r x) (h : s ≤ r) : InP w s x :=
  fun a b n hn => hx a b n (by omega)

theorem one_mem_filtration_zero : InP w 0 (1 : Matrix (Fin 4) (Fin 4) (Fv w)) := by
  rw [mem_filtration_iff_valued_le]
  intro a b
  have := fsPos_le a
  have := fsPos_le b
  by_cases e : a = b
  · subst e
    simp only [Matrix.one_apply_eq, map_one]
    rw [show (0 + fsPos a - fsPos a + 3) / 4 = 0 by omega]
    simp
  · rw [Matrix.one_apply_ne e, map_zero]; exact zero_le'

theorem single_mem_filtration {r : ℤ} (a b : Fin 4) {t : Fv w}
    (h : Valued.v t ≤ WithZero.exp (-((r + fsPos a - fsPos b + 3) / 4))) : InP w r (Matrix.single a b t) := by
  rw [mem_filtration_iff_valued_le]
  intro i j
  rw [Matrix.single_apply]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e; exact h
  · rw [map_zero]; exact zero_le'

abbrev CyclicIwahori (w : HeightOneSpectrum (𝓞 F)) : Subgroup (GL (Fin 4) (Fv w)) := TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v fsPosN

theorem valued_le_one_of_mem_cyclicIwahori {g : GL (Fin 4) (Fv w)} (h : g ∈ CyclicIwahori w) (i j : Fin 4) : Valued.v (g.val i j) ≤ 1 :=
  ((TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).1 i j).1
theorem valued_lt_one_of_mem_cyclicIwahori {g : GL (Fin 4) (Fv w)} (h : g ∈ CyclicIwahori w) {i j : Fin 4} (e : fsPos j < fsPos i) :
    Valued.v (g.val i j) < 1 :=
  (TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 h).2 i j (by have := fsPosN_cast i; have := fsPosN_cast j; omega)

theorem mem_filtration_zero_of_mem_cyclicIwahori {g : GL (Fin 4) (Fv w)} (h : g ∈ CyclicIwahori w) : InP w 0 g.val := by
  rw [mem_filtration_iff_valued_le]
  intro a b
  have := fsPos_le a
  have := fsPos_le b
  by_cases e : fsPos b < fsPos a
  · rw [show (0 + fsPos a - fsPos b + 3) / 4 = 1 by omega]
    exact lt_one_le (valued_lt_one_of_mem_cyclicIwahori h e)
  · rw [show (0 + fsPos a - fsPos b + 3) / 4 = 0 by omega]
    simpa using valued_le_one_of_mem_cyclicIwahori h a b

theorem lt_mul_le {a b : WithZero (Multiplicative ℤ)} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha
theorem le_mul_lt {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact lt_mul_le hb ha

theorem valued_diag_eq_one_of_mem_cyclicIwahori {g : GL (Fin 4) (Fv w)} (h : g ∈ CyclicIwahori w) (a : Fin 4) : Valued.v (g.val a a) = 1 := by
  have hi : g⁻¹ ∈ CyclicIwahori w := inv_mem h
  have h1 : ((g⁻¹).val * g.val) a a = 1 := by
    rw [← Units.val_mul, inv_mul_cancel]; simp
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
  have h2 : Valued.v (∑ k ∈ Finset.univ.erase a, (g⁻¹).val a k * g.val k a) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun k hk => ?_
    have hne : k ≠ a := (Finset.mem_erase.1 hk).1
    rw [map_mul]
    rcases lt_or_gt_of_ne (fun e => hne (fsPos_inj e) : fsPos k ≠ fsPos a) with e | e
    · exact lt_mul_le (valued_lt_one_of_mem_cyclicIwahori hi e) (valued_le_one_of_mem_cyclicIwahori h _ _)
    · exact le_mul_lt (valued_le_one_of_mem_cyclicIwahori hi _ _) (valued_lt_one_of_mem_cyclicIwahori h e)
  by_contra hne
  have h3 : Valued.v (g.val a a) < 1 := lt_of_le_of_ne (valued_le_one_of_mem_cyclicIwahori h a a) hne
  have h4 : Valued.v ((g⁻¹).val a a * g.val a a) < 1 := by
    rw [map_mul]; exact le_mul_lt (valued_le_one_of_mem_cyclicIwahori hi _ _) h3
  have := Valuation.map_add_lt _ h4 h2
  rw [h1, map_one] at this
  exact lt_irrefl _ this
end ArithmeticGroupCohomology.FintzenShinCharacter
end
end
