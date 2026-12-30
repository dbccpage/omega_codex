import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.CyclotomicCharacters
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.KernelFarValues
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaEigenvalues
noncomputable section
open scoped Classical PowerSeries
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open ArtinSoluble.L.Loc (Curve Model Z2 Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
open MC (𝕆 Ints)
open scoped MC
variable [Fact (7 ≤ p)] [NeZero N] {O : Type} [CommRing O] [ArtinSoluble.CA.IsCNL O] [ArtinSoluble.PComplete p O] [Algebra (Witt p) O] [ι : Ints p O]
  {O' I J M : Type} [CommRing O'] [ArtinSoluble.CA.IsCNL O'] [Fintype J] {T S : Set (Pl K)} {𝒱 : Weight N} {w w' : AllEmbeddings 𝒦 → ℤ} {s : J → Finset I} {x : I → (Af K)ˣ}
  {r : I → List (MatrixSiteVertex k K N)} {h : I → Mat K N N → O}
open ArtinSoluble.L.Op.Cl (algebraicIdeleCharacter)

def Approx {K : Type} [Field K] [NumberField K] (S : Set (Pl K)) (θ : ((Af K)ˣ → O) → 𝕆 O → Prop) (f : O →+* O') [IsLocalHom f] (la : (Af K)ˣ → O') (t : 𝕆 O') : Prop :=
  ∀ e : ℕ, ∃ (B : Type) (_ : Fintype B) (c : B → O') (l : B → _) (u : B → _), (∀ b, IsClassFn S (l b) ∧ θ (l b) (u b)) ∧
    (∀ x, la x - ∑ b, c b * f (l b x) ∈ maximalIdeal O' ^ e) ∧ red O' e t = red O' e (∑ b, c b • MC.𝕆.map f (u b))

def IsAdic {Y : Type} [TopologicalSpace Y] (la : Y → O) : Prop := ∀ e : ℕ, IsLocallyConstant (Ideal.Quotient.mk (maximalIdeal O ^ e) ∘ la)

omit ι in
theorem pre_sum {f : M → Mat K N N → 𝕆 O} (h : ∀ b, IsCts 𝔰 (f b)) (t : Finset M) (c : M → O) (r) :
    IsCts 𝔰 (fun y => ∑ b ∈ t, c b • f b y) ∧ pre 𝔰 r (fun y => ∑ b ∈ t, c b • f b y) = ∑ b ∈ t, c b • pre 𝔰 r (f b) := by
  induction t using Finset.induction with
  | empty =>
    have : IsCts 𝔰 (0 : Mat K N N → 𝕆 O) := ⟨⟨∅, .empty, by simp⟩, fun e => .const (red O e 0)⟩
    exact ⟨this, show pre 𝔰 r 0 = 0 by simpa only [zero_smul, zero_mul] using this.pre_smul r 0⟩
  | insert b t m ih =>
    simp only [Finset.sum_insert m, Algebra.smul_def (c b), ← ih.2, ← (h b).pre_smul]
    have a : IsCts 𝔰 (algebraMap O (𝕆 O) (c b) • f b) :=
      ⟨(h b).1.imp fun _ => .imp_right (support_const_smul_subset _ _).trans, fun e => ((h b).2 e).comp (red O e (algebraMap O _ (c b)) * ·)⟩
    exact ⟨⟨a.1.elim fun _ a => ih.1.1.elim fun _ b => ⟨_, a.1.union b.1, (support_add _ _).trans (Set.union_subset_union a.2 b.2)⟩,
      fun e => (a.2 e).add (ih.1.2 e)⟩, a.pre_add r ih.1⟩

theorem Approx.isAdic {θ} {f : O →+* O'} [IsLocalHom f] {la t} (ap : Approx S θ f la t) : IsAdic la := fun e => by
  obtain ⟨B, _, c, l, u, h, k, -⟩ := ap e
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => (eventually_all.2 fun b => (h b).1.smooth.eventually_eq x).mono fun y e => ?_
  simp only [Function.comp, Ideal.Quotient.eq.2 (k _), e]

variable (hS : 𝔰.IsModulus S)

include hS in
theorem Approx.eq [ArtinSoluble.PComplete p O'] [Algebra (Witt p) O'] [ι' : Ints p O'] {θ} {f : O →+* O'} [IsLocalHom f] {la t} (ap : Approx S θ f la t)
    (he : ∀ a, ι'.e (f a) = ι.e a) (hw : ∀ x : Witt p, f (algebraMap _ O x) = algebraMap _ O' x) (mem : ∀ i, ι.e ∘ h i ∈ alg 𝔰 S 𝒱 w) {m : O} {s : Finset I}
    (eq : ∀ la t, IsClassFn S la → θ la t → m • t = ∑ i ∈ s, theta 𝔰 S la (x i) (r i) (h i)) : f m • t = ∑ i ∈ s, theta 𝔰 S la (x i) (r i) (f ∘ h i) := by
  suffices ∀ e, red O' e (f m • t) = red O' e (∑ i ∈ s, theta 𝔰 S la (x i) (r i) (f ∘ h i)) from
    (IsHausdorff.eq_iff_smodEq (I := maximalIdeal (𝕆 O'))).2 fun e => by
      rw [smul_eq_mul, Ideal.mul_top, MC.𝕆.maximalIdeal_eq, ← Ideal.map_pow]; exact this e
  intro e
  have ms (a : O) y : MC.𝕆.map f (a • y) = f a • MC.𝕆.map f y := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← MC.𝕆.of_C, MC.𝕆.map_of, PowerSeries.map_C, MC.𝕆.of_C]
  have me (u : (Af K)ˣ) : (cyclotomicTwistIdele p O u).val.map f = cyclotomicTwistIdele p O' u := PowerSeries.ext fun n => by
    exact ι'.inj ((LocallyAlgebraicSpan.embedding_map_padicInt (f.comp (ArtinAllFields.padicIntHom p O)) _).trans (LocallyAlgebraicSpan.embedding_map_padicInt (ArtinAllFields.padicIntHom p O') _).symm)
  have mem' i : ι'.e ∘ f ∘ h i ∈ alg 𝔰 S 𝒱 w := by simpa only [comp_def, he] using mem i
  obtain ⟨B, _, c, l, u, hl, near, ht⟩ := ap e
  have e₁ b : f m • MC.𝕆.map f (u b) = ∑ i ∈ s, theta 𝔰 S (f ∘ l b) (x i) (r i) (f ∘ h i) := by
    rw [← ms, eq _ _ (hl b).1 (hl b).2, map_sum]
    refine Finset.sum_congr rfl fun i _ => ((isCts_theta hS (mem i) (fun _ => (hl b).1.smooth.comp _) _).map_pre _ f hw).trans ?_
    simp only [theta, comp_def, ms, MC.𝕆.map_of, me, f.map_mul]
  rw [Algebra.smul_def, map_mul, ht, ← map_mul, ← Algebra.smul_def]
  simp only [Finset.smul_sum, smul_comm (f m), e₁]
  rw [Finset.sum_comm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := pre_sum 𝔰 (fun b => isCts_theta hS (mem' i) (fun _ => ((hl b).1.smooth.comp f).comp _) (x i)) .univ c (r i)
  refine (congrArg _ this.2.symm).trans (this.1.pre_congr _ (isCts_theta hS (mem' i) ap.isAdic _) (funext fun y => (Ideal.Quotient.eq.2 ?_).symm))
  simp only [smul_smul, ← Finset.sum_smul, ← sub_smul, ← mul_assoc, ← Finset.sum_mul, ← sub_mul]
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (near _)))

def cenHom : (P → (Z2 p)ˣ) →* (Af K)ˣ := .mk' 𝔰.cen fun _ _ => by simp only [Stage.cen, Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

include hS

theorem exists_centre (X : Side p K) [Finite I] {w : P → ℤ} (mem : ∀ i, ι.e ∘ h i ∈ alg 𝔰 S 𝒱 (w ·.1)) :
    ∃ (H : Subgroup (P → (Z2 p)ˣ)) (ω : (P → (Z2 p)ˣ) →* Oˣ), H.FiniteIndex ∧ ∀ u ∈ H, ∀ i y, h i ((cenHom 𝔰 u).val • y) = ω u * h i y := by
  obtain ⟨χ, -, e⟩ := exists_hasWt 𝔰 O X fun v => ArtinSoluble.L.Op.ThetaComparison.deg 𝒱 (w v)
  let ω := (χ.toHomUnits.comp (cenHom 𝔰))⁻¹
  let H : Subgroup (P → (Z2 p)ˣ) :=
    { carrier := {u | ∀ i y, h i (cenHom 𝔰 u • y) = ω u • h i y}
      one_mem' := fun _ _ => by rw [map_one, map_one, one_smul, one_smul]
      mul_mem' := fun a b i y => by rw [map_mul, mul_smul, a, b, map_mul, mul_smul]
      inv_mem' := fun a i y => by rw [map_inv, map_inv, eq_inv_smul_iff, ← a, smul_inv_smul] }
  have c : Continuous (cenHom 𝔰) := continuous_finset_prod _ fun v _ => (𝔰.X.inc v).continuous.comp
    ((Continuous.units_map (ArtinSoluble.L.Vec.ofUnramifiedQuadraticIntegers (F v)).toMonoidHom (continuous_subtype_val.subtype_mk _)).comp (continuous_apply v))
  have := H.quotient_finite_of_isOpen <| H.isOpen_of_mem_nhds (g := 1) <|
    ((c.tendsto' 1 1 (map_one _)).eventually (e.and (eventually_all.2 fun i => eventually_central 𝔰 (isLev_of 𝔰 hS) (mem i)))).mono fun u ⟨a, b⟩ i y =>
      eq_inv_smul_iff.2 (ι.inj ((ι.e.map_mul (χ _) _).trans ((congrArg (· * _) a).trans (b i y))))
  exact ⟨H, ω, Subgroup.finiteIndex_of_finite_quotient, fun _ => id⟩

set_option maxHeartbeats 600000 in
theorem IsEuler.vals [IsWittCompatible p O] {A} (E : IsEuler S (alg 𝔰 S 𝒱 w) A s x r (ι.e ∘ h ·)) (X : Side p K) {χ ψ : (Af K)ˣ →* O} (hχ : HasWt 𝔰 χ w) (hψ : HasWt 𝔰 ψ w')
    (hk : IsHeckeCharacterUnramifiedOff S ψ) (lop : IsCriticalRigidDominant 𝒱 (w' + w) 𝔰.s) (H : Subgroup (P → (Z2 p)ˣ)) [H.FiniteIndex] (root : ∃ z : O, IsPrimitiveRoot z H.index) (ω : (P → (Z2 p)ˣ) →* Oˣ)
    (cen : ∀ u ∈ H, ∀ i y, h i ((cenHom 𝔰 u).val • y) = ω u * h i y) {m : J → O} (m0 : m ≠ 0) {a : Pl K → ℕ → O}
    (eig : ∀ v ∉ S, A v 0 = 1 ∧ ∀ n, A v n *ᵥ (ι.e ∘ m) = ι.e (a v n) • (ι.e ∘ m)) (rg : ∀ v ∉ S, ∀ n, ι.e (a v n) ∈ Q.ι.range) (rg' : ∀ v ∉ S, ι.e (ψ (unif v)) ∈ Q.ι.range)
    {ξ : M → (Af K)ˣ →* O} (tame : ∀ q, IsTame S (wild (p * 𝔰.j) K) (ξ q)) (ad : ∀ q, IsAdic ⇑(ψ * ξ q)) {θ : M → 𝕆 O}
    (eq : ∀ q j, m j • θ q = ∑ i ∈ s j, theta 𝔰 S ⇑(ψ * ξ q) (x i) (r i) (h i)) :
    Vals (fun q t => Q.ι (lval fun v : {v // v ∉ S} => invFun Q.ι (factor N (fun v n => ψ (unif v) ^ n * a v n) (ξ q) t.2 v))) θ := by
  have := ι.inj.isDomain
  have := ι.e.charZero
  have lev := isLev_of 𝔰 hS
  obtain ⟨κ, B, _, _, z, c, ω', n, n0, sp⟩ := exists_split H ω root
  have sp i (y : Mat K N N) := sp (fun u => h i ((cenHom 𝔰 u).val • y)) fun u m z => by rw [map_mul, Units.val_mul, mul_smul, cen u m]
  simp only [(cenHom 𝔰).map_mul, (cenHom 𝔰).map_one, Units.val_mul, Units.val_one, mul_smul, one_smul] at sp
  obtain ⟨g, hg⟩ : ∃ g : κ → I → Mat K N N → O, ∀ k i y, ∑ b, c k b * h i ((cenHom 𝔰 (z b)).val • y) = g k i y := ⟨_, fun _ _ _ => rfl⟩
  simp only [hg] at sp
  have E₁ k : IsEuler S (alg 𝔰 S 𝒱 w) A s x r (ι.e ∘ g k ·) := by
    refine (congrArg _ (funext₂ fun i y => ?_)).mp (IsEuler.sum (fun b => E.central (z := 𝔰.cen (z b))
      (fun v hv => by rw [← part_cen, valuation_part, if_neg fun m => hv (lev.2 m)]) (central_mem 𝔰 _)) .univ fun b => ι.e (c k b))
    simp only [Function.comp, ← hg, map_sum ι.e, ι.e.map_mul, Finset.sum_apply]; rfl
  have wt := hψ.mul hχ
  refine vals_central 𝔰 X hS lop (fun v => (ψ * χ).toHomUnits.comp (𝔰.X.inc v).toMonoidHom) (fun v u => Ideal.Quotient.eq.1 (wt.1 _))
    (fun v => (((𝔰.X.inc v).continuous.tendsto' 1 1 (𝔰.X.inc v).map_one).eventually wt.2).mono fun u e => e.trans (congrArg _ (LocallyAlgebraicSpan.algCharacter_inc 𝔰 v u)))
    (h := fun k i y => ψ (cl S (x i) y) * g k i y) (A := fun v n => ι.e (ψ (unif v)) ^ n • A v n) (s := s) (x := x) (r := r) (fun k => ?_)
    (fun k => (ψ.toHomUnits.comp (part S)).comp (cenHom 𝔰)⁻¹ ^ N * ω' k) (fun k i u y => ?_) (smul_ne_zero n0 m0) (fun v hv => ⟨?_, fun i => ?_⟩)
    (fun v hv i => ?_) tame fun q j => ?_
  · exact (congrArg _ (funext₂ fun i y => ι.e.map_mul _ _)).mpr ((E₁ k).twist lev.1 _ (hk.map ι.e).1 (hk.map ι.e).2 fun x h m => twist_mem 𝔰 lev m hψ.2 x)
  · refine (cl_central lev.1 ψ (h := g k i) (fun y n => invOn_of_ne ((E₁ k).mem i) ((map_ne_zero_iff _ ι.inj).2 n)) _ (cenHom 𝔰 u) y).trans ?_
    rw [(sp i y).1, mul_mul_mul_comm]; rfl
  · rw [(eig v hv).1, pow_zero, one_smul]
  · rw [show ι.e ∘ (n • m) = ι.e n • (ι.e ∘ m) from funext fun _ => ι.e.map_mul .., mulVec_smul, smul_mulVec, (eig v hv).2, ι.e.map_mul, ι.e.map_pow]; module
  · rw [ι.e.map_mul, ι.e.map_pow]; exact mul_mem (pow_mem (rg' v hv) _) (rg v hv i)
  rw [Pi.smul_apply, smul_assoc, eq, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a := (pre_sum 𝔰 (fun k => isCts_theta hS ((E₁ k).mem i) (ad q) (x i)) .univ (fun _ => 1) (r i)).2
  have b := (pre_sum 𝔰 (fun _ => isCts_theta hS (E.mem i) (ad q) (x i)) {()} (fun _ => n) (r i)).2
  simp only [one_smul, ← Finset.sum_smul, ← Finset.mul_sum, sp] at a
  simp only [Finset.sum_singleton, smul_smul, mul_left_comm n] at b
  refine .trans ?_ (a.symm.trans b)
  simp only [theta, MonoidHom.mul_apply, mul_assoc, mul_left_comm (ξ q _)]

variable {𝔰} in
theorem Occurs.vals [Algebra ℤ_[p] O] [IsWittCompatible p O] {X : Side p K} {w : P → ℤ} {δ : Fin N → (Af K)ˣ →* Oˣ} {a θ} (occ : Occurs 𝔰 X T S δ a θ) (lev : IsLev p T) (le : T ⊆ S)
    (cls : IsClassical 𝔰 X T δ 𝒱 w)  (rg : ∀ v ∉ S, ∀ n, ι.e (a v n) ∈ Q.ι.range) :
    ∃ m ≠ 0, ∀ (O' : Type) [CommRing O'] [ArtinSoluble.CA.IsCNL O'] [ArtinSoluble.PComplete p O'] [ι' : Ints p O'] (f : O →+* O') [IsLocalHom f], ι'.e.comp f = ι.e →
      (∃ z : O', IsPrimitiveRoot z m) → ∀ (ψ : (Af K)ˣ →* O') w', HasWt 𝔰 ψ w' → IsHeckeCharacterUnramifiedOff S ψ → IsCriticalRigidDominant 𝒱 (w' + (w ·.1)) 𝔰.s → (∀ v ∉ S, ι'.e (ψ (unif v)) ∈ Q.ι.range) →
      ∀ (M : Type) (ξ : M → (Af K)ˣ →* O') (t : M → 𝕆 O'), (∀ q, IsTame S (wild (p * 𝔰.j) K) (ξ q)) → (∀ q, Approx S θ f ⇑(ψ * ξ q) (t q)) →
        Vals (fun q t => Q.ι (lval fun v : {v // v ∉ S} => invFun Q.ι (factor N (fun v n => ψ (unif v) ^ n * f (a v n)) (ξ q) t.2 v))) t := by
  obtain ⟨I, J, _, _, A, m, s, x, r, h, m0, eig, E, eq⟩ := occ.exists_euler hS lev le cls
  obtain ⟨H, ω, fi, cen⟩ := exists_centre 𝔰 hS X E.mem
  refine ⟨_, fi.1, fun O' _ _ _ ι' f _ he root ψ w' hψ hk lop rg' M ξ t tame ap => ?_⟩
  have he a : ι'.e (f a) = ι.e a := DFunLike.congr_fun he a
  let _ := (f.comp (algebraMap (Witt p) O)).toAlgebra
  have : IsWittCompatible p O' := ⟨fun x => (he _).trans (IsWittCompatible.eq x)⟩
  obtain ⟨χ, hχ⟩ := exists_hasWt 𝔰 O' X w
  refine IsEuler.vals 𝔰 hS (h := (f ∘ h ·)) (A := fun v n => (A v n).map ι.e) (by simpa only [comp_def, he] using E) X hχ hψ hk lop H root ((Units.map f.toMonoidHom).comp ω)
    (fun u m i y => (congrArg f (cen u m i y)).trans (f.map_mul ..)) (m := f ∘ m) (fun z => m0 (funext fun j => ι.inj ?_)) (fun v hv => ⟨?_, fun n => funext fun j => ?_⟩)
    (by simpa only [he] using rg) rg' tame (fun q => (ap q).isAdic) fun q j => (ap q).eq 𝔰 hS he (fun _ => rfl) E.mem (eq j)
  · simpa [he] using congrArg ι'.e (congrFun z j)
  · simp [(eig v hv).1]
  · simpa [he, RingHom.map_mulVec, comp_def] using congrArg ι.e (congrFun ((eig v hv).2 n) j)

end ArtinAllFields.EF.Op.EulerCycleRatio
