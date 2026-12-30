import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.PairMorphismsTransfer
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.LevelDescentCohomology
variable {T Γ : Type} [CommRing T] [Group Γ]

theorem coh_congr {A B : Rep T Γ} (φ ψ : EquivariantRepMap (MonoidHom.id Γ) A B) (h : φ.l = ψ.l) (n : ℕ)
    (x : groupCohomology A n) : φ.coh n x = ψ.coh n x := by
  obtain ⟨l, h1⟩ := φ
  obtain ⟨l', h2⟩ := ψ
  cases h
  rfl

def addRepMap {A B : Rep T Γ} (φ ψ : EquivariantRepMap (MonoidHom.id Γ) A B) : EquivariantRepMap (MonoidHom.id Γ) A B :=
  ⟨φ.l + ψ.l, fun g x => by simp only [LinearMap.add_apply, φ.h, ψ.h, map_add]⟩

theorem coh_add {A B : Rep T Γ} (φ ψ : EquivariantRepMap (MonoidHom.id Γ) A B) (n : ℕ) (x : groupCohomology A n) :
    (addRepMap φ ψ).coh n x = φ.coh n x + ψ.coh n x := by
  have h1 : cochainsMap (MonoidHom.id Γ) (addRepMap φ ψ).hom =
      cochainsMap (MonoidHom.id Γ) φ.hom + cochainsMap (MonoidHom.id Γ) ψ.hom := by
    ext i y z
    rfl
  have h2 := HomologicalComplex.homologyMap_add (cochainsMap (MonoidHom.id Γ) φ.hom)
    (cochainsMap (MonoidHom.id Γ) ψ.hom) n
  rw [← h1] at h2
  exact congr($(h2).hom x)

def zeroM (A B : Rep T Γ) : EquivariantRepMap (MonoidHom.id Γ) A B := ⟨0, fun g x => by simp⟩

theorem coh_zero {A B : Rep T Γ} (n : ℕ) (x : groupCohomology A n) : (zeroM A B).coh n x = 0 := by
  have h1 : cochainsMap (MonoidHom.id Γ) (zeroM A B).hom = 0 := by
    ext i y z
    rfl
  have h2 : HomologicalComplex.homologyMap (cochainsMap (MonoidHom.id Γ) (zeroM A B).hom) n = 0 := by
    rw [h1, HomologicalComplex.homologyMap_zero]
  exact congr($(h2).hom x)

def sumRepMap {A B : Rep T Γ} {X : Type} (s : Finset X) (φ : X → EquivariantRepMap (MonoidHom.id Γ) A B) :
    EquivariantRepMap (MonoidHom.id Γ) A B :=
  ⟨∑ i ∈ s, (φ i).l, fun g x => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (φ i).h g x⟩

theorem coh_sumRepMap {A B : Rep T Γ} {X : Type} (s : Finset X) (φ : X → EquivariantRepMap (MonoidHom.id Γ) A B) (n : ℕ)
    (x : groupCohomology A n) : (sumRepMap s φ).coh n x = ∑ i ∈ s, (φ i).coh n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← coh_zero (B := B) n x]
    exact coh_congr _ _ (by simp [sumRepMap, zeroM]) n x
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, ← coh_add]
    exact coh_congr _ _ (by simp [sumRepMap, addRepMap, Finset.sum_insert ha]) n x

def ptRho (X : Type) (V : Rep T Γ) : Representation T Γ (X → V.V) where
  toFun γ := LinearMap.pi fun x => V.ρ γ ∘ₗ LinearMap.proj x
  map_one' := by ext f x; simp
  map_mul' a b := by ext f x; simp

abbrev ptRep (X : Type) (V : Rep T Γ) : Rep T Γ := Rep.of (ptRho X V)

@[simp] theorem ptRho_apply (X : Type) (V : Rep T Γ) (g : Γ) (f : X → V.V) (x : X) :
    ptRho X V g f x = V.ρ g (f x) := rfl

def singleInclusion (X : Type) [DecidableEq X] (V : Rep T Γ) (x : X) : EquivariantRepMap (MonoidHom.id Γ) V (ptRep X V) :=
  ⟨LinearMap.single T (fun _ => V.V) x, fun g v => by
    funext y
    by_cases h : y = x
    · subst h; simp
    · simp [Pi.single_apply, h]⟩

def projM (X : Type) (V : Rep T Γ) (x : X) : EquivariantRepMap (MonoidHom.id Γ) (ptRep X V) V :=
  ⟨LinearMap.proj x, fun _ _ => rfl⟩

def singleProjector (X : Type) [DecidableEq X] (V : Rep T Γ) (x : X) : EquivariantRepMap (MonoidHom.id Γ) (ptRep X V) (ptRep X V) :=
  ⟨LinearMap.single T (fun _ => V.V) x ∘ₗ LinearMap.proj x, fun g f => by
    funext y
    by_cases h : y = x
    · subst h; simp
    · simp [Pi.single_apply, h]⟩

def IsControlledBy (V C : Rep T Γ) : Prop := ∃ (X : Type) (_ : Finite X) (p : X → EquivariantRepMap (MonoidHom.id Γ) C V),
  ∀ n (x : groupCohomology C n), (∀ i, (p i).coh n x = 0) → x = 0

theorem isControlledBy_ptRep (X : Type) [Finite X] (V : Rep T Γ) : IsControlledBy V (ptRep X V) := by
  classical
  haveI := Fintype.ofFinite X
  refine ⟨X, inferInstance, projM X V, fun n x hx => ?_⟩
  have h1 : (sumRepMap Finset.univ (singleProjector X V)).coh n x = x := by
    refine coh_id _ (fun _ => rfl) (fun f => ?_) n x
    funext y
    simp [sumRepMap, singleProjector, Finset.sum_apply, Pi.single_apply]
  rw [← h1, coh_sumRepMap]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 := coh_comp (projM X V i) (singleInclusion X V i) (singleProjector X V i) (fun _ => rfl) (fun _ => rfl) n x
  rw [← h2, hx i, map_zero]

theorem smul_cohomology_eq_zero_of_isControlledBy {V C : Rep T Γ} (hC : IsControlledBy V C) (n : ℕ) (t : T) (ht : ∀ y : groupCohomology V n, t • y = 0)
    (x : groupCohomology C n) : t • x = 0 := by
  obtain ⟨X, _, p, hp⟩ := hC
  exact hp n _ fun i => by rw [map_smul, ht]

theorem dies_groupCohomology_of_isControlledBy {V C : Rep T Γ} (hC : IsControlledBy V C) (𝔪 : Ideal T) (n : ℕ) (h : LocalisationVanishes 𝔪 (groupCohomology V n)) :
    LocalisationVanishes 𝔪 (groupCohomology C n) := by
  obtain ⟨t, ht, k⟩ := h
  exact ⟨t, ht, smul_cohomology_eq_zero_of_isControlledBy hC n t k⟩

theorem finite_cohomology_of_isControlledBy {V C : Rep T Γ} (hC : IsControlledBy V C) (n : ℕ) (h : Finite (groupCohomology V n)) :
    Finite (groupCohomology C n) := by
  obtain ⟨X, _, p, hp⟩ := hC
  refine Finite.of_injective (fun x i => (p i).coh n x) fun x y hxy => ?_
  have := hp n (x - y) fun i => by rw [map_sub, sub_eq_zero]; exact congrFun hxy i
  exact sub_eq_zero.1 this

theorem inj0 {A B C : Rep T Γ} (E : RepShortExact A B C) : Function.Injective (E.i.coh 0) := by
  intro x y hxy
  apply cohomologyZeroIncl_injective
  apply E.inj
  rw [← cohomologyZeroIncl_coh, ← cohomologyZeroIncl_coh, hxy]

theorem fin_mid {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module T A] [Module T B]
    [Module T C] (f : A →ₗ[T] B) (g : B →ₗ[T] C) (hfg : Function.Exact f g) [Finite A] [Finite C] : Finite B := by
  classical
  let s : C → B := Function.invFun g
  have hs : ∀ b, g (s (g b)) = g b := fun b => Function.invFun_eq (f := g) ⟨b, rfl⟩
  have hk : ∀ b, ∃ a, f a = b - s (g b) := fun b => (hfg _).1 (by rw [map_sub, hs, sub_self])
  refine Finite.of_injective (fun b => (g b, Function.invFun f (b - s (g b)))) fun b b' hbb => ?_
  simp only [Prod.mk.injEq] at hbb
  have e1 := Function.invFun_eq (hk b)
  have e2 := Function.invFun_eq (hk b')
  rw [hbb.2, e2, hbb.1] at e1
  exact (sub_left_inj.1 e1).symm

variable {A C : ℕ → Rep T Γ} (E : ∀ i, RepShortExact (A i) (C i) (A (i + 1)))
include E

theorem shift_kill (I : Ideal T) (n : ℕ) (hC : ∀ i, ∀ j ≤ n, ∀ t ∈ I, ∀ x : groupCohomology (C i) j, t • x = 0) :
    ∀ m ≤ n, ∀ i, ∀ t ∈ I ^ (m + 1), ∀ x : groupCohomology (A i) m, t • x = 0 := by
  intro m
  induction m with
  | zero =>
    intro hm i t ht x
    rw [zero_add, pow_one] at ht
    apply inj0 (E i)
    rw [map_smul, hC i 0 hm t ht, map_zero]
  | succ m ih =>
    intro hm i
    suffices I ^ (m + 1 + 1) ≤ Module.annihilator T (groupCohomology (A i) (m + 1)) from
      fun t ht x => Module.mem_annihilator.1 (this ht) x
    rw [pow_succ]
    refine Ideal.mul_le.2 fun s hs u hu => Module.mem_annihilator.2 fun x => ?_
    obtain ⟨y, hy⟩ := ((E i).ex1 m (u • x)).1 (by rw [map_smul, hC i (m + 1) hm u hu, ])
    rw [mul_smul, ← hy, ← map_smul, ih (by omega) (i + 1) s hs y, map_zero]

theorem dies_groupCohomology_of_dimension_shift (𝔪 : Ideal T) (h𝔪 : 𝔪.IsPrime) (q : ℕ) (hC : ∀ i, ∀ j ≤ q, LocalisationVanishes 𝔪 (groupCohomology (C i) j)) :
    ∀ m ≤ q, ∀ i, LocalisationVanishes 𝔪 (groupCohomology (A i) m) := by
  intro m
  induction m with
  | zero =>
    intro hm i
    obtain ⟨t, ht, k⟩ := hC i 0 hm
    exact ⟨t, ht, fun x => inj0 (E i) (by rw [map_smul, k, map_zero])⟩
  | succ m ih =>
    intro hm i
    obtain ⟨t1, h1, k1⟩ := ih (by omega) (i + 1)
    obtain ⟨t2, h2, k2⟩ := hC i (m + 1) hm
    refine ⟨t1 * t2, fun h => (h𝔪.mem_or_mem h).elim h1 h2, fun x => ?_⟩
    obtain ⟨y, hy⟩ := ((E i).ex1 m (t2 • x)).1 (by rw [map_smul, k2])
    rw [mul_smul, ← hy, ← map_smul, k1, map_zero]

theorem shift_fin (q : ℕ) (hC : ∀ i, ∀ j ≤ q, Finite (groupCohomology (C i) j)) :
    ∀ m ≤ q, ∀ i, Finite (groupCohomology (A i) m) := by
  intro m
  induction m with
  | zero =>
    intro hm i
    have := hC i 0 hm
    exact Finite.of_injective _ (inj0 (E i))
  | succ m ih =>
    intro hm i
    have := hC i (m + 1) hm
    have := ih (by omega) (i + 1)
    exact fin_mid _ _ ((E i).ex1 m)

end ArithmeticGroupCohomology.LevelDescentCohomology
end
end
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.LevelDescentCohomology
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
  {L L' : Level S 𝒢} (N : Type) [AddCommGroup N] [Module S N]

structure Datum (a : L.Act T) (a' : L'.Act T) : Prop where
  le : L'.K ≤ L.K
  chi : ∀ k : L'.K, (L'.χ k : S) = L.χ ⟨k.1, le k.2⟩
  op : ∀ t, a.op t = a'.op t
  com : ∀ t (k : L.K), a'.op t * MonoidAlgebra.single k.1 1 - MonoidAlgebra.single k.1 1 * a'.op t ∈ L'.ideal

variable {a : L.Act T} {a' : L'.Act T} [hn : (L'.K.subgroupOf L.K).Normal]

def twistedRightTranslate (k : L.K) (f : 𝒢 → N) : 𝒢 → N := fun g => ((L.χ k)⁻¹ : Sˣ).val • f (g * k)

variable {N}

theorem twistedRightTranslate_eq_smul_transl (k : L.K) (f : 𝒢 → N) :
    twistedRightTranslate N k f = ((L.χ k)⁻¹ : Sˣ).val • transl N (MonoidAlgebra.single k.1 (1 : S)) f := by
  funext g
  simp [twistedRightTranslate, transl_single]

theorem twistedRightTranslate_mem (D : Datum a a') (k : L.K) {f : 𝒢 → N} (hf : f ∈ L'.sub N) : twistedRightTranslate N k f ∈ L'.sub N := by
  intro k' g
  let k2 : L.K := ⟨k'.1, D.le k'.2⟩
  have hm : (k⁻¹ * k2 * k : L.K) ∈ L'.K.subgroupOf L.K := by
    have h0 : k2 ∈ L'.K.subgroupOf L.K := Subgroup.mem_subgroupOf.2 k'.2
    simpa using hn.conj_mem k2 h0 k⁻¹
  let k3 : L'.K := ⟨((k⁻¹ * k2 * k : L.K) : 𝒢), Subgroup.mem_subgroupOf.1 hm⟩
  have e1 : g * (k' : 𝒢) * (k : 𝒢) = g * k * (k3 : 𝒢) := by simp [k3, k2, mul_assoc]
  have e2 : (L'.χ k3 : S) = L'.χ k' := by
    rw [D.chi, D.chi]
    show ((L.χ (k⁻¹ * k2 * k) : Sˣ) : S) = L.χ k2
    rw [map_mul, map_mul, map_inv, mul_comm ((L.χ k)⁻¹) (L.χ k2), mul_assoc, inv_mul_cancel, mul_one]
  simp only [twistedRightTranslate]
  rw [e1, hf k3, e2, smul_comm]

theorem twistedRightTranslate_eq_self (D : Datum a a') (k : L.K) (hk : k ∈ L'.K.subgroupOf L.K) {f : 𝒢 → N} (hf : f ∈ L'.sub N) :
    twistedRightTranslate N k f = f := by
  funext g
  have e : (L'.χ ⟨k.1, Subgroup.mem_subgroupOf.1 hk⟩ : S) = L.χ k := D.chi _
  simp only [twistedRightTranslate]
  rw [hf ⟨k.1, Subgroup.mem_subgroupOf.1 hk⟩ g, e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    one_smul]

theorem twistedRightTranslate_mul (k k' : L.K) (f : 𝒢 → N) : twistedRightTranslate N (k * k') f = twistedRightTranslate N k (twistedRightTranslate N k' f) := by
  funext g
  simp only [twistedRightTranslate, smul_smul, ← Units.val_mul, map_mul, mul_inv, Subgroup.coe_mul, mul_assoc]

theorem twistedRightTranslate_one (f : 𝒢 → N) : twistedRightTranslate N (1 : L.K) f = f := by
  funext g
  simp [twistedRightTranslate]

variable (N) in
def actF (D : Datum a a') (k : L.K) : Fn a' N →ₗ[T] Fn a' N where
  toFun f := ⟨twistedRightTranslate N k f.val, twistedRightTranslate_mem D k f.2⟩
  map_add' f f' := Fn.ext fun g => by
    show ((L.χ k)⁻¹ : Sˣ).val • (f.val (g * k) + f'.val (g * k)) = _
    exact smul_add _ _ _
  map_smul' t f := Fn.ext fun g => by
    show twistedRightTranslate N k (transl N (a'.op t) f.val) g = transl N (a'.op t) (twistedRightTranslate N k f.val) g
    rw [twistedRightTranslate_eq_smul_transl, twistedRightTranslate_eq_smul_transl, map_smul, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      Level.Act.congr N (D.com t k) (f := f.val) f.2]

theorem actF_val (D : Datum a a') (k : L.K) (f : Fn a' N) : (actF N D k f).val = twistedRightTranslate N k f.val := rfl

variable (N) in
def actHom (D : Datum a a') : L.K →* Module.End T (Fn a' N) where
  toFun := actF N D
  map_one' := LinearMap.ext fun f => Fn.ext fun g => by rw [actF_val, twistedRightTranslate_one]; rfl
  map_mul' k k' := LinearMap.ext fun f => Fn.ext fun g => by rw [actF_val, twistedRightTranslate_mul]; rfl

abbrev Delta (L L' : Level S 𝒢) [(L'.K.subgroupOf L.K).Normal] := L.K ⧸ L'.K.subgroupOf L.K

variable (N) in
def levelQuotientRep₃ (D : Datum a a') : Representation T (Delta L L') (Fn a' N) :=
  QuotientGroup.lift _ (actHom N D) fun k hk => (MonoidHom.mem_ker).2 <|
    LinearMap.ext fun f => Fn.ext fun g => by
      exact congrFun (twistedRightTranslate_eq_self D k hk f.2) g

theorem levelQuotientRep_mk (D : Datum a a') (k : L.K) (f : Fn a' N) : (levelQuotientRep₃ N D (k : Delta L L') f).val = twistedRightTranslate N k f.val := rfl

variable (N) in
abbrev repD (D : Datum a a') : Rep T (Delta L L') := Rep.of (levelQuotientRep₃ N D)

theorem levelQuotientRep_rho_comm (D : Datum a a') (ι : Γ →* 𝒢) (y : Delta L L') (γ : Γ) (f : Fn a' N) :
    levelQuotientRep₃ N D y (Fn.rho a' N ι γ f) = Fn.rho a' N ι γ (levelQuotientRep₃ N D y f) := by
  induction y using QuotientGroup.induction_on with
  | H k =>
    refine Fn.ext fun g => ?_
    show twistedRightTranslate N k (fun g => f.val ((ι γ)⁻¹ * g)) g = twistedRightTranslate N k f.val ((ι γ)⁻¹ * g)
    simp [twistedRightTranslate, mul_assoc]

theorem val_sum {ι' : Type} (s : Finset ι') (F : ι' → Fn a' N) (g : 𝒢) :
    (∑ i ∈ s, F i).val g = ∑ i ∈ s, (F i).val g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]; rfl

def corr (g : 𝒢) : L.K := ⟨(g : 𝒢 ⧸ L.K).out⁻¹ * g, QuotientGroup.eq.1 (Quotient.out_eq _)⟩

theorem cosetRepCorrection_mul (g : 𝒢) (k : L.K) : corr (L := L) (g * k) = corr g * k := by
  have h : ((g * k : 𝒢) : 𝒢 ⧸ L.K) = g := QuotientGroup.mk_mul_of_mem g k.2
  apply Subtype.ext
  simp [corr, h, mul_assoc]

end ArithmeticGroupCohomology.LevelDescentCohomology
end
end
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.LevelDescentCohomology
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
  {L L' : Level S 𝒢} (N : Type) [AddCommGroup N] [Module S N]
  {a : L.Act T} {a' : L'.Act T} [hn : (L'.K.subgroupOf L.K).Normal] [Fintype (Delta L L')]

open Classical in
def splitP (D : Datum a a') : Fn a' N →+ Fn a' N where
  toFun f := ⟨fun g => if ((corr (L := L) g : L.K) : Delta L L') = 1 then f.val g else 0, fun k' g => by
    let k2 : L.K := ⟨k'.1, D.le k'.2⟩
    have e : corr (L := L) (g * k') = corr g * k2 := cosetRepCorrection_mul g k2
    have e2 : ((corr (L := L) g * k2 : L.K) : Delta L L') = (corr (L := L) g : L.K) :=
      QuotientGroup.mk_mul_of_mem _ (Subgroup.mem_subgroupOf.2 k'.2)
    show (if _ then _ else _) = _ • (if _ then _ else _)
    rw [e, e2]
    split_ifs
    · exact f.2 k' g
    · exact (smul_zero _).symm⟩
  map_zero' := Fn.ext fun g => by show (if _ then _ else _) = (0 : N); split_ifs <;> rfl
  map_add' f f' := Fn.ext fun g => by
    show (if _ then f.val g + f'.val g else 0) = (if _ then f.val g else 0) + (if _ then f'.val g else 0)
    split_ifs <;> simp

variable {N}

open Classical in
theorem splitP_val (D : Datum a a') (f : Fn a' N) (g : 𝒢) :
    (splitP N D f).val g = if ((corr (L := L) g : L.K) : Delta L L') = 1 then f.val g else 0 := rfl

open Classical in
theorem term_val (D : Datum a a') (y : Delta L L') (v : Fn a' N) (g : 𝒢) :
    (levelQuotientRep₃ N D y⁻¹ (splitP N D (levelQuotientRep₃ N D y v))).val g =
      if ((corr (L := L) g : L.K) : Delta L L') = y then v.val g else 0 := by
  induction y using QuotientGroup.induction_on with
  | H k =>
    rw [← QuotientGroup.mk_inv, levelQuotientRep_mk]
    show ((L.χ k⁻¹)⁻¹ : Sˣ).val • (splitP N D (levelQuotientRep₃ N D (k : Delta L L') v)).val (g * ↑k⁻¹) = _
    rw [splitP_val, cosetRepCorrection_mul g k⁻¹, levelQuotientRep_mk]
    have e2 : ((corr (L := L) g * k⁻¹ : L.K) : Delta L L') = 1 ↔ ((corr (L := L) g : L.K) : Delta L L') = k := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one]
    by_cases h : ((corr (L := L) g : L.K) : Delta L L') = k
    · rw [if_pos (e2.2 h), if_pos h]
      simp only [twistedRightTranslate, smul_smul, ← Units.val_mul, map_inv, inv_inv, mul_inv_cancel, Units.val_one, one_smul]
      simp [mul_assoc]
    · rw [if_neg (mt e2.1 h), if_neg h, smul_zero]

open Classical in
theorem split_id (D : Datum a a') (v : Fn a' N) :
    ∑ y : Delta L L', levelQuotientRep₃ N D y⁻¹ (splitP N D (levelQuotientRep₃ N D y v)) = v := Fn.ext fun g => by
  rw [val_sum]
  simp only [term_val]
  rw [Finset.sum_ite_eq]
  simp

theorem splitP_neg_one_pow_smul (D : Datum a a') (m : ℕ) (x : Fn a' N) :
    splitP N D ((-1 : T) ^ m • x) = (-1 : T) ^ m • splitP N D x := by
  rcases neg_one_pow_eq_or T m with h | h <;> simp [h]

def hmap (D : Datum a a') (n : ℕ) (f : (Fin (n + 1) → Delta L L') → Fn a' N) : (Fin n → Delta L L') → Fn a' N :=
  fun g => ∑ y : Delta L L', levelQuotientRep₃ N D y⁻¹ (splitP N D (f (Fin.cons y g)))

theorem d_cons (D : Datum a a') (n : ℕ) (f : (Fin (n + 1) → Delta L L') → Fn a' N) (y : Delta L L')
    (g : Fin (n + 1) → Delta L L') :
    (inhomogeneousCochains.d (repD N D) (n + 1)).hom f (Fin.cons y g) = levelQuotientRep₃ N D y (f g) -
      f (Fin.cons (y * g 0) fun i => g i.succ) -
      ∑ j : Fin (n + 1), (-1 : T) ^ ((j : ℕ) + 1) • f (Fin.cons y (Fin.contractNth j (· * ·) g)) := by
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_succ, contract_zero]
  simp only [Fin.cons_zero, Fin.cons_succ, contract_succ, Fin.val_zero, Fin.val_succ, zero_add, pow_one,
    neg_one_smul, pow_succ _ ((_ : ℕ) + 1), mul_neg_one, neg_smul, Finset.sum_neg_distrib, one_smul]
  rw [sub_sub, sub_eq_add_neg _ (_ + _), neg_add]

theorem d_homotopy_add_homotopy_d (D : Datum a a') (n : ℕ) (f : (Fin (n + 1) → Delta L L') → Fn a' N) :
    (inhomogeneousCochains.d (repD N D) n).hom (hmap D n f) +
      hmap D (n + 1) ((inhomogeneousCochains.d (repD N D) (n + 1)).hom f) = f := by
  funext g
  let F : Delta L L' → Fn a' N := fun y => levelQuotientRep₃ N D y⁻¹ (splitP N D (f (Fin.cons y fun i => g i.succ)))
  have T2 : ∑ y : Delta L L', levelQuotientRep₃ N D y⁻¹ (splitP N D (f (Fin.cons (y * g 0) fun i => g i.succ))) =
      levelQuotientRep₃ N D (g 0) (hmap D n f fun i => g i.succ) := by
    calc _ = ∑ y : Delta L L', levelQuotientRep₃ N D (g 0) (F (y * g 0)) := Finset.sum_congr rfl fun y _ => by
          simp only [F]
          rw [← Module.End.mul_apply, ← map_mul]
          congr 2
          group
      _ = levelQuotientRep₃ N D (g 0) (∑ y : Delta L L', F (Equiv.mulRight (g 0) y)) := (map_sum _ _ _).symm
      _ = _ := by rw [Equiv.sum_comp (Equiv.mulRight (g 0)) F]; rfl
  have T3 : ∑ y : Delta L L', levelQuotientRep₃ N D y⁻¹ (splitP N D (∑ j : Fin (n + 1),
      (-1 : T) ^ ((j : ℕ) + 1) • f (Fin.cons y (Fin.contractNth j (· * ·) g)))) =
      ∑ j : Fin (n + 1), (-1 : T) ^ ((j : ℕ) + 1) • hmap D n f (Fin.contractNth j (· * ·) g) := by
    simp only [map_sum, splitP_neg_one_pow_smul, map_smul, hmap, Finset.smul_sum]
    exact Finset.sum_comm
  have hs : ∑ y : Delta L L', levelQuotientRep₃ N D y⁻¹
      (splitP N D ((inhomogeneousCochains.d (repD N D) (n + 1)).hom f (Fin.cons y g))) =
      f g - levelQuotientRep₃ N D (g 0) (hmap D n f fun i => g i.succ) -
        ∑ j : Fin (n + 1), (-1 : T) ^ ((j : ℕ) + 1) • hmap D n f (Fin.contractNth j (· * ·) g) := by
    rw [Finset.sum_congr rfl fun y _ => by rw [d_cons, map_sub, map_sub, map_sub, map_sub],
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, split_id, T2, T3]
  show (inhomogeneousCochains.d (repD N D) n).hom (hmap D n f) g + ∑ y : Delta L L', levelQuotientRep₃ N D y⁻¹
    (splitP N D ((inhomogeneousCochains.d (repD N D) (n + 1)).hom f (Fin.cons y g))) = f g
  rw [hs, inhomogeneousCochains.d_hom_apply]
  show levelQuotientRep₃ N D (g 0) (hmap D n f fun i => g i.succ) + _ + _ = _
  abel

end ArithmeticGroupCohomology.LevelDescentCohomology
end
end
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.LevelDescentCohomology
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
  {L L' : Level S 𝒢} {N : Type} [AddCommGroup N] [Module S N]
  {a : L.Act T} {a' : L'.Act T} [hn : (L'.K.subgroupOf L.K).Normal] [Fintype (Delta L L')]

def subRep (A : Rep T Γ) (P : Submodule T A.V) (hP : ∀ g x, x ∈ P → A.ρ g x ∈ P) : Rep T Γ :=
  Rep.of (k := T) (G := Γ) (X := P)
  { toFun := fun g => (A.ρ g).restrict fun x hx => hP g x hx
    map_one' := by ext x; simp
    map_mul' := fun g h => by ext x; simp }

variable (N) (ι : Γ →* 𝒢) (D : Datum a a')

abbrev levelCochainRep (_D : Datum a a') (n : ℕ) : Rep T Γ := ptRep (Fin n → Delta L L') (coef a' N ι)

def levelCochainDiff (n : ℕ) : EquivariantRepMap (MonoidHom.id Γ) (levelCochainRep N ι D n) (levelCochainRep N ι D (n + 1)) :=
  ⟨(inhomogeneousCochains.d (repD N D) n).hom, fun γ f => by
    funext g
    show (inhomogeneousCochains.d (repD N D) n).hom (fun x => Fn.rho a' N ι γ (f x)) g =
      Fn.rho a' N ι γ ((inhomogeneousCochains.d (repD N D) n).hom f g)
    simp only [inhomogeneousCochains.d_hom_apply, map_add, map_sum, map_smul]
    show levelQuotientRep₃ N D (g 0) (Fn.rho a' N ι γ _) + _ = Fn.rho a' N ι γ (levelQuotientRep₃ N D (g 0) _) + _
    rw [levelQuotientRep_rho_comm]⟩

theorem levelCochainDiff_levelCochainDiff (n : ℕ) (f : (Fin n → Delta L L') → Fn a' N) :
    (levelCochainDiff N ι D (n + 1)).l ((levelCochainDiff N ι D n).l f) = 0 := by
  have := inhomogeneousCochains.d_comp_d (A := repD N D) n
  exact congr($(this).hom f)

abbrev groupCocyclesSubrep (n : ℕ) : Rep T Γ :=
  subRep (levelCochainRep N ι D n) (LinearMap.ker (levelCochainDiff N ι D n).l) fun γ x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    exact ((levelCochainDiff N ι D n).h γ x).trans (by rw [hx, map_zero])

theorem cochainMap_zero (n : ℕ) : hmap D n (0 : (Fin (n + 1) → Delta L L') → Fn a' N) = 0 := by
  funext g
  simp [hmap]

theorem levelCochainDiff_hmap_of_cocycle (n : ℕ) (z : (Fin (n + 1) → Delta L L') → Fn a' N) (hz : (levelCochainDiff N ι D (n + 1)).l z = 0) :
    (levelCochainDiff N ι D n).l (hmap D n z) = z := by
  have := d_homotopy_add_homotopy_d D n z
  have hz' : (inhomogeneousCochains.d (repD N D) (n + 1)).hom z = 0 := hz
  rw [hz', cochainMap_zero, add_zero] at this
  exact this

def levelCochainDiffToCocycles (n : ℕ) : EquivariantRepMap (MonoidHom.id Γ) (levelCochainRep N ι D n) (groupCocyclesSubrep N ι D (n + 1)) :=
  ⟨LinearMap.codRestrict _ (levelCochainDiff N ι D n).l fun f => levelCochainDiff_levelCochainDiff N ι D n f, fun γ f => Subtype.ext ((levelCochainDiff N ι D n).h γ f)⟩

def levelCocycleIncl (n : ℕ) : EquivariantRepMap (MonoidHom.id Γ) (groupCocyclesSubrep N ι D n) (levelCochainRep N ι D n) :=
  ⟨Submodule.subtype _, fun _ _ => rfl⟩

def cocycleShortExactSucc (n : ℕ) : RepShortExact (groupCocyclesSubrep N ι D (n + 1)) (levelCochainRep N ι D (n + 1)) (groupCocyclesSubrep N ι D (n + 2)) where
  i := levelCocycleIncl N ι D (n + 1)
  p := levelCochainDiffToCocycles N ι D (n + 1)
  inj := Subtype.val_injective
  ex y := by
    constructor
    · intro hy
      exact ⟨⟨y, LinearMap.mem_ker.2 (congrArg Subtype.val hy)⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact Subtype.ext z.2
  surj z := ⟨hmap D (n + 1) z.1, Subtype.ext (levelCochainDiff_hmap_of_cocycle N ι D (n + 1) z.1 z.2)⟩

end ArithmeticGroupCohomology.LevelDescentCohomology
end
end
section
open CategoryTheory groupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology.LevelDescentCohomology
variable {S T Γ 𝒢 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢]
  {L L' : Level S 𝒢} {N : Type} [AddCommGroup N] [Module S N]
  {a : L.Act T} {a' : L'.Act T} [hn : (L'.K.subgroupOf L.K).Normal] [Fintype (Delta L L')]

theorem inv_mem {v : 𝒢 → N} (h : ∀ k : L.K, twistedRightTranslate N k v = v) : v ∈ L.sub N := fun k g => by
  have := congrFun (h k) g
  simp only [twistedRightTranslate] at this
  rw [← this, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

variable (N) (ι : Γ →* 𝒢) (D : Datum a a')

def levelInclusion₂ : Fn a N →ₗ[T] Fn a' N where
  toFun f := ⟨f.val, fun k' g => by
    have := f.2 ⟨k'.1, D.le k'.2⟩ g
    rw [D.chi]
    exact this⟩
  map_add' _ _ := rfl
  map_smul' t f := Fn.ext fun g => by
    show transl N (a.op t) f.val g = transl N (a'.op t) f.val g
    rw [D.op]

theorem levelInclusion_val (f : Fn a N) : (levelInclusion₂ N D f).val = f.val := rfl

theorem fix_emb (y : Delta L L') (f : Fn a N) : levelQuotientRep₃ N D y (levelInclusion₂ N D f) = levelInclusion₂ N D f := by
  induction y using QuotientGroup.induction_on with
  | H k =>
    refine Fn.ext fun g => ?_
    rw [levelQuotientRep_mk]
    show ((L.χ k)⁻¹ : Sˣ).val • f.val (g * k) = f.val g
    have e : f.val (g * k) = (L.χ k).val • f.val g := f.2 k g
    rw [e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem d0_apply (F : (Fin 0 → Delta L L') → Fn a' N) (g : Fin 1 → Delta L L') (x : Fin 0 → Delta L L') :
    (levelCochainDiff N ι D 0).l F g = levelQuotientRep₃ N D (g 0) (F x) - F x := by
  have e1 : ∀ z : Fin 0 → Delta L L', z = x := fun z => Subsingleton.elim z x
  show (inhomogeneousCochains.d (repD N D) 0).hom F g = _
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_one, e1 (fun i => g i.succ), e1 (Fin.contractNth _ _ _)]
  simp only [Fin.val_zero, zero_add, pow_one, neg_one_smul, sub_eq_add_neg]

def cocycleShortExactZero : RepShortExact (coef a N ι) (levelCochainRep N ι D 0) (groupCocyclesSubrep N ι D 1) where
  i := ⟨LinearMap.pi fun _ => levelInclusion₂ N D, fun _ _ => rfl⟩
  p := levelCochainDiffToCocycles N ι D 0
  inj f f' hff := by
    have := congrFun hff (fun i => i.elim0 : Fin 0 → Delta L L')
    exact Fn.ext (a := a) (N := N) fun g => congrArg (fun x : Fn a' N => x.val g) this
  ex y := by
    constructor
    · intro hy
      have hy' : (levelCochainDiff N ι D 0).l y = 0 := congrArg Subtype.val hy
      let x0 : Fin 0 → Delta L L' := fun i => i.elim0
      have hk : ∀ k : L.K, twistedRightTranslate N k (y x0).val = (y x0).val := fun k => by
        have := congrFun hy' (fun _ => (k : Delta L L'))
        rw [d0_apply N ι D y _ x0] at this
        have h2 : levelQuotientRep₃ N D (k : Delta L L') (y x0) - y x0 = 0 := this
        exact congrArg Fn.val (sub_eq_zero.1 h2)
      refine ⟨⟨(y x0).val, inv_mem hk⟩, funext fun x => Fn.ext (a := a') (N := N) fun g => ?_⟩
      rw [Subsingleton.elim x x0]
      rfl
    · rintro ⟨f, rfl⟩
      refine Subtype.ext (funext fun g => ?_)
      show (levelCochainDiff N ι D 0).l (fun _ => levelInclusion₂ N D f) g = 0
      rw [d0_apply N ι D _ g (fun i => i.elim0), fix_emb, sub_self]
  surj z := ⟨hmap D 0 z.1, Subtype.ext (levelCochainDiff_hmap_of_cocycle N ι D 0 z.1 z.2)⟩

def chainA : ℕ → Rep T Γ
  | 0 => coef a N ι
  | n + 1 => groupCocyclesSubrep N ι D (n + 1)

def chainE : ∀ i, RepShortExact (chainA N ι D i) (levelCochainRep N ι D i) (chainA N ι D (i + 1))
  | 0 => cocycleShortExactZero N ι D
  | n + 1 => cocycleShortExactSucc N ι D n

def levelInclusionRepMap : EquivariantRepMap (MonoidHom.id Γ) (coef a N ι) (coef a' N ι) := ⟨levelInclusion₂ N D, fun _ _ => rfl⟩

variable (u : Sˣ)

def levelAverage₂ : Fn a' N →ₗ[T] Fn a' N := algebraMap S T (u⁻¹ : Sˣ).val • ∑ y : Delta L L', levelQuotientRep₃ N D y

theorem levelAverage_apply (v : Fn a' N) :
    levelAverage₂ N D u v = algebraMap S T (u⁻¹ : Sˣ).val • ∑ y : Delta L L', levelQuotientRep₃ N D y v := by
  rw [levelAverage₂, LinearMap.smul_apply, LinearMap.sum_apply]

theorem twistedRightTranslate_levelAverage (k : L.K) (v : Fn a' N) : twistedRightTranslate N k (levelAverage₂ N D u v).val = (levelAverage₂ N D u v).val := by
  rw [← levelQuotientRep_mk D]
  congr 1
  rw [levelAverage_apply, map_smul, map_sum]
  congr 1
  have e : ∀ y : Delta L L', levelQuotientRep₃ N D (k : Delta L L') (levelQuotientRep₃ N D y v) = levelQuotientRep₃ N D ((k : Delta L L') * y) v :=
    fun y => by rw [map_mul]; rfl
  simp only [e]
  exact Equiv.sum_comp (Equiv.mulLeft (k : Delta L L')) (fun y => levelQuotientRep₃ N D y v)

theorem levelAverage_rho (γ : Γ) (v : Fn a' N) :
    levelAverage₂ N D u (Fn.rho a' N ι γ v) = Fn.rho a' N ι γ (levelAverage₂ N D u v) := by
  rw [levelAverage_apply, levelAverage_apply, map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun y _ => levelQuotientRep_rho_comm D ι y γ v

def levelAverageToInvariants : Fn a' N →ₗ[T] Fn a N where
  toFun v := ⟨(levelAverage₂ N D u v).val, inv_mem fun k => twistedRightTranslate_levelAverage N D u k v⟩
  map_add' v w := Fn.ext fun g => congrArg (fun x : Fn a' N => x.val g) (map_add (levelAverage₂ N D u) v w)
  map_smul' t v := Fn.ext fun g => by
    show (levelAverage₂ N D u (t • v)).val g = transl N (a.op t) (levelAverage₂ N D u v).val g
    rw [map_smul, D.op]
    rfl

def levelAverageRepMap : EquivariantRepMap (MonoidHom.id Γ) (coef a' N ι) (coef a N ι) :=
  ⟨levelAverageToInvariants N D u, fun γ v => Fn.ext (a := a) (N := N) fun g =>
    congrArg (fun x : Fn a' N => x.val g) (levelAverage_rho N ι D u γ v)⟩

theorem avg_emb (hu : (u : S) = (Fintype.card (Delta L L') : S)) (f : Fn a N) :
    levelAverageToInvariants N D u (levelInclusion₂ N D f) = f := Fn.ext fun g => by
  have e : levelAverage₂ N D u (levelInclusion₂ N D f) = levelInclusion₂ N D f := by
    rw [levelAverage_apply]
    simp only [fix_emb, Finset.sum_const, Finset.card_univ]
    rw [algebraMap_smul, ← Nat.cast_smul_eq_nsmul S, smul_smul, ← hu, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]
  exact congrArg (fun x : Fn a' N => x.val g) e

theorem emb_inj (hu : (u : S) = (Fintype.card (Delta L L') : S)) (j : ℕ) :
    Function.Injective ((levelInclusionRepMap N ι D).coh j) := by
  let idR : EquivariantRepMap (MonoidHom.id Γ) (coef a N ι) (coef a N ι) := ⟨LinearMap.id, fun _ _ => rfl⟩
  refine Function.LeftInverse.injective (g := (levelAverageRepMap N ι D u).coh j) fun x => ?_
  exact (coh_comp (levelInclusionRepMap N ι D) (levelAverageRepMap N ι D u) idR (fun _ => rfl) (fun y => avg_emb N D u hu y) j x).trans
    (coh_id idR (fun _ => rfl) (fun _ => rfl) j x)

end ArithmeticGroupCohomology.LevelDescentCohomology
end
end
