import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Layout.GreenbergerHorneZeilingerRate

open Finset Tensor Partitions Filter Topology TopologicalSpace Real
open Fintype (card)

noncomputable section

namespace Gaussian

structure Layout (Ω : Type) : Type where
  support : NonemptyCompacts Plane
  partitionAt : Partitions Plane Ω
  partitionAt_of_notMem {p : Plane} (hp : p ∉ support) (s t : Ω) : partitionAt p s t

namespace Layout

variable {Ω Θ V : Type} (L : Layout Ω) (S : NonemptyCompacts Plane)

@[simps] def on (Y : Plane → Setoid Ω) : Layout Ω where
  support := S
  partitionAt p :=
    ⟨fun s t => p ∈ S → Y p s t, fun _ _ => (Y p).refl' _, fun h hp => (Y p).symm' (h hp),
    fun h h' hp => (Y p).trans' (h hp) (h' hp)⟩
  partitionAt_of_notMem hp _ _ := (absurd · hp)

abbrev constOn (Y : Setoid Ω) : Layout Ω := on S fun _ => Y

@[simps support] def commonRefinement (L L' : Layout Ω) : Layout Ω where
  support := L.support ⊔ L'.support
  partitionAt := L.partitionAt ⊓ L'.partitionAt
  partitionAt_of_notMem hp s t :=
    ⟨L.partitionAt_of_notMem (hp <| .inl ·) s t, L'.partitionAt_of_notMem (hp <| .inr ·) s t⟩

abbrev refineByFibres (c : Ω → Θ) (S : NonemptyCompacts Plane) : Layout Ω :=
  L.commonRefinement (constOn S (.ker c))

@[simps support] def comap (f : Θ → Ω) : Layout Θ :=
  { L with
    partitionAt p := (L.partitionAt p).comap f
    partitionAt_of_notMem hp _ _ := L.partitionAt_of_notMem hp _ _ }

abbrev prod (L' : Layout Θ) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (L'.comap Prod.snd)

def pi {ι : Type} [Finite ι] {Ω : ι → Type} (L : ∀ i, Layout (Ω i)) :
    Layout (∀ i, Ω i) where
  support :=
    ⟨⟨insert 0 (⋃ i, (L i).support), .insert (isCompact_iUnion (L · |>.support.isCompact)) 0⟩,
    by simp⟩
  partitionAt := .pi fun i => (L i).partitionAt
  partitionAt_of_notMem hp _ _ i :=
    (L i).partitionAt_of_notMem (hp <| .inr <| Set.mem_iUnion_of_mem i ·) _ _

@[simps support] def pow (n : ℕ) : Layout (Fin n → Ω) :=
  { L with
    partitionAt := .pi fun _ => L.partitionAt
    partitionAt_of_notMem hp _ _ _ := L.partitionAt_of_notMem hp _ _ }

section Knowledge

variable {L} {p : Plane}

@[simp] theorem partitionAt_commonRefinement {L' : Layout Ω} {s t} :
    (L.commonRefinement L').partitionAt p s t ↔ L.partitionAt p s t ∧ L'.partitionAt p s t := .rfl

@[simp] theorem partitionAt_comap {f : Θ → Ω} {s t} :
    (L.comap f).partitionAt p s t ↔ L.partitionAt p (f s) (f t) := .rfl

@[simp] theorem partitionAt_pi {ι : Type} [Finite ι] {Ω : ι → Type} {L : ∀ i, Layout (Ω i)} {s t} :
    (pi L).partitionAt p s t ↔ ∀ i, (L i).partitionAt p (s i) (t i) := .rfl

@[simp] theorem partitionAt_pow {n s t} :
    (L.pow n).partitionAt p s t ↔ ∀ l, L.partitionAt p (s l) (t l) := .rfl

end Knowledge

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] [Fintype Ω] [Fintype Θ]

abbrev restrict (μ : Ω → K) (P : Finset Plane) : Classes K Plane :=
  classOf (L.partitionAt.restrict P) μ

def size (F : GeodesicFunctional K) (μ : Ω → K) : ℝ := ⨆ P, F (L.restrict μ P)

variable {L S} {L' L'' : Layout Ω} {X : Layout Θ} (F : GeodesicFunctional K) {μ : Ω → K} {ν : Θ → K}
  {P : Finset Plane} {b : ℝ}

@[bound] theorem size_nonneg (L : Layout Ω) (μ : Ω → K) : 0 ≤ L.size F μ :=
  iSup_nonneg fun _ => F.nonneg _

@[simp] theorem size_zero (L : Layout Ω) : L.size F (0 : Ω → K) = 0 := by simp [size]

theorem size_smul (L : Layout Ω) (c : K) (μ : Ω → K) : L.size F (c • μ) = abv K c * L.size F μ := by
  simp [size, classOf_smul, mul_iSup_of_nonneg]

theorem apply_restrict_mono {Q : Finset Plane} (h : ∀ p ∈ P, p ∈ L.support → p ∈ Q) :
    F (L.restrict μ P) ≤ F (L.restrict μ Q) :=
  F.obeys.monotone <| IsSimulatedBy.classOf_le <| .of_eq (fun _ _ => rfl) fun p s _ t _ same =>
    restrict_apply.2 fun hp => (em (p ∈ L.support)).elim (restrict_apply.1 same <| h p hp ·)
      (L.partitionAt_of_notMem · s t)

theorem apply_restrict_le
    (h : ∀ (Q : Finset Plane) [Nonempty Q], (∀ p ∈ Q, p ∈ L.support) → F (L.restrict μ Q) ≤ b)
    (P : Finset Plane) : F (L.restrict μ P) ≤ b := by
  classical
  obtain ⟨o, ho : o ∈ L.support⟩ := L.support.nonempty
  let Q := insert o {p ∈ P | p ∈ L.support}
  have : Nonempty Q := (insert_nonempty ..).to_subtype
  exact (apply_restrict_mono F (by simp +contextual [Q])).trans (h Q (by simp [Q, ho]))

theorem apply_restrict_le_mul_exp (L : Layout Ω) (hb : 0 ≤ b) (le : ∀ s, abv K (μ s) ≤ b) (P) :
    F (L.restrict μ P) ≤ b * exp (F.ghzRateOn L.support * log (card Ω)) :=
  apply_restrict_le F (P := P) fun Q _ hQ => by
    grw [F.apply_le_mul_exp _ _ hb le, F.ghzRate_le_ghzRateOn fun p : Q => hQ p p.2]

theorem apply_restrict_le_size (P : Finset Plane) : F (L.restrict μ P) ≤ L.size F μ :=
  le_ciSup ⟨_, Set.forall_mem_range.2 <| apply_restrict_le_mul_exp F L (b := ∑ s, abv K (μ s))
    (by positivity) fun s => single_le_sum (fun _ _ => (abv K).nonneg _) (mem_univ s)⟩ P

theorem tendsto_size (L : Layout Ω) (μ : Ω → K) :
    Tendsto (fun P => F (L.restrict μ P)) atTop (𝓝 (L.size F μ)) :=
  tendsto_atTop_ciSup (fun _ _ le => apply_restrict_mono F fun _ hp _ => le hp)
    ⟨_, Set.forall_mem_range.2 (apply_restrict_le_size F)⟩

theorem size_eq_of_forall_classOf_eq (places : X.support = L.support)
    (h : ∀ P : Finset Plane, (∀ p ∈ P, p ∈ L.support) →
      classOf (fun p : P => L.partitionAt p) μ = classOf (fun p : P => X.partitionAt p) ν) :
    L.size F μ = X.size F ν := by
  have eq (P hP) : F (L.restrict μ P) = F (X.restrict ν P) :=
    congrArg (F.comap Subtype.val) (h P hP)
  apply le_antisymm <;> refine ciSup_le (apply_restrict_le F fun P _ hP => ?_)
  · grw [eq P hP, apply_restrict_le_size]
  · grw [← eq P (places ▸ hP), apply_restrict_le_size]

instance : Finite (Setoid Ω) := .of_injective (fun Y => Y.r) fun _ _ => Setoid.eq_iff_rel_eq.2

theorem le_size_of_isSimulatedBy {κ : Partitions Plane Θ} [κ.HasFiniteSupport]
    (h : IsSimulatedBy κ ν L.partitionAt μ) : F (classOf κ ν) ≤ L.size F μ := by
  classical
  obtain ⟨P, support⟩ := κ.exists_restrict_eq
  let Q := P ∪ (Set.finite_range L.partitionAt.invFun).toFinset
  let r (p : Plane) := if p ∈ Q then p else L.partitionAt.invFun (L.partitionAt p)
  have same (p) : r p ∈ Q ∧ L.partitionAt (r p) = L.partitionAt p := by
    unfold r
    split <;> simp_all [Q, Function.apply_invFun_apply]
  have fixed : κ.push r = κ := by
    rw [← support]
    ext p s t
    simp only [push_apply]
    grind
  have restricted : L.partitionAt.push r = L.partitionAt.restrict Q := by
    ext p s t
    simp only [restrict_apply, push_apply]
    grind
  have simulated : IsSimulatedBy κ ν (L.partitionAt.restrict Q) μ := by
    simpa only [fixed, restricted] using h.push r
  exact (F.obeys.monotone simulated.classOf_le).trans (apply_restrict_le_size F Q)

theorem size_le_of_isSimulatedBy (h : IsSimulatedBy X.partitionAt ν L.partitionAt μ) :
    X.size F ν ≤ L.size F μ := by
  refine ciSup_le fun P => le_size_of_isSimulatedBy F fun _ _ g τ => .trans ?_ (h g τ)
  exact IsSimulatedBy.of_eq (fun _ _ => rfl) (by simp +contextual) g τ

theorem comap_le_size {κ : Partitions V Ω} [κ.HasFiniteSupport] {y : V → Plane}
    (h : ∀ v, L.partitionAt (y v) ≤ κ v) : F.comap y (classOf κ μ) ≤ L.size F μ :=
  le_size_of_isSimulatedBy F <| .of_eq (fun _ _ => rfl) fun _ _ _ _ _ known =>
    push_apply.2 fun v eq => h v (eq ▸ known)

theorem size_le_of_partitionAt (h : ∀ p s t, L.partitionAt p s t → L'.partitionAt p s t) :
    L'.size F μ ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.of_eq (fun _ _ => rfl) fun p s _ t _ => h p s t)

theorem size_congr (h : ∀ p s t, L.partitionAt p s t ↔ L'.partitionAt p s t) :
    L.size F μ = L'.size F μ := by
  simp only [size, restrict, Partitions.ext h]

theorem size_eq_of_injective {f : Θ → Ω} (hf : f.Injective)
    (support : ∀ s, μ s ≠ 0 → s ∈ Set.range f) (coeff : ∀ t, ν t = μ (f t))
    (known : ∀ p s t, ν s ≠ 0 → ν t ≠ 0 → (L.partitionAt p (f s) (f t) ↔ X.partitionAt p s t)) :
    L.size F μ = X.size F ν :=
  iSup_congr fun _ => congrArg F <| .symm <|
    classOf_eq_of_injective hf support coeff (by simp +contextual [known])

theorem size_mul_le_of_le_ker {m : Ω → K} {p : Plane} (integral : ∀ s, m s ∈ integers K)
    (hm : L.partitionAt p ≤ .ker m) : L.size F (m * μ) ≤ L.size F μ := by
  refine le_of_tendsto_of_tendsto (tendsto_size ..) (tendsto_size ..)
    ((eventually_ge_atTop {p}).mono fun P hP => ?_)
  refine F.le_of_rel (classOf_mul_rel_classOf integral p (fun _ _ same => hm ?_) 0)
  exact restrict_apply.1 same (singleton_subset_iff.1 hP)

theorem size_ite_le_of_le_ker {E : Ω → Prop} [DecidablePred E] {p : Plane}
    (hE : L.partitionAt p ≤ .ker E) :
    L.size F (fun s => if E s then μ s else 0) ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.ite hE)

theorem size_prod (L : Layout Ω) (X : Layout Θ) (μ : Ω → K) (ν : Θ → K) :
    (L.prod X).size F (fun s => μ s.1 * ν s.2) = L.size F μ * X.size F ν := by
  have product (P) : (L.prod X).restrict (μ ⊠ ν) P = L.restrict μ P + X.restrict ν P :=
    classOf_congr (.refl _) (by simp) (by simp [imp_and])
  refine tendsto_nhds_unique (tendsto_size F _ (μ ⊠ ν)) ?_
  simpa [product] using (tendsto_size F L μ).mul (tendsto_size F X ν)

theorem size_pi {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (L : ∀ i, Layout (Ω i)) (μ : ∀ i, Ω i → K) :
    (pi L).size F (fun s => ∏ i, μ i (s i)) = ∏ i, (L i).size F (μ i) := by
  have product (P) : (pi L).restrict (fun s => ∏ i, μ i (s i)) P = ∑ i, (L i).restrict (μ i) P :=
    (classOf_congr (.refl _) (by simp) (by simp [forall_comm (α := ι)])).trans (classOf_pi ..)
  refine tendsto_nhds_unique (tendsto_size ..) ?_
  simpa [product] using tendsto_finsetProd _ fun i _ => tendsto_size F (L i) (μ i)

theorem size_pow (L : Layout Ω) (μ : Ω → K) (n : ℕ) :
    (L.pow n).size F (fun s => ∏ l, μ (s l)) = L.size F μ ^ n :=
  (size_pi F (fun _ : Fin n => L) fun _ => μ).trans (by simp)

section Mean

omit [Fintype Ω] [Fintype Θ]
variable {θ θ' : ℝ} {M M' : Layout Θ}

variable (θ θ' L L' L'') in
def MeanRefines : Prop :=
  ∀ p s t, (∀ (Y : Setoid Ω) a b, θ • a + θ' • b = p → L.partitionAt a ≤ Y → L'.partitionAt b ≤ Y →
    Y s t) → L''.partitionAt p s t

theorem MeanRefines.comap (h : MeanRefines L L' L'' θ θ') (f : Θ → Ω)
    (left : M.partitionAt ≤ (L.comap f).partitionAt)
    (right : M'.partitionAt ≤ (L'.comap f).partitionAt) :
    MeanRefines M M' (L''.comap f) θ θ' := fun p _ _ known => h p _ _ fun Y a b eq ha hb =>
  known (Y.comap f) a b eq (fun _ _ same => ha (left a same)) fun _ _ same => hb (right b same)

theorem MeanRefines.commonRefinement {N N' : Layout Θ} (h : MeanRefines M M' N θ θ')
    (h' : MeanRefines M M' N' θ θ') : MeanRefines M M' (N.commonRefinement N') θ θ' :=
  fun p s t known => ⟨h p s t known, h' p s t known⟩

theorem MeanRefines.pow (h : MeanRefines L L' L'' θ θ') (n : ℕ) :
    MeanRefines (L.pow n) (L'.pow n) (L''.pow n) θ θ' := fun p s t known l =>
  h.comap (M := L.pow n) (M' := L'.pow n)
    (· l) (fun _ _ _ => (· l)) (fun _ _ _ => (· l)) p s t known

end Mean

theorem size_le_rpow_mul_rpow {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (h : MeanRefines L L' L'' θ θ') : L''.size F μ ≤ L.size F μ ^ θ * L'.size F μ ^ θ' := by
  refine ciSup_le fun P => ?_
  let Leg := {v : P × Setoid Ω //
    ∃ a b, θ • a + θ' • b = (v.1 : Plane) ∧ L.partitionAt a ≤ v.2 ∧ L'.partitionAt b ≤ v.2}
  choose a b mean left right using fun v : Leg => v.2
  let T := classOf (fun v : Leg => v.1.2) μ
  have sees : L''.restrict μ P ≤ T.push (θ • a + θ' • b) := IsSimulatedBy.classOf_le <|
    .of_eq (fun _ _ => rfl) fun p s _ t _ same => restrict_apply.2 fun hp =>
      h p s t fun Y a b eq ha hb => push_apply.1 same ⟨(⟨p, hp⟩, Y), a, b, eq, ha, hb⟩ (mean _)
  calc _ ≤ F.comap (θ • a + θ' • b) T := F.obeys.monotone sees
    _ ≤ F.comap a T ^ θ * F.comap b T ^ θ' := F.comap_le_rpow_mul_rpow T a b hθ hθ' add_eq
    _ ≤ _ := by grw [comap_le_size F left, comap_le_size F right] <;> bound

theorem size_sum_le_mul_exp_rate_of_size_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, L.size F (μ i) ≤ b) :
    L.size F (∑ i ∈ s, μ i) ≤ b * exp (F.ghzRateOn L.support * log #s) := by
  refine ciSup_le (apply_restrict_le F fun P _ hP => ?_)
  grw [← F.ghzRate_le_ghzRateOn fun p : P => hP p p.2]
  exact F.apply_sum_le _ _ s _ hb fun i hi => (apply_restrict_le_size F P).trans (h i hi)

theorem size_one_le (L : Layout Ω) :
    L.size F (1 : Ω → K) ≤ exp (F.ghzRateOn L.support * log (card Ω)) :=
  ciSup_le (by simpa using apply_restrict_le_mul_exp F L (μ := 1) zero_le_one (by simp))

theorem size_constOn [Nonempty Ω] (S) :
    (constOn S ⊥).size F (1 : Ω → K) = exp (F.ghzRateOn S * log (card Ω)) := by
  obtain ⟨o, ho⟩ := S.nonempty
  have limit : Tendsto (fun Q : Finset S => F.ghzRate fun q : Q => (q : Plane)) atTop
      (𝓝 (F.ghzRateOn S)) :=
    tendsto_atTop_ciSup
      (fun _ _ le => F.ghzRate_mono (Set.range_subset_iff.2 fun q => ⟨⟨q, le q.2⟩, rfl⟩))
      ⟨_, Set.forall_mem_range.2 fun _ => F.ghzRate_le_ghzRateOn fun q => q.1.2⟩
  refine (size_one_le F _).antisymm (le_of_tendsto (limit.mul_const _).rexp
    ((eventually_ge_atTop {⟨o, ho⟩}).mono fun Q hQ => ?_))
  have : Nonempty Q := ⟨⟨_, singleton_subset_iff.1 hQ⟩⟩
  rw [← F.comap_ghz, Classes.ghz_eq_classOf]
  exact comap_le_size F fun q _ _ known => known q.1.2

theorem size_prod_constOn_le (L : Layout Ω) (μ : Ω → K) (S) :
    (L.prod (constOn S (⊥ : Setoid Θ))).size F (fun s => μ s.1) ≤
      L.size F μ * exp (F.ghzRateOn S * log (card Θ)) := by
  simpa [← size_prod] using mul_le_mul_of_nonneg_left
    (size_one_le F (constOn S (⊥ : Setoid Θ))) (size_nonneg F L μ)

end Layout

end Gaussian
