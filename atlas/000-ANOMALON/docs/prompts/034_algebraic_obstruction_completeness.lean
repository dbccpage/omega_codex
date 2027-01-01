import Mathlib

set_option autoImplicit false

namespace AlgebraicObstructionCompleteness

universe u v w k a

/-! ## Section 1: Core Definitions -/

/-- A local assignment on a finite set of variables `U ⊆ V` with domain `D`. -/
abbrev SectionOn {V : Type u} (U : Finset V) (D : Type v) :=
  {x : V // x ∈ U} → D

/-- Restriction of a local section along a subset inclusion `W ⊆ U`. -/
def restrictSection {V : Type u} {D : Type v} {U W : Finset V} (h : W ⊆ U)
    (s : SectionOn U D) : SectionOn W D :=
  fun x => s ⟨x.1, h x.2⟩

/-- Restriction of a global assignment `g : V → D` to a context `U`. -/
def restrictGlobal {V : Type u} {D : Type v} (U : Finset V) (g : V → D) :
    SectionOn U D :=
  fun x => g x.1

@[simp]
lemma restrictSection_restrictGlobal {V : Type u} {D : Type v} {U W : Finset V}
    (h : W ⊆ U) (g : V → D) :
    restrictSection h (restrictGlobal U g) = restrictGlobal W g :=
  rfl

/-- A finite constraint system: contexts `C : I → Finset V` covering `V`,
nonempty local solution sets `S i`, and pairwise equal restrictions to `C i ∩ C j`. -/
structure ConstraintSystem (V : Type u) (D : Type v) (I : Type w)
    [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    [Fintype I] [DecidableEq I] where
  C : I → Finset V
  covers : ∀ x : V, ∃ i : I, x ∈ C i
  S : ∀ i : I, Finset (SectionOn (C i) D)
  nonempty : ∀ i : I, (S i).Nonempty
  consistent : ∀ i j : I,
    (S i).image (restrictSection (Finset.inter_subset_left : C i ∩ C j ⊆ C i)) =
    (S j).image (restrictSection (Finset.inter_subset_right : C i ∩ C j ⊆ C j))

section BasicProperties

variable {V : Type u} {D : Type v} {I : Type w}
variable [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable [Fintype I] [DecidableEq I]

def IsGlobalSolution (sys : ConstraintSystem V D I) (g : V → D) : Prop :=
  ∀ i : I, restrictGlobal (sys.C i) g ∈ sys.S i

def HasGlobalSolution (sys : ConstraintSystem V D I) : Prop :=
  ∃ g : V → D, IsGlobalSolution sys g

def HasGlobalSolutionThrough (sys : ConstraintSystem V D I) (i₀ : I)
    (s : SectionOn (sys.C i₀) D) : Prop :=
  ∃ g : V → D, IsGlobalSolution sys g ∧ restrictGlobal (sys.C i₀) g = s

def IsFailure (sys : ConstraintSystem V D I) (i₀ : I)
    (s : SectionOn (sys.C i₀) D) : Prop :=
  s ∈ sys.S i₀ ∧ ¬ HasGlobalSolutionThrough sys i₀ s

/-- Pushforward of an element of the free `K`-module on `A ⊆ SectionOn U D` to `W ⊆ U`. -/
def pushforward (K : Type k) [AddCommMonoid K] {U W : Finset V} (h : W ⊆ U)
    (A : Finset (SectionOn U D)) (r : {u // u ∈ A} → K) (t : SectionOn W D) : K :=
  ∑ u ∈ A.attach, if restrictSection h u.1 = t then r u else 0

/-- A formal solution over a commutative ring `K` through `s ∈ S i₀`. -/
structure FormalSolution (K : Type k) [CommRing K]
    (sys : ConstraintSystem V D I) (i₀ : I) (s : SectionOn (sys.C i₀) D) where
  coeff : ∀ i : I, {u // u ∈ sys.S i} → K
  pinned : ∀ u : {u // u ∈ sys.S i₀}, coeff i₀ u = if u.1 = s then 1 else 0
  compat : ∀ (i j : I) (t : SectionOn (sys.C i ∩ sys.C j) D),
    pushforward K (Finset.inter_subset_left : sys.C i ∩ sys.C j ⊆ sys.C i)
      (sys.S i) (coeff i) t =
    pushforward K (Finset.inter_subset_right : sys.C i ∩ sys.C j ⊆ sys.C j)
      (sys.S j) (coeff j) t

def HasFormalSolution (K : Type k) [CommRing K]
    (sys : ConstraintSystem V D I) (i₀ : I) (s : SectionOn (sys.C i₀) D) : Prop :=
  Nonempty (FormalSolution K sys i₀ s)

def DetectedBy (K : Type k) [CommRing K]
    (sys : ConstraintSystem V D I) (i₀ : I) (s : SectionOn (sys.C i₀) D) : Prop :=
  ¬ HasFormalSolution K sys i₀ s

def AllFailuresDetectedBy (K : Type k) [CommRing K]
    (sys : ConstraintSystem V D I) : Prop :=
  ∀ (i₀ : I) (s : SectionOn (sys.C i₀) D), IsFailure sys i₀ s → DetectedBy K sys i₀ s

private lemma finsupp_sum_apply_aux {ι β M : Type*} [AddCommMonoid M]
    (s : Finset ι) (g : ι → β →₀ M) (y : β) :
    (∑ x ∈ s, g x) y = ∑ x ∈ s, g x y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

lemma finsupp_mapDomain_apply_fintype {α β M : Type*} [Fintype α] [DecidableEq β]
    [AddCommMonoid M] (f : α → β) (v : α →₀ M) (y : β) :
    Finsupp.mapDomain f v y = ∑ x : α, if f x = y then v x else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ => Finsupp.single_zero _),
      finsupp_sum_apply_aux]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finsupp.single_apply]
  by_cases h : f x = y
  · simp [h]
  · simp [h, Ne.symm h]

/-- Equivalence between `FormalSolution` and the `Finsupp.mapDomain` free-module formulation. -/
theorem formalSolution_iff_finsupp (K : Type k) [CommRing K]
    (sys : ConstraintSystem V D I) (i₀ : I) (s : SectionOn (sys.C i₀) D)
    (hs : s ∈ sys.S i₀) :
    HasFormalSolution K sys i₀ s ↔
      ∃ r : ∀ i : I, ({u // u ∈ sys.S i} →₀ K),
        r i₀ = Finsupp.single ⟨s, hs⟩ 1 ∧
        ∀ i j : I,
          Finsupp.mapDomain
            (fun u : {u // u ∈ sys.S i} =>
              restrictSection (Finset.inter_subset_left : sys.C i ∩ sys.C j ⊆ sys.C i) u.1)
            (r i) =
          Finsupp.mapDomain
            (fun u : {u // u ∈ sys.S j} =>
              restrictSection (Finset.inter_subset_right : sys.C i ∩ sys.C j ⊆ sys.C j) u.1)
            (r j) := by
  have hattach : ∀ i : I, (sys.S i).attach = Finset.univ := fun i => by ext u; simp
  constructor
  · rintro ⟨sol⟩
    have hev : ∀ (i : I) (u : {u // u ∈ sys.S i}),
        Finsupp.equivFunOnFinite.symm (sol.coeff i) u = sol.coeff i u :=
      fun i u => congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (sol.coeff i)) u
    refine ⟨fun i => Finsupp.equivFunOnFinite.symm (sol.coeff i), ?_, ?_⟩
    · ext u
      rw [hev i₀ u, sol.pinned u, Finsupp.single_apply]
      by_cases h : u.1 = s
      · have hu : u = ⟨s, hs⟩ := Subtype.ext h; simp [h, hu, hu.symm]
      · have hu : u ≠ ⟨s, hs⟩ := fun heq => h (congrArg Subtype.val heq); simp [h, hu, hu.symm]
    · intro i j; ext t
      rw [finsupp_mapDomain_apply_fintype, finsupp_mapDomain_apply_fintype]
      have hcomp := sol.compat i j t
      unfold pushforward at hcomp
      rw [hattach i, hattach j] at hcomp
      simpa only [hev] using hcomp
  · rintro ⟨r, hpin, hcomp⟩
    refine ⟨⟨fun i u => r i u, fun u => ?_, fun i j t => ?_⟩⟩
    · rw [hpin, Finsupp.single_apply]
      by_cases h : u.1 = s
      · have hu : u = ⟨s, hs⟩ := Subtype.ext h; simp [h, hu, hu.symm]
      · have hu : u ≠ ⟨s, hs⟩ := fun heq => h (congrArg Subtype.val heq); simp [h, hu, hu.symm]
    · have h := congrArg (fun f => f t) (hcomp i j)
      rw [finsupp_mapDomain_apply_fintype, finsupp_mapDomain_apply_fintype] at h
      unfold pushforward
      rw [hattach i, hattach j]
      exact h

def FormalSolution.mapRingHom {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂]
    (φ : K₁ →+* K₂) {sys : ConstraintSystem V D I} {i₀ : I} {s : SectionOn (sys.C i₀) D}
    (sol : FormalSolution K₁ sys i₀ s) : FormalSolution K₂ sys i₀ s where
  coeff i u := φ (sol.coeff i u)
  pinned u := by rw [sol.pinned u]; split_ifs <;> simp
  compat i j t := by
    have h := congrArg φ (sol.compat i j t)
    simpa [pushforward, map_sum, apply_ite φ] using h

theorem detectedBy_of_ringHom {K₁ K₂ : Type*} [CommRing K₁] [CommRing K₂]
    (φ : K₁ →+* K₂) {sys : ConstraintSystem V D I} {i₀ : I} {s : SectionOn (sys.C i₀) D}
    (h : DetectedBy K₂ sys i₀ s) : DetectedBy K₁ sys i₀ s :=
  fun ⟨sol⟩ => h ⟨sol.mapRingHom φ⟩

/-- Universality of `ℤ`: if any commutative ring detects a failure, `ℤ` detects it. -/
theorem detectedBy_int_of_detectedBy (K : Type k) [CommRing K]
    {sys : ConstraintSystem V D I} {i₀ : I} {s : SectionOn (sys.C i₀) D}
    (h : DetectedBy K sys i₀ s) : DetectedBy ℤ sys i₀ s :=
  detectedBy_of_ringHom (Int.castRingHom K) h

lemma sum_ite_attach_single {α : Type*} {M : Type*} [DecidableEq α] [AddCommMonoid M]
    (A : Finset α) (u₀ : α) (hu₀ : u₀ ∈ A) (P : α → Prop) [DecidablePred P] (c : M) :
    (∑ u ∈ A.attach, if P u.1 then (if u.1 = u₀ then c else 0) else 0) =
    if P u₀ then c else 0 := by
  have hrew : (∑ u ∈ A.attach, if P u.1 then (if u.1 = u₀ then c else 0) else 0) =
      ∑ u ∈ A.attach, if u = ⟨u₀, hu₀⟩ then (if P u₀ then c else 0) else 0 := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h : u.1 = u₀
    · have hu : u = ⟨u₀, hu₀⟩ := Subtype.ext h; simp [h, hu]
    · have hu : u ≠ ⟨u₀, hu₀⟩ := fun heq => h (congrArg Subtype.val heq); simp [h, hu]
  rw [hrew, Finset.sum_ite_eq']; simp

lemma sum_pushforward (K : Type k) [AddCommMonoid K] {U W : Finset V} (h : W ⊆ U)
    (A : Finset (SectionOn U D)) (r : {u // u ∈ A} → K) :
    ∑ t : SectionOn W D, pushforward K h A r t = ∑ u ∈ A.attach, r u := by
  unfold pushforward; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun u _ => by simp [Finset.sum_ite_eq])

lemma FormalSolution.sum_eq_one {K : Type k} [CommRing K]
    {sys : ConstraintSystem V D I} {i₀ : I} {s : SectionOn (sys.C i₀) D}
    (hs : s ∈ sys.S i₀) (sol : FormalSolution K sys i₀ s) (i : I) :
    ∑ u ∈ (sys.S i).attach, sol.coeff i u = 1 := by
  have h1 :
      ∑ t : SectionOn (sys.C i₀ ∩ sys.C i) D,
        pushforward K (Finset.inter_subset_left : sys.C i₀ ∩ sys.C i ⊆ sys.C i₀)
          (sys.S i₀) (sol.coeff i₀) t =
      ∑ t : SectionOn (sys.C i₀ ∩ sys.C i) D,
        pushforward K (Finset.inter_subset_right : sys.C i₀ ∩ sys.C i ⊆ sys.C i)
          (sys.S i) (sol.coeff i) t :=
    Finset.sum_congr rfl (fun t _ => sol.compat i₀ i t)
  rw [sum_pushforward, sum_pushforward] at h1
  rw [← h1]
  have h2 := sum_ite_attach_single (sys.S i₀) s hs (fun _ => True) (1 : K)
  simpa [sol.pinned] using h2

lemma FormalSolution.marginal_eq {K : Type k} [CommRing K]
    {sys : ConstraintSystem V D I} {i₀ : I} {s : SectionOn (sys.C i₀) D}
    (sol : FormalSolution K sys i₀ s) {x : V} {i j : I}
    (hi : x ∈ sys.C i) (hj : x ∈ sys.C j) (d : D) :
    (∑ u ∈ (sys.S i).attach, if u.1 ⟨x, hi⟩ = d then sol.coeff i u else 0) =
    (∑ u ∈ (sys.S j).attach, if u.1 ⟨x, hj⟩ = d then sol.coeff j u else 0) := by
  have hij : x ∈ sys.C i ∩ sys.C j := Finset.mem_inter.mpr ⟨hi, hj⟩
  have hsum :
      ∑ t ∈ Finset.univ.filter (fun t : SectionOn (sys.C i ∩ sys.C j) D => t ⟨x, hij⟩ = d),
        pushforward K (Finset.inter_subset_left : sys.C i ∩ sys.C j ⊆ sys.C i)
          (sys.S i) (sol.coeff i) t =
      ∑ t ∈ Finset.univ.filter (fun t : SectionOn (sys.C i ∩ sys.C j) D => t ⟨x, hij⟩ = d),
        pushforward K (Finset.inter_subset_right : sys.C i ∩ sys.C j ⊆ sys.C j)
          (sys.S j) (sol.coeff j) t :=
    Finset.sum_congr rfl (fun t _ => sol.compat i j t)
  have hside : ∀ (U : Finset V) (hU : sys.C i ∩ sys.C j ⊆ U) (hxU : x ∈ U)
      (A : Finset (SectionOn U D)) (r : {u // u ∈ A} → K),
      ∑ t ∈ Finset.univ.filter (fun t : SectionOn (sys.C i ∩ sys.C j) D => t ⟨x, hij⟩ = d),
        pushforward K hU A r t =
      ∑ u ∈ A.attach, if u.1 ⟨x, hxU⟩ = d then r u else 0 := by
    intro U hU hxU A r; unfold pushforward; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_ite_eq]; simp [restrictSection]
  rw [hside (sys.C i) Finset.inter_subset_left hi (sys.S i) (sol.coeff i),
      hside (sys.C j) Finset.inter_subset_right hj (sys.S j) (sol.coeff j)] at hsum
  exact hsum

lemma pushforward_eq_of_inter_eq_singleton {K : Type k} [AddCommMonoid K]
    {U₁ U₂ : Finset V} {x : V} (hinter : U₁ ∩ U₂ = {x})
    (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂)
    (A₁ : Finset (SectionOn U₁ D)) (A₂ : Finset (SectionOn U₂ D))
    (r₁ : {u // u ∈ A₁} → K) (r₂ : {u // u ∈ A₂} → K)
    (hmarg : ∀ d : D,
      (∑ u ∈ A₁.attach, if u.1 ⟨x, hx₁⟩ = d then r₁ u else 0) =
      (∑ u ∈ A₂.attach, if u.1 ⟨x, hx₂⟩ = d then r₂ u else 0)) :
    ∀ t : SectionOn (U₁ ∩ U₂) D,
      pushforward K (Finset.inter_subset_left : U₁ ∩ U₂ ⊆ U₁) A₁ r₁ t =
      pushforward K (Finset.inter_subset_right : U₁ ∩ U₂ ⊆ U₂) A₂ r₂ t := by
  intro t
  have hx : x ∈ U₁ ∩ U₂ := by rw [hinter]; exact Finset.mem_singleton_self x
  have hiff : ∀ {U : Finset V} (hU : U₁ ∩ U₂ ⊆ U) (hxU : x ∈ U) (u : SectionOn U D),
      restrictSection hU u = t ↔ u ⟨x, hxU⟩ = t ⟨x, hx⟩ := by
    intro U hU hxU u; constructor
    · intro h; exact congrFun h ⟨x, hx⟩
    · intro h; funext ⟨y, hy⟩
      have hyx : y = x := Finset.mem_singleton.mp (hinter ▸ hy); subst hyx; exact h
  unfold pushforward
  rw [Finset.sum_congr rfl (fun u _ => by simp [hiff Finset.inter_subset_left hx₁ u.1]),
      Finset.sum_congr rfl (fun u _ => by simp [hiff Finset.inter_subset_right hx₂ u.1])]
  exact hmarg (t ⟨x, hx⟩)

lemma pushforward_eq_of_inter_eq_empty {K : Type k} [AddCommMonoid K]
    {U₁ U₂ : Finset V} (hinter : U₁ ∩ U₂ = ∅)
    (A₁ : Finset (SectionOn U₁ D)) (A₂ : Finset (SectionOn U₂ D))
    (r₁ : {u // u ∈ A₁} → K) (r₂ : {u // u ∈ A₂} → K)
    (hsum : (∑ u ∈ A₁.attach, r₁ u) = ∑ u ∈ A₂.attach, r₂ u) :
    ∀ t : SectionOn (U₁ ∩ U₂) D,
      pushforward K (Finset.inter_subset_left : U₁ ∩ U₂ ⊆ U₁) A₁ r₁ t =
      pushforward K (Finset.inter_subset_right : U₁ ∩ U₂ ⊆ U₂) A₂ r₂ t := by
  intro t
  have htriv : ∀ {U : Finset V} (h : U₁ ∩ U₂ ⊆ U) (u : SectionOn U D),
      restrictSection h u = t := fun _ u => funext (fun ⟨_, hy⟩ => by rw [hinter] at hy; simp at hy)
  unfold pushforward; simpa [htriv] using hsum

/-! ## Section 2: Target 1 — Global Solution Gives Formal Solution for Every `K` -/

def FormalSolution.ofGlobalSolution (K : Type k) [CommRing K]
    {sys : ConstraintSystem V D I} {i₀ : I} {s : SectionOn (sys.C i₀) D}
    (g : V → D) (hg : IsGlobalSolution sys g) (hgs : restrictGlobal (sys.C i₀) g = s) :
    FormalSolution K sys i₀ s where
  coeff i u := if u.1 = restrictGlobal (sys.C i) g then 1 else 0
  pinned u := by simp [hgs]
  compat i j t := by
    unfold pushforward
    rw [sum_ite_attach_single (sys.S i) (restrictGlobal (sys.C i) g) (hg i)
          (fun u => restrictSection (Finset.inter_subset_left : sys.C i ∩ sys.C j ⊆ sys.C i) u = t) (1 : K),
        sum_ite_attach_single (sys.S j) (restrictGlobal (sys.C j) g) (hg j)
          (fun u => restrictSection (Finset.inter_subset_right : sys.C i ∩ sys.C j ⊆ sys.C j) u = t) (1 : K)]
    rfl

/-- Target 1: A global solution through `s` yields a formal solution over every commutative ring `K`. -/
theorem target1_global_gives_formal (K : Type k) [CommRing K]
    (sys : ConstraintSystem V D I) (i₀ : I) (s : SectionOn (sys.C i₀) D)
    (h : HasGlobalSolutionThrough sys i₀ s) :
    HasFormalSolution K sys i₀ s := by
  rcases h with ⟨g, hg, hgs⟩
  exact ⟨FormalSolution.ofGlobalSolution K g hg hgs⟩

theorem not_hasGlobalSolutionThrough_of_detectedBy (K : Type k) [CommRing K]
    (sys : ConstraintSystem V D I) (i₀ : I) (s : SectionOn (sys.C i₀) D)
    (h : DetectedBy K sys i₀ s) :
    ¬ HasGlobalSolutionThrough sys i₀ s :=
  fun hg => h (target1_global_gives_formal K sys i₀ s hg)

/-! ## Section 3: Degenerate Cases and Minimality -/

theorem degenerate_empty_vars (sys : ConstraintSystem V D I) (hV : IsEmpty V)
    (i₀ : I) (s : SectionOn (sys.C i₀) D) :
    HasGlobalSolutionThrough sys i₀ s := by
  refine ⟨fun x => hV.elim x, fun i => ?_, funext (fun x => hV.elim x.1)⟩
  rcases sys.nonempty i with ⟨u, hu⟩
  rwa [show restrictGlobal (sys.C i) (fun x => hV.elim x) = u from funext (fun x => hV.elim x.1)]

theorem degenerate_one_context (sys : ConstraintSystem V D I) [Subsingleton I]
    (i₀ : I) (s : SectionOn (sys.C i₀) D) (hs : s ∈ sys.S i₀) :
    HasGlobalSolutionThrough sys i₀ s := by
  have hcov : ∀ x : V, x ∈ sys.C i₀ := fun x => by
    rcases sys.covers x with ⟨j, hj⟩; rwa [Subsingleton.elim j i₀] at hj
  refine ⟨fun x => s ⟨x, hcov x⟩, fun i => ?_, rfl⟩
  rw [Subsingleton.elim i i₀]; exact hs

theorem degenerate_disjoint_contexts (sys : ConstraintSystem V D I)
    (hdisj : ∀ i j : I, i ≠ j → Disjoint (sys.C i) (sys.C j))
    (i₀ : I) (s : SectionOn (sys.C i₀) D) (hs : s ∈ sys.S i₀) :
    HasGlobalSolutionThrough sys i₀ s := by
  classical
  let pick : ∀ i : I, SectionOn (sys.C i) D := fun i =>
    if h : i = i₀ then h.symm ▸ s else (sys.nonempty i).choose
  have hpick_mem : ∀ i : I, pick i ∈ sys.S i := fun i => by
    dsimp only [pick]; split_ifs with h
    · subst h; exact hs
    · exact (sys.nonempty i).choose_spec
  let g : V → D := fun x => pick (sys.covers x).choose ⟨x, (sys.covers x).choose_spec⟩
  have hres : ∀ i : I, restrictGlobal (sys.C i) g = pick i := fun i => funext (fun ⟨x, hx⟩ => by
    dsimp only [restrictGlobal, g]
    have hidx : (sys.covers x).choose = i := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj _ _ hne) (sys.covers x).choose_spec hx
    cases hidx; rfl)
  exact ⟨g, fun i => by rw [hres i]; exact hpick_mem i, by rw [hres i₀]; simp [pick]⟩

theorem degenerate_zero_ring (K : Type k) [CommRing K] [Subsingleton K]
    (sys : ConstraintSystem V D I) (i₀ : I) (s : SectionOn (sys.C i₀) D) :
    HasFormalSolution K sys i₀ s :=
  ⟨⟨fun _ _ => 0, fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩⟩

theorem degenerate_zero_ring_not_detected (K : Type k) [CommRing K] [Subsingleton K]
    (sys : ConstraintSystem V D I) (i₀ : I) (s : SectionOn (sys.C i₀) D) :
    ¬ DetectedBy K sys i₀ s :=
  fun h => h (degenerate_zero_ring K sys i₀ s)

theorem degenerate_subsingleton_domain (sys : ConstraintSystem V D I) [Subsingleton D]
    (i₀ : I) (s : SectionOn (sys.C i₀) D) :
    HasGlobalSolutionThrough sys i₀ s := by
  classical
  let g : V → D := fun x =>
    (sys.nonempty (sys.covers x).choose).choose ⟨x, (sys.covers x).choose_spec⟩
  refine ⟨g, fun i => ?_, funext (fun _ => Subsingleton.elim _ _)⟩
  rcases sys.nonempty i with ⟨u, hu⟩
  rwa [show restrictGlobal (sys.C i) g = u from funext (fun _ => Subsingleton.elim _ _)]

theorem no_failure_of_card_I_le_two (sys : ConstraintSystem V D I)
    (hcard : Fintype.card I ≤ 2) (i₀ : I) (s : SectionOn (sys.C i₀) D) (hs : s ∈ sys.S i₀) :
    HasGlobalSolutionThrough sys i₀ s := by
  classical
  by_cases hsub : ∀ j : I, j = i₀
  · haveI : Subsingleton I := ⟨fun a b => (hsub a).trans (hsub b).symm⟩
    exact degenerate_one_context sys i₀ s hs
  · push_neg at hsub; rcases hsub with ⟨i₁, hi₁⟩
    have hall : ∀ j : I, j = i₀ ∨ j = i₁ := fun j => by
      by_contra hne; push_neg at hne
      have h3 : ({i₀, i₁, j} : Finset I).card = 3 := by simp [hi₁.symm, hne.1, hne.2, Ne.symm]
      have hle := Finset.card_le_univ ({i₀, i₁, j} : Finset I); omega
    have hmem : restrictSection (Finset.inter_subset_left : sys.C i₀ ∩ sys.C i₁ ⊆ sys.C i₀) s ∈
        (sys.S i₁).image (restrictSection (Finset.inter_subset_right : sys.C i₀ ∩ sys.C i₁ ⊆ sys.C i₁)) := by
      rw [← sys.consistent i₀ i₁]; exact Finset.mem_image_of_mem _ hs
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hst⟩
    let g : V → D := fun x =>
      if hx0 : x ∈ sys.C i₀ then s ⟨x, hx0⟩
      else t ⟨x, by rcases sys.covers x with ⟨j, hj⟩; rcases hall j with rfl | rfl; exact absurd hj hx0; exact hj⟩
    have hg0 : restrictGlobal (sys.C i₀) g = s := funext (fun ⟨x, hx⟩ => by simp [restrictGlobal, g, hx])
    have hg1 : restrictGlobal (sys.C i₁) g = t := funext (fun ⟨x, hx⟩ => by
      dsimp only [restrictGlobal, g]; split_ifs with hx0
      · exact (congrFun hst ⟨x, Finset.mem_inter.mpr ⟨hx0, hx⟩⟩).symm
      · rfl)
    refine ⟨g, fun j => ?_, hg0⟩
    rcases hall j with rfl | rfl
    · rw [hg0]; exact hs
    · rw [hg1]; exact ht

theorem no_failure_of_card_V_le_two (sys : ConstraintSystem V D I)
    (hcard : Fintype.card V ≤ 2) (i₀ : I) (s : SectionOn (sys.C i₀) D) (hs : s ∈ sys.S i₀) :
    HasGlobalSolutionThrough sys i₀ s := by
  classical
  by_cases hall : ∃ j : I, ∀ x : V, x ∈ sys.C j
  · rcases hall with ⟨j, hj⟩
    have hmem : restrictSection (Finset.inter_subset_left : sys.C i₀ ∩ sys.C j ⊆ sys.C i₀) s ∈
        (sys.S j).image (restrictSection (Finset.inter_subset_right : sys.C i₀ ∩ sys.C j ⊆ sys.C j)) := by
      rw [← sys.consistent i₀ j]; exact Finset.mem_image_of_mem _ hs
    rcases Finset.mem_image.mp hmem with ⟨t, ht, hst⟩
    refine ⟨fun x => t ⟨x, hj x⟩, fun i => ?_, funext (fun ⟨x, hx⟩ => congrFun hst ⟨x, Finset.mem_inter.mpr ⟨hx, hj x⟩⟩)⟩
    have hmemi : restrictSection (Finset.inter_subset_right : sys.C i ∩ sys.C j ⊆ sys.C j) t ∈
        (sys.S i).image (restrictSection (Finset.inter_subset_left : sys.C i ∩ sys.C j ⊆ sys.C i)) := by
      rw [sys.consistent i j]; exact Finset.mem_image_of_mem _ ht
    rcases Finset.mem_image.mp hmemi with ⟨u, hu, hut⟩
    rwa [show restrictGlobal (sys.C i) (fun x => t ⟨x, hj x⟩) = u from
      funext (fun ⟨x, hx⟩ => (congrFun hut ⟨x, Finset.mem_inter.mpr ⟨hx, hj x⟩⟩).symm)]
  · push_neg at hall
    have hle1 : ∀ i : I, (sys.C i).card ≤ 1 := fun i => by
      rcases hall i with ⟨y, hy⟩
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr (fun h => hy (h.symm ▸ Finset.mem_univ y))); omega
    let g : V → D := fun x =>
      if hx0 : x ∈ sys.C i₀ then s ⟨x, hx0⟩
      else (sys.nonempty (sys.covers x).choose).choose ⟨x, (sys.covers x).choose_spec⟩
    refine ⟨g, fun i => ?_, funext (fun ⟨x, hx⟩ => by simp [restrictGlobal, g, hx])⟩
    by_cases hne : (sys.C i).Nonempty
    · rcases hne with ⟨x, hx⟩
      have hsing : ∀ y ∈ sys.C i, y = x := fun y hy => by
        by_contra hne'; have h2 : ({x, y} : Finset V).card = 2 := by simp [Ne.symm hne']
        have := Finset.card_le_card (show ({x, y} : Finset V) ⊆ sys.C i by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        have := hle1 i; omega
      have hexu : ∃ u ∈ sys.S i, u ⟨x, hx⟩ = g x := by
        dsimp only [g]; split_ifs with hx0
        · have hmem : restrictSection (Finset.inter_subset_left : sys.C i₀ ∩ sys.C i ⊆ sys.C i₀) s ∈
              (sys.S i).image (restrictSection (Finset.inter_subset_right : sys.C i₀ ∩ sys.C i ⊆ sys.C i)) := by
            rw [← sys.consistent i₀ i]; exact Finset.mem_image_of_mem _ hs
          rcases Finset.mem_image.mp hmem with ⟨u, hu, hut⟩
          exact ⟨u, hu, congrFun hut ⟨x, Finset.mem_inter.mpr ⟨hx0, hx⟩⟩⟩
        · let j := (sys.covers x).choose
          have hmem : restrictSection (Finset.inter_subset_left : sys.C j ∩ sys.C i ⊆ sys.C j)
                (sys.nonempty j).choose ∈
              (sys.S i).image (restrictSection (Finset.inter_subset_right : sys.C j ∩ sys.C i ⊆ sys.C i)) := by
            rw [← sys.consistent j i]; exact Finset.mem_image_of_mem _ (sys.nonempty j).choose_spec
          rcases Finset.mem_image.mp hmem with ⟨u, hu, hut⟩
          exact ⟨u, hu, congrFun hut ⟨x, Finset.mem_inter.mpr ⟨(sys.covers x).choose_spec, hx⟩⟩⟩
      rcases hexu with ⟨u, hu, hux⟩
      rwa [show restrictGlobal (sys.C i) g = u from funext (fun ⟨y, hy⟩ => by cases hsing y hy; exact hux.symm)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rcases sys.nonempty i with ⟨u, hu⟩
      rwa [show restrictGlobal (sys.C i) g = u from funext (fun ⟨_, hy⟩ => by rw [hne] at hy; simp at hy)]

/-! ## Section 4: Alternating-Cube Lemma and Target 3 (Smallest Undetected Failure) -/

def constSection {U : Finset V} (d₀ : D) : SectionOn U D := fun _ => d₀

private lemma alternating_cube_sum_eq_zero_of_missing
    {U W : Finset V} (hW : W ⊆ U) (F : Finset V) (hFU : F ⊆ U)
    (d₀ d₁ : D) (hd : d₀ ≠ d₁) (t : SectionOn W D) {w : V} (hwF : w ∈ F) (hwW : w ∉ W) :
    (∑ u : SectionOn U D,
      if restrictSection hW u = t ∧
         (∀ x : {x // x ∈ U}, u x = d₀ ∨ u x = d₁) ∧
         (∀ x : {x // x ∈ U}, x.1 ∉ F → u x = d₀)
      then (-1 : ℤ) ^ (Finset.univ.filter (fun x : {x // x ∈ U} => x.1 ∈ F ∧ u x = d₁)).card
      else 0) = 0 := by
  classical
  have hwU : w ∈ U := hFU hwF
  let P (u : SectionOn U D) : Prop :=
    restrictSection hW u = t ∧ (∀ x : {x // x ∈ U}, u x = d₀ ∨ u x = d₁) ∧
    (∀ x : {x // x ∈ U}, x.1 ∉ F → u x = d₀)
  let cnt (u : SectionOn U D) : ℕ := (Finset.univ.filter (fun x : {x // x ∈ U} => x.1 ∈ F ∧ u x = d₁)).card
  let flip (u : SectionOn U D) : SectionOn U D := fun x =>
    if x.1 = w then (if u x = d₀ then d₁ else d₀) else u x
  let A₀ := Finset.univ.filter (fun u : SectionOn U D => P u ∧ u ⟨w, hwU⟩ = d₀)
  let A₁ := Finset.univ.filter (fun u : SectionOn U D => P u ∧ u ⟨w, hwU⟩ = d₁)
  have hpart : (∑ u : SectionOn U D, if P u then (-1 : ℤ) ^ cnt u else 0) =
      (∑ u ∈ A₀, (-1 : ℤ) ^ cnt u) + (∑ u ∈ A₁, (-1 : ℤ) ^ cnt u) := by
    rw [← Finset.sum_filter,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter P) (fun u => u ⟨w, hwU⟩ = d₀)]
    congr 1
    · refine Finset.sum_congr (by ext u; simp [A₀]) (fun _ _ => rfl)
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u; simp only [A₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hP, hne⟩ => ⟨hP, (hP.2.1 ⟨w, hwU⟩).resolve_left hne⟩,
             fun ⟨hP, h1⟩ => ⟨hP, fun h0 => hd (h0.symm.trans h1)⟩⟩
  rw [hpart]
  have hbij : (∑ u ∈ A₁, (-1 : ℤ) ^ cnt u) = ∑ u ∈ A₀, -((-1 : ℤ) ^ cnt u) := by
    symm; refine Finset.sum_bij (fun u _ => flip u) ?_ ?_ ?_ ?_
    · intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨⟨hres, hval, hout⟩, hw0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨funext (fun ⟨x, hx⟩ => ?_),
        fun x => by dsimp only [flip]; split_ifs <;> simp [hval x],
        fun x hxF => by simp [flip, show x.1 ≠ w from fun h => hxF (h.symm ▸ hwF), hout x hxF]⟩,
        by simp [flip, hw0]⟩
      simp [restrictSection, flip, show x ≠ w from fun h => hwW (h ▸ hx), ← congrFun hres ⟨x, hx⟩]
    · intro u₁ hu₁ u₂ hu₂ heq; funext x
      by_cases hxw : x.1 = w
      · rw [show x = ⟨w, hwU⟩ from Subtype.ext hxw]
        exact (Finset.mem_filter.mp hu₁).2.2.trans (Finset.mem_filter.mp hu₂).2.2.symm
      · simpa [flip, hxw] using congrFun heq x
    · intro u hu; rcases (Finset.mem_filter.mp hu).2 with ⟨⟨hres, hval, hout⟩, hw1⟩
      refine ⟨flip u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨funext (fun ⟨x, hx⟩ => ?_),
        fun x => by dsimp only [flip]; split_ifs <;> simp [hval x],
        fun x hxF => by simp [flip, show x.1 ≠ w from fun h => hxF (h.symm ▸ hwF), hout x hxF]⟩,
        by simp [flip, hw1, Ne.symm hd]⟩, funext (fun x => ?_)⟩
      · simp [restrictSection, flip, show x ≠ w from fun h => hwW (h ▸ hx), ← congrFun hres ⟨x, hx⟩]
      · by_cases hxw : x.1 = w
        · have hx : x = ⟨w, hwU⟩ := Subtype.ext hxw
          subst hx; simp [flip, hw1, Ne.symm hd]
        · simp [flip, hxw]
    · intro u hu; have hw0 : u ⟨w, hwU⟩ = d₀ := (Finset.mem_filter.mp hu).2.2
      have hset : Finset.univ.filter (fun x : {x // x ∈ U} => x.1 ∈ F ∧ flip u x = d₁) =
          insert ⟨w, hwU⟩ (Finset.univ.filter (fun x : {x // x ∈ U} => x.1 ∈ F ∧ u x = d₁)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hxw : x = ⟨w, hwU⟩
        · subst hxw; simp [flip, hwF, hw0]
        · simp [flip, hxw, show x.1 ≠ w from fun h => hxw (Subtype.ext h)]
      have hcnt : cnt (flip u) = cnt u + 1 := by
        dsimp only [cnt]; rw [hset, Finset.card_insert_eq_ite, if_neg (by simp [hw0, hd])]
      rw [hcnt, pow_succ]; ring
  rw [hbij, ← Finset.sum_add_distrib]; simp

/-- Reusable alternating-cube lemma producing an explicit `ℤ`-formal solution through `(i₀, const d₀)`. -/
theorem formalSolution_int_of_forbidden_const
    (sys : ConstraintSystem V D I) (F : Finset V) (d₀ d₁ : D) (hd : d₀ ≠ d₁)
    (i₀ : I) (hi₀ : ¬ F ⊆ sys.C i₀)
    (h_notF : ∀ i : I, ¬ F ⊆ sys.C i → constSection d₀ ∈ sys.S i)
    (h_hasF : ∀ (i : I) (u : SectionOn (sys.C i) D),
      F ⊆ sys.C i →
      (∀ x : {x // x ∈ sys.C i}, u x = d₀ ∨ u x = d₁) →
      (∀ x : {x // x ∈ sys.C i}, x.1 ∉ F → u x = d₀) →
      (∃ x : {x // x ∈ sys.C i}, x.1 ∈ F ∧ u x = d₁) →
      u ∈ sys.S i) :
    HasFormalSolution ℤ sys i₀ (constSection d₀) := by
  classical
  let d1Count (U : Finset V) (u : SectionOn U D) : ℕ :=
    (Finset.univ.filter (fun x : {x // x ∈ U} => x.1 ∈ F ∧ u x = d₁)).card
  let isActive (U : Finset V) (u : SectionOn U D) : Prop :=
    (∀ x : {x // x ∈ U}, u x = d₀ ∨ u x = d₁) ∧
    (∀ x : {x // x ∈ U}, x.1 ∉ F → u x = d₀) ∧
    (∃ x : {x // x ∈ U}, x.1 ∈ F ∧ u x = d₁)
  let rawWeight (i : I) (u : SectionOn (sys.C i) D) : ℤ :=
    if F ⊆ sys.C i then if isActive (sys.C i) u then -((-1 : ℤ) ^ d1Count (sys.C i) u) else 0
    else if u = constSection d₀ then 1 else 0
  have hpush : ∀ (i : I) (W : Finset V) (hW : W ⊆ sys.C i) (t : SectionOn W D),
      pushforward ℤ hW (sys.S i) (fun u => rawWeight i u.1) t =
        if F ⊆ W then if isActive W t then -((-1 : ℤ) ^ d1Count W t) else 0
        else if t = constSection d₀ then 1 else 0 := by
    intro i W hW t
    have hsum_all : pushforward ℤ hW (sys.S i) (fun u => rawWeight i u.1) t =
        ∑ u : SectionOn (sys.C i) D, if restrictSection hW u = t then rawWeight i u else 0 := by
      unfold pushforward
      rw [Finset.sum_attach (sys.S i) (fun u => if restrictSection hW u = t then rawWeight i u else 0)]
      symm; refine Finset.sum_subset (Finset.subset_univ _) (fun u _ huS => ?_)
      by_cases hres : restrictSection hW u = t
      · rw [if_pos hres]; dsimp only [rawWeight]
        by_cases hF : F ⊆ sys.C i
        · rw [if_pos hF]
          by_cases hact : isActive (sys.C i) u
          · exact absurd (h_hasF i u hF hact.1 hact.2.1 hact.2.2) huS
          · rw [if_neg hact]
        · rw [if_neg hF]
          by_cases hconst : u = constSection d₀
          · subst hconst; exact absurd (h_notF i hF) huS
          · rw [if_neg hconst]
      · rw [if_neg hres]
    rw [hsum_all]
    have hconst_push :
        (∑ u : SectionOn (sys.C i) D,
          if restrictSection hW u = t then (if u = constSection d₀ then (1 : ℤ) else 0) else 0) =
        if t = constSection d₀ then 1 else 0 := by
      have hrew : (∑ u : SectionOn (sys.C i) D,
            if restrictSection hW u = t then (if u = constSection d₀ then (1 : ℤ) else 0) else 0) =
          ∑ u : SectionOn (sys.C i) D,
            if u = constSection d₀ then (if t = constSection d₀ then (1 : ℤ) else 0) else 0 :=
        Finset.sum_congr rfl (fun u _ => by
          by_cases hu : u = constSection d₀
          · subst hu
            have hres : restrictSection hW (constSection d₀) = constSection d₀ := rfl
            rw [hres]
            by_cases ht : t = constSection d₀
            · simp [ht]
            · simp [ht, Ne.symm ht]
          · simp [hu])
      rw [hrew, Finset.sum_ite_eq']; simp
    by_cases hFi : F ⊆ sys.C i
    · let inCube (U : Finset V) (u : SectionOn U D) : Prop :=
        (∀ x : {x // x ∈ U}, u x = d₀ ∨ u x = d₁) ∧ (∀ x : {x // x ∈ U}, x.1 ∉ F → u x = d₀)
      have hdecomp : ∀ (U : Finset V) (u : SectionOn U D),
          (if isActive U u then -((-1 : ℤ) ^ d1Count U u) else 0) =
          (if u = constSection d₀ then (1 : ℤ) else 0) -
          (if inCube U u then (-1 : ℤ) ^ d1Count U u else 0) := by
        intro U u; dsimp only [isActive, inCube]
        by_cases h0 : u = constSection d₀
        · subst h0
          have hno : ¬ ∃ x : {x // x ∈ U}, x.1 ∈ F ∧ constSection d₀ x = d₁ := fun ⟨_, _, h⟩ => hd h
          have hcnt : d1Count U (constSection d₀) = 0 := by
            dsimp only [d1Count]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun _ _ h => hd h.2
          simp [hno, hcnt, constSection]
        · by_cases hc : (∀ x : {x // x ∈ U}, u x = d₀ ∨ u x = d₁) ∧
              (∀ x : {x // x ∈ U}, x.1 ∉ F → u x = d₀)
          · have hex : ∃ x : {x // x ∈ U}, x.1 ∈ F ∧ u x = d₁ := by
              by_contra hnone; push_neg at hnone; apply h0; funext x
              by_cases hxF : x.1 ∈ F
              · exact (hc.1 x).resolve_right (hnone x hxF)
              · exact hc.2 x hxF
            simp [h0, hc, hex]
          · simp [h0, hc]
      have hsplit :
          (∑ u : SectionOn (sys.C i) D, if restrictSection hW u = t then rawWeight i u else 0) =
          (if t = constSection d₀ then (1 : ℤ) else 0) -
          (∑ u : SectionOn (sys.C i) D,
            if restrictSection hW u = t ∧ inCube (sys.C i) u then (-1 : ℤ) ^ d1Count (sys.C i) u else 0) := by
        rw [← hconst_push, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        dsimp only [rawWeight]; rw [if_pos hFi, hdecomp (sys.C i) u]
        by_cases h1 : restrictSection hW u = t <;> by_cases h2 : inCube (sys.C i) u <;> simp [h1, h2]
      rw [hsplit]
      by_cases hFW : F ⊆ W
      · rw [if_pos hFW, hdecomp W t]; congr 1
        let extT : SectionOn (sys.C i) D := fun x => if hx : x.1 ∈ W then t ⟨x.1, hx⟩ else d₀
        have hunique : ∀ u : SectionOn (sys.C i) D,
            (restrictSection hW u = t ∧ inCube (sys.C i) u) ↔ (u = extT ∧ inCube W t) := by
          intro u; constructor
          · rintro ⟨hres, h1, h2⟩
            refine ⟨funext (fun x => by
              dsimp only [extT]; split_ifs with hxW
              · exact congrFun hres ⟨x.1, hxW⟩
              · exact h2 x (fun hxF => hxW (hFW hxF))),
              fun x => by have := h1 ⟨x.1, hW x.2⟩; rwa [← congrFun hres x],
              fun x hxF => by have := h2 ⟨x.1, hW x.2⟩ hxF; rwa [← congrFun hres x]⟩
          · rintro ⟨rfl, ht1, ht2⟩
            refine ⟨funext (fun x => by simp [restrictSection, extT, x.2]),
              fun x => by dsimp only [extT]; split_ifs with hxW; exact ht1 ⟨x.1, hxW⟩; exact Or.inl rfl,
              fun x hxF => by dsimp only [extT]; split_ifs with hxW; exact ht2 ⟨x.1, hxW⟩ hxF; rfl⟩
        have hcnt_eq : d1Count (sys.C i) extT = d1Count W t := by
          dsimp only [d1Count]
          refine Finset.card_bij (fun x hx => ⟨x.1, hFW (Finset.mem_filter.mp hx).2.1⟩)
            (fun x hx => by
              have hx' := (Finset.mem_filter.mp hx).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'.1, by simpa [extT, hFW hx'.1] using hx'.2⟩)
            (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
            (fun y hy => by
              have hy' := (Finset.mem_filter.mp hy).2
              exact ⟨⟨y.1, hW y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.1, by simp [extT, y.2, hy'.2]⟩, rfl⟩)
        have hrew : (∑ u : SectionOn (sys.C i) D,
              if restrictSection hW u = t ∧ inCube (sys.C i) u then (-1 : ℤ) ^ d1Count (sys.C i) u else 0) =
            ∑ u : SectionOn (sys.C i) D,
              if u = extT then (if inCube W t then (-1 : ℤ) ^ d1Count W t else 0) else 0 := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          by_cases hc : restrictSection hW u = t ∧ inCube (sys.C i) u
          · have hc' := (hunique u).mp hc
            rw [if_pos hc, if_pos hc'.1, if_pos hc'.2, hc'.1, hcnt_eq]
          · rw [if_neg hc]
            by_cases hu : u = extT
            · have hnot : ¬ inCube W t := fun h => hc ((hunique u).mpr ⟨hu, h⟩); simp [hu, hnot]
            · simp [hu]
        rw [hrew, Finset.sum_ite_eq']; simp
      · rw [if_neg hFW]
        rcases Finset.not_subset.mp hFW with ⟨w, hwF, hwW⟩
        rw [alternating_cube_sum_eq_zero_of_missing hW F hFi d₀ d₁ hd t hwF hwW, sub_zero]
    · rw [if_neg (fun h => hFi (h.trans hW)), ← hconst_push]
      exact Finset.sum_congr rfl (fun u _ => by dsimp only [rawWeight]; rw [if_neg hFi])
  refine ⟨⟨fun i u => rawWeight i u.1, fun u => by dsimp only [rawWeight]; rw [if_neg hi₀], fun i j t => ?_⟩⟩
  rw [hpush i (sys.C i ∩ sys.C j) Finset.inter_subset_left t,
      hpush j (sys.C i ∩ sys.C j) Finset.inter_subset_right t]

/-- Target 3: Smallest failure undetected by any commutative ring
(`V = Fin 3`, `D = Bool`, 3 contexts `{0,1}, {1,2}, {2,0}`). -/
def triangleCtx : Fin 3 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 0}

def triangleS : ∀ i : Fin 3, Finset (SectionOn (triangleCtx i) Bool)
  | 0 => Finset.univ.filter (fun u => u ⟨0, by decide⟩ = u ⟨1, by decide⟩)
  | 1 => Finset.univ.filter (fun u => u ⟨1, by decide⟩ = u ⟨2, by decide⟩)
  | 2 => Finset.univ.filter (fun u => ¬ (u ⟨2, by decide⟩ = false ∧ u ⟨0, by decide⟩ = false))

def triangleUndetectedSystem : ConstraintSystem (Fin 3) Bool (Fin 3) where
  C := triangleCtx
  covers x := by fin_cases x; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩
  S := triangleS
  nonempty i := by fin_cases i <;> exact ⟨fun _ => true, by simp [triangleS]⟩
  consistent i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · ext t
      have hcard : (triangleCtx i ∩ triangleCtx j).card = 1 := by revert i j hij; decide
      rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
      have hxmem : x ∈ triangleCtx i ∩ triangleCtx j := by rw [hx]; exact Finset.mem_singleton_self x
      have hmem_any : ∀ (e : Fin 3) (hsub : triangleCtx i ∩ triangleCtx j ⊆ triangleCtx e),
          t ∈ (triangleS e).image (restrictSection hsub) := by
        intro e hsub; let d := t ⟨x, hxmem⟩; have hxe := hsub hxmem
        refine Finset.mem_image.mpr ?_
        fin_cases e
        · exact ⟨fun _ => d, by simp [triangleS], funext (fun ⟨y, hy⟩ => by cases Finset.mem_singleton.mp (hx ▸ hy); rfl)⟩
        · exact ⟨fun _ => d, by simp [triangleS], funext (fun ⟨y, hy⟩ => by cases Finset.mem_singleton.mp (hx ▸ hy); rfl)⟩
        · refine ⟨fun y => if y.1 = x then d else true, ?_, funext (fun ⟨y, hy⟩ => by
            cases Finset.mem_singleton.mp (hx ▸ hy); simp [restrictSection, d])⟩
          simp only [triangleS, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases x <;> simp_all [triangleCtx]
      exact ⟨fun _ => hmem_any j Finset.inter_subset_right,
             fun _ => hmem_any i Finset.inter_subset_left⟩

theorem target3_triangle_is_failure :
    IsFailure triangleUndetectedSystem 0 (constSection false) := by
  refine ⟨by simp [triangleUndetectedSystem, triangleS, constSection], ?_⟩
  rintro ⟨g, hg, hg0⟩
  have h0 : g 0 = false := congrFun hg0 ⟨0, by decide⟩
  have h1 : g 1 = false := congrFun hg0 ⟨1, by decide⟩
  have h12 : g 1 = g 2 := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 1)).2
  have h20 : ¬ (g 2 = false ∧ g 0 = false) := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 2)).2
  exact h20 ⟨h12.symm.trans h1, h0⟩

theorem target3_triangle_has_int_formal :
    HasFormalSolution ℤ triangleUndetectedSystem 0 (constSection false) := by
  refine formalSolution_int_of_forbidden_const triangleUndetectedSystem ({2, 0} : Finset (Fin 3))
    false true (by decide) 0 (by decide) ?_ ?_
  · intro i hi; fin_cases i
    · simp [triangleUndetectedSystem, triangleS, constSection]
    · simp [triangleUndetectedSystem, triangleS, constSection]
    · exact absurd (by decide) hi
  · intro i u hi _ _ hex; fin_cases i
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · simp only [triangleUndetectedSystem, triangleS, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨h2, h0⟩; rcases hex with ⟨⟨x, hx⟩, hxF, hx1⟩
      fin_cases x
      · rw [h0] at hx1; cases hx1
      · exact absurd hxF (by decide)
      · rw [h2] at hx1; cases hx1

/-- Target 3: No commutative ring detects the triangle failure. -/
theorem target3_triangle_undetected_by_all_rings (K : Type k) [CommRing K] :
    ¬ DetectedBy K triangleUndetectedSystem 0 (constSection false) :=
  fun h => detectedBy_int_of_detectedBy K h target3_triangle_has_int_formal

/-! ## Section 5: Countermodel Required (Formal Solution Through Every Local Solution, No Global Solution) -/

def k4Edge : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

lemma k4Edge_ne (i : Fin 6) : (k4Edge i).1 ≠ (k4Edge i).2 := by fin_cases i <;> decide

def k4Ctx (i : Fin 6) : Finset (Fin 4) := {(k4Edge i).1, (k4Edge i).2}

lemma k4Edge_fst_mem (i : Fin 6) : (k4Edge i).1 ∈ k4Ctx i := by simp [k4Ctx]
lemma k4Edge_snd_mem (i : Fin 6) : (k4Edge i).2 ∈ k4Ctx i := by simp [k4Ctx]

def k4ColorS (i : Fin 6) : Finset (SectionOn (k4Ctx i) (ZMod 3)) :=
  Finset.univ.filter (fun u => u ⟨(k4Edge i).1, k4Edge_fst_mem i⟩ ≠ u ⟨(k4Edge i).2, k4Edge_snd_mem i⟩)

/-- Countermodel: 3-coloring of `K₄` (`V = Fin 4`, `D = ZMod 3`, 6 edge contexts). -/
def k4ColoringSystem : ConstraintSystem (Fin 4) (ZMod 3) (Fin 6) where
  C := k4Ctx
  covers x := by fin_cases x; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩; exact ⟨2, by decide⟩
  S := k4ColorS
  nonempty i := ⟨fun x => if x.1 = (k4Edge i).1 then 0 else 1, by
    simp only [k4ColorS, Finset.mem_filter, Finset.mem_univ, true_and, if_pos rfl,
      if_neg (k4Edge_ne i).symm]; decide⟩
  consistent i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · ext t
      have hcard : (k4Ctx i ∩ k4Ctx j).card ≤ 1 := by revert i j hij; decide
      have hmem_any : ∀ (e : Fin 6) (hsub : k4Ctx i ∩ k4Ctx j ⊆ k4Ctx e),
          t ∈ (k4ColorS e).image (restrictSection hsub) := by
        intro e hsub
        by_cases hne : (k4Ctx i ∩ k4Ctx j).Nonempty
        · rcases hne with ⟨x, hx⟩
          have hxall : ∀ y ∈ k4Ctx i ∩ k4Ctx j, y = x := fun y hy => by
            by_contra hne'; have h2 : ({x, y} : Finset (Fin 4)).card = 2 := by simp [Ne.symm hne']
            have := Finset.card_le_card (show ({x, y} : Finset (Fin 4)) ⊆ k4Ctx i ∩ k4Ctx j by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
            omega
          let d := t ⟨x, hx⟩
          refine Finset.mem_image.mpr ⟨fun y => if y.1 = x then d else d + 1, ?_, funext (fun ⟨y, hy⟩ => by
            cases hxall y hy; simp [restrictSection, d])⟩
          simp only [k4ColorS, Finset.mem_filter, Finset.mem_univ, true_and]
          have hxe := hsub hx; simp only [k4Ctx, Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · rw [if_pos rfl, if_neg (k4Edge_ne e).symm]; intro h
            exact absurd (show (0 : ZMod 3) = 1 by linear_combination h) (by decide)
          · rw [if_neg (k4Edge_ne e), if_pos rfl]; intro h
            exact absurd (show (1 : ZMod 3) = 0 by linear_combination h) (by decide)
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          refine Finset.mem_image.mpr ⟨fun y => if y.1 = (k4Edge e).1 then 0 else 1, ?_,
            funext (fun ⟨_, hy⟩ => by rw [hne] at hy; simp at hy)⟩
          simp only [k4ColorS, Finset.mem_filter, Finset.mem_univ, true_and, if_pos rfl,
            if_neg (k4Edge_ne e).symm]; decide
      exact ⟨fun _ => hmem_any j Finset.inter_subset_right,
             fun _ => hmem_any i Finset.inter_subset_left⟩

theorem countermodel_k4_no_global_solution : ¬ HasGlobalSolution k4ColoringSystem := by
  rintro ⟨g, hg⟩
  rcases Fintype.exists_ne_map_eq_of_card_lt g (by simp : Fintype.card (ZMod 3) < Fintype.card (Fin 4)) with
    ⟨x, y, hxy, hgx⟩
  have hex : ∃ i : Fin 6, ((k4Edge i).1 = x ∧ (k4Edge i).2 = y) ∨
      ((k4Edge i).1 = y ∧ (k4Edge i).2 = x) := by
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
  rcases hex with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have := (Finset.mem_filter.mp (hg i)).2; simp only [restrictGlobal, h1, h2] at this; exact this hgx
  · have := (Finset.mem_filter.mp (hg i)).2; simp only [restrictGlobal, h1, h2] at this; exact this hgx.symm

private def mkEdgeSec (i : Fin 6) (a b : ZMod 3) : SectionOn (k4Ctx i) (ZMod 3) :=
  fun x => if x.1 = (k4Edge i).1 then a else b

private lemma mkEdgeSec_mem (i : Fin 6) {a b : ZMod 3} (h : a ≠ b) :
    mkEdgeSec i a b ∈ k4ColorS i := by
  simp [k4ColorS, mkEdgeSec, (k4Edge_ne i).symm, h]

/-- Countermodel (over `ℤ`): formal solution through EVERY local section of `k4ColoringSystem`. -/
theorem countermodel_k4_formal_solution_every_local_int
    (i₀ : Fin 6) (s : SectionOn (k4ColoringSystem.C i₀) (ZMod 3))
    (hs : s ∈ k4ColoringSystem.S i₀) :
    HasFormalSolution ℤ k4ColoringSystem i₀ s := by
  let a : ZMod 3 := s ⟨(k4Edge i₀).1, k4Edge_fst_mem i₀⟩
  let b : ZMod 3 := s ⟨(k4Edge i₀).2, k4Edge_snd_mem i₀⟩
  have hab : a ≠ b := (Finset.mem_filter.mp hs).2
  let c : ZMod 3 := -(a + b)
  have h2z : (2 : ZMod 3) = -1 := by decide
  have hca : c ≠ a := fun h => hab (by linear_combination h + a * h2z)
  have hcb : c ≠ b := fun h => hab (by linear_combination -h - b * h2z)
  let col : Fin 4 → ZMod 3 := fun x =>
    if x = (k4Edge i₀).1 then a else if x = (k4Edge i₀).2 then b else c
  let w (i : Fin 6) (u : {u // u ∈ k4ColorS i}) : ℤ :=
    if col (k4Edge i).1 ≠ col (k4Edge i).2 then
      if u.1 = mkEdgeSec i (col (k4Edge i).1) (col (k4Edge i).2) then 1 else 0
    else
      (if u.1 = mkEdgeSec i c a then 1 else 0) -
      (if u.1 = mkEdgeSec i b a then 1 else 0) +
      (if u.1 = mkEdgeSec i b c then 1 else 0)
  have hs_eq : s = mkEdgeSec i₀ (col (k4Edge i₀).1) (col (k4Edge i₀).2) := by
    funext ⟨x, hx⟩; simp only [col, if_pos rfl, if_neg (k4Edge_ne i₀).symm]
    simp only [k4ColoringSystem, k4Ctx, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp [mkEdgeSec, a]
    · simp [mkEdgeSec, b, (k4Edge_ne i₀).symm]
  have hsum1 : ∀ i : Fin 6, ∑ u ∈ (k4ColorS i).attach, w i u = 1 := by
    intro i; by_cases hne : col (k4Edge i).1 ≠ col (k4Edge i).2
    · simp only [w, if_pos hne]
      simpa using sum_ite_attach_single (k4ColorS i) _ (mkEdgeSec_mem i hne) (fun _ => True) (1 : ℤ)
    · simp only [w, if_neg hne]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 := sum_ite_attach_single (k4ColorS i) _ (mkEdgeSec_mem i hca) (fun _ => True) (1 : ℤ)
      have h2 := sum_ite_attach_single (k4ColorS i) _ (mkEdgeSec_mem i hab.symm) (fun _ => True) (1 : ℤ)
      have h3 := sum_ite_attach_single (k4ColorS i) _ (mkEdgeSec_mem i hcb.symm) (fun _ => True) (1 : ℤ)
      simp only [ite_true] at h1 h2 h3; rw [h1, h2, h3]; ring
  have hmarg : ∀ (i : Fin 6) (x : Fin 4) (hx : x ∈ k4Ctx i) (d : ZMod 3),
      (∑ u ∈ (k4ColorS i).attach, if u.1 ⟨x, hx⟩ = d then w i u else 0) =
        if col x = d then 1 else 0 := by
    intro i x hx d; by_cases hne : col (k4Edge i).1 ≠ col (k4Edge i).2
    · simp only [w, if_pos hne]
      rw [sum_ite_attach_single (k4ColorS i) _ (mkEdgeSec_mem i hne) (fun u => u ⟨x, hx⟩ = d) (1 : ℤ)]
      simp only [k4Ctx, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [mkEdgeSec, (k4Edge_ne i).symm]
    · simp only [w, if_neg hne]
      push_neg at hne
      have hcol_c : col (k4Edge i).1 = c ∧ col (k4Edge i).2 = c := by
        dsimp only [col] at hne ⊢
        by_cases h1 : (k4Edge i).1 = (k4Edge i₀).1
        · simp only [if_pos h1] at hne
          have h2 : (k4Edge i).2 ≠ (k4Edge i₀).1 := fun h => k4Edge_ne i (h1.trans h.symm)
          simp only [if_neg h2] at hne
          by_cases h3 : (k4Edge i).2 = (k4Edge i₀).2
          · simp only [if_pos h3] at hne; exact absurd hne hab
          · simp only [if_neg h3] at hne; exact absurd hne hca.symm
        · simp only [if_neg h1] at hne ⊢
          by_cases h2 : (k4Edge i).1 = (k4Edge i₀).2
          · simp only [if_pos h2] at hne
            by_cases h3 : (k4Edge i).2 = (k4Edge i₀).1
            · simp only [if_pos h3] at hne; exact absurd hne hab.symm
            · simp only [if_neg h3] at hne
              have h4 : (k4Edge i).2 ≠ (k4Edge i₀).2 := fun h => k4Edge_ne i (h2.trans h.symm)
              simp only [if_neg h4] at hne; exact absurd hne hcb.symm
          · simp only [if_neg h2] at hne ⊢
            by_cases h3 : (k4Edge i).2 = (k4Edge i₀).1
            · simp only [if_pos h3] at hne; exact absurd hne hca
            · simp only [if_neg h3] at hne ⊢
              by_cases h4 : (k4Edge i).2 = (k4Edge i₀).2
              · simp only [if_pos h4] at hne; exact absurd hne hcb
              · simp only [if_neg h4] at hne ⊢; exact ⟨rfl, rfl⟩
      have hrew : (∑ u ∈ (k4ColorS i).attach,
            if u.1 ⟨x, hx⟩ = d then
              ((if u.1 = mkEdgeSec i c a then (1 : ℤ) else 0) -
               (if u.1 = mkEdgeSec i b a then 1 else 0) +
               (if u.1 = mkEdgeSec i b c then 1 else 0)) else 0) =
          (∑ u ∈ (k4ColorS i).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkEdgeSec i c a then (1 : ℤ) else 0) else 0) -
          (∑ u ∈ (k4ColorS i).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkEdgeSec i b a then (1 : ℤ) else 0) else 0) +
          (∑ u ∈ (k4ColorS i).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkEdgeSec i b c then (1 : ℤ) else 0) else 0) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring)
      rw [hrew,
          sum_ite_attach_single (k4ColorS i) _ (mkEdgeSec_mem i hca) (fun u => u ⟨x, hx⟩ = d) (1 : ℤ),
          sum_ite_attach_single (k4ColorS i) _ (mkEdgeSec_mem i hab.symm) (fun u => u ⟨x, hx⟩ = d) (1 : ℤ),
          sum_ite_attach_single (k4ColorS i) _ (mkEdgeSec_mem i hcb.symm) (fun u => u ⟨x, hx⟩ = d) (1 : ℤ)]
      simp only [k4Ctx, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp only [mkEdgeSec, if_pos rfl, hcol_c.1]
        by_cases h1 : c = d <;> by_cases h2 : b = d <;> simp [h1, h2]
      · simp only [mkEdgeSec, if_neg (k4Edge_ne i).symm, hcol_c.2]
        by_cases h1 : a = d <;> by_cases h2 : c = d <;> simp [h1, h2]
  refine ⟨⟨w, fun u => by dsimp only [w]; rw [if_pos (by simp [col, (k4Edge_ne i₀).symm, hab]), ← hs_eq], fun i j t => ?_⟩⟩
  by_cases hij : i = j
  · subst hij; rfl
  · have hcase : k4Ctx i ∩ k4Ctx j = ∅ ∨ ∃ x : Fin 4, k4Ctx i ∩ k4Ctx j = {x} := by revert i j hij; decide
    rcases hcase with hemp | ⟨x, hsing⟩
    · exact pushforward_eq_of_inter_eq_empty hemp (k4ColorS i) (k4ColorS j) (w i) (w j)
        ((hsum1 i).trans (hsum1 j).symm) t
    · have hx : x ∈ k4Ctx i ∩ k4Ctx j := by rw [hsing]; exact Finset.mem_singleton_self x
      exact pushforward_eq_of_inter_eq_singleton hsing (Finset.mem_inter.mp hx).1
        (Finset.mem_inter.mp hx).2 (k4ColorS i) (k4ColorS j) (w i) (w j)
        (fun d => (hmarg i x _ d).trans (hmarg j x _ d).symm) t

/-- Countermodel (over every commutative ring `K`): formal solution through EVERY local section! -/
theorem countermodel_k4_formal_solution_every_local_all_rings (K : Type k) [CommRing K]
    (i₀ : Fin 6) (s : SectionOn (k4ColoringSystem.C i₀) (ZMod 3))
    (hs : s ∈ k4ColoringSystem.S i₀) :
    HasFormalSolution K k4ColoringSystem i₀ s := by
  rcases countermodel_k4_formal_solution_every_local_int i₀ s hs with ⟨sol⟩
  exact ⟨sol.mapRingHom (Int.castRingHom K)⟩

/-! ## Section 6: Target 5 (Abelian Coset Pullbacks) and Target 2 (Submodule Cosets) -/

/-- Character separation for finite abelian groups of exponent dividing `m > 0`. -/
theorem exists_addMonoidHom_zmod_ne_zero {Q : Type*} [AddCommGroup Q] [Fintype Q]
    (m : ℕ) (hm_pos : 0 < m) (hm : ∀ q : Q, m • q = 0)
    (q₀ : Q) (hq₀ : q₀ ≠ 0) :
    ∃ ψ : Q →+ ZMod m, ψ q₀ ≠ 0 := by
  classical
  haveI : NeZero m := ⟨Nat.ne_of_gt hm_pos⟩
  have hzmod_div : ∀ {r t : ℕ} (hr : 0 < r) (hrt : m = r * t) (y : ZMod m),
      t • y = 0 → ∃ z : ZMod m, r • z = y := by
    intro r t hr hrt y hty
    have ht : 0 < t := by by_contra h; push_neg at h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at hrt; omega
    have hcast : ((t * y.val : ℕ) : ZMod m) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; simpa [nsmul_eq_mul] using hty
    have hdvd : m ∣ t * y.val := (ZMod.natCast_eq_zero_iff (t * y.val) m).mp hcast
    rw [hrt, mul_comm r t] at hdvd
    rcases (Nat.mul_dvd_mul_iff_left ht).mp hdvd with ⟨c, hc⟩
    exact ⟨(c : ZMod m), by rw [nsmul_eq_mul, ← Nat.cast_mul, ← hc, ZMod.natCast_zmod_val]⟩
  have hmin_period : ∀ (H : AddSubgroup Q) (a : Q),
      ∃ r : ℕ, 0 < r ∧ r ∣ m ∧ r • a ∈ H ∧ ∀ n : ℤ, n • a ∈ H ↔ (r : ℤ) ∣ n := by
    intro H a
    have hex : ∃ n : ℕ, 0 < n ∧ n • a ∈ H := ⟨m, hm_pos, by rw [hm a]; exact H.zero_mem⟩
    let r := Nat.find hex
    have hr_spec : 0 < r ∧ r • a ∈ H := Nat.find_spec hex
    have hiff : ∀ n : ℤ, n • a ∈ H ↔ (r : ℤ) ∣ n := by
      intro n; constructor
      · intro hn
        have hr_ne : (r : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt hr_spec.1)
        have hrem_nn : 0 ≤ n % (r : ℤ) := Int.emod_nonneg n hr_ne
        have hrem_lt : n % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos n (Int.natCast_pos.mpr hr_spec.1)
        have hrem_mem : (n % (r : ℤ)) • a ∈ H := by
          have hdiv : (n % (r : ℤ)) = n - (r : ℤ) * (n / (r : ℤ)) := by linarith [Int.ediv_add_emod n (r : ℤ)]
          rw [hdiv, sub_zsmul]; refine H.sub_mem hn ?_
          rw [mul_comm, mul_zsmul, natCast_zsmul]; exact H.zsmul_mem hr_spec.2 _
        have hrem0 : n % (r : ℤ) = 0 := by
          by_contra hne
          have hnat : ((n % (r : ℤ)).toNat) • a ∈ H := by
            rw [← natCast_zsmul, Int.toNat_of_nonneg hrem_nn]; exact hrem_mem
          exact Nat.find_min hex (by omega) ⟨by omega, hnat⟩
        exact Int.dvd_of_emod_eq_zero hrem0
      · rintro ⟨q, rfl⟩; rw [mul_comm, mul_zsmul, natCast_zsmul]; exact H.zsmul_mem hr_spec.2 q
    exact ⟨r, hr_spec.1, Int.natCast_dvd_natCast.mp ((hiff m).mp (by rw [natCast_zsmul, hm a]; exact H.zero_mem)),
           hr_spec.2, hiff⟩
  let H₀ := AddSubgroup.zmultiples q₀
  rcases hmin_period ⊥ q₀ with ⟨d, hd_pos, ⟨c, hmc⟩, hd0, hd_iff⟩
  have hd_gt1 : 1 < d := by
    by_contra hle; have hd1 : d = 1 := by omega
    rw [hd1, one_nsmul] at hd0; exact hq₀ (AddSubgroup.mem_bot.mp hd0)
  have hc_pos : 0 < c := by by_contra h; push_neg at h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at hmc; omega
  have hc_lt : c < m := by nlinarith
  have hψ₀_wd : ∀ {n₁ n₂ : ℤ}, n₁ • q₀ = n₂ • q₀ →
      ((n₁ * (c : ℤ) : ℤ) : ZMod m) = ((n₂ * (c : ℤ) : ℤ) : ZMod m) := by
    intro n₁ n₂ heq
    have hsub : (n₁ - n₂) • q₀ ∈ (⊥ : AddSubgroup Q) := by rw [sub_zsmul, heq, sub_self]; exact AddSubgroup.zero_mem _
    rcases (hd_iff (n₁ - n₂)).mp hsub with ⟨q, hq⟩
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨q, ?_⟩
    have h1 : n₁ * (c : ℤ) - n₂ * (c : ℤ) = (n₁ - n₂) * (c : ℤ) := by ring
    rw [h1, hq, hmc]; push_cast; ring
  let coeff₀ (x : H₀) : ℤ := (AddSubgroup.mem_zmultiples_iff.mp x.2).choose
  have hcoeff₀ (x : H₀) : coeff₀ x • q₀ = x.1 := (AddSubgroup.mem_zmultiples_iff.mp x.2).choose_spec
  let ψ₀ : H₀ →+ ZMod m :=
    { toFun := fun x => ((coeff₀ x * (c : ℤ) : ℤ) : ZMod m)
      map_zero' := by
        simpa using hψ₀_wd (show coeff₀ 0 • q₀ = (0 : ℤ) • q₀ by rw [hcoeff₀ 0, zero_zsmul]; rfl)
      map_add' := fun x y => by
        rw [hψ₀_wd (show coeff₀ (x + y) • q₀ = (coeff₀ x + coeff₀ y) • q₀ by
          rw [add_zsmul, hcoeff₀ x, hcoeff₀ y, hcoeff₀ (x + y)]; rfl)]
        push_cast; ring }
  have hψ₀_ne : ψ₀ ⟨q₀, AddSubgroup.mem_zmultiples q₀⟩ ≠ 0 := by
    dsimp only [ψ₀]
    rw [hψ₀_wd (show coeff₀ ⟨q₀, AddSubgroup.mem_zmultiples q₀⟩ • q₀ = (1 : ℤ) • q₀ by
      rw [hcoeff₀, one_zsmul]), one_mul, Int.cast_natCast]
    intro hz; exact absurd (Nat.le_of_dvd hc_pos ((ZMod.natCast_eq_zero_iff c m).mp hz)) (not_le_of_gt hc_lt)
  let Good (H : AddSubgroup Q) : Prop := ∃ (hq : q₀ ∈ H) (ψ : H →+ ZMod m), ψ ⟨q₀, hq⟩ ≠ 0
  let goodSets : Finset (Finset Q) :=
    Finset.univ.filter (fun S : Finset Q => ∃ H : AddSubgroup Q, (∀ x, x ∈ S ↔ x ∈ H) ∧ Good H)
  rcases Finset.exists_max_image goodSets Finset.card
      ⟨Finset.univ.filter (· ∈ H₀), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, H₀, fun _ => by simp, AddSubgroup.mem_zmultiples q₀, ψ₀, hψ₀_ne⟩⟩ with
    ⟨Smax, hSmax_mem, hSmax_max⟩
  rcases (Finset.mem_filter.mp hSmax_mem).2 with ⟨H, hHS, hqH, ψ, hψ_ne⟩
  have hall : ∀ a : Q, a ∈ H := by
    intro a; by_contra ha
    rcases hmin_period H a with ⟨r, hr_pos, ⟨t, hmt⟩, hraH, hr_iff⟩
    have hty : t • ψ ⟨r • a, hraH⟩ = 0 := by
      rw [← map_nsmul, show t • (⟨r • a, hraH⟩ : H) = 0 from Subtype.ext (by
        change t • (r • a) = 0; rw [← mul_nsmul, ← hmt, hm a]), map_zero]
    rcases hzmod_div hr_pos hmt (ψ ⟨r • a, hraH⟩) hty with ⟨z, hz⟩
    let H' : AddSubgroup Q := H ⊔ AddSubgroup.zmultiples a
    have hH'_mem : ∀ x, x ∈ H' ↔ ∃ h ∈ H, ∃ n : ℤ, h + n • a = x := fun x => by
      simp only [H', AddSubgroup.mem_sup, AddSubgroup.mem_zmultiples_iff]
      exact ⟨fun ⟨h, hh, _, ⟨n, rfl⟩, rfl⟩ => ⟨h, hh, n, rfl⟩, fun ⟨h, hh, n, rfl⟩ => ⟨h, hh, n • a, ⟨n, rfl⟩, rfl⟩⟩
    have hwd : ∀ {h₁ h₂ : Q} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) {n₁ n₂ : ℤ},
        h₁ + n₁ • a = h₂ + n₂ • a → ψ ⟨h₁, hh₁⟩ + n₁ • z = ψ ⟨h₂, hh₂⟩ + n₂ • z := by
      intro h₁ h₂ hh₁ hh₂ n₁ n₂ heq
      have hdiff : (n₁ - n₂) • a = h₂ - h₁ := by
        rw [sub_zsmul, sub_eq_iff_eq_add, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm]; exact heq
      rcases (hr_iff (n₁ - n₂)).mp (by rw [hdiff]; exact H.sub_mem hh₂ hh₁) with ⟨q, hq⟩
      have hH_eq : (⟨h₂, hh₂⟩ : H) - ⟨h₁, hh₁⟩ = q • ⟨r • a, hraH⟩ :=
        Subtype.ext (by change h₂ - h₁ = q • (r • a); rw [← hdiff, hq, mul_comm, mul_zsmul, natCast_zsmul])
      have hψ_diff : ψ ⟨h₂, hh₂⟩ - ψ ⟨h₁, hh₁⟩ = n₁ • z - n₂ • z := by
        rw [← map_sub, hH_eq, map_zsmul, ← hz, ← natCast_zsmul, ← mul_zsmul, mul_comm, ← hq, sub_zsmul]
      rw [← sub_eq_sub_iff_add_eq_add, ← neg_sub (ψ ⟨h₂, hh₂⟩), hψ_diff]; abel
    let pH (x : H') : Q := ((hH'_mem x.1).mp x.2).choose
    have hpH (x : H') : pH x ∈ H := ((hH'_mem x.1).mp x.2).choose_spec.1
    let pN (x : H') : ℤ := ((hH'_mem x.1).mp x.2).choose_spec.2.choose
    have hpeq (x : H') : pH x + pN x • a = x.1 := ((hH'_mem x.1).mp x.2).choose_spec.2.choose_spec
    let ψ' : H' →+ ZMod m :=
      { toFun := fun x => ψ ⟨pH x, hpH x⟩ + pN x • z
        map_zero' := by simpa using hwd (hpH 0) H.zero_mem (by simpa using hpeq 0)
        map_add' := fun x y => by
          have hxy : pH (x + y) + pN (x + y) • a = (pH x + pH y) + (pN x + pN y) • a := by
            rw [hpeq (x + y), add_zsmul]; change x.1 + y.1 = _; rw [← hpeq x, ← hpeq y]; abel
          rw [hwd (hpH (x + y)) (H.add_mem (hpH x) (hpH y)) hxy, add_zsmul]
          have hadd : ψ ⟨pH x + pH y, H.add_mem (hpH x) (hpH y)⟩ = ψ ⟨pH x, hpH x⟩ + ψ ⟨pH y, hpH y⟩ := by
            simpa using ψ.map_add ⟨pH x, hpH x⟩ ⟨pH y, hpH y⟩
          rw [hadd]; abel }
    have hqH' : q₀ ∈ H' := (hH'_mem q₀).mpr ⟨q₀, hqH, 0, by simp⟩
    have hψ'_ne : ψ' ⟨q₀, hqH'⟩ ≠ 0 := by
      dsimp only [ψ']; rw [hwd (hpH ⟨q₀, hqH'⟩) hqH (by simpa using hpeq ⟨q₀, hqH'⟩)]; simpa using hψ_ne
    let S' : Finset Q := Finset.univ.filter (· ∈ H')
    have hS'_mem : S' ∈ goodSets := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, H', fun _ => by simp [S'], hqH', ψ', hψ'_ne⟩
    have hss : Smax ⊂ S' := Finset.ssubset_iff_subset_ne.mpr
      ⟨fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hH'_mem x).mpr ⟨x, (hHS x).mp hx, 0, by simp⟩⟩,
       fun heq => ha ((hHS a).mp (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hH'_mem a).mpr ⟨0, H.zero_mem, 1, by simp⟩⟩))⟩
    exact absurd (hSmax_max S' hS'_mem) (not_le_of_gt (Finset.card_lt_card hss))
  exact ⟨{ toFun := fun q => ψ ⟨q, hall q⟩
           map_zero' := by simpa using ψ.map_zero
           map_add' := fun x y => by simpa using ψ.map_add ⟨x, hall x⟩ ⟨y, hall y⟩ }, by simpa using hψ_ne⟩

/-- Target 5 condition (strictly weaker than Target 2's submodule cosets):
each variable maps surjectively onto a finite abelian group `A x` of exponent dividing `m`,
and every `S i` is the pullback of a coset of an additive subgroup of `∀ x ∈ C i, A x`. -/
structure AbelianCosetPullback (sys : ConstraintSystem V D I) (m : ℕ) where
  hm_pos : 0 < m
  A : V → Type a
  instGrp : ∀ x : V, AddCommGroup (A x)
  instFin : ∀ x : V, Fintype (A x)
  torsion : ∀ (x : V) (y : A x), m • y = 0
  φ : ∀ x : V, D → A x
  surj : ∀ x : V, Function.Surjective (φ x)
  W : ∀ i : I, AddSubgroup (∀ x : {x // x ∈ sys.C i}, A x.1)
  shift : ∀ i : I, (∀ x : {x // x ∈ sys.C i}, A x.1)
  mem_iff : ∀ (i : I) (u : SectionOn (sys.C i) D),
    u ∈ sys.S i ↔ (fun x => φ x.1 (u x)) - shift i ∈ W i

/-- Target 5: Every failure of an `AbelianCosetPullback` system of exponent `m` is detected by `ZMod m`. -/
theorem target5_abelian_coset_pullback_detected_zmod (sys : ConstraintSystem V D I) (m : ℕ)
    (P : AbelianCosetPullback sys m) :
    AllFailuresDetectedBy (ZMod m) sys := by
  classical
  letI := P.instGrp; letI := P.instFin
  intro i₀ s ⟨hs, hno_glob⟩ ⟨sol⟩
  let E := ∀ x : V, P.A x
  let T := (∀ x : {x // x ∈ sys.C i₀}, P.A x.1) ×
           (∀ i : I, (∀ x : {x // x ∈ sys.C i}, P.A x.1) ⧸ P.W i)
  let Φ : E →+ T :=
    { toFun := fun g => (fun x => g x.1, fun i => QuotientAddGroup.mk (fun x => g x.1))
      map_zero' := by ext <;> rfl
      map_add' := fun _ _ => by ext <;> rfl }
  let b : T := (fun x => P.φ x.1 (s x), fun i => QuotientAddGroup.mk (P.shift i))
  have hb_not_mem : b ∉ Φ.range := by
    rintro ⟨g, hg⟩
    have hg1 := congrArg Prod.fst hg
    have hg2 : ∀ i : I, QuotientAddGroup.mk (s := P.W i) (fun x : {x // x ∈ sys.C i} => g x.1) =
        QuotientAddGroup.mk (P.shift i) := fun i => congrFun (congrArg Prod.snd hg) i
    let f : V → D := fun x => if hx : x ∈ sys.C i₀ then s ⟨x, hx⟩ else (P.surj x (g x)).choose
    have hfφ : ∀ x : V, P.φ x (f x) = g x := fun x => by
      dsimp only [f]; split_ifs with hx
      · exact (congrFun hg1 ⟨x, hx⟩).symm
      · exact (P.surj x (g x)).choose_spec
    apply hno_glob
    refine ⟨f, fun i => ?_, funext (fun ⟨x, hx⟩ => by simp [restrictGlobal, f, hx])⟩
    rw [P.mem_iff i]
    have hneg := (P.W i).neg_mem (QuotientAddGroup.eq.mp (hg2 i))
    rwa [show (fun x : {x // x ∈ sys.C i} => P.φ x.1 (restrictGlobal (sys.C i) f x)) - P.shift i =
      -(-(fun x : {x // x ∈ sys.C i} => g x.1) + P.shift i) from
      funext (fun x => by simp [restrictGlobal, hfφ, sub_eq_add_neg])]
  let Q := T ⧸ Φ.range
  have hQm : ∀ q : Q, m • q = 0 := fun q =>
    QuotientAddGroup.induction_on q (fun t => by
      have hmt : m • t = 0 := by
        rcases t with ⟨t₁, t₂⟩; ext x
        · exact P.torsion x.1 (t₁ x)
        · exact QuotientAddGroup.induction_on (t₂ x) (fun f => by
            rw [show (QuotientAddGroup.mk (s := P.W x) f) = QuotientAddGroup.mk' (P.W x) f from rfl,
                ← map_nsmul, show m • f = 0 from funext (fun y => P.torsion y.1 (f y)), map_zero])
      rw [show (QuotientAddGroup.mk (s := Φ.range) t) = QuotientAddGroup.mk' Φ.range t from rfl,
          ← map_nsmul, hmt, map_zero])
  rcases exists_addMonoidHom_zmod_ne_zero m P.hm_pos hQm (QuotientAddGroup.mk b)
      (fun h => hb_not_mem ((QuotientAddGroup.eq_zero_iff b).mp h)) with ⟨ψ, hψ⟩
  let χ : T →+ ZMod m := ψ.comp (QuotientAddGroup.mk' Φ.range)
  have hχ_van : ∀ g : E, χ (Φ g) = 0 := fun g => by
    change ψ (QuotientAddGroup.mk (Φ g)) = 0
    rw [(QuotientAddGroup.eq_zero_iff (Φ g)).mpr ⟨g, rfl⟩, map_zero]
  let α₀ (x : {x // x ∈ sys.C i₀}) (y : P.A x.1) : ZMod m := χ (Pi.single x y, 0)
  let α (i : I) (x : {x // x ∈ sys.C i}) (y : P.A x.1) : ZMod m :=
    χ (0, Pi.single i (QuotientAddGroup.mk (Pi.single x y)))
  have hsum_pi : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → Type*}
      [∀ x, AddCommMonoid (B x)] (f : ∀ x, B x), (∑ x : ι, Pi.single x (f x)) = f := by
    intro ι _ _ B _ f; funext x
    rw [Finset.sum_apply, Finset.sum_eq_single x
      (fun b _ hbx => Pi.single_eq_of_ne (Ne.symm hbx) (f b))
      (fun hx => absurd (Finset.mem_univ x) hx), Pi.single_eq_same]
  have hattach_univ : ∀ (U : Finset V), U.attach = Finset.univ := fun U => by ext x; simp
  have hχ_fst : ∀ f : ∀ x : {x // x ∈ sys.C i₀}, P.A x.1,
      χ (f, 0) = ∑ x ∈ (sys.C i₀).attach, α₀ x (f x) := fun f => by
    conv_lhs => rw [show (f, (0 : ∀ i : I, (∀ x : {x // x ∈ sys.C i}, P.A x.1) ⧸ P.W i)) =
      ∑ x ∈ (sys.C i₀).attach, (Pi.single x (f x), 0) from
      Prod.ext (by rw [Prod.fst_sum, hattach_univ]; exact (hsum_pi f).symm) (by simp)]
    rw [map_sum]
  have hχ_snd : ∀ (i : I) (f : ∀ x : {x // x ∈ sys.C i}, P.A x.1),
      χ (0, Pi.single i (QuotientAddGroup.mk f)) = ∑ x ∈ (sys.C i).attach, α i x (f x) := fun i f => by
    have hqsum : QuotientAddGroup.mk (s := P.W i) f =
        ∑ x ∈ (sys.C i).attach, QuotientAddGroup.mk (Pi.single x (f x)) := by
      rw [hattach_univ]
      simpa [hsum_pi f] using
        (map_sum (QuotientAddGroup.mk' (P.W i)) (fun x => Pi.single x (f x)) Finset.univ).symm
    conv_lhs => rw [show ((0 : ∀ x : {x // x ∈ sys.C i₀}, P.A x.1), Pi.single i (QuotientAddGroup.mk f)) =
      ∑ x ∈ (sys.C i).attach, (0, Pi.single i (QuotientAddGroup.mk (Pi.single x (f x)))) from
      Prod.ext (by simp) (by
        rw [Prod.snd_sum, hqsum]
        funext j
        rw [Finset.sum_apply]
        by_cases hji : j = i
        · subst hji; simp only [Pi.single_eq_same]; rfl
        · simp only [Pi.single_eq_of_ne hji, Finset.sum_const_zero]; rfl)]
    rw [map_sum]
  have hχ_split : ∀ (f₀ : ∀ x : {x // x ∈ sys.C i₀}, P.A x.1)
      (g : ∀ i : I, (∀ x : {x // x ∈ sys.C i}, P.A x.1) ⧸ P.W i),
      χ (f₀, g) = χ (f₀, 0) + ∑ i : I, χ (0, Pi.single i (g i)) := fun f₀ g => by
    conv_lhs => rw [show (f₀, g) = (f₀, 0) + ∑ i : I, (0, Pi.single i (g i)) from
      Prod.ext (by simp) (by rw [Prod.snd_add, Prod.snd_sum, zero_add]; exact (hsum_pi g).symm)]
    rw [map_add, map_sum]
  have hcancel : ∀ (x : V) (y : P.A x),
      (if hx : x ∈ sys.C i₀ then α₀ ⟨x, hx⟩ y else 0) +
      ∑ i : I, (if hx : x ∈ sys.C i then α i ⟨x, hx⟩ y else 0) = 0 := by
    intro x y; have h0 := hχ_van (Pi.single x y); rw [hχ_split] at h0
    have hrest : ∀ (U : Finset V), (fun z : {z // z ∈ U} => Pi.single x y z.1) =
        if hx : x ∈ U then Pi.single ⟨x, hx⟩ y else 0 := fun U => funext (fun z => by
      split_ifs with hx
      · by_cases hzx : z.1 = x
        · cases Subtype.ext hzx; simp
        · simp [Pi.single_eq_of_ne hzx, Pi.single_eq_of_ne (show z ≠ ⟨x, hx⟩ from fun h => hzx (congrArg Subtype.val h))]
      · exact Pi.single_eq_of_ne (fun h => hx (h ▸ z.2)) y)
    have hp1 : χ ((fun z : {z // z ∈ sys.C i₀} => Pi.single x y z.1), 0) =
        if hx : x ∈ sys.C i₀ then α₀ ⟨x, hx⟩ y else 0 := by
      rw [hrest (sys.C i₀)]; split_ifs <;> [rfl; exact map_zero χ]
    have hp2 : ∀ i : I,
        χ (0, Pi.single i (QuotientAddGroup.mk (fun z : {z // z ∈ sys.C i} => Pi.single x y z.1))) =
        if hx : x ∈ sys.C i then α i ⟨x, hx⟩ y else 0 := fun i => by
      rw [hrest (sys.C i)]; split_ifs
      · rfl
      · have hmk0 : QuotientAddGroup.mk (s := P.W i) (0 : ∀ z : {z // z ∈ sys.C i}, P.A z.1) = 0 :=
          (QuotientAddGroup.mk' (P.W i)).map_zero
        rw [hmk0, Pi.single_zero, show ((0 : ∀ x : {x // x ∈ sys.C i₀}, P.A x.1),
          (0 : ∀ j : I, (∀ z : {z // z ∈ sys.C j}, P.A z.1) ⧸ P.W j)) = 0 from rfl, map_zero]
    rw [hp1] at h0; simpa [hp2] using h0
  have hconst_Si : ∀ (i : I) (u : {u // u ∈ sys.S i}),
      ∑ x ∈ (sys.C i).attach, α i x (P.φ x.1 (u.1 x)) =
      χ (0, Pi.single i (QuotientAddGroup.mk (P.shift i))) := fun i u => by
    rw [← hχ_snd i (fun x => P.φ x.1 (u.1 x))]
    have hq : QuotientAddGroup.mk (s := P.W i) (fun x => P.φ x.1 (u.1 x)) = QuotientAddGroup.mk (P.shift i) :=
      QuotientAddGroup.eq.mpr (by
        have hneg := (P.W i).neg_mem ((P.mem_iff i u.1).mp u.2)
        rwa [show -(fun x : {x // x ∈ sys.C i} => P.φ x.1 (u.1 x)) + P.shift i =
          -((fun x => P.φ x.1 (u.1 x)) - P.shift i) from funext (fun _ => by simp [sub_eq_add_neg])])
    rw [hq]
  let μ (x : V) (d : D) : ZMod m :=
    let j := (sys.covers x).choose
    ∑ u ∈ (sys.S j).attach, if u.1 ⟨x, (sys.covers x).choose_spec⟩ = d then sol.coeff j u else 0
  have hμ_eq : ∀ (x : V) (i : I) (hx : x ∈ sys.C i) (d : D),
      (∑ u ∈ (sys.S i).attach, if u.1 ⟨x, hx⟩ = d then sol.coeff i u else 0) = μ x d :=
    fun x i hx d => sol.marginal_eq hx (sys.covers x).choose_spec d
  have hμ_i0 : ∀ (x : V) (hx : x ∈ sys.C i₀) (d : D), μ x d = if s ⟨x, hx⟩ = d then 1 else 0 := fun x hx d => by
    rw [← hμ_eq x i₀ hx d]
    simpa [sol.pinned] using sum_ite_attach_single (sys.S i₀) s hs (fun u => u ⟨x, hx⟩ = d) (1 : ZMod m)
  have hway1 : χ b = (∑ x ∈ (sys.C i₀).attach, α₀ x (P.φ x.1 (s x))) +
      ∑ i : I, ∑ u ∈ (sys.S i).attach,
        sol.coeff i u * ∑ x ∈ (sys.C i).attach, α i x (P.φ x.1 (u.1 x)) := by
    dsimp only [b]; rw [hχ_split, hχ_fst]; congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : (∑ u ∈ (sys.S i).attach, sol.coeff i u * ∑ x ∈ (sys.C i).attach, α i x (P.φ x.1 (u.1 x))) =
        (∑ u ∈ (sys.S i).attach, sol.coeff i u) * χ (0, Pi.single i (QuotientAddGroup.mk (P.shift i))) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun u _ => by rw [hconst_Si i u])
    rw [h1, sol.sum_eq_one hs i, one_mul]
  have hterm_i0 : (∑ x ∈ (sys.C i₀).attach, α₀ x (P.φ x.1 (s x))) =
      ∑ x : V, ∑ d : D, μ x d * (if hx : x ∈ sys.C i₀ then α₀ ⟨x, hx⟩ (P.φ x d) else 0) := by
    have h1 : (∑ x : V, ∑ d : D, μ x d * (if hx : x ∈ sys.C i₀ then α₀ ⟨x, hx⟩ (P.φ x d) else 0)) =
        ∑ x : V, if hx : x ∈ sys.C i₀ then α₀ ⟨x, hx⟩ (P.φ x (s ⟨x, hx⟩)) else 0 :=
      Finset.sum_congr rfl (fun x _ => by
        split_ifs with hx
        · have h2 : (∑ d : D, μ x d * α₀ ⟨x, hx⟩ (P.φ x d)) =
              ∑ d : D, if s ⟨x, hx⟩ = d then α₀ ⟨x, hx⟩ (P.φ x d) else 0 :=
            Finset.sum_congr rfl (fun d _ => by rw [hμ_i0 x hx d]; split_ifs <;> simp)
          rw [h2, Finset.sum_ite_eq]; simp
        · simp)
    rw [h1]; symm
    rw [show (∑ x : V, if hx : x ∈ sys.C i₀ then α₀ ⟨x, hx⟩ (P.φ x (s ⟨x, hx⟩)) else 0) =
        ∑ x ∈ sys.C i₀, if hx : x ∈ sys.C i₀ then α₀ ⟨x, hx⟩ (P.φ x (s ⟨x, hx⟩)) else 0 from
      (Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx => by simp [hx])).symm,
      ← Finset.sum_attach (sys.C i₀)]
    exact Finset.sum_congr rfl (fun x _ => by simp [x.2])
  have hterm_i : ∀ i : I,
      (∑ u ∈ (sys.S i).attach, sol.coeff i u * ∑ x ∈ (sys.C i).attach, α i x (P.φ x.1 (u.1 x))) =
      ∑ x : V, ∑ d : D, μ x d * (if hx : x ∈ sys.C i then α i ⟨x, hx⟩ (P.φ x d) else 0) := fun i => by
    have hswap : (∑ u ∈ (sys.S i).attach, sol.coeff i u * ∑ x ∈ (sys.C i).attach, α i x (P.φ x.1 (u.1 x))) =
        ∑ x ∈ (sys.C i).attach, ∑ d : D, μ x.1 d * α i x (P.φ x.1 d) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hgroup : (∑ u ∈ (sys.S i).attach, sol.coeff i u * α i x (P.φ x.1 (u.1 x))) =
          ∑ d : D, (∑ u ∈ (sys.S i).attach, if u.1 x = d then sol.coeff i u else 0) * α i x (P.φ x.1 d) := by
        have hstep : ∀ u : {u // u ∈ sys.S i}, sol.coeff i u * α i x (P.φ x.1 (u.1 x)) =
            ∑ d : D, (if u.1 x = d then sol.coeff i u else 0) * α i x (P.φ x.1 d) := fun u => by
          rw [show (∑ d : D, (if u.1 x = d then sol.coeff i u else 0) * α i x (P.φ x.1 d)) =
              ∑ d : D, if u.1 x = d then sol.coeff i u * α i x (P.φ x.1 d) else 0 from
            Finset.sum_congr rfl (fun _ _ => by split_ifs <;> simp), Finset.sum_ite_eq]; simp
        simp_rw [hstep, Finset.sum_mul]; rw [Finset.sum_comm]
      rw [hgroup]; exact Finset.sum_congr rfl (fun d _ => by rw [hμ_eq x.1 i x.2 d])
    rw [hswap]
    rw [show (∑ x : V, ∑ d : D, μ x d * (if hx : x ∈ sys.C i then α i ⟨x, hx⟩ (P.φ x d) else 0)) =
        ∑ x ∈ sys.C i, ∑ d : D, μ x d * (if hx : x ∈ sys.C i then α i ⟨x, hx⟩ (P.φ x d) else 0) from
      (Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx => by simp [hx])).symm,
      ← Finset.sum_attach (sys.C i)]
    exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun _ _ => by simp [x.2]))
  apply hψ; change χ b = 0
  rw [hway1, hterm_i0]; simp_rw [hterm_i]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun d _ => ?_)
  rw [← Finset.mul_sum, ← mul_add, hcancel x (P.φ x d), mul_zero]

theorem target5_abelian_coset_pullback_detected_int (sys : ConstraintSystem V D I) (m : ℕ)
    (P : AbelianCosetPullback sys m) :
    AllFailuresDetectedBy ℤ sys :=
  fun i₀ s hf => detectedBy_int_of_detectedBy (ZMod m)
    (target5_abelian_coset_pullback_detected_zmod sys m P i₀ s hf)

/-- Target 2 condition: `D` is a module over a finite ring `R` and each `S i` is a submodule coset. -/
structure SubmoduleCosetSystem (R : Type*) [Ring R] [Fintype R]
    [AddCommGroup D] [Module R D] (sys : ConstraintSystem V D I) where
  submod : ∀ i : I, Submodule R (SectionOn (sys.C i) D)
  shift : ∀ i : I, SectionOn (sys.C i) D
  mem_iff : ∀ (i : I) (u : SectionOn (sys.C i) D), u ∈ sys.S i ↔ u - shift i ∈ submod i

private lemma fintype_card_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Fintype G] (x : G) :
    Fintype.card G • x = 0 := by
  have h1 : (∑ g : G, (g + x)) = ∑ g : G, g :=
    Finset.sum_bij (fun g _ => g + x)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun b _ => ⟨b - x, Finset.mem_univ _, sub_add_cancel b x⟩)
      (fun _ _ => rfl)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ] at h1
  exact add_left_cancel (h1.trans (add_zero _).symm)

private lemma nsmul_eq_nsmul_one_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (n : ℕ) (y : M) : n • y = (n • (1 : R)) • y := by
  induction n with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, add_smul, one_smul, ih]

/-- Target 2: `ZMod (Fintype.card D)` detects every failure of a submodule-coset system. -/
theorem target2_submodule_coset_detected_card_domain
    {R : Type*} [Ring R] [Fintype R] [AddCommGroup D] [Module R D]
    (sys : ConstraintSystem V D I) (M : SubmoduleCosetSystem R sys) :
    AllFailuresDetectedBy (ZMod (Fintype.card D)) sys :=
  target5_abelian_coset_pullback_detected_zmod sys (Fintype.card D)
    { hm_pos := Fintype.card_pos_iff.mpr ⟨0⟩
      A := fun _ => D
      instGrp := fun _ => inferInstance
      instFin := fun _ => inferInstance
      torsion := fun _ y => fintype_card_nsmul_eq_zero y
      φ := fun _ d => d
      surj := fun _ y => ⟨y, rfl⟩
      W := fun i => (M.submod i).toAddSubgroup
      shift := fun i => M.shift i
      mem_iff := fun i u => M.mem_iff i u }

/-- Target 2: `ZMod (Fintype.card R)` also detects every failure of a submodule-coset system. -/
theorem target2_submodule_coset_detected_card_ring
    {R : Type*} [Ring R] [Fintype R] [AddCommGroup D] [Module R D]
    (sys : ConstraintSystem V D I) (M : SubmoduleCosetSystem R sys) :
    AllFailuresDetectedBy (ZMod (Fintype.card R)) sys :=
  target5_abelian_coset_pullback_detected_zmod sys (Fintype.card R)
    { hm_pos := Fintype.card_pos_iff.mpr ⟨0⟩
      A := fun _ => D
      instGrp := fun _ => inferInstance
      instFin := fun _ => inferInstance
      torsion := fun _ y => by
        rw [nsmul_eq_nsmul_one_smul (R := R), fintype_card_nsmul_eq_zero (1 : R), zero_smul]
      φ := fun _ d => d
      surj := fun _ y => ⟨y, rfl⟩
      W := fun i => (M.submod i).toAddSubgroup
      shift := fun i => M.shift i
      mem_iff := fun i u => M.mem_iff i u }

/-- Target 2: `ℤ` detects every failure of a submodule-coset system over any finite ring. -/
theorem target2_submodule_coset_detected_int
    {R : Type*} [Ring R] [Fintype R] [AddCommGroup D] [Module R D]
    (sys : ConstraintSystem V D I) (M : SubmoduleCosetSystem R sys) :
    AllFailuresDetectedBy ℤ sys :=
  fun i₀ s hf => detectedBy_int_of_detectedBy (ZMod (Fintype.card D))
    (target2_submodule_coset_detected_card_domain sys M i₀ s hf)

/-- Witness that Target 5 is strictly weaker than Target 2: `D = ZMod 3`, pullback along
`z3ToZ2 : ZMod 3 → ZMod 2` gives `|S 0| = 5 ∤ 9`. -/
def z3ToZ2 (x : ZMod 3) : ZMod 2 := if x = 0 then 0 else 1

def target5WitnessS : ∀ i : Fin 3, Finset (SectionOn (triangleCtx i) (ZMod 3))
  | 0 => Finset.univ.filter (fun u => z3ToZ2 (u ⟨0, by decide⟩) = z3ToZ2 (u ⟨1, by decide⟩))
  | 1 => Finset.univ.filter (fun u => z3ToZ2 (u ⟨1, by decide⟩) = z3ToZ2 (u ⟨2, by decide⟩))
  | 2 => Finset.univ.filter (fun u => z3ToZ2 (u ⟨2, by decide⟩) ≠ z3ToZ2 (u ⟨0, by decide⟩))

def target5WitnessSystem : ConstraintSystem (Fin 3) (ZMod 3) (Fin 3) where
  C := triangleCtx
  covers x := by fin_cases x; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩
  S := target5WitnessS
  nonempty i := by
    fin_cases i
    · exact ⟨fun _ => 0, by simp [target5WitnessS]⟩
    · exact ⟨fun _ => 0, by simp [target5WitnessS]⟩
    · exact ⟨fun x => if x.1 = 2 then 0 else 1, by simp [target5WitnessS, z3ToZ2]⟩
  consistent i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · ext t
      have hcard : (triangleCtx i ∩ triangleCtx j).card = 1 := by revert i j hij; decide
      rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
      have hxmem : x ∈ triangleCtx i ∩ triangleCtx j := by rw [hx]; exact Finset.mem_singleton_self x
      have hmem_any : ∀ (e : Fin 3) (hsub : triangleCtx i ∩ triangleCtx j ⊆ triangleCtx e),
          t ∈ (target5WitnessS e).image (restrictSection hsub) := by
        intro e hsub; let d := t ⟨x, hxmem⟩; have hxe := hsub hxmem
        refine Finset.mem_image.mpr ?_
        fin_cases e
        · exact ⟨fun _ => d, by simp [target5WitnessS], funext (fun ⟨y, hy⟩ => by cases Finset.mem_singleton.mp (hx ▸ hy); rfl)⟩
        · exact ⟨fun _ => d, by simp [target5WitnessS], funext (fun ⟨y, hy⟩ => by cases Finset.mem_singleton.mp (hx ▸ hy); rfl)⟩
        · let d' : ZMod 3 := if d = 0 then 1 else 0
          refine ⟨fun y => if y.1 = x then d else d', ?_, funext (fun ⟨y, hy⟩ => by
            cases Finset.mem_singleton.mp (hx ▸ hy); simp [restrictSection, d])⟩
          simp only [target5WitnessS, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases x <;> fin_cases d <;> simp_all [triangleCtx, z3ToZ2, d']
      exact ⟨fun _ => hmem_any j Finset.inter_subset_right,
             fun _ => hmem_any i Finset.inter_subset_left⟩

def target5WitnessPullback : AbelianCosetPullback target5WitnessSystem 2 where
  hm_pos := by decide
  A := fun _ => ZMod 2
  instGrp := fun _ => inferInstance
  instFin := fun _ => inferInstance
  torsion := fun _ y => by fin_cases y <;> decide
  φ := fun _ => z3ToZ2
  surj := fun _ b => by fin_cases b; exact ⟨0, by decide⟩; exact ⟨1, by decide⟩
  W := fun i =>
    match i with
    | 0 => { carrier := {f | f ⟨0, by decide⟩ = f ⟨1, by decide⟩}, zero_mem' := rfl,
             add_mem' := fun ha hb => by simp [ha, hb], neg_mem' := fun ha => by simp [ha] }
    | 1 => { carrier := {f | f ⟨1, by decide⟩ = f ⟨2, by decide⟩}, zero_mem' := rfl,
             add_mem' := fun ha hb => by simp [ha, hb], neg_mem' := fun ha => by simp [ha] }
    | 2 => { carrier := {f | f ⟨2, by decide⟩ = f ⟨0, by decide⟩}, zero_mem' := rfl,
             add_mem' := fun ha hb => by simp [ha, hb], neg_mem' := fun ha => by simp [ha] }
  shift := fun i => match i with | 0 => 0 | 1 => 0 | 2 => fun x => if x.1 = 2 then 1 else 0
  mem_iff := fun i u => by
    fin_cases i
    · simp [target5WitnessSystem, target5WitnessS]
    · simp [target5WitnessSystem, target5WitnessS]
    · simp only [target5WitnessSystem, target5WitnessS, Finset.mem_filter, Finset.mem_univ, true_and]
      change z3ToZ2 (u ⟨2, by decide⟩) ≠ z3ToZ2 (u ⟨0, by decide⟩) ↔
        z3ToZ2 (u ⟨2, by decide⟩) - 1 = z3ToZ2 (u ⟨0, by decide⟩) - 0
      generalize z3ToZ2 (u ⟨2, by decide⟩) = a; generalize z3ToZ2 (u ⟨0, by decide⟩) = b
      fin_cases a <;> fin_cases b <;> decide

theorem target5_strictly_weaker_than_target2 :
    (¬ HasGlobalSolution target5WitnessSystem) ∧
    AllFailuresDetectedBy (ZMod 2) target5WitnessSystem ∧
    ¬ Nonempty (SubmoduleCosetSystem (ZMod 3) target5WitnessSystem) := by
  refine ⟨?_, target5_abelian_coset_pullback_detected_zmod target5WitnessSystem 2 target5WitnessPullback, ?_⟩
  · rintro ⟨g, hg⟩
    have h0 : z3ToZ2 (g 0) = z3ToZ2 (g 1) := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 0)).2
    have h1 : z3ToZ2 (g 1) = z3ToZ2 (g 2) := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 1)).2
    have h2 : z3ToZ2 (g 2) ≠ z3ToZ2 (g 0) := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 2)).2
    exact h2 (h1.symm.trans h0.symm)
  · rintro ⟨M⟩
    let e0 : SectionOn (triangleCtx 0) (ZMod 3) ≃ ZMod 3 × ZMod 3 :=
      { toFun := fun u => (u ⟨0, by decide⟩, u ⟨1, by decide⟩)
        invFun := fun p x => if x.1 = 0 then p.1 else p.2
        left_inv := fun u => funext (fun ⟨x, hx⟩ => by fin_cases x <;> simp_all [triangleCtx])
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl rfl }
    have hS0_card : (target5WitnessSystem.S 0).card = 5 := by
      let T5 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 1), (1, 2), (2, 1), (2, 2)}
      have hT5 : T5.card = 5 := by decide
      rw [← hT5]
      refine Finset.card_bij (fun u _ => e0 u) (fun u hu => ?_)
        (fun _ _ _ _ h => e0.injective h) (fun p hp => ?_)
      · have hmem : z3ToZ2 (u ⟨0, by decide⟩) = z3ToZ2 (u ⟨1, by decide⟩) := (Finset.mem_filter.mp hu).2
        dsimp only [e0, T5]
        generalize u ⟨0, by decide⟩ = a at hmem ⊢
        generalize u ⟨1, by decide⟩ = b at hmem ⊢
        fin_cases a <;> fin_cases b <;> revert hmem <;> decide
      · refine ⟨e0.symm p, ?_, e0.apply_symm_apply p⟩
        simp only [target5WitnessSystem, target5WitnessS, Finset.mem_filter, Finset.mem_univ, true_and, e0]
        rcases p with ⟨a, b⟩
        dsimp only [T5] at hp
        fin_cases a <;> fin_cases b <;> revert hp <;> decide
    have hz3_unit : ∀ c : ZMod 3, c ≠ 0 → c * c = 1 := fun c => by fin_cases c <;> decide
    classical
    have hcard_eq : Fintype.card (M.submod 0) = 5 := by
      rw [← hS0_card, ← Fintype.card_coe]
      exact (Fintype.card_congr
        { toFun := fun u => ⟨u.1 - M.shift 0, (M.mem_iff 0 u.1).mp u.2⟩
          invFun := fun w => ⟨w.1 + M.shift 0, (M.mem_iff 0 _).mpr (by simpa using w.2)⟩
          left_inv := fun u => Subtype.ext (by simp)
          right_inv := fun w => Subtype.ext (by simp) }).symm
    have hex_v : ∃ v : M.submod 0, v.1 ≠ 0 := by
      by_contra hnone; push_neg at hnone
      haveI : Subsingleton (M.submod 0) := ⟨fun a b => Subtype.ext ((hnone a).trans (hnone b).symm)⟩
      have hle : Fintype.card (M.submod 0) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      omega
    rcases hex_v with ⟨v, hv0⟩
    let L : Finset (M.submod 0) := Finset.univ.image (fun c : ZMod 3 => c • v)
    have hL_card : L.card ≤ 3 :=
      Finset.card_image_le.trans (by simp)
    have hex_w : ∃ w : M.submod 0, w ∉ L := by
      by_contra hall; push_neg at hall
      have hsub : (Finset.univ : Finset (M.submod 0)) ⊆ L := fun w _ => hall w
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hcard_eq] at hle; omega
    rcases hex_w with ⟨w, hwL⟩
    let φ : ZMod 3 × ZMod 3 → M.submod 0 := fun p => p.1 • v + p.2 • w
    have hφ_inj : Function.Injective φ := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have hval : (a₁ - a₂) • v.1 = (b₂ - b₁) • w.1 := by
        have h1 : a₁ • v.1 + b₁ • w.1 = a₂ • v.1 + b₂ • w.1 := congrArg Subtype.val heq
        rw [sub_smul, sub_smul]
        exact eq_sub_of_add_eq (by rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_comm (b₂ • w.1)]; exact h1)
      by_cases hb : b₂ - b₁ = 0
      · have hbeq : b₁ = b₂ := (sub_eq_zero.mp hb).symm
        rw [hb, zero_smul] at hval
        by_cases ha : a₁ - a₂ = 0
        · exact Prod.ext (sub_eq_zero.mp ha) hbeq
        · exfalso; apply hv0
          have hu := hz3_unit (a₁ - a₂) ha
          calc v.1 = (1 : ZMod 3) • v.1 := (one_smul _ _).symm
            _ = ((a₁ - a₂) * (a₁ - a₂)) • v.1 := by rw [hu]
            _ = (a₁ - a₂) • ((a₁ - a₂) • v.1) := mul_smul _ _ _
            _ = (a₁ - a₂) • 0 := by rw [hval]
            _ = 0 := smul_zero _
      · exfalso; apply hwL
        refine Finset.mem_image.mpr ⟨(b₂ - b₁) * (a₁ - a₂), Finset.mem_univ _, Subtype.ext ?_⟩
        change ((b₂ - b₁) * (a₁ - a₂)) • v.1 = w.1
        rw [mul_smul, hval, ← mul_smul, hz3_unit (b₂ - b₁) hb, one_smul]
    have hle9 : Fintype.card (ZMod 3 × ZMod 3) ≤ Fintype.card (M.submod 0) :=
      Fintype.card_le_of_injective φ hφ_inj
    have hcard9 : Fintype.card (ZMod 3 × ZMod 3) = 9 := by simp
    omega

/-! ## Section 7: Second Converse — Detection by a Ring Does NOT Imply Detection by Any Prime Field `ZMod p` -/

def k4vCtx : Fin 4 → Finset (Fin 6)
  | 0 => {0, 1, 2} | 1 => {0, 3, 4} | 2 => {1, 3, 5} | 3 => {2, 4, 5}

def k4ZMod4S : ∀ i : Fin 4, Finset (SectionOn (k4vCtx i) (ZMod 4))
  | 0 => Finset.univ.filter (fun u => u ⟨0, by decide⟩ + u ⟨1, by decide⟩ + u ⟨2, by decide⟩ = 0)
  | 1 => Finset.univ.filter (fun u => -u ⟨0, by decide⟩ + u ⟨3, by decide⟩ + u ⟨4, by decide⟩ = 0)
  | 2 => Finset.univ.filter (fun u => -u ⟨1, by decide⟩ - u ⟨3, by decide⟩ + u ⟨5, by decide⟩ = 0)
  | 3 => Finset.univ.filter (fun u => -u ⟨2, by decide⟩ - u ⟨4, by decide⟩ - u ⟨5, by decide⟩ = 2)

/-- Affine system over `ZMod 4` detected by `ZMod 4` and `ℤ`, yet undetected by EVERY field `F`. -/
def k4ZMod4System : ConstraintSystem (Fin 6) (ZMod 4) (Fin 4) where
  C := k4vCtx
  covers x := by fin_cases x <;> first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩
  S := k4ZMod4S
  nonempty i := by
    fin_cases i
    · exact ⟨fun _ => 0, by simp [k4ZMod4S]⟩
    · exact ⟨fun _ => 0, by simp [k4ZMod4S]⟩
    · exact ⟨fun _ => 0, by simp [k4ZMod4S]⟩
    · exact ⟨fun x => if x.1 = 2 then 2 else 0, by simp [k4ZMod4S]; decide⟩
  consistent i j := by
    by_cases hij : i = j
    · subst hij; rfl
    · ext t
      have hcard : (k4vCtx i ∩ k4vCtx j).card = 1 := by revert i j hij; decide
      rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
      have hxmem : x ∈ k4vCtx i ∩ k4vCtx j := by rw [hx]; exact Finset.mem_singleton_self x
      have hmem_any : ∀ (e : Fin 4) (hsub : k4vCtx i ∩ k4vCtx j ⊆ k4vCtx e),
          t ∈ (k4ZMod4S e).image (restrictSection hsub) := by
        intro e hsub; let d := t ⟨x, hxmem⟩; have hxe := hsub hxmem
        refine Finset.mem_image.mpr ?_
        fin_cases e
        · refine ⟨fun y => if y.1 = x then d else if y.1 = (if x = 0 then 1 else 0) then -d else 0, ?_,
            funext (fun ⟨y, hy⟩ => by cases Finset.mem_singleton.mp (hx ▸ hy); simp [restrictSection, d])⟩
          simp only [k4ZMod4S, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases x <;> simp_all [k4vCtx] <;> ring
        · refine ⟨fun y => if y.1 = x then d else if y.1 = (if x = 0 then 3 else 0) then d else 0, ?_,
            funext (fun ⟨y, hy⟩ => by cases Finset.mem_singleton.mp (hx ▸ hy); simp [restrictSection, d])⟩
          simp only [k4ZMod4S, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases x <;> simp_all [k4vCtx] <;> ring
        · refine ⟨fun y => if y.1 = x then d else if y.1 = (if x = 5 then 1 else 5) then d else 0, ?_,
            funext (fun ⟨y, hy⟩ => by cases Finset.mem_singleton.mp (hx ▸ hy); simp [restrictSection, d])⟩
          simp only [k4ZMod4S, Finset.mem_filter, Finset.mem_univ, true_and]
          fin_cases x <;> simp_all [k4vCtx] <;> ring
        · refine ⟨fun y => if y.1 = x then d else if y.1 = (if x = 2 then 4 else 2) then 2 - d else 0, ?_,
            funext (fun ⟨y, hy⟩ => by cases Finset.mem_singleton.mp (hx ▸ hy); simp [restrictSection, d])⟩
          simp only [k4ZMod4S, Finset.mem_filter, Finset.mem_univ, true_and]
          have h2neg : -(2 : ZMod 4) = 2 := by decide
          fin_cases x <;> simp_all [k4vCtx] <;> linear_combination h2neg
      exact ⟨fun _ => hmem_any j Finset.inter_subset_right,
             fun _ => hmem_any i Finset.inter_subset_left⟩

def k4ZMod4SubmoduleCoset : SubmoduleCosetSystem (ZMod 4) k4ZMod4System where
  submod := fun i =>
    match i with
    | 0 => { carrier := {u | u ⟨0, by decide⟩ + u ⟨1, by decide⟩ + u ⟨2, by decide⟩ = 0}, zero_mem' := by simp,
             add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, Pi.add_apply] at *; linear_combination ha + hb,
             smul_mem' := fun c _ ha => by simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *; linear_combination c * ha }
    | 1 => { carrier := {u | -u ⟨0, by decide⟩ + u ⟨3, by decide⟩ + u ⟨4, by decide⟩ = 0}, zero_mem' := by simp,
             add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, Pi.add_apply] at *; linear_combination ha + hb,
             smul_mem' := fun c _ ha => by simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *; linear_combination c * ha }
    | 2 => { carrier := {u | -u ⟨1, by decide⟩ - u ⟨3, by decide⟩ + u ⟨5, by decide⟩ = 0}, zero_mem' := by simp,
             add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, Pi.add_apply] at *; linear_combination ha + hb,
             smul_mem' := fun c _ ha => by simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *; linear_combination c * ha }
    | 3 => { carrier := {u | -u ⟨2, by decide⟩ - u ⟨4, by decide⟩ - u ⟨5, by decide⟩ = 0}, zero_mem' := by simp,
             add_mem' := fun ha hb => by simp only [Set.mem_setOf_eq, Pi.add_apply] at *; linear_combination ha + hb,
             smul_mem' := fun c _ ha => by simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul] at *; linear_combination c * ha }
  shift := fun i => match i with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => fun x => if x.1 = 2 then 2 else 0
  mem_iff := fun i u => by
    fin_cases i
    · simp [k4ZMod4System, k4ZMod4S]
    · simp [k4ZMod4System, k4ZMod4S]
    · simp [k4ZMod4System, k4ZMod4S]
    · simp only [k4ZMod4System, k4ZMod4S, Finset.mem_filter, Finset.mem_univ, true_and,
        Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq, Pi.sub_apply]
      change -u ⟨2, by decide⟩ - u ⟨4, by decide⟩ - u ⟨5, by decide⟩ = 2 ↔
        -(u ⟨2, by decide⟩ - 2) - (u ⟨4, by decide⟩ - 0) - (u ⟨5, by decide⟩ - 0) = 0
      have h2neg : -(2 : ZMod 4) = 2 := by decide
      constructor
      · intro h; linear_combination h - h2neg
      · intro h; linear_combination h + h2neg

theorem converse2_k4ZMod4_is_failure :
    IsFailure k4ZMod4System 0 (constSection (0 : ZMod 4)) := by
  refine ⟨by simp [k4ZMod4System, k4ZMod4S, constSection], ?_⟩
  rintro ⟨g, hg, _⟩
  have h0 : g 0 + g 1 + g 2 = 0 := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 0)).2
  have h1 : -g 0 + g 3 + g 4 = 0 := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 1)).2
  have h2 : -g 1 - g 3 + g 5 = 0 := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 2)).2
  have h3 : -g 2 - g 4 - g 5 = 2 := by simpa [restrictGlobal] using (Finset.mem_filter.mp (hg 3)).2
  exact absurd (show (0 : ZMod 4) = 2 by linear_combination h0 + h1 + h2 + h3) (by decide)

theorem converse2_k4ZMod4_detected_by_zmod4 :
    DetectedBy (ZMod 4) k4ZMod4System 0 (constSection (0 : ZMod 4)) := by
  simpa using target2_submodule_coset_detected_card_domain k4ZMod4System k4ZMod4SubmoduleCoset
    0 (constSection 0) converse2_k4ZMod4_is_failure

theorem converse2_k4ZMod4_detected_by_int :
    DetectedBy ℤ k4ZMod4System 0 (constSection (0 : ZMod 4)) :=
  detectedBy_int_of_detectedBy (ZMod 4) converse2_k4ZMod4_detected_by_zmod4

private def mkK4vSec (i : Fin 4) (a b c : ZMod 4) : SectionOn (k4vCtx i) (ZMod 4) :=
  match i with
  | 0 => fun x => if x.1 = 0 then a else if x.1 = 1 then b else c
  | 1 => fun x => if x.1 = 0 then a else if x.1 = 3 then b else c
  | 2 => fun x => if x.1 = 1 then a else if x.1 = 3 then b else c
  | 3 => fun x => if x.1 = 2 then a else if x.1 = 4 then b else c

/-- Second converse: NO field `F` detects the failure of `k4ZMod4System` at `const 0`! -/
theorem converse2_k4ZMod4_undetected_by_any_field (F : Type k) [Field F] :
    ¬ DetectedBy F k4ZMod4System 0 (constSection (0 : ZMod 4)) := by
  intro hdet; apply hdet
  have h000_0 : mkK4vSec 0 0 0 0 ∈ k4ZMod4S 0 := by simp [k4ZMod4S, mkK4vSec]
  have h022_2 : mkK4vSec 2 0 2 2 ∈ k4ZMod4S 2 := by simp [k4ZMod4S, mkK4vSec]
  have h002_3 : mkK4vSec 3 0 0 2 ∈ k4ZMod4S 3 := by simp [k4ZMod4S, mkK4vSec]; decide
  have hconst0_eq : constSection (U := k4vCtx 0) (0 : ZMod 4) = mkK4vSec 0 0 0 0 :=
    funext (fun ⟨x, _⟩ => by fin_cases x <;> simp [constSection, mkK4vSec])
  let targetVal : Fin 6 → ZMod 4 := fun x => match x with | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 2 | 4 => 0 | 5 => 2
  have hbuild : ∀ (w1 : {u // u ∈ k4ZMod4S 1} → F),
      (∀ (x : Fin 6) (hx : x ∈ k4vCtx 1) (d : ZMod 4),
        (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then w1 u else 0) = if targetVal x = d then 1 else 0) →
      HasFormalSolution F k4ZMod4System 0 (constSection (0 : ZMod 4)) := by
    intro w1 hw1
    let coeff : ∀ i : Fin 4, {u // u ∈ k4ZMod4S i} → F
      | 0 => fun u => if u.1 = mkK4vSec 0 0 0 0 then 1 else 0
      | 1 => w1
      | 2 => fun u => if u.1 = mkK4vSec 2 0 2 2 then 1 else 0
      | 3 => fun u => if u.1 = mkK4vSec 3 0 0 2 then 1 else 0
    have hmarg : ∀ (i : Fin 4) (x : Fin 6) (hx : x ∈ k4vCtx i) (d : ZMod 4),
        (∑ u ∈ (k4ZMod4S i).attach, if u.1 ⟨x, hx⟩ = d then coeff i u else 0) = if targetVal x = d then 1 else 0 := by
      intro i x hx d; fin_cases i
      · dsimp only [coeff]; rw [sum_ite_attach_single (k4ZMod4S 0) _ h000_0]
        simp only [k4vCtx, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [mkK4vSec, targetVal]
      · exact hw1 x hx d
      · dsimp only [coeff]; rw [sum_ite_attach_single (k4ZMod4S 2) _ h022_2]
        simp only [k4vCtx, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [mkK4vSec, targetVal]
      · dsimp only [coeff]; rw [sum_ite_attach_single (k4ZMod4S 3) _ h002_3]
        simp only [k4vCtx, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> simp [mkK4vSec, targetVal]
    refine ⟨⟨coeff, fun u => by simp [coeff, hconst0_eq], fun i j t => ?_⟩⟩
    by_cases hij : i = j
    · subst hij; rfl
    · rcases Finset.card_eq_one.mp (by revert i j hij; decide : (k4vCtx i ∩ k4vCtx j).card = 1) with ⟨x, hsing⟩
      have hx : x ∈ k4vCtx i ∩ k4vCtx j := by rw [hsing]; exact Finset.mem_singleton_self x
      exact pushforward_eq_of_inter_eq_singleton hsing (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
        (k4ZMod4S i) (k4ZMod4S j) (coeff i) (coeff j) (fun d => (hmarg i x _ d).trans (hmarg j x _ d).symm) t
  by_cases h2 : (2 : F) = 0
  · have ha : mkK4vSec 1 0 1 3 ∈ k4ZMod4S 1 := by simp [k4ZMod4S, mkK4vSec]; decide
    have hb : mkK4vSec 1 1 1 0 ∈ k4ZMod4S 1 := by simp [k4ZMod4S, mkK4vSec]
    have hc : mkK4vSec 1 1 2 3 ∈ k4ZMod4S 1 := by simp [k4ZMod4S, mkK4vSec]; decide
    apply hbuild (fun u =>
      (if u.1 = mkK4vSec 1 0 1 3 then (1 : F) else 0) +
      (if u.1 = mkK4vSec 1 1 1 0 then 1 else 0) + (if u.1 = mkK4vSec 1 1 2 3 then 1 else 0))
    intro x hx d
    have hsp : (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then
        ((if u.1 = mkK4vSec 1 0 1 3 then (1 : F) else 0) + (if u.1 = mkK4vSec 1 1 1 0 then 1 else 0) +
         (if u.1 = mkK4vSec 1 1 2 3 then 1 else 0)) else 0) =
      (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkK4vSec 1 0 1 3 then (1 : F) else 0) else 0) +
      (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkK4vSec 1 1 1 0 then (1 : F) else 0) else 0) +
      (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkK4vSec 1 1 2 3 then (1 : F) else 0) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring)
    rw [hsp, sum_ite_attach_single _ _ ha, sum_ite_attach_single _ _ hb, sum_ite_attach_single _ _ hc]
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two, h2]
    simp only [k4vCtx, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp only [mkK4vSec, targetVal, if_pos rfl]
      by_cases h0 : (0 : ZMod 4) = d <;> by_cases h1 : (1 : ZMod 4) = d <;> simp [h0, h1, h11]
    · simp only [mkK4vSec, targetVal, if_neg (show (3 : Fin 6) ≠ 0 by decide), if_pos rfl]
      by_cases h1 : (1 : ZMod 4) = d <;> by_cases h2d : (2 : ZMod 4) = d <;> simp [h1, h2d, h11]
    · simp only [mkK4vSec, targetVal, if_neg (show (4 : Fin 6) ≠ 0 by decide), if_neg (show (4 : Fin 6) ≠ 3 by decide)]
      by_cases h3 : (3 : ZMod 4) = d <;> by_cases h0 : (0 : ZMod 4) = d <;> simp [h3, h0, h11]
  · have ha : mkK4vSec 1 0 0 0 ∈ k4ZMod4S 1 := by simp [k4ZMod4S, mkK4vSec]
    have hb : mkK4vSec 1 0 2 2 ∈ k4ZMod4S 1 := by simp [k4ZMod4S, mkK4vSec]; decide
    have hc : mkK4vSec 1 2 2 0 ∈ k4ZMod4S 1 := by simp [k4ZMod4S, mkK4vSec]
    have hd : mkK4vSec 1 2 0 2 ∈ k4ZMod4S 1 := by simp [k4ZMod4S, mkK4vSec]
    let inv2 : F := (2 : F)⁻¹
    have hhalf : inv2 + inv2 = 1 := by dsimp only [inv2]; rw [← two_mul, mul_inv_cancel₀ h2]
    apply hbuild (fun u =>
      (if u.1 = mkK4vSec 1 0 0 0 then inv2 else 0) + (if u.1 = mkK4vSec 1 0 2 2 then inv2 else 0) +
      (if u.1 = mkK4vSec 1 2 2 0 then inv2 else 0) + (if u.1 = mkK4vSec 1 2 0 2 then -inv2 else 0))
    intro x hx d
    have hsp : (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then
        ((if u.1 = mkK4vSec 1 0 0 0 then inv2 else 0) + (if u.1 = mkK4vSec 1 0 2 2 then inv2 else 0) +
         (if u.1 = mkK4vSec 1 2 2 0 then inv2 else 0) + (if u.1 = mkK4vSec 1 2 0 2 then -inv2 else 0)) else 0) =
      (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkK4vSec 1 0 0 0 then inv2 else 0) else 0) +
      (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkK4vSec 1 0 2 2 then inv2 else 0) else 0) +
      (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkK4vSec 1 2 2 0 then inv2 else 0) else 0) +
      (∑ u ∈ (k4ZMod4S 1).attach, if u.1 ⟨x, hx⟩ = d then (if u.1 = mkK4vSec 1 2 0 2 then -inv2 else 0) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _ => by split_ifs <;> ring)
    rw [hsp, sum_ite_attach_single _ _ ha, sum_ite_attach_single _ _ hb,
        sum_ite_attach_single _ _ hc, sum_ite_attach_single _ _ hd]
    simp only [k4vCtx, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp only [mkK4vSec, targetVal, if_pos rfl]
      by_cases h0 : (0 : ZMod 4) = d <;> by_cases h2d : (2 : ZMod 4) = d <;>
        simp [h0, h2d] <;> linear_combination hhalf
    · simp only [mkK4vSec, targetVal, if_neg (show (3 : Fin 6) ≠ 0 by decide), if_pos rfl]
      by_cases h0 : (0 : ZMod 4) = d <;> by_cases h2d : (2 : ZMod 4) = d <;>
        simp [h0, h2d] <;> linear_combination hhalf
    · simp only [mkK4vSec, targetVal, if_neg (show (4 : Fin 6) ≠ 0 by decide), if_neg (show (4 : Fin 6) ≠ 3 by decide)]
      by_cases h0 : (0 : ZMod 4) = d <;> by_cases h2d : (2 : ZMod 4) = d <;>
        simp [h0, h2d] <;> linear_combination hhalf

theorem converse2_k4ZMod4_undetected_by_prime_fields (p : ℕ) [Fact p.Prime] :
    ¬ DetectedBy (ZMod p) k4ZMod4System 0 (constSection (0 : ZMod 4)) :=
  converse2_k4ZMod4_undetected_by_any_field (ZMod p)

/-! ## Section 8: Target 4 and First Converse — Exact Hypergraph Characterization -/

def PrimalGraph (C : I → Finset V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ i : I, x ∈ C i ∧ y ∈ C i
  symm _ _ h := ⟨h.1.symm, h.2.imp (fun _ hi => ⟨hi.2, hi.1⟩)⟩
  loopless _ h := h.1 rfl

def IsChordlessCycle (G : SimpleGraph V) (k : ℕ) (f : Fin k → V) : Prop :=
  4 ≤ k ∧ Function.Injective f ∧
  ∀ a b : Fin k, G.Adj (f a) (f b) ↔ (a.1 + 1) % k = b.1 ∨ (b.1 + 1) % k = a.1

def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ (k : ℕ) (f : Fin k → V), ¬ IsChordlessCycle G k f

def IsClique (G : SimpleGraph V) (Q : Finset V) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.Adj x y

def IsConformal (C : I → Finset V) : Prop :=
  ∀ Q : Finset V, Q.Nonempty → IsClique (PrimalGraph C) Q → ∃ i : I, Q ⊆ C i

def HasRIP (C : I → Finset V) : Prop :=
  ∃ (n : ℕ) (e : Fin n ≃ I) (par : Fin n → Fin n),
    (∀ k : Fin n, 0 < k.1 → (par k).1 < k.1) ∧
    (∀ (k j : Fin n), j.1 < k.1 → C (e k) ∩ C (e j) ⊆ C (e (par k)))

def IsWalkList {α : Type*} (G : SimpleGraph α) (p : List α) : Prop :=
  ∀ (m : ℕ) (hm : m + 1 < p.length), G.Adj p[m] p[m + 1]

def IsPathIn {α : Type*} (G : SimpleGraph α) (A : Finset α) (p : List α) (x y : α) : Prop :=
  p.head? = some x ∧ p.getLast? = some y ∧ IsWalkList G p ∧ ∀ z ∈ p, z ∈ A

def ReachableIn {α : Type*} (G : SimpleGraph α) (A : Finset α) (x y : α) : Prop :=
  ∃ p : List α, IsPathIn G A p x y

def IsJoinTree (C : I → Finset V) (T : SimpleGraph I) : Prop :=
  (∀ i j : I, ReachableIn T Finset.univ i j) ∧
  (∀ (k : ℕ) (f : Fin k → I), 3 ≤ k → Function.Injective f →
    ¬ ∀ a : Fin k, T.Adj (f a) (f ⟨(a.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∧
  (∀ (x : V) (i j : I), x ∈ C i → x ∈ C j →
    ∃ p : List I, IsPathIn T (Finset.univ.filter (fun l => x ∈ C l)) p i j)

def HasJoinTree (C : I → Finset V) : Prop :=
  IsEmpty I ∨ ∃ T : SimpleGraph I, IsJoinTree C T

/-! ### List-walk primitives and Dirac's Simplicial Vertex Theorem -/

private lemma list_getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a l),
      List.getLast?_eq_some_getLast h, List.getLast_cons h]

private lemma list_getLast?_drop {α : Type*} {l : List α} {n : ℕ} (h : n < l.length) :
    (l.drop n).getLast? = l.getLast? := by
  have hd : l.drop n ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
  conv_rhs => rw [← List.take_append_drop n l]
  exact (List.getLast?_append_of_ne_nil (l.take n) hd).symm

private lemma isWalkList_reverse {α : Type*} {G : SimpleGraph α} {p : List α}
    (hp : IsWalkList G p) : IsWalkList G p.reverse := fun m hm => by
  rw [List.length_reverse] at hm; rw [List.getElem_reverse, List.getElem_reverse]
  have h1 : p.length - 1 - (m + 1) + 1 = p.length - 1 - m := by omega
  have hadj := hp (p.length - 1 - (m + 1)) (by omega); rw [h1] at hadj; exact G.symm hadj

private lemma isPathIn_reverse {α : Type*} {G : SimpleGraph α} {A : Finset α}
    {p : List α} {x y : α} (hp : IsPathIn G A p x y) : IsPathIn G A p.reverse y x :=
  ⟨by rw [List.head?_reverse]; exact hp.2.1, by rw [List.getLast?_reverse]; exact hp.1,
   isWalkList_reverse hp.2.2.1, fun z hz => hp.2.2.2 z (List.mem_reverse.mp hz)⟩

private lemma isPathIn_single {α : Type*} {G : SimpleGraph α} {A : Finset α}
    {x : α} (hx : x ∈ A) : IsPathIn G A [x] x x :=
  ⟨rfl, rfl, fun _ hm => by simp at hm, fun z hz => by simp only [List.mem_singleton] at hz; rwa [hz]⟩

private lemma isPathIn_cons {α : Type*} {G : SimpleGraph α} {A : Finset α}
    {p : List α} {x y z : α} (hx : x ∈ A) (hxy : G.Adj x y) (hp : IsPathIn G A p y z) :
    IsPathIn G A (x :: p) x z := by
  have hp_ne : p ≠ [] := fun h => by rw [h] at hp; simp at hp
  refine ⟨rfl, by rw [list_getLast?_cons_of_ne_nil x hp_ne]; exact hp.2.1, fun m hm => ?_, fun w hw => ?_⟩
  · cases m with
    | zero =>
      have hp0 : p[0]'(List.length_pos_of_ne_nil hp_ne) = y := by
        rcases List.exists_cons_of_ne_nil hp_ne with ⟨h, t, rfl⟩; exact Option.some.inj hp.1
      simpa [hp0] using hxy
    | succ m' => exact hp.2.2.1 m' (by simpa using hm)
  · rcases List.mem_cons.mp hw with rfl | hwp; exact hx; exact hp.2.2.2 w hwp

private lemma isPathIn_append_tail {α : Type*} {G : SimpleGraph α} {A : Finset α}
    {p q : List α} {x y z : α} (hp : IsPathIn G A p x y) (hq : IsPathIn G A q y z) :
    IsPathIn G A (p ++ q.tail) x z := by
  have hp_ne : p ≠ [] := fun h => by rw [h] at hp; simp at hp
  have hq_ne : q ≠ [] := fun h => by rw [h] at hq; simp at hq
  rcases List.exists_cons_of_ne_nil hq_ne with ⟨qh, qt, rfl⟩
  cases Option.some.inj hq.1; simp only [List.tail_cons]
  cases qt with
  | nil => cases Option.some.inj hq.2.1; simpa using hp
  | cons q1 qt' =>
    have hp_last : p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp_ne; omega) = y := by
      have := hp.2.1; rw [List.getLast?_eq_some_getLast hp_ne] at this
      rw [← Option.some.inj this, List.getLast_eq_getElem]
    refine ⟨by rw [List.head?_append_of_ne_nil _ hp_ne]; exact hp.1,
      by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
         simpa [list_getLast?_cons_of_ne_nil y (List.cons_ne_nil q1 qt')] using hq.2.1,
      fun m hm => ?_, fun w hw => ?_⟩
    · rw [List.length_append] at hm
      by_cases h1 : m + 1 < p.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]; exact hp.2.2.1 m h1
      · by_cases h2 : m + 1 = p.length
        · have hm' : m = p.length - 1 := by omega
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp only [hm', hp_last, show p.length - 1 + 1 - p.length = 0 by omega, List.getElem_cons_zero]
          simpa using hq.2.2.1 0 (by simp)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hadj := hq.2.2.1 (m - p.length + 1) (by simp at hm ⊢; omega)
          have hsub : m + 1 - p.length = m - p.length + 1 := by omega
          simpa [hsub] using hadj
    · rcases List.mem_append.mp hw with hwp | hwq
      · exact hp.2.2.2 w hwp
      · exact hq.2.2.2 w (List.mem_cons_of_mem y hwq)

private lemma reachableIn_trans {α : Type*} {G : SimpleGraph α} {A : Finset α}
    {x y z : α} (h1 : ReachableIn G A x y) (h2 : ReachableIn G A y z) : ReachableIn G A x z := by
  rcases h1 with ⟨p, hp⟩; rcases h2 with ⟨q, hq⟩; exact ⟨p ++ q.tail, isPathIn_append_tail hp hq⟩

private lemma reachableIn_symm {α : Type*} {G : SimpleGraph α} {A : Finset α}
    {x y : α} (h : ReachableIn G A x y) : ReachableIn G A y x := by
  rcases h with ⟨p, hp⟩; exact ⟨p.reverse, isPathIn_reverse hp⟩

private lemma reachableIn_comp_self {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    (B : Finset α) (a : α) :
    ∀ z ∈ B.filter (fun z => ReachableIn G B a z),
      ReachableIn G (B.filter (fun z => ReachableIn G B a z)) a z := by
  classical
  intro z hz; rcases (Finset.mem_filter.mp hz).2 with ⟨p, hp⟩
  refine ⟨p, hp.1, hp.2.1, hp.2.2.1, fun w hw => ?_⟩
  rcases List.getElem_of_mem hw with ⟨idx, hi, rfl⟩
  refine Finset.mem_filter.mpr ⟨hp.2.2.2 _ hw, p.take (idx + 1), ?_, ?_, ?_, fun v hv => hp.2.2.2 v (List.mem_of_mem_take hv)⟩
  · rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < p.length)) with ⟨h, t, heq⟩
    have hh : h = a := by rw [heq] at hp; exact Option.some.inj hp.1
    simp [heq, hh]
  · rw [List.getLast?_eq_some_getLast (by intro h; have := congrArg List.length h; simp [List.length_take] at this; omega),
        List.getLast_eq_getElem]
    congr 1; have hlen : (p.take (idx + 1)).length = idx + 1 := by simp [List.length_take]; omega
    simp only [hlen, Nat.add_sub_cancel]; exact List.getElem_take
  · intro m hm; rw [List.getElem_take, List.getElem_take]
    have hlen : (p.take (idx + 1)).length = idx + 1 := by simp [List.length_take]; omega
    exact hp.2.2.1 m (by omega)

private def IsInternalPath (G : SimpleGraph V) (A : Finset V) (p : List V) (x y : V) : Prop :=
  3 ≤ p.length ∧ p.head? = some x ∧ p.getLast? = some y ∧ IsWalkList G p ∧
  ∀ (i : ℕ) (hi : i < p.length), 0 < i → i + 1 < p.length → p[i] ∈ A

private lemma shortest_internal_path (G : SimpleGraph V) (Ccomp : Finset V) (c0 : V)
    (hCreach : ∀ z ∈ Ccomp, ReachableIn G Ccomp c0 z)
    (u v : V) (huv : u ≠ v) (hnuv : ¬ G.Adj u v)
    (hu_nbr : ∃ w ∈ Ccomp, G.Adj u w) (hv_nbr : ∃ w ∈ Ccomp, G.Adj v w) :
    ∃ p : List V, IsInternalPath G Ccomp p u v ∧
      (∀ i j (hi : i < p.length) (hj : j < p.length), i < j → G.Adj p[i] p[j] → j = i + 1) ∧
      p.Nodup := by
  classical
  rcases hu_nbr with ⟨w1, hw1, huw1⟩; rcases hv_nbr with ⟨w2, hw2, hvw2⟩
  have hex : ∃ n : ℕ, ∃ p : List V, p.length = n ∧ IsInternalPath G Ccomp p u v := by
    rcases reachableIn_trans (reachableIn_symm (hCreach w1 hw1)) (hCreach w2 hw2) with ⟨mid, hmid⟩
    have hmid_ne : mid ≠ [] := fun h => by rw [h] at hmid; simp at hmid
    let p := (u :: mid) ++ [v]
    refine ⟨p.length, p, rfl, by simp [p]; have := List.length_pos_of_ne_nil hmid_ne; omega,
      by simp [p], by simp [p], fun m hm => ?_, fun i hi hi0 hil => ?_⟩
    · simp only [p, List.length_append, List.length_cons, List.length_singleton] at hm
      by_cases h0 : m = 0
      · subst h0
        have hmid0 : mid[0]'(List.length_pos_of_ne_nil hmid_ne) = w1 := by
          rcases List.exists_cons_of_ne_nil hmid_ne with ⟨h, t, rfl⟩; exact Option.some.inj hmid.1
        simp only [p, List.getElem_append_left (show 0 < (u :: mid).length by simp),
          List.getElem_append_left (show 1 < (u :: mid).length by have := List.length_pos_of_ne_nil hmid_ne; simp; omega),
          List.getElem_cons_zero, List.getElem_cons_succ, hmid0]; exact huw1
      · by_cases hlast : m + 1 = mid.length + 1
        · have hmidL : mid[mid.length - 1]'(by have := List.length_pos_of_ne_nil hmid_ne; omega) = w2 := by
            have := hmid.2.1; rw [List.getLast?_eq_some_getLast hmid_ne] at this
            rw [← Option.some.inj this, List.getLast_eq_getElem]
          have hm' : m = mid.length := by omega
          simp only [p, hm', List.getElem_append_left (show mid.length < (u :: mid).length by simp),
            List.getElem_append_right (show (u :: mid).length ≤ mid.length + 1 by simp),
            show mid.length + 1 - (u :: mid).length = 0 by simp, List.getElem_singleton]
          have hcons : (u :: mid)[mid.length]'(by simp) = mid[mid.length - 1]'(by have := List.length_pos_of_ne_nil hmid_ne; omega) := by
            cases hml : mid.length with
            | zero => have := List.length_pos_of_ne_nil hmid_ne; omega
            | succ k => simp
          rw [hcons, hmidL]; exact G.symm hvw2
        · cases m with
          | zero => exact absurd rfl h0
          | succ m' =>
            simp only [p, List.getElem_append_left (show m' + 1 < (u :: mid).length by simp; omega),
              List.getElem_append_left (show m' + 1 + 1 < (u :: mid).length by simp; omega),
              List.getElem_cons_succ]
            exact hmid.2.2.1 m' (by omega)
    · simp only [p, List.length_append, List.length_cons, List.length_singleton] at hi hil
      cases i with
      | zero => omega
      | succ i' =>
        simp only [p, List.getElem_append_left (show i' + 1 < (u :: mid).length by simp; omega),
          List.getElem_cons_succ]
        exact hmid.2.2.2 _ (List.getElem_mem (by omega))
  let nmin := Nat.find hex
  rcases Nat.find_spec hex with ⟨p, hplen, hp_int⟩
  have hp0 : p[0]'(by have := hp_int.1; omega) = u := by
    rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by have := hp_int.1; omega)) with ⟨h, t, rfl⟩
    exact Option.some.inj hp_int.2.1
  have hpl : p[p.length - 1]'(by have := hp_int.1; omega) = v := by
    have hne' := List.ne_nil_of_length_pos (by have := hp_int.1; omega : 0 < p.length)
    have := hp_int.2.2.1; rw [List.getLast?_eq_some_getLast hne'] at this
    rw [← Option.some.inj this, List.getLast_eq_getElem]
  have hno_chord : ∀ i j (hi : i < p.length) (hj : j < p.length), i < j → G.Adj p[i] p[j] → j = i + 1 := by
    intro i j hi hj hij hadj; by_contra hne
    let q := p.take (i + 1) ++ p.drop j
    have hq_len : q.length = i + 1 + (p.length - j) := by simp [q, List.length_take, List.length_drop]; omega
    have hq_ge3 : 3 ≤ q.length := by
      by_contra hq2; have hcases : i = 0 ∧ j = p.length - 1 := by omega
      rw [hcases.1, hcases.2, hp0, hpl] at hadj; exact hnuv hadj
    have htk : (p.take (i + 1)).length = i + 1 := by simp [List.length_take]; omega
    refine Nat.find_min hex (by omega : q.length < nmin) ⟨q, rfl, hq_ge3, ?_, ?_, fun m hm => ?_, fun m hm hm0 hml => ?_⟩
    · rw [List.head?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; omega)]
      rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < p.length)) with ⟨h, t, heq⟩
      have hh : h = u := by rw [heq] at hp_int; exact Option.some.inj hp_int.2.1
      simp [heq, hh]
    · rw [List.getLast?_append_of_ne_nil _ (by intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega),
          list_getLast?_drop (by omega)]; exact hp_int.2.2.1
    · by_cases h1 : m + 1 < i + 1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
        exact hp_int.2.2.2.1 m (by omega)
      · by_cases h2 : m = i
        · subst h2; rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
            List.getElem_take, List.getElem_drop]; simpa [htk] using hadj
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_drop, List.getElem_drop]
          have ha1 : j + (m + 1 - (i + 1)) = j + (m - (i + 1)) + 1 := by omega
          simpa [htk, ha1] using hp_int.2.2.2.1 (j + (m - (i + 1))) (by omega)
    · by_cases h1 : m < i + 1
      · rw [List.getElem_append_left (by omega), List.getElem_take]; exact hp_int.2.2.2.2 m (by omega) hm0 (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_drop]
        simp only [htk]
        exact hp_int.2.2.2.2 (j + (m - (i + 1))) (by omega) (by omega) (by omega)
  have hnodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq; apply Fin.ext
    have hne_lt : ∀ a b (ha : a < p.length) (hb : b < p.length), a < b → p[a] ≠ p[b] := by
      intro a b ha hb hab' hpab
      have hlt1 : a + 1 < b := by
        by_contra h; have hb1 : b = a + 1 := by omega
        have := hp_int.2.2.2.1 a (by omega); simp only [← hb1, hpab] at this; exact G.loopless _ this
      have hb2 := hno_chord a (b - 1) ha (by omega) (by omega) (by rw [hpab]; exact G.symm (hp_int.2.2.2.1 (b - 1) (by omega)))
      by_cases hlast : b + 1 < p.length
      · have := hno_chord a (b + 1) ha hlast (by omega) (by rw [hpab]; exact hp_int.2.2.2.1 b hlast); omega
      · by_cases ha0 : a = 0
        · simp only [ha0, show b = p.length - 1 by omega, hp0, hpl] at hpab; exact huv hpab
        · have := hno_chord (a - 1) b (by omega) hb (by omega) (by rw [← hpab]; exact hp_int.2.2.2.1 (a - 1) (by omega)); omega
    rcases lt_trichotomy i j with h | h | h
    · exact absurd heq (hne_lt i j hi hj h)
    · exact h
    · exact absurd heq.symm (hne_lt j i hj hi h)
  exact ⟨p, hp_int, hno_chord, hnodup⟩

/-- Dirac's Theorem (1961): every finite chordal graph is either a clique or has two
non-adjacent simplicial vertices. -/
private lemma dirac_on (G : SimpleGraph V) :
    ∀ (N : ℕ) (U : Finset V), U.card ≤ N →
      (∀ (k : ℕ) (f : Fin k → V), (∀ i, f i ∈ U) → ¬ IsChordlessCycle G k f) →
      IsClique G U ∨
      ∃ x y : V, x ∈ U ∧ y ∈ U ∧ x ≠ y ∧ ¬ G.Adj x y ∧
        (∀ a ∈ U, ∀ b ∈ U, G.Adj x a → G.Adj x b → a ≠ b → G.Adj a b) ∧
        (∀ a ∈ U, ∀ b ∈ U, G.Adj y a → G.Adj y b → a ≠ b → G.Adj a b) := by
  classical
  intro N; induction N with
  | zero =>
    intro U hU _; left; intro x hx
    rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hU)] at hx; simp at hx
  | succ N ih =>
    intro U hU hch
    by_cases hclq : IsClique G U
    · exact Or.inl hclq
    · right; simp only [IsClique, not_forall] at hclq
      rcases hclq with ⟨a, haU, b, hbU, hab, hnab⟩
      let Seps : Finset (Finset V) :=
        U.powerset.filter (fun S => a ∉ S ∧ b ∉ S ∧ ¬ ReachableIn G (U \ S) a b)
      have hS0_mem : ((U.erase a).erase b) ∈ Seps := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          ((Finset.erase_subset b _).trans (Finset.erase_subset a U)), by simp [hab], by simp, ?_⟩
        rintro ⟨p, hp_h, hp_l, hp_w, hp_in⟩
        have hsub : ∀ z ∈ U \ (U.erase a).erase b, z = a ∨ z = b := fun z hz => by
          rcases Finset.mem_sdiff.mp hz with ⟨hzU, hzne⟩; by_contra h; push_neg at h
          exact hzne (Finset.mem_erase.mpr ⟨h.2, Finset.mem_erase.mpr ⟨h.1, hzU⟩⟩)
        have hp_ne : p ≠ [] := fun h => by rw [h] at hp_h; simp at hp_h
        have hp_len : 2 ≤ p.length := by
          by_contra hlt; have h1 : p.length = 1 := by have := List.length_pos_of_ne_nil hp_ne; omega
          rcases List.length_eq_one_iff.mp h1 with ⟨z, rfl⟩
          exact hab ((Option.some.inj hp_h).symm.trans (Option.some.inj hp_l))
        have hp0 : p[0]'(by omega) = a := by
          rcases List.exists_cons_of_ne_nil hp_ne with ⟨h, t, rfl⟩; exact Option.some.inj hp_h
        have hadj := hp_w 0 (by omega); rw [hp0] at hadj
        rcases hsub (p[1]'(by omega)) (hp_in _ (List.getElem_mem (by omega))) with h1 | h1
        · rw [h1] at hadj; exact G.loopless a hadj
        · rw [h1] at hadj; exact hnab hadj
      rcases Finset.exists_min_image Seps Finset.card ⟨_, hS0_mem⟩ with ⟨S, hS_mem, hS_min⟩
      rcases Finset.mem_filter.mp hS_mem with ⟨hS_pow, haS, hbS, hno_ab⟩
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS_pow
      let Ca := (U \ S).filter (fun z => ReachableIn G (U \ S) a z)
      let Cb := (U \ S).filter (fun z => ReachableIn G (U \ S) b z)
      have haCa : a ∈ Ca := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨haU, haS⟩, [a], isPathIn_single (Finset.mem_sdiff.mpr ⟨haU, haS⟩)⟩
      have hbCb : b ∈ Cb := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbU, hbS⟩, [b], isPathIn_single (Finset.mem_sdiff.mpr ⟨hbU, hbS⟩)⟩
      have hCa_sub : Ca ⊆ U \ S := Finset.filter_subset _ _
      have hCb_sub : Cb ⊆ U \ S := Finset.filter_subset _ _
      have hCaCb_disj : ∀ z, z ∈ Ca → z ∉ Cb := fun z hza hzb =>
        hno_ab (reachableIn_trans (Finset.mem_filter.mp hza).2 (reachableIn_symm (Finset.mem_filter.mp hzb).2))
      have hno_edge : ∀ u ∈ Ca, ∀ w ∈ Cb, ¬ G.Adj u w := fun u hu w hw hadj =>
        hno_ab (reachableIn_trans (reachableIn_trans (Finset.mem_filter.mp hu).2
          ⟨[u, w], rfl, rfl, fun m hm => by have : m = 0 := by simp at hm; omega; subst this; exact hadj,
            fun z hz => by simp only [List.mem_cons, List.mem_singleton] at hz; rcases hz with rfl | rfl; exact hCa_sub hu; exact hCb_sub hw⟩)
          (reachableIn_symm (Finset.mem_filter.mp hw).2))
      have hnbr : ∀ (c0 : V) (u : V), u ∈ (U \ S).filter (fun z => ReachableIn G (U \ S) c0 z) →
          ∀ w ∈ U, G.Adj u w → w ∈ (U \ S).filter (fun z => ReachableIn G (U \ S) c0 z) ∪ S := by
        intro c0 u hu w hwU hadj
        by_cases hwS : w ∈ S
        · exact Finset.mem_union_right _ hwS
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwU, hwS⟩,
            reachableIn_trans (Finset.mem_filter.mp hu).2 ⟨[u, w], rfl, rfl,
              fun m hm => by have : m = 0 := by simp at hm; omega; subst this; exact hadj,
              fun z hz => by simp only [List.mem_cons, List.mem_singleton] at hz
                             rcases hz with rfl | rfl; exact (Finset.mem_filter.mp hu).1; exact Finset.mem_sdiff.mpr ⟨hwU, hwS⟩⟩⟩)
      have hS_nbrs : ∀ x ∈ S, (∃ u ∈ Ca, G.Adj x u) ∧ (∃ w ∈ Cb, G.Adj x w) := by
        intro x hxS
        have hreach : ReachableIn G (U \ S.erase x) a b := by
          by_contra hno
          exact absurd (hS_min _ (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x S).trans hSU),
              fun h => haS (Finset.erase_subset x S h), fun h => hbS (Finset.erase_subset x S h), hno⟩))
            (not_le_of_gt (Finset.card_erase_lt_of_mem hxS))
        have hfind : ∀ (src dst : V), src ∉ S → ¬ ReachableIn G (U \ S) src dst →
            ReachableIn G (U \ S.erase x) src dst →
            ∃ u ∈ (U \ S).filter (fun z => ReachableIn G (U \ S) src z), G.Adj x u := by
          intro src dst hsrc hno' ⟨p, hp_h, hp_l, hp_w, hp_in⟩
          have hx_in : ∃ idx : ℕ, ∃ hi : idx < p.length, p[idx] = x := by
            by_contra hnone; push_neg at hnone
            exact hno' ⟨p, hp_h, hp_l, hp_w, fun z hz => by
              rcases List.getElem_of_mem hz with ⟨idx, hi, rfl⟩
              rcases Finset.mem_sdiff.mp (hp_in _ hz) with ⟨hzU, hzSe⟩
              exact Finset.mem_sdiff.mpr ⟨hzU, fun hzS => hzSe (Finset.mem_erase.mpr ⟨hnone idx hi, hzS⟩)⟩⟩
          let idx := Nat.find hx_in; rcases Nat.find_spec hx_in with ⟨hidx_lt, hidx_eq⟩
          have hidx_pos : 0 < idx := by
            by_contra h0; have h0' : idx = 0 := by omega
            have hp0 : p[0]'(by omega) = src := by
              rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega)) with ⟨h, t, rfl⟩
              exact Option.some.inj hp_h
            simp only [h0', hp0] at hidx_eq; exact hsrc (hidx_eq.symm ▸ hxS)
          let pre := p.take idx
          have hlen : pre.length = idx := by simp [pre, List.length_take]; omega
          have hpre_in : ∀ z ∈ pre, z ∈ U \ S := fun z hz => by
            rcases List.getElem_of_mem hz with ⟨m, hm, rfl⟩
            have hm_lt : m < idx := by omega
            rw [show pre[m] = p[m]'(by omega) from List.getElem_take]
            rcases Finset.mem_sdiff.mp (hp_in _ (List.getElem_mem (by omega))) with ⟨hzU, hzSe⟩
            exact Finset.mem_sdiff.mpr ⟨hzU, fun hzS => hzSe (Finset.mem_erase.mpr
              ⟨fun h => Nat.find_min hx_in hm_lt ⟨by omega, h⟩, hzS⟩)⟩
          let u := p[idx - 1]'(by omega)
          refine ⟨u, Finset.mem_filter.mpr ⟨hpre_in u (by
              rw [show u = pre[idx - 1]'(by omega) from (List.getElem_take).symm]; exact List.getElem_mem _),
            pre, ?_, ?_, fun m hm => by rw [List.getElem_take, List.getElem_take]; exact hp_w m (by omega), hpre_in⟩, ?_⟩
          · rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < p.length)) with ⟨h, t, heq⟩
            have hh : h = src := by rw [heq] at hp_h; exact Option.some.inj hp_h
            dsimp only [pre]; rw [heq, ← hh]; cases idx with | zero => omega | succ k => simp
          · rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
            congr 1; simp only [hlen]; exact List.getElem_take
          · have hadj := hp_w (idx - 1) (by omega)
            have h1 : idx - 1 + 1 = idx := by omega
            simp only [h1, hidx_eq] at hadj; exact G.symm hadj
        exact ⟨hfind a b haS hno_ab hreach, hfind b a hbS (fun h => hno_ab (reachableIn_symm h)) (reachableIn_symm hreach)⟩
      have hS_clique : IsClique G S := by
        intro x hxS y hyS hxy; by_contra hnxy
        rcases shortest_internal_path G Ca a (reachableIn_comp_self G (U \ S) a) x y hxy hnxy
          (hS_nbrs x hxS).1 (hS_nbrs y hyS).1 with ⟨p, hp_int, hp_nc, hp_nd⟩
        rcases shortest_internal_path G Cb b (reachableIn_comp_self G (U \ S) b) y x hxy.symm
          (fun h => hnxy (G.symm h)) (hS_nbrs y hyS).2 (hS_nbrs x hxS).2 with ⟨q, hq_int, hq_nc, hq_nd⟩
        let L1 := p.length - 1; let L2 := q.length - 1; let k := L1 + L2
        have hL1 : 2 ≤ L1 := by have := hp_int.1; omega
        have hL2 : 2 ≤ L2 := by have := hq_int.1; omega
        let f : Fin k → V := fun i => if hi : i.1 < L1 then p[i.1]'(by omega) else q[i.1 - L1]'(by omega)
        have hp0 : p[0]'(by omega) = x := by
          rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega)) with ⟨h, t, rfl⟩; exact Option.some.inj hp_int.2.1
        have hpl : p[L1]'(by omega) = y := by
          have := hp_int.2.2.1; rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega))] at this
          rw [← Option.some.inj this, List.getLast_eq_getElem]
        have hq0 : q[0]'(by omega) = y := by
          rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega)) with ⟨h, t, rfl⟩; exact Option.some.inj hq_int.2.1
        have hql : q[L2]'(by omega) = x := by
          have := hq_int.2.2.1; rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega))] at this
          rw [← Option.some.inj this, List.getLast_eq_getElem]
        refine hch k f (fun i => ?_) ⟨by omega, fun i j heq => ?_, fun i j => ?_⟩
        · dsimp only [f]; split_ifs with hi
          · by_cases h0 : i.1 = 0
            · simp only [h0, hp0]; exact hSU hxS
            · exact (Finset.mem_sdiff.mp (hCa_sub (hp_int.2.2.2.2 i.1 (by omega) (by omega) (by omega)))).1
          · by_cases h0 : i.1 = L1
            · simp only [h0, Nat.sub_self, hq0]; exact hSU hyS
            · exact (Finset.mem_sdiff.mp (hCb_sub (hq_int.2.2.2.2 (i.1 - L1) (by omega) (by omega) (by omega)))).1
        · apply Fin.ext; dsimp only [f] at heq; split_ifs at heq with hi hj
          · exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp_nd) (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) heq)
          · exfalso; by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = L1
            · simp only [hi0, hp0, hj0, Nat.sub_self, hq0] at heq; exact hxy heq
            · simp only [hi0, hp0] at heq
              exact (Finset.mem_sdiff.mp (hCb_sub (heq.symm ▸ hq_int.2.2.2.2 (j.1 - L1) (by omega) (by omega) (by omega)))).2 hxS
            · simp only [hj0, Nat.sub_self, hq0] at heq
              exact (Finset.mem_sdiff.mp (hCa_sub (heq ▸ hp_int.2.2.2.2 i.1 (by omega) (by omega) (by omega)))).2 hyS
            · exact hCaCb_disj _ (hp_int.2.2.2.2 i.1 (by omega) (by omega) (by omega))
                (heq.symm ▸ hq_int.2.2.2.2 (j.1 - L1) (by omega) (by omega) (by omega))
          · exfalso; by_cases hi0 : i.1 = L1 <;> by_cases hj0 : j.1 = 0
            · simp only [hi0, Nat.sub_self, hq0, hj0, hp0] at heq; exact hxy.symm heq
            · simp only [hi0, Nat.sub_self, hq0] at heq
              exact (Finset.mem_sdiff.mp (hCa_sub (heq.symm ▸ hp_int.2.2.2.2 j.1 (by omega) (by omega) (by omega)))).2 hyS
            · simp only [hj0, hp0] at heq
              exact (Finset.mem_sdiff.mp (hCb_sub (heq ▸ hq_int.2.2.2.2 (i.1 - L1) (by omega) (by omega) (by omega)))).2 hxS
            · exact hCaCb_disj _ (heq.symm ▸ hp_int.2.2.2.2 j.1 (by omega) (by omega) (by omega))
                (hq_int.2.2.2.2 (i.1 - L1) (by omega) (by omega) (by omega))
          · have hval := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nd) (a₁ := ⟨i.1 - L1, by omega⟩) (a₂ := ⟨j.1 - L1, by omega⟩) heq)
            dsimp at hval; omega
        · have hdir : ∀ a' b' : Fin k, a'.1 < b'.1 → (G.Adj (f a') (f b') ↔ b'.1 = a'.1 + 1 ∨ (a'.1 = 0 ∧ b'.1 = k - 1)) := by
            intro a' b' hab'; dsimp only [f]; split_ifs with ha' hb'
            · exact ⟨fun h => Or.inl (hp_nc a'.1 b'.1 (by omega) (by omega) hab' h),
                     fun h => by rcases h with h | ⟨_, _⟩
                                 · simpa only [h] using hp_int.2.2.2.1 a'.1 (by omega)
                                 · omega⟩
            · constructor
              · intro hadj; by_cases ha0 : a'.1 = 0 <;> by_cases hb0 : b'.1 = L1
                · simp only [ha0, hp0, hb0, Nat.sub_self, hq0] at hadj; exact absurd hadj hnxy
                · right; refine ⟨ha0, ?_⟩; simp only [ha0, hp0, ← hql] at hadj
                  have := hq_nc (b'.1 - L1) L2 (by omega) (by omega) (by omega) (G.symm hadj); omega
                · left; simp only [hb0, Nat.sub_self, hq0, ← hpl] at hadj
                  have := hp_nc a'.1 L1 (by omega) (by omega) (by omega) hadj; omega
                · exact absurd hadj (hno_edge _ (hp_int.2.2.2.2 a'.1 (by omega) (by omega) (by omega))
                    _ (hq_int.2.2.2.2 (b'.1 - L1) (by omega) (by omega) (by omega)))
              · rintro (h | ⟨ha0, hbk⟩)
                · simp only [show a'.1 = L1 - 1 by omega, show b'.1 = L1 by omega, Nat.sub_self, hq0, ← hpl]
                  simpa [show L1 - 1 + 1 = L1 by omega] using hp_int.2.2.2.1 (L1 - 1) (by omega)
                · simp only [ha0, hp0, ← hql, show b'.1 - L1 = L2 - 1 by omega]
                  exact G.symm (by simpa [show L2 - 1 + 1 = L2 by omega] using hq_int.2.2.2.1 (L2 - 1) (by omega))
            · omega
            · exact ⟨fun h => Or.inl (by have := hq_nc (a'.1 - L1) (b'.1 - L1) (by omega) (by omega) (by omega) h; omega),
                     fun h => by rcases h with h | ⟨_, _⟩
                                 · simp only [show b'.1 - L1 = a'.1 - L1 + 1 by omega]; exact hq_int.2.2.2.1 (a'.1 - L1) (by omega)
                                 · omega⟩
          have hmod_iff : ∀ a' b' : Fin k, a'.1 < b'.1 →
              ((b'.1 = a'.1 + 1 ∨ (a'.1 = 0 ∧ b'.1 = k - 1)) ↔ (a'.1 + 1) % k = b'.1 ∨ (b'.1 + 1) % k = a'.1) := by
            intro a' b' hab'
            rw [Nat.mod_eq_of_lt (by omega : a'.1 + 1 < k)]
            by_cases hbk : b'.1 + 1 = k
            · rw [hbk, Nat.mod_self]; omega
            · rw [Nat.mod_eq_of_lt (by omega : b'.1 + 1 < k)]; omega
          rcases lt_trichotomy i.1 j.1 with h | h | h
          · rw [hdir i j h, hmod_iff i j h]
          · rcases Fin.ext h with rfl; constructor
            · intro h; exact absurd h (G.loopless _)
            · rintro (h | h) <;>
              · by_cases hm : i.1 + 1 = k
                · rw [hm, Nat.mod_self] at h; omega
                · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · rw [G.adj_comm, hdir j i h, hmod_iff j i h, or_comm]
      have hpick : ∀ (c0 : V) (hc0 : c0 ∈ U \ S)
          (hmiss : ∃ z ∈ U, z ∉ (U \ S).filter (fun w => ReachableIn G (U \ S) c0 w) ∪ S),
          ∃ u ∈ (U \ S).filter (fun w => ReachableIn G (U \ S) c0 w),
            ∀ w₁ ∈ U, ∀ w₂ ∈ U, G.Adj u w₁ → G.Adj u w₂ → w₁ ≠ w₂ → G.Adj w₁ w₂ := by
        intro c0 hc0 ⟨z, hzU, hznot⟩
        let Ccomp := (U \ S).filter (fun w => ReachableIn G (U \ S) c0 w)
        have hc0C : c0 ∈ Ccomp := Finset.mem_filter.mpr ⟨hc0, [c0], isPathIn_single hc0⟩
        have hsub : Ccomp ∪ S ⊆ U := Finset.union_subset ((Finset.filter_subset _ _).trans Finset.sdiff_subset) hSU
        have hlt : (Ccomp ∪ S).card < U.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hznot (h.symm ▸ hzU)⟩)
        rcases ih (Ccomp ∪ S) (by omega) (fun k f hf => hch k f (fun i => hsub (hf i))) with hclqA | ⟨u₁, u₂, hu₁, hu₂, hne, hnadj, hs₁, hs₂⟩
        · exact ⟨c0, hc0C, fun w₁ hw₁ w₂ hw₂ h1 h2 h12 => hclqA w₁ (hnbr c0 c0 hc0C w₁ hw₁ h1) w₂ (hnbr c0 c0 hc0C w₂ hw₂ h2) h12⟩
        · by_cases h1S : u₁ ∈ S
          · have h2C : u₂ ∈ Ccomp := (Finset.mem_union.mp hu₂).resolve_right (fun h2S => hnadj (hS_clique u₁ h1S u₂ h2S hne))
            exact ⟨u₂, h2C, fun w₁ hw₁ w₂ hw₂ h1 h2 h12 => hs₂ w₁ (hnbr c0 u₂ h2C w₁ hw₁ h1) w₂ (hnbr c0 u₂ h2C w₂ hw₂ h2) h1 h2 h12⟩
          · have h1C : u₁ ∈ Ccomp := (Finset.mem_union.mp hu₁).resolve_right h1S
            exact ⟨u₁, h1C, fun w₁ hw₁ w₂ hw₂ h1 h2 h12 => hs₁ w₁ (hnbr c0 u₁ h1C w₁ hw₁ h1) w₂ (hnbr c0 u₁ h1C w₂ hw₂ h2) h1 h2 h12⟩
      rcases hpick a (Finset.mem_sdiff.mpr ⟨haU, haS⟩)
        ⟨b, hbU, fun h => by rcases Finset.mem_union.mp h with h1 | h2; exact hCaCb_disj b h1 hbCb; exact hbS h2⟩ with ⟨x, hxCa, hsx⟩
      rcases hpick b (Finset.mem_sdiff.mpr ⟨hbU, hbS⟩)
        ⟨a, haU, fun h => by rcases Finset.mem_union.mp h with h1 | h2; exact hCaCb_disj a haCa h1; exact haS h2⟩ with ⟨y, hyCb, hsy⟩
      exact ⟨x, (Finset.mem_sdiff.mp (hCa_sub hxCa)).1, y, (Finset.mem_sdiff.mp (hCb_sub hyCb)).1,
        fun h => hCaCb_disj x hxCa (h.symm ▸ hyCb), hno_edge x hxCa y hyCb, hsx, hsy⟩

theorem dirac_simplicial_vertex (G : SimpleGraph V) (hch : IsChordal G) (hne : Nonempty V) :
    ∃ x : V, ∀ a b : V, G.Adj x a → G.Adj x b → a ≠ b → G.Adj a b := by
  rcases dirac_on G (Fintype.card V) Finset.univ le_rfl (fun k f _ => hch k f) with hclq | ⟨x, _, _, _, _, _, hsx, _⟩
  · rcases hne with ⟨x⟩; exact ⟨x, fun a b _ _ hab => hclq a (Finset.mem_univ _) b (Finset.mem_univ _) hab⟩
  · exact ⟨x, fun a b ha hb hab => hsx a (Finset.mem_univ _) b (Finset.mem_univ _) ha hb hab⟩

/-! ### GYO Reduction: `(IsChordal ∧ IsConformal) → HasRIP` -/

private lemma hasRIP_of_chordal_conformal_aux :
    ∀ (N : ℕ) {V' : Type u} {I' : Type w} [Fintype V'] [DecidableEq V'] [Fintype I'] [DecidableEq I']
      (C : I' → Finset V'),
      Fintype.card V' + Fintype.card I' ≤ N →
      (∀ x : V', ∃ i : I', x ∈ C i) →
      IsChordal (PrimalGraph C) → IsConformal C → HasRIP C := by
  intro N; induction N with
  | zero =>
    intro V' I' _ _ _ _ C hN _ _ _
    have hI0 : Fintype.card I' = 0 := by omega
    exact ⟨0, (Fintype.equivFinOfCardEq hI0).symm, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | succ N ih =>
    intro V' I' _ _ _ _ C hN hcov hch hconf
    classical
    by_cases hI1 : Fintype.card I' ≤ 1
    · exact ⟨Fintype.card I', (Fintype.equivFin I').symm, id,
        fun k hk => by have := k.2; omega, fun k j hjk => by have := k.2; omega⟩
    · by_cases hsub : ∃ i j : I', i ≠ j ∧ C i ⊆ C j
      · rcases hsub with ⟨i, j, hij, hCij⟩
        let I1 := {x : I' // x ≠ i}
        let C1 : I1 → Finset V' := fun x => C x.1
        have hcard1 : Fintype.card I1 + 1 = Fintype.card I' := by
          dsimp only [I1]; rw [Fintype.card_subtype]
          have heq : Finset.univ.filter (fun x : I' => x ≠ i) = Finset.univ.erase i := by ext x; simp
          rw [heq, Finset.card_erase_add_one (Finset.mem_univ i), Fintype.card]
        have hcov1 : ∀ x : V', ∃ a : I1, x ∈ C1 a := fun x => by
          rcases hcov x with ⟨k, hk⟩
          by_cases hki : k = i
          · exact ⟨⟨j, hij.symm⟩, hCij (hki ▸ hk)⟩
          · exact ⟨⟨k, hki⟩, hk⟩
        have hpg : PrimalGraph C1 = PrimalGraph C := by
          ext x y; simp only [PrimalGraph]; constructor
          · rintro ⟨hne, ⟨k, _⟩, hx, hy⟩; exact ⟨hne, k, hx, hy⟩
          · rintro ⟨hne, k, hx, hy⟩
            by_cases hki : k = i
            · exact ⟨hne, ⟨j, hij.symm⟩, hCij (hki ▸ hx), hCij (hki ▸ hy)⟩
            · exact ⟨hne, ⟨k, hki⟩, hx, hy⟩
        have hconf1 : IsConformal C1 := fun Q hQne hQclq => by
          rw [hpg] at hQclq; rcases hconf Q hQne hQclq with ⟨k, hk⟩
          by_cases hki : k = i
          · exact ⟨⟨j, hij.symm⟩, (hki ▸ hk).trans hCij⟩
          · exact ⟨⟨k, hki⟩, hk⟩
        rcases ih C1 (by omega) hcov1 (hpg.symm ▸ hch) hconf1 with ⟨n1, e1, par1, hpar1_lt, hpar1_rip⟩
        let e : Fin (n1 + 1) ≃ I' :=
          { toFun := fun k => if hk : k.1 < n1 then (e1 ⟨k.1, hk⟩).1 else i
            invFun := fun x => if hx : x = i then ⟨n1, Nat.lt_succ_self n1⟩
                               else ⟨(e1.symm ⟨x, hx⟩).1, Nat.lt_succ_of_lt (e1.symm ⟨x, hx⟩).2⟩
            left_inv := fun k => by
              dsimp
              by_cases hk : k.1 < n1
              · rw [dif_pos hk, dif_neg (e1 ⟨k.1, hk⟩).2]
                apply Fin.ext; simp
              · rw [dif_neg hk, dif_pos rfl]
                apply Fin.ext; dsimp; have := k.2; omega
            right_inv := fun x => by
              dsimp
              by_cases hx : x = i
              · rw [dif_pos hx, dif_neg (Nat.lt_irrefl n1)]; exact hx.symm
              · rw [dif_neg hx, dif_pos (e1.symm ⟨x, hx⟩).2]; simp }
        let par : Fin (n1 + 1) → Fin (n1 + 1) := fun k =>
          if hk : k.1 < n1 then ⟨(par1 ⟨k.1, hk⟩).1, Nat.lt_succ_of_lt (par1 ⟨k.1, hk⟩).2⟩
          else ⟨(e1.symm ⟨j, hij.symm⟩).1, Nat.lt_succ_of_lt (e1.symm ⟨j, hij.symm⟩).2⟩
        refine ⟨n1 + 1, e, par, fun k hk0 => ?_, fun k l hlk => ?_⟩
        · dsimp only [par]; split_ifs with hk
          · exact hpar1_lt ⟨k.1, hk⟩ hk0
          · have := k.2; have := (e1.symm ⟨j, hij.symm⟩).2; omega
        · by_cases hk : k.1 < n1
          · have hl : l.1 < n1 := by omega
            have hp : (par1 ⟨k.1, hk⟩).1 < n1 := (par1 ⟨k.1, hk⟩).2
            simp only [par, e, dif_pos hk, dif_pos hl, dif_pos hp]
            exact hpar1_rip ⟨k.1, hk⟩ ⟨l.1, hl⟩ hlk
          · have hl : l.1 < n1 := by have := k.2; omega
            have hp : (e1.symm ⟨j, hij.symm⟩).1 < n1 := (e1.symm ⟨j, hij.symm⟩).2
            simp only [par, e, dif_neg hk, dif_pos hl, dif_pos hp, Equiv.apply_symm_apply]
            exact fun x hx => hCij (Finset.mem_inter.mp hx).1
      · push_neg at hsub
        have hVne : Nonempty V' := by
          by_contra hVe; rw [not_nonempty_iff] at hVe
          have hIpos : 1 < Fintype.card I' := by omega
          rcases Fintype.exists_pair_of_one_lt_card hIpos with ⟨i, j, hij⟩
          exact hsub i j hij (fun x hx => hVe.elim x)
        rcases dirac_simplicial_vertex (PrimalGraph C) hch hVne with ⟨v₀, hv₀⟩
        let Q := insert v₀ (Finset.univ.filter (fun u => (PrimalGraph C).Adj v₀ u))
        have hQclq : IsClique (PrimalGraph C) Q := fun x hx y hy hxy => by
          simp only [Q, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · exact absurd rfl hxy
          · exact hy
          · exact (PrimalGraph C).symm hx
          · exact hv₀ x y hx hy hxy
        rcases hconf Q ⟨v₀, Finset.mem_insert_self v₀ _⟩ hQclq with ⟨k₀, hk₀⟩
        have hv₀_uniq : ∀ j : I', v₀ ∈ C j → j = k₀ := fun j hj => by
          by_contra hne
          apply hsub j k₀ hne
          intro u hu; apply hk₀
          simp only [Q, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases huv : u = v₀
          · exact Or.inl huv
          · exact Or.inr ⟨Ne.symm huv, j, hj, hu⟩
        let V1 := {x : V' // x ≠ v₀}
        let C1 : I' → Finset V1 := fun i => Finset.univ.filter (fun x : V1 => x.1 ∈ C i)
        have hcardV1 : Fintype.card V1 + 1 = Fintype.card V' := by
          dsimp only [V1]; rw [Fintype.card_subtype]
          have heq : Finset.univ.filter (fun x : V' => x ≠ v₀) = Finset.univ.erase v₀ := by ext x; simp
          rw [heq, Finset.card_erase_add_one (Finset.mem_univ v₀), Fintype.card]
        have hcov1 : ∀ x : V1, ∃ i : I', x ∈ C1 i := fun x => by
          rcases hcov x.1 with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        have hadj1 : ∀ x y : V1, (PrimalGraph C1).Adj x y ↔ (PrimalGraph C).Adj x.1 y.1 := fun x y => by
          simp [PrimalGraph, C1, Subtype.ext_iff]
        have hch1 : IsChordal (PrimalGraph C1) := fun k f hf =>
          hch k (fun a => (f a).1) ⟨hf.1, Subtype.val_injective.comp hf.2.1, fun a b => (hadj1 (f a) (f b)).symm.trans (hf.2.2 a b)⟩
        have hconf1 : IsConformal C1 := fun K hKne hKclq => by
          let K' := K.map ⟨Subtype.val, Subtype.val_injective⟩
          have hK'clq : IsClique (PrimalGraph C) K' := fun x hx y hy hxy => by
            rcases Finset.mem_map.mp hx with ⟨x', hx', rfl⟩
            rcases Finset.mem_map.mp hy with ⟨y', hy', rfl⟩
            exact (hadj1 x' y').mp (hKclq x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h)))
          rcases hconf K' (hKne.map _) hK'clq with ⟨i, hi⟩
          exact ⟨i, fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi (Finset.mem_map_of_mem _ hx)⟩⟩
        rcases ih C1 (by omega) hcov1 hch1 hconf1 with ⟨n, e, par, hpar_lt, hpar_rip⟩
        refine ⟨n, e, par, hpar_lt, fun k l hlk x hx => ?_⟩
        rcases Finset.mem_inter.mp hx with ⟨hxk, hxl⟩
        have hne : x ≠ v₀ := fun hxv => by
          subst hxv
          have heq := (hv₀_uniq (e k) hxk).trans (hv₀_uniq (e l) hxl).symm
          have := congrArg Fin.val (e.injective heq); omega
        have hmem1 : (⟨x, hne⟩ : V1) ∈ C1 (e k) ∩ C1 (e l) :=
          Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩,
                                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxl⟩⟩
        exact (Finset.mem_filter.mp (hpar_rip k l hlk hmem1)).2

theorem hasRIP_of_chordal_conformal (C : I → Finset V) (hcov : ∀ x : V, ∃ i : I, x ∈ C i)
    (hch : IsChordal (PrimalGraph C)) (hconf : IsConformal C) : HasRIP C :=
  hasRIP_of_chordal_conformal_aux (Fintype.card V + Fintype.card I) C le_rfl hcov hch hconf

/-! ### Equivalence `HasJoinTree C ↔ HasRIP C` -/

theorem hasJoinTree_of_hasRIP (C : I → Finset V) (hrip : HasRIP C) : HasJoinTree C := by
  classical
  rcases hrip with ⟨n, e, par, hpar_lt, hpar_rip⟩
  cases n with
  | zero => exact Or.inl ⟨fun i => (e.symm i).elim0⟩
  | succ m =>
    right
    let T : SimpleGraph I :=
      { Adj := fun i j => ∃ k : Fin (m + 1), 0 < k.1 ∧ ((e k = i ∧ e (par k) = j) ∨ (e k = j ∧ e (par k) = i))
        symm := fun _ _ ⟨k, hk, h⟩ => ⟨k, hk, h.symm⟩
        loopless := fun i ⟨k, hk, h⟩ => by
          have hlt := hpar_lt k hk
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have := congrArg Fin.val (e.injective (h1.trans h2.symm)) <;> omega }
    have hwalk_down : ∀ (k : Fin (m + 1)), ReachableIn T Finset.univ (e k) (e 0) := by
      intro k; induction hkv : k.1 using Nat.strong_induction_on generalizing k with
      | h d ih =>
        by_cases h0 : d = 0
        · have hk0 : k = 0 := Fin.ext (hkv.trans h0); subst hk0; exact ⟨[e 0], isPathIn_single (Finset.mem_univ _)⟩
        · have hkpos : 0 < k.1 := by omega
          have hlt := hpar_lt k hkpos
          rcases ih (par k).1 (by omega) (par k) rfl with ⟨p, hp⟩
          exact ⟨e k :: p, isPathIn_cons (Finset.mem_univ _) ⟨k, hkpos, Or.inl ⟨rfl, rfl⟩⟩ hp⟩
    refine ⟨T, fun i j => ?_, fun k f hk hf hcyc => ?_, fun x i j hxi hxj => ?_⟩
    · exact reachableIn_trans (by simpa using hwalk_down (e.symm i))
        (reachableIn_symm (by simpa using hwalk_down (e.symm j)))
    · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      rcases Finset.exists_max_image Finset.univ (fun a : Fin k => (e.symm (f a)).1) hne with ⟨a, _, hamax⟩
      let a_next : Fin k := ⟨(a.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let a_prev : Fin k := ⟨(a.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      have hne_pn : a_prev ≠ a_next := by
        intro heq; have hv := congrArg Fin.val heq; dsimp only [a_prev, a_next] at hv
        by_cases h1 : a.1 = 0
        · simp only [h1, zero_add, Nat.mod_eq_of_lt (by omega : 1 < k),
            Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv; omega
        · by_cases h2 : a.1 + 1 = k
          · simp only [h2, Nat.mod_self] at hv
            have h3 : (a.1 + k - 1) % k = a.1 - 1 := by
              have : a.1 + k - 1 = k + (a.1 - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h3] at hv; omega
          · rw [Nat.mod_eq_of_lt (by omega : a.1 + 1 < k)] at hv
            have h3 : (a.1 + k - 1) % k = a.1 - 1 := by
              have : a.1 + k - 1 = k + (a.1 - 1) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            rw [h3] at hv; omega
      have hadj_next : T.Adj (f a) (f a_next) := hcyc a
      have hadj_prev : T.Adj (f a) (f a_prev) := by
        have hstep := hcyc a_prev
        have hwrap : (⟨(a_prev.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = a := by
          apply Fin.ext; dsimp only [a_prev]
          by_cases h0 : a.1 = 0
          · simp only [h0, zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k)]
            rw [show k - 1 + 1 = k by omega, Nat.mod_self]
          · have : a.1 + k - 1 = k + (a.1 - 1) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), show a.1 - 1 + 1 = a.1 by omega,
                Nat.mod_eq_of_lt a.2]
        rw [hwrap] at hstep; exact T.symm hstep
      have hpar_eq : ∀ b : Fin k, T.Adj (f a) (f b) → f b = e (par (e.symm (f a))) := by
        intro b ⟨r, hr, hcase⟩
        have hle := hamax b (Finset.mem_univ b)
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hra : r = e.symm (f a) := by rw [← h1]; simp
          rw [← h2, hra]
        · have hrb : r = e.symm (f b) := by rw [← h1]; simp
          have hpa : par r = e.symm (f a) := by rw [← h2]; simp
          have hlt := hpar_lt r hr; rw [hrb, hpa] at hlt; omega
      exact hne_pn (hf ((hpar_eq a_prev hadj_prev).trans (hpar_eq a_next hadj_next).symm))
    · let Ax := Finset.univ.filter (fun l : I => x ∈ C l)
      have hne_idx : (Finset.univ.filter (fun k : Fin (m + 1) => x ∈ C (e k))).Nonempty :=
        ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hxi⟩⟩
      rcases Finset.exists_min_image _ (fun k : Fin (m + 1) => k.1) hne_idx with ⟨j₀, hj₀_mem, hj₀_min⟩
      have hwalk_j0 : ∀ k : Fin (m + 1), x ∈ C (e k) → ReachableIn T Ax (e k) (e j₀) := by
        intro k; induction hkv : k.1 using Nat.strong_induction_on generalizing k with
        | h d ih =>
          intro hxk
          have hle := hj₀_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩)
          by_cases heq : k = j₀
          · subst heq; exact ⟨[e k], isPathIn_single (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩)⟩
          · have hlt_j : j₀.1 < k.1 := by have : k.1 ≠ j₀.1 := fun h => heq (Fin.ext h); omega
            have hxp : x ∈ C (e (par k)) := hpar_rip k j₀ hlt_j
              (Finset.mem_inter.mpr ⟨hxk, (Finset.mem_filter.mp hj₀_mem).2⟩)
            have hlt_p := hpar_lt k (by omega)
            rcases ih (par k).1 (by omega) (par k) rfl hxp with ⟨p, hp⟩
            exact ⟨e k :: p, isPathIn_cons (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxk⟩)
              ⟨k, by omega, Or.inl ⟨rfl, rfl⟩⟩ hp⟩
      exact reachableIn_trans (by simpa using hwalk_j0 (e.symm i) (by simpa using hxi))
        (reachableIn_symm (by simpa using hwalk_j0 (e.symm j) (by simpa using hxj)))

/-- Shortest-walk elimination to a `Nodup` simple path inside the same set `A`. -/
private lemma exists_nodup_path_of_reachable {α : Type*} {G : SimpleGraph α} {A : Finset α}
    {x y : α} (h : ReachableIn G A x y) :
    ∃ p : List α, IsPathIn G A p x y ∧ p.Nodup := by
  classical
  have hex : ∃ n : ℕ, ∃ p : List α, p.length = n ∧ IsPathIn G A p x y := by
    rcases h with ⟨p, hp⟩; exact ⟨p.length, p, rfl, hp⟩
  rcases Nat.find_spec hex with ⟨p, hplen, hp⟩
  refine ⟨p, hp, ?_⟩
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq; apply Fin.ext
  have hne : ∀ a b (ha : a < p.length) (hb : b < p.length), a < b → p[a] ≠ p[b] := by
    intro a b ha hb hab hpab
    let q := p.take a ++ p.drop b
    have hq_len : q.length = a + (p.length - b) := by simp [q, List.length_take, List.length_drop]; omega
    have htk : (p.take a).length = a := by simp [List.length_take]; omega
    have hq_path : IsPathIn G A q x y := by
      refine ⟨?_, ?_, fun m hm => ?_, fun z hz => ?_⟩
      · cases a with
        | zero =>
          simp only [q, List.take_zero, List.nil_append]
          have hdb_ne : p.drop b ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
          rcases List.exists_cons_of_ne_nil hdb_ne with ⟨dh, dt, hdb⟩
          have hdh : dh = p[b] := by have := congrArg (fun l => l[0]?) hdb; simp [List.getElem?_drop, List.getElem?_eq_getElem hb] at this; exact this.symm
          rw [hdb, List.head?_cons, hdh, ← hpab]
          rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < p.length)) with ⟨h0, t0, heq0⟩
          have : h0 = x := by rw [heq0] at hp; exact Option.some.inj hp.1
          simp [heq0, this]
        | succ a' =>
          rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))]
          rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < p.length)) with ⟨h0, t0, heq0⟩
          have : h0 = x := by rw [heq0] at hp; exact Option.some.inj hp.1
          simp [heq0, this]
      · rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)),
            list_getLast?_drop (by omega)]; exact hp.2.1
      · by_cases h1 : m + 1 < a
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take, List.getElem_take]
          exact hp.2.2.1 m (by omega)
        · by_cases h2 : m + 1 = a
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
                List.getElem_take, List.getElem_drop]
            have hsub : m + 1 - a = 0 := by omega
            simp only [htk, hsub, Nat.add_zero, ← hpab]
            simpa [h2] using hp.2.2.1 m (by omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
                List.getElem_drop, List.getElem_drop]
            have ha1 : b + (m + 1 - a) = b + (m - a) + 1 := by omega
            simpa [htk, ha1] using hp.2.2.1 (b + (m - a)) (by omega)
      · rcases List.mem_append.mp hz with h1 | h2
        · exact hp.2.2.2 z (List.mem_of_mem_take h1)
        · exact hp.2.2.2 z (List.mem_of_mem_drop h2)
    exact Nat.find_min hex (by omega : q.length < Nat.find hex) ⟨q, rfl, hq_path⟩
  rcases lt_trichotomy i j with h | h | h
  · exact absurd heq (hne i j hi hj h)
  · exact h
  · exact absurd heq.symm (hne j i hj hi h)

/-- In an acyclic graph (no simple cycle of length ≥ 3), `Nodup` paths between `x` and `y` are unique. -/
private lemma nodup_path_unique_of_acyclic {α : Type*} {T : SimpleGraph α}
    (hacyc : ∀ (k : ℕ) (f : Fin k → α), 3 ≤ k → Function.Injective f →
      ¬ ∀ a : Fin k, T.Adj (f a) (f ⟨(a.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    {A₁ A₂ : Finset α} {x y : α} {p q : List α}
    (hp : IsPathIn T A₁ p x y) (hpnd : p.Nodup)
    (hq : IsPathIn T A₂ q x y) (hqnd : q.Nodup) : p = q := by
  classical
  by_contra hne
  have hp_ne : p ≠ [] := fun h => by rw [h] at hp; simp at hp
  have hq_ne : q ≠ [] := fun h => by rw [h] at hq; simp at hq
  have hdiff : ∃ d : ℕ, d < p.length ∧ d < q.length ∧ p[d]? ≠ q[d]? := by
    by_contra hall; push_neg at hall
    have hlen : p.length = q.length := by
      by_contra hne_l
      rcases lt_or_gt_of_ne hne_l with hlt | hgt
      · have hpl : p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp_ne; omega) = y := by
          rw [← Option.some.inj (by rw [← List.getLast?_eq_some_getLast hp_ne]; exact hp.2.1), List.getLast_eq_getElem]
        have hql : q[q.length - 1]'(by have := List.length_pos_of_ne_nil hq_ne; omega) = y := by
          rw [← Option.some.inj (by rw [← List.getLast?_eq_some_getLast hq_ne]; exact hq.2.1), List.getLast_eq_getElem]
        have heq := hall (p.length - 1) (by have := List.length_pos_of_ne_nil hp_ne; omega) (by omega)
        simp only [List.getElem?_eq_getElem (by omega : p.length - 1 < p.length),
          List.getElem?_eq_getElem (by omega : p.length - 1 < q.length)] at heq
        have hqeq : q[p.length - 1]'(by omega) = q[q.length - 1]'(by have := List.length_pos_of_ne_nil hq_ne; omega) :=
          (Option.some.inj heq).symm.trans (hpl.trans hql.symm)
        have := (List.nodup_iff_injective_getElem.mp hqnd) (a₁ := ⟨p.length - 1, by omega⟩) (a₂ := ⟨q.length - 1, by omega⟩) hqeq
        have := congrArg Fin.val this; omega
      · have hpl : p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp_ne; omega) = y := by
          rw [← Option.some.inj (by rw [← List.getLast?_eq_some_getLast hp_ne]; exact hp.2.1), List.getLast_eq_getElem]
        have hql : q[q.length - 1]'(by have := List.length_pos_of_ne_nil hq_ne; omega) = y := by
          rw [← Option.some.inj (by rw [← List.getLast?_eq_some_getLast hq_ne]; exact hq.2.1), List.getLast_eq_getElem]
        have heq := hall (q.length - 1) (by omega) (by have := List.length_pos_of_ne_nil hq_ne; omega)
        simp only [List.getElem?_eq_getElem (by omega : q.length - 1 < p.length),
          List.getElem?_eq_getElem (by omega : q.length - 1 < q.length)] at heq
        have hpeq : p[q.length - 1]'(by omega) = p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp_ne; omega) :=
          (Option.some.inj heq).trans (hql.trans hpl.symm)
        have := (List.nodup_iff_injective_getElem.mp hpnd) (a₁ := ⟨q.length - 1, by omega⟩) (a₂ := ⟨p.length - 1, by omega⟩) hpeq
        have := congrArg Fin.val this; omega
    exact hne (List.ext_getElem hlen (fun m hm1 hm2 => Option.some.inj (by
      simpa [List.getElem?_eq_getElem hm1, List.getElem?_eq_getElem hm2] using hall m hm1 hm2)))
  let d := Nat.find hdiff
  rcases Nat.find_spec hdiff with ⟨hd_p, hd_q, hd_ne⟩
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0, ← List.head?_eq_getElem?, ← List.head?_eq_getElem?, hp.1, hq.1] at hd_ne; exact hd_ne rfl
  let a := d - 1
  have hap : p[a]'(by omega) = q[a]'(by omega) := by
    have hprev := Classical.byContradiction (fun h => Nat.find_min hdiff (by omega : a < d) ⟨by omega, by omega, by
      simpa [List.getElem?_eq_getElem (by omega : a < p.length), List.getElem?_eq_getElem (by omega : a < q.length)] using h⟩)
    exact hprev
  have hne_d : p[a + 1]'(by omega) ≠ q[a + 1]'(by omega) := by
    intro h; apply hd_ne
    have hda : d = a + 1 := by omega
    simp [hda, List.getElem?_eq_getElem (by omega : a + 1 < p.length),
          List.getElem?_eq_getElem (by omega : a + 1 < q.length), h]
  have hreconv : ∃ i : ℕ, ∃ hi : i < p.length, a < i ∧ ∃ j : ℕ, ∃ hj : j < q.length, a < j ∧ p[i] = q[j] := by
    have hpl : p[p.length - 1]'(by have := List.length_pos_of_ne_nil hp_ne; omega) = y := by
      rw [← Option.some.inj (by rw [← List.getLast?_eq_some_getLast hp_ne]; exact hp.2.1), List.getLast_eq_getElem]
    have hql : q[q.length - 1]'(by have := List.length_pos_of_ne_nil hq_ne; omega) = y := by
      rw [← Option.some.inj (by rw [← List.getLast?_eq_some_getLast hq_ne]; exact hq.2.1), List.getLast_eq_getElem]
    exact ⟨p.length - 1, by omega, by omega, q.length - 1, by omega, by omega, hpl.trans hql.symm⟩
  let i := Nat.find hreconv
  rcases Nat.find_spec hreconv with ⟨hi_p, hai, j, hj_q, haj, hpij⟩
  let L1 := i - a; let L2 := j - a; let k := L1 + L2
  have hk3 : 3 ≤ k := by
    by_contra hlt; have : i = a + 1 ∧ j = a + 1 := by omega
    rw [this.1, this.2] at hpij; exact hne_d hpij
  let f : Fin k → α := fun m =>
    if hm : m.1 < L1 then p[a + m.1]'(by omega) else q[a + (k - m.1)]'(by omega)
  refine hacyc k f hk3 (fun m₁ m₂ heq => ?_) (fun m => ?_)
  · apply Fin.ext; dsimp only [f] at heq; split_ifs at heq with h1 h2
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hpnd)
        (a₁ := ⟨a + m₁.1, by omega⟩) (a₂ := ⟨a + m₂.1, by omega⟩) heq); dsimp at this; omega
    · exfalso; by_cases hm1 : m₁.1 = 0
      · simp only [hm1, Nat.add_zero, hap] at heq
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hqnd)
          (a₁ := ⟨a, by omega⟩) (a₂ := ⟨a + (k - m₂.1), by omega⟩) heq); dsimp at this; omega
      · exact Nat.find_min hreconv (by omega : a + m₁.1 < i)
          ⟨by omega, by omega, a + (k - m₂.1), by omega, by omega, heq⟩
    · exfalso; by_cases hm2 : m₂.1 = 0
      · simp only [hm2, Nat.add_zero, hap] at heq
        have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hqnd)
          (a₁ := ⟨a + (k - m₁.1), by omega⟩) (a₂ := ⟨a, by omega⟩) heq); dsimp at this; omega
      · exact Nat.find_min hreconv (by omega : a + m₂.1 < i)
          ⟨by omega, by omega, a + (k - m₁.1), by omega, by omega, heq.symm⟩
    · have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hqnd)
        (a₁ := ⟨a + (k - m₁.1), by omega⟩) (a₂ := ⟨a + (k - m₂.1), by omega⟩) heq); dsimp at this; omega
  · dsimp only [f]
    by_cases h1 : m.1 + 1 < L1
    · rw [dif_pos (by omega), dif_pos (by rw [Nat.mod_eq_of_lt (by omega)]; exact h1)]
      simpa [Nat.mod_eq_of_lt (by omega : m.1 + 1 < k), Nat.add_assoc] using hp.2.2.1 (a + m.1) (by omega)
    · by_cases h2 : m.1 + 1 = L1
      · rw [dif_pos (by omega), dif_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
        have hidx1 : a + (k - (m.1 + 1) % k) = j := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hidx2 : a + m.1 + 1 = i := by omega
        simp only [hidx1, ← hpij, ← hidx2]; exact hp.2.2.1 (a + m.1) (by omega)
      · by_cases h3 : m.1 + 1 = k
        · rw [dif_neg (by omega), dif_pos (by rw [h3, Nat.mod_self]; omega)]
          simp only [h3, Nat.mod_self, Nat.add_zero, hap, show k - m.1 = 1 by omega]
          exact T.symm (hq.2.2.1 a (by omega))
        · rw [dif_neg (by omega), dif_neg (by rw [Nat.mod_eq_of_lt (by omega)]; omega)]
          have hmod : (m.1 + 1) % k = m.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep : a + (k - (m.1 + 1)) + 1 = a + (k - m.1) := by omega
          simp only [hmod, ← hstep]; exact T.symm (hq.2.2.1 (a + (k - (m.1 + 1))) (by omega))

theorem hasRIP_of_isJoinTree_rooted (C : I → Finset V) (T : SimpleGraph I)
    (hjt : IsJoinTree C T) (r : I) :
    ∃ (n : ℕ) (hn : 0 < n) (e : Fin n ≃ I) (par : Fin n → Fin n),
      e ⟨0, hn⟩ = r ∧
      (∀ k : Fin n, 0 < k.1 → (par k).1 < k.1) ∧
      (∀ (k j : Fin n), j.1 < k.1 → C (e k) ∩ C (e j) ⊆ C (e (par k))) := by
  classical
  rcases hjt with ⟨hconn, hacyc, hjt_conn⟩
  have isPathIn_take : ∀ {p : List I} {x y : I}, IsPathIn T Finset.univ p x y →
      ∀ {a : ℕ} (ha : a < p.length), IsPathIn T Finset.univ (p.take (a + 1)) x (p[a]'ha) := by
    intro p x y hp a ha
    have hlen : (p.take (a + 1)).length = a + 1 := by simp [List.length_take]; omega
    refine ⟨?_, ?_, fun m hm => ?_, fun z _ => Finset.mem_univ z⟩
    · rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < p.length)) with ⟨h, t, heq⟩
      have hh : h = x := by rw [heq] at hp; exact Option.some.inj hp.1
      simp [heq, hh]
    · rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega)), List.getLast_eq_getElem]
      congr 1; simp only [hlen, Nat.add_sub_cancel]; exact List.getElem_take
    · rw [List.getElem_take, List.getElem_take]; exact hp.2.2.1 m (by omega)
  have isPathIn_drop : ∀ {p : List I} {x y : I}, IsPathIn T Finset.univ p x y →
      ∀ {a : ℕ} (ha : a < p.length), IsPathIn T Finset.univ (p.drop a) (p[a]'ha) y := by
    intro p x y hp a ha
    have hd_ne : p.drop a ≠ [] := List.ne_nil_of_length_pos (by simp [List.length_drop]; omega)
    refine ⟨?_, ?_, fun m hm => ?_, fun z _ => Finset.mem_univ z⟩
    · rcases List.exists_cons_of_ne_nil hd_ne with ⟨dh, dt, hdb⟩
      have hdh : dh = p[a]'ha := by
        have := congrArg (fun l => l[0]?) hdb
        simp [List.getElem?_drop, List.getElem?_eq_getElem ha] at this
        exact this.symm
      rw [hdb, List.head?_cons, hdh]
    · rw [list_getLast?_drop ha]; exact hp.2.1
    · rw [List.getElem_drop, List.getElem_drop]
      have hlen : (p.drop a).length = p.length - a := List.length_drop
      simpa [Nat.add_assoc] using hp.2.2.1 (a + m) (by omega)
  have hex_p : ∀ i : I, ∃ p : List I, IsPathIn T Finset.univ p r i ∧ p.Nodup :=
    fun i => exists_nodup_path_of_reachable (hconn r i)
  let path (i : I) : List I := (hex_p i).choose
  have hpath (i : I) : IsPathIn T Finset.univ (path i) r i ∧ (path i).Nodup := (hex_p i).choose_spec
  let depth (i : I) : ℕ := (path i).length
  have hpath_r : path r = [r] :=
    nodup_path_unique_of_acyclic hacyc (hpath r).1 (hpath r).2
      (isPathIn_single (Finset.mem_univ r)) (List.nodup_singleton r)
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  let e0 : Fin n
  