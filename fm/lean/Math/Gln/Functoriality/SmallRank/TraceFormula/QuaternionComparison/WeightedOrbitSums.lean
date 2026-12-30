import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Gln.Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.DefiniteGroupStatements
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
def weightedOrbitSum₃ (T X : Type) [Group T] [MulAction T X] (Φ : X → ℂ) : ℂ :=
  ∑ᶠ ω : orbitRel.Quotient T X, Φ ω.out / (Nat.card (stabilizer T ω.out) : ℂ)
section
variable {Γ : Type} [Group Γ]
def IsComplexHeckeFunction (K : Subgroup Γ) (φ : Γ → ℂ) : Prop := (∀ a ∈ K, ∀ g, φ (a * g) = φ g ∧ φ (g * a) = φ g) ∧
  {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite
def complexHeckeOperator {V : Type} [AddCommGroup V] [Module ℂ V] (K : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) (φ : Γ → ℂ) :
    Module.End ℂ V := ∑ᶠ δ : Γ ⧸ K, φ δ.out • ρ δ.out
def orb (T K : Subgroup Γ) (F : Γ → ℂ) (γ : Γ) : ℂ := weightedOrbitSum₃ T (Γ ⧸ K) fun x => F (x.out⁻¹ * γ * x.out)
structure Reps (Δ K : Subgroup Γ) (E U : Set Γ) {A : Type} (j : A → Γ × Γ) : Prop where
  mem : ∀ α, (j α).1 * (j α).2 * (j α).1⁻¹ ∈ E ∧ (j α).2 ∈ U
  surj : ∀ x g, x * g * x⁻¹ ∈ E → g ∈ U →
    ∃ α, ∃ γ ∈ Δ, ∃ c ∈ K, x = γ * (j α).1 * c ∧ g = c⁻¹ * (j α).2 * c
  uniq : ∀ α α', ∀ γ ∈ Δ, ∀ c ∈ K, (j α').1 = γ * (j α).1 * c → (j α').2 = c⁻¹ * (j α).2 * c → α = α'
structure Fin2 (Δ K : Subgroup Γ) : Prop where
  f1 : ∃ X : Finset Γ, ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b
  f2 : ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite
end
structure Mat {H A A' : Type} [Group H] [Group A] [Group A'] (Δ : Subgroup (H × A)) (Δ' : Subgroup (H × A'))
    (E : Set (H × A)) (R : H × A → H × A' → Prop) (z : H × A) (z' : H × A') : Prop where
  sub : E ⊆ Δ
  cj : ∀ γ ∈ E, ∀ g ∈ Δ, g * γ * g⁻¹ ∈ E
  mem : ∀ γ γ', R γ γ' → γ ∈ E ∧ γ' ∈ Δ'
  ex : ∀ γ ∈ E, ∃ γ', R γ γ'
  cj' : ∀ γ γ', R γ γ' → ∀ g ∈ Δ', R γ (g * γ' * g⁻¹)
  iff : ∀ γ γ' γ₂ γ₂', R γ γ' → R γ₂ γ₂' →
    ((∃ g ∈ Δ, γ₂ = g * γ * g⁻¹) ↔ ∃ g ∈ Δ', γ₂' = g * γ' * g⁻¹)
  zm : z ∈ Δ ∧ z ∈ Subgroup.center (H × A)
  zm' : z' ∈ Δ' ∧ z' ∈ Subgroup.center (H × A') ∧ z'.1 = z.1
  tor : ∀ γ γ', R γ γ' → ∃ (η : H) (j : ↥(Δ ⊓ Subgroup.centralizer {γ}) ≃* ↥(Δ' ⊓ Subgroup.centralizer {γ'})),
    γ.1 = η * γ'.1 * η⁻¹ ∧ (∀ t, t.1.1 = η * (j t).1.1 * η⁻¹) ∧ ∀ t, t.1 = z → (j t).1 = z'
def Cmp : Prop := ∀ (H A A' : Type) [Group H] [Group A] [Group A'] (Δ : Subgroup (H × A)) (Δ' : Subgroup (H × A'))
  (E : Set (H × A)) (R : H × A → H × A' → Prop) (z : H × A) (z' : H × A') (KH : Subgroup H) (KA : Subgroup A)
  (KA' : Subgroup A') (F : H → ℂ) (f : A → ℂ) (f' : A' → ℂ) (U : Set A) (Ω : Set A') (κ : ℂ),
  Mat Δ Δ' E R z z' → z.1 ∈ KH → IsComplexHeckeFunction KH F → IsComplexHeckeFunction KA f → IsComplexHeckeFunction KA' f' → Fin2 Δ' (KH.prod KA') →
  Finite (A ⧸ (Subgroup.zpowers z.2 ⊔ KA)) → KA.Normal → (∀ n : ℤ, z.2 ^ n ∈ KA → n = 0) →
  (∀ n : ℤ, z'.2 ^ n ∈ KA' → n = 0) →
  (∀ γ ∈ E, ∀ x, ∀ t ∈ Δ, t * γ = γ * t → x⁻¹ * t * x ∈ KH.prod KA → t = 1) →
  (∀ a, f a ≠ 0 → a ∈ U) → (∀ a ∈ U, ∀ b ∈ KA, a * b ∈ U) → IsComplexHeckeFunction KA' (Ω.indicator 1) →
  (∀ γ γ', R γ γ' → (∃ y, y⁻¹ * γ.2 * y ∈ U) → ∃ y, y⁻¹ * γ'.2 * y ∈ Ω) →
  (∀ γ γ', R γ γ' → orb (Subgroup.zpowers z.2) KA f γ.2 = κ * orb (Subgroup.zpowers z'.2) KA' f' γ'.2) →
  (∀ γ' ∈ Δ', (¬ ∃ γ, R γ γ') → ∀ x : H, F (x⁻¹ * γ'.1 * x) ≠ 0 → ∀ S : Subgroup A',
    (∀ a ∈ S, a * γ'.2 = γ'.2 * a) → (∀ y : A' ⧸ KA', Finite (stabilizer S y)) →
    {ω : orbitRel.Quotient S (A' ⧸ KA') | f' (ω.out.out⁻¹ * γ'.2 * ω.out.out) ≠ 0}.Finite →
    orb S KA' f' γ'.2 = 0) →
  ∀ (I : Type) (j : I → (H × A) × (H × A)), Reps Δ (KH.prod KA) E {g | F g.1 ≠ 0 ∧ g.2 ∈ U} j →
    Finite I ∧ ∑ᶠ α, F (j α).2.1 * f (j α).2.2 =
      κ * UnitarySimilitudeShimura.trOn (UnitarySimilitudeShimura.DoubleCosetFunctions (KH.prod KA') Δ') (complexHeckeOperator (KH.prod KA') (UnitarySimilitudeShimura.rt _) fun g => F g.1 * f' g.2)
def OwF : Prop := (∀ (T X Y : Type) [Group T] [MulAction T X] [MulAction T Y] (π : X → Y) (Φ : X → ℂ),
    (∀ (t : T) x, π (t • x) = t • π x) → (∀ (t : T) x, Φ (t • x) = Φ x) →
    {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}.Finite →
    weightedOrbitSum₃ T X Φ = ∑ᶠ ω : orbitRel.Quotient T Y,
      weightedOrbitSum₃ (stabilizer T ω.out) X fun x => if π x = ω.out then Φ x else 0) ∧
  (∀ (T X : Type) [Group T] [MulAction T X] (Z : Subgroup T) (Φ : X → ℂ), Z.FiniteIndex →
    (∀ (t : T) x, Φ (t • x) = Φ x) → {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}.Finite →
    (∀ x : X, Finite (stabilizer T x)) →
    {ω : orbitRel.Quotient Z X | Φ ω.out ≠ 0}.Finite ∧ weightedOrbitSum₃ Z X Φ = (Z.index : ℂ) * weightedOrbitSum₃ T X Φ) ∧
  ∀ (T T' X X' : Type) [Group T] [Group T'] [MulAction T X] [MulAction T' X'] (j : T →* T') (e : X ≃ X')
    (Φ : X' → ℂ), Function.Surjective j → Finite j.ker → (∀ (t : T) x, e (t • x) = j t • e x) →
    (∀ (t : T') x, Φ (t • x) = Φ x) → weightedOrbitSum₃ T' X' Φ = (Nat.card j.ker : ℂ) * weightedOrbitSum₃ T X (Φ ∘ e)
def TrW : Prop := ∀ (Γ : Type) [Group Γ] (Δ K : Subgroup Γ) (F : Γ → ℂ), IsComplexHeckeFunction K F → Fin2 Δ K →
  {c : ConjClasses Δ | ∃ x : Γ, F (x⁻¹ * (c.out : Δ) * x) ≠ 0}.Finite ∧
  (∀ γ ∈ Δ, {ω : orbitRel.Quotient ↥(Δ ⊓ Subgroup.centralizer {γ}) (Γ ⧸ K) |
    F (ω.out.out⁻¹ * γ * ω.out.out) ≠ 0}.Finite) ∧
  UnitarySimilitudeShimura.trOn (UnitarySimilitudeShimura.DoubleCosetFunctions K Δ) (complexHeckeOperator K (UnitarySimilitudeShimura.rt Γ) F) =
    ∑ᶠ c : ConjClasses Δ, orb (Δ ⊓ Subgroup.centralizer {((c.out : Δ) : Γ)}) K F (c.out : Δ)
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.WeightedOrbitSums
def wt (T : Type) {X : Type} [Group T] [MulAction T X] (Φ : X → ℂ) (x : X) : ℂ :=
  Φ x / (Nat.card (stabilizer T x) : ℂ)
def om (T : Type) {X : Type} [Group T] [MulAction T X] (x : X) : orbitRel.Quotient T X :=
  Quotient.mk (orbitRel T X) x

theorem finsum_mem_eq_finsum_of_eq_zero {α : Type} (s : Set α) (g : α → ℂ) (h : ∀ a ∉ s, g a = 0) :
    ∑ᶠ a ∈ s, g a = ∑ᶠ a, g a := by
  rw [finsum_mem_def, Set.indicator_eq_self.2]
  intro a ha
  by_contra h'
  exact ha (h a h')

section
variable {T X : Type} [Group T] [MulAction T X]

theorem orbit_mk_eq_iff_exists_smul {x y : X} : om T x = om T y ↔ ∃ t : T, t • y = x := by
  unfold om
  rw [Quotient.eq]
  exact Iff.rfl

theorem orbit_mk_smul (t : T) (x : X) : om T (t • x) = om T x := orbit_mk_eq_iff_exists_smul.2 ⟨t, rfl⟩

theorem orbit_mk_out (ω : orbitRel.Quotient T X) : om T ω.out = ω := Quotient.out_eq ω

theorem wt_smul {Φ : X → ℂ} (h : ∀ (t : T) x, Φ (t • x) = Φ x) (t : T) (x : X) :
    wt T Φ (t • x) = wt T Φ x := by
  unfold wt
  rw [h, Nat.card_congr (stabilizerEquivStabilizer (rfl : t • x = t • x)).toEquiv]

theorem val_out {Φ : X → ℂ} (h : ∀ (t : T) x, Φ (t • x) = Φ x) (x : X) : Φ (om T x).out = Φ x := by
  obtain ⟨t, e⟩ := orbit_mk_eq_iff_exists_smul.1 (orbit_mk_out (om T x))
  rw [← e, h]

theorem wt_out {Φ : X → ℂ} (h : ∀ (t : T) x, Φ (t • x) = Φ x) (x : X) :
    wt T Φ (om T x).out = wt T Φ x := by
  obtain ⟨t, e⟩ := orbit_mk_eq_iff_exists_smul.1 (orbit_mk_out (om T x))
  rw [← e, wt_smul h]

theorem ow_eq_finsum_mem_support (Φ : X → ℂ) : weightedOrbitSum₃ T X Φ = ∑ᶠ ω ∈ {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}, wt T Φ ω.out := by
  rw [finsum_mem_eq_finsum_of_eq_zero _ _ fun a ha => ?_]
  · rfl
  · have : Φ a.out = 0 := by simpa using ha
    simp [wt, this]

theorem card_stab_sub (S : Subgroup T) (x : X) (h : stabilizer T x ≤ S) :
    Nat.card (stabilizer S x) = Nat.card (stabilizer T x) :=
  Nat.card_congr ⟨fun a => ⟨a.1.1, a.2⟩, fun b => ⟨⟨b.1, h b.2⟩, b.2⟩, fun _ => rfl, fun _ => rfl⟩
end

section
variable {T T' X X' : Type} [Group T] [Group T'] [MulAction T X] [MulAction T' X']

theorem ow_eq_finsum_image {Φ : X → ℂ} {Φ' : X' → ℂ} (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x)
    (hΦ' : ∀ (t : T') x, Φ' (t • x) = Φ' x) (ι : X → X')
    (cmp : ∀ x, Φ x ≠ 0 → ∀ t : T, om T' (ι (t • x)) = om T' (ι x))
    (val : ∀ x, Φ x ≠ 0 → wt T' Φ' (ι x) = wt T Φ x)
    (inj : ∀ x y, Φ x ≠ 0 → Φ y ≠ 0 → om T' (ι x) = om T' (ι y) → om T x = om T y) :
    weightedOrbitSum₃ T X Φ = ∑ᶠ ω' ∈ {ω' | ∃ x, Φ x ≠ 0 ∧ om T' (ι x) = ω'}, wt T' Φ' ω'.out := by
  rw [ow_eq_finsum_mem_support]
  refine finsum_mem_eq_of_bijOn (fun ω => om T' (ι ω.out)) ⟨fun ω hω => ⟨_, hω, rfl⟩, ?_, ?_⟩ ?_
  · intro ω hω ω' hω' e
    have := inj _ _ hω hω' e
    rwa [orbit_mk_out, orbit_mk_out] at this
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, e⟩ := orbit_mk_eq_iff_exists_smul.1 (orbit_mk_out (om T x))
    refine ⟨om T x, by simpa [val_out hΦ] using hx, ?_⟩
    change om T' (ι (om T x).out) = _
    rw [← e, cmp x hx]
  · intro ω hω
    rw [wt_out hΦ', val _ hω]

theorem ow_eq_ow_of_orbit_bijection {Φ : X → ℂ} {Φ' : X' → ℂ} (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x)
    (hΦ' : ∀ (t : T') x, Φ' (t • x) = Φ' x) (ι : X → X')
    (cmp : ∀ x, Φ x ≠ 0 → ∀ t : T, om T' (ι (t • x)) = om T' (ι x))
    (val : ∀ x, Φ x ≠ 0 → wt T' Φ' (ι x) = wt T Φ x)
    (inj : ∀ x y, Φ x ≠ 0 → Φ y ≠ 0 → om T' (ι x) = om T' (ι y) → om T x = om T y)
    (srj : ∀ x', Φ' x' ≠ 0 → ∃ x, Φ x ≠ 0 ∧ om T' (ι x) = om T' x') :
    weightedOrbitSum₃ T X Φ = weightedOrbitSum₃ T' X' Φ' := by
  rw [ow_eq_finsum_image hΦ hΦ' ι cmp val inj, finsum_mem_eq_finsum_of_eq_zero _ _ fun ω hω => ?_]
  · rfl
  · by_contra h
    have h' : Φ' ω.out ≠ 0 := fun e => h (by simp [wt, e])
    obtain ⟨x, hx, e⟩ := srj _ h'
    exact hω ⟨x, hx, by rw [e, orbit_mk_out]⟩

theorem orbitSum_const_mul (c : ℂ) (Φ : X → ℂ) : weightedOrbitSum₃ T X (fun x => c * Φ x) = c * weightedOrbitSum₃ T X Φ := by
  unfold weightedOrbitSum₃
  simp_rw [← smul_eq_mul (a := c), smul_finsum]
  simp [smul_eq_mul, mul_div_assoc]
end

section
variable {T X : Type} [Group T] [MulAction T X]

theorem orbitSum_eq_sum_fibers {I : Type} {S Y : I → Type} [∀ i, Group (S i)] [∀ i, MulAction (S i) (Y i)]
    {Φ : X → ℂ} (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x)
    (hfin : {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}.Finite) (Ψ : ∀ i, Y i → ℂ)
    (ι : ∀ i, Y i → X)
    (cmp : ∀ i y, Ψ i y ≠ 0 → ∀ t : S i, om T (ι i (t • y)) = om T (ι i y))
    (val : ∀ i y, Ψ i y ≠ 0 → wt T Φ (ι i y) = wt (S i) (Ψ i) y)
    (hΨ : ∀ i (t : S i) y, Ψ i (t • y) = Ψ i y)
    (nz : ∀ i y, Ψ i y ≠ 0 → Φ (ι i y) ≠ 0)
    (inj : ∀ i y y', Ψ i y ≠ 0 → Ψ i y' ≠ 0 → om T (ι i y) = om T (ι i y') → om (S i) y = om (S i) y')
    (dis : ∀ i j y y', Ψ i y ≠ 0 → Ψ j y' ≠ 0 → om T (ι i y) = om T (ι j y') → i = j)
    (cov : ∀ x, Φ x ≠ 0 → ∃ i y, Ψ i y ≠ 0 ∧ om T (ι i y) = om T x) :
    weightedOrbitSum₃ T X Φ = ∑ᶠ i, weightedOrbitSum₃ (S i) (Y i) (Ψ i) := by
  set t : I → Set (orbitRel.Quotient T X) := fun i => {ω | ∃ y, Ψ i y ≠ 0 ∧ om T (ι i y) = ω} with ht
  set s := {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0} with hs
  have hts : ∀ i, t i ⊆ s := by
    rintro i _ ⟨y, hy, rfl⟩
    change Φ _ ≠ 0
    rw [val_out hΦ]; exact nz i y hy
  have hcv : ∀ ω ∈ s, ∃ i, ω ∈ t i := fun ω hω => by
    obtain ⟨i, y, hy, e⟩ := cov _ hω
    exact ⟨i, y, hy, by rw [e, orbit_mk_out]⟩
  have huq : ∀ i j ω, ω ∈ t i → ω ∈ t j → i = j := by
    rintro i j _ ⟨y, hy, rfl⟩ ⟨y', hy', e⟩
    exact dis _ _ _ _ hy hy' e.symm
  have hp : ∀ ω : s, ∃ i, ω.1 ∈ t i := fun ω => hcv _ ω.2
  choose p hp using hp
  have hI : {i | (t i).Nonempty}.Finite := by
    have := hfin.to_subtype
    refine (Set.finite_range p).subset ?_
    rintro i ⟨ω, hω⟩
    exact ⟨⟨ω, hts i hω⟩, huq _ _ _ (hp _) hω⟩
  have hU : s = ⋃ i ∈ {i | (t i).Nonempty}, t i := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨i, hi⟩ := hcv ω h
      exact ⟨i, ⟨ω, hi⟩, hi⟩
    · rintro ⟨i, -, hi⟩
      exact hts i hi
  have e1 : ∀ i, weightedOrbitSum₃ (S i) (Y i) (Ψ i) = ∑ᶠ ω ∈ t i, wt T Φ ω.out := fun i =>
    ow_eq_finsum_image (hΨ i) hΦ (ι i) (cmp i) (val i) (inj i)
  rw [ow_eq_finsum_mem_support]
  change ∑ᶠ ω ∈ s, _ = _
  rw [hU, finsum_mem_biUnion (fun i _ j _ hij => Set.disjoint_left.2
    fun ω h1 h2 => hij (huq _ _ _ h1 h2)) hI fun i _ => hfin.subset (hts i)]
  simp_rw [e1]
  refine finsum_mem_eq_finsum_of_eq_zero _ _ fun i hi => ?_
  have : t i = ∅ := Set.not_nonempty_iff_eq_empty.1 hi
  rw [this, finsum_mem_empty]

theorem ow_eq_finsum_stabilizer {Y : Type} [MulAction T Y] (π : X → Y) (Φ : X → ℂ)
    (hπ : ∀ (t : T) x, π (t • x) = t • π x) (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x)
    (hfin : {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}.Finite) {I : Type} (r : I → Y)
    (cov : ∀ y, ∃ i, om T (r i) = om T y) (uq : ∀ i j, om T (r i) = om T (r j) → i = j) :
    weightedOrbitSum₃ T X Φ = ∑ᶠ i, weightedOrbitSum₃ (stabilizer T (r i)) X fun x => if π x = r i then Φ x else 0 := by
  have hne : ∀ {i x}, (if π x = r i then Φ x else 0) ≠ 0 → π x = r i ∧ Φ x ≠ 0 := by
    intro i x h
    by_cases e : π x = r i
    · exact ⟨e, by simpa [e] using h⟩
    · simp [e] at h
  refine orbitSum_eq_sum_fibers (S := fun i => stabilizer T (r i)) (Y := fun _ => X) hΦ hfin
    (fun i x => if π x = r i then Φ x else 0) (fun _ => id) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i y _ t
    exact orbit_mk_smul (t : T) y
  · intro i y h
    obtain ⟨e, -⟩ := hne h
    have hle : stabilizer T y ≤ stabilizer T (r i) := fun t ht => by
      have : t • π y = π y := by rw [← hπ, mem_stabilizer_iff.1 ht]
      rw [e] at this; exact this
    simp only [wt, id, e, if_true, card_stab_sub _ y hle]
  · intro i t y
    have ht : (t : T) • r i = r i := t.2
    have : π ((t : T) • y) = r i ↔ π y = r i := by
      rw [hπ]
      constructor
      · intro h
        exact smul_left_cancel (t : T) (h.trans ht.symm)
      · intro h; rw [h, ht]
    change (if π ((t : T) • y) = r i then Φ ((t : T) • y) else 0) = _
    simp only [this, hΦ]
  · intro i y h
    exact (hne h).2
  · intro i y y' h h' e
    obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 e
    have ht' : t ∈ stabilizer T (r i) := by
      change t • r i = r i
      calc t • r i = t • π y' := by rw [(hne h').1]
        _ = π y := by rw [← hπ]; exact congrArg π ht
        _ = r i := (hne h).1
    exact orbit_mk_eq_iff_exists_smul.2 ⟨⟨t, ht'⟩, ht⟩
  · intro i j y y' h h' e
    obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 e
    refine uq _ _ (orbit_mk_eq_iff_exists_smul.2 ⟨t, ?_⟩)
    calc t • r j = t • π y' := by rw [(hne h').1]
      _ = π y := by rw [← hπ]; exact congrArg π ht
      _ = r i := (hne h).1
  · intro x hx
    obtain ⟨i, e⟩ := cov (π x)
    obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 e
    refine ⟨i, t • x, ?_, orbit_mk_smul t x⟩
    simp [hπ, ht, hΦ, hx]
end
end HilbertGaloisRepresentation.WeightedOrbitSums
end
end
section
open scoped Classical
open MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.WeightedOrbitSums

theorem cnt (S Y : Type) [Group S] [MulAction S Y] [Finite S] [Finite Y] :
    ∑ᶠ ω : orbitRel.Quotient S Y, (1 : ℂ) / (Nat.card (stabilizer S ω.out) : ℂ) =
      (Nat.card Y : ℂ) / (Nat.card S : ℂ) := by
  have := Fintype.ofFinite (orbitRel.Quotient S Y)
  rw [finsum_eq_sum_of_fintype]
  have hS : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : ∀ y : Y, Nat.card (orbit S y) * Nat.card (stabilizer S y) = Nat.card S := fun y => by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer S y)]
    exact Subgroup.index_mul_card _
  have h1 : Nat.card Y = ∑ ω : orbitRel.Quotient S Y, Nat.card (orbit S ω.out) := by
    rw [Nat.card_congr (selfEquivSigmaOrbits S Y), Nat.card_sigma]
  rw [eq_div_iff hS, Finset.sum_mul, h1, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e := h2 ω.out
  have h0 : (Nat.card (stabilizer S ω.out) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [← e, Nat.cast_mul]
  field_simp

theorem ow_const_eq_mul_card_div (S Y : Type) [Group S] [MulAction S Y] [Finite S] [Finite Y] (c : ℂ) :
    weightedOrbitSum₃ S Y (fun _ => c) = c * ((Nat.card Y : ℂ) / (Nat.card S : ℂ)) := by
  rw [← cnt, ← smul_eq_mul, smul_finsum]
  simp only [weightedOrbitSum₃, smul_eq_mul, mul_one_div]

theorem ow_const_eq_ow_prod_of_fixed {S X A : Type} [Group S] [MulAction S X] [MulAction S A] (x : X)
    (hx : ∀ s : S, s • x = x) (c : ℂ) (Ψ : X × A → ℂ) (hΨ : ∀ p, Ψ p = if p.1 = x then c else 0) :
    weightedOrbitSum₃ S A (fun _ => c) = weightedOrbitSum₃ S (X × A) Ψ := by
  have hst : ∀ q : A, stabilizer S ((x, q) : X × A) = stabilizer S q := fun q => by
    ext s; simp [mem_stabilizer_iff, Prod.ext_iff, hx]
  refine ow_eq_ow_of_orbit_bijection (fun _ _ => rfl) ?_ (fun q => (x, q)) ?_ ?_ ?_ ?_
  · intro s p
    rw [hΨ, hΨ]
    have : s • p.1 = x ↔ p.1 = x := by
      constructor
      · intro h; exact smul_left_cancel s (h.trans (hx s).symm)
      · intro h; rw [h, hx]
    simp [this]
  · intro q _ s
    exact orbit_mk_eq_iff_exists_smul.2 ⟨s, by simp [hx]⟩
  · intro q _
    simp [wt, hΨ, hst]
  · intro q q' _ _ e
    obtain ⟨s, hs⟩ := orbit_mk_eq_iff_exists_smul.1 e
    exact orbit_mk_eq_iff_exists_smul.2 ⟨s, congrArg Prod.snd hs⟩
  · rintro ⟨y, q⟩ h
    have : y = x := by
      by_contra h'
      exact h (by rw [hΨ]; simp [h'])
    exact ⟨q, by rw [this] at h; simpa [hΨ] using h, by rw [this]⟩

section
variable {T X : Type} [Group T] [MulAction T X] (Z : Subgroup T)

theorem one_smul_q (z : T) (hz : z ∈ Z) : z • ((1 : T) : T ⧸ Z) = ((1 : T) : T ⧸ Z) := by
  change ((z * 1 : T) : T ⧸ Z) = _
  exact QuotientGroup.eq.2 (by simpa using inv_mem hz)

theorem mem_of_q {z : T} (h : z • ((1 : T) : T ⧸ Z) = ((1 : T) : T ⧸ Z)) : z ∈ Z := by
  change ((z * 1 : T) : T ⧸ Z) = _ at h
  simpa using QuotientGroup.eq.1 h

theorem orbit_mk_prod_eq_out_inv_smul (x : X) (q : T ⧸ Z) :
    om T ((x, q) : X × T ⧸ Z) = om T ((q.out⁻¹ • x, ((1 : T) : T ⧸ Z)) : X × T ⧸ Z) := by
  refine orbit_mk_eq_iff_exists_smul.2 ⟨q.out, ?_⟩
  refine Prod.ext (by simp) ?_
  change ((q.out * 1 : T) : T ⧸ Z) = q
  rw [mul_one, QuotientGroup.out_eq']

theorem ow_subgroup_eq_ow_prod_quotient {Φ : X → ℂ} (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x) :
    weightedOrbitSum₃ Z X Φ = weightedOrbitSum₃ T (X × T ⧸ Z) fun p => Φ p.1 := by
  refine ow_eq_ow_of_orbit_bijection (fun z x => hΦ z x) (fun t p => hΦ t p.1) (fun x => (x, ((1 : T) : T ⧸ Z))) ?_ ?_ ?_ ?_
  · intro x _ z
    exact orbit_mk_eq_iff_exists_smul.2 ⟨z, Prod.ext rfl (one_smul_q Z _ z.2)⟩
  · intro x _
    have : Nat.card (stabilizer T ((x, ((1 : T) : T ⧸ Z)) : X × T ⧸ Z)) = Nat.card (stabilizer Z x) :=
      Nat.card_congr
        ⟨fun a => ⟨⟨a.1, mem_of_q Z (congrArg Prod.snd a.2)⟩, congrArg Prod.fst a.2⟩,
          fun b => ⟨b.1.1, Prod.ext b.2 (one_smul_q Z _ b.1.2)⟩, fun _ => rfl, fun _ => rfl⟩
    simp only [wt, this]
  · intro x y _ _ e
    obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 e
    exact orbit_mk_eq_iff_exists_smul.2 ⟨⟨t, mem_of_q Z (congrArg Prod.snd ht)⟩, congrArg Prod.fst ht⟩
  · rintro ⟨x, q⟩ h
    exact ⟨q.out⁻¹ • x, by rw [hΦ]; exact h, (orbit_mk_prod_eq_out_inv_smul Z x q).symm⟩

theorem fin_Z {Φ : X → ℂ} [Z.FiniteIndex] (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x)
    (hfin : {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}.Finite) :
    {ω : orbitRel.Quotient Z X | Φ ω.out ≠ 0}.Finite := by
  refine Set.Finite.of_finite_fibers (fun ω => om T ω.out) (hfin.subset ?_) ?_
  · rintro _ ⟨ω, hω, rfl⟩
    change Φ _ ≠ 0
    rw [val_out hΦ]; exact hω
  · rintro _ ⟨ω0, -, rfl⟩
    refine (Set.finite_range fun q : T ⧸ Z => om Z (q.out⁻¹ • ω0.out)).subset ?_
    rintro ω ⟨-, he⟩
    obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 he
    refine ⟨((t⁻¹ : T) : T ⧸ Z), ?_⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul Z t⁻¹
    change om Z _ = ω
    rw [ha, ← orbit_mk_out ω]
    refine orbit_mk_eq_iff_exists_smul.2 ⟨a⁻¹, ?_⟩
    change ((a : T)⁻¹) • ω.out = (t⁻¹ * a)⁻¹ • ω0.out
    rw [mul_inv_rev, inv_inv, mul_smul, ht]

theorem ow_subgroup_eq_index_mul {Φ : X → ℂ} [Z.FiniteIndex] (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x)
    (hfin : {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}.Finite)
    (hst : ∀ x : X, Finite (stabilizer T x)) : weightedOrbitSum₃ Z X Φ = (Z.index : ℂ) * weightedOrbitSum₃ T X Φ := by
  have h1 : {ω : orbitRel.Quotient T (X × T ⧸ Z) | Φ ω.out.1 ≠ 0}.Finite := by
    refine ((fin_Z Z hΦ hfin).image fun ω => om T ((ω.out, ((1 : T) : T ⧸ Z)) : X × T ⧸ Z)).subset ?_
    intro ω hω
    have e1 := orbit_mk_prod_eq_out_inv_smul Z ω.out.1 ω.out.2
    have hy : Φ (ω.out.2.out⁻¹ • ω.out.1) ≠ 0 := by rw [hΦ]; exact hω
    obtain ⟨z, hz⟩ := orbit_mk_eq_iff_exists_smul.1 (orbit_mk_out (om Z (ω.out.2.out⁻¹ • ω.out.1)))
    refine ⟨om Z (ω.out.2.out⁻¹ • ω.out.1), ?_, ?_⟩
    · change Φ _ ≠ 0
      rw [val_out (T := Z) (fun z x => hΦ z x)]; exact hy
    · change om T (((om Z _).out, _) : X × T ⧸ Z) = ω
      rw [← hz]
      exact (show om T ((z • (ω.out.2.out⁻¹ • ω.out.1), ((1 : T) : T ⧸ Z)) : X × T ⧸ Z) = _ from
        orbit_mk_eq_iff_exists_smul.2 ⟨(z : T), Prod.ext rfl (one_smul_q Z _ z.2)⟩).trans (e1.symm.trans (orbit_mk_out ω))
  rw [ow_subgroup_eq_ow_prod_quotient Z hΦ, ow_eq_finsum_stabilizer Prod.fst (fun p : X × T ⧸ Z => Φ p.1) (fun _ _ => rfl) (fun t p => hΦ t p.1) h1
    (fun ω : orbitRel.Quotient T X => ω.out) (fun y => ⟨om T y, by rw [orbit_mk_out]⟩)
    (fun i j e => by rwa [orbit_mk_out, orbit_mk_out] at e), ← orbitSum_const_mul]
  refine finsum_congr fun ω => ?_
  have := hst ω.out
  have e := ow_const_eq_ow_prod_of_fixed (S := stabilizer T ω.out) (A := T ⧸ Z) ω.out (fun s => s.2) (Φ ω.out)
    (fun p => if p.1 = ω.out then Φ p.1 else 0) (fun p => by split_ifs with h <;> simp [h])
  refine e.symm.trans ?_
  rw [ow_const_eq_mul_card_div]
  change _ = (Z.index : ℂ) * Φ ω.out / _
  simp only [Subgroup.index]
  ring
end

theorem ow_eq_card_ker_mul {T T' X X' : Type} [Group T] [Group T'] [MulAction T X] [MulAction T' X'] (j : T →* T')
    (e : X ≃ X') (Φ : X' → ℂ) (hj : Function.Surjective j) (hk : Finite j.ker)
    (he : ∀ (t : T) x, e (t • x) = j t • e x) (hΦ : ∀ (t : T') x, Φ (t • x) = Φ x) :
    weightedOrbitSum₃ T' X' Φ = (Nat.card j.ker : ℂ) * weightedOrbitSum₃ T X (Φ ∘ e) := by
  have hc : (Nat.card j.ker : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have card : ∀ x, Nat.card (stabilizer T x) = Nat.card j.ker * Nat.card (stabilizer T' (e x)) := by
    intro x
    have hm : ∀ t, t ∈ stabilizer T x ↔ j t ∈ stabilizer T' (e x) := fun t => by
      simp [mem_stabilizer_iff, ← he]
    choose σ hσ using hj
    rw [← Nat.card_prod]
    refine Nat.card_congr ⟨fun s => (⟨s.1 * (σ (j s.1))⁻¹, by simp [MonoidHom.mem_ker, hσ]⟩,
      ⟨j s.1, (hm _).1 s.2⟩), fun p => ⟨p.1.1 * σ p.2.1, (hm _).2 ?_⟩, ?_, ?_⟩
    · rw [map_mul, MonoidHom.mem_ker.1 p.1.2, hσ, one_mul]; exact p.2.2
    · intro s; exact Subtype.ext (by simp)
    · intro p
      have h : j (p.1.1 * σ p.2.1) = p.2.1 := by rw [map_mul, MonoidHom.mem_ker.1 p.1.2, hσ, one_mul]
      exact Prod.ext (Subtype.ext (by simp [h])) (Subtype.ext h)
  rw [← orbitSum_const_mul]
  refine (ow_eq_ow_of_orbit_bijection (fun t x => ?_) hΦ e ?_ ?_ ?_ ?_).symm
  · simp [he, hΦ]
  · intro x _ t
    rw [he]; exact orbit_mk_smul _ _
  · intro x _
    simp only [wt, Function.comp, card, Nat.cast_mul]
    field_simp
  · intro x y _ _ h
    obtain ⟨t', ht⟩ := orbit_mk_eq_iff_exists_smul.1 h
    obtain ⟨t, rfl⟩ := hj t'
    exact orbit_mk_eq_iff_exists_smul.2 ⟨t, e.injective (by rw [he, ht])⟩
  · intro x' h
    exact ⟨e.symm x', mul_ne_zero hc (by simpa using h), by simp⟩

theorem _root_.HilbertGaloisRepresentation.owF : OwF := by
  refine ⟨?_, ?_, ?_⟩
  · intro T X Y _ _ _ π Φ hπ hΦ hf
    exact ow_eq_finsum_stabilizer π Φ hπ hΦ hf (fun ω : orbitRel.Quotient T Y => ω.out)
      (fun y => ⟨om T y, by rw [orbit_mk_out]⟩) (fun i j e => by rwa [orbit_mk_out, orbit_mk_out] at e)
  · intro T X _ _ Z Φ hZ hΦ hf hst
    exact ⟨fin_Z Z hΦ hf, ow_subgroup_eq_index_mul Z hΦ hf hst⟩
  · intro T T' X X' _ _ _ _ j e Φ hj hk he hΦ
    exact ow_eq_card_ker_mul j e Φ hj hk he hΦ
end HilbertGaloisRepresentation.WeightedOrbitSums
end
end
section
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
theorem comb {A B : Type} (F₀ S : Finset B) (F₁ : Finset A) (src : A → B) (rev : A → A) (P : A → Prop)
    (hi : Set.InjOn rev F₁) (hr : ∀ e ∈ F₁, rev e ∈ F₁) (hP : ∀ e ∈ F₁, (P e ↔ ¬ P (rev e)))
    (hs : ∀ e ∈ F₁, src e ∈ F₀) (hS : S ⊆ F₀) (h0 : ∀ e ∈ F₁, P e → src e ∉ S)
    (h1 : ∀ b ∈ F₀, b ∉ S → ∃ e ∈ F₁, P e ∧ src e = b)
    (h2 : ∀ e ∈ F₁, ∀ e' ∈ F₁, P e → P e' → src e = src e' → e = e') :
    F₁.card + 2 * S.card = 2 * F₀.card := by
  have c1 : (F₁.filter P).card = (F₀ \ S).card := by
    refine Finset.card_bij (fun e _ => src e) (fun e he => ?_) (fun e he e' he' h => ?_) fun b hb => ?_
    · have := Finset.mem_filter.1 he
      exact Finset.mem_sdiff.2 ⟨hs e this.1, h0 e this.1 this.2⟩
    · have a := Finset.mem_filter.1 he
      have b := Finset.mem_filter.1 he'
      exact h2 e a.1 e' b.1 a.2 b.2 h
    · have := Finset.mem_sdiff.1 hb
      obtain ⟨e, a, b, c⟩ := h1 b this.1 this.2
      exact ⟨e, Finset.mem_filter.2 ⟨a, b⟩, c⟩
  have c2 : (F₁.filter fun e => ¬ P e).card = (F₁.filter P).card := by
    refine le_antisymm ?_ ?_
    · refine Finset.card_le_card_of_injOn rev (fun e he => ?_) fun e he e' he' h => hi ?_ ?_ h
      · have := Finset.mem_filter.1 (Finset.mem_coe.1 he)
        refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hr e this.1, ?_⟩)
        by_contra c
        exact this.2 ((hP e this.1).2 c)
      · exact (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1
      · exact (Finset.mem_filter.1 (Finset.mem_coe.1 he')).1
    · refine Finset.card_le_card_of_injOn rev (fun e he => ?_) fun e he e' he' h => hi ?_ ?_ h
      · have := Finset.mem_filter.1 (Finset.mem_coe.1 he)
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hr e this.1, (hP e this.1).1 this.2⟩)
      · exact (Finset.mem_filter.1 (Finset.mem_coe.1 he)).1
      · exact (Finset.mem_filter.1 (Finset.mem_coe.1 he')).1
  have c3 := Finset.card_filter_add_card_filter_not (s := F₁) P
  have c4 := Finset.card_sdiff_add_card_eq_card hS
  omega
section
variable {G : Type} [Group G] (T : Subgroup G)
def qq (H : Subgroup G) (x : G) : orbitRel.Quotient T (G ⧸ H) := Quotient.mk'' (x : G ⧸ H)
variable {T}
theorem doubleCoset_eq_iff {H : Subgroup G} {x y : G} : qq T H x = qq T H y ↔ ∃ t ∈ T, ∃ i ∈ H, x = t * y * i := by
  unfold qq
  rw [Quotient.eq'', orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨t, ht⟩
    have : ((t.1 * y : G) : G ⧸ H) = x := ht
    rw [QuotientGroup.eq] at this
    exact ⟨t.1, t.2, _, this, by group⟩
  · rintro ⟨t, ht, i, hi, rfl⟩
    refine ⟨⟨t, ht⟩, ?_⟩
    change ((t * y : G) : G ⧸ H) = _
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using hi
theorem qq_out_out {H : Subgroup G} (ω : orbitRel.Quotient T (G ⧸ H)) : qq T H ω.out.out = ω := by
  unfold qq
  rw [QuotientGroup.out_eq', Quotient.out_eq']
theorem qq_surjective₂ {H : Subgroup G} (ω : orbitRel.Quotient T (G ⧸ H)) : ∃ x, qq T H x = ω := ⟨_, qq_out_out ω⟩
theorem exists_qq_out_eq_mul_mul {H : Subgroup G} (x : G) : ∃ t ∈ T, ∃ i ∈ H, (qq T H x).out.out = t * x * i :=
  doubleCoset_eq_iff.1 (qq_out_out _)
def FX (T H : Subgroup G) (g : G) : Set (orbitRel.Quotient T (G ⧸ H)) := {ω | ω.out.out⁻¹ * g * ω.out.out ∈ H}
theorem qq_mem_FX_iff_conj_mem {H : Subgroup G} {g : G} (c : ∀ t ∈ T, ∀ x, t * x = x * t) (x : G) :
    qq T H x ∈ FX T H g ↔ x⁻¹ * g * x ∈ H := by
  obtain ⟨t, ht, i, hi, e⟩ := exists_qq_out_eq_mul_mul (T := T) (H := H) x
  have : (t * x * i)⁻¹ * g * (t * x * i) = i⁻¹ * (x⁻¹ * g * x) * i := by
    have c' : t⁻¹ * g * t = g := by rw [mul_assoc, ← c t ht g]; group
    calc _ = i⁻¹ * x⁻¹ * (t⁻¹ * g * t) * x * i := by group
      _ = _ := by rw [c']; group
  change (qq T H x).out.out⁻¹ * g * (qq T H x).out.out ∈ H ↔ _
  rw [e, this]
  constructor
  · intro a
    have := H.mul_mem (H.mul_mem hi a) (H.inv_mem hi)
    simpa [mul_assoc] using this
  · intro a
    exact H.mul_mem (H.mul_mem (H.inv_mem hi) a) hi
structure Tr (K₀ I T : Subgroup G) (w g : G) (δ : G → ℕ) : Prop where
  hI : I ≤ K₀
  cen : ∀ t ∈ T, ∀ x, t * x = x * t
  free : ∀ t ∈ T, t ∈ K₀ → t = 1
  w1 : ∀ i ∈ I, w⁻¹ * i * w ∈ I
  w2 : ∀ i ∈ I, w * i * w⁻¹ ∈ I
  dK : ∀ x, ∀ k ∈ K₀, δ (x * k) = δ x
  dT : ∀ t ∈ T, ∀ x, δ (t * x) = δ x
  dg : ∀ x, δ (g * x) = δ x
  dw2 : ∀ x, δ (x * w * w) = δ x
  valueMulNe : ∀ x, δ (x * w) ≠ δ x
  aux_existence_result : ∀ x, δ x ≠ 0 → ∃ k ∈ K₀, δ (x * k * w) < δ x
  unique_coset_of_lt : ∀ x, ∀ k ∈ K₀, ∀ k' ∈ K₀, δ (x * k * w) < δ x → δ (x * k' * w) < δ x → k⁻¹ * k' ∈ I
variable {K₀ I : Subgroup G} {w g : G} {δ : G → ℕ}
namespace Tr
variable (h : Tr K₀ I T w g δ)
include h
theorem apply_qq_out_out (x : G) : δ (qq T K₀ x).out.out = δ x := by
  obtain ⟨t, ht, i, hi, e⟩ := exists_qq_out_eq_mul_mul (T := T) (H := K₀) x
  rw [e, h.dK _ _ hi, h.dT _ ht]
def pi (T K₀ I : Subgroup G) (α : orbitRel.Quotient T (G ⧸ I)) : orbitRel.Quotient T (G ⧸ K₀) := qq T K₀ α.out.out
theorem pi_qq_eq_qq (x : G) : pi T K₀ I (qq T I x) = qq T K₀ x := by
  obtain ⟨t, ht, i, hi, e⟩ := exists_qq_out_eq_mul_mul (T := T) (H := I) x
  exact doubleCoset_eq_iff.2 ⟨t, ht, i, h.hI hi, e⟩
def rv (T I : Subgroup G) (w : G) (α : orbitRel.Quotient T (G ⧸ I)) : orbitRel.Quotient T (G ⧸ I) := qq T I (α.out.out * w)
theorem rv_qq_eq_qq_mul (x : G) : rv T I w (qq T I x) = qq T I (x * w) := by
  obtain ⟨t, ht, i, hi, e⟩ := exists_qq_out_eq_mul_mul (T := T) (H := I) x
  exact doubleCoset_eq_iff.2 ⟨t, ht, _, h.w1 i hi, by rw [e]; group⟩
theorem d_rep (x : G) : δ ((qq T I x).out.out) = δ x := by
  obtain ⟨t, ht, i, hi, e⟩ := exists_qq_out_eq_mul_mul (T := T) (H := I) x
  rw [e, h.dK _ _ (h.hI hi), h.dT _ ht]
theorem orbit_rep_mul_eq (x : G) : δ ((qq T I x).out.out * w) = δ (x * w) := by
  obtain ⟨t, ht, i, hi, e⟩ := exists_qq_out_eq_mul_mul (T := T) (H := I) x
  rw [e, show t * x * i * w = t * (x * w * (w⁻¹ * i * w)) by group, h.dT _ ht, h.dK _ _ (h.hI (h.w1 _ hi))]
theorem euler (F₀ S : Finset (orbitRel.Quotient T (G ⧸ K₀))) (F₁ : Finset (orbitRel.Quotient T (G ⧸ I)))
    (h0 : ∀ β, β ∈ F₀ ↔ β ∈ FX T K₀ g) (h1 : ∀ α, α ∈ F₁ ↔ α ∈ FX T I g)
    (hS : ∀ β, β ∈ S ↔ β ∈ F₀ ∧ δ β.out.out = 0) :
    F₁.card + 2 * S.card = 2 * F₀.card := by
  have m0 := fun x => qq_mem_FX_iff_conj_mem (H := K₀) (g := g) h.cen x
  have m1 := fun x => qq_mem_FX_iff_conj_mem (H := I) (g := g) h.cen x
  refine comb F₀ S F₁ (pi T K₀ I) (rv T I w) (fun α => δ (α.out.out * w) < δ α.out.out) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a _ b _ e
    obtain ⟨x, rfl⟩ := qq_surjective₂ a
    obtain ⟨y, rfl⟩ := qq_surjective₂ b
    rw [h.rv_qq_eq_qq_mul, h.rv_qq_eq_qq_mul] at e
    obtain ⟨t, ht, i, hi, e⟩ := doubleCoset_eq_iff.1 e
    exact doubleCoset_eq_iff.2 ⟨t, ht, _, h.w2 i hi, by rw [show x = x * w * w⁻¹ by group, e]; group⟩
  · intro a ha
    obtain ⟨x, rfl⟩ := qq_surjective₂ a
    rw [h.rv_qq_eq_qq_mul, Finset.mem_coe.1 (by exact ha) |> fun _ => h1 _, m1]
    have := (m1 x).1 ((h1 _).1 ha)
    simpa [mul_assoc] using h.w1 _ this
  · intro a _
    obtain ⟨x, rfl⟩ := qq_surjective₂ a
    rw [h.rv_qq_eq_qq_mul, h.orbit_rep_mul_eq, h.d_rep, h.orbit_rep_mul_eq, h.d_rep, h.dw2]
    have := h.valueMulNe x
    omega
  · intro a ha
    obtain ⟨x, rfl⟩ := qq_surjective₂ a
    rw [h.pi_qq_eq_qq, h0, m0]
    exact h.hI ((m1 x).1 ((h1 _).1 ha))
  · intro b hb
    exact ((hS b).1 hb).1
  · intro a _ hp hs
    obtain ⟨x, rfl⟩ := qq_surjective₂ a
    rw [h.pi_qq_eq_qq] at hs
    have := ((hS _).1 hs).2
    rw [h.apply_qq_out_out] at this
    rw [h.orbit_rep_mul_eq, h.d_rep, this] at hp
    omega
  · intro b hb hs
    obtain ⟨x, rfl⟩ := qq_surjective₂ b
    have fx := (m0 x).1 ((h0 _).1 hb)
    have nz : δ x ≠ 0 := fun e => hs ((hS _).2 ⟨hb, by rw [h.apply_qq_out_out, e]⟩)
    obtain ⟨k, hk, lt⟩ := h.aux_existence_result x nz
    have hk' : x * k * ((x * k)⁻¹ * g * (x * k)) = g * (x * k) := by group
    have c : (x * k)⁻¹ * g * (x * k) ∈ K₀ := by
      have := K₀.mul_mem (K₀.mul_mem (K₀.inv_mem hk) fx) hk
      simpa [mul_assoc] using this
    have lt' : δ (x * k * ((x * k)⁻¹ * g * (x * k)) * w) < δ (x * k) := by
      rw [hk', mul_assoc g, h.dg, h.dK _ _ hk]
      exact lt
    have := h.unique_coset_of_lt (x * k) 1 K₀.one_mem _ c (by rw [mul_one, h.dK _ _ hk]; exact lt) lt'
    refine ⟨qq T I (x * k), (h1 _).2 ((m1 _).2 (by simpa using this)), ?_, ?_⟩
    · rw [h.orbit_rep_mul_eq, h.d_rep, h.dK _ _ hk]
      exact lt
    · rw [h.pi_qq_eq_qq]
      exact doubleCoset_eq_iff.2 ⟨1, T.one_mem, k, hk, by group⟩
  · intro a _ b _ pa pb e
    obtain ⟨x, rfl⟩ := qq_surjective₂ a
    obtain ⟨y, rfl⟩ := qq_surjective₂ b
    rw [h.pi_qq_eq_qq, h.pi_qq_eq_qq] at e
    obtain ⟨t, ht, k, hk, e⟩ := doubleCoset_eq_iff.1 e
    rw [h.orbit_rep_mul_eq, h.d_rep] at pa pb
    have pa' : δ (y * k * w) < δ y := by
      rw [e, mul_assoc t, mul_assoc t, h.dT _ ht, h.dT _ ht, h.dK _ _ hk] at pa
      exact pa
    have := h.unique_coset_of_lt y 1 K₀.one_mem k hk (by simpa using pb) pa'
    exact doubleCoset_eq_iff.2 ⟨t, ht, k, by simpa using this, e⟩
end Tr
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
variable {Γ : Type} [Group Γ] {T J L : Subgroup Γ}
theorem card_stabilizer_eq_one_of_central (cen : ∀ t ∈ T, ∀ x, t * x = x * t) (fr : ∀ t ∈ T, t ∈ J → t = 1) (y : Γ ⧸ J) :
    Nat.card (stabilizer T y) = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩, ⟨1⟩⟩
  have key : ∀ a : stabilizer T y, (a.1 : Γ) = 1 := fun a => by
    have e : a.1 • y = y := a.2
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have e' : ((a.1.1 * x : Γ) : Γ ⧸ J) = x := e
    rw [QuotientGroup.eq] at e'
    have : (a.1.1)⁻¹ ∈ J := by
      rw [cen _ a.1.2 x] at e'
      simpa [mul_assoc] using e'
    simpa using fr _ (T.inv_mem a.1.2) this
  rw [key a, key b]
theorem T_norm (cen : ∀ t ∈ T, ∀ x, t * x = x * t) : T.Normal :=
  ⟨fun t ht g => by rw [← cen t ht g]; simpa using ht⟩
theorem mem_sup [J.Normal] {x : Γ} (h : x ∈ T ⊔ J) : ∃ t ∈ T, ∃ j ∈ J, x = t * j := by
  have : x ∈ ((T ⊔ J : Subgroup Γ) : Set Γ) := h
  rw [Subgroup.mul_normal] at this
  obtain ⟨t, ht, j, hj, e⟩ := Set.mem_mul.1 this
  exact ⟨t, ht, j, hj, e.symm⟩
theorem orbitQuotient_equiv_quotient_sup [J.Normal] (cen : ∀ t ∈ T, ∀ x, t * x = x * t) :
    Nonempty (orbitRel.Quotient T (Γ ⧸ J) ≃ Γ ⧸ (T ⊔ J)) := by
  refine ⟨Equiv.ofBijective (fun ω => (ω.out.out : Γ ⧸ (T ⊔ J))) ⟨fun a b e => ?_, fun δ => ?_⟩⟩
  · rw [← qq_out_out a, ← qq_out_out b]
    have e' := QuotientGroup.eq.1 e
    obtain ⟨t, ht, j, hj, e⟩ := mem_sup e'
    have h2 : b.out.out = a.out.out * (t * j) := by rw [← e]; group
    refine (doubleCoset_eq_iff.2 ⟨t, ht, j, hj, ?_⟩).symm
    rw [h2, ← mul_assoc, ← cen t ht]
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective δ
    refine ⟨qq T J x, ?_⟩
    obtain ⟨t, ht, i, hi, e⟩ := exists_qq_out_eq_mul_mul (T := T) (H := J) x
    simp only
    rw [e, QuotientGroup.eq, cen t ht x]
    have : (x * t * i)⁻¹ * x = i⁻¹ * t⁻¹ := by
      have := cen t ht x
      calc _ = i⁻¹ * (t⁻¹ * x⁻¹ * x) := by group
        _ = _ := by group
    rw [this]
    exact (T ⊔ J).mul_mem ((le_sup_right : J ≤ T ⊔ J) (J.inv_mem hi)) ((le_sup_left : T ≤ T ⊔ J) (T.inv_mem ht))
theorem idx [J.Normal] (cen : ∀ t ∈ T, ∀ x, t * x = x * t) (fr : ∀ t ∈ T, t ∈ L → t = 1) (hJ : J ≤ L) :
    (T ⊔ J).index = J.relIndex L * (T ⊔ L).index := by
  have tn := T_norm cen
  have hn : (T ⊔ J).Normal := Subgroup.sup_normal _ _
  have e1 : T ⊔ L = L ⊔ (T ⊔ J) := le_antisymm (sup_le (le_sup_left.trans le_sup_right) le_sup_left)
    (sup_le le_sup_right (sup_le le_sup_left (hJ.trans le_sup_right)))
  have e2 : (T ⊔ J) ⊓ L = J := by
    refine le_antisymm (fun x hx => ?_) (le_inf le_sup_right hJ)
    obtain ⟨t, ht, j, hj, rfl⟩ := mem_sup hx.1
    have : t = 1 := fr t ht (by simpa using L.mul_mem hx.2 (L.inv_mem (hJ hj)))
    simpa [this] using hj
  rw [← Subgroup.relIndex_mul_index (sup_le_sup_left hJ T), e1, Subgroup.relIndex_sup_right,
    ← Subgroup.inf_relIndex_right, e2]
theorem orb_indicator_eq_ite_index [J.Normal] [L.Normal] (cen : ∀ t ∈ T, ∀ x, t * x = x * t) (fr : ∀ t ∈ T, t ∈ L → t = 1) (hJ : J ≤ L)
    (hi : (T ⊔ J).index ≠ 0) (g : Γ) :
    orb T J ((L : Set Γ).indicator 1) g = if g ∈ L then ((T ⊔ J).index : ℂ) else 0 := by
  have mem : ∀ x : Γ, x⁻¹ * g * x ∈ L ↔ g ∈ L := fun x => by
    constructor
    · intro h
      simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹_› _ h x
    · intro h
      simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹_› _ h x⁻¹
  have e : ∀ ω : orbitRel.Quotient T (Γ ⧸ J), ((L : Set Γ).indicator (1 : Γ → ℂ) (ω.out.out⁻¹ * g * ω.out.out)) /
      (Nat.card (stabilizer T ω.out) : ℂ) = if g ∈ L then 1 else 0 := fun ω => by
    rw [card_stabilizer_eq_one_of_central cen (fun t ht h => fr t ht (hJ h))]
    simp [Set.indicator_apply, mem]
  unfold orb weightedOrbitSum₃
  simp only [e]
  split_ifs with h
  · obtain ⟨E⟩ := orbitQuotient_equiv_quotient_sup (T := T) (J := J) cen
    have : Finite (Γ ⧸ (T ⊔ J)) := Nat.finite_of_card_ne_zero hi
    have : Finite (orbitRel.Quotient T (Γ ⧸ J)) := Finite.of_equiv _ E.symm
    have := Fintype.ofFinite (orbitRel.Quotient T (Γ ⧸ J))
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_congr E]
    simp [Subgroup.index]
  · simp
end HilbertGaloisRepresentation
end
end
end
section
open scoped Classical
open MulAction UnitarySimilitudeShimura UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.WeightedOrbitSums
variable {Γ : Type} [Group Γ] {K Δ : Subgroup Γ} {F : Γ → ℂ}

theorem F_out (h : IsComplexHeckeFunction K F) (g : Γ) : F (g : Γ ⧸ K).out = F g := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [ha, (h.1 a a.2 _).2]

theorem F_conj (h : IsComplexHeckeFunction K F) {c : Γ} (hc : c ∈ K) (g : Γ) : F (c⁻¹ * g * c) = F g := by
  rw [(h.1 c hc _).2, (h.1 c⁻¹ (inv_mem hc) _).1]

theorem complexHeckeOperator_apply_eq_sum (h : IsComplexHeckeFunction K F) (f : Γ → ℂ) (y : Γ) :
    complexHeckeOperator K (rt Γ) F f y = ∑ δ ∈ h.2.toFinset, F δ.out * f (y * δ.out) := by
  unfold complexHeckeOperator
  rw [finsum_eq_sum_of_support_subset (s := h.2.toFinset), LinearMap.sum_apply, Finset.sum_apply]
  · rfl
  · intro δ hδ
    refine (Set.Finite.mem_toFinset _).2 fun e => hδ ?_
    simp [e]

theorem complexHeckeOperator_apply_eq_finsum (h : IsComplexHeckeFunction K F) (f : Γ → ℂ) (y : Γ) :
    complexHeckeOperator K (rt Γ) F f y = ∑ᶠ δ : Γ ⧸ K, F δ.out * f (y * δ.out) := by
  rw [complexHeckeOperator_apply_eq_sum h, finsum_eq_sum_of_support_subset]
  intro δ hδ
  refine (Set.Finite.mem_toFinset _).2 fun e => hδ ?_
  simp [e]

theorem complexHeckeOperator_mem_AF (h : IsComplexHeckeFunction K F) : ∀ f ∈ DoubleCosetFunctions K Δ, complexHeckeOperator K (rt Γ) F f ∈ DoubleCosetFunctions K Δ := by
  intro f hf
  obtain ⟨h1, h2⟩ := mem_doubleCosetFunctions_iff.1 hf
  refine mem_doubleCosetFunctions_iff.2 ⟨fun a ha x => ?_, fun γ hγ x => ?_⟩
  · rw [complexHeckeOperator_apply_eq_finsum h, complexHeckeOperator_apply_eq_finsum h]
    conv_rhs => rw [← finsum_comp_equiv (MulAction.toPerm a)]
    refine finsum_congr fun δ => ?_
    have e : (MulAction.toPerm a δ : Γ ⧸ K) = ((a * δ.out : Γ) : Γ ⧸ K) := Hk.smul_out a δ
    obtain ⟨b, hb⟩ := QuotientGroup.mk_out_eq_mul K (a * δ.out)
    rw [e, F_out h, (h.1 a ha _).1, hb, ← mul_assoc, h1 _ b.2]
    simp only [mul_assoc]
  · rw [complexHeckeOperator_apply_eq_sum h, complexHeckeOperator_apply_eq_sum h]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [mul_assoc, h2 γ hγ]

theorem trace_complexHeckeOperator_eq_sum_doubleCosets [Fintype (DoubleCosetQuotient₂ K Δ)] (hF : IsComplexHeckeFunction K F) :
    trOn (DoubleCosetFunctions K Δ) (complexHeckeOperator K (rt Γ) F) = ∑ d : DoubleCosetQuotient₂ K Δ, ∑ δ ∈ hF.2.toFinset,
      (if ∃ γ ∈ Δ, ∃ c ∈ K, d.out * δ.out = γ * d.out * c then F δ.out else 0) := by
  rw [trOn, dif_pos (complexHeckeOperator_mem_AF hF), ← LinearMap.trace_conj' _ (eqv K Δ),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (DoubleCosetQuotient₂ K Δ))]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_repr, Pi.basisFun_apply]
  have key : ∀ y, Quotient.mk (dc K Δ) (d.out * y) = d ↔ ∃ γ ∈ Δ, ∃ c ∈ K, d.out * y = γ * d.out * c :=
    fun y => ⟨fun h => Quotient.exact (h.trans (Quotient.out_eq d).symm),
      fun h => (Quotient.sound h).trans (Quotient.out_eq d)⟩
  change (complexHeckeOperator K (rt Γ) F (fun x => (Pi.single d 1 : DoubleCosetQuotient₂ K Δ → ℂ) (Quotient.mk _ x))) d.out = _
  rw [complexHeckeOperator_apply_eq_sum hF]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Pi.single_apply]
  by_cases hc : Quotient.mk (dc K Δ) (d.out * δ.out) = d
  · rw [if_pos hc, if_pos ((key _).1 hc)]; simp
  · rw [if_neg hc, if_neg (fun h => hc ((key _).2 h))]; simp

def CosetStabiliser₃ (Δ K : Subgroup Γ) (x : Γ) : Subgroup Δ := stabilizer Δ ((x : Γ) : Γ ⧸ K)

theorem mem_Bs_iff_conj_mem {x : Γ} {t : Δ} : t ∈ CosetStabiliser₃ Δ K x ↔ x⁻¹ * t * x ∈ K := by
  change ((t * x : Γ) : Γ ⧸ K) = (x : Γ ⧸ K) ↔ _
  rw [QuotientGroup.eq, ← inv_mem_iff]
  have : ((t * x : Γ)⁻¹ * x)⁻¹ = x⁻¹ * t * x := by group
  rw [this]

theorem g_eq {x : Γ} {γ γ' : Δ} : ((x⁻¹ * γ * x : Γ) : Γ ⧸ K) = ((x⁻¹ * γ' * x : Γ) : Γ ⧸ K) ↔
    γ⁻¹ * γ' ∈ CosetStabiliser₃ Δ K x := by
  rw [QuotientGroup.eq, mem_Bs_iff_conj_mem]
  have : (x⁻¹ * γ * x : Γ)⁻¹ * (x⁻¹ * γ' * x) = x⁻¹ * ((γ⁻¹ * γ' : Δ) : Γ) * x := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
  rw [this]

theorem finite_Bs (hf : ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) (x : Γ) : Finite (CosetStabiliser₃ Δ K x) := by
  have := (hf x).to_subtype
  refine Finite.of_injective (fun t : CosetStabiliser₃ Δ K x =>
    (⟨x⁻¹ * (t : Δ) * x, mem_Bs_iff_conj_mem.1 t.2, by
      have e : x * (x⁻¹ * (((t : Δ) : Γ)) * x) * x⁻¹ = (t : Δ) := by group
      rw [e]; exact (t : Δ).2⟩ : {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ})) ?_
  intro a b e
  have e' : x⁻¹ * ((a : Δ) : Γ) * x = x⁻¹ * ((b : Δ) : Γ) * x := congrArg Subtype.val e
  exact Subtype.ext (Subtype.ext (by simpa using e'))

theorem Pdf (hF : IsComplexHeckeFunction K F) (hf : ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) (x : Γ) :
    {γ : Δ | F (x⁻¹ * γ * x) ≠ 0}.Finite := by
  refine Set.Finite.of_finite_fibers (fun γ : Δ => ((x⁻¹ * γ * x : Γ) : Γ ⧸ K)) (hF.2.subset ?_) ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    change F _ ≠ 0
    rw [F_out hF]; exact hγ
  · rintro _ ⟨γ0, -, rfl⟩
    have := finite_Bs hf x
    refine (Set.finite_range fun b : CosetStabiliser₃ Δ K x => γ0 * (b : Δ)).subset ?_
    rintro γ ⟨-, he⟩
    exact ⟨⟨γ0⁻¹ * γ, g_eq.1 he.symm⟩, by simp⟩

theorem card_Bs_mul_sum_eq_finsum_conj (hF : IsComplexHeckeFunction K F) (hf : ∀ x, {b | b ∈ K ∧ x * b * x⁻¹ ∈ Δ}.Finite) (x : Γ) :
    (Nat.card (CosetStabiliser₃ Δ K x) : ℂ) * ∑ δ ∈ hF.2.toFinset,
      (if ∃ γ ∈ Δ, ∃ c ∈ K, x * δ.out = γ * x * c then F δ.out else 0) =
    ∑ᶠ γ : Δ, F (x⁻¹ * γ * x) := by
  have := finite_Bs hf x
  set P := (Pdf hF hf x).toFinset with hP
  have hmP : ∀ γ, γ ∈ P ↔ F (x⁻¹ * γ * x) ≠ 0 := fun γ => Set.Finite.mem_toFinset _
  set g : Δ → Γ ⧸ K := fun γ => ((x⁻¹ * γ * x : Γ) : Γ ⧸ K) with hg
  have maps : ∀ γ ∈ P, g γ ∈ hF.2.toFinset.filter
      fun δ => ∃ γ ∈ Δ, ∃ c ∈ K, x * δ.out = γ * x * c := by
    intro γ hγ
    refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, ?_⟩
    · change F _ ≠ 0
      rw [hg, F_out hF]; exact (hmP γ).1 hγ
    · obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K (x⁻¹ * γ * x)
      exact ⟨γ, γ.2, a, a.2, by rw [hg]; simp only []; rw [ha]; group⟩
  rw [finsum_eq_sum_of_support_subset (s := P) _ fun γ h => (hmP γ).2 h,
    ← Finset.sum_fiberwise_of_maps_to maps, ← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  obtain ⟨h1, γ0, hγ0, c, hc, e⟩ := Finset.mem_filter.1 hδ
  have h1' : F δ.out ≠ 0 := (Set.Finite.mem_toFinset _).1 h1
  have hd : g ⟨γ0, hγ0⟩ = δ := by
    have : x⁻¹ * γ0 * x = δ.out * c⁻¹ := by
      have : γ0 * x = x * δ.out * c⁻¹ := by rw [e]; group
      rw [mul_assoc, this]; group
    rw [hg]; simp only []
    rw [this, QuotientGroup.mk_mul_of_mem _ (inv_mem hc)]
    exact QuotientGroup.out_eq' δ
  have hF1 : ∀ γ ∈ P.filter (g · = δ), F (x⁻¹ * γ * x) = F δ.out := fun γ hγ => by
    rw [← (Finset.mem_filter.1 hγ).2, hg, F_out hF]
  rw [Finset.sum_congr rfl hF1, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have hm : ∀ γ, γ ∈ P.filter (g · = δ) ↔ (⟨γ0, hγ0⟩ : Δ)⁻¹ * γ ∈ CosetStabiliser₃ Δ K x := fun γ => by
    rw [Finset.mem_filter, ← g_eq]
    change _ ∧ g γ = δ ↔ g _ = g γ
    rw [hd]
    constructor
    · exact fun h => h.2.symm
    · intro h
      refine ⟨(hmP _).2 ?_, h.symm⟩
      have := F_out hF (x⁻¹ * γ * x)
      change F (g γ).out = _ at this
      rw [← this, ← h]; exact h1'
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr ⟨fun b => ⟨⟨γ0, hγ0⟩ * b.1, (hm _).2 (by simp)⟩,
    fun γ => ⟨_, (hm _).1 γ.2⟩, fun b => Subtype.ext (by simp), fun γ => Subtype.ext (by simp)⟩
end HilbertGaloisRepresentation.WeightedOrbitSums
end
end
section
open scoped Classical
open MulAction UnitarySimilitudeShimura UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.WeightedOrbitSums

theorem ow_bot_eq_finsum {T X : Type} [Group T] [MulAction T X] (Φ : X → ℂ) :
    weightedOrbitSum₃ (⊥ : Subgroup T) X Φ = ∑ᶠ x, Φ x := by
  have hb : ∀ t : (⊥ : Subgroup T), t = 1 := fun t => Subsingleton.elim _ _
  have hu : ∀ x y : X, om (⊥ : Subgroup T) x = om (⊥ : Subgroup T) y → x = y := fun x y e => by
    obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 e
    rw [hb t, one_smul] at ht
    exact ht.symm
  unfold weightedOrbitSum₃
  symm
  refine finsum_eq_of_bijective (fun x => om (⊥ : Subgroup T) x)
    ⟨fun x y e => hu x y e, fun ω => ⟨ω.out, orbit_mk_out ω⟩⟩ fun x => ?_
  have e : (om (⊥ : Subgroup T) x).out = x := hu _ _ (orbit_mk_out _)
  have c : Nat.card (stabilizer (⊥ : Subgroup T) x) = 1 := Nat.card_eq_one_iff_unique.2
    ⟨⟨fun a b => Subtype.ext (by rw [hb a.1, hb b.1])⟩, ⟨1⟩⟩
  change _ = Φ (om (⊥ : Subgroup T) x).out / _
  rw [e, c]; simp

variable {Γ : Type} [Group Γ] {K Δ : Subgroup Γ} {F : Γ → ℂ}

@[ext] structure ElementCosetPair (Δ K : Subgroup Γ) where
  g : Δ
  y : Γ ⧸ K

instance : MulAction Δ (ElementCosetPair Δ K) where
  smul t p := ⟨t * p.g * t⁻¹, t • p.y⟩
  one_smul p := ElementCosetPair.ext (by change 1 * p.g * 1⁻¹ = p.g; simp) (one_smul Δ p.y)
  mul_smul a b p := ElementCosetPair.ext (by
    change a * b * p.g * (a * b)⁻¹ = a * (b * p.g * b⁻¹) * a⁻¹; group) (mul_smul a b p.y)

theorem smul_g_eq_conj (t : Δ) (p : ElementCosetPair Δ K) : (t • p).g = t * p.g * t⁻¹ := rfl
theorem smul_y_eq_smul (t : Δ) (p : ElementCosetPair Δ K) : (t • p).y = t • p.y := rfl

def ConjugatedValueOnPairs (F : Γ → ℂ) (p : ElementCosetPair Δ K) : ℂ := F (p.y.out⁻¹ * p.g * p.y.out)

theorem F_c (hF : IsComplexHeckeFunction K F) (g x : Γ) :
    F ((x : Γ ⧸ K).out⁻¹ * g * (x : Γ ⧸ K).out) = F (x⁻¹ * g * x) := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul K x
  rw [ha, ← F_conj hF a.2 (x⁻¹ * g * x)]
  congr 1; group

theorem Ph_mk_eq_conj (hF : IsComplexHeckeFunction K F) (γ : Δ) (x : Γ) : ConjugatedValueOnPairs F (ElementCosetPair.mk γ (x : Γ ⧸ K)) = F (x⁻¹ * γ * x) :=
  F_c hF _ x

theorem Ph_smul_of_isComplexHeckeFunction (hF : IsComplexHeckeFunction K F) (t : Δ) (p : ElementCosetPair Δ K) : ConjugatedValueOnPairs F (t • p) = ConjugatedValueOnPairs F p := by
  obtain ⟨γ, y⟩ := p
  induction y using QuotientGroup.induction_on with
  | H x =>
    have e : t • ElementCosetPair.mk γ (x : Γ ⧸ K) = ElementCosetPair.mk (t * γ * t⁻¹) ((t * x : Γ) : Γ ⧸ K) := rfl
    rw [e, Ph_mk_eq_conj hF, Ph_mk_eq_conj hF]
    congr 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group

theorem fin_P (hF : IsComplexHeckeFunction K F) (h : Fin2 Δ K) :
    {ω : orbitRel.Quotient Δ (ElementCosetPair Δ K) | ConjugatedValueOnPairs F ω.out ≠ 0}.Finite := by
  obtain ⟨X, hX⟩ := h.f1
  have hU := X.finite_toSet.biUnion fun a _ =>
    (Pdf hF h.f2 a).image fun γ => ElementCosetPair.mk γ (a : Γ ⧸ K)
  refine (hU.image (om Δ)).subset fun ω hω => ?_
  obtain ⟨δ, hδ, a, ha, b, hb, e⟩ := hX (ω.out.y.out)
  have ey : ω.out.y = ((δ * a : Γ) : Γ ⧸ K) := calc
    ω.out.y = ((ω.out.y.out : Γ) : Γ ⧸ K) := (QuotientGroup.out_eq' _).symm
    _ = ((δ * a * b : Γ) : Γ ⧸ K) := congrArg _ e
    _ = _ := QuotientGroup.mk_mul_of_mem _ hb
  have e1 : ((⟨δ, hδ⟩ : Δ)⁻¹ • ω.out).y = (a : Γ ⧸ K) := by
    rw [smul_y_eq_smul, ey]
    change ((δ⁻¹ * (δ * a) : Γ) : Γ ⧸ K) = _
    rw [inv_mul_cancel_left]
  refine ⟨(⟨δ, hδ⟩ : Δ)⁻¹ • ω.out, ?_, by rw [orbit_mk_smul, orbit_mk_out]⟩
  refine Set.mem_biUnion ha ⟨((⟨δ, hδ⟩ : Δ)⁻¹ • ω.out).g, ?_, ElementCosetPair.ext rfl e1.symm⟩
  change F _ ≠ 0
  rw [← Ph_mk_eq_conj hF, ← e1]
  change ConjugatedValueOnPairs F ((⟨δ, hδ⟩ : Δ)⁻¹ • ω.out) ≠ 0
  rw [Ph_smul_of_isComplexHeckeFunction hF]; exact hω

def zt {γ : Γ} (z : ↥(Δ ⊓ Subgroup.centralizer {γ})) : Δ := ⟨z.1, z.2.1⟩

theorem zt_conj_eq_self {γ : Δ} (z : ↥(Δ ⊓ Subgroup.centralizer {(γ : Γ)})) : zt z * γ * (zt z)⁻¹ = γ := by
  have h : (γ : Γ) * z = z * γ := Subgroup.mem_centralizer_iff.1 z.2.2 γ rfl
  refine Subtype.ext ?_
  change (z : Γ) * γ * (z : Γ)⁻¹ = γ
  rw [← h]; group

theorem mem_Z {γ t : Δ} (h : t * γ * t⁻¹ = γ) : (t : Γ) ∈ Δ ⊓ Subgroup.centralizer {(γ : Γ)} := by
  have h' : (t : Γ) * γ * (t : Γ)⁻¹ = γ := congrArg Subtype.val h
  refine ⟨t.2, Subgroup.mem_centralizer_iff.2 fun g hg => ?_⟩
  rw [Set.mem_singleton_iff.1 hg]
  calc (γ : Γ) * t = t * γ * (t : Γ)⁻¹ * t := by rw [h']
    _ = t * γ := by group

theorem centralizer_orbit_eq_of_orbit_eq {γ : Δ} {y y' : Γ ⧸ K} (e : om Δ (ElementCosetPair.mk γ y) = om Δ (ElementCosetPair.mk γ y')) :
    om ↥(Δ ⊓ Subgroup.centralizer {(γ : Γ)}) y = om ↥(Δ ⊓ Subgroup.centralizer {(γ : Γ)}) y' := by
  obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 e
  have h1 : t * γ * t⁻¹ = γ := congrArg ElementCosetPair.g ht
  have h2 : t • y' = y := congrArg ElementCosetPair.y ht
  exact orbit_mk_eq_iff_exists_smul.2 ⟨⟨t, mem_Z h1⟩, h2⟩

theorem finite_centralizer_orbits_ne_zero (hF : IsComplexHeckeFunction K F) (h : Fin2 Δ K) {γ : Γ} (hγ : γ ∈ Δ) :
    {ω : orbitRel.Quotient ↥(Δ ⊓ Subgroup.centralizer {γ}) (Γ ⧸ K) |
      F (ω.out.out⁻¹ * γ * ω.out.out) ≠ 0}.Finite := by
  refine Set.Finite.of_injOn (f := fun ω => om Δ (ElementCosetPair.mk ⟨γ, hγ⟩ ω.out))
    (t := {ω : orbitRel.Quotient Δ (ElementCosetPair Δ K) | ConjugatedValueOnPairs F ω.out ≠ 0}) ?_ ?_ (fin_P hF h)
  · intro ω hω
    change ConjugatedValueOnPairs F (om Δ (ElementCosetPair.mk ⟨γ, hγ⟩ ω.out)).out ≠ 0
    rw [val_out (Ph_smul_of_isComplexHeckeFunction hF)]; exact hω
  · intro ω _ ω' _ e
    have := centralizer_orbit_eq_of_orbit_eq (γ := ⟨γ, hγ⟩) e
    rwa [orbit_mk_out, orbit_mk_out] at this

def cq (ω : orbitRel.Quotient Δ (ElementCosetPair Δ K)) : ConjClasses Δ := ConjClasses.mk ω.out.g

theorem cq_om_eq_conjClasses_mk (p : ElementCosetPair Δ K) : cq (om Δ p) = ConjClasses.mk p.g := by
  obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 (orbit_mk_out (om Δ p))
  unfold cq
  rw [← ht]
  exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨t⁻¹, by
    rw [smul_g_eq_conj]; group⟩)

theorem conjClasses_mk_mem_image_of_ne_zero (hF : IsComplexHeckeFunction K F) {γ : Δ} {x : Γ} (hx : F (x⁻¹ * γ * x) ≠ 0) :
    ConjClasses.mk γ ∈ cq '' {ω : orbitRel.Quotient Δ (ElementCosetPair Δ K) | ConjugatedValueOnPairs F ω.out ≠ 0} := by
  refine ⟨om Δ (ElementCosetPair.mk γ (x : Γ ⧸ K)), ?_, cq_om_eq_conjClasses_mk _⟩
  change ConjugatedValueOnPairs F (om Δ (ElementCosetPair.mk γ (x : Γ ⧸ K))).out ≠ 0
  rw [val_out (Ph_smul_of_isComplexHeckeFunction hF), Ph_mk_eq_conj hF]; exact hx

theorem fin_C (hF : IsComplexHeckeFunction K F) (h : Fin2 Δ K) :
    {c : ConjClasses Δ | ∃ x : Γ, F (x⁻¹ * (c.out : Δ) * x) ≠ 0}.Finite := by
  refine ((fin_P hF h).image cq).subset ?_
  rintro c ⟨x, hx⟩
  have e : ConjClasses.mk (c.out : Δ) = c := Quotient.out_eq c
  exact e ▸ conjClasses_mk_mem_image_of_ne_zero hF hx
end HilbertGaloisRepresentation.WeightedOrbitSums
end
end
section
open scoped Classical
open MulAction UnitarySimilitudeShimura UnitarySimilitudeShimura.OrdinaryPointsDefiniteGroup.Tc
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation.WeightedOrbitSums
variable {Γ : Type} [Group Γ] {K Δ : Subgroup Γ} {F : Γ → ℂ}

theorem card_Z (γ : Δ) (y : Γ ⧸ K) : Nat.card (stabilizer Δ (ElementCosetPair.mk γ y)) =
    Nat.card (stabilizer ↥(Δ ⊓ Subgroup.centralizer {(γ : Γ)}) y) :=
  Nat.card_congr ⟨fun a => ⟨⟨a.1, mem_Z (γ := γ) (t := a.1) (congrArg ElementCosetPair.g a.2)⟩, congrArg ElementCosetPair.y a.2⟩,
    fun b => ⟨zt b.1, ElementCosetPair.ext (zt_conj_eq_self b.1) b.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem ow_eq_finsum_centralizer (hF : IsComplexHeckeFunction K F) (h : Fin2 Δ K) {I : Type} (r : I → Δ)
    (cov : ∀ γ : Δ, ∃ i, ∃ t : Δ, t * γ * t⁻¹ = r i)
    (uq : ∀ i j, ∀ t : Δ, t * r j * t⁻¹ = r i → i = j) :
    weightedOrbitSum₃ Δ (ElementCosetPair Δ K) (ConjugatedValueOnPairs F) = ∑ᶠ i, weightedOrbitSum₃ ↥(Δ ⊓ Subgroup.centralizer {(r i : Γ)}) (Γ ⧸ K)
      fun y => ConjugatedValueOnPairs F (ElementCosetPair.mk (r i) y) := by
  refine orbitSum_eq_sum_fibers (S := fun i => ↥(Δ ⊓ Subgroup.centralizer {(r i : Γ)})) (Y := fun _ => Γ ⧸ K)
    (Ph_smul_of_isComplexHeckeFunction hF) (fin_P hF h) (fun i y => ConjugatedValueOnPairs F (ElementCosetPair.mk (r i) y)) (fun i y => ElementCosetPair.mk (r i) y)
    ?_ ?_ ?_ (fun _ _ h => h) (fun _ _ _ _ _ e => centralizer_orbit_eq_of_orbit_eq e) ?_ ?_
  · intro i y _ z
    exact orbit_mk_eq_iff_exists_smul.2 ⟨zt z, ElementCosetPair.ext (zt_conj_eq_self z) rfl⟩
  · intro i y _
    simp only [wt, card_Z]
  · intro i z y
    have e : ElementCosetPair.mk (r i) (z • y) = zt z • ElementCosetPair.mk (r i) y := ElementCosetPair.ext (zt_conj_eq_self z).symm rfl
    change ConjugatedValueOnPairs F (ElementCosetPair.mk (r i) (z • y)) = _
    rw [e, Ph_smul_of_isComplexHeckeFunction hF]
  · intro i j y y' _ _ e
    obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 e
    exact uq i j t (congrArg ElementCosetPair.g ht)
  · intro p hp
    obtain ⟨i, t, ht⟩ := cov p.g
    have e : ElementCosetPair.mk (r i) (t • p.y) = t • p := ElementCosetPair.ext ht.symm rfl
    exact ⟨i, t • p.y, by simp only [e, Ph_smul_of_isComplexHeckeFunction hF]; exact hp, by simp only [e, orbit_mk_smul]⟩

def CosetFibreFunction (F : Γ → ℂ) (y : Γ ⧸ K) (p : ElementCosetPair Δ K) : ℂ :=
  @ite ℂ (p.y = y) (Classical.propDecidable _) (ConjugatedValueOnPairs F p) 0

theorem Qs_of_eq {y : Γ ⧸ K} {p : ElementCosetPair Δ K} (e : p.y = y) : CosetFibreFunction F y p = ConjugatedValueOnPairs F p := if_pos e
theorem Qs_of_ne {y : Γ ⧸ K} {p : ElementCosetPair Δ K} (e : ¬ p.y = y) : CosetFibreFunction F y p = 0 := if_neg e

theorem ow_eq_finsum_doubleCoset (hF : IsComplexHeckeFunction K F) (h : Fin2 Δ K) : weightedOrbitSum₃ Δ (ElementCosetPair Δ K) (ConjugatedValueOnPairs F) = ∑ᶠ d : DoubleCosetQuotient₂ K Δ,
    weightedOrbitSum₃ (CosetStabiliser₃ Δ K d.out) (ElementCosetPair Δ K) (CosetFibreFunction F ((d.out : Γ) : Γ ⧸ K)) := by
  refine ow_eq_finsum_stabilizer ElementCosetPair.y (ConjugatedValueOnPairs F) (fun _ _ => rfl) (Ph_smul_of_isComplexHeckeFunction hF) (fin_P hF h)
    (fun d : DoubleCosetQuotient₂ K Δ => ((d.out : Γ) : Γ ⧸ K)) ?_ ?_
  · intro y
    induction y using QuotientGroup.induction_on with
    | H x =>
      obtain ⟨γ, hγ, c, hc, e⟩ := Quotient.exact (Quotient.out_eq (Quotient.mk (dc K Δ) x))
      refine ⟨Quotient.mk (dc K Δ) x, orbit_mk_eq_iff_exists_smul.2 ⟨⟨γ, hγ⟩, ?_⟩⟩
      change ((γ * x : Γ) : Γ ⧸ K) = _
      rw [e, QuotientGroup.mk_mul_of_mem _ hc]
  · intro i j e
    obtain ⟨t, ht⟩ := orbit_mk_eq_iff_exists_smul.1 e
    have ht' : ((t * j.out : Γ) : Γ ⧸ K) = (i.out : Γ ⧸ K) := ht
    have hc := QuotientGroup.eq.1 ht'
    have : (dc K Δ).r i.out j.out := ⟨t, t.2, _, hc, by group⟩
    exact (Quotient.out_eq i).symm.trans ((Quotient.sound this).trans (Quotient.out_eq j))

theorem term_d (hF : IsComplexHeckeFunction K F) (h : Fin2 Δ K) (x : Γ) :
    weightedOrbitSum₃ (CosetStabiliser₃ Δ K x) (ElementCosetPair Δ K) (CosetFibreFunction F (x : Γ ⧸ K)) =
      ∑ δ ∈ hF.2.toFinset, (if ∃ γ ∈ Δ, ∃ c ∈ K, x * δ.out = γ * x * c then F δ.out else 0) := by
  have := finite_Bs h.f2 x
  set Ψ : ElementCosetPair Δ K → ℂ := CosetFibreFunction F (x : Γ ⧸ K) with hΨ
  have hinv : ∀ (b : CosetStabiliser₃ Δ K x) p, Ψ (b • p) = Ψ p := by
    intro b p
    have hb : (b : Δ) • (x : Γ ⧸ K) = (x : Γ ⧸ K) := b.2
    have e : ((b : Δ) • p).y = (x : Γ ⧸ K) ↔ p.y = (x : Γ ⧸ K) := by
      rw [smul_y_eq_smul]
      constructor
      · intro h; exact smul_left_cancel (b : Δ) (h.trans hb.symm)
      · intro h; rw [h, hb]
    change Ψ ((b : Δ) • p) = _
    by_cases e0 : p.y = (x : Γ ⧸ K)
    · rw [hΨ, Qs_of_eq (e.2 e0), Qs_of_eq e0, Ph_smul_of_isComplexHeckeFunction hF]
    · rw [hΨ, Qs_of_ne (fun h => e0 (e.1 h)), Qs_of_ne e0]
  have hne : ∀ p, Ψ p ≠ 0 → p = ElementCosetPair.mk p.g (x : Γ ⧸ K) ∧ ConjugatedValueOnPairs F p ≠ 0 := by
    intro p hp
    by_cases e : p.y = (x : Γ ⧸ K)
    · exact ⟨ElementCosetPair.ext rfl e, by rwa [hΨ, Qs_of_eq e] at hp⟩
    · exact absurd (Qs_of_ne e) hp
  have hpt : {p | Ψ p ≠ 0}.Finite := by
    refine ((Pdf hF h.f2 x).image fun γ => ElementCosetPair.mk γ (x : Γ ⧸ K)).subset fun p hp => ?_
    obtain ⟨e, h2⟩ := hne p hp
    refine ⟨p.g, ?_, e.symm⟩
    change F _ ≠ 0
    rw [← Ph_mk_eq_conj hF, ← e]; exact h2
  have hfo : {ω : orbitRel.Quotient (CosetStabiliser₃ Δ K x) (ElementCosetPair Δ K) | Ψ ω.out ≠ 0}.Finite :=
    hpt.preimage (f := Quotient.out) Quotient.out_injective.injOn
  have e1 := ow_subgroup_eq_index_mul (⊥ : Subgroup (CosetStabiliser₃ Δ K x)) hinv hfo fun _ => inferInstance
  rw [ow_bot_eq_finsum, Subgroup.index_bot] at e1
  have e2 : ∑ᶠ p, Ψ p = ∑ᶠ γ : Δ, F (x⁻¹ * γ * x) := by
    rw [← finsum_mem_eq_finsum_of_eq_zero (Set.range fun γ => ElementCosetPair.mk γ (x : Γ ⧸ K)) Ψ fun a ha => by
      by_contra h'; exact ha ⟨a.g, (hne a h').1.symm⟩]
    rw [finsum_mem_range fun a b e => congrArg ElementCosetPair.g e]
    refine finsum_congr fun γ => ?_
    exact (Qs_of_eq (p := ElementCosetPair.mk γ (x : Γ ⧸ K)) rfl).trans (Ph_mk_eq_conj hF γ x)
  have hc : (Nat.card (CosetStabiliser₃ Δ K x) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  exact mul_left_cancel₀ hc (e1.symm.trans (e2.trans (card_Bs_mul_sum_eq_finsum_conj hF h.f2 x).symm))

theorem _root_.HilbertGaloisRepresentation.trW : TrW := by
  intro Γ _ Δ K F hF h
  refine ⟨fin_C hF h, fun γ hγ => finite_centralizer_orbits_ne_zero hF h hγ, ?_⟩
  obtain ⟨X, hX⟩ := id h.f1
  have : Finite (DoubleCosetQuotient₂ K Δ) := Finite.of_surjective (fun a : X => Quotient.mk (dc K Δ) (a : Γ)) (by
    intro d
    induction d using Quotient.inductionOn with
    | h x =>
      obtain ⟨γ, hγ, a, ha, b, hb, e⟩ := hX x
      exact ⟨⟨a, ha⟩, Quotient.sound ⟨γ⁻¹, inv_mem hγ, b⁻¹, inv_mem hb, by rw [e]; group⟩⟩)
  have := Fintype.ofFinite (DoubleCosetQuotient₂ K Δ)
  rw [trace_complexHeckeOperator_eq_sum_doubleCosets hF]
  simp_rw [← term_d hF h]
  rw [← finsum_eq_sum_of_fintype, ← ow_eq_finsum_doubleCoset hF h]
  refine ow_eq_finsum_centralizer hF h (fun c : ConjClasses Δ => (c.out : Δ)) ?_ ?_
  · intro γ
    have e : ConjClasses.mk γ = ConjClasses.mk ((ConjClasses.mk γ).out : Δ) := (Quotient.out_eq _).symm
    obtain ⟨t, ht⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 e)
    exact ⟨ConjClasses.mk γ, t, ht⟩
  · intro i j t ht
    have e : ConjClasses.mk (j.out : Δ) = ConjClasses.mk (i.out : Δ) :=
      ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨t, ht⟩)
    exact ((Quotient.out_eq j).symm.trans (e.trans (Quotient.out_eq i))).symm
end HilbertGaloisRepresentation.WeightedOrbitSums
end
end
