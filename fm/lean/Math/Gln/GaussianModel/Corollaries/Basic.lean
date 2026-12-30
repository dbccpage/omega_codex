import Gln.GaussianModel.Corollaries.Claims
import Gln.GaussianModel.FormsAsCovers.Correspondence.Irreducible

noncomputable section

namespace ModelCorollaries.Statement

open GaussianFoundations Filter Topology LanglandsGroupTheory Matrix
open GaussianFoundations.Ideles (Place)
open AutomorphicGLn.Statement (ResidueFieldSize Forms RationalCuspForms AllForms AllSatisfyClassicalTheorems IsImaginaryQuadratic)
open Automorphic (IsChar)

variable (E : Type) [Field E] [NumberField E]

def Forward : Prop := ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n E, FormsAsCovers.Statement.IsCover f

def ConverseForms : Prop := ∀ ⦃L : Lin⦄ [World L] [Integers.Large L] ⦃Θ : Integers.Theta L⦄, Equipped L →
  ∀ ⦃k : Type⦄ [Field k] [NumberField k] [IsImaginaryQuadratic k] ⦃F : Forms k⦄, F.SatisfiesClassicalTheorems → ∀ ⦃α : Place k → Multiset ℂ⦄, Represents Θ α →
    ∃ l : Multiset F.Form, (∀ σ ∈ l, Represents Θ (F.α σ)) ∧ ∀ᶠ v in cofinite, α v = l.bind (F.α · v)

def ConverseRational : Prop := ∀ ⦃L : Lin⦄ [World L] [Integers.Large L] ⦃Θ : Integers.Theta L⦄, Equipped L →
  ∀ ⦃Q : RationalCuspForms⦄ ⦃F : AllForms⦄, AllSatisfyClassicalTheorems Q F → ∀ ⦃α : Place ℚ → Multiset ℂ⦄, Represents Θ α →
    ∃ l : Multiset Q.Form, (∀ π ∈ l, Represents Θ fun p : Place ℚ => Q.α π (ResidueFieldSize p)) ∧ ∀ᶠ p in cofinite, α p = Q.params l (ResidueFieldSize p)

def Converse : Prop := ∀ ⦃L : Lin⦄ [World L] [Integers.Large L] ⦃Θ : Integers.Theta L⦄, Equipped L → ∀ ⦃α : Place E → Multiset ℂ⦄, Represents Θ α →
  ∃ l : Multiset (CuspFormAnyRank E), ∀ᶠ v in cofinite, α v = l.bind (·.params v)

variable {E} in
def HasEquation (α : Place E → Multiset ℂ) : Prop := ∃ N β μ q ξ, (∀ᶠ v in cofinite, β v = α v) ∧ IsCompleted N β μ q ξ

def Equations : Prop := ∀ ⦃L : Lin⦄ [World L] [Integers.Large L] ⦃Θ : Integers.Theta L⦄, Equipped L → ∀ ⦃α : Place E → Multiset ℂ⦄, Represents Θ α →
  HasEquation α

variable {E}

structure InHalfPlane (S : Finset (Place E)) (α : Place E → Multiset ℂ) (f : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re → HasProd (fun v : {v // v ∉ S} => factor v.1 (α v) s) (f s)
  meromorphic (s : ℂ) : 0 < s.re → MeromorphicAt f s
  analytic (s : ℂ) : 0 < s.re → s.re ≠ 1 → AnalyticAt ℂ f s
  zeros (s : ℂ) : 0 < s.re → 0 < meromorphicOrderAt f s → s.re = 1 / 2

instance compactSpace_unitary (n : ℕ) : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.1 <|
  (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary fun _ u i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary u i j)

section

variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ} (ρ : Rep G n)

def mat : G →* Matrix (Fin n) (Fin n) ℂ := (Submonoid.subtype _).comp ρ.1

theorem mat_apply (g) : mat ρ g = (ρ g).1 := rfl

theorem mat_inv (g) : mat ρ g⁻¹ = (mat ρ g)ᴴ := congrArg Subtype.val (map_inv ρ g)

theorem isChar_mat : IsChar n fun g => (ρ g).1.trace := ⟨mat ρ, continuous_subtype_val.comp ρ.2, fun g => (ρ g).2, fun _ => rfl⟩

theorem card_roots (A : Matrix (Fin n) (Fin n) ℂ) : A.charpoly.roots.card = n := by simp [← (IsAlgClosed.splits _).natDegree_eq_card_roots]

end

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z} {Λ : Labels K E} {n d : ℕ} {ρ : Rep Λ.group n} {σ : Rep Λ.group d}
  {α β : Place E → Multiset ℂ}

theorem Corresponds.congr (h : Corresponds Λ ρ α) (e : ∀ᶠ v in cofinite, α v = β v) : Corresponds Λ ρ β :=
  (h.and e).mono fun _ h => ⟨h.1.1, fun u f => (h.1.2 u f).trans h.2⟩

theorem Corresponds.unique (h : Corresponds Λ ρ α) (k : Corresponds Λ ρ β) : ∀ᶠ v in cofinite, α v = β v :=
  (h.and k).mono fun _ ⟨⟨⟨u, f⟩, p⟩, _, q⟩ => (p u f).symm.trans (q u f)

theorem Corresponds.card (h : Corresponds Λ ρ α) : ∀ᶠ v in cofinite, (α v).card = n := h.mono fun _ ⟨⟨u, f⟩, e⟩ => e u f ▸ card_roots _

theorem Corresponds.represents (h : Corresponds Λ ρ α) : Represents Θ α := ⟨Z, K, Λ, n, ρ, h.mono fun _ => And.right⟩

variable [Integers.Large L]

theorem exists_corresponds (ρ : Rep Λ.group n) : ∃ α, Corresponds Λ ρ α := by
  obtain ⟨α, -, e⟩ := FormsAsCovers.Close.exists_represents Λ (isChar_mat ρ)
  exact ⟨α, Λ.eventually_exists.and (e.mono fun v e u f => Motives.Arithmetic.eq_of_power_sums fun j =>
    (LanglandsGroupTheory.Forms.trace_pow (mat ρ) u j).symm.trans (e u f j))⟩

theorem chebotarev {f f' : Λ.group → ℂ} (p : IsChar n f) (q : IsChar d f') (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → f u = f' u) (z) : f z = f' z := by
  have frob : ∀ᶠ p in cofinite, ∀ u : Λ.group, IsFrobenius K p u → f u = f' u := by
    filter_upwards [Λ.eventually_prime, Maass.Legs.eventually_primesAbove.2 h] with p prime good u fr
    obtain ⟨v, m, mem, w, e, f⟩ := prime u fr
    obtain rfl : w = u := Subtype.ext (by rw [e, Nat.dvd_one.1 ((mem 1).1 (by simp)), pow_one])
    exact good v m w f
  obtain ⟨ρ, c, u, t⟩ := p
  obtain ⟨σ, c', u', t'⟩ := q
  let κ := ContinuousMonoidHom.prod (⟨ρ.codRestrict _ u, c.subtype_mk _⟩ : Rep Λ.group n) (⟨σ.codRestrict _ u', c'.subtype_mk _⟩ : Rep Λ.group d)
  let C := {x : unitaryGroup (Fin n) ℂ × unitaryGroup (Fin d) ℂ | x.1.1.trace = x.2.1.trace}
  have mem z : κ z ∈ C ↔ f z = f' z := by rw [← t, ← t']; rfl
  have closed : IsClosed C := isClosed_eq (by fun_prop) (by fun_prop)
  by_contra ne
  obtain ⟨A, a, B, b, sub⟩ := mem_nhds_prod_iff.1 (continuous_mul.tendsto' (κ z, 1) _ (mul_one _) (closed.isOpen_compl.mem_nhds (mt (mem z).1 ne)))
  obtain ⟨k, back, y, near, m⟩ := (((mapClusterPt_one_atTop_pow (κ ⟨_, RayClassTheory.real_mem Λ.isOpen 1⟩)).frequently b).and_eventually
    (dense_in_subgroup Λ.isOpen frob (κ.continuous.tendsto z a))).exists
  rw [← mem, map_mul, map_pow] at m
  exact @sub (_, _) ⟨near, back⟩ m

theorem Corresponds.trace_eq (h : Corresponds Λ ρ α) (k : Corresponds Λ σ β) (e : ∀ᶠ v in cofinite, (α v).sum = (β v).sum) :
    ∀ g, (ρ g).1.trace = (σ g).1.trace := chebotarev (isChar_mat ρ) (isChar_mat σ) <| by
  filter_upwards [h, k, e] with v h k e u f
  rw [trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, h.2 u f, k.2 u f, e]

end ModelCorollaries.Statement
