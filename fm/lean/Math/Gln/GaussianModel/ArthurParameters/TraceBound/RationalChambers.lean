import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LatticeCount
import Gln.GaussianModel.ArthurParameters.Satake.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Chevalley
open scoped MatrixGroups
variable {ι n O K H : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing O] [Field K] [Algebra O K] [AddCommGroup H] [Module ℂ H]
  {C : Cartan ι} (G : Chevalley C n) (D : Disc O K) (s : C.Node)

abbrev Chamber := G.points K ⧸ (G.I D).subgroupOf (G.points K)

def rationalAffineRootSL2 : SL(2, O) →* G.points K := (G.affineRootSL2 D s.aff).codRestrict _ fun m => (G.scheme_eq_points (R := K)).le (G.affineRootSL2_mem_scheme D _ m)

theorem coe_panel_eq_affSL (m) : (rationalAffineRootSL2 G D s m).1 = G.affineRootSL2 D s.aff m := rfl

variable {G D}

def Near (x y : Chamber G D) : Prop := ∃ (g : G.points K) (h : _), x = g ∧ y = ↑(g * rationalAffineRootSL2 G D s h)

variable {s}

theorem Near.symm {x y : Chamber G D} : Near s x y → Near s y x := fun ⟨_, h, p, q⟩ => ⟨_, h⁻¹, q, by simpa⟩
theorem Near.smul {x y : Chamber G D} (γ : G.points K) : Near s x y → Near s (γ • x) (γ • y) := fun ⟨g, h, p, q⟩ => ⟨γ * g, h, by simp [p, q, mul_assoc]⟩

theorem near_iff {g : G.points K} {y : Chamber G D} : Near s g y ↔ ∃ h, y = ↑(g * rationalAffineRootSL2 G D s h) := by
  refine ⟨?_, fun ⟨h, e⟩ => ⟨g, h, rfl, e⟩⟩
  rintro ⟨g', h, p, rfl⟩
  obtain ⟨i, rfl⟩ := mul_left_surjective g g'
  obtain ⟨h', j, m, e⟩ := G.exists_affineRootSL2_mul_iwahori D s (i := i) (by simpa [QuotientGroup.eq, Subgroup.mem_subgroupOf] using p) h
  exact ⟨h', .symm (by simpa [QuotientGroup.eq, Subgroup.mem_subgroupOf, coe_panel_eq_affSL, mul_assoc, e])⟩

theorem chamber_mul_panel_eq_iff_dvd {g : G.points K} {a b} : (↑(g * rationalAffineRootSL2 G D s a) : Chamber G D) = ↑(g * rationalAffineRootSL2 G D s b) ↔ D.t ∣ a 0 0 * b 1 0 - a 1 0 * b 0 0 := by
  rw [QuotientGroup.eq, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul, Subgroup.mem_subgroupOf, coe_panel_eq_affSL, affineRootSL2_mem_iwahori_iff, SL2.mul_apply]
  simp [Matrix.adjugate_fin_two, neg_add_eq_sub]

def toward : Option O → SL(2, O)
  | none => 1
  | some a => SL2.upper a * SL2.weyl

variable [D.IsField]

theorem bijOn_chamber_panel_near {J : Type} {a : J → O} (h : Function.Bijective (D.res ∘ a)) (g : G.points K) :
    Set.BijOn (fun c : Option J => (↑(g * rationalAffineRootSL2 G D s (toward (c.map a))) : Chamber G D)) .univ {y | Near s g y} := by
  have one : ¬D.t ∣ 1 := mt isUnit_of_dvd_one Disc.IsField.not_isUnit
  refine ⟨fun _ _ => ⟨_, _, rfl, rfl⟩, ?_, fun y near => ?_⟩
  · rintro (_ | i) - (_ | j) - <;> simp only [chamber_mul_panel_eq_iff_dvd] <;> simp [toward, one]
    exact fun e => h.1 (by simpa [sub_eq_zero] using D.res_eq_zero.2 e)
  obtain ⟨m, rfl⟩ := near_iff.1 near
  by_cases e : D.t ∣ m 1 0
  · exact ⟨none, trivial, chamber_mul_panel_eq_iff_dvd.2 (by simpa [toward])⟩
  obtain ⟨c, e⟩ := (D.isUnit_iff.2 e).dvd (a := m 0 0)
  obtain ⟨j, f⟩ := h.2 (D.res c)
  exact ⟨some j, trivial, chamber_mul_panel_eq_iff_dvd.2 (D.res_eq_zero.1 (by simp [toward, e, ← f, mul_comm]))⟩

variable [Finite (O ⧸ Ideal.span {D.t})] (s)

theorem finite_near (x : Chamber G D) : {y | Near s x y}.Finite := x.induction_on fun g =>
  (bijOn_chamber_panel_near (s := s) (a := Quotient.out (s := (Ideal.span {D.t}).quotientRel)) (by
    convert Function.bijective_id (α := O ⧸ Ideal.span {D.t}); exact funext Quotient.out_eq) g).image_eq ▸
    (Set.toFinite (α := Option (O ⧸ Ideal.span {D.t})) _).image _

def hop : Module.End ℂ (Chamber G D → H) := .pi fun x => ∑ y ∈ (finite_near s x).toFinset, .proj y

theorem heckeOperator_apply₂ (f : Chamber G D → H) (x) : hop s f x = ∑ y ∈ (finite_near s x).toFinset, f y := by simp [hop]

theorem heckeOperator_eq_sum₂ {J : Type} [Fintype J] {a : J → O} (h : Function.Bijective (D.res ∘ a)) (f : Chamber G D → H) (g : G.points K) :
    hop s f g = ∑ c : Option J, f ↑(g * rationalAffineRootSL2 G D s (toward (c.map a))) := by
  rw [heckeOperator_apply₂, ← finsum_mem_eq_finite_toFinset_sum, ← finsum_mem_eq_of_bijOn _ (bijOn_chamber_panel_near h g) fun _ _ => rfl, finsum_mem_univ, finsum_eq_sum_of_fintype]

variable {Γ : Type} [Group Γ] (τ : Γ →* G.points K) (ρ : Representation ℂ Γ H)

variable (D) in
def equivariant : Submodule ℂ (Chamber G D → H) where
  carrier := {f | ∀ γ x, f (τ γ • x) = ρ γ (f x)}
  add_mem' := by simp +contextual
  zero_mem' := by simp
  smul_mem' := by simp +contextual

def hops : Module.End ℂ (equivariant D τ ρ) := (hop s).restrict fun f h γ x => by
  simp only [heckeOperator_apply₂, map_sum, ← h γ]
  refine (Finset.sum_equiv (MulAction.toPerm (τ γ)) (fun y => ?_) fun _ _ => rfl).symm
  simpa using ⟨(·.smul _), fun h => by simpa using h.smul (τ γ)⁻¹⟩

variable {τ ρ}

theorem isForm_hops {q g} {f : equivariant D τ ρ} (h : Satake.IsForm q g (hop ·) f.1) : Satake.IsForm q g (hops · τ ρ) f := by
  have e {J : Type} {a : J → Module.End ℂ (equivariant D τ ρ)} (b : J → Module.End ℂ _) (h : ∀ j f, (a j f).1 = b j f.1) (l : List J) (f) :
    ((l.map a).prod f).1 = (l.map b).prod f.1 := by induction l <;> simp [*]
  refine ⟨fun i => Subtype.ext (h.fixed i), fun u => Subtype.ext (.trans ?_ (h.eigen u))⟩
  simp only [Satake.around, LinearMap.sum_apply, Submodule.coe_sum]
  exact Finset.sum_congr rfl fun _ _ => (e (fun i => hop (.inl i) - 1) (fun _ _ => rfl) ..).trans (congrArg _ (e (hop ·) (fun _ _ => rfl) ..))

theorem sum_near_chambers_symm {J : Type} [Fintype J] {c : J → Chamber G D} (b : Function.Bijective fun p : Γ × J => τ p.1 • c p.2) {M : Type*} [AddCommMonoid M]
    (T : Chamber G D → Chamber G D → M) (h : ∀ γ x y, T (τ γ • x) (τ γ • y) = T x y) :
    ∑ j, ∑ y ∈ (finite_near s (c j)).toFinset, T (c j) y = ∑ j, ∑ y ∈ (finite_near s (c j)).toFinset, T y (c j) := by
  choose p e using b.2
  have e' (γ j) : p (τ γ • c j) = (γ, j) := b.1 (e _)
  let i (x : Σ _ : J, Chamber G D) : Σ _ : J, Chamber G D := ⟨(p x.2).2, τ (p x.2).1⁻¹ • c x.1⟩
  have mem (x : Σ _ : J, Chamber G D) (h : Near s (c x.1) x.2) : Near s (c (i x).1) (i x).2 := by
    simpa [i] using (cast (congrArg _ (e x.2).symm) h).symm.smul (τ (p x.2).1⁻¹)
  have inv (x) : i (i x) = x := by simp only [i, e', inv_inv, e]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' i i (by simpa using mem) (by simpa using mem) (fun x _ => inv x) (fun x _ => inv x) fun x _ => .trans ?_ (h (p x.2).1 ..)
  simp [i, e]

end ArthurParameters.Bound
