import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.AlgebraicWeights
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.KappaSymmetry
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

variable (𝔈) in
def lop : Filter (Pt K × Chars G ℂ_[p]) :=
  atTop.bind fun c : ℤ => S.far 𝔈 ℂ_[p] ⊓ 𝓟 {y | IsAlg y.1.χ ∧ integerWeights y.1.χ = fun σ => if side σ = s then c else -c}

theorem lop_le_far : lop 𝔈 s S ≤ S.far 𝔈 ℂ_[p] := bind_le (.of_forall fun _ => inf_le_left)

theorem eventually_lop_isAlg_wts_bounds (c : ℤ) : ∀ᶠ y in lop 𝔈 s S, IsAlg y.1.χ ∧ (∀ σ ∈ cmType K s, c ≤ integerWeights y.1.χ σ) ∧ ∀ σ ∈ cmType K (!s), integerWeights y.1.χ σ + c ≤ 0 := by
  refine eventually_bind.2 <| (eventually_ge_atTop c).mono fun d le => eventually_inf_principal.2 <| .of_forall fun y h => ⟨h.1, fun σ m => ?_, fun σ m => ?_⟩
  · have : side σ = s := by simpa [cmType] using m
    simp [h.2, this, le]
  · have : side σ = !s := by simpa [cmType] using m
    simp [h.2, this, le]

variable (ι : Λ →+* ℂ_[p]) {x x' : E.𝔸 Λ} {v v' : Pt K × Chars G ℂ_[p] → ℂ_[p]}

variable (𝔈 x v) in
def Has : Prop := x.IsOver ∧ ∀ᶠ y in lop 𝔈 s S, E.val ι x y.2 = v y

variable {s S ι}

theorem of_near {P : Chars G ℂ_[p] → Prop} (h : ∀ᶠ χ in E.near ℂ_[p], P χ) : ∀ᶠ y in lop 𝔈 s S, P y.2 := lop_le_far s S (S.of_near h)

theorem Has.congr (h : Has 𝔈 s S ι x v) (e : x = x') (k : v =ᶠ[lop 𝔈 s S] v') : Has 𝔈 s S ι x' v' := e ▸ ⟨h.1, (h.2.and k).mono fun _ h => h.1.trans h.2⟩

variable (hι : IsPoint ι)
include hι

theorem Has.one : Has 𝔈 s S ι 1 1 := ⟨by simpa using Bdry.isOver_algebraMap (I := E.I Λ) (T := E.T Λ) 1, of_near (E.val_one hι)⟩

theorem Has.mul (h : Has 𝔈 s S ι x v) (k : Has 𝔈 s S ι x' v') : Has 𝔈 s S ι (x * x') (v * v') :=
  ⟨h.1.mul k.1, by filter_upwards [h.2, k.2, of_near (E.val_mul hι h.1 k.1)] with y a b c; rw [c, a, b]; rfl⟩

theorem Has.inv (h : Has 𝔈 s S ι x v) (e : x * x' = 1) : Has 𝔈 s S ι x' v⁻¹ := by
  have o := h.1.of_mul_eq_one e
  refine ⟨o, ?_⟩
  filter_upwards [h.2, of_near (E.val_one hι), of_near (E.val_mul hι h.1 o)] with y a b c
  rw [e, a, b] at c
  exact eq_inv_of_mul_eq_one_right c.symm

theorem has_tsum_of_wsum_bounded_poles {I : Type} {D : I → Λ} {u : I → E.𝔸 Λ} {r : ℕ} (o : ∀ i, (u i).Over r r) (h : HasAdicSumModPowers (fun i => D i • u i) x) :
    Has 𝔈 s S ι x fun y => ∑' i, ι (D i) * E.val ι (u i) y.2 := by
  have e (i) : D i • u i = algebraMap (ArtinSoluble.Iwasawa Λ G) _ (algebraMap Λ _ (D i)) * u i := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Λ (ArtinSoluble.Iwasawa Λ G) (E.𝔸 Λ)]
  have o' (i) : (D i • u i).Over r r := e i ▸ (o i).smul _
  have os (t : Finset I) : (∑ i ∈ t, D i • u i).Over r r := Finset.sum_induction _ (Bdry.Over r r) (fun _ _ => .add) Bdry.over_zero fun i _ => o' i
  have l : An.IsWeakAdicLimit atTop (fun t : Finset I => ∑ i ∈ t, D i • u i) x := h
  refine ⟨(l.isOver (.of_forall os)).isOver, ?_⟩
  filter_upwards [of_near (E.eventually_conv hι r), of_near (An.tendsto_val_of_isWeakAdicLimit ℂ_[p] E hι r)] with y c w
  refine (HasSum.tsum_eq (L := .unconditional I) ((w _ _ _ _ l (.of_forall os)).congr fun t => (c.val_sum t fun i _ => o' i).trans (Finset.sum_congr rfl fun i _ => ?_))).symm
  rw [e, c.val_mul (Bdry.over_algebraMap (m := 0) _) (o i), c.val_algebraMap, ev_algebraMap (p := p)]; rfl

theorem Has.eq (inj : Injective ι) (hS : S.IsUniv) (h : Has 𝔈 s S ι x v) (k : Has 𝔈 s S ι x' v) : x = x' := by
  have : ∀ᶠ y in lop 𝔈 s S, E.val ι (x - x') y.2 = 0 := by
    filter_upwards [h.2, k.2, of_near (E.val_sub hι h.1 k.1)] with y a b c; rw [c, a, b, sub_self]
  obtain ⟨c, this⟩ := (eventually_bind.1 this).exists
  obtain ⟨δ, hδ⟩ := hS.exists_character_weights_eq fun σ => if side σ = s then c else -c
  obtain ⟨z, l⟩ := hS.exists_tendsto 𝔈
  refine sub_eq_zero.1 <| E.eq_zero hι z inj (h.1.sub k.1) δ fun ξ k => (tendsto_id.const_mul_atTop' two_pos).frequently
    ((eventually_inf_principal.1 ((l (δ * ξ)).eventually (eventually_inf_principal.1 this))).mono fun n a => ?_).frequently
  have w := hδ ξ k z (2 * n)
  exact a w.1 w

variable (𝔈 s S) in
def graph : Subgroup ((E.𝔸 Λ)ˣ × (Pt K × Chars G ℂ_[p] → ℂ_[p]ˣ)) where
  carrier := {u | Has 𝔈 s S ι u.1.val fun y => u.2 y}
  one_mem' := Has.one hι
  mul_mem' h k := Has.mul hι h k
  inv_mem' {u} h := (Has.inv hι h u.1.mul_inv).congr rfl (.of_forall fun y => by simp)

end ArtinAllFields.EF.Op.KappaSymmetry
