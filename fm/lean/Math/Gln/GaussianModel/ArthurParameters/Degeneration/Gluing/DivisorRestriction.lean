import Gln.GaussianModel.ArthurParameters.Degeneration.Gluing.Covering
import Gln.GaussianModel.ArthurParameters.Degeneration.Cone.InnerSolution

noncomputable section
namespace ArthurParameters.Cut.Glue
open RamanujanBound Variety Carrier Covering Stack TensorProduct
open Test (twist)
variable {k : Type} [Field k] {X : Variety k} [X.Integral] {Γ H : Type} [Group Γ] [AddCommGroup H] [Module ℂ H] {C : X.Covering Γ}
  {T : Bool → Cone k} {𝒦 : Carrier C T} {R : 𝒦.Rees} [G : Fact R.Good] {ρ : Representation ℂ Γ H} {c : 𝒦.Sites} (S : R.Special c) {V : R.M.Mod}
  {y : R.M.Point} {t : (covering R).Test ρ}

variable (c) in
def weight (g : 𝒦.Deg) : Module.End ℂ (T c.1).K := (T c.1).shift ((𝒦.chart c.2).deg g.1) (g.2 c)

theorem subset_dom (f : H) : R.D c ⊆ (covering R).dom ρ fun _ => f := fun y h =>
  ⟨(covering_Z R).ge (.inl ⟨c, h⟩), fun y' l => by
    rw [show (covering R).move y y' = 1 from (move_of_mem (l h)).trans (sheet_of_mem h), map_one]; rfl⟩

omit [X.Integral] G in
theorem cls_ext {B : Type*} [AddCommGroup B] [Module ℂ B] {φ ψ : (T c.1).K ⊗[ℂ] H →ₗ[ℂ] B}
    (h : ∀ V : R.M.Mod, V.IsCoherentSupportedIn (R.D c) → ∀ f, φ (S.cls V ⊗ₜ f) = ψ (S.cls V ⊗ₜ f)) (t) : φ t = ψ t :=
  LinearMap.congr_fun (TensorProduct.ext (LinearMap.ext_on S.span (Set.forall_mem_image.2 fun V o => LinearMap.ext (h V o)))) t

variable (ρ) in
theorem exists_inc : ∃ φ : (T c.1).K ⊗[ℂ] H →ₗ[ℂ] (covering R).Test ρ, ∀ V : R.M.Mod, V.IsCoherentSupportedIn (R.D c) → ∀ f, φ (S.cls V ⊗ₜ f) = (covering R).of ρ (fun _ => f) V := by
  have (V : R.M.Mod) (o : V.IsCoherentSupportedIn (R.D c)) : ∃ l : H →ₗ[ℂ] (covering R).Test ρ, ∀ f, l f = (covering R).of ρ (fun _ => f) V :=
    ⟨⟨⟨_, fun a b => of_add (o.mono (subset_dom a)) (o.mono (subset_dom b))⟩, fun a f => of_smul (o.mono (subset_dom f)) a⟩, fun _ => rfl⟩
  choose! l e using this
  obtain ⟨φ, h⟩ := S.universal (l := l) (.of_ext (fun V n => LinearMap.ext fun f => (e V (.of_null n) f).trans (of_null n))
    fun U V W o x => LinearMap.ext fun f => by
      rw [LinearMap.add_apply, e _ o, e _ (o.left x), e _ (o.right x), (isAdditive_of ..).ext (o.mono (subset_dom f)) x])
  exact ⟨lift φ, fun V o f => by rw [lift.tmul, h V o, e V o]⟩

variable (ρ) in
def inc : (T c.1).K ⊗[ℂ] H →ₗ[ℂ] (covering R).Test ρ := (exists_inc ρ S).choose

theorem inc_cls (o : V.IsCoherentSupportedIn (R.D c)) (f : H) : inc ρ S (S.cls V ⊗ₜ f) = (covering R).of ρ (fun _ => f) V := (exists_inc ρ S).choose_spec V o f

theorem inc_mem (u) : inc ρ S u ∈ supported _ ρ (R.D c) := (Submodule.Quotient.mk_eq_zero _).1 <|
  cls_ext S (φ := (supported _ ρ (R.D c)).mkQ ∘ₗ inc ρ S) (ψ := 0) (fun _ o f => by
    simpa [inc_cls S o] using of_mem_on (o.mono (subset_dom f)) o.2) u

variable (ρ) in
def res : (covering R).Test ρ →ₗ[ℂ] (T c.1).K ⊗[ℂ] H :=
  Test.lift fun y V => TensorProduct.mk ℂ _ H (special S.cls (R.form c) V) ∘ₗ ρ (sheet R c y)⁻¹

theorem res_symbol (z : y ∈ (covering R).Z) (o : V.Over y) (m : H) :
    res ρ S ((covering R).symbol ρ y V m) = special S.cls (R.form c) V ⊗ₜ ρ (sheet R c y)⁻¹ m := by
  have a := isAdditive_special (s := R.form c) S.additive
  refine Test.lift_symbol (fun f => ⟨fun _ _ n => by simp [a.null n], fun u v _ o i e s => by
    simp [a.exact u v (o.on.mono (Set.subset_univ _)) i e s, add_tmul], fun {y y' V} d l o => ?_⟩) z o m
  by_cases! h : ∃ w ∈ R.D c, y' ≤ w
  · obtain ⟨w, h, l'⟩ := h
    have := move_sheet ((covering_Z R).le d.1) l l' h
    refine congrArg (_ ⊗ₜ[ℂ] ·) ?_
    rw [← this, d.2 _ l, ← Module.End.mul_apply, ← map_mul, mul_inv_rev]
    exact congrArg (ρ · _) (inv_mul_cancel_right ..)
  simp [special_eq_zero (s := R.form c) S.additive (o.on.mono fun w l m => h w m l)]

theorem res_eq_zero (h : t ∈ supported _ ρ (R.D c)ᶜ) : res ρ S t = 0 := by
  refine on_le (P := (res ρ S).ker) (fun f V o s => (isAdditive_of ..).mem o (res ρ S).ker.toAddSubgroup fun y m g => ?_) h
  change res ρ S _ = 0
  rw [of_eq_symbol (o.2 m) (y.over.twist g), res_symbol S (o.2 m).1 (y.over.twist g),
    special_eq_zero (s := R.form c) S.additive ((y.over.twist g).on.mono fun _ l => s (mem_supp_of_le m l)), zero_tmul]

theorem res_inc (u) : res ρ S (inc ρ S u) = ((T c.1).shift 0 (-1) - 1).rTensor H u := by
  refine cls_ext S (φ := res ρ S ∘ₗ inc ρ S) (fun V o f => ?_) u
  have : res ρ S ((covering R).of ρ (fun _ => f) V) = special S.cls (R.form c) V ⊗ₜ f :=
    (((isAdditive_of ..).mono (subset_dom f)).map (res ρ S)).eq
      (((isAdditive_special (s := R.form c) S.additive).mono (Set.subset_univ _)).map ((TensorProduct.mk ℂ _ H).flip f)) o fun y m g => by
      have d := subset_dom (ρ := ρ) f (o.2 m)
      simp [of_eq_symbol d (y.over.twist g), res_symbol S d.1 (y.over.twist g), sheet_of_mem (o.2 m)]
  rw [LinearMap.comp_apply, inc_cls S o, this, special_of_on (s := R.form c) S.additive o, S.twist _ o]
  change (weight c (0, -Pi.single c 1) _ - _) ⊗ₜ f = _
  simp [weight, sub_tmul]

theorem res_twist (g : 𝒦.Deg) (t : (covering R).Test ρ) : res ρ S (twist g t) = (weight c g).rTensor H (res ρ S t) := by
  refine Test.symbol_induction (by simp) (by simp +contextual) (fun y z V o m => ?_) t
  rw [twist_symbol z o, res_symbol S z o, res_symbol S z (o.twist _), special_twist (s := R.form c) S.additive o.on.1, LinearMap.rTensor_tmul,
    special, special, S.twist _ (on_coker_mul o.on.1 (R.form c)), S.twist _ (on_ker_mul o.on.1 (R.form c)), map_sub]
  rfl

theorem res_inc_ne {d : 𝒦.Sites} (S' : R.Special d) (n : d ≠ c) (u) : res ρ S (inc ρ S' u) = 0 :=
  res_eq_zero S (on_mono (fun _ _ a b => n (G.out.apart a b)) (inc_mem S' u))

theorem eq_zero_of_res (dual : ∀ i, (T i).Dual) [C.Smooth] (S : ∀ c, R.Special c) (z : ((covering R).hom (inclusion R)).pull t = 0)
    (h : ∀ c, res ρ (S c) t = 0) : t = 0 := by
  let Φ : (∀ c : 𝒦.Sites, (T c.1).K ⊗[ℂ] H) →ₗ[ℂ] (covering R).Test ρ := LinearMap.lsum ℂ _ ℂ fun c => inc ρ (S c)
  obtain ⟨u, rfl⟩ : t ∈ Φ.range := by
    refine on_le (fun f V o s => (isAdditive_of ..).mem o Φ.range.toAddSubgroup fun y m g => ?_) (supported_of_pull z)
    obtain ⟨c, d⟩ : ∃ c, y ∈ R.D c := by
      by_contra! n
      exact (y.isPrime.mul_le.1 (s m)).elim y.relevant fun m => all_notMem.2 n (m (Ideal.mem_span_singleton_self _))
    have v := y.over.twist g
    exact ⟨Pi.single c ((S c).cls (y.sheaf.twist g) ⊗ₜ f y), by
      rw [LinearMap.lsum_piSingle, inc_cls _ (v.on.mono fun _ l => l d), of_eq_symbol (o.2 m) v, of_eq_symbol (subset_dom _ d) v]⟩
  obtain rfl : u = 0 := funext fun c => (dual c.1).eq_zero <| by
    rw [← h c, ← res_inc (ρ := ρ) (S c)]
    simp only [Φ, LinearMap.lsum_apply, LinearMap.sum_apply, map_sum]
    exact (Fintype.sum_eq_single c fun d n => res_inc_ne (S c) (S d) n _).symm
  exact map_zero Φ

end ArthurParameters.Cut.Glue
