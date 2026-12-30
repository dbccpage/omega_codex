import Gln.GaussianModel.ArthurParameters.Degeneration.Gluing.DivisorRestriction

noncomputable section
namespace ArthurParameters.Cut.Glue
open RamanujanBound Variety Carrier Covering Stack TensorProduct
open Test (twist chern)
variable {k : Type} [Field k] {X : Variety k} [X.Integral] [X.Projective] {Γ H : Type} [Group Γ] [AddCommGroup H] [Module ℂ H] {C : X.Covering Γ}
  [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T} (R : 𝒦.Rees) [G : Fact R.Good] (x : ∀ i, (T i).EigenvectorSplitting) (ρ : Representation ℂ Γ H)
  {c d : 𝒦.Sites}
set_option linter.unusedSectionVars false

theorem map_sub_pow {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module ℂ A] [Module ℂ B] (φ : A →ₗ[ℂ] B) {u : Module.End ℂ A} {v : Module.End ℂ B}
    (h : ∀ t, φ (u t) = v (φ t)) (i : ℕ) (t : A) : φ (((u - 1) ^ i) t) = ((v - 1) ^ i) (φ t) := map_end_pow φ (by simp [h]) i t

def above (c : 𝒦.Sites) : Set R.M.Point := {y | ∃ x ∈ (𝒦.chart c.2).core, ∃ w, R.Over w x ∧ w ≤ y}

def up (x : X.Point) : R.M.Point := (G.out.up x).choose

theorem over_up (x : X.Point) : R.Over (up R x) x := (G.out.up x).choose_spec

def extension (c : 𝒦.Sites) (f : H) : (covering R).Test ρ := (x c.1).x.sum fun a n => n • twist ((0, Pi.single c (a.2 + 1)) : 𝒦.Deg)
  ((covering R).gen ρ (up R ((𝒦.chart c.2).pt ((T c.1).point a.1))) (ρ (𝒦.sheet c.2 ((𝒦.chart c.2).pt ((T c.1).point a.1))) f))

variable {R x ρ}

theorem twist_part (g : 𝒦.Deg) (t : ((covering R).comap (inclusion R)).Test ρ) : twist g t = twist ((down R).deg g.1) t := by
  have (n : 𝒦.Sites → ℤ) : ((0, n) : 𝒦.Deg) ∈ fixing t := by
    refine Set.mem_of_eq_of_mem (?_ : _ = ∑ c, -n c • ((0, -Pi.single c 1) : 𝒦.Deg)) (sum_mem (S := fixing t) fun c _ => zsmul_mem (S := AddSubgroup (part R).G)
      (mem_fixing (X := part R) ⟨_, R.t c, R.t_mem c⟩ fun y _ m => off_inclusion R y c ((mem_inclusion R).2 m)) _)
    exact Prod.ext (by simp [Prod.fst_sum]) (funext fun c => by simp [Prod.snd_sum, Pi.single_apply])
  rw [← show twist _ t = t from this (R.low g.1 - g.2), twist_twist, show twist _ t = t from this _]
  exact congrArg (twist · t) (show g + (0, R.low g.1 - g.2) = (g.1, R.low g.1) by ext <;> simp)

theorem pull_weight (n : 𝒦.Sites → ℤ) (t : (covering R).Test ρ) :
    ((covering R).hom (inclusion R)).pull (twist ((0, n) : 𝒦.Deg) t) = ((covering R).hom (inclusion R)).pull t := by
  rw [Stack.pull_twist]
  exact (twist_part (0, n) _).trans (by rw [map_zero, Stack.twist_zero]; rfl)

theorem pt_mem_core {y : (T c.1).stack.Point} (h : ∀ l, (T c.1).π l ∈ y.ideal) : (𝒦.chart c.2).pt ((T c.1).point y) ∈ (𝒦.chart c.2).core :=
  ⟨_, Ideal.span_le.2 (Set.range_subset_iff.2 h), rfl⟩

theorem pull_extension (f : H) : ((covering R).hom (inclusion R)).pull (extension R x ρ c f) = (toBase R).pull (𝒦.cycle x ρ c.2 f) := by
  simp only [extension, cycle, map_finsuppSum, map_smul, pull_weight, pull_over ρ (over_up R _)]

theorem extension_mem (f : H) : extension R x ρ c f ∈ supported _ ρ (above R c) :=
  sum_mem fun a m => Submodule.smul_mem _ _ (twist_mem_on _ (gen_mem_on (S := above R c) (fun _ l => ⟨_, pt_mem_core ((x _).x_le a m), _, over_up R _, l⟩) _))

theorem res_gen (S : R.Special c) {y : X.Point} (z : y ∈ C.Z) (m : H) :
    res ρ S ((covering R).gen ρ (up R y) m) = S.cls (Mod.coker ((up R y).sheaf.mul (R.form c))) ⊗ₜ ρ (𝒦.sheet c.2 y)⁻¹ m := by
  have o := over_up R y
  rw [gen, res_symbol S ((covering_Z R).ge (.inr ⟨y, z, o⟩)) (Point.over _), sheet_of_over o, special_sheaf (s := R.form c) S.additive (o.off c)]

theorem res_extension (S : R.Special c) (f : H) : res ρ S (extension R x ρ c f) = (∑ d ∈ (x c.1).weights, (x c.1).part d) ⊗ₜ f := by
  simp only [(x _).sum_part, extension, Finsupp.sum, map_sum, sum_tmul]
  refine Finset.sum_congr rfl fun a m => ?_
  have h := (x _).x_le a m
  rw [map_smul, res_twist, res_gen S (𝒦.core_subset _ (pt_mem_core h)), S.core h (over_up R _), Representation.inv_self_apply, LinearMap.rTensor_tmul]
  change _ • ((weight c _ * (T c.1).shift 0 (-1)) _ ⊗ₜ f) = (_ • (T c.1).shift 0 a.2 _) ⊗ₜ f
  rw [weight, Cone.shift_mul]
  simp [smul_tmul']

theorem res_sum_extension (S : R.Special c) (f : 𝒦.Site c.1 → H) :
    res ρ S (∑ d, extension R x ρ ⟨c.1, d⟩ (f d)) = (∑ d ∈ (x c.1).weights, (x c.1).part d) ⊗ₜ f c.2 := by
  rw [map_sum, Fintype.sum_eq_single c.2, res_extension]
  refine fun d ne => res_eq_zero _ (on_mono (fun y _ ⟨w, h, _, o, l⟩ m => ?_) (extension_mem _))
  obtain ⟨w', h', l⟩ := G.out.meets o l m
  exact Set.disjoint_left.1 (𝒦.disjoint _ ne) (G.out.closed ⟨_, d⟩ l h) h'

theorem pairing_weight {y} (h : y ∈ (T c.1).probes) (n : 𝒦.Sites → ℤ) (u : (T c.1).K ⊗[ℂ] H) :
    (T c.1).pairing y ((weight c (0, n)).rTensor H u) = (T c.1).pairing y u :=
  u.inductionOn (by simp [weight, Cone.degree_shift h]) (by simp +contextual)

theorem pairing_extension (S : R.Special c) {y} (h : y ∈ (T c.1).probes) (f : H) : (T c.1).pairing y (res ρ S (extension R x ρ d f)) =
    ρ (𝒦.sheet c.2 ((𝒦.chart c.2).pt ((T c.1).point y)))⁻¹ (C.against ρ ((𝒦.chart c.2).pt ((T c.1).point y)) (𝒦.cycle x ρ d.2 f)) := by
  simp only [extension, cycle, Finsupp.sum, map_sum, map_smul, res_twist, pairing_weight h]
  refine Finset.sum_congr rfl fun a m => congrArg _ ?_
  have z := 𝒦.core_subset _ (pt_mem_core (c := d) ((x _).x_le a m))
  have core := pt_mem_core (c := c) ((T _).memIdealOfMemInvariantSubvarieties h)
  generalize (𝒦.chart d.2).pt ((T d.1).point a.1) = w at z ⊢
  generalize ρ (𝒦.sheet d.2 w) f = v
  rw [res_gen S z, Cone.pairing_tmul, S.degree h (over_up R _), gen_eq_of z,
    against_of (m := ρ (𝒦.sheet c.2 ((𝒦.chart c.2).pt ((T c.1).point y))) (ρ (𝒦.sheet c.2 w)⁻¹ v)) (𝒦.core_subset _ core)
      (w.over.on_dom (mem_dom_spread z v)), map_zsmul, Representation.inv_self_apply, Int.cast_smul_eq_zsmul]
  intro u s l
  have m := G.out.closed c l core
  rw [← 𝒦.move_sheet _ z (w.over.on.2 s) m, ← 𝒦.move_sheet _ (𝒦.core_subset _ core) l m]
  simp [Covering.spread]

variable {ℓ n : ℕ} (f : 𝒦.Eigenform x ρ ℓ n)

theorem kills (i : Bool) (a b : ℕ) : ((twist (-(a • 𝒦.L false + b • 𝒦.L true)) - 1) ^ (n + 1) : Module.End ℂ (C.Test ρ)) (f.ξ i) = 0 := by
  have c : Commute ((a : ℂ) • chern (𝒦.L false) : Module.End ℂ (C.Test ρ)) ((b : ℂ) • chern (𝒦.L true)) :=
    .smul_left (.smul_right (LinearMap.ext (Test.chern_comm _ _)) _) _
  have z : (chern (a • 𝒦.L false + b • 𝒦.L true) ^ (n + 1) : Module.End ℂ (C.Test ρ)) (f.ξ i) = 0 := by
    rw [Test.chern_add, Test.chern_nsmul, Test.chern_nsmul, c.add_pow', LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun p m => ?_
    rw [smul_pow, smul_pow, smul_mul_smul_comm, LinearMap.smul_apply, LinearMap.smul_apply, f.kills i _ _ (Finset.HasAntidiagonal.mem_antidiagonal.1 m), smul_zero, smul_zero]
  generalize a • 𝒦.L false + b • 𝒦.L true = g at z ⊢
  have c : Commute (Test.todd g : Module.End ℂ (C.Test ρ)) (1 - twist (-g)) := (Commute.one_right _).sub_right (LinearMap.ext (Test.twist_todd _ _)).symm
  rw [chern, c.mul_pow, Module.End.mul_apply, map_eq_zero_iff _ ((Module.End.isUnit_iff _).1 ((Test.isUnit_todd g).pow _)).1] at z
  rw [← neg_sub, neg_pow, Module.End.mul_apply, z, map_zero]

theorem exists_glue (dual : ∀ i, (T i).Dual) (S : ∀ c, R.Special c) (m : Bool → 𝒦.Deg) (β : Bool → ℂ)
    (span : ∀ i, ∃ a b : ℕ, (m i).1 = a • 𝒦.L false + b • 𝒦.L true)
    (solve : ∀ i, ∃ (P : Polynomial ℂ) (t : (T i).K) (r : ℂ), P.eval 1 = 1 ∧
      (∀ c : 𝒦.Site i, ((weight ⟨i, c⟩ (-m !i) - 1) ^ (n + 1)) (Polynomial.aeval ((T i).shift 0 (-1)) P (∑ d ∈ (x i).weights, (x i).part d)) =
        ((weight ⟨i, c⟩ (-m i) - 1) ^ (n + 1)) t) ∧
      (∀ y ∈ (T i).probes, (T i).degree y t = r * (x i).profile y) ∧ β (!i) * f.b i + β i * r = 0) :
    ∃ Ξ : Bool → (covering R).Test ρ, (∀ i, Ξ i ∈ supported _ ρ {y | ∃ c, if c.1 = i then y ∈ above R c else y ∈ R.D c}) ∧
      (∀ i, ((covering R).hom (inclusion R)).pull (Ξ i) = β i • (toBase R).pull (f.ξ i)) ∧
      ∑ i, ((twist (-m !i : 𝒦.Deg) - 1) ^ (n + 1) : Module.End ℂ ((covering R).Test ρ)) (Ξ i) = 0 := by
  choose P t r one eq deg matched using solve
  let τ : Module.End ℂ ((covering R).Test ρ) := twist ((0, -1) : 𝒦.Deg)
  let A i := β i • Polynomial.aeval τ (P i) (∑ c, extension R x ρ ⟨i, c⟩ (f.f i c))
  have own c : res ρ (S c) (A c.1) = Polynomial.aeval ((T c.1).shift 0 (-1)) (P c.1) (∑ d ∈ (x c.1).weights, (x c.1).part d) ⊗ₜ (β c.1 • f.f c.1 c.2) := by
    rw [map_smul, map_end_aeval _ (res_twist (S c) _), res_sum_extension, tmul_smul]
    exact congrArg _ (map_end_aeval ((TensorProduct.mk ℂ _ H).flip _) (by simp [weight]) _ _).symm
  have other c := (dual c.1).exists_eq (t := res ρ (S c) (A !c.1) + t c.1 ⊗ₜ (β c.1 • f.f c.1 c.2)) fun y h => by
    rw [map_add, map_smul, map_smul, ← LinearMap.comp_apply, map_end_fixed _ fun _ => by rw [LinearMap.comp_apply, res_twist, pairing_weight h]; rfl]
    simp only [one, one_smul, map_sum, LinearMap.comp_apply, pairing_extension _ h]
    rw [← map_sum, ← map_sum, ← f.ξ_eq, f.meets c.2 y h, map_smul, Representation.inv_self_apply, Cone.pairing_tmul, deg _ y h]
    linear_combination (norm := module) (matched c.1) • ((x c.1).profile y • f.f c.1 c.2)
  choose u hu using other
  let Ξ i := A i - ∑ c with c.1 ≠ i, inc ρ (S c) (u c)
  have pull i : ((covering R).hom (inclusion R)).pull (Ξ i) = β i • (toBase R).pull (f.ξ i) := by
    have z c : ((covering R).hom (inclusion R)).pull (inc ρ (S c) (u c)) = 0 :=
      eq_zero_of_on (pull_mem_on ((covering R).hom (inclusion R)) (inc_mem (S c) (u c))) fun y _ => off_inclusion R y c
    rw [map_sub, map_smul, map_end_fixed _ (pull_weight _), one, one_smul]
    simp only [pull_extension, f.ξ_eq, map_sum, z, Finset.sum_const_zero, sub_zero]
  refine ⟨Ξ, fun i => sub_mem (Submodule.smul_mem _ _ ?_) (sum_mem fun c h => on_mono (fun y _ m => ?_) (inc_mem _ _)), pull,
    eq_zero_of_res dual S ?_ fun c => ?_⟩
  · refine Polynomial.aeval_apply_smul_mem_of_le_comap (sum_mem fun c _ => on_mono (fun y _ m => ?_) (extension_mem _)) _ _ fun _ => twist_mem_on _
    exact ⟨⟨i, c⟩, by rwa [ite_eq_left rfl]⟩
  · exact ⟨c, by rwa [ite_eq_right (Finset.mem_filter.1 h).2]⟩
  · refine (map_sum ..).trans (Finset.sum_eq_zero fun i _ => ?_)
    obtain ⟨a, b, e⟩ := span !i
    rw [map_sub_pow _ fun t => (Stack.pull_twist ((covering R).hom (inclusion R)) t (-m !i : 𝒦.Deg)).trans (twist_part (-m !i) _), pull, map_smul,
      show (down R).deg (-m !i).1 = (toBase R).deg (-(m !i).1) from rfl, ← map_sub_pow _ fun t => Stack.pull_twist (toBase R) t (-(m !i).1), e, kills, map_zero, smul_zero]
  have sum i : res ρ (S c) (Ξ i) = res ρ (S c) (A i) - if c.1 ≠ i then res ρ (S c) (inc ρ (S c) (u c)) else 0 := by
    rw [map_sub, map_sum, Finset.sum_filter, Fintype.sum_eq_single c fun d n => by rw [res_inc_ne _ _ n, ite_self]]
  have pow g {s v w} (h : res ρ (S c) s = v ⊗ₜ w) :
      res ρ (S c) (((twist (g : 𝒦.Deg) - 1) ^ (n + 1) : Module.End ℂ ((covering R).Test ρ)) s) = ((weight c g - 1) ^ (n + 1)) v ⊗ₜ w := by
    rw [map_sub_pow _ (res_twist (S c) g), h]
    exact (map_end_pow ((TensorProduct.mk ℂ _ H).flip w) (by simp [sub_tmul]) _ _).symm
  rw [map_sum, Fintype.sum_eq_add c.1 (!c.1) (by simp) (by simp), pow _ ((sum _).trans (by rw [ite_eq_right (by simp), sub_zero, own])),
    pow (v := t c.1) (w := -(β c.1 • f.f c.1 c.2)) _ ((sum _).trans (by rw [ite_eq_left (by simp), res_inc, hu, tmul_neg]; abel)), Bool.not_not, eq c.1 c.2, tmul_neg, add_neg_cancel]

end ArthurParameters.Cut.Glue
