import Gln.GaussianModel.ArthurParameters.Degeneration.ProjectiveBundle.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.Gluing.Main

noncomputable section
namespace ArthurParameters.Cut.Datum
open RamanujanBound Variety Carrier Total Glue Stack
open Test (twist)
variable {k : Type} [Field k] {X : Variety k} [X.Projective] [X.Integral] {Γ H : Type} [Group Γ] [AddCommGroup H] [Module ℂ H] {C : X.Covering Γ}
  [C.Smooth] {ρ : Representation ℂ Γ H} {T : Bool → Cone k} {𝒦 : Carrier C T} (D : Datum 𝒦)
set_option linter.unusedSectionVars false

def cover : D.W.Covering Γ := (covering D.R).comap D.proj

def hom : D.cover.Hom (covering D.R) := (covering D.R).hom D.proj

variable {D} in
theorem mem_Z {P : D.W.Point} : P ∈ D.cover.Z ↔ D.proj.pt P ∈ D.R.Z := D.hom.mem_Z.trans (Set.ext_iff.1 (covering_Z D.R) _)

instance : D.cover.Smooth := ⟨fun P z =>
  (smoothAt_const P).isSmoothAt (const D.d D.theta).commutes (Covering.Smooth.out _ (D.hom.mem_Z.1 z)) (ideal_proj P)⟩

def rational : Rational X D.W := ⟨(const D.d D.theta).comp D.R.ring, D.proj.deg.comp D.R.rational.deg, fun h => const_mem (D.R.map_mem h),
  (MvPolynomial.C_injective D.Var _).comp D.R.injective⟩

theorem covers : D.rational.Covers C D.cover := by
  classical
  have key {P x} (h : D.rational.Rel P x) : (∃ c, D.proj.pt P ∈ D.R.D c ∧ x ∈ (𝒦.chart c.2).core) ∨ D.R.Over (D.proj.pt P) x := by
    have rel : D.R.rational.Rel (D.proj.pt P) x := fun a b a' b' e e' z n m =>
      (h a b (D.proj.form a') (D.proj.form b') e (congrArg D.proj.deg e') ((map_mul D.proj.ring ..).symm.trans ((congrArg _ z).trans (map_mul ..)))
        ((lies P _).not.2 n) m).imp_right (lies P _).not.1
    by_cases! m : ∃ c, D.proj.pt P ∈ D.R.D c
    · exact .inl (m.imp fun c m => ⟨m, D.good.rel m rel⟩)
    obtain ⟨x', o⟩ := D.good.down _ m
    obtain ⟨g, ample⟩ := X.exists_ample
    have step {γ a b} (ha : a ∈ X.deg γ) (hb : b ∈ X.deg γ) (n : a ∉ x'.ideal) (m : b ∉ x.ideal) : a ∉ x.ideal ∧ b ∉ x'.ideal :=
      (rel ⟨_, a, ha⟩ ⟨_, b, hb⟩ ⟨_, _, D.R.map_mem ha⟩ ⟨_, _, D.R.map_mem hb⟩ rfl rfl (mul_comm ..) ((o.mem a).not.2 n) m).imp_right (o.mem b).not.1
    refine .inr (Point.ext_forms (x := x') (y := x) (fun s => ?_) ▸ o)
    obtain ⟨j, ⟨⟨a, ha, na⟩, b, hb, nb⟩, ⟨c, hc, nc⟩, d, hd, nd⟩ := (((ample x' 0).and (ample x 0)).and ((ample x' s.deg).and (ample x s.deg))).exists
    exact not_iff_not.1 ⟨fun n m => (step (X.mul_mem s.mem ha) hd (x'.isPrime.mul_notMem n na) nd).1 (x.ideal.mul_mem_right _ m),
      fun n m => (step hc (X.mul_mem s.mem hb) nc (x.isPrime.mul_notMem n nb)).2 (x'.ideal.mul_mem_right _ m)⟩
  have mem {P x} (h : D.rational.Rel P x) : P ∈ D.cover.Z ↔ x ∈ C.Z := mem_Z.trans <| (key h).elim
    (fun ⟨c, m, z⟩ => iff_of_true (.inl ⟨c, m⟩) (𝒦.core_subset _ z)) fun o => ⟨fun z => base_eq o ▸ Off.mem_Z o.off z, fun z => .inr ⟨x, z, o⟩⟩
  obtain ⟨γ, one, two⟩ : ∃ γ : D.R.M.Point → X.Point → Γ, (∀ y x c, y ∈ D.R.D c → γ y x = (𝒦.sheet c.2 x)⁻¹) ∧ ∀ y x, Off D.R y → γ y x = 1 :=
    ⟨fun y x => if h : ∃ c, y ∈ D.R.D c then (𝒦.sheet h.choose.2 x)⁻¹ else 1, fun y x c m => (dite_eq_left ⟨c, m⟩).trans
      (congrArg (fun c : 𝒦.Sites => (𝒦.sheet c.2 x)⁻¹) (D.good.apart (Exists.choose_spec (p := (y ∈ D.R.D ·)) _) m)), fun y x h => dite_eq_right (not_exists.2 h)⟩
  refine ⟨mem, fun P => γ (D.proj.pt P), fun P P' x x' r r' z l l' => ?_⟩
  replace z := (mem r).1 z
  replace l := D.proj.pt_mono l
  change Glue.move D.R _ _ * γ _ _ = γ _ _ * _
  obtain ⟨c, m, core⟩ | o' := key r'
  · rw [move_of_mem m, one _ _ c m]
    obtain ⟨c', m', -⟩ | o := key r
    · obtain rfl := D.good.apart (l m') m
      simp [sheet_of_mem m', one _ _ _ m', ← 𝒦.move_sheet _ z l' core]
    simp [sheet_of_over o, two _ _ o.off, ← 𝒦.move_sheet _ z l' core]
  have o := (key r).resolve_left fun ⟨c, m, _⟩ => o'.off c (l m)
  simp [Off.move o'.off, base_eq o, base_eq o', two _ _ o.off, two _ _ o'.off]

def line (i : Bool) : D.W.G := D.ω - D.proj.deg (D.h i + D.e)

variable (ρ) in
def divisor (g : D.W.G) : Module.End ℂ (D.cover.Test ρ) := twist g - 1

theorem commute_divisor (g h : D.W.G) : Commute (D.divisor ρ g) (D.divisor ρ h) :=
  .sub_left (.sub_right (LinearMap.ext (Stack.twist_comm g h)) (.one_right _)) (.one_left _)

def quotient (m : D.W.G) (t : D.cover.Test ρ) : D.cover.Test ρ :=
  (∑ j ∈ .range (D.n + 1), D.divisor ρ (D.ω - m) ^ j * D.divisor ρ (-m) ^ (D.n - j)) (twist (-m) t)

theorem divisor_quotient (m : D.W.G) (t : D.cover.Test ρ) :
    D.divisor ρ D.ω (D.quotient m t) = (D.divisor ρ (D.ω - m) ^ (D.n + 1)) t - (D.divisor ρ (-m) ^ (D.n + 1)) t := by
  have e : D.divisor ρ D.ω * twist (-m) = D.divisor ρ (D.ω - m) - D.divisor ρ (-m) := by
    simp only [divisor]
    rw [sub_mul, ← Stack.twist_add, one_mul, sub_sub_sub_cancel_right, sub_eq_add_neg D.ω]
  have := (D.commute_divisor (ρ := ρ) (D.ω - m) (-m)).geom_sum₂_mul (D.n + 1)
  simp only [Nat.add_sub_cancel] at this
  have c : Commute (D.divisor ρ D.ω) (∑ j ∈ .range (D.n + 1), D.divisor ρ (D.ω - m) ^ j * D.divisor ρ (-m) ^ (D.n - j)) :=
    .sum_right _ _ _ fun _ _ => ((D.commute_divisor _ _).pow_right _).mul_right ((D.commute_divisor _ _).pow_right _)
  rw [quotient, ← Module.End.mul_apply, ← Module.End.mul_apply, c.eq, mul_assoc, e, this, LinearMap.sub_apply]

theorem sum_of_fixing {N : Variety k} [IsNoetherianRing N.A] {E : N.Covering Γ} {t : E.Test ρ} {m m' : N.G} (fix : m ∈ fixing t) (fix' : m' ∈ fixing t) (ω : N.G) (n : ℕ) :
    ∑ j ∈ .range (n + 1), ((twist (ω - m) - 1) ^ j : Module.End ℂ (E.Test ρ)) (((twist (-m) - 1) ^ (n - j) : Module.End ℂ (E.Test ρ)) (twist (-m) t)) =
      ((twist (ω - m') - 1) ^ n : Module.End ℂ (E.Test ρ)) t := by
  have e {m} (h : m ∈ fixing t) : twist (-m) t = t := (fixing t).neg_mem h
  have z : ((twist (-m) - 1) ^ 1 : Module.End ℂ (E.Test ρ)) t = 0 := by rw [pow_one, LinearMap.sub_apply, e fix, Module.End.one_apply, sub_self]
  rw [e fix, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, Nat.sub_self, pow_zero, Module.End.one_apply]
  · have c : Commute (twist (ω - m) : Module.End ℂ (E.Test ρ)) (twist (ω - m')) := by rw [commute_iff_eq, ← Stack.twist_add, add_comm, Stack.twist_add]
    refine end_pow_congr (u := twist (ω - m) - 1) (u' := twist (ω - m') - 1) ((c.sub_right (.one_right _)).sub_left (.one_left _)) (t := t) ?_ n
    simp only [LinearMap.sub_apply, sub_eq_add_neg ω, ← Stack.twist_twist, e fix, e fix']
  intro j h
  rw [Module.End.pow_map_zero_of_le (Nat.sub_pos_of_lt (Finset.mem_range.1 h)) z, map_zero]

theorem pull_quotient {N : Variety k} [IsNoetherianRing N.A] {E : N.Covering Γ} (J : E.Hom D.cover) {m m' : D.W.G} {t : D.cover.Test ρ}
    (fix : J.deg m ∈ fixing (J.pull t)) (fix' : J.deg m' ∈ fixing (J.pull t)) :
    J.pull (D.quotient m t) = ((twist (J.deg (D.ω - m')) - 1) ^ D.n : Module.End ℂ (E.Test ρ)) (J.pull t) := by
  have pow (g : D.W.G) (j : ℕ) (t : D.cover.Test ρ) : J.pull ((D.divisor ρ g ^ j) t) = ((twist (J.deg g) - 1) ^ j : Module.End ℂ (E.Test ρ)) (J.pull t) := by
    rw [divisor]; exact map_sub_pow J.pull (fun t => Stack.pull_twist J t g) j t
  rw [J.deg.map_sub, ← sum_of_fixing fix fix', quotient, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.End.mul_apply, pow, pow, Stack.pull_twist J, J.deg.map_sub, J.deg.map_neg]

theorem twist_solution (Ξ : Bool → (covering D.R).Test ρ) (supp : ∀ i, Ξ i ∈ supported _ ρ {y | ∃ c, if c.1 = i then y ∈ above D.R c else y ∈ D.R.D c})
    (zero : ∑ i, ((twist (-(D.h (!i) + D.e)) - 1) ^ (D.n + 1) : Module.End ℂ ((covering D.R).Test ρ)) (Ξ i) = 0) :
    D.divisor ρ D.ω (∑ i, D.quotient (D.proj.deg (D.h (!i) + D.e)) (D.hom.pull (Ξ i))) = 0 := by
  have one i : (D.divisor ρ (D.ω - D.proj.deg (D.h (!i) + D.e)) ^ (D.n + 1)) (D.hom.pull (Ξ i)) = 0 :=
    koszul (fun l => var D.d D.theta (!i, l)) (fun l => var_mem (!i, l)) (pull_mem_on D.hom (supp i)) fun P z ⟨c, h⟩ => by
      split_ifs at h with e
      · obtain ⟨x, m, w, o, l⟩ := h
        exact e ▸ live_not_of_mem_core (mem_Z.1 z) m o l
      exact Bool.eq_not_of_ne e ▸ live_of_mem_divisor h
  have two g t : (D.divisor ρ (-D.proj.deg g) ^ (D.n + 1)) (D.hom.pull t) =
      D.hom.pull (((twist (-g) - 1) ^ (D.n + 1) : Module.End ℂ ((covering D.R).Test ρ)) t) := by
    rw [← map_neg]; exact (map_sub_pow D.hom.pull (fun t => Stack.pull_twist D.hom t (-g)) _ t).symm
  simp only [map_sum, divisor_quotient, one, two, zero_sub, Finset.sum_neg_distrib]
  rw [← map_sum, zero, map_zero, neg_zero]

theorem exists_pencil {P : D.W.Point} (deep : D.Deep P) :
    ∀ᶠ j : ℕ in Filter.atTop, ∃ a : Fin 2 → D.W.A, (∀ i, a i ∈ D.W.deg (j • D.ω)) ∧ ∀ G : MvPolynomial (Fin 2) X.A, G.eval₂ D.rational.ring a = 0 → G = 0 := by
  rw [← Filter.map_add_atTop_eq_nat 1, Filter.eventually_map]
  obtain ⟨γ, lat, s, mem, ne⟩ : ∃ γ ∈ D.lattice, ∃ s : Bool → D.R.M.A, (∀ i, s i ∈ D.R.M.deg (D.h i + D.e - γ)) ∧ ∀ i, s i ≠ 0 := by
    choose a m n using fun i => (𝒦.generated i).nsmul D.A X.generic
    let u i : 𝒦.Sites → ℤ := D.R.low (D.A • 𝒦.L i) - (D.h i).2
    let γ : 𝒦.Deg := (0, fun c => min (u false c) (u true c))
    refine ⟨D.e - show D.R.M.G from γ, sub_mem D.e_mem (AddSubgroup.mem_comap.2 (zero_mem _)), fun i => D.R.ring (a i) * ∏ c, D.R.t c ^ (u i c - γ.2 c).toNat,
      fun i => D.R.M.mul_mem (D.R.map_mem (m i)) (prod_mem_deg _) ?_,
      fun i => mul_ne_zero ((map_ne_zero_iff _ D.R.injective).2 fun z => n i (z ▸ zero_mem _)) (Finset.prod_ne_zero_iff.2 fun c _ => pow_ne_zero _ (D.R.t_ne c))⟩
    refine Eq.trans ?_ ((show ∀ a b c : D.R.M.G, a + c = a + b - (b - c) by intros; abel) _ _ γ)
    refine Prod.ext (congrArg (· + (0 : X.G)) (D.h_fst i).symm) (funext fun c => ?_)
    have : γ.2 c ≤ u i c := by cases i <;> simp [γ]
    change D.R.low (D.A • 𝒦.L i) c + -((u i c - γ.2 c).toNat : ℤ) = (D.h i).2 c + γ.2 c
    simp only [u, Pi.sub_apply] at this ⊢; omega
  filter_upwards [deep γ lat] with j h
  obtain ⟨α, sum, -, f, d, n⟩ := exists_monomial (P := P) (g := γ) (j := j) (by simpa using h)
  have nf : f ≠ 0 := fun z => n (by simp [z])
  let e (i : Bool) : D.Var →₀ ℕ := Finsupp.equivFunOnFinite.symm α + .single (i, 0) 1
  let b i := (const D.d D.theta f * ∏ s, var D.d D.theta s ^ α s) * (const D.d D.theta (s i) * var D.d D.theta (i, 0))
  have eq i : b i = MvPolynomial.monomial (e i) (f * s i) :=
    (congrArg₂ (· * ·) (monomial_eq (Finsupp.equivFunOnFinite.symm α) f) MvPolynomial.C_mul_X_eq_monomial).trans (MvPolynomial.monomial_mul_monomial ..)
  refine ⟨fun i => b (finTwoEquiv i), fun i => D.W.mul_mem (D.W.mul_mem (const_mem d) (SetLike.prod_pow_mem_graded D.W.deg _ _ α fun s _ => var_mem s) rfl)
    (D.W.mul_mem (const_mem (mem _)) (var_mem _) rfl) ?_, fun G z => ?_⟩
  · simp only [map_add, map_sub, map_sum, map_nsmul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, Nat.cast_injective sum]
    rw [show D.d (finTwoEquiv i, 0) = D.h (finTwoEquiv i) + D.e from rfl, map_add]; module
  let E (β : Fin 2 →₀ ℕ) := β 0 • e false + β 1 • e true
  have inj : E.Injective := fun β β' h => by
    have p := DFunLike.congr_fun h (false, 0)
    have q := DFunLike.congr_fun h (true, 0)
    simp [E, e] at p q
    have : β 0 + β 1 = β' 0 + β' 1 := Nat.eq_of_mul_eq_mul_right (α (false, 0) + α (true, 0)).succ_pos (by rw [Nat.succ_eq_add_one]; linarith)
    have r := congrArg (· * α (false, 0)) this
    exact Finsupp.ext (Fin.forall_fin_two.2 ⟨by linarith, by linarith⟩)
  replace z : G.eval₂ (MvPolynomial.C.comp (D.R.ring : X.A →+* D.R.M.A)) (fun i => MvPolynomial.monomial (e (finTwoEquiv i)) (f * s (finTwoEquiv i))) = 0 := by
    simp only [eq] at z; exact z
  simp only [MvPolynomial.eval₂_eq', Fin.prod_univ_two, MvPolynomial.monomial_pow, MvPolynomial.monomial_mul_monomial, RingHom.comp_apply, MvPolynomial.C_mul_monomial] at z
  ext β
  by_contra m
  have := congrArg (MvPolynomial.lcoeff D.R.M.A (E β)) z
  rw [map_sum, LinearMap.map_zero] at this
  replace this := (Finset.sum_eq_single_of_mem β (MvPolynomial.mem_support_iff.2 m)
    fun β' _ n => by exact (MvPolynomial.coeff_monomial ..).trans (ite_eq_right (inj.ne n))).symm.trans this
  exact mul_ne_zero ((map_ne_zero_iff _ D.R.injective).2 m) (mul_ne_zero (pow_ne_zero _ (mul_ne_zero nf (ne _))) (pow_ne_zero _ (mul_ne_zero nf (ne _))))
    (((MvPolynomial.coeff_monomial ..).trans (ite_eq_left rfl)).symm.trans this)

end ArthurParameters.Cut.Datum
