import Gln.GaussianModel.FiniteCovers.CuspForms.SeparatingEmbeddings
import Gln.GaussianModel.FiniteCovers.CuspForms.SmoothVectors
import Gln.GaussianModel.RankTwo.Automorphic.RankinSelberg.Main
import Gln.GaussianModel.RankTwo.Automorphic.Measure.Main
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.Induction

noncomputable section
namespace FiniteCoverTheory.Forms
open NumberField Filter Automorphic.Standard
open GaussianFoundations (Flow Lin World)
open GaussianFoundations.Ideles (Class Place pnorm primeClass)
open RankTwoForms.Statement (Eigenform)
open Automorphic (IsChar ind)
open LanglandsGroupTheory (Labels primeDegree)
open LanglandsGroupTheory.Forms (IsSpectrum euler powerSum)
open Maass.Legs (primesAbove eventually_primesAbove)
open Statement (HasExponents satake)
open scoped Classical ComplexConjugate

variable {F : Type} [Field F] [NumberField F] {f : Eigenform F} {s t μ μ' : (F →+* ℂ) → ℂ}

theorem steps_twist (h : ∀ σ, HasExponents f.φ σ (s σ) (t σ)) {X : Twist f} (d : X.Deep) (type : HasType X.χ μ) :
    Steps X.L (stepPoly (∑ σ, Multiset.map (· + -μ σ) {-s σ, -t σ})) := by
  obtain ⟨R, φ, m, e, centre, casimir, y, n⟩ := exists_space h
  obtain ⟨g, ne⟩ : ∃ g, φ g ≠ 0 := not_forall.1 fun z => n (by rw [show φ = 0 from DFunLike.ext _ _ z]; simp)
  have dual : HasType X.dual.χ (-(μ + R.centre)) := fun z => by
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.exp_neg] using! congrArg (·⁻¹) (type.mul (hasType_central m ne) z)
  refine .of_const ⟨X.entire, ?_⟩ (monic_stepPoly _) ?_ fun z => (mul_comm ..).trans ((d.step ⟨m, e.right⟩ n dual z).trans ?_)
  · obtain ⟨σ, l⟩ := exists_far X.sums (Automorphic.euler_top fun _ => by simp [Twist.roots, Automorphic.sym])
    exact ⟨σ, norm_pos_iff.1 (one_half_pos.trans_le (l σ le_rfl))⟩
  · simp [(GaussianFoundations.Ideles.inorm_pos _).ne']
  · rw [mul_assoc, stepPoly_sum, Polynomial.eval_prod]; congr 2 with σ
    simp [stepPoly, quadratic, centre, casimir]; ring

theorem hasProd_twist (X : Twist f) {s : ℂ} (l : 1 < s.re) :
    HasProd (fun v => (euler ((satake f v).map (· * X.value v)) ((pnorm v : ℂ) ^ (-s)))⁻¹) (X.L s) :=
  (X.sums s l).tsum_eq ▸ (Automorphic.hasProd_sym (Complex.ne_zero_of_one_lt_re l) (X.sums s l).summable).congr_fun fun v => by
    simp [Automorphic.eulerFactor_one, satake, euler, mul_comm]

variable {L : Lin} [World L] {Θ : GaussianFoundations.Integers.Theta L} {Z : Flow} {N : GaussianFoundations.Integers.Cover Θ Z} (Λ : Labels N F) (ι : QuaternionForms.WeilReal →ₜ* Z)

scoped instance instFiniteIndexCarrierGroup : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
scoped instance instFintypeQuotientCarrierSubgroupGroup : Fintype (Z ⧸ Λ.group) := .ofFinite _

theorem unitExp_surjective : unitExp.Surjective := fun u => ⟨_, Units.ext (Complex.exp_log u.ne_zero)⟩

theorem conj_mem (g : Z) (u) : g⁻¹ * ι (toWeil u) * g ∈ Λ.group := by
  obtain ⟨z, rfl⟩ := unitExp_surjective u
  have : Continuous unitExp := Units.isEmbedding_val₀.continuous_iff.2 Complex.continuous_exp
  exact (((OpenSubgroup.isClopen ⟨_, Λ.isOpen⟩).preimage (f := fun z => g⁻¹ * ι (toWeil (unitExp z)) * g) (by fun_prop)).eq_univ
    ⟨0, by simp [unitExp]⟩).ge (Set.mem_univ z)

def atCoset (g : Z) : ℂˣ →ₜ* Λ.group :=
  ⟨.mk' (fun u => ⟨_, conj_mem Λ ι g u⟩) fun _ _ => Subtype.ext (by simp [mul_assoc]), .subtype_mk (by fun_prop) _⟩

def HasExponentsOnCosets (φ : Λ.group → ℂ) (ν : Z ⧸ Λ.group → Multiset ℂ) : Prop := ∀ (g : Z) z, φ (atCoset Λ ι g (unitExp z)) = waves z (ν g)

variable {Λ} in
theorem exists_hasExponentsOnCosets {d φ} (c : IsChar d φ) : ∃ ν, HasExponentsOnCosets Λ ι φ ν ∧ ∀ c, (ν c).card = d := by
  choose ν card e using fun g : Z ⧸ Λ.group => exists_waves (c.comp _ (atCoset Λ ι g.out).continuous)
  refine ⟨ν, fun g z => ?_, card⟩
  obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul Λ.group g
  rw [← e, eq, ← c.map_conj _ h⁻¹]
  exact congrArg φ (Subtype.ext (show h.1⁻¹ * (g⁻¹ * _ * g) * h.1⁻¹⁻¹ = (g * h)⁻¹ * _ * (g * h) by group))

def HasCover (χ : Class F →ₜ* Circle) (μ : (F →+* ℂ) → ℂ) (m : Z ⧸ Λ.group → ℂ) : Prop := HasType χ μ ∧
  ∃ ψ, IsChar 1 ψ ∧ HasExponentsOnCosets Λ ι ψ ({m ·}) ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → ψ u = χ (primeClass v)

variable {Λ ι} {χ η : Class F →ₜ* Circle} {m m' : Z ⧸ Λ.group → ℂ} {a : Λ.group → Multiset ℂ} {ν : Z ⧸ Λ.group → Multiset ℂ}

theorem HasCover.mul : HasCover Λ ι χ μ m → HasCover Λ ι η μ' m' → HasCover Λ ι (χ * η) (μ + μ') (m + m')
  | ⟨t, ψ, c, w, e⟩, ⟨t', ψ', c', w', e'⟩ => ⟨t.mul t', _, c.mul c', fun g z => by simp [w g z, w' g z, waves_apply, unitaryExpCharacter_add], by
    filter_upwards [e, e'] with v e e' u h; simp [e u h, e' u h]⟩

theorem HasCover.pow (h : HasCover Λ ι χ μ m) (k : ℕ) : HasCover Λ ι (χ ^ k) (k • μ) (k • m) := by
  induction k with
  | zero => exact ⟨hasType_pow h.1 0, 1, Automorphic.isChar_one, fun _ _ => by simp [waves_apply, unitaryExpCharacter], by simp⟩
  | succ k ih => rw [pow_succ, succ_nsmul, succ_nsmul]; exact ih.mul h

theorem exists_hasCover [GaussianFoundations.Integers.Large L] (h : Λ.Represents fun v => {(χ (primeClass v) : ℂ)}) (type : HasType χ μ) :
    ∃ m, HasCover Λ ι χ μ m := by
  obtain ⟨a, ⟨d, ψ, c, sums⟩, h⟩ := LanglandsGroupTheory.Forms.represents_iff.1 h
  obtain ⟨p, k, prime⟩ := ((eventually_primesAbove.2 h).and Λ.eventually_prime).exists
  obtain ⟨v, above, -, u, -, fr⟩ := prime _ (LanglandsGroupTheory.isFrobenius_frob N p)
  have e := k v above
  obtain rfl : d = 1 := by simpa [c.map_one, e u fr, powerSum] using sums u 0
  obtain ⟨ν, w, card⟩ := exists_hasExponentsOnCosets ι c
  choose m eq using fun c => Multiset.card_eq_one.1 (card c)
  exact ⟨m, type, ψ, c, funext eq ▸ w, h.mono fun v e u fr => by simpa [e u fr, powerSum] using sums u 1⟩

theorem exists_induced {α : Place F → Multiset ℂ} (spec : IsSpectrum a) (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → a u = α v) :
    ∃ e, IsSpectrum e ∧ (∀ z, (e z).sum = ind (a · |>.sum) z) ∧
      ∀ᶠ p in cofinite, ∀ θ, LanglandsGroupTheory.IsFrobenius N p θ → ∀ x, euler (e θ) x = ∏ v ∈ primesAbove F p, euler (α v) (x ^ primeDegree v) := by
  obtain ⟨d, f, c, sums⟩ := spec
  obtain ⟨e, split, k⟩ := LanglandsGroupTheory.Forms.exists_split Λ.isOpen c
  have : f = (a · |>.sum) := funext fun u => by simpa [powerSum] using sums u 1
  refine ⟨e, split.isSpectrum, fun z => by simpa [powerSum, this] using (k z 1).symm, ?_⟩
  filter_upwards [Λ.cycles, eventually_primesAbove.2 h] with p cycles h θ fr x
  obtain ⟨g, bij, u⟩ := cycles θ fr
  choose u val cls using u
  have pow v : ((g v)⁻¹ * θ * g v) ^ primeDegree v.1 = u v := by simpa [val] using conj_pow (a := (g v)⁻¹) (b := θ)
  have eq v : a (u v) = α v := h v v.2 _ ⟨cls v, p, _, v.2, by simpa using fr.conj (g v)⁻¹, (pow v).symm⟩
  choose t sum prod using fun v => LanglandsGroupTheory.Forms.exists_roots (LanglandsGroupTheory.primeDegree_pos v) (α v)
  have : e θ = ∑ v ∈ primesAbove F p, t v := GaussianFoundations.Motives.Arithmetic.eq_of_power_sums fun j => by
    refine (k θ j).symm.trans (.trans ?_ (map_sum (AddMonoidHom.mk' (powerSum · j) (LanglandsGroupTheory.Forms.powerSum_add · · j)) t _).symm)
    rw [Automorphic.Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, bij⟩ Function.surjective_id (fun _ => LanglandsGroupTheory.primeDegree_pos _) pow
      (by rintro w _ rfl; exact ⟨w.2, rfl⟩) c.map_conj (j := j) (u := θ ^ j) (.refl _), ← (primesAbove F p).sum_coe_sort]
    simp only [sums, eq, AddMonoidHom.mk'_apply, sum]
  rw [this]
  induction primesAbove F p using Finset.cons_induction with
  | empty => rfl
  | cons _ _ _ ih => rw [Finset.sum_cons, Finset.prod_cons, LanglandsGroupTheory.Forms.euler_add, ih, prod]

theorem hasProd_above {u : Place F → ℂ} {x} (h : HasProd u x) : HasProd (fun p => ∏ v ∈ primesAbove F p, u v) x := by
  choose below mem using Maass.Legs.exists_mem_primesAbove (F := F)
  refine ((Equiv.sigmaFiberEquiv below).hasProd_iff.2 h).sigma fun p => ?_
  have : ↑(primesAbove F p) = {v | below v = p} := Set.ext fun v => ⟨LanglandsGroupTheory.eq_of_primesAbove (mem v), (· ▸ mem v)⟩
  have k := (primesAbove F p).hasProd u
  rwa [this] at k

variable (inf : IsInfinite N ι)
include inf

theorem sum_eq {α : Place F → Multiset ℂ} (spec : IsSpectrum a) (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → a u = α v)
    (w : HasExponentsOnCosets Λ ι (a · |>.sum) ν) {l κ} (steps : Steps l (stepPoly κ))
    (prod : ∀ s : ℂ, 1 < s.re → HasProd (fun v => (euler (α v) ((pnorm v : ℂ) ^ (-s)))⁻¹) (l s)) : ∑ c, ν c = κ := by
  obtain ⟨e, spec, trace, eq⟩ := exists_induced spec h
  obtain ⟨d, π, rfl⟩ := LanglandsGroupTheory.Forms.isSpectrum_iff.1 spec
  obtain ⟨Fr, fr, c⟩ := inf
  obtain ⟨μ, shifts, ⟨c⟩⟩ := c.out π
  obtain ⟨ν', w', poly⟩ := shifts.exists_waves
  have diff (α) : Differentiable ℂ (euler α) := by
    unfold euler; induction α using Multiset.induction with
    | empty => simp
    | cons _ _ ih => simpa using! Differentiable.mul (by fun_prop) ih
  obtain rfl : κ = ν' := by
    refine stepPoly_injective (poly ▸ steps.eq_gamma c (D := fun p x => ∏ v ∈ primesAbove F p, euler (α v) (x ^ primeDegree v))
      (fun p => by fun_prop) (by simp [euler, (LanglandsGroupTheory.primeDegree_pos _).ne']) (eq.mono fun p e => e _ (fr p))
      ((eventually_gt_atTop 1).mono fun x l => (hasProd_above (prod x l)).congr_fun fun p => ?_))
    rw [← Finset.prod_inv_distrib]; congr! 3 with v m
    rw [LanglandsGroupTheory.pnorm_eq_pow m, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  refine eq_of_waves fun z => ?_
  rw [← w', Matrix.trace_eq_sum_roots_charpoly, trace, ind, finsum_eq_sum_of_fintype, map_sum]; congr 1 with c
  simpa only [conj_mem, dite_true, QuotientGroup.out_eq'] using! (w c.out z).symm

theorem sum_twist (h : ∀ σ, HasExponents f.φ σ (s σ) (t σ)) (spec : IsSpectrum a) (e : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → a u = satake f v)
    (w : HasExponentsOnCosets Λ ι (a · |>.sum) ν) {X : Twist f} (d : X.Deep) (c : HasCover Λ ι X.χ μ m) :
    ∑ c, (ν c).map (· + m c) = ∑ σ, Multiset.map (· + -μ σ) {-s σ, -t σ} := by
  obtain ⟨type, ψ, c, w', e'⟩ := c
  refine sum_eq inf (spec.twist c) ?_ (fun g z => ?_) (steps_twist h d type) fun _ => hasProd_twist X
  · filter_upwards [e, e', X.S.eventually_cofinite_notMem] with v e e' n u fr
    simp [e u fr, e' u fr, Twist.value, n, primeClass]
  · simp only [waves_shift, Multiset.sum_map_mul_right, Multiset.map_id', ← w g z, w' g z]; simp [waves_apply]

variable [GaussianFoundations.Integers.Large L] (Λ) (chars : ∀ χ : Class F →ₜ* Circle, Λ.Represents fun v => {(χ (primeClass v) : ℂ)})
include chars

theorem parameters : ∃ label : Z ⧸ Λ.group ≃ (F →+* ℂ), ∀ (f : Eigenform F) (s t : _ → ℂ), (∀ σ, HasExponents f.φ σ (s σ) (t σ)) →
    ∀ {d : ℕ} (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ), (∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = satake f v) →
      ∀ (g : Z) z, (ρ (atCoset Λ ι g (unitExp z))).1.trace = unitaryExpCharacter (-s (label g)) z + unitaryExpCharacter (-t (label g)) z := by
  obtain ⟨η, μ, type, un, inj⟩ := exists_separating F
  obtain ⟨m, cover⟩ := exists_hasCover (ι := ι) (chars η) type
  have card : Fintype.card (F →+* ℂ) = Fintype.card (Z ⧸ Λ.group) := by rw [Embeddings.card, ← Λ.index, Fintype.card_eq_nat_card]; rfl
  obtain ⟨label, eq⟩ : ∃ label : Z ⧸ Λ.group ≃ (F →+* ℂ), (∀ σ, ∃ c, m c = -μ σ) → ∀ c, m c = -μ (label c) := by
    by_cases h : ∀ σ, ∃ c, m c = -μ σ
    · choose c e using h
      let b := Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).2 ⟨fun σ τ h => inj (neg_injective (by rw [← e, ← e, h])), card⟩)
      exact ⟨b.symm, fun _ x => (congrArg m (b.apply_symm_apply x).symm).trans (e _)⟩
    · exact ⟨Fintype.equivOfCardEq card.symm, (h · |>.elim)⟩
  refine ⟨label, fun f s t h d ρ e g z => ?_⟩
  have spec := LanglandsGroupTheory.Forms.isSpectrum_iff.2 ⟨d, ρ, rfl⟩
  obtain ⟨ν, w, -⟩ := exists_hasExponentsOnCosets ι (φ := (ρ · |>.1.trace)) (d := d)
    ⟨(Submonoid.subtype _).comp ρ.1, continuous_subtype_val.comp ρ.2, fun _ => (ρ _).2, fun _ => rfl⟩
  obtain ⟨X, deep⟩ := exists_deep f
  obtain ⟨μ', type'⟩ := exists_type X.χ
  obtain ⟨m', cover'⟩ := exists_hasCover (ι := ι) (chars X.χ) type'
  have map {I : Type} [Fintype I] (φ : ℂ × ℂ → ℂ) (u : I → Multiset _) : (∑ i, u i).map φ = ∑ i, (u i).map φ := map_sum (Multiset.mapAddMonoidHom φ) ..
  have pairs : ∑ c, (ν c).map (·, m c) = ∑ σ, Multiset.map (·, -μ σ) {-s σ, -t σ} := eq_of_lines <| .of_forall fun j => by
    have un : Unramified (η ^ j) := fun u m => by simp [un u m]
    have : ∑ c, (ν c).map (· + j * m c, m' c) = ∑ σ, Multiset.map (· + j * -μ σ, -μ' σ) {-s σ, -t σ} :=
      eq_of_lines <| (frequently_deep deep un).mono fun k deep => by
        simp only [map, Multiset.map_map]
        convert sum_twist inf h spec e (ν := ν) (by simpa only [← Matrix.trace_eq_sum_roots_charpoly]) deep
          ((cover'.pow k).mul (cover.pow j)) using 3 <;> simp <;> ring
    simpa only [map, Multiset.map_map] using! congrArg (Multiset.map Prod.fst) this
  replace eq := eq fun σ => by
    have : (-s σ, -μ σ) ∈ ∑ c, (ν c).map (·, m c) := pairs ▸ Multiset.mem_sum.2 ⟨σ, by simp⟩
    obtain ⟨c, -, h⟩ := Multiset.mem_sum.1 this
    obtain ⟨_, -, e⟩ := Multiset.mem_map.1 h
    exact ⟨c, congrArg Prod.snd e⟩
  rw [← label.sum_comp] at pairs
  have := congrArg (fun u => (u.map fun x : ℂ × ℂ => unitaryExpCharacter x.1 z * Set.indicator {-μ (label g)} 1 x.2).sum) pairs
  simp only [map, Multiset.map_map, Multiset.sum_sum, Function.comp, Multiset.sum_map_mul_right, eq] at this
  exact (w g z).trans (by simpa [inj.eq_iff, waves_apply, Set.indicator_apply, Pi.single_apply] using this)

theorem algebraic_at_infinity {a d : ℕ} (alg : Statement.IsAlgebraic f a) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ)
    (e : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = satake f v) (g : Z) :
    ∃ h : Fin d → ℕ, (∀ i, h i ≤ a) ∧ ∀ u : ℂˣ, ∃ x : Λ.group, x.1 = g * ι (toWeil u) * g⁻¹ ∧
      ‖u.1‖ ^ a * (ρ x).1.trace = ∑ i, u.1 ^ h i * conj u.1 ^ (a - h i) := by
  choose h l k l' exps using alg
  obtain ⟨label, eq⟩ := parameters Λ inf chars
  replace eq := eq f _ _ exps ρ e g⁻¹
  generalize label _ = σ at eq
  obtain rfl : d = 2 := by have := eq 0; norm_num [unitExp, unitaryExpCharacter] at this; exact_mod_cast this
  refine ⟨![a - h σ, a - k σ], by simp, fun u => ⟨atCoset Λ ι g⁻¹ u, congrArg (· * _ * _) (inv_inv g), ?_⟩⟩
  obtain ⟨z, rfl⟩ := unitExp_surjective u
  have {h : ℕ} (l : h ≤ a) : ‖z.exp‖ ^ a * unitaryExpCharacter (-(h - a / 2)) z = z.exp ^ (a - h) * conj z.exp ^ (a - (a - h)) := by
    simp only [unitaryExpCharacter, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_add, Nat.sub_sub_self l,
      Complex.re_eq_add_conj, Nat.cast_sub l]
    simp [map_ofNat]; ring_nf
  rw [eq, mul_add, Fin.sum_univ_two]; exact congrArg₂ _ (this (l σ)) (this (l' σ))

end FiniteCoverTheory.Forms
