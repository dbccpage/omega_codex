import Gln.GaussianModel.Corollaries.Basic
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations.RiemannHypothesis
import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.ExplicitFormulas
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.InvariantMean

noncomputable section

namespace ModelCorollaries.Primes

open GaussianFoundations GaussianFoundations.Zeros Filter LanglandsGroupTheory LanglandsGroupTheory.Forms Matrix MeasureTheory
open GaussianFoundations.Ideles (Place)
open Maass.Legs (primesAbove eventually_primesAbove)
open Automorphic (IsChar ind)
open Automorphic.Curve (real_mem)
open SteinbergRankThree.Full.Input (Mean)

variable {Z : Flow} {m : ℂ}

theorem integral_translate {F : Z → ℂ} (h : ∀ z, F (Z.phase z) = F z) (a b : Z) : ∫ g, F (a * g * b) ∂haar Z = ∫ g, F g ∂haar Z := by
  rw [← integral_mul_right_eq_self (fun g : Z.ker => F g) (toKer Z b), ← integral_mul_left_eq_self (fun g : Z.ker => F ↑(g * toKer Z b)) (toKer Z a)]
  refine integral_congr_ae (.of_forall fun g => (h _).symm.trans (congrArg F ?_))
  exact congrArg Subtype.val (show toKer Z (a * g * b) = toKer Z a * g * toKer Z b by simp)

theorem integral_ind {H : Subgroup Z} (o : IsOpen (H : Set Z)) {f : H → ℂ} (c : Continuous f) (flow : ∀ t g, f (⟨_, real_mem o t⟩ * g) = f g)
    (mean : Mean f m) : ∫ g, ind f g ∂haar Z = m := by
  classical
  have := Automorphic.Curve.finite_cosets o
  have := Fintype.ofFinite (Z ⧸ H)
  obtain ⟨e, eq⟩ : ∃ e : Z → ℂ, ∀ z, e z = if k : z ∈ H then f ⟨z, k⟩ else 0 := ⟨_, fun _ => rfl⟩
  have cont : Continuous e := continuous_iff_continuousAt.2 fun z => by
    by_cases k : z ∈ H
    · exact (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, k⟩)).1 (c.congr fun g => by simp [eq]).continuousAt
    · exact EventuallyEq.continuousAt (y := 0) (mem_of_superset ((H.isClosed_of_isOpen o).compl_mem_nhds k) fun _ n => (eq _).trans (dite_eq_right n))
  have int (a b : Z) : Integrable (fun g : Z.ker => e (a * g * b)) (haar Z) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have move := integral_translate (F := e) fun z => by
    simp only [eq, Z.phase_apply, H.mul_mem_cancel_left (real_mem o _)]
    split_ifs with k
    exacts [flow _ ⟨z, k⟩, rfl]
  obtain ⟨ι, s, w, g, one, avg⟩ := mean
  have total (z : Z) : ∑ a : Z ⧸ H, ∑ i ∈ s, w i * e (a.out⁻¹ * z * g i) = m := by
    have mem (a : Z ⧸ H) : a.out⁻¹ * z ∈ H ↔ a = z := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [Fintype.sum_eq_single (z : Z ⧸ H) fun a n => by simp [eq, H.mul_mem_cancel_right (g _).2, mem, n], ← avg ⟨_, (mem _).2 rfl⟩ 1]
    exact Finset.sum_congr rfl fun i _ => by rw [eq, dite_eq_left (mul_mem ((mem _).2 rfl) (g i).2), mul_one]; rfl
  calc _ = ∫ z : Z.ker, ∑ a : Z ⧸ H, e (a.out⁻¹ * z * a.out) ∂haar Z := by simp only [ind, finsum_eq_sum_of_fintype, eq]
    _ = ∫ z : Z.ker, ∑ a : Z ⧸ H, ∑ i ∈ s, w i * e (a.out⁻¹ * z * g i) ∂haar Z := by
      rw [integral_finsetSum _ fun _ _ => int _ _, integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => (int _ _).const_mul _]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_finsetSum _ fun _ _ => (int _ _).const_mul _]
      simp only [integral_const_mul, move, ← Finset.sum_mul, one, one_mul]
    _ = m := by simp [total]

theorem integral_char (σ : URep Z) : ∫ g, σ.char g ∂haar Z = Module.finrank ℂ ↥(⨅ z, LinearMap.ker (σ.hom z - 1).toLin') := by
  have onto : Function.Surjective (toKer Z) := fun g => ⟨g, by simp⟩
  rw [σ.integral_char, ← onto.iInf_congr (f := fun z => LinearMap.ker (σ.hom z - 1).toLin') _ fun z => by simp]

variable {E : Type} [Field E] [NumberField E] {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {K : Integers.Cover Θ Z} {Λ : Labels K E}
  {d : ℕ} {α : Place E → Multiset ℂ}

theorem haveFormulas (lie : Z.Lie) {θ : ℕ → Z} (h : ∀ p : Nat.Primes, IsFrobenius K p (θ p)) (σ : URep Z) :
    SlidingFunctions.Consequences.HaveFormulas θ fun _ : Unit => σ.char := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := Integers.CoversAreCurves.out K
  have := R.curve.hasZeros GaussianFoundations.Main.riemann
  obtain ⟨κ, S, s, -⟩ := Motives.GaloisCurveConstruction.exists_spectrum (R.arithmetic lie)
  obtain ⟨p₀, Fr, pos, orbit, likely, -⟩ := R.exists_frobenius lie (R.arithmetic lie).zeros
  obtain ⟨n, conj⟩ := eventually_atTop.1 <| (Motives.eventually_primes_iff (Q := fun p => IsConj (Fr p) (θ p))).1 <| by
    filter_upwards [eventually_isFrobenius (Fr := (Fr ·)) (pos ·) likely, eventually_isConj K lie] with p f c using c _ _ f (h p)
  refine SlidingFunctions.Consequences.haveFormulas_of_spectrum (N := max p₀ n) s.crosses s.gives s.integral (fun p prime l => ?_) fun _ => σ
  obtain ⟨v, e, -⟩ := orbit p prime (le_of_max_le_left l)
  have stab : R.curve.periods (R.curve.place v.place) = _ := v.stab_eq
  refine ⟨(h ⟨p, prime⟩).pos, fun j q => ?_⟩
  rw [← ((conj p (le_of_max_le_right l) prime).pow j).conjugatesOf_eq, ← pos, ← e]
  exact s.frobenius v.pos (stab ▸ Cross.orbits_point (R.curve.place v.place) (stab ▸ Z.hasLength_zpowers v.pos)) q

variable (K) in
theorem formula (σ : URep Z) : ∃ a z, Zeta.Obeys a σ.dim (∫ g, σ.char g ∂haar Z) z ∧
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j : ℕ, 0 < j → a (j * Real.log p) = σ.char (frob K p ^ j) := by
  obtain ⟨Y, M, q, ρ, lie, r, same⟩ := exists_factor K (⟨σ.hom.codRestrict _ σ.mem_unitary, σ.continuous.subtype_mk _⟩ : Z →ₜ* unitaryGroup σ.ι ℂ)
    Motives.Local.noSmall_unitary
  replace same z : (ρ (q z)).1 = σ.hom z := congrArg Subtype.val (same z)
  let τ : URep Y := ⟨σ.ι, (Submonoid.subtype _).comp ρ.1, continuous_subtype_val.comp ρ.2, fun z => congrArg Subtype.val (map_inv ρ z),
    fun t => by rw [← q.map_real]; exact (same _).trans (σ.real t)⟩
  obtain ⟨θ, t⟩ : ∃ θ : ℕ → Y, ∀ p : Nat.Primes, θ p = q (frob K p) := ⟨_, Nat.Primes.coe_nat_injective.extend_apply (q <| frob K ·) 1⟩
  obtain ⟨z, h, -⟩ := haveFormulas (θ := θ) lie (fun p => t p ▸ (isFrobenius_frob K p).restrict r) τ
  obtain ⟨a, o, e⟩ := h ()
  refine ⟨a, z (), ?_, (Motives.eventually_primes_iff.2 e).mono fun p e j l => ?_⟩
  · rw [integral_char, ← q.surjective.iInf_congr (f := fun z => LinearMap.ker (σ.hom z - 1).toLin') _ fun z => by rw [← same]; rfl] at o
    rw [integral_char]; simpa using! o
  · rw [e j l, t, ← map_pow q]; exact congrArg Matrix.trace (same _)

open ModelCorollaries.Statement in
theorem exists_formula {ρ : Rep Λ.group d} (h : Corresponds Λ ρ α) (flow : ∀ t, ρ ⟨_, real_mem Λ.isOpen t⟩ = 1) (mean : Mean (fun g => (ρ g).1.trace) m) :
    ∃ a z, Zeta.Obeys a (Module.finrank ℚ E * d : ℕ) m z ∧ ∀ᶠ p : Nat.Primes in cofinite,
      a (Real.log p) = ∑ v ∈ primesAbove E p with primeDegree v = 1, (α v).sum ∧
        ∀ s : ℂ, 0 < s.re → GaussianFoundations.Statement.factorAt a p s = ∏ v ∈ primesAbove E p, factor v (α v) s := by
  obtain ⟨σ, dim, (char : σ.char = ind fun g => (ρ g).1.trace), -⟩ := Automorphic.Curve.exists_induced Λ.isOpen (mat ρ) (continuous_subtype_val.comp ρ.2)
    (mat_inv ρ) fun t => congrArg Subtype.val (flow t)
  obtain ⟨a, z, o, e⟩ := formula K σ
  rw [dim, char, integral_ind Λ.isOpen (isChar_mat ρ).continuous (by simp [flow]) mean, Λ.index, Fintype.card_fin] at o
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ Module.finrank_pos.ne'⟩
  refine ⟨a, z, o, ?_⟩
  filter_upwards [Λ.cycles, eventually_primesAbove.2 h, e] with p cycles h e
  have fr := isFrobenius_frob K p
  generalize frob K p = θ at fr e
  obtain ⟨g, bij, u⟩ := cycles θ fr
  choose u val cls using u
  have pow v : ((g v)⁻¹ * θ * g v) ^ primeDegree v.1 = u v := by simpa [val] using conj_pow (a := (g v)⁻¹) (b := θ)
  have sums v (j : ℕ) : (ρ (u v ^ j)).1.trace = powerSum (α v) j :=
    (h v v.2).2 _ ⟨cls v, p, _, v.2, by simpa using fr.conj (g v)⁻¹, (pow v).symm⟩ ▸ Forms.trace_pow (mat ρ) (u v) j
  choose t sum prod using fun v => exists_roots (primeDegree_pos v) (α v)
  have trace (j : ℕ) : σ.char (θ ^ j) = ∑ v ∈ primesAbove E p, powerSum (t v) j := by
    rw [char, Automorphic.Tower.Cycles.ind_eq (π := .id Z) ⟨g, fun _ => rfl, bij⟩ Function.surjective_id (fun _ => primeDegree_pos _) pow
      (by rintro w _ rfl; exact ⟨w.2, rfl⟩) (isChar_mat ρ).map_conj (j := j) (u := θ ^ j) (.refl _), ← (primesAbove E p).sum_coe_sort]
    simp only [sums, sum]
  have roots : (σ.hom θ).charpoly.roots = ∑ v ∈ primesAbove E p, t v := Motives.Arithmetic.eq_of_power_sums fun j =>
    (Forms.trace_pow σ.hom θ j).symm.trans ((trace j).trans (map_sum (AddMonoidHom.mk' (powerSum · j) (powerSum_add · · j)) t _).symm)
  refine ⟨?_, fun s l => ?_⟩
  · have := (e 1 one_pos).trans (trace 1)
    rw [Nat.cast_one, one_mul] at this
    rw [this, Finset.sum_filter]
    simp +contextual only [sum, Nat.dvd_one]; simp [powerSum]
  rw [factorAt_unitary (σ.mem_unitary θ) p.2 (fun j l => by rw [e j l, ← map_pow]; rfl) l, ← euler_roots, roots]
  have split (s : Finset (Place E)) x : Forms.euler (∑ v ∈ s, t v) x = ∏ v ∈ s, Forms.euler (t v) x := by
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons _ _ _ ih => rw [Finset.sum_cons, Finset.prod_cons, euler_add, ih]
  rw [split, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun v k => ?_
  rw [prod, factor, show v.asIdeal.absNorm = _ from pnorm_eq_pow k, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul,
    Multiset.prod_map_inv]; rfl

end ModelCorollaries.Primes
