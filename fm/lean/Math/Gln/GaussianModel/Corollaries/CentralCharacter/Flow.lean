import Gln.GaussianModel.Corollaries.Basic

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ModelCorollaries.Central

open GaussianFoundations Filter LanglandsGroupTheory Module NumberField
open GaussianFoundations.Ideles (Place Idele pnorm primeClass primeIdele realIdele level U ev arch inorm)
open Maass.Legs (primesAbove)
open Automorphic (IsChar)

variable {E : Type} [Field E] [NumberField E]

theorem prod_primeClass {p : Nat.Primes} (h : ∑ v ∈ primesAbove E p, primeDegree v = finrank ℚ E) :
    ∏ v ∈ primesAbove E p, (primeClass v : IdeleClasses E) = Ideles.real E (finrank ℚ E * Real.log p) := by
  classical
  have pos : (0 : ℝ) < p := mod_cast p.2.pos
  let a : Eˣ := .mk0 p.1 (Nat.cast_ne_zero.2 p.2.ne_zero)
  obtain ⟨x, e⟩ : ∃ x, (∏ v ∈ primesAbove E p, primeIdele v) * x = realIdele E (finrank ℚ E * Real.log p) * Ideles.diag a := ⟨_, mul_inv_cancel_left ..⟩
  have top : arch x.1 = 1 := by
    have := congr(arch ($e).1)
    simp only [Units.val_mul, map_mul, Units.coe_prod, map_prod, Ideles.arch_primeIdele, Finset.prod_const_one, one_mul, Ideles.arch_realIdele] at this
    rw [this, Ideles.diag_val, Units.val_mk0, map_natCast, map_natCast, ← map_natCast (algebraMap ℝ (mixedEmbedding.mixedSpace E)), ← map_mul]
    simp [neg_div, finrank_pos.ne', Real.exp_neg, Real.exp_log pos, p.2.ne_zero]
  have one : inorm x = 1 := by
    have := congrArg inorm e
    simp only [map_mul, map_prod, Ideles.inorm_primeIdele, Ideles.inorm_realIdele, Ideles.inorm_diag, Finset.prod_inv_distrib] at this
    rw [← Nat.cast_prod, Finset.prod_congr rfl fun v m => pnorm_eq_pow m, Finset.prod_pow_eq_pow_sum, h, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log pos, Nat.cast_pow] at this
    exact mul_left_cancel₀ (by positivity) this
  have le w : ‖ev w x.1‖ ≤ 1 := by
    have := congr(‖ev w ($e).1‖)
    simp only [Units.val_mul, map_mul, Units.coe_prod, map_prod, Ideles.ev_realIdele, one_mul, norm_mul, Ideles.diag_val, a, Units.val_mk0, map_natCast] at this
    by_cases m : w ∈ primesAbove E p
    · rw [Finset.prod_eq_single_of_mem w m fun v _ ne => Ideles.ev_primeIdele_ne ne.symm, Ideles.norm_ev_primeIdele] at this
      refine (mul_le_iff_le_one_right (inv_pos.2 (Ideles.pnorm_pos w))).1 (this.trans_le (Ideles.norm_lt_one_iff.1 ?_))
      simpa using (Ideles.norm_int_lt_iff w _).2 (Maass.Legs.mem_primesAbove.1 m)
    · rw [Finset.prod_eq_one fun v n => Ideles.ev_primeIdele_ne (ne_of_mem_of_not_mem n m).symm, norm_one, one_mul] at this
      exact this.trans_le (Ideles.norm_nat_le ..)
  have unit w : ‖ev w x.1‖ = 1 := (le w).antisymm <| by
    simpa only [one, one_pow, one_mul, Finset.prod_singleton] using Ideles.inorm_le (x := x) (r := 1) ⟨Ideles.norm_le_iff_normAtPlace.2 (by simp [top]), le⟩ {w}
  rw [← QuotientGroup.mk_prod]
  refine QuotientGroup.eq.2 ⟨x, Ideles.mem_level.2 ⟨top, fun w => ⟨unit w, by simpa [unit] using Ideles.norm_sub_le_max (ev w x.1) 1⟩⟩, eq_inv_mul_of_mul_eq ?_⟩
  have triv : QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 E) E) (Ideles.diag a) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨a, rfl⟩
  have := congrArg (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 E) E)) e
  rwa [map_mul, map_mul, triv, mul_one, map_prod] at this

theorem exists_order (ω : Ideles.Class E →ₜ* Circle) : ∃ k > 0, ∀ c ∈ U E 1, ω c ^ (k : ℕ) = 1 := by
  obtain ⟨N, ne, ker⟩ := Ideles.exists_U_le_ker ω
  have : CompactSpace (level E 1) := isCompact_iff_compactSpace.1 Ideles.isCompact_level
  let H := (level E N).subgroupOf (level E 1)
  have o : IsOpen (H : Set (level E 1)) := by
    convert (Ideles.isOpen_multiples ne).preimage (f := fun x : level E 1 => x.1.1 - 1) (by fun_prop) using 1
    ext x
    have m := Ideles.mem_level.1 x.2
    simp [H, Subgroup.mem_subgroupOf, Ideles.mem_level, m.1, (m.2 _).1, Ideles.mem_multiples]
  have := H.quotient_finite_of_isOpen o
  refine ⟨H.index, Nat.pos_of_ne_zero H.index_ne_zero_of_finite, ?_⟩
  rintro _ ⟨x, m, rfl⟩
  rw [← map_pow, ← map_pow]
  exact ker _ ⟨_, H.pow_index_mem ⟨x, m⟩, rfl⟩

theorem eq_of_pow {A : Type} [Monoid A] {f g : ℝ → A} (a : ∀ s t, f (s + t) = f s * f t) (b : ∀ s t, g (s + t) = g s * g t) {k : ℕ} (pos : 0 < k)
    (e : ∀ t, f t ^ k = g t ^ k) (t) : f t = g t := by
  have pow {f : ℝ → A} (a : ∀ s t, f (s + t) = f s * f t) (t) : f (k * t) = f t ^ k := by
    clear e
    induction k, pos using Nat.le_induction with
    | base => simp
    | succ k _ ih => rw [Nat.cast_succ, add_one_mul, a, ih, pow_succ]
  rw [← mul_div_cancel₀ t (Nat.cast_ne_zero.2 pos.ne'), pow a, pow b, e]

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {K : Integers.Cover Θ Z} (Λ : Labels K E)

def flow (t : ℝ) : Λ.group := ⟨Z.real t, RayClassTheory.real_mem Λ.isOpen t⟩

theorem flow_add (s t) : flow Λ (s + t) = flow Λ s * flow Λ t := Subtype.ext (Z.real_add s t)

theorem prod_conjHom [Fintype (Z ⧸ Λ.group)] : ∀ᶠ p in cofinite, ∀ u : Λ.group.normalCore, IsFrobenius K p u →
    ∏ c : Z ⧸ Λ.group, Λ.conjHom le_rfl c.out⁻¹ u = Ideles.real E (finrank ℚ E * Z.pos u) := Λ.cycles.mono fun p h u fr => by
  obtain ⟨g, bij, names⟩ := h u fr
  have card : ∑ v ∈ primesAbove E p, primeDegree v = finrank ℚ E := by
    rw [← Λ.index, Subgroup.index, ← Nat.card_eq_of_bijective _ bij, Nat.card_eq_fintype_card, Fintype.card_sigma, ← Finset.sum_coe_sort]
    simp only [Fintype.card_fin]
  have same (j : ℕ) (x : Z) : Λ.conjHom le_rfl (↑(u.1 ^ j * x) : Z ⧸ Λ.group).out⁻¹ u = Λ.conjHom le_rfl x⁻¹ u := by
    obtain ⟨y, e⟩ := QuotientGroup.mk_out_eq_mul Λ.group (u.1 ^ j * x)
    refine Takes.unique (φ := Λ.cls) ⟨_, ?_, rfl⟩ (Takes.conj (ρ := Λ.cls) ⟨⟨_, u.2 x⁻¹⟩, rfl, rfl⟩ y⁻¹.2)
    change _ * _ * _ = y.1⁻¹ * (_ * _ * _) * y.1⁻¹⁻¹
    rw [e]; group
  rw [fr.pos, ← prod_primeClass card, ← bij.prod_comp, Fintype.prod_sigma, ← (primesAbove E p).prod_coe_sort]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨w, val, cls⟩ := names v
  simp only [same, Fin.prod_const, ← map_pow, ← cls]
  exact congrArg Λ.cls (Subtype.ext (.trans (by rw [← congrArg (_ * ·) (inv_inv (g v))]; rfl) val.symm))

variable [Integers.Large L]

theorem cls_flow : ∀ t, Λ.cls (flow Λ t) = Ideles.real E t := by
  have : Λ.group.FiniteIndex := ⟨Λ.index ▸ finrank_pos.ne'⟩
  have := Fintype.ofFinite (Z ⧸ Λ.group)
  let δ : Λ.group.normalCore →ₜ* IdeleClasses E :=
    ⟨.mk' (fun u => (∏ c : Z ⧸ Λ.group, Λ.conjHom le_rfl c.out⁻¹ u) / (Ideles.real E (finrank ℚ E * Z.pos u) : IdeleClasses E)) fun u w => by
      simp only [map_mul, Finset.prod_mul_distrib, Subgroup.coe_mul, Z.pos_mul, mul_add, Ideles.real_add, QuotientGroup.mk_mul]
      exact mul_div_mul_comm ..,
    (continuous_finsetProd _ fun _ _ => map_continuous _).div'
      (QuotientGroup.continuous_mk.comp (Ideles.continuous_real.comp ((Z.continuous_pos.comp continuous_subtype_val).const_mul _)))⟩
  obtain ⟨-, m, pos, one⟩ := exists_pow_eq_one (N := K) Λ.isOpen_core (fun _ : Unit => toClassFlow.comp δ) <| (prod_conjHom Λ).mono fun p h u fr => by
    have : toClassFlow.comp δ u = 1 := (congrArg toClassFlow (div_eq_one.2 (h u fr))).trans (map_one _)
    simp [this]
  refine eq_of_pow (by simp [flow_add]) (by simp [Ideles.real_add]) (mul_pos (finrank_pos (R := ℚ) (M := E)) pos) fun t => ?_
  let u : Λ.group.normalCore := ⟨_, RayClassTheory.real_mem Λ.isOpen_core t⟩
  have central g : Λ.conjHom le_rfl g u = Λ.cls (flow Λ t) := congrArg Λ.cls (Subtype.ext (mul_inv_eq_of_eq_mul (Z.real_comm t g).symm))
  have pow (d : ℕ) : (Ideles.real E (d * t) : IdeleClasses E) = (Ideles.real E t : IdeleClasses E) ^ d := by
    induction d <;> simp [add_mul, Ideles.real_add, pow_succ, *]
  have : ((∏ c : Z ⧸ Λ.group, Λ.conjHom le_rfl c.out⁻¹ u) / (Ideles.real E (finrank ℚ E * Z.pos (Z.real t)) : IdeleClasses E)) ^ m = 1 :=
    injective_toClassFlow (by rw [map_pow, map_one]; exact one u)
  simp only [central, Finset.prod_const, Finset.card_univ, Z.pos_real, pow] at this
  rwa [Fintype.card_eq_nat_card, ← Subgroup.index, Λ.index, div_pow, div_eq_one, ← pow_mul, ← pow_mul] at this

variable {Λ}

theorem frequency {χ : Λ.group → ℂ} (c : IsChar 1 χ) (ω : Ideles.Class E →ₜ* Circle)
    (h : ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → χ u = ω (primeClass v)) : ∀ t, χ (flow Λ t) = ω (Ideles.real E t) := by
  obtain ⟨k, pos, order⟩ := exists_order ω
  obtain ⟨η, e⟩ : ∃ η : IdeleClasses E →ₜ* Circle, ∀ c : Ideles.Class E, η c = ω c ^ k :=
    ⟨⟨QuotientGroup.lift _ (ω.toMonoidHom ^ k) order, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (ω.continuous.pow k)⟩, fun _ => rfl⟩
  have same := Statement.chebotarev (Λ := Λ) (n := 1) (d := 1) (f := (χ · ^ k)) (f' := fun u => η (Λ.cls u))
    (Automorphic.isChar_one_iff.2 ⟨c.continuous.pow k, by simp [c.norm_eq], by simp [c.map_mul, mul_pow]⟩)
    (Automorphic.isChar_one_iff.2 ⟨continuous_subtype_val.comp (η.comp Λ.cls).2, fun _ => Circle.norm_coe _, by simp⟩)
    (h.mono fun v h u f => by simp [h u f, f.cls, e])
  exact eq_of_pow (by simp [flow_add, c.map_mul]) (by simp [Ideles.real_add]) pos fun t => by simp [same, cls_flow, e]

end ModelCorollaries.Central
