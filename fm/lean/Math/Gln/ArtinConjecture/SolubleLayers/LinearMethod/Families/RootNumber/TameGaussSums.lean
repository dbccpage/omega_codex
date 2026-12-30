import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.EpsilonFactorTwist

noncomputable section
namespace ArtinSoluble.L.Fam.RootNumber₂
open Filter Topology Function FamilyFunctionalEquation
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall ofRoots almostAll)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k : GQ → ℤ} {π π₁ : Form} {v : QPlace} {χ : GQ → ℂ_[p]}

variable (p) in
def U : Submonoid ℂ_[p] where
  carrier := {z | ‖z - 1‖ < 1}
  one_mem' := by simp
  mul_mem' {x y} (a : _ < _) (b : _ < _) := by
    rw [Set.mem_setOf_eq, show x * y - 1 = (x - 1) * (y - 1) + ((x - 1) + (y - 1)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a b.le)
      ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)))

variable {z : ℂ_[p]}

theorem mem_U : z ∈ U p ↔ ‖z - 1‖ < 1 := .rfl

theorem U.inv (h : z ∈ U p) : z⁻¹ ∈ U p := by
  rw [mem_U] at *
  have n : ‖z‖ = 1 := by simpa [h.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := 1) (by simpa using h.ne)
  rwa [← one_div, div_sub_one (by rintro rfl; simp at n), norm_div, n, div_one, norm_sub_rev]

theorem U.neg_one (odd : p ≠ 2) : -1 ∉ U p := fun h => (mem_U.1 h).ne (by
  rw [← (C.Zeta.FunctionalEquation₂.UnramifiedUnits.nat (mt (Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 odd)).2.2]; norm_num)

theorem U.zp {a : ℤ_[p]} (h : (p : ℤ_[p]) ∣ a - 1) : algebraMap ℚ_[p] ℂ_[p] a ∈ U p := by
  rw [mem_U, ← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap']; exact (PadicInt.norm_lt_one_iff_dvd _).2 h

section
variable {α M : Type} [CommMonoid M]

theorem prod_pairs {N : Submonoid M} {f : α → M} (fin : (mulSupport f).Finite) {i : α → α} (h : Involutive i) (ne : ∀ a, i a ≠ a)
    (m : ∀ a, f a * f (i a) ∈ N) : ∏ᶠ a, f a ∈ N := by
  obtain ⟨_, -⟩ := exists_wellOrder α
  have F (P : α → Prop) [DecidablePred P] : (mulSupport fun a => if P a then f a else 1).Finite := fin.subset fun a => by simp
  have e (a) : f a = (if a < i a then f a else 1) * if i a < a then f a else 1 := by rcases (ne a).lt_or_gt with h | h <;> simp [h, h.not_gt]
  rw [finprod_congr e, finprod_mul_distrib (F _) (F _), ← finprod_comp (g := fun a => if i a < a then f a else 1) i h.bijective,
    ← finprod_mul_distrib (F _) (by exact (F fun a => i a < a).preimage h.injective.injOn)]
  refine finprod_induction _ N.one_mem (fun _ _ => N.mul_mem) fun a => ?_
  rw [h a]; split_ifs <;> simp [m]

theorem prod_cosets [Group α] {G H : Subgroup α} [G.FiniteIndex] (le : G ≤ H) {f : α → M} (h : ∀ g, ∀ a ∈ H, f (g * a) = f g) {n} (e : ∀ g, f g ^ n = 1)
    (d : n ∣ G.relIndex H) : ∏ᶠ σ : α ⧸ G, f σ.out = 1 := by
  have := Subgroup.finiteIndex_of_le le
  have := Fintype.ofFinite (α ⧸ H)
  have := Fintype.ofFinite (H ⧸ G.subgroupOf H)
  obtain ⟨m, d : Nat.card _ = _⟩ := d
  rw [finprod_eq_of_bijective (g := fun σ => f σ.1.out) _ (Subgroup.quotientEquivProdOfLE le).bijective fun σ => ?_]
  · simp [finprod_eq_prod_of_fintype, Fintype.prod_prod_type, ← Nat.card_eq_fintype_card, d, pow_mul, e]
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective σ
  obtain ⟨a, x⟩ := QuotientGroup.mk_out_eq_mul G g
  obtain ⟨b, y⟩ := QuotientGroup.mk_out_eq_mul H g
  rw [x, h _ _ (le a.2), ← h _ _ b.2, ← y]; rfl
end

open C.Zeta.TateFactors C.Zeta.FunctionalEquation₂ in
theorem epsilon_mul_sign_mem_principalUnits {x : WeilDeligneTheory.Pt} (ι : ℂ →+* ℂ_[p]) {θ : x.Kˣ →* ℂˣ} (c : Continuous θ) (n : ¬ p ∣ x.v.asIdeal.absNorm) (q : (x.v.asIdeal.absNorm : ℂ_[p]) ∈ U p)
    (h : ∀ u, ι (θ u) ∈ U p) : ι ((dx x).real x.O * (FamilyFunctionalEquation.ep θ * if WeilDeligneTheory.cond x θ = 0 then 1 else -1)) ∈ U p := by
  have v0 : ((dx x).real x.O : ℂ) ≠ 0 := ne_zero_pow two_ne_zero (right_ne_zero_of_mul_eq_one (vol_sq x))
  split_ifs with e
  · obtain ⟨γ, k⟩ := epsilonFactor_of_unramified x
    rw [mul_one, FamilyFunctionalEquation.ep, ← epsilonFactor_zero, (k θ c e).1, mul_inv_cancel_left₀ v0]; exact h _
  have tr := C.Zeta.FunctionalEquation₂.tame ι n c fun u _ => h u
  obtain ⟨Q, _, u, ζ, m, z, g⟩ := exists_gauss x
  obtain ⟨-, a, -⟩ := tame_num x
  have b := g θ tr
  rw [gauss_ram c e, if_pos (by have := ClassFieldsTheory.H.cond_le (m := 1) tr; omega), inv_eq_iff_eq_inv] at b
  have q0 := abs_ne x.v
  simp only [g 1 fun _ _ _ => rfl, MonoidHom.one_apply, Units.val_one, mul_one, mul_assoc, ← Finset.mul_sum] at a b
  replace a := mul_left_cancel₀ (div_ne_zero v0 q0) (a.trans (mul_neg_one _).symm)
  have : ι (-∑ i, ζ i * θ (u i)) ∈ U p := by
    rw [mem_U, ← ι.map_one, ← map_sub, neg_sub_comm, ← a, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_induction _ (‖·‖ < 1) (fun _ _ a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)) (by simp) fun i _ => ?_
    rw [← mul_one_sub, ι.map_mul, norm_mul, (UnramifiedUnits.root (mt hp.1.dvd_of_dvd_pow n) ((ι.map_pow _ _).symm.trans ((congrArg ι (z i)).trans ι.map_one))).2.2,
      one_mul, ι.map_sub, ι.map_one, norm_sub_rev]
    exact h _
  rw [FamilyFunctionalEquation.ep, b]
  generalize ∑ i, ζ i * θ (u i) = s at this
  have := mul_mem q (U.inv this)
  rw [← map_inv₀, ← map_natCast ι, ← map_mul] at this
  convert this using 2; field_simp

open NumberField in
theorem mem_different {K : Type} [Field K] [NumberField K] (e : K ≃+* K) {x} (h : x ∈ differentIdeal ℤ (𝓞 K)) :
    RingOfIntegers.mapRingEquiv e x ∈ differentIdeal ℤ (𝓞 K) := by
  have m (x) : x ∈ differentIdeal ℤ (𝓞 K) ↔ algebraMap _ K x ∈ IsLocalization.coeSubmodule K (differentIdeal ℤ (𝓞 K)) :=
    RingOfIntegers.coe_injective.mem_set_image.symm
  simp only [m, coeSubmodule_differentIdeal ℤ ℚ, Submodule.mem_div_iff_forall_mul_mem, Submodule.mem_traceDual, Submodule.mem_one,
    forall_exists_index, forall_apply_eq_imp_iff, Algebra.traceForm_apply] at h ⊢
  refine e.surjective.forall.2 fun y hy => ?_
  obtain ⟨z, k⟩ := h y fun z => by
    rw [← Algebra.trace_eq_of_algEquiv (.ofRingEquiv (f := e) (by simp)), map_mul]; exact hy (RingOfIntegers.mapRingEquiv e z)
  exact ⟨RingOfIntegers.mapRingEquiv e z, (congrArg e k).trans (map_mul ..)⟩

structure Invol (G : Subgroup GQ) (j : GQ) : Prop where
  conj : ∀ g ∈ G, j * g * j⁻¹ ∈ G
  sq : j * j ∈ G

variable {K : IntermediateField ℚ Qb} [NumberField K] {j : GQ}

theorem place_smul_of_mem (h : j ∈ grp K) (v) : pl K (j • v) = pl K v := ((C.Zeta.place_eq_iff_exists_smul K).2 ⟨j, h, rfl⟩).symm

theorem Invol.act (h : Invol (grp K) j) : ∃ i, Involutive i ∧ ∀ v, pl K (j • v) = i (pl K v) := by
  have e (v) : pl K (j • v) = pl K (j • lft (pl K v)) := by
    obtain ⟨g, m, e⟩ := (C.Zeta.place_eq_iff_exists_smul K).1 (place_liftedPlace (pl K v)).symm
    rw [← e, ← place_smul_of_mem (h.conj g m)]; simp [mul_smul]
  exact ⟨fun w => pl K (j • lft w), (C.Zeta.place_surjective_of_field K).forall.2 fun v => by simp only [← e, smul_smul, place_smul_of_mem h.sq], e⟩

open NumberField C.Zeta.TateFactors in
theorem Invol.vol (h : Invol (grp K) j) (v) : (dx (WeilDeligneTheory.ptV K (pl K (j • v)))).real (WeilDeligneTheory.Pt.O _) = (dx (WeilDeligneTheory.ptV K (pl K v))).real (WeilDeligneTheory.Pt.O _) := by
  let f : K →+* K := (j.toRingHom.comp (algebraMap K Qb)).codRestrict K fun x => (InfiniteGalois.fixedField_fixingSubgroup K).le fun g =>
    show g.1 (j x) = j x from (by simpa [mul_assoc] using (mul_mem (h.conj g g.2) h.sq x).trans (h.sq x).symm)
  have i : Involutive f := fun x => Subtype.ext (h.sq x)
  let e := RingOfIntegers.mapRingEquiv (.ofBijective f i.bijective)
  have a : (pl K (j • v)).asIdeal = (pl K v).asIdeal.map e := Ideal.ext (e.surjective.forall.2 fun x => by
    rw [Ideal.apply_mem_of_equiv_iff]; exact Ideal.smul_mem_pointwise_smul_iff (a := j) (S := v.ideal) (x := algebraMap (𝓞 K) AlgebraicIntegers₃ x))
  have b : (differentIdeal ℤ (𝓞 K)).map e = differentIdeal ℤ (𝓞 K) := Ideal.ext (e.surjective.forall.2 fun x =>
    Ideal.apply_mem_of_equiv_iff.trans ⟨mem_different _, fun h => (RingOfIntegers.ext (i x) : e (e x) = x) ▸ mem_different _ h⟩)
  clear_value e
  simp only [vol_O, dif_eq, ClassFieldsTheory.H.q_eq, show ∀ w, (WeilDeligneTheory.ptV K w).v = w from fun _ => rfl, a]
  congr 4
  · exact (Nat.card_congr (Ideal.quotientEquiv _ _ e rfl).toEquiv).symm
  · refine (congrArg _ b.symm).trans (multiplicity_eq_of_emultiplicity_eq (emultiplicity_eq_emultiplicity_iff.2 fun n => ?_))
    change (pl K v).asIdeal.map e ^ n ∣ (differentIdeal ℤ (𝓞 K)).map e ↔ (pl K v).asIdeal ^ n ∣ differentIdeal ℤ (𝓞 K)
    rw [← Ideal.map_pow, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective _ e.bijective]

end ArtinSoluble.L.Fam.RootNumber₂
