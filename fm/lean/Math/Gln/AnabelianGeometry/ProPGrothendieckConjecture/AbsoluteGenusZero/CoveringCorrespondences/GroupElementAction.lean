import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter
open scoped Classical
theorem ge_h1 {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {S : Set G} {l : G → ℚ_[p]} :
    l ∈ H1 p S ↔ Continuous l ∧ (∀ x y, l (x * y) = l x + l y) ∧ ∀ x ∈ S, l x = 0 := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp, by simp⟩
  | add a b _ _ h k => exact ⟨h.1.add k.1, fun x y => by simp only [Pi.add_apply, h.2.1, k.2.1]; ring, fun x m => by simp [h.2.2 x m, k.2.2 x m]⟩
  | smul c a _ h => exact ⟨h.1.const_smul c, fun x y => by simp only [Pi.smul_apply, h.2.1, smul_add], fun x m => by simp [h.2.2 x m]⟩

variable {p : ℕ} [Fact p.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {C C' : IntermediateField Ω F}
variable (C) in
def geT (u : ConstantPreservingAutomorphisms Ω F) : Ge C := if h : ∃ v : Ge C, ∀ z, u.1.1 z = v.1 z then h.choose else 1
theorem groupElement_eq_of_apply_eq {u : ConstantPreservingAutomorphisms Ω F} {v : Ge C} (h : ∀ z, u.1.1 z = v.1 z) : geT C u = v := by
  have k : ∃ v : Ge C, ∀ z, u.1.1 z = v.1 z := ⟨v, h⟩
  rw [geT, dif_pos k]
  exact Subtype.ext (AlgEquiv.ext fun z => (k.choose_spec z).symm.trans (h z))
variable (p C) in
def groupMapGerm : (Ge C → ℚ_[p]) →ₗ[ℚ_[p]] PadicGermSpace p Ω F where
  toFun l := ↑(l ∘ geT C)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem gof_groupMapGerm (l : Ge C → ℚ_[p]) : Gof l (groupMapGerm p C l) := ⟨_, rfl, fun _ _ h => congrArg l (groupElement_eq_of_apply_eq h)⟩
theorem ge_fix [IsAlgClosed Ω] (b : RingAut F) (h : ∀ z ∈ C, b z = z) : ∃ v : Ge C, ∀ z, b z = v.1 z :=
  ⟨⟨{ b with commutes' := fun c => h c.1 c.2 }, algEquiv_mem_geometricGroup_of_isAlgClosed C _⟩, fun _ => rfl⟩
theorem ge_ev [IsAlgClosed Ω] (hC : C.FG) : ∀ᶠ u in NearIdentityFilter₃ Ω F, ∃ v : Ge C, ∀ z, u.1.1 z = v.1 z := by
  obtain ⟨J, rfl⟩ := hC
  have h1 : ∀ᶠ u in NearIdentityFilter₃ Ω F, ∀ z ∈ J, u.1.1 z = z := (eventually_all_finset J).2 fun z _ =>
    mem_inf_of_left (mem_iInf_of_mem z (mem_principal_self _))
  have h2 : ∀ᶠ u in NearIdentityFilter₃ Ω F, u.1.2 = 1 := mem_inf_of_right (mem_principal_self _)
  filter_upwards [h1, h2] with u h k
  refine ge_fix _ fun z hz => ?_
  induction hz using adjoin_induction with
  | mem y hy => exact h y hy
  | algebraMap a => rw [u.2 a, k]; rfl
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]
theorem gof_iff_eq_groupMapGerm [IsAlgClosed Ω] (hC : C.FG) {l : Ge C → ℚ_[p]} {x} : Gof l x ↔ x = groupMapGerm p C l := by
  refine ⟨fun ⟨f, e, h⟩ => e.trans (Germ.coe_eq.2 ((ge_ev hC).mono fun u ⟨v, k⟩ => ?_)), fun e => e ▸ gof_groupMapGerm l⟩
  exact (h u v k).trans (congrArg l (groupElement_eq_of_apply_eq k).symm)
def geS (v : Ge C) : ConstantPreservingAutomorphisms Ω F := ⟨(v.1.toRingEquiv, 1), fun c => v.1.commutes (algebraMap Ω C c)⟩
theorem ge_per [Algebra.IsAlgebraic C F] (v : F ≃ₐ[C] F) (z : F) : ∃ k, 0 < k ∧ (v ^ k) z = z := by
  have h := Algebra.IsIntegral.isIntegral (R := C) z
  obtain ⟨a, b, lt, e⟩ := ((minpoly C z).rootSet_finite F).exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (v ^ n) z) fun n => by
    rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero h), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  refine ⟨b - a, by omega, (v ^ a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_cancel' lt.le]
  exact e.symm
theorem ge_lim [Algebra.IsAlgebraic C F] (v : Ge C) : Tendsto (fun n : ℕ => geS (v ^ n.factorial)) atTop (NearIdentityFilter₃ Ω F) := by
  refine tendsto_inf.2 ⟨tendsto_iInf.2 fun z => tendsto_principal.2 ?_, tendsto_principal.2 (.of_forall fun _ => rfl)⟩
  obtain ⟨k, h, e⟩ := ge_per v.1 z
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j, f⟩ := Nat.dvd_factorial h hn
  show (v.1 ^ n.factorial) z = z
  rw [f, pow_mul]
  exact (MulAction.stabilizer _ z).pow_mem (x := v.1 ^ k) e j
theorem ge_inj [Algebra.IsAlgebraic C F] {l l' : PadicH1OfSubfield p C} {x} (h : Gof l.1 x) (h' : Gof l'.1 x) : l = l' := by
  obtain ⟨f, e, h⟩ := h
  obtain ⟨f', e', h'⟩ := h'
  have pw : ∀ (l : PadicH1OfSubfield p C) v (n : ℕ), l.1 (v ^ n) = n * l.1 v := fun l v n => by
    have a := (ge_h1.1 l.2).2.1
    induction n with
    | zero => simpa using a 1 1
    | succ n ih => rw [pow_succ, a, ih]; push_cast; ring
  refine Subtype.ext (funext fun v => ?_)
  obtain ⟨n, k⟩ := ((ge_lim v).eventually (Germ.coe_eq.1 (e.symm.trans e'))).exists
  rw [h _ _ fun _ => rfl, h' _ _ fun _ => rfl, pw, pw] at k
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero) k
theorem ge_nu [IsAlgClosed Ω] (a : ConstantPreservingAutomorphisms Ω F) (r : Ge C' →* Ge C) (hc : Continuous r)
    (hr : ∀ u z, a.1.1 ((r u).1 z) = u.1 (a.1.1 z)) : ∀ u ∈ MaxProPUnramifiedKernel C' ∅ p, r u ∈ MaxProPUnramifiedKernel C ∅ p := by
  intro u hu
  rw [MaxProPUnramifiedKernel, Subgroup.mem_sInf] at hu ⊢
  rintro U ⟨h1, h2, ⟨e, h3⟩, h4⟩
  refine hu (U.comap r) ⟨h1.comap r, h2.preimage hc, ?_, fun V hV _ s hs => ?_⟩
  · obtain ⟨i, -, k⟩ := (Nat.dvd_prime_pow Fact.out).1 (h3 ▸ U.relIndex_dvd_index_of_normal r.range)
    exact ⟨i, (U.index_comap r).trans k⟩
  refine h4 (V.comap a.1.1.toRingHom) ⟨fun h => hV.1 (eq_top_iff.2 fun z _ => ?_), fun x hx => ?_⟩ (by simp) _ fun z hz => ?_
  · obtain ⟨y, rfl⟩ := a.1.1.surjective z
    exact (h ▸ ValuationSubring.mem_top y : y ∈ V.comap a.1.1.toRingHom)
  · obtain ⟨c, rfl⟩ := (IsAlgebraic.isIntegral hx).mem_range_algebraMap_of_minpoly_splits (K := Ω) (IsAlgClosed.splits _)
    change a.1.1 _ ∈ V
    rw [a.2]
    exact hV.2 _ (isAlgebraic_algebraMap _)
  · have := hs (a.1.1 z) hz
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
    rwa [← hr, ← map_sub, map_eq_zero, ← map_inv₀] at this
theorem ge_mv [IsAlgClosed Ω] [IsAlgClosed F] (hC : Cv C ∅) (hC' : Cv C' ∅) (a : ConstantPreservingAutomorphisms Ω F) (ha : ∀ z ∈ C, a.1.1 z ∈ C') (l : PadicH1OfSubfield p C) {x} (h : Gof l.1 x) :
    (∃ l' : PadicH1OfSubfield p C', CarriesFunctionTo a.1.1 l.1 l'.1) ∧ ∀ l' : PadicH1OfSubfield p C', CarriesFunctionTo a.1.1 l.1 l'.1 ↔ Gof l'.1 (ac p a x) := by
  have := hC.2.2.2.1
  have := hC'.2.2.2.1
  obtain ⟨r0, hc, hr⟩ := exists_continuous_restriction_hom (M := C) (M' := C') ((a.1.1.toRingHom.comp (algebraMap C F)).codRestrict C' fun z => ha z.1 z.2) a.1.1.toRingHom fun _ => rfl
  let r : Ge C' →* Ge C := (r0.comp (Ge C').subtype).codRestrict _ fun u => algEquiv_mem_geometricGroup_of_isAlgClosed C _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, a.1.1 ((r u).1 z) = u.1 (a.1.1 z) := fun u z => hr u.1 z
  obtain ⟨q1, q2, q3⟩ := ge_h1.1 l.2
  let m : PadicH1OfSubfield p C' := ⟨l.1 ∘ r, ge_h1.2 ⟨q1.comp h1, fun a b => by simp only [Function.comp, map_mul, q2], fun u hu => q3 _ (ge_nu a r h1 h3 u hu)⟩⟩
  have m1 : CarriesFunctionTo a.1.1 l.1 m.1 := fun u v e => congrArg l.1 (Subtype.ext (AlgEquiv.ext fun z => a.1.1.injective ((h3 v z).trans (e z))))
  have m2 : Gof m.1 (ac p a x) := by
    obtain ⟨f, rfl, k⟩ := h
    refine ⟨fun u => f (a⁻¹ * u * a), rfl, fun u v e => k _ _ fun z => ?_⟩
    show a.1.1.symm (u.1.1 (a.1.1 z)) = _
    rw [e, ← h3, RingEquiv.symm_apply_apply]
  refine ⟨⟨m, m1⟩, fun l' => ⟨fun k => ?_, fun k => ge_inj m2 k ▸ m1⟩⟩
  rwa [show l' = m from Subtype.ext (funext fun v => k (r v) v fun z => (h3 v z).symm)]

theorem ge_holds : GermsNatural := by
  intro p _ F _ _ _ C hC
  have := hC.2.2.2.1
  refine ⟨⟨LinearMap.ext fun x => x.inductionOn fun f => congrArg Germ.ofFun (funext fun u => congrArg f (by simp)),
    fun a b => LinearMap.ext fun x => x.inductionOn fun f => congrArg Germ.ofFun (funext fun u => congrArg f (by simp [mul_assoc]))⟩, ?_,
    fun C' a hC' ha l x h => ⟨(ge_mv hC hC' a ha l h).1, (ge_mv hC hC' a ha l h).2, fun k => ?_⟩⟩
  · let E := (groupMapGerm p C).domRestrict (PadicH1OfSubfield p C)
    have i : Function.Injective E := fun l l' e => ge_inj (gof_groupMapGerm l.1) (e.symm ▸ gof_groupMapGerm l'.1 : Gof l'.1 (E l))
    have g : E.range = GermSpanOfClasses p C := by
      rw [GermSpanOfClasses, ← Submodule.span_eq E.range]
      exact congrArg _ (Set.ext fun x => exists_congr fun l => eq_comm.trans (gof_iff_eq_groupMapGerm hC.1).symm)
    exact ⟨(LinearEquiv.ofInjective E i).trans (.ofEq _ _ g), fun l x => gof_iff_eq_groupMapGerm hC.1⟩
  · obtain ⟨w, e⟩ := ge_fix a.1.1 k
    have := ((ge_mv hC hC a (fun z m => (k z m).symm ▸ m) l h).2 l).1 fun u v f => by
      have : v * w = w * u := Subtype.ext (AlgEquiv.ext fun z => show v.1 (w.1 z) = w.1 (u.1 z) by rw [← e, ← e, f])
      have t := congrArg l.1 this
      rwa [(ge_h1.1 l.2).2.1, (ge_h1.1 l.2).2.1, add_comm, add_left_cancel_iff] at t
    rw [(gof_iff_eq_groupMapGerm hC.1).1 this, (gof_iff_eq_groupMapGerm hC.1).1 h]
end ProPGrothendieck.AbsoluteGenusZero.N
