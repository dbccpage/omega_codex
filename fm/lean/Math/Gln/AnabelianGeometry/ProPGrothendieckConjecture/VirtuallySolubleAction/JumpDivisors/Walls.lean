import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.JumpDivisors
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GeneratedRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Multiplicative Filter
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V]
theorem exists_padicInt_character_apply_one_eq {η : ℂ_[p]} {k : ℕ} (h : η ^ p ^ k = 1) : ∃ E ∈ FiniteOrderCharacters₂ p (Multiplicative ℤ_[p]), E (ofAdd 1) = η ∧ ∀ a, ((p : ℤ_[p]) ^ k ∣ a.toAdd → E a = 1) ∧ (IsPrimitiveRoot η (p ^ k) → E a = 1 → (p : ℤ_[p]) ^ k ∣ a.toAdd) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have q : ∀ a : ℤ_[p], (p : ℤ_[p]) ^ k ∣ a ↔ PadicInt.toZModPow k a = 0 := fun a => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  refine ⟨⟨⟨fun a => η ^ (PadicInt.toZModPow k a.toAdd).val, by simp⟩, fun u v => by simp only [toAdd_mul, map_add, ZMod.val_add, ← pow_eq_pow_mod _ h, pow_add]⟩,
    ((IsLocallyConstant.iff_continuous _).2 ((SurfaceGroupOuterActions.A.continuous_toZModPow_reduction k).comp continuous_toAdd)).comp fun z => η ^ z.val, ?_, fun a => ⟨fun o => by simp [(q _).1 o], fun o w => (q _).2 ?_⟩⟩
  · show η ^ _ = η
    rw [toAdd_ofAdd, map_one, ← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ h, pow_one]
  · exact (ZMod.val_eq_zero _).1 (Nat.eq_zero_of_dvd_of_lt (o.dvd_of_pow_eq_one _ w) (ZMod.val_lt _))
theorem exists_padicInt_character_isPrimitiveRoot (k : ℕ) : ∃ E ∈ FiniteOrderCharacters₂ p (Multiplicative ℤ_[p]), IsPrimitiveRoot (E (ofAdd 1)) (p ^ k) ∧ ∀ a, E a = 1 ↔ (p : ℤ_[p]) ^ k ∣ a.toAdd := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨ω, o⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ k)
  obtain ⟨E, a, rfl, b⟩ := exists_padicInt_character_apply_one_eq o.pow_eq_one
  exact ⟨E, a, o, fun z => ⟨(b z).2 o, (b z).1⟩⟩
theorem eventually_dvd_prime_pow_padicInt {a : ℤ_[p]} (h : a ≠ 0) : ∀ᶠ c in atTop, a ∣ (p : ℤ_[p]) ^ c := (eventually_ge_atTop a.valuation).mono fun c o => by
  rw [PadicInt.unitCoeff_spec h, Units.mul_left_dvd]; exact pow_dvd_pow _ o
theorem map_ofAdd_mul_eq_of_eq {M : Type} [Monoid M] [TopologicalSpace M] [T2Space M] {f g : Multiplicative ℤ_[p] →* M} (c : Continuous f) (d : Continuous g) {a b : ℤ_[p]} (e : f (ofAdd a) = g (ofAdd b)) (z) : f (ofAdd (z * a)) = g (ofAdd (z * b)) :=
  DFunLike.congr_fun (MeasureValuedCocycles.continuous_hom_padicInt_ext_one (f.comp (AddMonoidHom.mulRight a).toMultiplicative) (g.comp (AddMonoidHom.mulRight b).toMultiplicative) (c.comp (continuous_id.mul continuous_const : Continuous fun z : ℤ_[p] => z * a))
    (d.comp (continuous_id.mul continuous_const : Continuous fun z : ℤ_[p] => z * b)) (by simpa using e)) (ofAdd z)
variable (p) in
abbrev killedByPadicCharacters (y : V) : Prop := ∀ l : V →* Multiplicative ℤ_[p], Continuous l → l y = 1
theorem exists_padicInt_hom_ne_one_on_finset (Y : Finset V) (h : ∀ y ∈ Y, ¬ killedByPadicCharacters p y) : ∃ l : V →* Multiplicative ℤ_[p], Continuous l ∧ ∀ y ∈ Y, l y ≠ 1 := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨1, continuous_const, by simp⟩
  | insert y Y _ ih =>
    obtain ⟨l, c, a⟩ := ih fun z m => h z (Finset.mem_insert_of_mem m)
    obtain ⟨m, d, b⟩ : ∃ m : V →* Multiplicative ℤ_[p], Continuous m ∧ m y ≠ 1 := by simpa using h y (by simp)
    obtain ⟨n, o⟩ := ((insert y Y).finite_toSet.biUnion (t := fun z => {n : ℕ | l z * m z ^ n = 1}) fun z w => Set.Subsingleton.finite fun i u j v => by
      refine injective_pow_iff_not_isOfFinOrder.2 (fun k => ?_) (mul_left_cancel (u.trans v.symm))
      have := k.eq_one'
      rcases Finset.mem_insert.1 w with rfl | w
      exacts [b this, a z w (by simpa [this] using u)]).exists_notMem
    exact ⟨l * m ^ n, c.mul ((d.pow n).congr fun y => (MonoidHom.pow_apply ..).symm), fun z w u => o (Set.mem_biUnion w (by simpa using u))⟩
theorem finsupp_sum_eval_mem_boundedFunctions (a : V →₀ ℤ) : (fun ψ : Pt p V => a.sum fun y c => c * ψ y) ∈ BoundedCharacterFunctions p V := Submodule.subset_span (Exists.intro (fun _ => a) fun _ _ => tendsto_const_nhds)
theorem eval_mem_boundedFunctions (y : V) : (fun ψ : Pt p V => ψ y) ∈ BoundedCharacterFunctions p V := by simpa using finsupp_sum_eval_mem_boundedFunctions (p := p) (.single y 1)
def characterWall (t : V) (ζ : ℂ_[p]) : Set (Pt p V) := {ψ | Continuous ψ ∧ ψ t = ζ}
variable [IsTopologicalGroup V]
theorem mem_finiteOrderCharacters_of_isOpen_le_ker {U : Subgroup V} (o : IsOpen (U : Set V)) {ψ : Pt p V} (h : U ≤ ψ.ker) : ψ ∈ FiniteOrderCharacters₂ p V := (IsLocallyConstant.iff_exists_open _).2 fun y => ⟨_, o.preimage (continuous_const_mul y⁻¹), by simp, fun w m => by
  rw [← mul_inv_cancel_left y w, map_mul, show ψ (y⁻¹ * w) = 1 from h m, mul_one]⟩
section
variable [CompactSpace V]
theorem exists_pow_succ_eq_one_of_mem_finiteOrderCharacters {s : Pt p V} (h : s ∈ FiniteOrderCharacters₂ p V) : ∃ n, s ^ (n + 1) = 1 := by
  have := s.ker.quotient_finite_of_isOpen (h.isOpen_fiber 1)
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := s.ker))
  exact ⟨n, MonoidHom.ext fun y => (MonoidHom.pow_apply ..).trans ((map_pow s y _).symm.trans (e ▸ s.ker.pow_index_mem y))⟩
theorem exists_mem_ch_ne_one_of_additive {c : V → ℂ_[p]} (k : Continuous c) (a : ∀ u v, c (u * v) = c u + c v) {t} (h : c t ≠ 0) : ∃ s ∈ FiniteOrderCharacters₂ p V, s t ≠ 1 ∧ ∀ y, c y = 0 → s y = 1 := by
  let f : V →* Multiplicative ℂ_[p] := .mk' (fun y => ofAdd (c y)) a
  let N := (IsUltrametricDist.ball_openAddSubgroup ℂ_[p] (norm_pos_iff.2 h)).toAddSubgroup.toSubgroup.comap f
  have o : IsOpen (N : Set V) := Metric.isOpen_ball.preimage k
  have := N.quotient_finite_of_isOpen o
  have := N.finiteIndex_of_finite_quotient
  obtain ⟨I, _, _, ψ, -, s, w⟩ := exists_characters_of_finite_abelian_quotient (F := ℂ_[p]) N fun u v => Subgroup.mem_comap.2 (by simp)
  by_contra! z
  refine Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := I)) (.trans ?_ ((w t).2 fun m => (mem_ball_zero_iff.1 m).false))
  rw [Finset.sum_congr rfl fun i _ => by_contra fun n => let ⟨y, e, m⟩ := z _ (mem_finiteOrderCharacters_of_isOpen_le_ker o ((s _).1 ⟨i, rfl⟩)) n; m ((s _).1 ⟨i, rfl⟩ (show c y ∈ Metric.ball 0 _ by simpa [e] using h))]
  simp
theorem killedByPadicCharacters_of_finiteOrderCharacters {t : V} (h : ∀ s ∈ FiniteOrderCharacters₂ p V, s t = 1) : killedByPadicCharacters p t := fun l c => by_contra fun n =>
  let ⟨s, a, b, _⟩ := exists_mem_ch_ne_one_of_additive (c := fun y => zC p (l y).toAdd) (SurfaceActionWeightCriterion.continuous_zC.comp c) (by simp) (t := t) fun o => n (show (l t).toAdd = 0 by rwa [← norm_eq_zero, SenTheoryCharts.norm_zC₂, norm_eq_zero] at o); b (h s a)
theorem mem_submonoid_of_forall_eq_one (H : Submonoid (Pt p V)) (h : ∀ s ∈ H, s ∈ FiniteOrderCharacters₂ p V) {s} (m : s ∈ FiniteOrderCharacters₂ p V) (k : ∀ y, (∀ r ∈ H, r y = 1) → s y = 1) : s ∈ H := by
  obtain ⟨F, f⟩ := (m.isClopen_fiber 1).compl.isClosed.isCompact.elim_finite_subcover (fun r : H => {y | r.1 y = 1}ᶜ) (fun r => ((h _ r.2).isClopen_fiber 1).compl.isOpen) fun y o => by simpa using mt (k y) o
  choose n hn using fun r : H => exists_pow_succ_eq_one_of_mem_finiteOrderCharacters (h _ r.2)
  let A := Submodule.span ℂ_[p] ((⇑) '' (H : Set (Pt p V)))
  have e : (∏ r ∈ F, ∑ i ∈ Finset.range (n r + 1), ⇑(r.1 ^ i)) ∈ A := Finset.prod_induction _ (· ∈ A) (fun a b u v => (Submodule.span_mul_span _ _ _).le.trans (Submodule.span_mono (by
    rintro _ ⟨_, ⟨a, u, rfl⟩, _, ⟨b, v, rfl⟩, rfl⟩; exact ⟨_, mul_mem u v, rfl⟩)) (Submodule.mul_mem_mul u v)) (Submodule.subset_span ⟨1, one_mem _, rfl⟩) fun r _ => sum_mem fun i _ => Submodule.subset_span ⟨_, pow_mem r.2 i, rfl⟩
  by_contra o
  have := congrFun (Submodule.disjoint_def.1 ((linearIndependent_monoidHom V ℂ_[p]).disjoint_span_image (s := H) (t := Hᶜ) disjoint_compl_right) _ e (by
    convert (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft ℂ_[p] ⇑s) (Submodule.span _ ((⇑) '' (Hᶜ : Set (Pt p V)))))).2 (by
      rintro _ ⟨r, u, rfl⟩
      exact Submodule.subset_span ⟨s * r, fun w => o (by simpa [mul_assoc, ← pow_succ', hn ⟨r, u⟩] using mul_mem w (pow_mem u (n ⟨r, u⟩))), rfl⟩) e using 0
    refine iff_of_eq (congrArg _ (funext fun y => ?_))
    by_cases w : s y = 1
    · simp [w]
    obtain ⟨r, u, v⟩ := Set.mem_iUnion₂.1 (f w)
    have := geom_sum_mul (r.1 y) (n r + 1)
    rw [← MonoidHom.pow_apply, hn, MonoidHom.one_apply, sub_self, mul_eq_zero_iff_right (sub_ne_zero.2 v)] at this
    simp [Finset.prod_eq_zero (f := fun r : H => ∑ i ∈ Finset.range (n r + 1), r.1 y ^ i) u this])) 1
  simp [Finset.prod_eq_zero_iff, Nat.cast_add_one_ne_zero] at this
omit [IsTopologicalGroup V] in
theorem exists_padicInt_hom_eq_ofAdd_one_ker_le {l : V →* Multiplicative ℤ_[p]} (c : Continuous l) {y} (h : l y ≠ 1) : ∃ (m : V →* Multiplicative ℤ_[p]) (t : V), Continuous m ∧ m t = ofAdd 1 ∧ ∀ y, m y = 1 → l y = 1 := by
  replace c : Continuous fun y => ((l y).toAdd : ℚ_[p]) := continuous_subtype_val.comp c
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
  have q0 : ((l q).toAdd : ℚ_[p]) ≠ 0 := fun o => h (by simpa [o] using hq (Set.mem_univ y))
  have nm : ∀ u, ‖((l u).toAdd : ℚ_[p]) / ((l q).toAdd : ℚ_[p])‖ ≤ 1 := fun u => by rw [norm_div]; exact div_le_one_of_le₀ (hq (Set.mem_univ u)) (norm_nonneg _)
  exact ⟨.mk' (fun u => ofAdd (α := ℤ_[p]) ⟨_, nm u⟩) fun u v => Subtype.ext (show ((l (u * v)).toAdd : ℚ_[p]) / _ = _ / _ + _ / _ by simp [add_div]), q,
    (c.div_const _).subtype_mk nm, Subtype.ext (div_self q0), fun y o => Subtype.ext ((div_eq_zero_iff.1 (congrArg Subtype.val o)).resolve_right q0)⟩
end
variable (p V) in
def ocK : Prop := HasFreeFiniteRankHomology p V ∧ (∀ y, killedByPadicCharacters p y → ∀ ψ : Pt p V, Continuous ψ → ψ y = 1) ∧ (∀ R : Pt p V → Prop, HoldsOffThinSet R → HoldsAtGeneralFiniteOrderPoints R) ∧
  ∀ y, ¬ killedByPadicCharacters p y → ∃ (t : V) (l : V →* Multiplicative ℤ_[p]) (c : ℤ_[p]), Continuous l ∧ l t = ofAdd 1 ∧ c ≠ 0 ∧ ∀ m : V →* Multiplicative ℤ_[p], Continuous m → m y = ofAdd (c * (m t).toAdd)
variable (k : ocK p V) {S S' : Set (Pt p V)} {t : V} {l : V →* Multiplicative ℤ_[p]}
include k
theorem exists_one_parameter_subgroup_character_eq (t : V) : ∃ κ : Multiplicative ℤ_[p] →* V, Continuous κ ∧ κ (ofAdd 1) = t ∧ (∀ (m : V →* Multiplicative ℤ_[p]) a, Continuous m → m (κ (ofAdd a)) = ofAdd (a * (m t).toAdd)) ∧
    ∀ y c, (∀ m : V →* Multiplicative ℤ_[p], Continuous m → m y = ofAdd (c * (m t).toAdd)) → ∀ ψ : Pt p V, Continuous ψ → ψ y = ψ (κ (ofAdd c)) := by
  obtain ⟨⟨_, _, pp, -⟩, z, -⟩ := k
  have : MeasureValuedCocycles.Pf V := {}
  obtain ⟨κ, e, -⟩ := (CuspidalExtension.padicPowersInProPGroups_holds p).2.2 V (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ pp) t
  have a : ∀ (m : V →* Multiplicative ℤ_[p]) a, Continuous m → m (κ (ofAdd a)) = ofAdd (a * (m t).toAdd) := fun m a c => by
    simpa using map_ofAdd_mul_eq_of_eq (f := m.comp κ.toMonoidHom) (g := .id _) (c.comp κ.continuous) continuous_id (a := 1) (b := (m t).toAdd) (congrArg m e) a
  exact ⟨κ.toMonoidHom, κ.continuous, e, a, fun y c h ψ o => by rw [← inv_mul_cancel_right y (κ (ofAdd c)), map_mul, z _ (fun m w => by simp [a m c w, h m w]) ψ o, one_mul]; rfl⟩
theorem divisor_eq_of_subset (a : IsPrimeDivisorOfDisc S) (b : IsPrimeDivisorOfDisc S') (le : S ⊆ S') : S = S' := by
  obtain ⟨-, ⟨_, -⟩, gp, -, pd, -⟩ := boundedRingNoetherianFactorial_holds p V k.1
  obtain ⟨f, q, rfl⟩ := (pd _).1 a
  obtain ⟨g, q', rfl⟩ := (pd _).1 b
  obtain ⟨Ψ, e⟩ := gp _ ((Ideal.span_singleton_prime q.ne_zero).2 q)
  obtain ⟨Φ, m, o⟩ := le ⟨Ψ, e.ge (Ideal.mem_span_singleton_self f), rfl⟩
  obtain rfl := Subtype.ext o
  exact le.antisymm (Set.image_mono fun Φ => Ideal.mem_of_dvd (RingHom.ker (vl Φ)) (q.associated_of_dvd q' (Ideal.mem_span_singleton.1 (e.le m))).symm.dvd)
theorem divisor_image_mul_finiteOrderCharacter (a : IsPrimeDivisorOfDisc S) {s} (m : s ∈ FiniteOrderCharacters₂ p V) : IsPrimeDivisorOfDisc ((· * s) '' S) := by
  have := k.1.1
  have tr := fun s m => (boundedRingNoetherianFactorial_holds p V k.1).2.2.2.2.2 V id (· * s) s m continuous_id fun _ _ => rfl
  obtain ⟨n, e⟩ := exists_pow_succ_eq_one_of_mem_finiteOrderCharacters m
  have m' : s ^ n ∈ FiniteOrderCharacters₂ p V := by convert IsLocallyConstant.comp m (· ^ n) using 0; exact iff_of_eq (congrArg IsLocallyConstant (funext fun _ => MonoidHom.pow_apply ..))
  have e1 : ∀ ψ, ψ * s * s ^ n = ψ := fun ψ => by rw [mul_assoc, ← pow_succ', e, mul_one]
  have e2 : ∀ ψ, ψ * s ^ n * s = ψ := fun ψ => by rw [mul_right_comm, e1]
  obtain ⟨⟨φ, f, rfl⟩, ne, ⟨g, -, ⟨θ, -, t1, t2⟩, t3⟩, pr⟩ := a
  refine ⟨⟨_, tr _ m' φ f, Set.ext fun ψ => ⟨?_, fun o => ⟨_, ⟨o.1.mul m'.continuous, o.2⟩, e2 ψ⟩⟩⟩, ne.image _, ⟨_, tr _ m' φ f, ⟨θ * s, trivial, t1.mul m.continuous, fun o => t3 θ trivial t1 t2 ⟨t1, e1 θ ▸ o⟩⟩, ?_⟩,
    fun a u b v o => by simpa only [Set.forall_mem_image, Function.comp_apply] using pr _ (tr _ m a u) _ (tr _ m b v) fun ψ w => o _ ⟨ψ, w, rfl⟩⟩
  · rintro ⟨ψ, o, rfl⟩
    exact ⟨o.1.mul m.continuous, (congrArg φ (e1 ψ)).trans o.2⟩
  · rintro _ - - o ⟨ψ, w, rfl⟩
    exact o ((congrArg φ (e1 ψ)).trans w.2)
theorem holdsOffThinSet_comp_not_mem_divisor {O : Type} [Group O] [TopologicalSpace O] [CompactSpace O] {j : O →* V} (c : Continuous j) {T : Set (Pt p O)} (a : IsPrimeDivisorOfDisc T) {ψ : Pt p V} (d : Continuous ψ) (n : ψ.comp j ∉ T) : HoldsOffThinSet fun ψ : Pt p V => ψ.comp j ∉ T := by
  obtain ⟨⟨φ, f, rfl⟩, -⟩ := a
  exact ⟨_, (boundedRingNoetherianFactorial_holds p V k.1).2.2.2.2.2 O j (·.comp j) 1 (.const 1) c (fun _ _ => (mul_one _).symm) φ f, ⟨ψ, trivial, d, fun o => n ⟨d.comp c, o⟩⟩, fun _ _ _ o w => o w.2⟩
variable (c : Continuous l) (e : l t = ofAdd 1)
include c e
theorem padicInt_hom_eq_of_trivial_on_characterWall : IsPrimeDivisorOfDisc (characterWall t (1 : ℂ_[p])) ∧ (∀ S, IsPrimeDivisorOfDisc S → (∀ s ∈ FiniteOrderCharacters₂ p V, s t = 1 → s ∈ S) → S = characterWall t 1) ∧
    ∀ y, (∀ ψ ∈ characterWall t (1 : ℂ_[p]), ψ y = 1) → ∀ m : V →* Multiplicative ℤ_[p], Continuous m → m y = ofAdd ((l y).toAdd * (m t).toAdd) := by
  have := k.1.1
  obtain ⟨κ, k1, k2, k3, -⟩ := exists_one_parameter_subgroup_character_eq k t
  obtain ⟨-, ⟨_, -⟩, -, br, -, pb⟩ := boundedRingNoetherianFactorial_holds p V k.1
  let r := fun ψ : Pt p V => ψ * ψ.comp (κ.comp l⁻¹)
  have cj := continuous_id.mul (k1.comp c.inv)
  have r0 : ∀ ψ y, r ψ y = ψ (y * κ (l y)⁻¹) := fun ψ y => (map_mul ψ _ _).symm
  replace pb := pb V _ r 1 (.const 1) cj fun ψ y => (r0 ψ y).trans (mul_one _).symm
  have r1 : ∀ ψ : Pt p V, Continuous ψ → r ψ ∈ characterWall t 1 := fun ψ o => ⟨(o.comp cj).congr fun y => (r0 ψ y).symm, by simp [r0, e, k2]⟩
  have r2 : ∀ ψ ∈ characterWall t 1, r ψ = ψ := fun ψ o => by
    simp [r, ← MonoidHom.comp_assoc, MeasureValuedCocycles.continuous_hom_padicInt_ext_one (ψ.comp κ) 1 (o.1.comp k1) continuous_const (by simpa [k2] using o.2)]
  have f := sub_mem (eval_mem_boundedFunctions (p := p) t) (eval_mem_boundedFunctions 1)
  have pd : IsPrimeDivisorOfDisc (characterWall t (1 : ℂ_[p])) := ⟨⟨_, f, by simp [characterWall, sub_eq_zero]⟩, ⟨1, continuous_const, rfl⟩, ⟨_, f, by
      by_contra! o
      simpa [e] using killedByPadicCharacters_of_finiteOrderCharacters (t := t) (fun s m => by simpa [sub_eq_zero] using o s trivial m.continuous) l c, fun ψ _ _ o w => o (by simp [w.2])⟩, fun a u b v o =>
    (mul_eq_zero.1 (show (⟨_, (br _).1 (pb a u)⟩ * ⟨_, (br _).1 (pb b v)⟩ : Br p V) = 0 from Subtype.ext (funext fun Ψ => o _ (r1 _ Ψ.2)))).imp
      (fun z ψ w => r2 ψ w ▸ congrFun (congrArg Subtype.val z) ⟨ψ, w.1⟩) fun z ψ w => r2 ψ w ▸ congrFun (congrArg Subtype.val z) ⟨ψ, w.1⟩⟩
  refine ⟨pd, fun S a h => (divisor_eq_of_subset k pd a fun ψ w => ?_).symm, fun y h m o => ?_⟩
  · obtain ⟨⟨φ, f, rfl⟩, -⟩ := a
    refine ⟨w.1, by_contra fun n => ?_⟩
    obtain ⟨Y, y1, y2⟩ := k.2.2.1 (fun ψ => φ (r ψ) ≠ 0) ⟨_, pb φ f, ⟨ψ, trivial, w.1, by rwa [Function.comp_apply, r2 ψ w]⟩, fun _ _ _ => id⟩
    obtain ⟨m, m1, m2⟩ := exists_padicInt_hom_ne_one_on_finset Y y1
    obtain ⟨n, hn⟩ := ((eventually_all_finset Y).2 fun y o => eventually_dvd_prime_pow_padicInt (a := (m y).toAdd) (m2 y o)).exists
    obtain ⟨E, e1, -, e2⟩ := exists_padicInt_character_isPrimitiveRoot (p := p) (n + 1)
    have q : E.comp m ∈ FiniteOrderCharacters₂ p V := e1.comp_continuous m1
    refine y2 _ q (fun b o => k.2.1 b o _ q.continuous) (fun y o z => ?_) (h _ (by convert q.comp_continuous cj using 0; exact iff_of_eq (congrArg IsLocallyConstant (funext (r0 _)))) (r1 _ q.continuous).2).2
    exact n.lt_succ_self.not_ge ((pow_dvd_pow_iff PadicInt.prime_p.ne_zero PadicInt.prime_p.not_isUnit).1 (((e2 _).1 z).trans (hn y o)))
  · have := killedByPadicCharacters_of_finiteOrderCharacters (fun s w => (r0 s y).symm.trans (h _ (r1 s w.continuous))) m o
    rwa [map_mul, map_inv, map_inv, mul_inv_eq_one, ← ofAdd_toAdd (l y), k3 m _ o] at this
theorem pd_characterWall {ζ : ℂ_[p]} {n : ℕ} (h : ζ ^ p ^ n = 1) : IsPrimeDivisorOfDisc (characterWall t ζ) := by
  obtain ⟨E, e1, rfl, -⟩ := exists_padicInt_character_apply_one_eq h
  have q : ∀ m : V →* _, Continuous m → E.comp m ∈ FiniteOrderCharacters₂ p V := fun _ => e1.comp_continuous
  convert divisor_image_mul_finiteOrderCharacter k (padicInt_hom_eq_of_trivial_on_characterWall k c e).1 (q l c)
  refine Set.ext fun ψ => ⟨fun o => ⟨ψ * E.comp l⁻¹, ⟨o.1.mul (q _ c.inv).continuous, by simp [o.2, e, ← map_mul, -map_inv]⟩, MonoidHom.ext fun y => by simp [mul_assoc, ← map_mul, -map_inv]⟩, ?_⟩
  rintro ⟨ψ, o, rfl⟩
  exact ⟨o.1.mul (q l c).continuous, by simp [o.2, e]⟩
omit c e in
theorem exists_eq_characterWall (a : IsPrimeDivisorOfDisc S) (o : 1 ∈ S) {y} (n : ¬ killedByPadicCharacters p y) (h : ∀ ψ ∈ S, ψ y = 1) : ∃ (t : V) (l : V →* Multiplicative ℤ_[p]), Continuous l ∧ l t = ofAdd 1 ∧ S = characterWall t 1 := by
  obtain ⟨t, l, c, l1, l2, c0, w⟩ := k.2.2.2 y n
  obtain ⟨κ, k1, k2, -, k3⟩ := exists_one_parameter_subgroup_character_eq k t
  obtain ⟨N, z, d⟩ := (eventually_dvd_prime_pow_padicInt c0).exists
  have ct : ∀ ψ ∈ S, Continuous ψ := let ⟨_, _, e⟩ := a.1; fun ψ m => (e.le m).1
  refine ⟨t, l, l1, l2, divisor_eq_of_subset k a (padicInt_hom_eq_of_trivial_on_characterWall k l1 l2).1 fun ψ m => ⟨ct ψ m, ?_⟩⟩
  rcases a.2.2.2 _ (sum_mem (t := Finset.range (p ^ N)) fun i _ => eval_mem_boundedFunctions (t ^ i)) _ (sub_mem (eval_mem_boundedFunctions t) (eval_mem_boundedFunctions 1)) fun ψ m => by
    have := map_ofAdd_mul_eq_of_eq (f := ψ.comp κ) (g := 1) ((ct ψ m).comp k1) continuous_const (b := 0) ((k3 y c w ψ (ct ψ m)).symm.trans (h ψ m)) z
    rw [mul_comm, ← d, ← Nat.cast_pow, ← nsmul_one, ofAdd_nsmul, map_pow, MonoidHom.comp_apply, k2] at this
    simpa [this] using geom_sum_mul (ψ t) (p ^ N) with u | u
  · simpa [(Fact.out : p.Prime).ne_zero] using u 1 o
  · simpa [sub_eq_zero] using u ψ m
end ProPGrothendieck.VirtuallySolubleAction
