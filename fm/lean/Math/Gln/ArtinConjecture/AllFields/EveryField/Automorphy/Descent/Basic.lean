import Gln.ArtinConjecture.AllFields.Monodromy.PrincipalUnitPowers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import Gln.ArtinConjecture.AllFields.Monodromy.Basic
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
open ArtinSoluble
open LimitField (ofField)
variable {p : ℕ} {g : 𝔾 p} {w : Place p} {K L : IntermediateField ℚ Qb} [NumberField K] [NumberField L]

theorem mem_of : g ∈ ofField p K ↔ toAbsoluteGalois p g ∈ K.fixingSubgroup := .rfl
theorem of_le (h : K ≤ L) : ofField p L ≤ ofField p K := fun _ m => IntermediateField.fixingSubgroup_le h m
variable (K) in
theorem fixed_of : IsFixedField (ofField p K).toSubgroup := fun _ e => mem_of.2 (e ▸ one_mem _)
theorem index_of : (ofField p K).toSubgroup.index = Module.finrank ℚ K :=
  (Subgroup.index_comap_of_surjective K.fixingSubgroup (f := (toAbsoluteGalois p).toMonoidHom) toAbsGaloisRat_surjective).trans K.finrank_eq_fixingSubgroup_index.symm
theorem exists_res (h : Normal ℚ K) : ∃ f : 𝔾 p →* (K ≃ₐ[ℚ] K), f.ker = (ofField p K).toSubgroup :=
  ⟨.comp _ (toAbsoluteGalois p).toMonoidHom, (MonoidHom.comap_ker ..).symm.trans
    (congrArg (Subgroup.comap (toAbsoluteGalois p).toMonoidHom) (@IntermediateField.restrictNormalHom_ker _ _ _ _ _ K h))⟩
theorem normal_of (h : Normal ℚ K) : (ofField p K).toSubgroup.Normal := (exists_res h).elim fun f e => e ▸ f.normal_ker

theorem exists_of {U : LimitField p} (h : IsFixedField U.toSubgroup) : ∃ (K : IntermediateField ℚ Qb) (_ : NumberField K), U = ofField p K := by
  have e := Subgroup.comap_map_eq_self (f := (toAbsoluteGalois p).toMonoidHom) (H := U.toSubgroup) h
  obtain ⟨K, _, k⟩ := GQ.exists_field (U := U.toSubgroup.map (toAbsoluteGalois p).toMonoidHom) (by
    rw [← ((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).isOpen_preimage]
    exact (congrArg (fun H : Subgroup (𝔾 p) => IsOpen (H : Set (𝔾 p))) e).mpr U.isOpen)
  exact ⟨K, FrobeniusInertiaGalois₂.nf K, OpenSubgroup.toSubgroup_injective (by rw [← e, ← k]; rfl)⟩

theorem c_inv : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_left complexConjugation_sq₂

variable [hp : Fact p.Prime]

theorem inertia_cases (h : g ∈ w.I) : toAbsoluteGalois p g = 1 ∨ ∃ v : QPlace, w.char = Filter.Germ.const v.char ∧ toAbsoluteGalois p g ∈ v.I := by
  by_cases f : w.IsFixed
  · obtain ⟨v, e, -, -, b, -⟩ := f.exists_qPlace
    exact .inr ⟨v, e, b.mapsTo h⟩
  · exact .inl (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia f h)

theorem isOpen_dvd (n : ℕ) : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ n ∣ x} := by
  convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-n : ℤ)) (zpow_ne_zero _ (NeZero.ne _))
  ext x
  rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; rfl

theorem exists_root (odd : p ≠ 2) {N : ℕ} (hN : N.Prime) (lt : p < N) (u : ℤ_[p]ˣ) : ∃ v : ℤ_[p]ˣ, v ^ N = u := by
  obtain ⟨P, -, -, -, -, surj⟩ := OnePow.exists_pow odd (dvd_refl (p : ℤ_[p])) (NeZero.ne _)
  obtain ⟨d, e⟩ : (p : ℤ_[p]) ∣ u.1 ^ (p - 1) - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow,
      ZMod.pow_card_sub_one_eq_one (u.isUnit.map _).ne_zero]; simp
  obtain ⟨x, hx⟩ := surj d
  obtain ⟨y, rfl⟩ : (N : ℤ_[p]) ∣ x := (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.1 hN).2 lt.ne))).dvd
  obtain ⟨v, hv⟩ := P.val_isUnit y
  have k : v ^ N = u ^ (p - 1) := Units.ext (by
    push_cast; rw [hv, ← P.map_nsmul_eq_pow, nsmul_eq_mul, hx, ← e, add_sub_cancel])
  have := hp.1.two_le
  obtain ⟨a, b, c⟩ := (Nat.coprime_of_lt_prime (n := p - 1) (by omega) (by omega) hN).isCoprime
  refine ⟨u ^ a * v ^ b, ?_⟩
  rw [← zpow_natCast, mul_zpow, zpow_comm v, zpow_natCast v, k, ← zpow_natCast, ← zpow_mul, ← zpow_mul', ← zpow_add, c, zpow_one]

theorem eps_onto (odd : p ≠ 2) {H : Subgroup (𝔾 p)} (cl : IsClosed (H : Set (𝔾 p))) (m : g ∈ H) (a : (p : ℤ_[p]) ∣ eps p g - 1)
    (b : ¬ (p : ℤ_[p]) ^ 2 ∣ eps p g - 1) {u : ℤ_[p]ˣ} (h : (p : ℤ_[p]) ∣ u - 1) : ∃ x ∈ H, eps p x = u := by
  obtain ⟨P, ct, -, nat, -, surj⟩ := OnePow.exists_pow odd a (fun z => b (by simp [z]))
  obtain ⟨d, e⟩ : (eps p g : ℤ_[p]) - 1 ∣ u - 1 := by
    obtain ⟨c, e⟩ := a
    have : IsUnit c := by
      rw [← IsLocalRing.notMem_maximalIdeal, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact fun k => b (by rw [e, sq]; exact mul_dvd_mul_left _ k)
    rwa [e, this.mul_right_dvd]
  obtain ⟨y, hy⟩ := surj d
  obtain ⟨x, m, k⟩ := PadicInt.denseRange_natCast.induction_on (p := fun y => P y ∈ (fun x => (eps p x : ℤ_[p])) '' H) y
    ((cl.isCompact.image (Units.continuous_val.comp (eps p).continuous)).isClosed.preimage ct) fun n => ⟨g ^ n, pow_mem m n, by simp [nat]⟩
  exact ⟨x, m, Units.ext (k.trans (by rw [hy, ← e, add_sub_cancel]))⟩

theorem hom_tors {H : Subgroup (𝔾 p)} (f : H →ₜ* Multiplicative ℤ_[p]) {g : H} (h : IsOfFinOrder (cl H Set.univ g)) : f g = 1 := by
  obtain ⟨m, m0, e⟩ := h.exists_pow_eq_one
  have k : toCl H Set.univ (g ^ m) = 1 := by rwa [map_pow, ← cl_coe]
  have : f (g ^ m) = 1 := IsFiniteZpModule.eq_one (g := f (g ^ m)) fun U =>
    clKer_le_comap_open (S := .univ) f U (IsFiniteZpModule.exists_pow_mem U) (by simp) ((QuotientGroup.eq_one_iff _).1 k)
  simpa [m0.ne'] using this

theorem eps_tors (odd : p ≠ 2) {H : Subgroup (𝔾 p)} (mu : ∀ g : H, (p : ℤ_[p]) ∣ eps p g - 1) {g : H} (h : IsOfFinOrder (cl H Set.univ g)) :
    eps p g = 1 := by
  obtain ⟨P, ct, inj, -, -, surj⟩ := OnePow.exists_pow odd (dvd_refl (p : ℤ_[p])) (NeZero.ne _)
  have (g : H) : ∃ x, P x = eps p g := (mu g).elim fun d e => by simpa [← e] using surj d
  choose c hc using this
  have cc : Continuous c := (ct.isClosedEmbedding inj).continuous_iff.2
    ((Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val)).congr fun g => (hc g).symm)
  have mul (a b) : c (a * b) = c a + c b := inj (by simp [P.map_add_eq_mul, hc])
  have : c g = 0 := hom_tors ⟨.mk' (fun g => .ofAdd (c g)) mul, cc⟩ h
  exact Units.ext (by simp [← hc, this])

variable {x y : PadicAlgCl p}

theorem near_mul (a : ‖x - 1‖ < 1) : ‖y * x - 1‖ ≤ max ‖y - 1‖ ‖x - 1‖ := by
  rw [show y * x - 1 = (y - 1) * (x - 1) + (y - 1) + (x - 1) by ring]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le_max_right _ ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ le_rfl)))
  rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) a.le

theorem near_pow (a : ‖x - 1‖ < 1) (j : ℕ) : ‖x ^ j - 1‖ ≤ ‖x - 1‖ := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; exact (near_mul a).trans (max_le ih le_rfl)

theorem pow_near (a : ‖x - 1‖ < 1) {δ : ℝ} (h : 0 < δ) : ∃ n, ∀ j, p ^ n ∣ j → ‖x ^ j - 1‖ < δ := by
  have b : ‖(p : PadicAlgCl p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  have k (j n) : ‖x ^ (p ^ n * j) - 1‖ ≤ max ‖x - 1‖ ‖(p : PadicAlgCl p)‖ ^ n := by
    induction n with
    | zero => exact (near_pow a _).trans (by simpa using a.le)
    | succ n ih =>
      have e (y : PadicAlgCl p) : y ^ p - 1 = (y - 1) * (∑ i ∈ .range p, (y ^ i - 1) + p) := by simp [mul_geom_sum]
      rw [pow_succ, mul_right_comm, pow_mul, e, norm_mul, pow_succ]
      refine mul_le_mul ih ((IsUltrametricDist.norm_add_le_max ..).trans (max_le_max_right _ ?_)) (norm_nonneg _) (by positivity)
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => by rw [← pow_mul]; exact near_pow a _
  exact (exists_pow_lt_of_lt_one h (max_lt a b)).imp fun n l _ ⟨j, e⟩ => e ▸ (k j n).trans_lt l

theorem unr_tors {F : LimitField p} (ψ : ↥(w.D ⊓ F) →* PadicAlgCl p) (ct : Continuous ψ) (res : ∀ g, ‖ψ g - 1‖ < 1)
    (un : ∀ g, g.1 ∈ w.I → ψ g = 1) {g : ↥(w.D ⊓ F)} (h : IsOfFinOrder (cl (w.D ⊓ F) Set.univ g)) : ψ g = 1 := by
  by_contra ne
  obtain ⟨δ, d0, d1⟩ := exists_between (norm_sub_pos_iff.2 ne)
  obtain ⟨f, fI, fφ⟩ := w.exists_unramChar F
  obtain ⟨φ, hφ⟩ := w.exists_isFrob F
  lift φ to ↥(w.D ⊓ F) using ⟨hφ.mem_D, hφ.mem⟩
  obtain ⟨n, hn⟩ := pow_near (res φ) d0
  have o : IsOpen {y | (p : ℤ_[p]) ^ n ∣ (f y).toAdd ∧ δ < ‖ψ y - 1‖} :=
    ((isOpen_dvd n).preimage (continuous_toAdd.comp f.continuous)).inter (isOpen_lt continuous_const (ct.sub continuous_const).norm)
  obtain ⟨O, o, e⟩ := isOpen_induced_iff.1 o
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (o.preimage (continuous_const_mul g.1))
    (by simpa using e.superset ⟨by simp [hom_tors f h], d1⟩)
  obtain ⟨j, y, a, b⟩ := Place.Aux.approxK hφ g.2 M.toOpenSubgroup
  obtain ⟨i, hi, rfl⟩ : ∃ i : ↥(w.D ⊓ F), i.1 ∈ w.I ∧ (φ ^ j * i).1 = y := ⟨⟨_, w.I_le_D a.1, a.2⟩, a.1, by simp⟩
  obtain ⟨c, d⟩ := (Set.ext_iff.1 e (φ ^ j * i)).1 (by simpa using hM b)
  rw [map_mul, un i hi, mul_one, map_pow] at d
  refine d.not_gt (hn j (Int.natCast_dvd_natCast.1 ?_))
  simpa using (PadicInt.pow_p_dvd_int_iff (p := p) n j).1 (by simpa [fI i hi, fφ φ hφ] using c)

end ArtinAllFields.EF.EveryFieldAutomorphy.FixedFieldDescent
