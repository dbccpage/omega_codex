import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.AdicGroups.Norm
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.TraceDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.Cx.Adic
open NumberField Filter Topology Matrix ArtinSoluble.Z.K.Ad
variable {p : ℕ} [hp : Fact p.Prime] {K J : Type} [Field K] [NumberField K] [Fintype J] [DecidableEq J]

theorem split_idem {F : Type} [Field F] (P : Matrix J J F) (h : ∀ z, P *ᵥ P *ᵥ z = P *ᵥ z) :
    ∃ (g : ℕ) (a : Matrix J (Fin g) F) (b : Matrix (Fin g) J F), (∀ z, a *ᵥ b *ᵥ z = P *ᵥ z) ∧ ∀ z, b *ᵥ a *ᵥ z = z := by
  obtain ⟨g, ⟨e⟩⟩ : ∃ g, Nonempty (LinearMap.range P.mulVecLin ≃ₗ[F] Fin g → F) := ⟨_, ⟨(Module.finBasis F _).equivFun⟩⟩
  refine ⟨g, LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ e.symm.toLinearMap), LinearMap.toMatrix' (e.toLinearMap ∘ₗ P.mulVecLin.rangeRestrict), ?_, ?_⟩ <;>
    simp only [LinearMap.toMatrix'_mulVec]
  · simp
  · refine e.surjective.forall.2 ?_
    rintro ⟨_, z, rfl⟩
    exact congrArg e (Subtype.ext (by simpa using h z))

theorem chart_retract {Q V : Type} [AddCommGroup Q] [AddCommGroup V] [TopologicalSpace Q] [TopologicalSpace V] (i : Q →+ V) (r : V →+ Q)
    (ci : Continuous i) (cr : Continuous r) (ri : ∀ x, r (i x) = x) {E : V →+ J → ℚ_[p]} {S : (J → ℚ_[p]) →+ V} (cE : Continuous E) (cS : Continuous S)
    (ES : ∀ z, E (S z) = z) {P : Matrix J J ℚ_[p]} (hP : ∀ x, E (i (r x)) = P *ᵥ E x) :
    ∃ (g : ℕ) (e : Q →+ Fin g → ℚ_[p]) (s : (Fin g → ℚ_[p]) →+ Q), Continuous e ∧ Continuous s ∧ (∀ z, e (s z) = z) ∧ (∀ x, s (e x) = r (S (E (i x)))) ∧
      ∀ (H : V → V) (h : Q → Q) (M : Matrix J J ℚ_[p]), (∀ x, E (H x) = M *ᵥ E x) → (∀ x, ∃ y, i y = H x - x) → (∀ x, i (h x) = H (i x)) →
        ∃ A : Matrix (Fin g) (Fin g) ℚ_[p], (∀ x, e (h x) = A *ᵥ e x) ∧ A.det = M.det := by
  have fx : ∀ x, P *ᵥ E (i x) = E (i x) := fun x => by rw [← hP, ri]
  obtain ⟨g, a, b, ab, ba⟩ := split_idem P fun z => by rw [← ES z, ← hP, fx]
  refine ⟨g, .mk' (fun x => b *ᵥ E (i x)) (by simp [mulVec_add]), .mk' (fun z => r (S (a *ᵥ z))) (by simp [mulVec_add]),
    continuous_const.matrix_mulVec (cE.comp ci), cr.comp (cS.comp (continuous_const.matrix_mulVec continuous_id)), ?_⟩
  simp only [AddMonoidHom.mk'_apply]
  refine ⟨fun z => by rw [hP, ES, ← ab, ba, ba], fun x => by rw [ab, fx], fun H h M h1 h2 h3 => ⟨1 + b * (M - 1) * a, fun x => ?_, ?_⟩⟩
  · simp only [add_mulVec, ← mulVec_mulVec, ab, fx, h3, h1, one_mulVec, sub_mulVec, mulVec_sub, add_sub_cancel]
  rw [det_one_add_mul_comm]
  refine congrArg det (ext_iff_mulVec.2 fun z => ?_)
  obtain ⟨y, hy⟩ := h2 (S z)
  have := fx y
  rw [hy, map_sub, h1, ES] at this
  simp only [add_mulVec, ← mulVec_mulVec, ab, one_mulVec, sub_mulVec, this, add_sub_cancel]

variable (J) in
theorem Chart.pi (C : Chart K p) : ∃ (E : (J → Af K) →+ J × Fin C.d → ℚ_[p]) (S : (J × Fin C.d → ℚ_[p]) →+ J → Af K), Continuous E ∧ Continuous S ∧
    (∀ z, E (S z) = z) ∧ (∀ x, S (E x) = idem (wild p K) • x) ∧
    ∀ A : Matrix J J (Af K), ∃ M : Matrix _ _ ℚ_[p], M.det = (C.ρ A.det).det ∧ ∀ x, E (A *ᵥ x) = M *ᵥ E x :=
  ⟨.mk' (fun x a => C.e (x a.1) a.2) fun x y => by ext; simp,
    .mk' (fun z j => C.s fun i => z (j, i)) fun x y => funext fun j => C.s.map_add (fun i => x (j, i)) fun i => y (j, i),
    continuous_pi fun a => (continuous_apply a.2).comp (C.ce.comp (continuous_apply a.1)),
    continuous_pi fun j => C.cs.comp (continuous_pi fun i => continuous_apply (j, i)), by simp [C.es], fun x => funext fun j => C.se (x j),
    fun A => ⟨_, (det_det A C.ρ).symm, fun x => by ext; simp [mulVec, dotProduct, C.mul, Fintype.sum_prod_type]⟩⟩

variable (K J) in
def lat : AddSubgroup (J → Af K) := .pi .univ fun _ => (integralFiniteAdeles₈ K).toAddSubgroup
theorem mem_lat {x} : x ∈ lat K J ↔ ∀ j, x j ∈ integralFiniteAdeles₈ K := by simp [lat, AddSubgroup.mem_pi]
theorem co_lat : IsCompactOpenAddSubgroup (lat K J) := ⟨isCompact_univ_pi fun _ => isCompact_integral_finiteAdeles, isOpen_set_pi Set.finite_univ fun _ _ => isOpen_integral_finiteAdeles₂⟩

theorem idem_lat (T : J → Set (Pl K)) {x} (h : x ∈ lat K J) : (fun j => idem (T j) * x j) ∈ lat K J :=
  mem_lat.2 fun j => mul_mem (fun v => by by_cases m : v ∈ T j <;> simp [val_eq, ev_idem, m]) (mem_lat.1 h j)

theorem modulus_mulVecLin_eq_nm_det {A : Matrix J J (Af K)} {x : (Af K)ˣ} (e : A.det = x) : md (lat K J) A.mulVecLin.toAddMonoidHom = nm x := by
  obtain ⟨A, rfl⟩ := (isUnit_iff_isUnit_det A).2 ⟨x, e.symm⟩
  obtain rfl : GeneralLinearGroup.det A = x := Units.ext e
  obtain ⟨χ, hχ⟩ : ∃ χ : GL J (Af K) →* ℚ, ∀ A, χ A = md (lat K J) A.val.mulVecLin.toAddMonoidHom :=
    ⟨co_lat.char (fun A : GL J (Af K) => A.val.mulVecLin.toAddMonoidHom) (fun A => A.val.mulVecLin.continuous_on_pi) (by simp) (by simp), fun _ => rfl⟩
  have := char_eq_one (by simpa only [map_ofNat] using (IsUnit.mk0 (2 : K) two_ne_zero).map (algebraMap K (Af K))) stable_rank
    (χ.toHomUnits / (nm.comp GeneralLinearGroup.det).toHomUnits)
  simp only [MonoidHom.div_apply, div_eq_one] at this
  simp only [Units.ext_iff, MonoidHom.coe_toHomUnits, hχ, MonoidHom.comp_apply] at this
  refine this (fun B i h => ?_) A
  have s : ∀ x : Af K, Pi.single i x ∈ lat K J ↔ x ∈ integralFiniteAdeles₈ K := fun x =>
    mem_lat.trans ⟨fun h => by simpa using h i, fun h j => by by_cases e : j = i <;> simp [e, h]⟩
  rw [modulus_eq_modulus_comap_of_retract (AddMonoidHom.single (fun _ => Af K) i) (Pi.evalAddMonoidHom _ i) (by simp) _ (fun x m => (s _).2 (mem_lat.1 m i))
    (.mulLeft (GeneralLinearGroup.det B).val) _ fun x => funext fun j => ?_, nm_eq_modulus_mulLeft]
  · exact congrArg (md · _) (AddSubgroup.ext s)
  · by_cases e : j = i <;> simp [h, e, sub_mul]

theorem nm_part_wild_princ (T : Set (Pl K)) {a : Kˣ} (e : a.val = p) : nm (part (T ∩ wild p K) (princ a)) = ((p : ℚ) ^ ∑ᶠ v ∈ T, locDeg p v)⁻¹ := by
  have f := (wild_fin (K := K) p).inter_of_right T
  have le : ∀ v : Pl K, v.valuation K p ≤ 1 := fun v => by simpa using v.valuation_le_one (K := K) (p : 𝓞 K)
  rw [norm_eq_prod_absNorm_pow f.toFinset, finsum_mem_eq_sum_of_subset (t := f.toFinset), ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
  · refine Finset.prod_congr rfl fun v m => ?_
    rw [f.mem_toFinset] at m
    have := Ideal.absNorm_dvd_norm_of_mem m.2
    rw [← map_natCast (algebraMap ℤ (𝓞 K)), Algebra.norm_algebraMap] at this
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1 (show v.asIdeal.absNorm ∣ p ^ Module.finrank ℤ (𝓞 K) by exact_mod_cast this)
    obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat ((WithZero.log_le_iff_le_exp (by simpa using hp.out.ne_zero)).2 (le v))
    rw [Lc.valuation_part, if_pos m, coe_princ, val_alg, e, locDeg, hk, hn]
    simp [pow_mul']
  · exact fun v m => f.mem_toFinset.2 ⟨m.1, by_contra fun n => m.2 (by simp [locDeg, Lc.valuation_tame n])⟩
  · simp
  · exact fun v m => by rw [Lc.valuation_part, if_neg (mt f.mem_toFinset.2 m)]

theorem secondCountable (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [TopologicalSpace.SeparableSpace G]
    [(𝓝 (0 : G)).IsCountablyGenerated] : SecondCountableTopology G := by
  let _ := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : (_root_.uniformity G).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.secondCountable_of_separable G

theorem isAdic {Q : Submodule (Af K) (J → Af K)} {L : AddSubgroup Q} (c : IsCompactOpenAddSubgroup L) {g : ℕ} {e : Q →+ Fin g → ℚ_[p]} (q : IsQuotientMap e)
    (k : ∀ x, e x = 0 → idem (wild p K) • x = 0) : IsAdic p e where
  group := ⟨fun U hU => by
    obtain ⟨V, hV, le⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨m, m0, h⟩ := (hasBasis_box (0 : J → Af K)).mem_iff.1 hV
    exact ⟨⟨(boxGrp J .univ (m : K)).comap Q.subtype.toAddMonoidHom,
      (isClopen_box .univ (0 : J → Af K) (m := (m : K)) (by simpa using m0)).2.preimage continuous_subtype_val⟩, fun x hx => le (h hx)⟩⟩
  t2 := inferInstance
  compact := c.1.locallyCompactSpace_of_mem_nhds_of_addGroup (c.2.mem_nhds L.zero_mem)
  countable := by
    have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
    have := TopologicalSpace.SeparableSpace.of_denseRange _ (dense_diag (k := K) (n := J))
    have := (hasBasis_box (0 : J → Af K)).isCountablyGenerated
    have := secondCountable (J → Af K)
    exact TopologicalSpace.Subtype.secondCountableTopology (Q : Set (J → Af K))
  homeo := by
    obtain ⟨u, h⟩ := (IsUnit.mk0 (p : K) (by simpa using hp.out.ne_zero)).map (algebraMap K (Af K))
    simpa only [Units.smul_def, h, map_natCast, Nat.cast_smul_eq_nsmul] using isHomeomorph_smul (α := Q) u
  quot := AddMonoidHom.isOpenQuotientMap_of_isQuotientMap q
  tame U x hx := by
    obtain ⟨V, hV, le⟩ := (mem_nhds_subtype _ _ _).1 U.mem_nhds_zero
    obtain ⟨m, m0, h⟩ := absorb (isCompact_integral_finiteAdeles.image (f := fun c j => c * x.1 j) (continuous_pi fun j => continuous_mul_const _)) hV
    obtain ⟨r, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p hp.out.ne_one
    have := h _ ⟨idem (wild p K)ᶜ * algebraMap K _ ((p : K) ^ r)⁻¹, fun v => by
      rw [map_mul, val_alg]
      by_cases m : v ∈ wild p K
      · simp [val_eq, ev_idem, m]
      · simp [val_eq, ev_idem, m, Lc.valuation_tame m], rfl⟩
    refine ⟨n, hn, le (Set.mem_of_eq_of_mem (s := V) (x := n • x.1) (funext fun j => ?_) this)⟩
    have a : idem (wild p K) * x.1 j = 0 := congrArg (·.1 j) (k x hx)
    have b := congrArg (algebraMap K (Af K)) (mul_inv_cancel₀ (a := (p : K) ^ r) (by simp [hp.out.ne_zero]))
    rw [map_mul, map_pow, map_natCast, map_one] at b
    simp only [Pi.smul_apply]
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Kron.RestrictionOfScalars.idem_compl]
    linear_combination n * a - n * (1 - idem (wild p K)) * x.1 j * b

theorem exists_proj {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] (t : J → R) (h : ∀ j, t j * t j = t j) (Q : Submodule R (J → R))
    (hQ : ∀ x, x ∈ Q ↔ ∀ j, t j * x j = x j) : ∃ r : (J → R) →+ Q, Continuous r ∧ ∀ x, (r x).1 = fun j => t j * x j :=
  have m : ∀ x, t * x ∈ Q := by simp [hQ, ← mul_assoc, h]
  ⟨.mk' (fun x => ⟨t * x, m x⟩) fun x y => Subtype.ext (mul_add t x y), (continuous_const_mul t).subtype_mk m, fun _ => rfl⟩

set_option maxHeartbeats 400000 in
theorem main [IsTotallyComplex K] {g : ℕ} (T : J → Set (Pl K)) (Q : Submodule (Af K) (J → Af K)) (hQ : ∀ x, x ∈ Q ↔ ∀ j, idem (T j) * x j = x j)
    (hg : g = ∑ j, ∑ᶠ v ∈ T j, locDeg p v) : ∃ e : Q →+ Fin g → ℚ_[p], IsAdic p e ∧ (∀ x, e x = 0 ↔ idem (wild p K) • x = 0) ∧
      ∀ (A : GL J (Af K)) (h : Q →+ Q), (∀ x, A.val *ᵥ x - x ∈ Q) → (∀ x, (h x).1 = A.val *ᵥ x.1) → ActsOnOrientationBy e h (eps p .univ ℤ_[p] A.det⁻¹) := by
  obtain ⟨C⟩ := nonempty_chart K p
  obtain ⟨E, S, cE, cS, ES, SE, hM⟩ := C.pi J
  obtain ⟨r, cr, hr⟩ := exists_proj (fun j => idem (T j)) (fun j => Lc.idem_sq (T j)) Q hQ
  have ri : ∀ x : Q, r x.1 = x := fun x => Subtype.ext ((hr _).trans (funext ((hQ _).1 x.2)))
  obtain ⟨π, hπ⟩ : ∃ π : Matrix J J (Af K), ∀ x, π *ᵥ x = (r x).1 := ⟨diagonal fun j => idem (T j), fun x => by rw [hr]; exact funext (mulVec_diagonal _ _)⟩
  have st : ∀ x ∈ lat K J, (r x).1 ∈ lat K J := fun x m => by rw [hr]; exact idem_lat T m
  let i := Q.subtype.toAddMonoidHom
  have co := co_lat.retract i r continuous_subtype_val cr ri st
  have key : ∀ (A : Matrix J J (Af K)) (u : (Af K)ˣ) (h : Q →+ Q), A.det = u → (∀ x, A *ᵥ x - x ∈ Q) → (∀ x, (h x).1 = A *ᵥ x.1) →
      md ((lat K J).comap i) h = nm u := fun A u h h1 h2 h3 => by
    rw [← modulus_mulVecLin_eq_nm_det (A := 1 + (A - 1) * π) (x := u)]
    · refine (modulus_eq_modulus_comap_of_retract i r ri _ st h _ fun x => ?_).symm
      show (1 + (A - 1) * π) *ᵥ x = x - (r x).1 + (h (r x)).1
      simp only [add_mulVec, ← mulVec_mulVec, one_mulVec, sub_mulVec, hπ, h3]; abel
    rw [det_one_add_mul_comm, ← h1]
    refine congrArg det (ext_iff_mulVec.2 fun x => ?_)
    simp only [add_mulVec, ← mulVec_mulVec, one_mulVec, sub_mulVec, hπ, ri ⟨_, h2 x⟩, add_sub_cancel]
  obtain ⟨P, -, hP⟩ := hM π
  simp only [hπ] at hP
  obtain ⟨g', e, s, ce, cs, es, se, H⟩ := chart_retract i r continuous_subtype_val cr ri cE cS ES hP
  replace se : ∀ x, s (e x) = idem (wild p K) • x := fun x => by rw [se, SE]; exact ri (idem (wild p K) • x)
  have ker : ∀ x, e x = 0 ↔ idem (wild p K) • x = 0 := fun x => by rw [← se, map_eq_zero_iff s (Function.LeftInverse.injective es)]
  obtain rfl : g = g' := by
    have st' : ∀ x ∈ (lat K J).comap i, s (e x) ∈ (lat K J).comap i := fun x m => by rw [se]; exact idem_lat (fun _ => wild p K) m
    obtain ⟨h, hh⟩ : ∃ h : Q →+ Q, ∀ x, h x = x - s (e x) + s (nsmulAddMonoidHom p (e x)) :=
      ⟨AddMonoidHom.id Q - s.comp e + s.comp ((nsmulAddMonoidHom p).comp e), fun _ => rfl⟩
    have := (modulus_eq_modulus_comap_of_retract s e es _ st' _ h hh).trans (modulus_nsmul_padic (co.retract s e cs ce es st'))
    obtain ⟨a, ha⟩ := IsUnit.mk0 (p : K) (by simpa using hp.out.ne_zero)
    have d : ∀ x, diagonal (fun j => (part (T j ∩ wild p K) (princ a)).val) *ᵥ x = x + (idem (wild p K) * (p - 1)) • (r x).1 := fun x => funext fun j => by
      simp only [mulVec_diagonal, coe_part, coe_princ, ha, Kron.RestrictionOfScalars.idem_compl, ← idem_mul, hr, map_natCast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [key (diagonal fun j => (part (T j ∩ wild p K) (princ a)).val) (∏ j, part (T j ∩ wild p K) (princ a)) h (by simp)
      (fun x => by rw [d, add_sub_cancel_left]; exact Q.smul_mem _ (r x).2) fun x => by
        rw [d, hh, nsmulAddMonoidHom_apply, map_nsmul, se, ri]
        simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul_of_tower]; module] at this
    simp only [map_prod, nm_part_wild_princ _ ha, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hg, _root_.inv_inj] at this
    exact Nat.pow_right_injective hp.out.two_le (by exact_mod_cast this)
  refine ⟨e, isAdic co (.of_inverse cs ce es) fun x => (ker x).1, ker, fun A h h1 h2 => ?_⟩
  obtain ⟨M, m1, m2⟩ := hM A.val
  obtain ⟨B, b1, b2⟩ := H (A.val *ᵥ ·) h M m2 (fun x => ⟨⟨_, h1 x⟩, rfl⟩) h2
  have k := key A.val A.det h rfl h1 h2
  generalize (lat K J).comap i = L at co k
  refine ⟨B, L, b1, ⟨co.1, co.2, Set.subset_univ _⟩, eq_of_div_eq_one ?_⟩
  rw [C.coe_eps, Lc.part_univ, ← map_one C.cyc, ← inv_mul_cancel A.det, map_mul, C.cyc_apply A.det, ← k, b2, m1]
  simp only [md, idx, Rat.cast_div, Rat.cast_natCast, GeneralLinearGroup.val_det_apply]; ring

end ArtinAllFields.Cx.Adic
