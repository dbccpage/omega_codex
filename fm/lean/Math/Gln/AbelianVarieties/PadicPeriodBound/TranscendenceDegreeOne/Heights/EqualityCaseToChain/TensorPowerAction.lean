import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part13
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.Main

open Matrix Fintype Polynomial
noncomputable section
namespace TranscendenceDegreeOne.E.FG
open Classical MumfordTateTateForms MumfordTateTateForms.LG

theorem cls {A G Q : Type} [Group A] [Group G] [Fintype G] [Group Q] [Fintype Q] (D : A →* G) (q : A →* Q) (s : Function.Surjective q)
    (k : ∀ τ, D τ = 1 → q τ = 1) : ∃ (rep : G → G) (cl : G → Q), (∀ σ σ', rep σ = rep σ' ↔ ∃ τ, σ = D τ * σ') ∧ (∀ σ, rep (rep σ) = rep σ) ∧
      (∀ σ a, cl σ = a ↔ ∃ τ, q τ = a ∧ σ = D τ * rep σ) ∧ ∀ a, Set.ncard {σ | cl σ = a} * card Q = card G := by
  let R : Setoid G := ⟨fun σ σ' => ∃ τ, σ = D τ * σ', fun σ => ⟨1, by simp⟩, fun ⟨τ, h⟩ => ⟨τ⁻¹, by simp [h]⟩,
    fun ⟨τ, h⟩ ⟨τ', h'⟩ => ⟨τ * τ', by simp [h, h', mul_assoc]⟩⟩
  let rep := fun σ => (Quotient.mk R σ).out
  have a : ∀ σ σ', rep σ = rep σ' ↔ ∃ τ, σ = D τ * σ' := fun σ σ' => Quotient.out_injective.eq_iff.trans Quotient.eq
  have b : ∀ σ, rep (rep σ) = rep σ := fun σ => by simp [rep]
  choose T hT using fun σ => (a _ _).1 (b σ).symm
  have c : ∀ σ x, q (T σ) = x ↔ ∃ τ, q τ = x ∧ σ = D τ * rep σ := fun σ x => ⟨fun h => ⟨_, h, hT σ⟩, fun ⟨τ, h, e⟩ => by
    have := k (τ⁻¹ * T σ) (by rw [map_mul, map_inv, mul_right_cancel (e.symm.trans (hT σ)), inv_mul_cancel])
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    rw [← this, h]⟩
  have d : ∀ τ σ, q (T (D τ * σ)) = q τ * q (T σ) := fun τ σ => (c _ _).2 ⟨τ * T σ, map_mul _ _ _, by
    rw [(a _ σ).2 ⟨τ, rfl⟩, map_mul, mul_assoc, ← hT]⟩
  refine ⟨rep, fun σ => q (T σ), a, b, c, fun x => ?_⟩
  rw [← Finset.card_univ (α := G), Finset.card_eq_sum_card_fiberwise (f := fun σ => q (T σ)) (t := Finset.univ) (by simp),
    Finset.sum_const_nat (m := Set.ncard {σ | q (T σ) = x}), mul_comm, Finset.card_univ]
  intro y _
  obtain ⟨τ, h⟩ := s (x * y⁻¹)
  rw [Set.ncard_eq_toFinset_card']
  refine Finset.card_bijective _ (Group.mulLeft_bijective (D τ)) fun σ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_setOf_eq, d, h]
  rw [mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]

theorem lat {l : ℕ} [Fact l.Prime] {A J : Type} [Group A] [Fintype J] (ρ : A →* Module.End ℤ_[l] (J → ℤ_[l])) (e : J → ℤ_[l]) {n : ℕ} (g : Fin n → A)
    (i : LinearIndependent ℤ_[l] fun t => ρ (g t) e) : ∃ ϱ ≥ n, ∃ h : Fin ϱ → A, LinearIndependent ℤ_[l] (fun a => ρ (h a) e) ∧ ∃ ν, ∀ a τ (u : ℤ_[l]),
      (∀ x, (l : ℤ_[l]) ^ ν ∣ ρ τ e x - e x) → (l : ℤ_[l]) ∣ u - 1 → ∃ α : Fin ϱ → ℤ_[l], u • ρ (h a * τ) e = ρ (h a) e + (l : ℤ_[l]) • ∑ a', α a' • ρ (h a') e := by
  let W := Submodule.span ℤ_[l] (Set.range fun τ => ρ τ e)
  have m : ∀ τ, ρ τ e ∈ W := fun τ => Submodule.subset_span ⟨τ, rfl⟩
  have st : ∀ τ, ∀ v ∈ W, ρ τ v ∈ W := fun τ => Submodule.span_le (p := W.comap (ρ τ)).2 (by
    rintro _ ⟨τ', rfl⟩; simpa using m (τ * τ'))
  have := Module.finitePresentation_of_finite ℤ_[l] W
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat (R := ℤ_[l]) (fun τ => (⟨_, m τ⟩ : W)) (by
    apply Submodule.map_injective_of_injective W.injective_subtype
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]; rfl)
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  let b' := b.reindex (equivFin κ)
  have hb' : ∀ t, (b' t).1 = ρ (a ((equivFin κ).symm t)) e := fun t => by simp [b', hb]
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul (Ideal.span {(l : ℤ_[l])}) W
  refine ⟨card κ, ?_, fun t => a ((equivFin κ).symm t), ?_, k + 1, fun t τ u h ⟨w, hw⟩ => ?_⟩
  · have := (LinearIndependent.of_comp W.subtype (v := fun t => (⟨_, m (g t)⟩ : W)) i).fintype_card_le_finrank
    rwa [Module.finrank_eq_card_basis b, card_fin] at this
  · simpa [Function.comp_def, hb'] using b'.linearIndependent.map' W.subtype W.ker_subtype
  · have q : ρ τ e - e ∈ Ideal.span {(l : ℤ_[l])} ^ (k + 1) • ⊤ ⊓ W := ⟨by
      choose y hy using h
      rw [show ρ τ e - e = (l : ℤ_[l]) ^ (k + 1) • y from funext hy]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial, W.sub_mem (m τ) (by simpa using m 1)⟩
    rw [hk (k + 1) k.le_succ, Nat.add_sub_cancel_left, pow_one, Submodule.ideal_span_singleton_smul] at q
    obtain ⟨v, ⟨-, hv⟩, ev⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 q
    let y : W := ⟨_, W.add_mem (W.smul_mem w (m (a ((equivFin κ).symm t) * τ))) (st (a ((equivFin κ).symm t)) v hv)⟩
    refine ⟨b'.repr y, ?_⟩
    have := congrArg Subtype.val (b'.sum_repr y)
    simp only [Submodule.coe_sum, Submodule.coe_smul, hb'] at this
    rw [this, sub_eq_iff_eq_add.1 hw]
    show _ = _ + (l : ℤ_[l]) • (w • _ + _)
    rw [smul_add, ← map_smul _ _ v, ev, map_sub, ← Module.End.mul_apply, ← map_mul, add_smul, one_smul, mul_smul]
    abel

theorem spl {F E J : Type} [Field F] [Field E] [Algebra F E] [Fintype J] (R : J → E) (h : ∀ n, (∏ i, (X - C (R i))).coeff n ∈ Set.range (algebraMap F E)) :
    ∃ L : IntermediateField F E, FiniteDimensional F L ∧ Normal F L ∧ ∀ τ : E ≃ₐ[F] E, (∀ x ∈ L, τ x = x) ↔ ∀ i, τ (R i) = R i := by
  obtain ⟨P, e⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 h)
  have n : P.map (algebraMap F E) ≠ 0 := e ▸ (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero
  have r : P.rootSet E = Set.range R := by
    ext x; rw [mem_rootSet', ← eval_map_algebraMap, and_iff_right n, e, eval_prod, Finset.prod_eq_zero_iff]
    simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero]
    exact exists_congr fun _ => eq_comm
  have s := IntermediateField.adjoin_rootSet_isSplittingField (p := P) (L := E) (by rw [e]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  refine ⟨.adjoin F (P.rootSet E), IsSplittingField.finiteDimensional _ P, Normal.of_isSplittingField P, fun τ =>
    ⟨fun a i => a _ (IntermediateField.subset_adjoin _ _ (r.ge ⟨i, rfl⟩)), fun a x m => ?_⟩⟩
  have : IntermediateField.adjoin F (P.rootSet E) ≤ IntermediateField.fixedField (Subgroup.zpowers τ) := by
    rw [IntermediateField.adjoin_le_iff, r]
    rintro _ ⟨i, rfl⟩ ⟨t, ht⟩
    exact (Subgroup.zpowers_le (g := τ) (H := MulAction.stabilizer (E ≃ₐ[F] E) (R i))).2 (a i) ht
  exact this m ⟨τ, Subgroup.mem_zpowers τ⟩

variable {K₀ : IntermediateField ℚ ℂ} {n g N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} (T : Tow Φ K N) [NeZero N]
theorem fld {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] (φ : T.S →+* E) (h : ∀ f, f.1 ∈ RegK Φ K → φ f ∈ Set.range (algebraMap F E)) :
    ∃ L : IntermediateField F E, FiniteDimensional F L ∧ Normal F L ∧
      ∀ (τ : E ≃ₐ[F] E) (s : T.G), (∀ f, τ (φ f) = φ (s.1 f)) → ((∀ x ∈ L, τ x = x) ↔ T.r s = 1) := by
  let Y : (Fin (g + g) → ZMod N) → Φ.ι → T.S := fun m i => ⟨_, T.fibreDerivative_mem (fun a => (m a).val) i 0⟩
  let p : (Fin (g + g) → ZMod N) × Φ.ι × Φ.ι → T.S := fun x => Y x.1 x.2.1 * Y x.1 x.2.2 ^ (N - 1)
  have z : (⟨_, T.rootOfUnity_mem₃⟩ : T.S) ^ N = 1 := Subtype.ext (funext fun τ => by simpa using exp_one_div_pow_eq_one (NeZero.ne N))
  have a : ∀ (s : T.G) x, s.1 (p x) = p (T.r s *ᵥ x.1, x.2) := fun s x => by
    obtain ⟨e, he⟩ := T.law s (fun a => (x.1 a).val) (fun a => ((T.r s *ᵥ x.1) a).val) (by simp)
    simp only [p, Y, map_mul, map_pow, he]
    rw [mul_pow, mul_mul_mul_comm, ← pow_succ', Nat.sub_add_cancel (NeZero.pos N), ← pow_mul, pow_mul', z, one_pow, one_mul]
  obtain ⟨L, f, nm, e⟩ := spl (F := F) (fun x => φ (p x)) fun k => by
    have := h ((∏ x, (X - C (p x))).coeff k) ((T.fixed _).1 fun s m => by
      refine (coeff_map s.toRingHom k).symm.trans (congrArg (coeff · k) ?_)
      rw [Polynomial.map_prod]
      refine Fintype.prod_bijective (fun x => (T.r ⟨s, m⟩ *ᵥ x.1, x.2)) (Finite.injective_iff_bijective.1 (Function.LeftInverse.injective
        (g := fun x => (T.r ⟨s, m⟩⁻¹ *ᵥ x.1, x.2)) fun x => by simp [← map_mul])) _ _ fun x => ?_
      rw [← a]; simp)
    rw [← coeff_map, Polynomial.map_prod] at this
    simpa using this
  refine ⟨L, f, nm, fun τ s hs => (e τ).trans ⟨fun q => ?_, fun q x => by rw [hs, a, q, one_mulVec]⟩⟩
  refine Matrix.ext_iff_mulVec.2 fun m => funext fun b => ?_
  obtain ⟨⟨i, ne⟩, u⟩ := (T.sep E φ).2.2 fun a => (m a).val
  have := u (fun a => ((T.r s *ᵥ m) a).val) (φ (Y (T.r s *ᵥ m) i) ^ (N - 1) / φ (Y m i) ^ (N - 1)) (fun i' => by
    have := q (m, i', i)
    rw [hs, a] at this
    simp only [p, map_mul, map_pow] at this
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ ne), mul_comm (_ ^ _)]
    exact this.symm) b
  simpa using this.symm

theorem chi {l ν : ℕ} (hl : l.Prime) (hν : ν ≠ 0) (T : Tow Φ K (l ^ ν)) (z : Φ.T) (h : ee (1 / (16 * l)) ∈ K) (s : T.G) : (l : ℤ) ∣ (T.χ s).val - 1 := by
  have l0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  obtain ⟨ν, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hν
  have p := isPrimitiveRoot_exp_one_div hl.ne_zero
  have e1 : ee (1 / (l ^ (ν + 1) : ℕ)) ^ l ^ ν = ee (1 / l) := by
    simp only [ee, ← Complex.exp_nat_mul]; congr 1; push_cast; rw [pow_succ]; field_simp
  have e2 : ee (1 / (16 * l)) ^ 16 = ee (1 / l) := by
    simp only [ee, ← Complex.exp_nat_mul]; congr 1; push_cast; field_simp
  have := (T.fixed (⟨_, T.rootOfUnity_mem₃⟩ ^ l ^ ν)).2 (pol_le (Subring.subset_closure (.inl ⟨_, mem_localizedIntegers_one_iff.2 ⟨e2 ▸ pow_mem h 16, p.isIntegral hl.pos⟩,
    funext fun _ => e1⟩))) s s.2
  rw [map_pow, T.character_rootOfUnity, ← pow_mul, pow_mul'] at this
  have q : (ee (1 / (l ^ (ν + 1) : ℕ)) ^ l ^ ν) ^ (T.χ s).val = ee (1 / (l ^ (ν + 1) : ℕ)) ^ l ^ ν := congrFun (congrArg Subtype.val this) z
  rw [e1] at q
  rw [← p.zpow_eq_one_iff_dvd, zpow_sub₀ (p.ne_zero hl.ne_zero), zpow_natCast, q, zpow_one, div_self (p.ne_zero hl.ne_zero)]

variable {δ J : ℕ} [NeZero J] {S C : Type} [CommRing S]
def ix (s : Fin (2 * δ) → Fin (g + g)) : (Uz δ).σ g δ := ⟨(Fin.snoc (α := fun _ => Option _) (some ∘ s) none, ⟨δ, by omega⟩), rfl, fun t => by
  refine Fin.lastCases ?_ (fun t => ?_) t <;> simp⟩
theorem tensor_apply_index (v : TensorCoordinates₂ g δ S) (s) : tn v (ix s) = v s := by simp [tn, ix]
theorem tensorIndex_bijective : Function.Bijective (ix (g := g) (δ := δ)) := ⟨fun s s' h => funext fun t => by
  simpa [ix] using congrArg (fun α => α.1.1 t.castSucc) h, fun α => ⟨fun t => (α.1.1 t.castSucc).get ((α.2.2 _).2 t.2), Subtype.ext (Prod.ext (funext fun t => by
    refine Fin.lastCases ?_ (fun t => by simp [ix]) t
    have := α.2.2 (Fin.last _)
    simp at this
    simp [ix, this]) (Fin.ext α.2.1.symm))⟩⟩
theorem tensor_power_action_apply [DecidableEq C] (t : Mx g S) (u : S) (v : TensorCoordinates₂ g δ S) (x : C) : (tens (C := C) (J := J) t u).a * ∑ α, single ((Uz δ).at J α) x (tn v α) =
    ∑ α, single ((Uz δ).at J α) x (tn (u ^ δ • slotwiseTensorAction (fun _ => t) v) α) := by
  refine (Matrix.mul_sum _ _ _).trans ?_
  ext r y
  rw [Matrix.sum_apply, Matrix.sum_apply]
  by_cases e : y = x
  swap
  · simp [mul_single_apply_of_ne _ _ _ _ _ e, Ne.symm e]
  subst e
  simp only [mul_single_apply_same]
  by_cases h : ∃ α, (Uz δ).at J α = r
  · obtain ⟨α, rfl⟩ := h
    obtain ⟨s, rfl⟩ := tensorIndex_bijective.2 α
    rw [Finset.sum_eq_single (ix s) (f := fun α => single _ _ _ _ _) (fun β _ n => single_apply_of_row_ne (fun e => n (Subtype.ext (congrArg Prod.fst e))) _ _ _) (by simp),
      single_apply_same, ← tensorIndex_bijective.sum_comp]
    simp only [tensor_apply_index, Pi.smul_apply, slotwiseTensorAction, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_congr rfl fun b _ => congrArg (· * _) ((if_pos ⟨rfl, rfl⟩).trans ?_)
    rw [Fin.prod_univ_castSucc]; simp [ix, Lt.at]
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero fun α _ => single_apply_of_row_ne (fun e => h ⟨α, e⟩) _ _ _]
    refine fun α _ => mul_eq_zero_of_left (by_contra fun k => h ?_) _
    have q : r.2 = ((Uz δ).at J α).2 ∧ r.1.2 = α.1.2 := by_contra fun n => k (if_neg n)
    have w := right_ne_zero_of_mul fun e => k ((if_pos q).trans e)
    refine ⟨⟨r.1, q.2 ▸ α.2.1, fun s => Iff.trans ?_ (α.2.2 s)⟩, Prod.ext rfl q.1.symm⟩
    have := fun e => w (Finset.prod_eq_zero (Finset.mem_univ s) e)
    simp only [Lt.at] at this
    cases e : r.1.1 s <;> cases e' : α.1.1 s <;> simp_all
def sp (δ : ℕ) : Mx g S →* Module.End S (TensorCoordinates₂ g δ S) where
  toFun t := { toFun := slotwiseTensorAction fun _ => t
               map_add' x y := by funext s; simp [slotwiseTensorAction, mul_add, Finset.sum_add_distrib]
               map_smul' r x := by funext s; simp [slotwiseTensorAction, Finset.mul_sum, mul_left_comm] }
  map_one' := LinearMap.ext fun v => funext fun s => by
    show ∑ b, _ = v s
    rw [Finset.sum_eq_single s (fun b _ h => ?_) (by simp)]
    · simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by exact one_apply_ne hi.symm)) _
  map_mul' A B := LinearMap.ext fun v => funext fun s => by
    show ∑ b, _ = ∑ b, _ * ∑ b', _
    simp only [mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum, Finset.prod_mul_distrib, mul_assoc]
    exact Finset.sum_comm
theorem map_tensorPowerAction {S' : Type} [CommRing S'] (f : S →+* S') (t : Mx g S) (v : TensorCoordinates₂ g δ S) (s) : f (sp δ t v s) = sp δ (t.map f) (fun s => f (v s)) s := by
  simp [sp, slotwiseTensorAction]

end TranscendenceDegreeOne.E.FG
