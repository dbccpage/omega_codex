import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.PoleLemma.Pairing
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Zeta.Pol
open Matrix Ch ArtinAllFields.Cx Lc Topology Filter Function
attribute [-simp] coe_units_inv MonoidAlgebra.of_apply
variable {p n q : ℕ} [Fact p.Prime] [NeZero q] {K R : Type} [Field K] [NumberField K] [CommRing R] {S : Set (Pl K)} {θ τ : Chr q K}

variable (R q) in
def nrm : Cyc R q := ∑ g, MonoidAlgebra.of R _ g

theorem of_nrm (g) : MonoidAlgebra.of R _ g * nrm q R = nrm q R := by
  rw [nrm, Finset.mul_sum]; exact Fintype.sum_equiv (.mulLeft g) _ _ (by simp)

theorem aug_of (g) : Cyc.aug R q (MonoidAlgebra.of R _ g) = 1 := MonoidAlgebra.lift_of _ _

theorem mul_nrm (a : Cyc R q) : a * nrm q R = Cyc.aug R q a • nrm q R := by
  induction a using MonoidAlgebra.induction_on <;> simp [*, of_nrm, aug_of, add_mul, add_smul, smul_smul]

open Polynomial in
theorem per_one (ch : (p : R) = 0) {e} (hq : q = p ^ e) : per R q 1 = nrm q R := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact (Module.subsingleton R _).elim _ _
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 ch
  have : (X - 1 : R[X]) ^ (q - 1) = ∑ i ∈ .range q, X ^ i := (monic_X_sub_C (1 : R)).isRegular.right (by
    dsimp only; rw [C_1, geom_sum_mul, pow_sub_one_mul (NeZero.ne q), hq, sub_pow_char_pow, one_pow])
  have := congrArg (aeval (MonoidAlgebra.of R _ (.ofAdd 1) : Cyc R q)) this
  simp only [map_pow, map_sub, map_one, map_sum, aeval_X] at this
  refine this.trans (Finset.sum_nbij' (.ofAdd ·) (·.toAdd.val) (by simp) (by simp [ZMod.val_lt]) (fun i h => ZMod.val_cast_of_lt (by simpa using h)) (by simp) fun i _ => ?_)
  rw [← map_pow, ← ofAdd_nsmul]; simp

theorem per_sq (h : per R q 1 = nrm q R) (k) : per R q (k + 1) * per R q k = 0 := by
  have : per R q 0 * per R q 1 = 0 := by rw [h]; simp [per, sub_mul, of_nrm]
  by_cases e : Even k <;> simpa [per, e, Nat.even_add_one, mul_comm] using this

variable (p n) in
theorem IsTheta.exists_triv (hθ : IsTheta S θ) : ∃ u : GA K (n + 1) → Multiplicative (ZMod q), (∀ᶠ x in 𝓝 1, ∀ a, u (x * a) = u a) ∧
    (∀ a h, u (a * dU n S h) = u a * θ h) ∧ ∀ a, ∀ g ∈ hyperplaneStabiliser p n S θ, u (a * g) = u a := by
  obtain ⟨σ, hσ⟩ := BorelIwasawa.tower.exists_sec (H := ⟨⟨⟨{g : GA K (n + 1) | Tri S g.val}, Tri.mul⟩, by simp [Tri]⟩, Tri.inv hθ.fin⟩) isClosed_tri
  choose c hc using fun a => Tri.corner hθ.fin (hσ.mem a)
  have key {a b g : GA K (n + 1)} {h : (Af K)ˣ} (e : (σ b)⁻¹ * b = (σ a)⁻¹ * a * g) (row : eL n S * g.val = h.val • eL n S) : θ (c b) = θ (c a) * θ h := by
    have := hc b
    rw [e, Units.val_mul, ← mul_assoc, hc, smul_mul_assoc, row, smul_smul, smul_eL_eq_iff] at this
    rw [← map_mul, ← hθ.part, ← hθ.part (_ * _)]
    exact congrArg θ (idele_ext fun v => by rw [evalUnits_part, evalUnits_part]; exact ite_congr rfl (fun m => Units.ext (this v m).symm) fun _ => rfl)
  have mul (a) {g : GA K (n + 1)} {h : (Af K)ˣ} (row : eL n S * g.val = h.val • eL n S) : θ (c (a * g)) = θ (c a) * θ h :=
    key (by rw [hσ.inv a g (Tri.of_eq row), mul_assoc]) row
  have lc : IsLocallyConstant fun a => θ (c a) := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
    filter_upwards [(Continuous.tendsto' (f := fun b => ((σ a)⁻¹ * a)⁻¹ * ((σ b)⁻¹ * b)) (by cts [hσ.cont]) a 1 (inv_mul_cancel _)).eventually (hθ.near (p := p))] with b h
    obtain ⟨-, h, t, row⟩ := h (Subgroup.mul_mem _ (inv_mem (hσ.mem a)) (hσ.mem b))
    rw [key (mul_inv_cancel_left _ _).symm row, t, mul_one]
  refine ⟨fun a => θ (c a), ?_, fun a h => mul a eL_mul_dm_eq_smul, fun a g ⟨_, h, t, row⟩ => (mul a row).trans (by rw [t, mul_one])⟩
  refine ((isCompact_cong (p := 1)).eventually_forall_of_forall_eventually (P := fun x a : GA K (n + 1) => θ (c (x * a)) = θ (c a)) fun a _ => ?_).mono fun x h a => ?_
  · filter_upwards [(lc.comp_continuous continuous_mul).eventually_eq (1, a), (lc.comp_continuous continuous_snd).eventually_eq ((1 : GA K (n + 1)), a)] with z e e'
    simp only [Function.comp_apply, one_mul] at e e'
    rw [e, e']
  obtain ⟨b, tri, k⟩ := BorelIwasawa.iwasawa a
  obtain ⟨_, row⟩ := (tri_of_mem_bor tri).corner hθ.fin
  have := h _ k
  rwa [← mul_assoc, mul _ row, mul _ row, mul_left_inj] at this

variable [Algebra ℤ_[p] R] {X : Side p K} (H : Hyp n R X S)

theorem down_up (w) : H.augmentationCoefficientMap q (H.upW q w) = w := (congrArg (· • w) (map_one (Cyc.aug R q))).trans (one_smul _ _)
theorem down_of (g w) : H.augmentationCoefficientMap q ((MonoidAlgebra.of R _ g : Cyc R q) • w) = H.augmentationCoefficientMap q w :=
  ((H.augmentationCoefficientMap q).map_smulₛₗ _ _).trans ((congrArg (· • _) (aug_of g)).trans (one_smul R _))

theorem up_down (w) : nrm q R • H.upW q (H.augmentationCoefficientMap q w) = nrm q R • w := by
  refine TensorProduct.induction_on (motive := fun w : (H.ext q).W => nrm q R • H.upW q (H.augmentationCoefficientMap q w) = nrm q R • w) w ?_ (fun a w => ?_) ?_
  · exact show nrm q R • H.upW q (H.augmentationCoefficientMap q 0) = nrm q R • 0 by rw [map_zero, map_zero]
  · change (nrm q R * 1) ⊗ₜ[R] (Cyc.aug R q a • w) = (nrm q R * a) ⊗ₜ[R] w
    rw [mul_one, mul_comm, mul_nrm, TensorProduct.smul_tmul]
  · exact fun (x y : (H.ext q).W) a b => show nrm q R • H.upW q (H.augmentationCoefficientMap q (x + y)) = nrm q R • (x + y) by simp only [map_add, smul_add, a, b]

theorem exists_norm (ch : (p : R) = 0) (hθ : IsTheta S θ) (eθ : ∀ h : GA K 1, θ h.det = τ (part S (X.cls h))) (B) :
    ∃ ν : (H.high 1 B).Ch →+ ((H.ext q).high (univ R τ) B).Ch, (∀ x, nrm q R • invFun (H.red τ B) x = ν x) ∧
      ∀ s, ∀ f ∈ (H.high 1 B).sub s, ν (Sys.of _ s f) = Sys.of _ s fun a => nrm q R • H.upW q (f a) := by
  have dn {f} (m : f ∈ (H.ext q).π) : (fun a => H.augmentationCoefficientMap q (f a)) ∈ H.π := by
    refine Submodule.span_induction (R := Cyc R q) (M := GA K n → (H.ext q).W) (p := fun f _ => (fun a => H.augmentationCoefficientMap q (f a)) ∈ H.π) ?_ ?_ ?_ ?_ m
    · rintro _ ⟨f, m, rfl⟩; exact (congrArg (· ∈ H.π) (funext fun a => down_up (q := q) H (f a))).mpr m
    · simp only [Pi.zero_apply, map_zero]; exact zero_mem _
    · intro _ _ _ _ a b; simp only [Pi.add_apply, map_add]; exact add_mem a b
    · intro _ _ _ a; simp only [Pi.smul_apply, map_smulₛₗ]; exact H.π.smul_mem _ a
  have down (F) (m : F ∈ coef S (cong p K (n + 1)) (X.ind S (H.ext q).π (univ R τ))) : H.augmentationCoefficientMap q ∘ F ∈ coef S (cong p K (n + 1)) (X.ind S H.π 1) := by
    refine ⟨(all_ind ch).2 fun a => ?_, (coef_pointwise (π' := (⊤ : Submodule R _)) m (fun _ => H.augmentationCoefficientMap q) (fun _ => map_zero _) (by simp) (by simp) (by simp)).2⟩
    have i := (all_ind (natCast_p_cyc_eq_zero ch)).1 m.1 a
    exact ⟨fun w => congrArg (H.augmentationCoefficientMap q) (i.1 w), fun h => by rw [Function.comp_apply, i.2.1, univ_inv, down_of]; simp, dn i.2.2⟩
  obtain ⟨u, sm, ud, us⟩ := hθ.exists_triv p n
  have lift (f) (m : f ∈ coef S (cong p K (n + 1)) (X.ind S H.π 1)) : ∃ F ∈ coef S (cong p K (n + 1)) (X.ind S (H.ext q).π (univ R τ)), H.augmentationCoefficientMap q ∘ F = f := by
    refine ⟨fun a => MonoidAlgebra.of R _ (u a)⁻¹ • H.upW q (f a), ⟨(all_ind (f := fun a => MonoidAlgebra.of R _ (u a)⁻¹ • H.upW q (f a)) (natCast_p_cyc_eq_zero ch)).2 fun a => ?_,
      (coef_pointwise (π' := (⊤ : Submodule (Cyc R q) _)) m (fun a w => MonoidAlgebra.of R _ (u a)⁻¹ • H.upW q w) (by simp)
        (fun _ k a => by rw [us a _ (part_compl_mem_stb k)]) (sm.mono fun x e a => by rw [e]) (by simp)).2⟩, funext fun a => (down_of H _ _).trans (down_up H _)⟩
    have i := (all_ind ch).1 m.1 a
    have this (g) := us a (part S (levi (g, 1))) (part_mem_stb_of_last_row (Fin.lastCases (by simp) (by simp)))
    simp only [this]
    refine ⟨fun w => by rw [i.1, us a _ (part_mem_stb_of_last_row (Fin.lastCases (by simp) (by simp)))], fun h => ?_, Submodule.smul_mem _ _ (up_span H i.2.2)⟩
    rw [i.2.1, ← dU_det_eq_part_levi, ud, univ_inv, eθ, _root_.mul_inv_rev, map_mul, smul_smul]; simp
  have red : ∀ s, ∀ F ∈ ((H.ext q).high (univ R τ) B).sub s, H.red τ B (Sys.of _ s F) = Sys.of _ s (H.augmentationCoefficientMap q ∘ F) :=
    Classical.epsilon_spec (BorelIwasawa.exists_change (H.augmentationCoefficientMap q) (Ψ := (H.ext q).high (univ R τ) B) (Ψ' := H.high 1 B) rfl (fun _ _ => rfl) (fun _ => down)
      fun s F z a m => (congrArg (H.augmentationCoefficientMap q) (z a m)).trans (map_zero _))
  have eq (F : GA K (n + 1) → (H.ext q).W) : ⇑(nrm q R • H.upW q) ∘ H.augmentationCoefficientMap q ∘ F = nrm q R • F := funext fun a => up_down H (F a)
  obtain ⟨ν, hν⟩ := BorelIwasawa.exists_change (nrm q R • H.upW q) (Ψ' := (H.ext q).high (univ R τ) B) (Ψ := H.high 1 B) rfl (fun _ _ => rfl)
    (fun s f m => by obtain ⟨F, k, rfl⟩ := lift f m; rw [eq]; exact Submodule.smul_mem _ _ k) fun s F z a m => (congrArg (nrm q R • H.upW q) (z a m)).trans (map_zero _)
  refine ⟨ν.toAddMonoidHom, fun x => .trans ?_ (congrArg ν (invFun_eq (f := H.red τ B) ?_)), hν⟩
  · induction invFun (H.red τ B) x using Sys.Ch.ind with
    | of s F m => rw [red s F m, hν s _ (down F m), eq, ((Sys.isCo_of _).lin s).smul _ _ m]
    | add _ _ a b => rw [map_add, map_add, smul_add, a, b]
  · induction x using Sys.Ch.ind with
    | of s f m => obtain ⟨F, k, rfl⟩ := lift f m; exact ⟨_, red s F k⟩
    | add _ _ a b => obtain ⟨x, rfl⟩ := a; obtain ⟨y, rfl⟩ := b; exact ⟨x + y, map_add ..⟩

end ArtinAllFields.Zeta.Pol
