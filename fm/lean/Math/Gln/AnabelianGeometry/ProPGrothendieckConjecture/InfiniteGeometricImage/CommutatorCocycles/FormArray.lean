import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.FormArrayDescent

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U Finset
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {G : Subgroup (MulAut Y.Q)} {U₀ U : Subgroup Y.Q} {I : Type} [Fintype I] (L : RelatorLayer U) (τ : Finset (Subgroup Y.Q × U)) (g : I → U → Br p U) (y : I → Subgroup Y.Q × U → Br p U) (s : I → Subgroup Y.Q → Br p U)
def IsFormArray {A P : Type} [CommRing A] (ev : P → A →+* ℂ_[p]) (c : P → I → ContinuousCharacterPoint p U) (lam : Fin L.h ⊕ Fin L.h → Finset I → A) (d : Finset I → Fin L.h ⊕ Fin L.h → Finset I → A) : Prop := (∀ j, lam j univ = 0) ∧ ∀ Ψ ω, ω * ∏ i, (c Ψ i).1 = 1 →
  (∀ T j K, ev Ψ (d T j K) = dl (fun i => (c Ψ i).1) (fun i => vl (c Ψ i) ∘ g i) ω L.δ T j K) ∧ (∀ b, IsTensorCocycle (c Ψ ·) (fun i => vl (c Ψ i) ∘ g i) ω b → ∑ j, ∑ K, ev Ψ (lam j K) * b (L.x j) K = FormArraySum τ (fun i => vl (c Ψ i) ∘ y i) (fun i => vl (c Ψ i) ∘ s i) b) ∧
    ∀ i, ∀ z ∈ ContinuousTwistedCocycles (invCharacter (c Ψ i).1), ∑ j, ev Ψ (lam j (univ.erase i)) * z (L.x j) = ∑ t ∈ τ, vl (c Ψ i) (y i t) * z t.2
def cp (Ψ : ContinuousCharacterPoint p (I → U)) (i : I) : ContinuousCharacterPoint p U := ⟨co Ψ.1 i, Ψ.2.comp (continuous_mulSingle (A := fun _ : I => U) i)⟩
theorem exists_formArray (z : ∀ i (ψ : ContinuousCharacterPoint p U), vl ψ ∘ g i ∈ ContinuousTwistedCocycles ψ.1) : ∃ lam d, IsFormArray L τ g y s vl cp lam d := by
  obtain ⟨f1, -, f3⟩ := u_as' kf_holds Y U U L.uv.1 L.uv.1
  have := f1.1
  have cs (i : I) : Continuous (MonoidHom.mulSingle (fun _ : I => U) i) := continuous_mulSingle (A := fun _ : I => U) i
  choose ι hι using fun (i : I) (f : Br p U) => show ∃ f' : Br p (I → U), ∀ Ψ, vl Ψ f' = vl (cp Ψ i) f from let ⟨φ, m, k⟩ := exists_boundedFunction_eq_value f
    ⟨bq ((boundedRingNoetherianFactorial_holds p _ (f3 I)).2.2.2.2.2 U (MonoidHom.mulSingle (fun _ : I => U) i) (co · i) 1 one_mem_finiteOrderCharacters_point (cs i) (fun _ _ => (mul_one _).symm) φ m), fun Ψ => k (cp Ψ i)⟩
  obtain ⟨ω, hω⟩ : ∃ ω : U →* Br p (I → U), ∀ Ψ u, vl Ψ (ω u) = Ψ.1 (fun _ => u⁻¹) * (1 : Pt p U) u := ⟨⟨⟨fun u => uc p _ fun _ => u⁻¹, by rw [inv_one]; exact (uc p (I → U)).map_one⟩, fun u v => by rw [mul_comm, ← map_mul]; exact congrArg (uc p (I → U)) (funext fun _ => _root_.mul_inv_rev u v)⟩, fun _ _ => (mul_one _).symm⟩
  have eω : ∀ Ψ ω', ω' * ∏ i, (cp Ψ i).1 = 1 → (vl Ψ).toMonoidHom.comp ω = ω' := fun Ψ ω' e => MonoidHom.ext fun u => (hω Ψ u).trans (by rw [eq_invCharacter_of_mul_eq_one e, invCharacter_apply]; exact (mul_one _).trans ((prod_co_apply_eq_apply_ite Ψ.1 univ u⁻¹).trans (by simp)).symm)
  have eg : ∀ Ψ i j, vl Ψ ∘ Function.update (fun j => ι j ∘ g j) i 0 j = Function.update (fun j => vl (cp Ψ j) ∘ g j) i 0 j := fun Ψ i j => by
    by_cases o : j = i
    · subst o; simp only [Function.update_self]; exact funext fun _ => map_zero _
    · simp only [Function.update_of_ne o]; exact funext fun _ => hι _ _ _
  choose α δ H using fun i => u_as' tensorExtensionFoxMatrices_holds Y U _ L.x L.χ _ L.uv (f3 I) I (th p U) ω (Function.update (fun j => ι j ∘ g j) i 0) (fun j => ⟨⟨_, 1, cs j, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩, Submodule.subset_span fun Ψ => by
    rw [eg]; by_cases o : j = i
    exacts [by rw [o, Function.update_self]; exact zero_mem _, by rw [Function.update_of_ne o]; exact z j (cp Ψ j)]⟩) ⟨_, 1, continuous_pi fun _ => continuous_inv, one_mem_finiteOrderCharacters_point, hω⟩
  refine ⟨fun j K => ∑ i with i ∉ K, ∑ t ∈ τ, ι i (y i t) * ph (fun m => ι m (s m t.1)) (univ.erase i) (α i t.2 j · K), dl (th p U ·) (fun j => ι j ∘ g j) ω L.δ, by simp, fun Ψ ω' e => ?_⟩
  have k : ∀ i b, IsTensorCocycle (cp Ψ ·) (Function.update (fun j => vl (cp Ψ j) ∘ g j) i 0) ω' b → ∑ j, ∑ K, vl Ψ (∑ t ∈ τ, ι i (y i t) * ph (fun m => ι m (s m t.1)) (univ.erase i) (α i t.2 j · K)) * b (L.x j) K =
      ∑ t ∈ τ, vl (cp Ψ i) (y i t) * ph (fun m => vl (cp Ψ m) (s m t.1)) (univ.erase i) (b t.2) := fun i b q => by
    have := (H i Ψ _ rfl).1 b (by simp only [eg, eω Ψ ω' e]; exact q)
    simp only [ph, map_sum, map_mul, map_prod, hι, sum_mul, mul_sum]
    rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [this t.2, sum_congr rfl fun _ _ => sum_comm, sum_comm]
    simp only [Finset.sum_apply, mulVec, dotProduct, map_apply, mul_sum, mul_assoc]
  refine ⟨fun T j K => (ringHom_map_dl _ _ _ _).trans (by rw [← eω Ψ ω' e]; congr 1; exact funext₂ fun _ _ => hι _ _ _), fun b q => ?_, fun i c q => ?_⟩
  · simp only [sum_filter, map_sum (vl Ψ) _ univ, apply_ite (vl Ψ), map_zero, sum_mul univ, ite_mul, zero_mul]
    rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => Eq.trans (by simp only [ite_not, mul_ite, mul_zero]) ((k i _ (zv_update_zero_ite q i)).trans (sum_congr rfl fun t _ => congrArg _ (sum_congr rfl fun K m => ?_)))
    exact congrArg _ (if_neg fun o => by simpa using mem_powerset.1 m o)
  · have := k i _ (zv_update_zero_single i (c := c) (by rwa [eq_invCharacter_of_mul_eq_one (χ := _ * _) (by rw [mul_assoc, prod_erase_mul _ _ (mem_univ i), e])]))
    simpa [-map_sum, Pi.single_apply, sum_filter, ph] using this
variable {L τ g y s} {A P : Type} [CommRing A] {ev : P → A →+* ℂ_[p]} {c : P → I → ContinuousCharacterPoint p U} {lam d} (h : IsFormArray L τ g y s ev c lam d) (z : ∀ i (ψ : ContinuousCharacterPoint p U), vl ψ ∘ g i ∈ ContinuousTwistedCocycles ψ.1)
omit [Fintype I] in
theorem continuous_prod_characters {ψ : I → ContinuousCharacterPoint p U} (B : Finset I) : Continuous ⇑(∏ i ∈ B, (ψ i).1) := (continuous_finsetProd B fun i _ => (ψ i).2).congr fun u => by simp
theorem sum_dl_mul_eq_pi {ψ : I → Pt p U} {g ω} (e : ω * ∏ i, ψ i = 1) (T : Finset I) : (∀ u, rm (ψ ·) g ω u T T = invCharacter (∏ i ∈ Tᶜ, ψ i) u) ∧ (∀ v : _ → ℂ_[p], ∑ j, dl (ψ ·) g ω L.δ T j T * v j = SurfaceGroupOuterActions.mu (invCharacter (∏ i ∈ Tᶜ, ψ i) ∘ L.x - 1) v) ∧
    ∀ i (z : U → ℂ_[p]), ∑ j, dl (ψ ·) g ω L.δ univ j (univ.erase i) * z (L.x j) = pi L.x L.δ (invCharacter (ψ i)) (g i) z := by
  have a : ∀ u, rm (ψ ·) g ω u T T = invCharacter (∏ i ∈ Tᶜ, ψ i) u := fun u => by rw [← eq_invCharacter_of_mul_eq_one (χ := ω * ∏ i ∈ T, ψ i) (by rw [mul_assoc, prod_mul_prod_compl, e])]; simp [rm]
  refine ⟨a, fun v => by simp only [dl, a, L.fd.2], fun i z => ?_⟩
  rw [← eq_invCharacter_of_mul_eq_one (χ := ω * ∏ i ∈ univ.erase i, ψ i) (by rw [mul_assoc, prod_erase_mul _ _ (mem_univ i), e])]; simp [dl, rm, pi, sdiff_erase_self]
include h z in
theorem IsFormArray.k {a : Finset I → A} {n} (H : ∀ j K, n ≤ #K → lam j K = ∑ T, a T * d T j K) {Ψ ω b} (e : ω * ∏ i, (c Ψ i).1 = 1) (q : IsTensorCocycle (c Ψ ·) (fun i => vl (c Ψ i) ∘ g i) ω b) (T) (sb : ∀ j, ∀ K ≠ T, #K < n → b (L.x j) K = 0) :
    ∑ j, ev Ψ (lam j T - ∑ S, a S * d S j T) * b (L.x j) T = FormArraySum τ (fun i => vl (c Ψ i) ∘ y i) (fun i => vl (c Ψ i) ∘ s i) b := by
  have D := fun S => (sum_mulVec_apply_eq_double_sum (b ∘ L.x) S).symm.trans (congrFun ((L.fd.1 _ _ _ (rp_rm_of_cocycles (fun i => (c Ψ i).2) (continuous_of_mul_eq_one e (continuous_prod_characters _)) fun i => z i _)).1 ⟨b, zv_iff_mem_zr_rm.1 q, rfl⟩) S)
  rw [← sum_congr rfl fun j _ => sum_eq_single_of_mem (f := fun K => ev Ψ (lam j K - ∑ S, a S * d S j K) * b (L.x j) K) T (mem_univ _) fun K _ o => (le_or_gt n #K).elim (fun l => by rw [H j K l, sub_self, map_zero, zero_mul]) fun l => by rw [sb j K o l, mul_zero]]
  simp only [map_sub, sub_mul, sum_sub_distrib, (h.2 Ψ ω e).2.1 b q, map_sum, map_mul, (h.2 Ψ ω e).1, sum_mul, sub_eq_self]
  rw [sum_congr rfl fun _ _ => sum_comm, sum_comm]
  exact sum_eq_zero fun S _ => by simp only [mul_assoc, ← mul_sum]; exact mul_eq_zero_of_right _ (D S)
omit h z
theorem cp_surjective (ψ : I → ContinuousCharacterPoint p U) : ∃ Ψ, cp Ψ = ψ := ⟨⟨∏ i, (ψ i).1.comp (Pi.evalMonoidHom _ i), (continuous_finsetProd univ fun i _ => (ψ i).2.comp (continuous_apply i)).congr fun u => by simp⟩, funext fun i => Subtype.ext (MonoidHom.ext fun u => by
  change (∏ i, (ψ i).1.comp (Pi.evalMonoidHom _ i)) (Pi.mulSingle i u) = _
  rw [MonoidHom.finsetProd_apply, prod_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp)⟩
omit [Fintype I] in
theorem component_character_mem_of_mem {Ψ : ContinuousCharacterPoint p (I → U)} (u : Ψ.1 ∈ FiniteOrderCharacters₂ p _) (i) : (cp Ψ i).1 ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.comp_continuous (g := Ψ.1) u (continuous_mulSingle (A := fun _ : I => U) i)
theorem exists_padicInt_hom_generator_ne_one (L : RelatorLayer U) : ∃ f : U →* Multiplicative ℤ_[p], Continuous f ∧ ∃ j, f (L.x j) ≠ 1 := by
  obtain ⟨lx, hx⟩ := C.exists_dual_basis_of_isProPSurfaceGroup Y L.uv.1 L.uv.2.1
  obtain ⟨j⟩ : Nonempty (Fin L.h ⊕ Fin L.h) := ⟨.inl ⟨0, by have := L.uv.2.1.1; omega⟩⟩
  exact ⟨.mk' (fun u => .ofAdd (lx j u)) fun u v => (hx.1 j).1.2.2 _ u.2 _ v.2, (hx.1 j).1.1.comp continuous_subtype_val, j, fun q => by simpa using ((hx.1 j).2.2 j).symm.trans (show lx j (L.x j) = 0 from q)⟩
theorem formArray_relation_vanish_and_proportional (ad : IsVertexCommutatorSet G τ) (fm : ∀ i, IsDualBoundaryFamily G L τ (g i) (y i) (s i)) {lam d} (h : IsFormArray L τ g y s vl cp lam d) {a : Finset I → Br p (I → U)} {T : Finset I} (H : ∀ j K, #T + 1 ≤ #K → lam j K = ∑ S, a S * d S j K) (n : Tᶜ ≠ ∅) {r : _ → _} (hr : ∀ j, r j = lam j T - ∑ S, a S * d S j T) :
    (∀ Ψ, ∏ i ∈ Tᶜ, (cp Ψ i).1 = 1 → ∀ j, vl Ψ (r j) = 0) ∧ ((∀ j k, r j * d T k T = r k * d T j T) → ∃ c, ∀ j, r j = c * d T j T) := by
  have ft : ∀ Ψ u, vl Ψ ((∏ i ∈ Tᶜ, th p U i) u) = (∏ i ∈ Tᶜ, (cp Ψ i).1) u := fun Ψ u => by rw [MonoidHom.finsetProd_apply, map_prod, MonoidHom.finsetProd_apply]; rfl
  obtain ⟨i, m⟩ := nonempty_iff_ne_empty.2 n
  have z := fun i ψ => ((fm i).1 ψ).1
  obtain ⟨k1, k2⟩ := relation_map_eq_zero_and_proportional (C := ℂ_[p]) (r := r) (μ := (d T · T)) (θ := fun j => (∏ i ∈ Tᶜ, th p U i) (L.x j)⁻¹) koszulExactAtEnds_holds L.uv.2.1.1 (u_as' (characterFamilyRegularity_of boundedRingNoetherianFactorial_holds) Y U _ L.x L.χ _ L.uv ((u_as' kf_holds Y U U L.uv.1 L.uv.1).2.2 I) _ _ (Pi.evalMonoidHom _ i) 1 one_mem_finiteOrderCharacters_point
    continuous_pi_ite_mem_one (continuous_apply i) (fun y => if_pos m) fun Ψ u => (ft Ψ u).trans ((prod_co_apply_eq_apply_ite _ _ _).trans (mul_one _).symm)) (fun j => (map_mul _ _ _).symm.trans (by rw [mul_inv_cancel, map_one])) fun w => boundedFunctionRing_ext fun Ψ => by
      have := (sum_dl_mul_eq_pi (L := L) (g := fun i => vl (cp Ψ i) ∘ g i) (invCharacter_mul_self (∏ i, (cp Ψ i).1)) T).2.1 (vl Ψ ∘ w)
      simpa only [SurfaceGroupOuterActions.mu, map_sum, map_mul, map_sub, map_one, ft, (h.2 Ψ _ (invCharacter_mul_self _)).1, Pi.sub_apply, Pi.one_apply, Function.comp, invCharacter_apply] using this
  refine ⟨fun Ψ e => k1 (boundedFunctionRing_ext fun Ψ => ?_) _ fun j => (ft Ψ _).trans (DFunLike.congr_fun e _), k2⟩
  have := h.k (fun i ψ => (z i ψ).1) H (invCharacter_mul_self _) (zv_iff_mem_zr_rm.2 ((rp_rm_of_cocycles (fun i => (cp Ψ i).2) (continuous_invCharacter (continuous_prod_characters _)) fun i => (z i _).1).bo (mem_matrixCoboundaries_iff.2 ⟨Pi.single T 1, fun _ => rfl⟩))) T fun j K o l => by
    simp [rm, o, show ¬ T ⊆ K from fun q => o (eq_of_subset_of_card_le q (by omega)).symm]
  simp only [map_sum, map_mul, map_sub (vl Ψ) _ 1, map_one, map_zero, ft, hr]
  refine Eq.trans (by simp only [Pi.sub_apply, mulVec_single_one, col_apply, (sum_dl_mul_eq_pi (L := L) (invCharacter_mul_self _) T).1, Pi.single_eq_same, invCharacter_apply]) (this.trans (sum_eq_zero fun i _ => sum_eq_zero fun t m => mul_eq_zero_of_right _ ?_))
  have k1 : ∀ θ : Pt p U, θ t.2 = 1 := fun θ => congrArg Units.val (Abelianization.commutator_subset_ker θ.toHomUnits (ad t m).2.2)
  rw [← add_left_inj (ph _ _ (Pi.single T 1)), ← vertex_form_add, sub_add_cancel, ph_rm_mulVec (s := fun x => (vl (cp Ψ x) ∘ s x) t.1) fun j _ => by rw [(z j _).2 t m _ (ad t m).2.1, k1]; simp]; simp [k1]
set_option maxHeartbeats 1000000 in
theorem form_array_statement_of_pairingAndRestriction (pn : PairingAndRestriction) : RelatorConnectingClass := by
  intro p _ Y G ⟨cg, _⟩ _ _ _ U₀ lo ex
  suffices ∀ (I : Type) [Fintype I] m n, n + m = Fintype.card I + 1 → ∀ U ≤ U₀, ∀ (L : RelatorLayer U) τ (g : I → _) (y : I → _) (s : I → _), IsVertexCommutatorSet G τ → (∀ i, IsDualBoundaryFamily G L τ (g i) (y i) (s i)) → ∀ lam d, IsFormArray L τ g y s vl cp lam d →
      ∃ a : Finset I → Br p (I → U), a univ = 1 ∧ ∀ j K, n ≤ #K → lam j K = ∑ S, a S * d S j K by
    intro U l L τ I _ g y s ψ ad fm ω b e q
    obtain ⟨Ψ, rfl⟩ := cp_surjective ψ
    obtain ⟨lam, d, h⟩ := exists_formArray L τ g y s fun i ψ => ((fm i).1 ψ).1.1
    obtain ⟨a, -, H⟩ := this I _ 0 (zero_add _) U l L τ g y s ad fm lam d h
    exact (h.k (fun i ψ => ((fm i).1 ψ).1.1) H e q ∅ (by simp)).symm.trans (sum_eq_zero fun j _ => by rw [H j _ le_rfl, sub_self, map_zero, zero_mul])
  intro I _ m
  induction m with
  | zero => exact fun n e _ _ _ _ _ _ _ _ _ _ _ _ => ⟨1, rfl, fun _ K l => by have := card_le_univ K; omega⟩
  | succ m ih =>
  intro n e U l L τ g y s ad fm lam d h
  replace ih := ih (n + 1) (by omega)
  obtain ⟨a, a1, H⟩ := ih U l L τ g y s ad fm lam d h
  have z := fun i ψ => ((fm i).1 ψ).1.1
  have d0 : ∀ T K, ¬ K ⊆ T → ∀ j, d T j K = 0 := fun T K o j => boundedFunctionRing_ext fun Ψ => by rw [(h.2 Ψ _ (invCharacter_mul_self _)).1, dl_eq_zero_of_not_subset o, map_zero]
  suffices ∀ T, #T = n → ∃ c, (T = univ → c = 0) ∧ ∀ j, lam j T - ∑ S, a S * d S j T = c * d T j T by
    choose! c c1 c2 using this
    refine ⟨fun T => a T + if #T = n then c T else 0, by simp only [a1]; split_ifs with o; exacts [by rw [c1 _ o rfl, add_zero], add_zero _], fun j K o => ?_⟩
    simp only [add_mul, sum_add_distrib]
    rw [sum_eq_single_of_mem (f := fun S => (if #S = n then c S else 0) * d S j K) K (mem_univ _) fun S _ q => by
      split_ifs with r; exacts [by rw [d0 _ _ fun u => q (eq_of_subset_of_card_le u (by omega)).symm, mul_zero], zero_mul _]]
    split_ifs with r; exacts [by rw [← c2 K r, add_sub_cancel], by rw [zero_mul, add_zero, H j K (by omega)]]
  rintro T rfl
  have dg := fun Ψ : ContinuousCharacterPoint p (I → U) => sum_dl_mul_eq_pi (L := L) (g := fun i => vl (cp Ψ i) ∘ g i) (invCharacter_mul_self (∏ i, (cp Ψ i).1))
  simp only [← fun Ψ => (h.2 Ψ _ (invCharacter_mul_self _)).1] at dg
  by_cases tu : T = univ
  · refine ⟨0, fun _ => rfl, fun j => ?_⟩
    rw [tu, h.1, sum_eq_single_of_mem univ (mem_univ _) fun S _ q => by rw [d0 _ _ (mt univ_subset_iff.1 q), mul_zero], show d univ j univ = 0 from boundedFunctionRing_ext fun Ψ => by
      simpa [Pi.single_apply, SurfaceGroupOuterActions.mu, invCharacter_apply] using (dg Ψ univ).2.1 (Pi.single j 1)]; simp
  have nT : Tᶜ ≠ ∅ := mt (compl_eq_empty_iff T).1 tu
  refine ((formArray_relation_vanish_and_proportional ad fm h H nT fun _ => rfl).2 fun j k => sub_eq_zero.1 (by_contra fun n => ?_)).imp fun c o => ⟨fun q => absurd q tu, o⟩
  generalize hr : (fun j => lam j T - ∑ S, a S * d S j T) = r
  replace hr := congrFun hr
  simp only [hr] at n
  suffices ∃ Ψ, vl Ψ (r j * d T k T - r k * d T j T) ≠ 0 ∧ ∀ v : _ → ℂ_[p], ∑ j, vl Ψ (d T j T) * v j = 0 → ∑ j, vl Ψ (r j) * v j = 0 by
    obtain ⟨Ψ, u, v⟩ := this
    have := v (Pi.single j (vl Ψ (d T k T)) - Pi.single k (vl Ψ (d T j T))) (by simp [mul_sub, Pi.single_apply, mul_comm, -Fintype.sum_sum_type])
    simp only [Pi.sub_apply, mul_sub, sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    exact u (by rw [map_sub, map_mul, map_mul]; exact this)
  obtain ⟨f1, -, f3⟩ := u_as' kf_holds Y U U L.uv.1 L.uv.1
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U f1
  have kz := fun ψ : ContinuousCharacterPoint p U => ((u_as' sectionsFoxVectorsFibres_holds Y U _ L.x L.χ U L.uv f1 (uc p U) ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun _ _ => (mul_one _).symm⟩).2.2 ψ ψ.1 rfl).2.2
  have ce : ∀ i : I, (univ.erase i)ᶜ = {i} := by simp
  by_cases o : ∃ i, T = univ.erase i
  · obtain ⟨i, rfl⟩ := o
    refine (Br_ne_zero_iff_exists_value_ne_zero.1 n).imp fun Ψ u => ⟨u, fun v q => ?_⟩
    have q' := ((dg Ψ _).2.1 v).symm.trans q
    rw [ce, prod_singleton] at q'
    obtain ⟨c, m, rfl⟩ := (kz ⟨_, continuous_invCharacter (cp Ψ i).2⟩ v).1 q'
    simp only [← hr, sum_eq_add_of_mem univ (univ.erase i) (mem_univ _) (mem_univ _) (Ne.symm tu) fun S _ w => mul_eq_zero_of_right (a S) (d0 S _ (fun u => ((erase_covBy (mem_univ i)).eq_or_eq u (subset_univ S)).elim w.2 w.1) _),
      a1, one_mul, map_sub, map_add, map_mul, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib, mul_assoc, ← mul_sum, q, Function.comp, (h.2 Ψ _ (invCharacter_mul_self _)).2.2 i c m, (dg Ψ ∅).2.2] at q ⊢
    rw [q, mul_zero, add_zero]; exact sub_eq_zero.2 (((fm i).1 _).2 _ (invCharacter_mul_self _) c m)
  have o1 : ∀ i, Tᶜ ≠ {i} := fun i q => o ⟨i, compl_injective (q.trans (ce i).symm)⟩
  obtain ⟨⟨F, _, u, v⟩, -⟩ := prescribedProduct_holds p U f1 I ∅ 1 _ one_mem_finiteOrderCharacters_point rfl
  obtain ⟨Ψ₀, ⟨u, -⟩, v⟩ := (u.and (v _ (by simpa using th_vl_ne_zero n))).exists
  obtain ⟨R, r1, r2⟩ := la_eq_zero_of_zv_of_support pn cg lo ex (C := fun K => K = T ∨ #T < #K) (B := Tᶜ) (fun O l L τ g y s ψ ad fm e ω b e' q sb => by
    obtain ⟨Ψ, rfl⟩ := cp_surjective ψ
    obtain ⟨lam, d, h⟩ := exists_formArray L τ g y s fun i ψ => ((fm i).1 ψ).1.1
    obtain ⟨a, -, H⟩ := ih O l L τ g y s ad fm lam d h
    exact (h.k (fun i ψ => ((fm i).1 ψ).1.1) H e' q T fun j K o l => sb _ _ fun q => q.elim o (by omega)).symm.trans (sum_eq_zero fun j _ => by rw [(formArray_relation_vanish_and_proportional ad fm h H nT fun _ => rfl).1 Ψ e, zero_mul])) l L ad fm
    (ζ := ∏ i ∈ Tᶜ, co Ψ₀.1 i) ((funext (prod_co_apply_eq_apply_ite Ψ₀.1 Tᶜ)).symm ▸ IsLocallyConstant.comp_continuous (g := Ψ₀.1) u continuous_pi_ite_mem_one : IsLocallyConstant _)
  obtain ⟨⟨F, _, w1, w2⟩, w3⟩ := prescribedProduct_holds p U f1 I Tᶜ Ψ₀.1 _ u rfl
  obtain ⟨f, cf, j₀, nf⟩ := exists_padicInt_hom_generator_ne_one L
  obtain ⟨Ψ, ⟨⟨u1, u2⟩, u3⟩, u4, u5⟩ := ((w1.and (w2 (fun ψ => ∀ c, vl ⟨ψ, c⟩ (r j * d T k T - r k * d T j T) ≠ 0) (Ti_iff_exists_nonvanishing_function.2 ⟨_, ⟨Ψ₀, rfl, v Ψ₀.2⟩, fun Ψ _ q _ => q⟩))).and ((Filter.eventually_all.2 fun i => w2 _ ((w3 i (o1 i)).1 _ (Th_and_of_isDomain (r1 i) (fm i).2))).and
    ((Filter.eventually_all_finset (univ.filter fun K => T ⊂ K ∧ K ≠ univ)).2 fun K q => w2 (fun Ψ => (∏ i ∈ Kᶜ, co Ψ i) (L.x j₀) ≠ 1) (by
      obtain ⟨-, q1, q2⟩ := mem_filter.1 q
      obtain ⟨i, mi⟩ := nonempty_iff_ne_empty.2 (mt (compl_eq_empty_iff K).1 q2)
      by_cases q3 : Kᶜ = {i}
      · simpa only [q3, prod_singleton] using (w3 i (o1 i)).1 _ (generic_apply_ne_one_of_padicInt_hom_ne_one cf nf)
      simpa only [MonoidHom.coprod_apply, map_one, one_mul] using (w3 i (o1 i)).2 Kᶜ _ (fun w => q3 (by rw [← insert_erase mi, w]; rfl)) (fun w => q1.ne' (compl_injective (by rw [← insert_erase mi, w, insert_erase (compl_subset_compl.2 q1.subset mi)])))
        (generic_apply_ne_one_of_padicInt_hom_ne_one (l := f.comp (.snd U U)) (y := (1, L.x j₀)) (cf.comp continuous_snd) nf))))).exists
  refine ⟨Ψ, u3 Ψ.2, fun v q => ?_⟩
  obtain ⟨w, rfl, b1, b2⟩ := exists_extension_of_finset_indexed_linear_system (d := fun S j K => vl Ψ (d S j K)) (fun S K o j => by rw [d0 S K o, map_zero]) q fun K k => by
    by_cases ku : K = univ
    · obtain ⟨i, mi⟩ := nonempty_iff_ne_empty.2 nT
      obtain ⟨c, m, nc⟩ := ((pn p Y U L).1 _ _ (cp Ψ i).2 (invCharacter_mul_self _) _ (z i _)).2 ((u4 i).2 _).2
      refine ⟨univ.erase i, fun j => c (L.x j) / pi L.x L.δ (invCharacter (cp Ψ i).1) (vl (cp Ψ i) ∘ g i) c, ssubset_of_ne_of_subset (fun q => o ⟨i, q⟩) (subset_erase.2 ⟨subset_univ _, mem_compl.1 mi⟩), by simp only [← mul_div_assoc, ← sum_div, ku, (dg Ψ ∅).2.2]; exact div_self nc, fun K' n _ => ?_⟩
      simp only [← mul_div_assoc, ← sum_div]
      by_cases q : univ.erase i ⊆ K'
      · rw [((erase_covBy (mem_univ i)).eq_or_eq q (subset_univ _)).resolve_right (ku ▸ n), (dg Ψ _).2.1, ce, prod_singleton]
        exact div_eq_zero_iff.2 (.inl ((kz ⟨_, continuous_invCharacter (cp Ψ i).2⟩ _).2 ⟨c, m, rfl⟩))
      · simp [d0 _ _ q]
    have n1 : vl Ψ (d K j₀.swap K) ≠ 0 := fun q => u5 K (by simp [k, ku]) (by
      have := (dg Ψ K).2.1 (Pi.single j₀.swap 1)
      simp only [Pi.single_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, q, zero_mul] at this
      cases j₀ <;> simpa [-MonoidHom.finsetProd_apply, Pi.single_apply, SurfaceGroupOuterActions.mu, invCharacter_apply, sub_eq_zero, cp] using this.symm)
    exact ⟨K, Pi.single j₀.swap (vl Ψ (d K j₀.swap K))⁻¹, k, by simp [Pi.single_apply, n1], fun K' n l => by simp [d0 K' K fun q => n (eq_of_subset_of_card_le q l).symm]⟩
  have rp := rp_rm_of_cocycles (fun i => (cp Ψ i).2) (continuous_invCharacter (continuous_prod_characters (ψ := cp Ψ) univ)) fun i => z i _
  obtain ⟨b, m, rfl⟩ := (L.fd.1 _ _ w rp).2 (funext fun K => (sum_mulVec_apply_eq_double_sum w K).trans (by simpa only [(h.2 Ψ _ (invCharacter_mul_self _)).1, Pi.zero_apply] using b2 K))
  have sb : ∀ u K, ¬ T ⊆ K → b u K = 0 := fun u => (ub_of_uv (C.proP_surfaceGroup Y) L.uv).2.2.2.2.2.induction (P := fun u => ∀ K, ¬ T ⊆ K → b u K = 0) (fun u q => by
    have mv : ∀ u v, (∀ K, ¬ T ⊆ K → b v K = 0) → ∀ K, ¬ T ⊆ K → b (u * v) K = b u K := fun u v q K o => by
      rw [(mem_matrixCocycles_iff.1 m).2, Pi.add_apply, mulVec_apply_eq_sum_powerset, sum_eq_zero fun J w => by rw [q J fun r => o (r.trans (mem_powerset.1 w)), mul_zero], add_zero]
    have b0 : b 1 = 0 := by simpa [rp.2.1] using (mem_matrixCocycles_iff.1 m).2 1 1
    induction q using Subgroup.closure_induction with
    | mem u q => obtain ⟨j, rfl⟩ := q; exact b1 j
    | one => simp [b0]
    | mul u v _ _ q r => exact fun K o => (mv u v r K o).trans (q K o)
    | inv u _ q => exact fun K o => by rw [← mv _ u q K o, inv_mul_cancel, b0]; rfl) (by
      simp only [Set.setOf_forall]; exact isClosed_iInter fun K => isClosed_iInter fun _ => isClosed_eq ((continuous_apply K).comp (mem_matrixCocycles_iff.1 m).1) continuous_const) u
  have sb' : ∀ u K, ¬ (K = T ∨ #T < #K) → b u K = 0 := fun u K o => sb u K fun q => o ((eq_or_ssubset_of_subset q).imp .symm card_lt_card)
  simp only [← hr]
  exact (h.k z H (invCharacter_mul_self _) (zv_iff_mem_zr_rm.2 m) T fun j K o l => sb' _ _ fun q => q.elim o (by omega)).trans (r2 (cp Ψ) (fun i => ⟨component_character_mem_of_mem u1 i, (u4 i).1⟩) u2 _ b (invCharacter_mul_self _) (zv_iff_mem_zr_rm.2 m) sb')
end ProPGrothendieck.SO.X
