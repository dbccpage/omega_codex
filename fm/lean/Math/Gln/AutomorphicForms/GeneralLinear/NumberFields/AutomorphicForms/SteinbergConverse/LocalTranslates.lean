import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.LocalFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong SimpleSupercuspidalTypeProps)
open GeneralLinearForms.Main.Top Base GeneralLinearForms.Proofs₂.LocalWhittakerTest
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl (norm_sum_le_ultrametric)
namespace Loc
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

section
variable {H H' : Type} [Group H] [Group H']
lemma act_mapDomain₂ (j : H → H') (ν : H →₀ ℂ) (F : H' → ℂ) (g : H') : act (ν.mapDomain j) F g = ν.sum fun y c => c * F (g * j y) :=
  Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])
lemma act_ne {ν : H →₀ ℂ} {F : H → ℂ} {g : H} (h : act ν F g ≠ 0) : ∃ y ∈ ν.support, F (g * y) ≠ 0 :=
  let ⟨y, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero h; ⟨y, a, right_ne_zero_of_mul b⟩
lemma act_eq {ν : H →₀ ℂ} {F F' : H → ℂ} {g g' : H} {c : ℂ} (h : ∀ y ∈ ν.support, F (g * y) = c * F' (g' * y)) : act ν F g = c * act ν F' g' := by
  rw [act, act, Finsupp.mul_sum]; exact Finsupp.sum_congr fun y hy => by rw [h y hy, mul_left_comm]
lemma ex_conv (μ ν : H →₀ ℂ) : ∃ ρ : H →₀ ℂ, (∀ x ∈ ρ.support, ∃ y ∈ μ.support, ∃ z ∈ ν.support, x = y * z) ∧ ∀ φ, act ρ φ = act μ (act ν φ) := by
  refine ⟨μ.sum fun y c => (c • ν).mapDomain (y * ·), fun x hx => ?_, fun φ => funext fun g => ?_⟩
  · obtain ⟨y, hy, e⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hx)
    obtain ⟨z, hz, e⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support e)
    exact ⟨y, hy, z, Finsupp.support_smul hz, e.symm⟩
  · rw [act, Finsupp.sum_sum_index (by simp) (by simp [add_mul])]
    refine Finsupp.sum_congr fun y _ => (act_mapDomain₂ _ _ φ g).trans ?_
    rw [Finsupp.sum_smul_index (by simp), act, Finsupp.mul_sum]
    simp only [mul_assoc]
end

section
variable {v : Pl k} {U J : Set (AdicGeneralLinear v m)} {W f : AdicGeneralLinear v m → ℂ} {a l : AdicGeneralLinear v m →₀ ℂ}
lemma isLocalWhittakerFunction_act (h : IsLocalWhittakerFunction v W) : IsLocalWhittakerFunction v (act a W) := fun y g hy => act_eq fun x _ => by rw [mul_assoc, h y _ hy]
lemma det_act (h : ∀ g, W g ≠ 0 → ‖g.val.det‖ = 1) (ha : ∀ x ∈ a.support, ‖x.val.det‖ = 1) (g) (e : act a W g ≠ 0) : ‖g.val.det‖ = 1 := by
  obtain ⟨y, hy, e⟩ := act_ne e
  have := h _ e
  rwa [Units.val_mul, det_mul, norm_mul, ha y hy, mul_one] at this
lemma norm_lastRow_le_of_act_ne_zero {C B : ℝ} (h0 : 0 ≤ B) (h : ∀ g, W g ≠ 0 → ‖lastRow₄ g‖ ≤ C) (ha : ∀ x ∈ a.support, ∀ i j, ‖x.inv i j‖ ≤ B) (g) (e : act a W g ≠ 0) :
    ‖lastRow₄ g‖ ≤ C * B := by
  obtain ⟨y, hy, e⟩ := act_ne e
  have := norm_lastRow_mul_le (g * y) y⁻¹ h0 (ha y hy)
  rw [mul_inv_cancel_right] at this
  exact this.trans (mul_le_mul_of_nonneg_right (h _ e) h0)
lemma bd_inv (a : AdicGeneralLinear v m →₀ ℂ) : ∃ B ≥ (0 : ℝ), ∀ x ∈ a.support, ∀ i j, ‖x.inv i j‖ ≤ B :=
  ⟨∑ x ∈ a.support, ∑ p : Fin m × Fin m, ‖x.inv p.1 p.2‖, by positivity, fun x hx i j =>
    (Finset.single_le_sum (f := fun p : Fin m × Fin m => ‖x.inv p.1 p.2‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, j))).trans
      (Finset.single_le_sum (f := fun x : AdicGeneralLinear v m => ∑ p : Fin m × Fin m, ‖x.inv p.1 p.2‖) (fun _ _ => by positivity) hx)⟩
lemma kirillov_centre_mirabolic (hm : m ≠ 0) (K : KirillovCondition v (iwahoriSet₅ v m) a) : ∃ ξ : AdicGeneralLinear v m → ℂ, ξ 1 = 1 ∧ ∀ W, IsLocalWhittakerFunction v W → Fix v (.id _) (iwahoriSet₅ v m) W → (∀ g, W g ≠ 0 → ‖g.val.det‖ = 1) →
    ∀ z p, IsUnipotentFromRow (m - 1) p → act a W (blockScalarDiagonal m z * p) = W 1 * ((if ‖z.val‖ = 1 then 1 else 0) * ξ p) := by
  obtain ⟨-, ξ, h1, h⟩ := K
  refine ⟨ξ, h1, fun W hW hf hd z p hp => ?_⟩
  have := h (fun g => W (blockScalarDiagonal m z * g)) (fun y g hy => by dsimp only; rw [← mul_assoc, (scalarMatrix_commute₃ z y).eq, mul_assoc, hW y _ hy])
    (fun x hx g => by beta_reduce; rw [← mul_assoc, hf x hx]) p hp
  rw [act_eq (F' := fun g => W (blockScalarDiagonal m z * g)) (g' := p) (c := 1) fun y _ => by rw [one_mul, mul_assoc], this, one_mul, mul_one]
  split_ifs with c
  · simpa using Or.inl (by simpa using hf _ (scalarMatrix_mem_iwahori c) 1)
  · have : W (blockScalarDiagonal m z) = 0 := by
      by_contra e
      exact c ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 (norm_det_scalarMatrix z ▸ hd _ e))
    simp [this]
end

lemma conj_jFin (w : Pl k) (x : AdicGeneralLinear w m) (y : G k m) : finitePlaceEmbedding w x * y = y * finitePlaceEmbedding w ((gv w y)⁻¹ * x * gv w y) := by
  have J := (adelicAnalysis_aux_three_holds k m).jF w
  refine (adelicAnalysis_aux_three_holds k m).ext _ _ (by rw [map_mul, map_mul, (J _).1, (J _).1, one_mul, mul_one]) fun v => ?_
  rw [map_mul, map_mul]
  by_cases e : v = w
  · subst e; rw [(J _).2.1, (J _).2.1]; group
  · rw [(J _).2.2 v e, (J _).2.2 v e, one_mul, mul_one]
lemma act_right_equivariant {μ : G k m →₀ ℂ} {φ : G k m → ℂ} {w : Pl k} {x : AdicGeneralLinear w m} {c : ℂ}
    (h : ∀ y ∈ μ.support, ∀ g, φ (g * finitePlaceEmbedding w ((gv w y)⁻¹ * x * gv w y)) = c * φ g) (g) : act μ φ (g * finitePlaceEmbedding w x) = c * act μ φ g :=
  act_eq fun y hy => by rw [mul_assoc, conj_jFin, ← mul_assoc, h y hy]
lemma act_rt' {μ : G k m →₀ ℂ} {φ : G k m → ℂ} {w : Pl k} {x : AdicGeneralLinear w m} {c : ℂ} (hμ : ∀ y ∈ μ.support, gv w y = 1)
    (h : ∀ g, φ (g * finitePlaceEmbedding w x) = c * φ g) (g) : act μ φ (g * finitePlaceEmbedding w x) = c * act μ φ g :=
  act_right_equivariant (fun y hy g => by rw [hμ y hy, inv_one, one_mul, mul_one, h]) g
lemma act_fix {μ : G k m →₀ ℂ} {φ : G k m → ℂ} {w : Pl k} {U} (hμ : ∀ y ∈ μ.support, gv w y = 1) (h : Fix w (finitePlaceEmbedding w) U φ) : Fix w (finitePlaceEmbedding w) U (act μ φ) :=
  fun x hx g => (act_rt' hμ (c := 1) (fun g => by rw [h x hx, one_mul]) g).trans (one_mul _)
lemma localComponent_eq_one_of_mem_support_mapDomain {v w : Pl k} (e : w ≠ v) (a : AdicGeneralLinear v m →₀ ℂ) : ∀ y ∈ (a.mapDomain (finitePlaceEmbedding v : _ →* G k m)).support, gv w y = 1 := fun y hy => by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
  exact ((adelicAnalysis_aux_three_holds k m).jF v x).2.2 w e

variable (S : Finset (Pl k))
def fold (a : ∀ v : Pl k, AdicGeneralLinear v m →₀ ℂ) (l : List (Pl k)) (φ : G k m → ℂ) : G k m → ℂ := l.foldr (fun v => act ((a v).mapDomain (finitePlaceEmbedding v))) φ
lemma ex_fold (a : ∀ v : Pl k, AdicGeneralLinear v m →₀ ℂ) (l : List (Pl k)) (hl : ∀ v ∈ l, v ∈ S) :
    ∃ μ : G k m →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces S y) ∧ ∀ φ, act μ φ = fold a l φ := by
  induction l with
  | nil => exact ⟨.single 1 1, fun y hy => Finset.mem_singleton.1 (Finsupp.support_single_subset hy) ▸ ⟨map_one _, fun _ _ => map_one _⟩,
      fun φ => funext fun g => by simp [act, fold]⟩
  | cons v l ih =>
    obtain ⟨ν, h, e⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨ρ, h', e'⟩ := ex_conv ((a v).mapDomain (finitePlaceEmbedding v : _ →* G k m)) ν
    refine ⟨ρ, fun x hx => ?_, fun φ => by rw [e', e]; rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := h' x hx
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    have o := on_jFin S (hl v List.mem_cons_self) x
    exact ⟨by rw [map_mul, o.1, (h z hz).1, one_mul], fun w hw => by rw [map_mul, o.2 w hw, (h z hz).2 w hw, one_mul]⟩

def LocalFunctionProduct₃ (f : ∀ v : Pl k, AdicGeneralLinear v m → ℂ) (g : G k m) : ℂ := ∏ v ∈ S, f v (gv v g)
variable {S} {f : ∀ v : Pl k, AdicGeneralLinear v m → ℂ} {v : Pl k}
lemma localFunctionProduct_mul_localEmbedding (hv : v ∈ S) (g) (x : AdicGeneralLinear v m) : LocalFunctionProduct₃ S f (g * finitePlaceEmbedding v x) = f v (gv v g * x) * LocalFunctionProduct₃ (S.erase v) f g := by
  have J := (adelicAnalysis_aux_three_holds k m).jF v x
  rw [LocalFunctionProduct₃, ← Finset.mul_prod_erase _ _ hv, map_mul, J.2.1]
  exact congrArg _ (Finset.prod_congr rfl fun w hw => by rw [map_mul, J.2.2 w (Finset.ne_of_mem_erase hw), mul_one])
lemma localFunctionProduct_right_equivariant (hv : v ∈ S) {x : AdicGeneralLinear v m} {c : ℂ} (h : ∀ g, f v (g * x) = c * f v g) (g) : LocalFunctionProduct₃ S f (g * finitePlaceEmbedding v x) = c * LocalFunctionProduct₃ S f g := by
  rw [localFunctionProduct_mul_localEmbedding hv, h, mul_assoc]; exact congrArg _ (Finset.mul_prod_erase S (fun v => f v (gv v g)) hv)
lemma localFunctionProduct_fixed (hv : v ∈ S) {U} (h : Fix v (.id _) U (f v)) : Fix v (finitePlaceEmbedding v) U (LocalFunctionProduct₃ S f) :=
  fun x hx g => (localFunctionProduct_right_equivariant hv (c := 1) (fun g => (h x hx g).trans (one_mul _).symm) g).trans (one_mul _)
lemma act_localFunctionProduct (hv : v ∈ S) (a : AdicGeneralLinear v m →₀ ℂ) (g) : act (a.mapDomain (finitePlaceEmbedding v)) (LocalFunctionProduct₃ S f) g = act a (f v) (gv v g) * LocalFunctionProduct₃ (S.erase v) f g := by
  rw [act_mapDomain₂, act, Finsupp.sum_mul]; simp only [localFunctionProduct_mul_localEmbedding hv, mul_assoc]
lemma fold_localFunctionProduct (a : ∀ v : Pl k, AdicGeneralLinear v m →₀ ℂ) (l : List (Pl k)) (hl : ∀ v ∈ l, v ∈ S) (hn : l.Nodup) :
    fold a l (LocalFunctionProduct₃ S f) = LocalFunctionProduct₃ S fun v => if v ∈ l then act (a v) (f v) else f v := by
  induction l with
  | nil => simp [fold]
  | cons v l ih =>
    have hv := hl v List.mem_cons_self
    rw [List.nodup_cons] at hn
    funext g
    change act _ (fold a l _) g = _
    rw [ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) hn.2, act_localFunctionProduct hv, LocalFunctionProduct₃, LocalFunctionProduct₃, ← Finset.mul_prod_erase _ _ hv, ite_eq_right hn.1, ite_eq_left List.mem_cons_self]
    exact congrArg _ (Finset.prod_congr rfl fun w hw => by simp [Finset.ne_of_mem_erase hw])
lemma ex_tens {L : Finset (Pl k)} (hL : L ⊆ S) (a : ∀ v : Pl k, AdicGeneralLinear v m →₀ ℂ) : ∃ μ : G k m →₀ ℂ, (∀ y ∈ μ.support, IsTrivialOffPlaces L y) ∧ (∀ φ, act μ φ = fold a L.toList φ) ∧
    ∀ f, act μ (LocalFunctionProduct₃ S f) = LocalFunctionProduct₃ S fun v => if v ∈ L then act (a v) (f v) else f v := by
  obtain ⟨μ, h, e⟩ := ex_fold L a L.toList (by simp)
  refine ⟨μ, h, e, fun f => ?_⟩
  rw [e, fold_localFunctionProduct a _ (fun v hv => hL (Finset.mem_toList.1 hv)) L.nodup_toList]
  simp
lemma foldr_lay_eq_fold_and_fix {L : Finset (Pl k)} {a : ∀ v : Pl k, AdicGeneralLinear v m →₀ ℂ} {t : ℕ} {φ : G k m → ℂ} (hφ : ∀ v ∈ L, Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) φ)
    (h : ∀ v ∈ L, ∀ φ : G k m → ℂ, Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) φ → lay v (finitePlaceEmbedding v) t φ = act ((a v).mapDomain (finitePlaceEmbedding v)) φ ∧ Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) (lay v (finitePlaceEmbedding v) t φ))
    (l : List (Pl k)) (hl : ∀ v ∈ l, v ∈ L) : l.foldr (fun v => lay v (finitePlaceEmbedding v) t) φ = fold a l φ ∧ ∀ v ∈ L, Fix v (finitePlaceEmbedding v) (iwahoriSet₅ v m) (fold a l φ) := by
  induction l with
  | nil => exact ⟨rfl, hφ⟩
  | cons v l ih =>
    have hv := hl v List.mem_cons_self
    obtain ⟨e, x⟩ := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    obtain ⟨e', x'⟩ := h v hv _ (x v hv)
    refine ⟨by rw [List.foldr_cons, e, e']; rfl, fun w hw => ?_⟩
    by_cases c : w = v
    · subst c; rw [e'] at x'; exact x'
    · exact act_fix (localComponent_eq_one_of_mem_support_mapDomain c _) (x w hw)

lemma localFunctionProduct_mul_off (g x : G k m) : LocalFunctionProduct₃ S f (g * off S x) = LocalFunctionProduct₃ S f g := Finset.prod_congr rfl fun v hv => by rw [map_mul, localComponent_off, ite_eq_left hv, mul_one]
lemma Pr_unipotent_mul (h : ∀ v, IsLocalWhittakerFunction v (f v)) (y g : G k m) (hy : Uni y) (ho : IsTrivialOffPlaces S y) : LocalFunctionProduct₃ S f (y * g) = psi (sup 0 y) * LocalFunctionProduct₃ S f g := by
  rw [← sup_dec s_converseTheoremPreliminaries_St_base ho, psi_sum adelic_analysis_additive_character, LocalFunctionProduct₃, LocalFunctionProduct₃, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by rw [map_mul]; exact h v _ _ (uni_map (reductionTheory_matrix_holds _ m) (reductionTheory_matrix_holds _ m) _ hy)
lemma logNormDet_mul_add (g h : G k m) : lnd (g * h) = lnd g + lnd h := by rw [lnd, map_mul, (adelic_analysis_logarithm_statement k).mul]; rfl
lemma logNormDet_eq_zero_of_supported {x : G k m} (h : IsTrivialOffPlaces S x) (hd : ∀ v ∈ S, ‖(gv v x).val.det‖ = 1) : lnd x = 0 := by
  refine ((adelic_analysis_logarithm_statement k).fin _ ∅ ?_ fun v _ => ?_).trans Finset.sum_empty
  · exact (pinf.map_det x.val).trans ((congrArg (·.val.det) h.1).trans det_one)
  · refine (congrArg _ (det_localComponent v x)).symm.trans ?_
    by_cases c : v ∈ S
    · exact hd v c
    · simp [h.2 v c]
lemma logNormDet_off_of_norm_det_eq_one {g : G k m} (hd : ∀ v ∈ S, ‖(gv v g).val.det‖ = 1) : lnd (off S g) = lnd g := by
  have := logNormDet_mul_add (g * (off S g)⁻¹) (off S g)
  rw [logNormDet_eq_zero_of_supported (on_part S g).1 fun v hv => ((on_part S g).2 v hv).symm ▸ hd v hv, inv_mul_cancel_right, zero_add] at this
  exact this.symm
lemma uni_of {y : G k m} (h : glInfiniteComponent y = 1) (h' : ∀ v, Uni (gv v y)) : Uni y := fun a b e =>
  (adelic_analysis_basis_statement k).ext _ _ ((congrArg (·.val a b) h).trans (by simp [one_apply, apply_ite pinf])) fun v =>
    (h' v a b e).trans (by simp [apply_ite (pv v)])
lemma gv_dia_eq_dia_map (v : Pl k) (z : (Ad k)ˣ) : gv v (blockScalarDiagonal m z : G k m) = blockScalarDiagonal m (Units.map (pv v).toMonoidHom z) := Units.ext (by rw [localComponent_scalarMatrix, scalarMatrix_val₃]; rfl)
lemma partialMirabolic_localComponent (v : Pl k) {p : ℕ} {g : G k m} (h : IsUnipotentFromRow p g) : IsUnipotentFromRow p (gv v g) := (((reductionTheory_matrix_holds _ m).map _ (pv v)).2.2.2 g).2.2.1 p h

end Loc
end GeneralLinearForms.Steinberg
