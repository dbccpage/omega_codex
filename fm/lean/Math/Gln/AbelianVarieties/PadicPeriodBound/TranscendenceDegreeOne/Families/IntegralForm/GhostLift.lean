import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.BranchTransfer
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.GhostComponents.WittRegularFunctions

open NumberField MvPolynomial
noncomputable section
namespace TranscendenceDegreeOne.E.CF
open MumfordTateTateForms.LG Classical MumfordTateTateForms.AW PeriodBoundConeSystems GW
open MumfordTateTateForms.AS (hd)
open WittVector (teichmuller)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} {Ax A S : Type} [DecidableEq Ax] [CommRing A] [CommRing S]
theorem cfc {V : Type} {P Q : MvPolynomial V S} {β} (h : P = Q) : P.coeff β = Q.coeff β := h ▸ rfl
theorem ex_sum (β : Fin n ⊕ Ax →₀ ℕ) : ∃ γ γ', β = Finsupp.sumElim γ γ' := ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain β).symm⟩
theorem deg_sum [Fintype Ax] (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) : (Finsupp.sumElim γ γ').degree = γ.degree + γ'.degree := by
  simp [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
theorem coeff_rename_inl_sumElim (P : MvPolynomial (Fin n) S) (γ) (γ' : Ax →₀ ℕ) : (rename Sum.inl P).coeff (Finsupp.sumElim γ γ') = if γ' = 0 then P.coeff γ else 0 := by
  split_ifs with h
  · rw [h, Finsupp.sumElim_eq_add, Finsupp.mapDomain_zero, add_zero, coeff_rename_mapDomain _ Sum.inl_injective]
  · refine coeff_rename_eq_zero _ _ _ fun u e => absurd (Finsupp.ext fun a => ?_) h
    have := DFunLike.congr_fun e (.inr a)
    rw [Finsupp.mapDomain_notin_range _ _ (by simp)] at this
    exact this.symm
theorem eval_hasseDeriv_sub_rename [Algebra ℤ S] (φ : A →+* S) (x : Fin n ⊕ Ax → S) (F : MvPolynomial (Fin n ⊕ Ax) ℤ) (P : MvPolynomial (Fin n) A) (γ γ') :
    eval₂ φ x (hd (Finsupp.sumElim γ γ') (F.map (Int.castRingHom A) - rename Sum.inl P)) =
      aeval x (hd (Finsupp.sumElim γ γ') F) - if γ' = 0 then eval₂ φ (fun i => x (.inl i)) (hd γ P) else 0 := by
  have e : (eval₂Hom (C.comp φ) fun i => C (x i) + X i).comp (rename Sum.inl).toRingHom =
      (rename Sum.inl).toRingHom.comp (eval₂Hom (C.comp φ) fun i : Fin n => C (x (.inl i)) + X i) := ringHom_ext (by simp) (by simp)
  rw [aeval_def, eval_hasseDeriv_eq_coeff_taylor, eval_hasseDeriv_eq_coeff_taylor, eval_hasseDeriv_eq_coeff_taylor, map_sub, coeff_sub, ← coeff_rename_inl_sumElim, eval₂Hom_map_hom]
  exact congrArg₂ _ (cfc (eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl)) (cfc (DFunLike.congr_fun e P :))
theorem aeval_hasseDeriv_shift {V : Type} [Algebra ℤ S] (x : V → S) (a : V → MvPolynomial V ℤ) (b : V → ℕ) (e : ∀ u, a u = b u) (F : MvPolynomial V ℤ) (β) :
    aeval x (hd β (aeval (fun u => X u - a u) F)) = aeval (fun u => x u - b u) (hd β F) := by
  rw [aeval_def, aeval_def (f := fun u => x u - b u), eval_hasseDeriv_eq_coeff_taylor, eval_hasseDeriv_eq_coeff_taylor, map_aeval]
  exact cfc (eval₂Hom_congr (RingHom.ext_int _ _) (funext fun u => by simp [e]; ring) rfl)

variable {K₀ : IntermediateField ℚ ℂ} {g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {v : Plc K} {L : Lcl v} {z : Φ.T} {D : NodeJetData Φ K z}
def nl (R : Type) [CommRing R] (M : ℕ) : Fin n ⊕ Ax → Aj Ax n R := Sum.elim (fun i => .C (.X i ^ M)) .X
variable (Ax n v) in
abbrev WittNodeIdeal (M : ℕ) : Ideal (WittVector v.p.1 (Aj Ax n v.k)) := Ideal.span (Set.range fun u => teichmuller _ (nl v.k M u))
variable (Ax) in
abbrev μ : WittVector v.p.1 (PS n v.k) →+* WittVector v.p.1 (Aj Ax n v.k) := WittVector.map C
theorem μ_mem {w M x} (h : x ∈ WittSeriesIdeal n v w M) : μ Ax x ∈ VI _ _ w ⊔ WittNodeIdeal n Ax v M :=
  (sup_le (c := Ideal.comap (μ Ax) (VI _ _ w ⊔ WittNodeIdeal n Ax v M)) (fun _ a => Ideal.mem_sup_left (map_mem_verschiebungIdeal _ a)) (Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨.inl i, (WittVector.map_teichmuller _ _ _).symm⟩)))) h
theorem qA : (v.p.1 : Aj Ax n v.k) = 0 := by rw [← map_natCast C, q0, map_zero]
theorem vanishing_hasseDeriv_sub_rename (E : JetsIntegralAt L D) {w M M' : ℕ} (l : M' + 2 * w ≤ M) (c : Ax → PS n L.O) (F : MvPolynomial (Fin n ⊕ Ax) ℤ) {P} {f : PS n K}
    (cut : Van M (L.up (pat E.y P) - f)) {γ : Fin n →₀ ℕ} {γ' : Ax →₀ ℕ} (a : γ.degree + γ'.degree < w) (H : ∀ β : Fin n →₀ ℕ, (∀ i, β i < M) →
      MvPowerSeries.coeff β (aeval (Sum.elim (fun i => .C (D.y i) + .X i) fun u => L.up (c u)) (hd (Finsupp.sumElim γ γ') F)) =
        if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (β + γ) f else 0) :
    Van (M' + w) (eval₂ MvPowerSeries.C (Sum.elim (fun i => .C (E.y i) + .X i) c) (hd (Finsupp.sumElim γ γ') (F.map (Int.castRingHom _) - rename Sum.inl P))) := by
  refine van_map (f := L.O.subtype) Subtype.val_injective fun β b => ?_
  have c1 := cut (β + γ) fun i => by have := b i; have := Finsupp.le_degree i γ; rw [Finsupp.add_apply]; omega
  have c2 := H β fun i => by have := b i; omega
  have e : ∀ Q, eval₂ MvPowerSeries.C (fun i => .C (E.y i) + .X i) Q = pat E.y Q := fun Q => by
    rw [pat, aeval_def]; exact congrArg (eval₂ · _ Q) (RingHom.ext fun a => by simp [MvPowerSeries.algebraMap_apply])
  rw [map_sub, sub_eq_zero] at c1
  rw [aeval_eq_eval₂Hom] at c2
  rw [eval_hasseDeriv_sub_rename, map_sub, map_sub, map_aeval, sub_eq_zero]
  refine (congrArg (MvPowerSeries.coeff β) (eval₂Hom_congr (RingHom.ext_int _ _) (funext ?_) rfl)).trans (c2.trans ?_)
  · rintro (i | u) <;> simp [E.y_eq]
  · split_ifs
    · simp only [Sum.elim_inl]
      rw [← c1, e, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, coeff_taylorAt_hasseDeriv, map_mul, map_natCast]
    · simp
theorem core [Fintype Ax] (E : JetsIntegralAt L D) {w M M' : ℕ} (w0 : 0 < w) (l : M' + 2 * w ≤ M) (c : Ax → PS n L.O) (F : MvPolynomial (Fin n ⊕ Ax) ℤ) {P} {f : PS n K}
    (cut : Van M (L.up (pat E.y P) - f)) (H : ∀ (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) (β : Fin n →₀ ℕ), γ.degree + γ'.degree < w → (∀ i, β i < M) →
      MvPowerSeries.coeff β (aeval (Sum.elim (fun i => .C (D.y i) + .X i) fun u => L.up (c u)) (hd (Finsupp.sumElim γ γ') F)) =
        if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (β + γ) f else 0)
    (x : Fin n ⊕ Ax → WittVector v.p.1 (Aj Ax n v.k)) (xl : ∀ i, x (.inl i) = teichmuller _ (C (.C (L.ρ (E.y i)) + .X i)))
    (xr : ∀ u, WittVector.constantCoeff (x (.inr u)) = C (L.dn (c u)) + X u) (γ γ') :
    aeval x (hd (Finsupp.sumElim γ γ') F) - (if γ' = 0 then μ Ax (E.te (hd γ P)) else 0) ∈ VI _ _ (w - (γ.degree + γ'.degree)) ⊔ WittNodeIdeal n Ax v M' := by
  obtain ⟨ψ, p1, p2, p3⟩ := ex_psi E w M'
  choose ω hω using fun u => Ideal.Quotient.mk_surjective (ψ (c u))
  let s := (WittVector.map (MvPowerSeries.C (σ := Fin n))).comp L.s
  let y : Fin n ⊕ Ax → _ := Sum.elim (fun i => teichmuller v.p.1 (.C (L.ρ (E.y i)) + .X i)) ω
  have yl : ∀ i, x (.inl i) = μ Ax (y (.inl i)) := fun i => (xl i).trans (WittVector.map_teichmuller _ _ _).symm
  have := tay _ _ _ ((μ Ax).comp s) (WittNodeIdeal n Ax v M') (F.map (Int.castRingHom _) - rename Sum.inl P) x (fun u => μ Ax (y u)) w qA (by
    rintro (i | u)
    · rw [yl, sub_self]; exact zero_mem _
    · have a := p3 (c u)
      rw [← hω, ← map_sub, Ideal.mem_quotient_iff_mem_sup] at a
      have b : μ Ax (teichmuller _ (L.dn (c u)) - ω u) ∈ VI _ _ 1 ⊔ WittNodeIdeal n Ax v M' :=
        μ_mem ((sup_le le_sup_left (sup_le_sup_right (verschiebungIdeal_antitone w0) _)) a)
      have d : x (.inr u) - teichmuller _ (X u) - μ Ax (teichmuller _ (L.dn (c u))) ∈ VI v.p.1 _ 1 := mem_one.2 (by rw [map_sub, map_sub, xr]; simp)
      convert add_mem (add_mem (Ideal.mem_sup_left d) b) (Ideal.mem_sup_right (Ideal.subset_span ⟨.inr u, rfl⟩)) using 1
      simp only [map_sub, nl, y, Sum.elim_inr]; ring) (fun α a => by
    obtain ⟨γ, γ', rfl⟩ := ex_sum α
    rw [deg_sum] at a
    refine sup_le_sup_right (verschiebungIdeal_antitone (Nat.sub_le _ _)) _ (?_ : _ ∈ VI _ _ w ⊔ _)
    rw [show (fun u => μ Ax (y u)) = μ Ax ∘ y from rfl, ← eval₂_comp_left]
    refine μ_mem (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
    have e : (Ideal.Quotient.mk _).comp (eval₂Hom s y) = ψ.comp (eval₂Hom MvPowerSeries.C (Sum.elim (fun i => .C (E.y i) + .X i) c)) := ringHom_ext
      (fun a => by rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C, ← taylorAt_C E.y, p1, JetsIntegralAt.te, eval₂_C]) (by
        rintro (i | u)
        · rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X', Sum.elim_inl, ← taylorAt_X E.y, p1, JetsIntegralAt.te, eval₂_X]; rfl
        · rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']; exact hω u)
    exact (DFunLike.congr_fun e _).trans (p2 _ (vanishing_hasseDeriv_sub_rename E l c F cut a (H γ γ' · a)))) (Finsupp.sumElim γ γ')
  rw [eval_hasseDeriv_sub_rename, deg_sum, funext yl, show (fun u => μ Ax (y (.inl u))) = μ Ax ∘ fun u => y (.inl u) from rfl, ← eval₂_comp_left] at this
  exact this
theorem ρ_surj (L : Lcl v) : Function.Surjective (mA (Ax := Ax) (n := n) L.ρ) := map_surjective _ fun F => by
  have : ∀ x, ∃ a, L.ρ a = x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := v.I) x
    exact ⟨_, L.ρ_eq a ((L.mem _).2 ⟨a, 1, (Ideal.ne_top_iff_one _).1 v.max.ne_top, by simp⟩)⟩
  choose s hs using this
  exact ⟨fun β => s (F β), MvPowerSeries.ext fun β => hs _⟩
theorem nodeElement_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (M) (u : Fin n ⊕ Ax) : mA f (nl R M u) = nl R' M u := by
  cases u <;> simp [nl]
theorem lift {w M : ℕ} (B : WittVector v.p.1 (PS n L.O)) {b} (h : b - μ Ax (WittVector.map L.dn B) ∈ VI _ _ w ⊔ WittNodeIdeal n Ax v M) :
    ∃ B' : WittVector v.p.1 (Aj Ax n L.O), WittVector.map (mA L.ρ) B' = b ∧ ∀ r < w, mA L.O.subtype (WittVector.ghostComponent r B') - C (L.up (WittVector.ghostComponent r B)) ∈
      Ideal.span (Set.range fun u : Fin n ⊕ Ax => nl K M u ^ v.p.1 ^ r) := by
  obtain ⟨y, a, e⟩ := exists_lift_ghostComponent_mem_span (mA (Ax := Ax) (n := n) L.ρ) (nl L.O M) w (ρ_surj L) (b - μ Ax (WittVector.map L.dn B)) (by simpa only [nodeElement_map] using h)
  refine ⟨y + WittVector.map C B, by rw [map_add, a, sub_add, sub_eq_self, sub_eq_zero]; ext1 i; simp [WittVector.map_coeff], fun r l => ?_⟩
  rw [map_add, map_add, gh_map, map_C, add_sub_cancel_right]
  refine Ideal.mem_comap.1 (Ideal.span_le.2 ?_ (e r l))
  rintro _ ⟨u, rfl⟩
  exact Ideal.subset_span ⟨u, by simp only [map_pow, nodeElement_map]⟩
theorem van_C {M a : ℕ} {F : PS n S} (h : Van (a * M) F) : C F ∈ Ideal.span (Set.range fun u : Fin n ⊕ Ax => nl S M u ^ a) :=
  Ideal.Quotient.eq_zero_iff_mem.1 (van_span ((Ideal.Quotient.mk (Ideal.span (Set.range fun u : Fin n ⊕ Ax => nl S M u ^ a))).comp C) (fun i => by
    rw [← map_pow, mul_comm, pow_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨.inl i, by simp [nl]⟩)) h)

end TranscendenceDegreeOne.E.CF
