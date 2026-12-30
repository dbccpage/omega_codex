import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.EpsilonFactors
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
noncomputable section
namespace ArtinSoluble.X.D10.Tm
open C.Zeta.TateFactors LocalCorrespondence LocalCorrespondence.LF Z Form.FC Matrix
open WeilDeligneTheory.F (CompletionUnits od mem_completionUnits_iff_ord)
open L.Fam (FamilyFunctionalEquation.Sum)

section
open Polynomial
theorem exists_artinSchreier_root₄ {q : ℕ} (h : 1 < q) {Q : Ideal AlgebraicIntegers₃} [hQ : Q.IsPrime] {x} (m : x ∈ Q) : ∃ y ∈ Q, y ^ q = y + x := by
  have mon : (Polynomial.X ^ q - (Polynomial.X + Polynomial.C x)).Monic := monic_X_pow_sub (by rw [degree_X_add_C]; exact mod_cast h)
  generalize e : Polynomial.X ^ q - (Polynomial.X + Polynomial.C x) = f at mon
  have s : f.Splits := .of_splits_map_of_injective (FaithfulSMul.algebraMap_injective AlgebraicIntegers₃ Qb) (IsAlgClosed.splits _) fun a k =>
    ⟨⟨a, isIntegral_trans (R := ℤ) (A := AlgebraicIntegers₃) a ⟨f, mon, (eval_map ..).symm.trans (isRoot_of_mem_roots k)⟩⟩, rfl⟩
  obtain ⟨y, r, k⟩ := (hQ.multiset_prod_mem_iff_exists_mem _).1 (s.eval_eq_prod_roots_of_monic mon 0 ▸ (by simpa [← e, h.ne_zero] : f.eval 0 ∈ Q))
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 r
  exact ⟨y, by simpa using k, by simpa [← e, sub_eq_zero] using isRoot_of_mem_roots hy⟩
end

theorem le_of_frob {R G : Type} [CommRing R] [IsDomain R] [Group G] [MulSemiringAction G R] {P Q : Ideal R} [hP : P.IsPrime] [Q.IsPrime] {g : G} {q : ℕ}
    (h : 1 < q) (fr : ∀ z, g • z - z ^ q ∈ P) (st : ∀ z ∈ Q, g • z ∈ Q) (fin : ∀ z : R, ∃ n > 0, g ^ n • z = z) (as : ∀ x ∈ Q, ∃ y ∈ Q, y ^ q = y + x) : Q ≤ P := by
  intro z m
  by_contra nz
  obtain ⟨n, n0, e⟩ := fin z
  obtain ⟨x, xQ, xP, fix⟩ : ∃ x ∈ Q, x ∉ P ∧ g • x = x := by
    refine ⟨∏ k ∈ .range n, g ^ k • z, Q.prod_mem (Finset.mem_range.2 n0) (by simpa), P.primeCompl.prod_mem fun k l => ?_, mul_right_cancel₀ (b := z) (fun e => nz (by simp [e])) ?_⟩
    · clear l
      induction k with
      | zero => simpa
      | succ k ih => rw [pow_succ', mul_smul]; exact fun m => ih (hP.mem_of_pow_mem q ((P.sub_mem_iff_right m).1 (fr _)))
    · simpa only [Finset.prod_range_succ, e, pow_zero, one_smul, Finset.smul_prod', pow_succ', mul_smul] using (Finset.prod_range_succ' (g ^ · • z) n).symm
  obtain ⟨y, m, e⟩ := as x xQ
  have e' : (g • y) ^ q = g • y + x := by rw [← smul_pow', e, smul_add, fix]
  have := geom_sum₂_mul (g • y) y q
  rw [e, e', add_sub_add_right_eq_sub, mul_eq_right₀ (sub_ne_zero.2 fun k => xP (by simpa [k, e] using fr y))] at this
  refine Q.one_notMem (this ▸ sum_mem fun i _ => ?_)
  obtain rfl | l := i.eq_zero_or_pos
  exacts [Q.mul_mem_left _ (Q.pow_mem_of_mem m _ (by omega)), Q.mul_mem_right _ (Q.pow_mem_of_mem (st _ m) _ l)]

section
variable {G : Subgroup GQ} {v w : QPlace} {φ ψ : GQ}

theorem frob_act (h : Z.IsFrob G v φ) (z : AlgebraicIntegers₃) : φ⁻¹ • z - z ^ v.char ^ resDeg G v ∈ v.ideal := by
  obtain ⟨-, f, hf, m⟩ := h
  have (n : ℕ) : f⁻¹ ^ n • z - z ^ v.char ^ n ∈ v.ideal := by
    induction n with
    | zero => simp
    | succ n ih => rw [← Ideal.Quotient.eq] at ih ⊢; rw [pow_succ', mul_smul, Ideal.Quotient.eq.2 (hf _), map_pow, ih, ← map_pow, ← pow_mul, pow_succ]
  simpa [smul_smul] using v.ideal.add_mem (inv_mem m (f⁻¹ ^ resDeg G v • z)) (this (resDeg G v))

theorem frob_div (h : Z.IsFrob G v φ) (k : Z.IsFrob G v ψ) : φ⁻¹ * ψ ∈ v.I ⊓ G :=
  ⟨fun z => by simpa [mul_smul] using sub_mem (frob_act h (ψ • z)) (frob_act k (ψ • z)), G.mul_mem (inv_mem h.1) k.1⟩

open Pointwise in
theorem eq_of_frob (o : IsOpen (G : Set GQ)) (h : Z.IsFrob G v φ) (e : φ • w = w) : w = v := by
  have : G.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ (Subgroup.quotient_finite_of_isOpen _ o)
  have f0 : resDeg G v ≠ 0 := mt (Subgroup.relIndex_eq_zero_of_le_left le_sup_left) (by rw [Subgroup.inf_relIndex_left]; exact Subgroup.FiniteIndex.index_ne_zero)
  have lt := Nat.one_lt_pow f0 v.char_prime.one_lt
  have := v.isMaximal; have := w.isMaximal
  refine QPlace.ext (w.isMaximal.eq_of_le v.isMaximal.ne_top (le_of_frob lt (frob_act h) (fun z m => ?_) (fun z => ?_) fun _ => exists_artinSchreier_root₄ lt))
  · rw [eq_inv_smul_iff.2 e]; exact Ideal.smul_mem_pointwise_smul _ _ _ m
  · exact (Weil.exists_pow_mem ⟨MulAction.stabilizer GQ z.1, stabilizer_isOpen_of_isIntegral _⟩).imp fun n h => ⟨h.1, Subtype.ext (h.2 _)⟩

theorem exists_aut {Ω : Type} [Field Ω] (i j : Qb →+* Ω) : ∃ σ : GQ, ∀ x, j (σ x) = i x := by
  have := charZero_of_injective_ringHom j.injective
  let _ := j.toAlgebra
  exact ⟨i.toRatAlgHom.restrictNormal' Qb, i.toRatAlgHom.restrictNormal_commutes Qb⟩

theorem exists_conj {k : IntermediateField ℚ Qb} [NumberField k] {w} (W : Z.Weil k v w) {i} (o : RegularReciprocity.St.Over w i) (h : ∀ u (g : GQ), RegularReciprocity.St.IsWeilGroupImage i u g → g ∈ v.D) :
    ∃ σ : GQ, σ ∈ v.D ⊓ k.fixingSubgroup ∧ ∀ u, RegularReciprocity.St.IsWeilGroupImage i u (σ⁻¹ * (W.θ u * σ) : GQ) := by
  obtain ⟨σ, e⟩ := exists_aut i W.i
  have im (u) : RegularReciprocity.St.IsWeilGroupImage i u (σ⁻¹ * (W.θ u * σ) : GQ) := fun x =>
    (e _).symm.trans ((congrArg W.i (σ.apply_symm_apply _)).trans ((W.img u _).trans (congrArg _ (e x))))
  obtain ⟨Φ, f⟩ := exists_frob (lf w)
  refine ⟨σ, ⟨eq_of_frob (w := σ • v) k.fixingSubgroup_isOpen (W.frob Φ f) ?_, fun x => W.i.injective ((e x).trans ((o x).trans (W.isOver x).symm))⟩, im⟩
  have : (σ⁻¹ * (W.θ Φ * σ)) • v = v := h _ _ (im Φ)
  rwa [mul_smul, inv_smul_eq_iff, mul_smul] at this
end

theorem det_diag {x : LF} {n} {V : WD x n} (nil : V.N = 0) (X : GL (Fin n) ℂ) {c : x.W → Fin n → ℂ} (h : ∀ u, V.ρ u * X.1 = X.1 * diagonal (c u))
    {s : Finset (Fin n)} (hs : ∀ i, i ∈ s ↔ ∀ u, deg u = 0 → c u i = 1) (Φ) (t : ℂ) : LinearMap.det (1 - t • frob V Φ) = ∏ i ∈ s, (1 - t * c Φ i) := by
  obtain ⟨E, hE⟩ : ∃ E : (Fin n → ℂ) ≃ₗ[ℂ] Fin n → ℂ, ∀ u y i, E (V.ρ u *ᵥ y) i = c u i * E y i := ⟨toLin'OfInv X.mul_inv X.inv_mul, fun u y i => by
    show (X⁻¹.1 *ᵥ _) i = _ * (X⁻¹.1 *ᵥ y) i
    rw [mulVec_mulVec, X.eq_mul_inv_iff_mul_eq.2 (h u), mul_assoc, X.inv_mul_cancel_left, ← mulVec_mulVec, mulVec_diagonal]⟩
  have mem (y) : y ∈ V.inertiaInvariantsKerMonodromy ↔ ∀ i ∉ s, E y i = 0 := by
    rw [mem_inertiaInvariants_ker_monodromy₂, nil, zero_mulVec, and_iff_left rfl]
    refine ⟨fun h i => not_imp_comm.1 fun n => (hs i).2 fun u d => (mul_eq_right₀ n).1 (by rw [← hE, h u d]), fun h u d => E.injective (funext fun i => ?_)⟩
    by_cases m : i ∈ s
    · rw [hE, (hs i).1 m u d, one_mul]
    · rw [hE, h i m, mul_zero]
  obtain ⟨e, he⟩ : ∃ e : V.inertiaInvariantsKerMonodromy ≃ₗ[ℂ] s → ℂ, ∀ y i, e y i = E y i := by
    refine ⟨.ofBijective (LinearMap.funLeft ℂ ℂ Subtype.val ∘ₗ E.toLinearMap ∘ₗ V.inertiaInvariantsKerMonodromy.subtype) ⟨(injective_iff_map_eq_zero _).2 fun y h => ?_, fun f => ?_⟩, fun _ _ => rfl⟩
    · exact Subtype.ext (E.map_eq_zero_iff.1 (funext fun i => (em (i ∈ s)).elim (fun m => congrFun h ⟨i, m⟩) ((mem _).1 y.2 i)))
    · exact ⟨⟨E.symm fun i => if m : i ∈ s then f ⟨i, m⟩ else 0, by simp +contextual [mem]⟩, by ext; simp⟩
  rw [← LinearMap.det_conj _ e, ← s.prod_coe_sort, ← det_diagonal, ← LinearMap.det_toLin']
  exact congrArg _ (LinearMap.ext (e.surjective.forall.2 fun y => funext fun i => by simp [he, frob_val, hE, mulVec_diagonal]; ring))

variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}
section
variable {x : WeilDeligneTheory.Pt} {n : ℕ} {V U : WD (lf x.v) n} {t : ℂ} {μ : Fin n → x.Kˣ →* ℂˣ} {Φ : (lf x.v).W}

theorem cond_iff (A : IsArt a) {χ : x.Kˣ →* ℂˣ} (c : Continuous χ) : WeilDeligneTheory.cond x χ = 0 ↔ ∀ u, deg u = 0 → (χ (a (lf x.v) u) : ℂ) = 1 :=
  (ClassFieldsTheory.H.cond_zero c).trans ((A (lf x.v)).1.forall.trans (forall_congr' fun u => by rw [mem_completionUnits_iff_ord, ord_artin_eq_neg_deg A, neg_eq_zero, Units.val_eq_one]))

theorem sat_eq (A : IsArt a) {χ : x.Kˣ →* ℂˣ} (c : Continuous χ) (d : deg Φ = -1) : sat x χ = if WeilDeligneTheory.cond x χ = 0 then (χ (a (lf x.v) Φ) : ℂ) else 0 :=
  ite_congr rfl (fun h => by rw [ClassFieldsTheory.H.unr_eq ((ClassFieldsTheory.H.cond_zero c).1 h) (LocalCoefficients.Loc.od_uniformizer x) (a (lf x.v) Φ), ord_artin_eq_neg_deg A, d, neg_neg, zpow_one]) fun _ => rfl

theorem exists_diag {k : Type} [Field k] (L : IsLocalLanglandsData a ε r) (nil : V.N = 0) (ι : ℂ →+* k) {c : (lf x.v).W → Fin n → k}
    (H : ∀ u, (nrm t u • V.ρ u).map ι = diagonal (c u)) : ∃ μ, FamilyFunctionalEquation.Sum a V t μ ∧ ∀ i u, ι (μ i (a (lf x.v) u)) = c u i := by
  have d (u) : (V.ρ u).IsDiag := fun i j n => (mul_eq_zero_iff_left (nrm_ne t u)).1 ((map_eq_zero ι).1 ((congrFun₂ (H u) i j).trans (if_neg n)))
  have key (i) : ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ ∀ u, V.ρ u i i = χ (a (lf x.v) u) := by
    obtain ⟨ρ, o, e⟩ := ArtinSoluble.L.Fam.FamilyFunctionalEquation.exists_entry V.ρ V.smooth d i
    simpa only [e] using ArtinSoluble.L.Fam.FamilyFunctionalEquation.exists_char L ρ o
  choose χ c e using key
  refine ⟨_, ArtinSoluble.L.Fam.FamilyFunctionalEquation.sum_of_diagonal_characters L.1 nil c fun u => (d u).diagonal_diag.symm.trans (congrArg diagonal (funext fun i => e i u)), fun i u => ?_⟩
  rw [MonoidHom.mul_apply, Units.val_mul, ArtinSoluble.L.Fam.FamilyFunctionalEquation.om_artin_eq_nrm L.1, ← e]
  exact (congrFun₂ (H u) i i).trans (if_pos rfl)

variable (h : FamilyFunctionalEquation.Sum a V t μ)
include h

theorem sum_det (A : IsArt a) (d : deg Φ = -1) (y : ℂ) : LinearMap.det (1 - (y * ((lf x.v).q : ℂ) ^ (-t)) • frob V Φ) = ∏ i, (1 - sat x (μ i) * y) := by
  obtain ⟨X, e⟩ := h.diag
  refine (det_diag h.nil X (c := fun u => (nrm t u)⁻¹ • fun i => (μ i (a (lf x.v) u) : ℂ)) (s := {i | WeilDeligneTheory.cond x (μ i) = 0})
    (fun u => by rw [diagonal_smul, mul_smul_comm, ← e, inv_smul_smul₀ (nrm_ne _ _)]) (fun i => ?_) _ _).trans ((Finset.prod_filter ..).trans (Finset.prod_congr rfl fun i _ => ?_))
  · rw [Finset.mem_filter_univ, cond_iff A (h.cont i)]
    exact forall₂_congr fun u d => by rw [nrm, d, Int.cast_zero, zero_mul, Complex.cpow_zero, inv_one, one_smul]
  rw [sat_eq A (h.cont i) d, Pi.smul_apply, smul_eq_mul, show ((lf x.v).q : ℂ) ^ (-t) = nrm t Φ by simp [nrm, d], mul_assoc, mul_inv_cancel_left₀ (nrm_ne _ _)]
  split_ifs <;> ring

theorem sum_dual (d : V.IsDual U) : FamilyFunctionalEquation.Sum a U (-t) fun i => (μ i)⁻¹ := by
  obtain ⟨B, p, q⟩ := d
  obtain ⟨X, e⟩ := h.diag
  obtain ⟨Y, hY⟩ := ((isUnit_transpose _).2 X.isUnit).mul B.isUnit
  refine ⟨fun i => (h.cont i).inv, by simpa [h.nil] using p, Y⁻¹, fun u => ?_⟩
  have key {V U : Mat n} {c : ℂ} (c0 : c ≠ 0) (m : Fin n → ℂˣ) (q : Vᵀ * B.1 * U = B.1) (e : c • (V * X.1) = X.1 * diagonal fun i => (m i).1) :
      c⁻¹ • (U * Y⁻¹.1) = Y⁻¹.1 * diagonal fun i => (m i)⁻¹.1 := by
    have := congrArg (fun M : Mat n => (diagonal fun i => (m i)⁻¹.1) * (Mᵀ * (B.1 * U))) e
    simp only [transpose_smul, transpose_mul, diagonal_transpose, smul_mul_assoc, mul_assoc] at this q
    rw [q, ← mul_assoc X.1ᵀ, ← hY, ← mul_assoc, diagonal_mul_diagonal] at this
    simp only [Units.inv_mul, diagonal_one, one_mul] at this
    rw [Y.eq_inv_mul_iff_mul_eq, mul_smul_comm, ← mul_assoc, ← this, mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ c0, Y.mul_inv_cancel_right]
  rw [nrm, mul_neg, Complex.cpow_neg]
  exact key (nrm_ne t u) _ (q u) (e u)

theorem sum_gam (L : IsLocalLanglandsData a ε r) (n0 : 0 < n) (d : V.IsDual U) (f : deg Φ = -1) (s : ℂ) :
    V.eps ε Φ (WeilDeligneTheory.psi x) (s + t) * V.WeilDeligneLFactorInv Φ (s + t) / U.WeilDeligneLFactorInv Φ (1 - (s + t)) = ∏ i, gam x (μ i) s := by
  have l {V : WD (lf x.v) n} {t μ} (h : FamilyFunctionalEquation.Sum a V t μ) (s) : V.WeilDeligneLFactorInv Φ (s + t) = ∏ i, (1 - sat x (μ i) * (x.q : ℂ) ^ (-s)) := by
    rw [linv_eq_det_one_sub_frobenius, neg_add, Complex.cpow_add _ _ (q_ne _), sum_det h L.1 f, localField_q_eq]
  rw [l h, show 1 - (s + t) = 1 - s + -t by ring, l (sum_dual h d), (h.tw (U := V) 1 (c := fun _ => 1) (by simp) (by simp) (WeilDeligneTheory.E.continuous_normQuasicharacter s) (s := s + t) fun u => by
    rw [ArtinSoluble.L.Fam.FamilyFunctionalEquation.om_artin_eq_nrm L.1, mul_one, nrm, mul_add, Complex.cpow_add _ _ (q_ne _)]; rfl).eps L n0 f, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [gam, C.Zeta.FunctionalEquation₂.epsilonFactor_eq_tate, mul_comm (μ i)]; rfl
end

variable {π : Form} {w : RamanujanSelberg.Pl π.K} {V : WD (lf w) π.f.n} (L : IsLocalLanglandsData a ε r)
include L

theorem euler_sum {μ} (p : π.IsPar w V) (h : FamilyFunctionalEquation.Sum (x := WeilDeligneTheory.ptV π.K w) a V π.x μ) : π.euler w = ∏ i, (1 - .C (sat _ (μ i)) * .X) := Polynomial.funext fun y => by
  obtain ⟨Φ, f⟩ := exists_frob (lf w)
  exact ((p.eval_euler f y).trans (sum_det h L.1 f y)).trans (by simp [Polynomial.eval_prod])

theorem gamma_sum {μ} (p : π.IsPar w V) (h : FamilyFunctionalEquation.Sum (x := WeilDeligneTheory.ptV π.K w) a V π.x μ) (s) : π.gamma w s = ∏ i, gam _ (μ i) s := by
  have ep {p : (ℂ → ℂ) → Prop} {c} (e : ∃ γ, p γ) (u : ∀ γ, p γ → γ s = c) : Classical.epsilon p s = c := u _ (Classical.epsilon_spec e)
  refine ep ?_ ?_
  · obtain ⟨U, d⟩ := (Fin1.parameterFacts_holds dic).dual _ _ V
    obtain ⟨Φ, f⟩ := exists_frob (lf w)
    exact ⟨_, a, ε, r, V, U, Φ, _, L, p, d, f, (isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).2 rfl, fun _ => rfl⟩
  · rintro γ ⟨b, ε, r, V, U, Φ, ψ, M, hV, d, f, std, e⟩
    obtain rfl := (isStdPsi_iff (x := WeilDeligneTheory.ptV π.K w)).1 std
    obtain rfl := llc.2.2.2.1 _ _ L.1 M.1
    exact (e s).trans (sum_gam (h.iso (p.unique hV)) M π.f.pos d f s)

set_option maxHeartbeats 800000 in
theorem exists_chars {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {v} (W : Z.Weil π.K v (π.pl v)) {n : Type} [Fintype n] {γ : n → _} (h : π.IsSumAt ι v γ) :
    ∃ μ : n → (WeilDeligneTheory.ptV π.K (π.pl v)).Kˣ →* ℂˣ, (∀ i, Continuous (μ i)) ∧ (∀ i u, ι (μ i (a (lf (π.pl v)) u)) = γ i (W.θ u)) ∧
      π.euler (π.pl v) = ∏ i, (1 - .C (sat _ (μ i)) * .X) ∧ ∀ s, π.gamma (π.pl v) s = ∏ i, gam _ (μ i) s := by
  obtain ⟨ch, V, i, e, par, o, nil, H⟩ := h
  obtain ⟨σ, m, im⟩ := exists_conj W o fun u g h => (H u g h).1
  replace H (u) := (H u _ (im u)).2
  have cj (j u) : γ j (σ⁻¹ * (W.θ u * σ)) = γ j (W.θ u) := by
    have k := mul_mem (W.mem u) m
    rw [(ch j).mul _ (inv_mem m) _ k, mul_comm, ← (ch j).mul _ k _ (inv_mem m), mul_inv_cancel_right]
  obtain ⟨μ, S, hμ⟩ := exists_diag (x := WeilDeligneTheory.ptV π.K (π.pl v)) L nil ι H
  exact ⟨fun j => μ (e.symm j), fun _ => S.cont _, fun j u => (hμ _ u).trans ((cj ..).trans (by rw [e.apply_symm_apply])),
    (euler_sum L par S).trans (e.symm.prod_comp _).symm, fun s => (gamma_sum L par S s).trans (e.symm.prod_comp _).symm⟩

end ArtinSoluble.X.D10.Tm
