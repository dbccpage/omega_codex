import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.FaceCochains
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "𝔸" => MvPolynomial ι ℂ_[p]

theorem exists_cocycle (Δ : 𝔸) {R : TorusLaurentSeries p (Option ι)} (hR : R ∈ sup p none (.Ici 0)) (h : ∀ j m f, rd m f (nab Δ j R) = 0) :
    ∃ κ : AlexanderSpanierDeRhamCochain p 𝔸, deRhamComplex.Cocycle .univ (Fintype.card ι) κ ∧ ∀ y : Pt p 𝔸, (∀ i, 1 < y (.X i) → κ ∈ deRhamComplex.null y) ∧ (y Δ ≠ 1 → κ ∈ deRhamComplex.null y) ∧
      ∀ (k : ℤ) (F : CylinderFunction ℂ_[p] 𝔸), (y Δ = 1 → y.IsAnalyticNear F ∧ ∀ᶠ u in y.near, F u = pc Δ u ^ k) →
        AlexanderSpanierDeRhamCochain.fn F * κ - AlexanderSpanierDeRhamCochain.D (ins Δ) * side₁ Δ (shift (Pi.single none k) R) ∈ AlexanderSpanierDeRhamCochain.bdd y 0 := by
  obtain ⟨M, _, _, ⟨K⟩⟩ := exists_koszul Δ hR h
  obtain ⟨e, he⟩ : ∃ e : M →ₗ[ℂ_[p]] AlexanderSpanierDeRhamCochain p 𝔸, ∀ x, e x = AlexanderSpanierDeRhamCochain.form (K.e x) := ⟨AlexanderSpanierDeRhamCochain.form.toLinearMap ∘ₗ K.e, fun _ => rfl⟩
  refine ⟨AlexanderSpanierDeRhamCochain.D (ins Δ) * Θ K.d K.π 1 e K.x, ⟨?_, fun y _ => ideal_reg.differential_faceCochain_mul_mem Δ fun hy => ?_, fun y _ => ?_⟩,
    fun y => ⟨fun i h => AlexanderSpanierDeRhamCochain.mul_null _ (Θ_out h), fun h => ideal_null.differential_faceCochain_mul_mem Δ (absurd · h), fun k F hF => ?_⟩⟩
  · simpa only [zero_add, add_sub_cancel] using
      AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_D (faceCochain_mem_deg_zero Δ)) (Θ_deg (σ := 1) (e := e) K.step K.mem fun T x h => he x ▸ AlexanderSpanierDeRhamCochain.deg_form (K.deg T x h))
  · exact Θ_mem K.step K.mem ideal_reg fun le T hT x h => he x ▸ Calc.loc_form (K.loc y hy.le le T hT x h).1
  · refine mem_of_eq (neg_mem (ideal_null.differential_faceCochain_mul_mem Δ fun hy => ?_)) (D_D_ins_mul _ _)
    have := D_Θ (e := e) K.step K.mem (ideal_null (y := y)) K.dd K.πd fun le T hT x h => by
      rw [he, he, AlexanderSpanierDeRhamCochain.D_form, ← map_sub]; exact Calc.loc_form (K.loc y hy.le le T hT x h).2
    rwa [K.kill (Θ K.d K.π 1 e) fun i _ => faces_kill (K.πd i) (K.ππ i) (by simp), smul_zero, sub_zero] at this
  rw [(AlexanderSpanierDeRhamCochain.fn_comm _ _).left_comm, ← mul_sub]
  refine ideal_bdd.differential_faceCochain_mul_mem Δ fun hy => ?_
  obtain ⟨f, hf⟩ : ∃ f : M →ₗ[ℂ_[p]] TorusLaurentSeries p (Option ι) × TorusLaurentSeries p (Option ι), ∀ x, f x = (shift (Pi.single none k) (K.lo x), shift (Pi.single none k) (K.hi x)) :=
    ⟨(shift _ ∘ₗ K.lo).prod (shift _ ∘ₗ K.hi), fun _ => rfl⟩
  rw [side₁, LinearMap.comp_apply, LinearMap.inl_apply, show (shift (Pi.single none k) R, 0) = f K.x by simp [hf, K.lo_x], Θ, Θ,
    faces_sub _ f (fun x => ?_) (fun i x => ?_) (AlexanderSpanierDeRhamCochain.fn_comm F)]
  · refine Θ_mem K.step K.mem ideal_bdd fun le T hT x h => ?_
    have all (n) : n ∈ retainedExponents (y Δ) := by norm_num [mem_retainedExponents, hy]
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, he, e₀_apply, hf, AlexanderSpanierDeRhamCochain.fn, AlgHom.comp_apply,
      AlgHom.comp_apply, ← map_mul, ← map_sub]
    refine Calc.loc_form (AddSubgroup.mem_inf.2 ⟨sub_mem ?_ (Calc.fn_mem_analyticForms_iff.2 (OnFace.isAnalytic_evalSeries_of_onFace
      (fun i => ⟨le i, fun l => sup_shift (K.hi_mem T x h i (hT i l)) (by simp)⟩) fun _ h => absurd (all _) h)), fun s s0 _ => ?_⟩)
    · exact Calc.mem_analyticForms_iff.2 (Form.over_mul (fun _ a _ b => Pt.IsAnalyticNear.mul a b) (Calc.mem_analyticForms_iff.1 (Calc.fn_mem_analyticForms_iff.2 (hF hy).1))
        (Calc.mem_analyticForms_iff.1 (K.loc y hy.le le T hT x h).1))
    filter_upwards [(hF hy).2, eventually_evalSeries_shift Δ (y := y) (c := K.hi x) none (k := k) (.inl (ne_zero_of_eq_one hy)) fun _ h => absurd ⟨all _, all _⟩ h] with u a b
    simp [K.body, a, b, s0.le]
  · simp only [hf, K.lo_d, d₀_apply, map_zero, nab, LinearMap.sub_apply, map_sub, shift_act]
    ext a <;> simp [sub_right_comm a]
  · ext <;> simp [hf, K.lo_π]

def HasRes (Δ : 𝔸) (κ : AlexanderSpanierDeRhamCochain p 𝔸) (m : ℕ) (L : 𝔸 →ₗ[ℂ_[p]] ℂ_[p]) : Prop := ∃ (F : CylinderFunction ℂ_[p] 𝔸) (S : Finset (ι →₀ ℕ)),
  (∀ e ∉ S, L (MvPolynomial.monomial e 1) = 0) ∧ (∀ y, κ ∉ deRhamComplex.null y → y.IsAnalyticNear F ∧ ∀ᶠ u in y.near, F u * Δ.eval (u ∘ .X) ^ m = 1) ∧
  Bounds (AlexanderSpanierDeRhamCochain.fn F * κ - ∑ e ∈ S, L (MvPolynomial.monomial e 1) • AlexanderSpanierDeRhamCochain.symbol (fun _ => 1) fun i => .X i ^ (e i + 1))

theorem IsResidue.exists_class {Δ : 𝔸} {res} (h : IsResidue Δ res) : ∃ δ κ, IsClass Δ δ κ ∧ ∀ m, HasRes Δ κ m (res m) := by
  obtain ⟨t, t0, R, hR, h1, h2⟩ := h.exists_series
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ_[p], (-1) ^ Fintype.card ι * σ = -1 := ⟨_, mul_div_cancel₀ _ (by simp)⟩
  obtain ⟨κ, co, hκ⟩ := exists_cocycle (t⁻¹ • Δ) (Submodule.smul_mem _ σ hR) (by simp [h2])
  refine ⟨‖t‖, κ, ⟨by simpa, co, fun y => (hκ y).1, fun y l => (hκ y).2.1 ?_⟩, fun m => ?_⟩
  · rw [Pt.smul, norm_inv]; exact ((inv_mul_lt_one₀ (by simpa)).2 l).ne
  obtain ⟨S, hS⟩ : ∃ S : Finset (ι →₀ ℕ), ∀ e ∉ S, res m (MvPolynomial.monomial e 1) = 0 := by
    obtain ⟨d, hd⟩ := h.vanish
    exact ⟨(Finsupp.finite_of_degree_le (d * m)).toFinset, fun e l => hd m e (by simpa using l)⟩
  obtain ⟨F, hF⟩ : ∃ F : CylinderFunction ℂ_[p] 𝔸, ∀ y : Pt p 𝔸, y (t⁻¹ • Δ) = 1 → y.IsAnalyticNear F ∧ ∀ᶠ u in y.near, F u = pc (t⁻¹ • Δ) u ^ (-m : ℤ) := by
    generalize t⁻¹ • Δ = Δ
    refine ⟨evalAtDelta Δ (dirac (Pi.single none (-m))), fun y hy => ?_⟩
    have all (n) : n ∈ retainedExponents (y Δ) := by norm_num [mem_retainedExponents, hy]
    refine ⟨Pt.isAnalytic_iff_mem_germs.2 <| sumAt_mem _ (fun _ => Pt.isAnalytic_iff_mem_germs.1 (isAnalytic_pc y _)) (fun _ => tendsto_norm_polyEval y _) fun j a l => if_neg ?_, ?_⟩
    · rintro rfl; cases j
      exacts [l (all _), l (by simp [mem_retainedExponents])]
    filter_upwards [(tendsto_norm_polyEval y Δ).eventually (eventually_retainedExponents_subset _)] with u l
    rw [evalSeries_dirac, mono_eq (l (all _))]; simp [mono_one]
  refine ⟨(t ^ m)⁻¹ • F, S, hS, fun y l => ?_, ?_⟩
  · have hy := not_imp_comm.1 (hκ y).2.1 l
    refine ⟨(y.isAnalytic_const _).mul (hF y hy).1, ?_⟩
    filter_upwards [(hF y hy).2, (tendsto_norm_polyEval y _).eventually_ne (ne_zero_of_eq_one hy)] with u a b
    have : pc Δ u ≠ 0 := by simpa [t0] using b
    rw [CylinderFunction.smul_apply, a, ← polyEval_apply₂]; simp [mul_pow]; field_simp
  obtain ⟨b, dg, hb⟩ := bounds_side (t⁻¹ • Δ) (a := (t ^ m)⁻¹ • shift (Pi.single none (-m)) (σ • R))
    (r := σ • ∑ e ∈ S, res m (MvPolynomial.monomial e 1) • dirac (ix 0 e)) (fun n f => by
      have := h2 none (n - -m) f
      simp only [map_smul]
      simp only [nab, LinearMap.sub_apply, map_sub, residue_act₂, rd_shift_single] at this ⊢
      rw [sub_right_comm n, this]; simp) fun n f => by
      simp only [map_smul, rd_shift_single, neg_sub_neg, h1]
      split_ifs with l
      · rw [residue_eq_linearMap_apply f (res m) fun e => by simpa [dirac, l] using fun h => (hS e h).symm]; simp; field_simp
      · rw [residue_eq_linearMap_apply f 0 fun e => by simp [dirac, l]]; simp
  refine ⟨b, dg, fun y => ⟨(hb y).1, (hb y).2.1, mem_of_eq (add_mem (add_mem (hb y).2.2 (ideal_bdd.smul (t ^ m)⁻¹ ((hκ y).2.2 _ F (hF y))))
    (sum_mem (t := S) fun e _ => ideal_bdd.smul (res m (MvPolynomial.monomial e 1)) (torus_dirac (t⁻¹ • Δ) e y))) ?_⟩⟩
  rw [map_smul (torus _), smul_smul, hσ]
  simp only [map_smul, map_sum, smul_sub, Finset.sum_sub_distrib, mul_smul_comm, smul_mul_assoc]
  module

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
