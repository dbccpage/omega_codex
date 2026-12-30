import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.Whittaker

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.LocalZetaIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrenceExistence GeneralLinearForms.Proofs₂.WhittakerZetaIntegral₂ GeneralLinearForms.Proofs₂.RecurrenceTranslateAction

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem ev_add (Bs : AdeleComponentProperties k) (v : Pl k) (x y : v.adicCompletion k) : ev v (x + y) = ev v x + ev v y := by
  refine Bs.ext _ _ (by rw [map_add, (Bs.ev v _).1, (Bs.ev v _).1, (Bs.ev v _).1, add_zero]) fun w => ?_
  by_cases h : w = v
  · subst h; rw [map_add, (Bs.ev w _).2.1, (Bs.ev w _).2.1, (Bs.ev w _).2.1]
  · rw [map_add, (Bs.ev v _).2.2 w h, (Bs.ev v _).2.2 w h, (Bs.ev v _).2.2 w h, add_zero]
theorem ev_zero (Bs : AdeleComponentProperties k) (v : Pl k) : ev v (0 : v.adicCompletion k) = 0 := by
  have := ev_add Bs v 0 0
  rw [add_zero] at this
  exact left_eq_add.1 this
theorem ev_sum (Bs : AdeleComponentProperties k) (v : Pl k) {ι : Type} (s : Finset ι) (f : ι → v.adicCompletion k) : ev v (∑ i ∈ s, f i) = ∑ i ∈ s, ev v (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ev_zero Bs v
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ev_add Bs, ih]

theorem localEmbedding_entry₂ (v : Pl k) (u : GL (Fin n) (v.adicCompletion k)) (a b : Fin n) : (finitePlaceEmbedding v u : G k n).val a b = (1 : Matrix (Fin n) (Fin n) (Ad k)) a b + ev v ((u.val - 1) a b) := rfl

theorem unipotent_localEmbedding₂ (Bs : AdeleComponentProperties k) (v : Pl k) {u : GL (Fin n) (v.adicCompletion k)} (hu : Uni u) : Uni (finitePlaceEmbedding v u : G k n) ∧ sup 0 (finitePlaceEmbedding v u : G k n) = ev v (sup 0 u) := by
  refine ⟨fun a b hab => ?_, ?_⟩
  · rw [localEmbedding_entry₂, Matrix.sub_apply, hu a b hab, Matrix.one_apply, Matrix.one_apply, sub_self, ev_zero Bs, add_zero]
  · unfold sup
    rw [ev_sum Bs]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ev_sum Bs]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · have : a ≠ b := fun e => by rw [e] at h; omega
      rw [localEmbedding_entry₂, Matrix.sub_apply, Matrix.one_apply_ne this, Matrix.one_apply_ne this, zero_add, sub_zero]
    · exact (ev_zero Bs v).symm

theorem comm_v (C : AdelicGLComponentProperties k n) {v : Pl k} {y : G k n} (hy : gv v y = 1) (x : GL (Fin n) (v.adicCompletion k)) : y * finitePlaceEmbedding v x = finitePlaceEmbedding v x * y := by
  refine C.ext _ _ (by rw [map_mul, map_mul, (C.jF v x).1, one_mul, mul_one]) fun w => ?_
  rw [map_mul, map_mul]
  by_cases h : w = v
  · subst h; rw [hy, one_mul, mul_one]
  · rw [(C.jF v x).2.2 w h, one_mul, mul_one]

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → LocalZetaFunction.LevelIffLocalLevel → ZetaIntegralRightTranslate → LocalZetaIntegralRaySeries → WhittakerZetaIntegralRaySeries := by
  intro hb hc _ _ _ _ _ hmat co1 co2 levj zsh zaL k _ _ _ _ v μ _ f φ ϖ g₀ hϖ hCl Ψ hΨ
  have Bs := hb k
  have C := hc k f.n
  have A := co1 k f.n 1
  obtain ⟨hcf, -, M₀, hM₀, hL₀⟩ := id hCl
  have t0 : pv v M₀.val ≠ 0 := (M₀.isUnit.map (pv v)).ne_zero
  have Ljφ : HasLevelAlong v (finitePlaceEmbedding v) (pv v M₀.val) φ := (levj k v f.n M₀ φ).1 fun y g hy => hL₀ y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨φb, rfl⟩ := exists_boundedContinuous_of_class hCl
  obtain ⟨Lc, -, hLc⟩ := A.clm 0
  obtain ⟨h, hh⟩ : ∃ h, h = gv v g₀ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = g₀ * (finitePlaceEmbedding v h)⁻¹ := ⟨_, rfl⟩
  have yv : gv v y = 1 := by rw [hy, map_mul, map_inv, (C.jF v h).2.1, hh, mul_inv_cancel]
  have ge : g₀ = y * finitePlaceEmbedding v h := by rw [hy, inv_mul_cancel_right]
  have d0 : Valued.v h.val.det ≠ 0 := (Valuation.ne_zero_iff _).2 ((Matrix.isUnit_iff_isUnit_det _).1 h.isUnit).ne_zero
  obtain ⟨e, he⟩ : ∃ e : ℤ, Valued.v h.val.det = WithZero.exp (-e) := ⟨-WithZero.log (Valued.v h.val.det), by rw [neg_neg, WithZero.exp_log d0]⟩
  obtain ⟨hΨ', hsh⟩ := zsh k v μ f.n (G k f.n) (finitePlaceEmbedding v) (co 1 0 ⇑φb) h e he Ψ hΨ
  obtain ⟨N, m, ν, N', m', ν', σ, hfix, hR⟩ := zaL k v μ f.n ϖ (pv v M₀.val) f.pos hϖ t0 _ hΨ'
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : GL (Fin f.n) (v.adicCompletion k) → ℂ, Λ = fun x => co 1 0 ⇑φb (y * finitePlaceEmbedding v x) := ⟨_, rfl⟩
  have LjW : HasLevelAlong v (finitePlaceEmbedding v) (pv v M₀.val) (co 1 0 ⇑φb) := fun κ hκ x => by
    rw [← A.rt]
    congr 1
    funext y
    exact Ljφ κ hκ y
  have WTΛ : IsBoundedWhittakerType v Λ := by
    refine ⟨fun u g hu => ?_, ‖Lc φb‖, fun g => by rw [hΛ, ← hLc]; exact (Lc φb).norm_coe_le_norm _⟩
    obtain ⟨u1, u2⟩ := unipotent_localEmbedding₂ Bs v hu
    rw [hΛ]
    show co 1 0 ⇑φb (y * finitePlaceEmbedding v (u * g)) = _ * co 1 0 ⇑φb (y * finitePlaceEmbedding v g)
    rw [map_mul, ← mul_assoc, comm_v C yv, mul_assoc, ((co2 k f.n 1 φb (cl_inv hCl) 0).2.1 _ _ (((hmat (Ad k) f.n).z0 _).2.2.1.1 u1)), u2, map_one, one_mul]
  have LjΛ : HasLevelAlong v (MonoidHom.id _) (pv v M₀.val) Λ := fun κ hκ g => by
    rw [hΛ]
    show co 1 0 ⇑φb (y * finitePlaceEmbedding v (g * κ)) = co 1 0 ⇑φb (y * finitePlaceEmbedding v g)
    rw [map_mul, ← mul_assoc]
    exact LjW κ hκ _
  have Zeq : ∀ s, LocalGodementJacquetZeta μ (finitePlaceEmbedding v) (lt h⁻¹ Ψ) (co 1 0 ⇑φb) s y = LocalGodementJacquetZeta μ (MonoidHom.id _) (lt h⁻¹ Ψ) Λ s 1 := fun s => by
    unfold LocalGodementJacquetZeta
    rw [hΛ]
    simp
  obtain ⟨K, hK⟩ : ∃ K : ℂ, K = (√(q v) : ℂ) ^ (e * ((f.n : ℤ) - 1)) := ⟨_, rfl⟩
  have sqe : ∀ i (j : ℕ), RecurrencesAndSeparation.sq v 1 ϖ (act ((K • ν i).mapDomain (finitePlaceEmbedding v)) ⇑φb) y j = K * ((√(q v) : ℂ) ^ (j * (f.n - 1)) * act (ν i) Λ (blockScalarDiagonal 1 (ϖ ^ j))) := fun i j => by
    unfold RecurrencesAndSeparation.sq
    rw [co_act A, act_mapDomain_hom_apply, hΛ, Finsupp.sum_smul_index' (by intro; simp)]
    unfold act
    rw [Finsupp.mul_sum, Finsupp.mul_sum, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun x _ => ?_
    beta_reduce
    rw [map_mul (finitePlaceEmbedding v), ← mul_assoc y]
    simp only [smul_eq_mul]
    ring
  refine ⟨y, N, fun i => -e + m i, fun i => act ((K • ν i).mapDomain (finitePlaceEmbedding v)) ⇑φb, N', fun i => -e + m' i, fun i => K * act (ν' i) Λ 1, σ, yv, fun i => ⟨?_, fun u hu g => ?_⟩, fun s hs => ?_⟩
  · refine act_mem_spn (fun z hz => ?_) (Submodule.subset_span ⟨1, ⟨map_one _, fun _ _ => map_one _⟩, by funext g; simp⟩)
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
    exact on_jFin C v x
  · have L1 : HasLevelAlong v (MonoidHom.id _) (pv v M₀.val) fun x => φb (g * finitePlaceEmbedding v x) := fun κ hκ x => by
      show φb (g * finitePlaceEmbedding v (x * κ)) = φb (g * finitePlaceEmbedding v x)
      rw [map_mul (finitePlaceEmbedding v), ← mul_assoc]
      exact Ljφ κ hκ _
    have := hfix i _ L1 u hu 1
    beta_reduce
    rw [act_mapDomain_hom_apply, act_mapDomain_hom_apply, Finsupp.sum_smul_index' (by intro; simp), Finsupp.sum_smul_index' (by intro; simp)]
    unfold act at this
    simp only [one_mul, map_mul, ← mul_assoc] at this
    simp only [smul_eq_mul, mul_assoc K]
    rw [← Finsupp.mul_sum, ← Finsupp.mul_sum, this]
  · have hR' := hR Λ WTΛ LjΛ s hs
    beta_reduce at hR' ⊢
    rw [ge, hsh, Zeq, hR', ← hK, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sqe]
      rw [zpow_add₀ (normCpow_place_ne_zero v s)]
      have : ∀ j : ℕ, qs v s ^ j * (K * ((√(q v) : ℂ) ^ (j * (f.n - 1)) * act (ν i) Λ (blockScalarDiagonal 1 (ϖ ^ j)))) = K * (qs v s ^ j * ((√(q v) : ℂ) ^ (j * (f.n - 1)) * act (ν i) Λ (blockScalarDiagonal 1 (ϖ ^ j)))) := fun j => by ring
      simp only [this, tsum_mul_left]
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [zpow_add₀ (normCpow_place_ne_zero v s)]
      ring

end GeneralLinearForms.Proofs₂.LocalZetaIntegral
