import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceSubgroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.ZetaIntegral.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.WhittakerUnipotentConjugation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co
open GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.LocalZetaIntegral GeneralLinearForms.Proofs₂.RecurrenceExistence GeneralLinearForms.Proofs₂.RecurrenceTranslateAction

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem conj_dia_one_entry (s : (v.adicCompletion k)ˣ) (X : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (a c : Fin n) :
    ((blockScalarDiagonal 1 s : GL (Fin n) _)⁻¹.val * X * (blockScalarDiagonal 1 s : GL (Fin n) _).val) a c = (if a.val < 1 then ((s⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k) else 1) * X a c * (if c.val < 1 then (s : v.adicCompletion k) else 1) := by
  show ((Matrix.diagonal _ : Matrix (Fin n) (Fin n) (v.adicCompletion k)) * X * (Matrix.diagonal _ : Matrix (Fin n) (Fin n) (v.adicCompletion k))) a c = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem blockScalar_conj_sub_one (s : (v.adicCompletion k)ˣ) (x : GL (Fin n) (v.adicCompletion k)) :
    ((blockScalarDiagonal 1 s)⁻¹ * x * blockScalarDiagonal 1 s).val - 1 = (blockScalarDiagonal 1 s : GL (Fin n) _)⁻¹.val * (x.val - 1) * (blockScalarDiagonal 1 s : GL (Fin n) _).val := by
  rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.inv_mul]

theorem mem_integralGL_of_norm_sub_one_le (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {y : GL (Fin n) (v.adicCompletion k)} (h1 : ∀ a c, ‖(y.val - 1) a c‖ ≤ 1) (h2 : ∀ a c, ‖((y⁻¹).val - 1) a c‖ ≤ 1) : y ∈ KO v n := by
  have one : ∀ a c : Fin n, ‖(1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a c‖ ≤ 1 := fun a c => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  refine (C.ko v y).2 fun a c => ⟨?_, ?_⟩
  · have : y.val a c = (y.val - 1) a c + (1 : Matrix (Fin n) (Fin n) _) a c := by simp
    rw [this]; exact norm_add_le_of_le_adicCompletion Bs _ _ (h1 a c) (one a c)
  · have : y.inv a c = ((y⁻¹).val - 1) a c + (1 : Matrix (Fin n) (Fin n) _) a c := by simp
    rw [this]; exact norm_add_le_of_le_adicCompletion Bs _ _ (h2 a c) (one a c)

theorem conj_dia_one_mem_Kl_of_mem_Kl_mul (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ ≤ 1) {t : v.adicCompletion k} (ht : ‖t‖ ≤ 1) {x : GL (Fin n) (v.adicCompletion k)}
    (hx : x ∈ PrincipalCongruenceSubgroup₉ v n (t * ϖ.val)) : (blockScalarDiagonal 1 ϖ)⁻¹ * x * blockScalarDiagonal 1 ϖ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have p0 : 0 < ‖ϖ.val‖ := norm_pos_iff.2 ϖ.ne_zero
  have A : ∀ x : GL (Fin n) (v.adicCompletion k), x ∈ PrincipalCongruenceSubgroup₉ v n (t * ϖ.val) → ∀ a c, ‖(((blockScalarDiagonal 1 ϖ)⁻¹ * x * blockScalarDiagonal 1 ϖ).val - 1) a c‖ ≤ ‖t‖ := fun x hx a c => by
    rw [blockScalar_conj_sub_one, conj_dia_one_entry, norm_mul, norm_mul]
    have e := hx.2 a c
    rw [norm_mul] at e
    have b1 : ‖(if a.val < 1 then ((ϖ⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k) else 1)‖ ≤ ‖ϖ.val‖⁻¹ := by
      split_ifs
      · rw [Units.val_inv_eq_inv_val, norm_inv]
      · rw [norm_one]; exact (one_le_inv₀ p0).2 h1
    have b2 : ‖(if c.val < 1 then (ϖ : v.adicCompletion k) else 1)‖ ≤ 1 := by split_ifs <;> simp [h1]
    calc _ ≤ ‖ϖ.val‖⁻¹ * (‖t‖ * ‖ϖ.val‖) * 1 := by gcongr
      _ = ‖t‖ := by field_simp
  have hi : x⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n (t * ϖ.val) := (KlS Bs C v _).inv_mem hx
  refine ⟨mem_integralGL_of_norm_sub_one_le Bs C (fun a c => (A x hx a c).trans ht) (fun a c => ?_), A x hx⟩
  have : ((blockScalarDiagonal 1 ϖ)⁻¹ * x * blockScalarDiagonal 1 ϖ)⁻¹ = (blockScalarDiagonal 1 ϖ)⁻¹ * x⁻¹ * blockScalarDiagonal 1 ϖ := by group
  rw [this]; exact (A _ hi a c).trans ht

theorem inv_firstRow_eq_zero {x : GL (Fin n) (v.adicCompletion k)} (h : ∀ a c : Fin n, a.val < 1 → ¬ c.val < 1 → x.val a c = 0) : ∀ a c : Fin n, a.val < 1 → ¬ c.val < 1 → (x⁻¹).val a c = 0 := fun a c ha hc => by
  have e : ∀ j, x.val a a * (x⁻¹).val a j = (1 : Matrix (Fin n) (Fin n) _) a j := fun j => by
    rw [← x.mul_inv, Matrix.mul_apply, Finset.sum_eq_single a]
    · intro b _ hb
      rw [h a b ha (fun hb' => hb (Fin.ext (by omega))), zero_mul]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  have e1 := e a
  rw [Matrix.one_apply_eq] at e1
  have e2 := e c
  rw [Matrix.one_apply_ne (fun h' : a = c => hc (h' ▸ ha))] at e2
  exact (mul_eq_zero.1 e2).resolve_left (left_ne_zero_of_mul_eq_one e1)

theorem blockScalar_conj_mem_congruence (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {ϖ : (v.adicCompletion k)ˣ} (h1 : ‖ϖ.val‖ ≤ 1) {t : v.adicCompletion k} (ht : ‖t‖ ≤ 1) {x : GL (Fin n) (v.adicCompletion k)}
    (hx : x ∈ PrincipalCongruenceSubgroup₉ v n t) (h0 : ∀ a c : Fin n, a.val < 1 → ¬ c.val < 1 → x.val a c = 0) : (blockScalarDiagonal 1 ϖ)⁻¹ * x * blockScalarDiagonal 1 ϖ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have A : ∀ x : GL (Fin n) (v.adicCompletion k), x ∈ PrincipalCongruenceSubgroup₉ v n t → (∀ a c : Fin n, a.val < 1 → ¬ c.val < 1 → x.val a c = 0) → ∀ a c, ‖(((blockScalarDiagonal 1 ϖ)⁻¹ * x * blockScalarDiagonal 1 ϖ).val - 1) a c‖ ≤ ‖t‖ := fun x hx h0 a c => by
    rw [blockScalar_conj_sub_one, conj_dia_one_entry]
    by_cases ha : a.val < 1
    · by_cases hc : c.val < 1
      · rw [if_pos ha, if_pos hc]
        have : ((ϖ⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k) * (x.val - 1) a c * ϖ.val = (x.val - 1) a c := by
          rw [mul_right_comm, Units.inv_mul, one_mul]
        rw [this]; exact hx.2 a c
      · have : (x.val - 1) a c = 0 := by
          rw [Matrix.sub_apply, h0 a c ha hc, Matrix.one_apply_ne (fun h' : a = c => hc (h' ▸ ha)), sub_zero]
        rw [this]; simp
    · rw [if_neg ha, one_mul, norm_mul]
      have b2 : ‖(if c.val < 1 then (ϖ : v.adicCompletion k) else 1)‖ ≤ 1 := by split_ifs <;> simp [h1]
      exact (mul_le_of_le_one_right (norm_nonneg _) b2).trans (hx.2 a c)
  have hi : x⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := (KlS Bs C v _).inv_mem hx
  refine ⟨mem_integralGL_of_norm_sub_one_le Bs C (fun a c => (A x hx h0 a c).trans ht) (fun a c => ?_), A x hx h0⟩
  have : ((blockScalarDiagonal 1 ϖ)⁻¹ * x * blockScalarDiagonal 1 ϖ)⁻¹ = (blockScalarDiagonal 1 ϖ)⁻¹ * x⁻¹ * blockScalarDiagonal 1 ϖ := by group
  rw [this]; exact (A _ hi (inv_firstRow_eq_zero h0) a c).trans ht

theorem blockScalar_inv (s : (v.adicCompletion k)ˣ) : (blockScalarDiagonal 1 s : GL (Fin n) _)⁻¹ = blockScalarDiagonal 1 s⁻¹ := Units.ext rfl

theorem unipotent_blockScalar_conj_and_norm_le (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) {r : (v.adicCompletion k)ˣ} (hr : ‖r.val‖ ≤ 1) {u : GL (Fin n) (v.adicCompletion k)} (hu : Uni u) (hk : u ∈ KO v n) :
    Uni (blockScalarDiagonal 1 r * u * (blockScalarDiagonal 1 r)⁻¹) ∧ ‖sup 0 (blockScalarDiagonal 1 r * u * (blockScalarDiagonal 1 r)⁻¹)‖ ≤ 1 := by
  have e : blockScalarDiagonal 1 r * u * (blockScalarDiagonal 1 r)⁻¹ = (blockScalarDiagonal 1 r⁻¹ : GL (Fin n) _)⁻¹ * u * blockScalarDiagonal 1 r⁻¹ := by rw [blockScalar_inv, blockScalar_inv, inv_inv]
  have en : ∀ a c, (blockScalarDiagonal 1 r * u * (blockScalarDiagonal 1 r)⁻¹).val a c = (if a.val < 1 then (r : v.adicCompletion k) else 1) * u.val a c * (if c.val < 1 then ((r⁻¹ : (v.adicCompletion k)ˣ) : v.adicCompletion k) else 1) := fun a c => by
    rw [e, Units.val_mul, Units.val_mul, conj_dia_one_entry, inv_inv]
  refine ⟨fun a c hac => ?_, ?_⟩
  · rw [en, hu a c hac]
    by_cases h : a = c
    · subst h
      simp only [if_true]
      split_ifs <;> simp
    · simp [h]
  · unfold sup
    refine norm_sum_le_ultrametric Bs _ _ zero_le_one fun a _ => norm_sum_le_ultrametric Bs _ _ zero_le_one fun c _ => ?_
    split_ifs with h
    · rw [en, if_neg (by omega : ¬ c.val < 1), mul_one, norm_mul]
      have b1 : ‖(if a.val < 1 then (r : v.adicCompletion k) else 1)‖ ≤ 1 := by split_ifs <;> simp [hr]
      exact mul_le_one₀ b1 (norm_nonneg _) ((C.ko v u).1 hk a c).1
    · simp

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → AdelicAnalysis.St_psi → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → AdelicAnalysis.St_cusp → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → ConverseTheoremPreliminaries.St_f1 → ClassAdmissibility.St_eM → St_U := by
  intro hb hc _ hpsi _ _ _ hmat co1 co2 f1 eM k _ _ _ v n M ϖ hϖ hM
  have Bs := hb k
  have C := hc k n
  have A := co1 k n 1
  obtain ⟨n1, n0⟩ := norm_unif Bs hϖ
  obtain ⟨m, hm⟩ := idele_at Bs v ϖ
  have ce : ((({v} : Finset (Pl k)) : Set (Pl k))) = {v} := Finset.coe_singleton v
  obtain ⟨ε, εs, ε2, ε3⟩ := eM k n {v} M (M * m)
  rw [ce] at εs ε2 ε3
  have M0 : 0 < ‖pv v M.val‖ := norm_pos_iff.2 (M.isUnit.map (pv v)).ne_zero
  have nearJ : ∀ {t : (Ad k)ˣ} {x : GL (Fin n) (v.adicCompletion k)}, x ∈ PrincipalCongruenceSubgroup₉ v n (pv v t.val) → Near {v} 0 t (finitePlaceEmbedding v x : G k n) := fun {t x} hx =>
    ⟨by rw [(C.jF v x).1]; simp, fun w hw => (C.jF v x).2.2 w (by simpa using hw), fun w => by
      by_cases e : w = v
      · subst e; rw [(C.jF w x).2.1]; exact hx
      · rw [(C.jF v x).2.2 w e]; exact ⟨one_mem _, fun a b => by simp⟩⟩
  have ofNear : ∀ {t : (Ad k)ˣ} {κ : G k n}, Near {v} 0 t κ → κ = finitePlaceEmbedding v (gv v κ) ∧ gv v κ ∈ PrincipalCongruenceSubgroup₉ v n (pv v t.val) := fun {t κ} hκ =>
    ⟨C.ext _ _ (by rw [infinitePart_eq_one_of_near_zero hκ, (C.jF v _).1]) fun w => by
      by_cases e : w = v
      · subst e; rw [(C.jF w _).2.1]
      · rw [(C.jF v _).2.2 w e, hκ.2.1 w (by simpa using e)], hκ.2.2 v⟩
  refine ⟨ε.mapDomain (· * finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)), fun y hy => ?_, fun F hF => ?_, fun φ hi hL y hy j => ?_⟩
  · obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    have := εs κ hκ
    exact on_mul ⟨infinitePart_eq_one_of_near_zero this, by rw [ce]; exact this.2.1⟩ (on_jFin C v _)
  · rw [act_mapDomain_mul_right]
    refine (ε2 _ fun κ g hκ => ?_).1
    obtain ⟨e1, e2⟩ := ofNear hκ
    rw [Units.val_mul, map_mul, hm] at e2
    have := hF _ (g * finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)) (nearJ (conj_dia_one_mem_Kl_of_mem_Kl_mul Bs C n1.le hM.le e2))
    beta_reduce
    rw [← this, e1]
    congr 1
    rw [(C.jF v _).2.1, mul_assoc, mul_assoc, ← map_mul, ← map_mul]
    congr 2
    group
  · rw [co_act A, act_mapDomain_mul_right]
    have s1 : ∑ κ ∈ ε.support, ε κ = 1 := by
      have := congrFun (ε3 (fun _ => 1) (fun _ _ _ => rfl)) 1
      simpa [act, Finsupp.sum] using this
    have LW : ∀ x ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val), ∀ g, co 1 0 ⇑φ (g * finitePlaceEmbedding v x) = co 1 0 ⇑φ g := fun x hx g => by
      rw [← A.rt]
      congr 1
      funext z
      exact hL _ z (nearJ hx)
    have term : ∀ κ ∈ ε.support, co 1 0 ⇑φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j)) * κ * finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)) = co 1 0 ⇑φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ (j + 1)))) := fun κ hκ => by
      obtain ⟨e1, e2⟩ := ofNear (εs κ hκ)
      obtain ⟨J, hJ, -, hJK, -, hfac⟩ := (f1 k v n).2.2 ‖pv v M.val‖ M0 hM
      obtain ⟨u, hu, b, hb', uu, hx, hlow⟩ := hfac _ ((hJ _).2 e2.2)
      have bK : b ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) := ⟨hJK hb', (hJ b).1 hb'⟩
      have rj : ‖(ϖ ^ j).val‖ ≤ 1 := by rw [Units.val_pow_eq_pow_val, norm_pow]; exact pow_le_one₀ n0.le n1.le
      obtain ⟨U1, U2⟩ := unipotent_blockScalar_conj_and_norm_le Bs C rj uu (hJK hu)
      obtain ⟨V1, V2⟩ := unipotent_localEmbedding₂ Bs v U1
      have dec : blockScalarDiagonal 1 (ϖ ^ j) * gv v κ * blockScalarDiagonal 1 ϖ = (blockScalarDiagonal 1 (ϖ ^ j) * u * (blockScalarDiagonal 1 (ϖ ^ j))⁻¹) * blockScalarDiagonal 1 (ϖ ^ (j + 1)) * ((blockScalarDiagonal 1 ϖ)⁻¹ * b * blockScalarDiagonal 1 ϖ) := by
        rw [hx, pow_succ, blockScalar_mul]; group
      have ps : psi (ev v (sup 0 (blockScalarDiagonal 1 (ϖ ^ j) * u * (blockScalarDiagonal 1 (ϖ ^ j))⁻¹))) = 1 := by
        rw [(hpsi k).2.2.2.2 _ fun w => by
          by_cases e : w = v
          · subst e; rw [(Bs.ev w _).2.1]; exact U2
          · rw [(Bs.ev v _).2.2 w e]; simp, (Bs.ev v _).1]
        simp [ee]
      rw [e1, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc, dec, map_mul, ← mul_assoc,
        LW _ (blockScalar_conj_mem_congruence Bs C n1.le hM.le bK fun a c ha hc => hlow a c (by omega)), map_mul, ← mul_assoc, comm_v C hy, mul_assoc,
        (co2 k n 1 φ hi 0).2.1 _ _ (((hmat (Ad k) n).z0 _).2.2.1.1 V1), V2, map_one, one_mul, ps, one_mul]
    show ∑ κ ∈ ε.support, ε κ * co 1 0 ⇑φ (y * finitePlaceEmbedding v (blockScalarDiagonal 1 (ϖ ^ j)) * κ * finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ)) = _
    rw [Finset.sum_congr rfl fun κ hκ => by rw [term κ hκ], ← Finset.sum_mul, s1, one_mul]

end GeneralLinearForms.Proofs₂.WhittakerUnipotentConjugation
