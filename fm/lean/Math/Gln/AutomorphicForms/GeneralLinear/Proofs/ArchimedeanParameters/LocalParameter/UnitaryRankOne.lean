import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.Unitarity.CentralCharacter

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ParameterListTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.Proofs₂.LocalParameterUniqueness₂ GeneralLinearForms.Proofs₂.UnitarityCentralCharacter

section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem cc_ne (t : 𝕜ˣ) : cc t.val / (‖t.val‖ : ℂ) ≠ 0 := by
  refine div_ne_zero ?_ (by exact_mod_cast (norm_pos_iff.2 t.ne_zero).ne')
  intro h
  unfold cc at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact t.ne_zero (RCLike.ext (by simpa using h1) (by simpa using h2))

theorem character_add₃ (x y : CharacterEntry) (t : 𝕜ˣ) : ArchimedeanWhittaker.ch (x + y) t = ArchimedeanWhittaker.ch x t * ArchimedeanWhittaker.ch y t := by
  unfold ArchimedeanWhittaker.ch
  rw [Prod.fst_add, Prod.snd_add, zpow_add₀ (cc_ne t), add_mul, Complex.exp_add]; ring

theorem character_zero₄ (t : 𝕜ˣ) : ArchimedeanWhittaker.ch (0 : CharacterEntry) t = 1 := by simp [ArchimedeanWhittaker.ch]

theorem character_sum₂ {α : Type} (s : Finset α) (x : α → CharacterEntry) (t : 𝕜ˣ) : ArchimedeanWhittaker.ch (∑ j ∈ s, x j) t = ∏ j ∈ s, ArchimedeanWhittaker.ch (x j) t := by
  induction s using Finset.induction_on with
  | empty => simp [character_zero₄]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, character_add₃, ih]

theorem mp_prod (z : 𝕜) : ∏ i : Fin n, mp z (((n : ℂ) - 1) / 2 - i.val) = 1 := by
  unfold mp
  rw [← Complex.exp_sum, ← Finset.sum_mul]
  have : ∑ i : Fin n, (((n : ℂ) - 1) / 2 - i.val) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ i : Fin n, ((i.val : ℕ) : ℂ) = ((∑ i ∈ Finset.range n, i : ℕ) : ℂ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => ((i : ℕ) : ℂ)) n]; push_cast; rfl
    have h2 := Finset.sum_range_id_mul_two n
    have h3 : ((∑ i ∈ Finset.range n, i : ℕ) : ℂ) * 2 = (n : ℂ) * ((n - 1 : ℕ) : ℂ) := by exact_mod_cast h2
    rw [h1]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.cast_sub hn, Nat.cast_one] at h3
      linear_combination -(1 / 2 : ℂ) * h3
  rw [this, zero_mul, Complex.exp_zero]

theorem scalar_eq_diagonal_const₂ (z : 𝕜ˣ) : (blockScalarDiagonal n z : GL (Fin n) 𝕜) = dg fun _ => z := by
  apply Units.ext
  show (diagonal fun a : Fin n => if a.val < n then (z : 𝕜) else 1) = diagonal fun _ => (z : 𝕜)
  congr 1; funext a; rw [if_pos a.isLt]

theorem induced_central_character (L : List CharacterEntry) (F : GL (Fin n) 𝕜 → ℂ) (hF : F ∈ NormalisedPrincipalSeries L) (z : 𝕜ˣ) (g : GL (Fin n) 𝕜) : F (blockScalarDiagonal n z * g) = ArchimedeanWhittaker.ch (∑ j : Fin n, L.getD j 0) z * F g := by
  have := hF.2 1 (fun _ => z) g (by intro a b _; rw [Units.val_one, one_apply])
  rw [one_mul, ← scalar_eq_diagonal_const₂, Finset.prod_mul_distrib, mp_prod, mul_one] at this
  rw [this, character_sum₂]

theorem wf_cen [MeasurableSpace 𝕜] (μ : Measure 𝕜) (c : 𝕜) (L : List CharacterEntry) (F : GL (Fin n) 𝕜 → ℂ) (hF : F ∈ NormalisedPrincipalSeries L) (z : 𝕜ˣ) (g : GL (Fin n) 𝕜) :
    Wf μ c L F (blockScalarDiagonal n z * g) = ArchimedeanWhittaker.ch (∑ j : Fin n, L.getD j 0) z * Wf μ c L F g := by
  unfold Wf
  have : (fun x => F (x * (blockScalarDiagonal n z * g))) = ArchimedeanWhittaker.ch (∑ j : Fin n, L.getD j 0) z • fun x => F (x * g) := by
    funext x
    rw [← mul_assoc, ← GeneralLinearForms.Proofs₂.ConstantFormGLOne.scalarMatrix_mul_comm₂, mul_assoc, induced_central_character L F hF]; rfl
  rw [this, map_smul, smul_eq_mul]

theorem sum_getD {β : Type} [AddCommMonoid β] (L : List CharacterEntry) (hL : L.length = n) (f : CharacterEntry → β) : ∑ j : Fin n, f (L.getD j 0) = ((L : Multiset CharacterEntry).map f).sum := by
  subst hL
  have : ∀ j : Fin L.length, f (L.getD j 0) = (L.map f)[j.val]'(by rw [List.length_map]; exact j.isLt) := fun j => by
    rw [List.getD_eq_getElem _ _ j.isLt, List.getElem_map]
  simp only [this]
  rw [Multiset.map_coe, Multiset.sum_coe]
  have h2 := Fin.sum_univ_getElem (L.map f)
  rw [← h2]
  exact (Fin.castOrderIso (List.length_map f).symm).toEquiv.sum_comp (fun j => (L.map f)[j.val]) |>.symm ▸ rfl

theorem rA_rB_finset_sum {α : Type} (s : Finset α) (x : α → CharacterEntry) : rA 𝕜 (∑ j ∈ s, x j) = ∑ j ∈ s, rA 𝕜 (x j) ∧ rB 𝕜 (∑ j ∈ s, x j) = ∑ j ∈ s, rB 𝕜 (x j) := by
  induction s using Finset.induction_on with
  | empty => simp [rA, rB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih.1, ← ih.2]
    unfold rA rB
    constructor <;> (simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
end loc

section glob
variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}

theorem whittaker_scalar_eq_central_character_mul [AdeleTopologyProperties k] (A : UniformInfinitePlaces k 𝕜 ι) (c : ℤ) (v κ : G k n → ℂ) (W : ι → GL (Fin n) 𝕜 → ℂ) (y₀ : G k n) (hy₀ : glInfiniteComponent y₀ = 1) (hκ : κ y₀ ≠ 0)
    (hco : ∀ y x, glInfiniteComponent y = 1 → co (c : k) 0 v (y * jE x) = κ y * ∏ i, W i (A.gI i x)) (e : (Ad k)ˣ → ℂ) (descentField1 : ∀ Z g, v (blockScalarDiagonal n Z * g) = e Z * v g)
    (hne : ∀ i, W i 1 ≠ 0) (i : ι) (z : 𝕜ˣ) : W i (blockScalarDiagonal n z * 1) = e (zI A i z) * W i 1 := by
  have c1 := coF_scalar_mul (c : k) v (zI A i z) (e (zI A i z)) (fun g => descentField1 _ g) (n - 1 - 0) (y₀ * jE 1)
  have e1 : blockScalarDiagonal n (zI A i z) * (y₀ * jE 1) = y₀ * jE (A.infinitePlaceEmbedding₃ i (blockScalarDiagonal n z) * 1) := by
    rw [map_mul, ← mul_assoc, GeneralLinearForms.Proofs₂.ConstantFormGLOne.scalarMatrix_mul_comm₂, mul_assoc y₀, ← jA_dia_eq_dia_zI]; rfl
  have c2 : co (c : k) 0 v (y₀ * jE (A.infinitePlaceEmbedding₃ i (blockScalarDiagonal n z) * 1)) = e (zI A i z) * co (c : k) 0 v (y₀ * jE 1) := by
    rw [← e1]; exact c1
  rw [hco _ _ hy₀, hco _ _ hy₀] at c2
  have p1 : ∀ j, W j (A.gI j (A.infinitePlaceEmbedding₃ i (blockScalarDiagonal n z) * 1)) = if j = i then W i (blockScalarDiagonal n z * 1) else W j 1 := by
    intro j
    rw [map_mul, gI_jI_eq_ite, map_one]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have p2 : ∀ j, W j (A.gI j 1) = if j = i then W i 1 else W j 1 := by
    intro j
    rw [map_one]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [p1, p2] at c2
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => if j = i then W i 1 else W j 1) (Finset.mem_univ i)] at c2
  simp only [if_true] at c2
  have q : ∏ j ∈ Finset.univ.erase i, (if j = i then W i (blockScalarDiagonal n z * 1) else W j 1) = ∏ j ∈ Finset.univ.erase i, W j 1 :=
    Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
  have q' : ∏ j ∈ Finset.univ.erase i, (if j = i then W i 1 else W j 1) = ∏ j ∈ Finset.univ.erase i, W j 1 :=
    Finset.prod_congr rfl fun j hj => by rw [if_neg (Finset.ne_of_mem_erase hj)]
  rw [q, q'] at c2
  have hR : ∏ j ∈ Finset.univ.erase i, W j 1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hne j
  have : κ y₀ * (∏ j ∈ Finset.univ.erase i, W j 1) * W i (blockScalarDiagonal n z * 1) = κ y₀ * (∏ j ∈ Finset.univ.erase i, W j 1) * (e (zI A i z) * W i 1) := by
    linear_combination c2
  exact mul_left_cancel₀ (mul_ne_zero hκ hR) this

theorem eq_scalar_det_unit_rank_one (t : GL (Fin 1) 𝕜) : t = blockScalarDiagonal 1 (dt t) := by
  apply Units.ext
  ext a b
  have ha : a = 0 := Subsingleton.elim _ _
  have hb : b = 0 := Subsingleton.elim _ _
  subst ha; subst hb
  show t.val 0 0 = (diagonal fun c : Fin 1 => if c.val < 1 then ((dt t : 𝕜ˣ) : 𝕜) else 1) 0 0
  rw [diagonal_apply_eq, if_pos (by norm_num)]
  show t.val 0 0 = t.val.det
  rw [Matrix.det_fin_one]

theorem unit_conj {e : ℂ} (h : ‖e‖ = 1) : e * conj e = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
end glob

theorem main : RankOneArchimedeanLists → ArchimedeanExponentsDependOnClass → AdelicAnalysis.St_char → AdelicAnalysis.CharacterWeakApproximation → ArchimedeanModels.PrincipalSeriesModelExists → St_cs → WhittakerAtOneNonvanishing → SatakeUniqueness.SatakeParametersUnique₂ → NumberFieldPlaces.St_q1 → ArchimedeanExponentsOfCentralCharacter := by
  intro hil1 hisU hch hwa hmod hcs hnz hsat hq1 k _ _ _ _ 𝕜 _ _ _ ι _ A μ f g L L' hμ hL hL' hdet w
  haveI : Infinite (Pl k) := (hq1 k).2.1
  have hf : Eigen f := hdet.mono fun u ⟨a, ha, _⟩ => ⟨a, ha⟩
  obtain ⟨m, gp, gφ, gc⟩ := g
  have hm1 : 1 = m := by
    obtain ⟨u, a, _, h2⟩ := hdet.exists
    have := h2.1
    rwa [Multiset.card_singleton] at this
  subst hm1
  have hg : Eigen (⟨1, gp, gφ, gc⟩ : Form k) := hdet.mono fun u ⟨a, _, ha⟩ => ⟨_, ha⟩
  obtain ⟨S, a, hp⟩ := eig_par hf
  obtain ⟨M, 𝒰, _, hCS, hne, _⟩ := hcs k f S a hp
  obtain ⟨L₁, hL₁, κ, ⟨y₀, hy₀, hκ⟩, hm⟩ := hmod k 𝕜 μ ι A 1 f M 𝒰 hμ (Or.inl rfl) hCS hne
  have hc0 : (((1 : ℤ) : 𝕜)) ≠ 0 := by simp
  choose Fi hF hF1 using fun j => hnz 𝕜 μ hμ f.n (((1 : ℤ) : 𝕜)) (L₁ j) hc0
  obtain ⟨v, hv𝒰, _, _, hco⟩ := hm Fi hF
  have hv0 : v ≠ 0 := by
    intro e
    have t := hco y₀ 1 hy₀
    rw [e] at t
    have z : co (((1 : ℤ) : k)) 0 (⇑(0 : AdelicBoundedContinuous k f.n)) (y₀ * jE 1) = 0 := by
      rw [BoundedContinuousFunction.coe_zero]; unfold co; rw [fourier_coeff_zero_eq_zero]; rfl
    rw [z] at t
    refine mul_ne_zero hκ (Finset.prod_ne_zero_iff.2 fun w _ => ?_) t.symm
    rw [map_one]; exact hF1 w
  obtain ⟨hcu, hsame, _⟩ := (hCS.2 v hv𝒰).1.resolve_left hv0
  obtain ⟨η, hη, descentField1, hat⟩ := (hch k).1 ⟨f.n, f.pos, v, hcu⟩
  obtain ⟨η', hη', hcen', hat'⟩ := (hch k).1 ⟨1, gp, gφ, gc⟩
  let x : ι → CharacterEntry := fun i => ∑ j : Fin f.n, (L₁ i).getD j 0
  have key1 : ∀ i (z : 𝕜ˣ), η (zI A i z) = ArchimedeanWhittaker.ch (x i) z := by
    intro i z
    have a1 := whittaker_scalar_eq_central_character_mul A 1 v κ (fun i => Wf μ (((1 : ℤ) : 𝕜)) (L₁ i) (Fi i)) y₀ hy₀ hκ hco η descentField1 hF1 i z
    have b1 := wf_cen μ (((1 : ℤ) : 𝕜)) (L₁ i) (Fi i) (hF i) z 1
    exact mul_right_cancel₀ (hF1 i) (a1.symm.trans b1)
  have key2 : ∀ Z, η' Z = η Z := by
    let ξ : (Ad k)ˣ →* ℂ := η * ((starRingEnd ℂ : ℂ →+* ℂ).toMonoidHom.comp η')
    have hξv : ∀ Z, ξ Z = η Z * conj (η' Z) := fun Z => rfl
    have hξ : IsChar ξ := ⟨hη.cont.mul (Complex.continuous_conj.comp hη'.cont), fun Z => by rw [hξv, norm_mul, RCLike.norm_conj, hη.abs, hη'.abs, one_mul],
      fun y => by rw [hξv, hη.triv, hη'.triv, map_one, one_mul]⟩
    have hfin : {u : Pl k | ¬ ((∃ a, Sat u f.φ a ∧ Sat u gφ {a.prod}) ∧ ∃ b, Sat u f.φ b ∧ Sat u v b)}.Finite := hdet.and hsame
    have h1 : ξ = 1 := by
      refine hwa k ξ hfin.toFinset hξ fun u hu => ?_
      have hu' : (∃ a, Sat u f.φ a ∧ Sat u gφ {a.prod}) ∧ ∃ b, Sat u f.φ b ∧ Sat u v b := by
        by_contra hn; exact hu (hfin.mem_toFinset.2 hn)
      obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := hu'
      have hab : a = b := hsat k f u a b a1 b1
      subst hab
      obtain ⟨c1, c2⟩ := hat u a b2
      have c3 := (hat' u _ a2).1
      rw [Multiset.prod_singleton] at c3
      intro t j hj
      rw [hξv, c1 t j hj, c3 t j hj, map_zpow₀, ← mul_zpow, unit_conj c2]
    intro Z
    have h2 : η Z * conj (η' Z) = 1 := by rw [← hξv, h1]; rfl
    have h3 := unit_conj (hη'.abs Z)
    calc η' Z = (η Z * conj (η' Z)) * η' Z := by rw [h2, one_mul]
      _ = η Z * (η' Z * conj (η' Z)) := by ring
      _ = η Z := by rw [h3, mul_one]
  have key3 : ∀ i (t : GL (Fin 1) 𝕜) h, gφ (h * jA A i t) = ArchimedeanWhittaker.ch (x i) (dt t) * gφ h := by
    intro i t h
    conv_lhs => rw [eq_scalar_det_unit_rank_one t]
    rw [jA_dia_eq_dia_zI, ← GeneralLinearForms.Proofs₂.ConstantFormGLOne.scalarMatrix_mul_comm₂]
    have h5 : gφ (blockScalarDiagonal 1 (zI A i (dt t)) * h) = η' (zI A i (dt t)) * gφ h := hcen' _ h
    rw [h5, key2, key1]
  have hG : IsArchimedeanParameterList μ A (⟨1, gp, gφ, gc⟩ : Form k) fun i => [x i] := hil1 k 𝕜 ι A μ ⟨1, gp, gφ, gc⟩ x hμ rfl key3
  have sameR : ∀ f : Form k, Eigen f → Same f f := fun f hf => Filter.Eventually.mono hf fun v h => ⟨h.choose, h.choose_spec, h.choose_spec⟩
  have i1 := hisU k 𝕜 μ ι A _ _ L' (fun i => [x i]) hμ hg (sameR _ hg) hL' hG w
  have i2 := hisU k 𝕜 μ ι A f f L L₁ hμ hf (sameR f hf) hL hL₁ w
  rw [i1.1, i1.2, i2.1, i2.2, ← sum_getD (L₁ w) (hL₁.1 w) (rA 𝕜), ← sum_getD (L₁ w) (hL₁.1 w) (rB 𝕜), ← (rA_rB_finset_sum Finset.univ _).1, ← (rA_rB_finset_sum Finset.univ _).2]
  exact ⟨rfl, rfl⟩

end GeneralLinearForms.Proofs₂.ParameterListTwist
