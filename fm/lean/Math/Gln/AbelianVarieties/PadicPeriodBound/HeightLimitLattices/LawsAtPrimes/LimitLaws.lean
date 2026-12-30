import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.TightnessAndFlats

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba
open Setup Reg
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}
variable {Z : Zero A S.reg} (B : Bar Z)

theorem _root_.HeightLimitLattices.Iso.zero' {X : Type} [MetricSpace X] [Hadamard X] [HCone X] {f : X → X} (h : Iso f) : f 0 = 0 := by
  simpa using h.2.1 0 0
abbrev ev (S : Setup R Kd) : S.reg.OperatorFamilyAtPrimes := fun j P => evM (S.T j) (ptM (Kbar P))
abbrev limitLawOperatorFamily (S : Setup R Kd) : S.reg.OperatorFamilyAtPrimes := fun j P => (evM (S.T j) (ptM (Kbar P)))⁻¹
theorem ev_unit (hT : MonomialMatrixTauStatement) (h : ∀ j, S.T j ≤ S.P₀ j) (j P) : IsUnit (ev S j P) :=
  (hT.2 _ _).unit _ fun k a b e => by
    have := Nat.le_of_dvd a ((CharP.cast_eq_zero_iff _ P.1.1 k).1 e)
    have := (S.MemDyadicInterval j P.1 P.2).1
    have := h j
    omega
theorem isUnitAtPrimes_mul {t t' : S.reg.OperatorFamilyAtPrimes} (h : UnB t) (h' : UnB t') : UnB (t * t') :=
  (h.and h').mono fun _ a P => (a.1 P).mul (a.2 P)
theorem unB_one : UnB (1 : S.reg.OperatorFamilyAtPrimes) := .of_forall fun _ _ => isUnit_one
theorem act1 {t t' : S.reg.OperatorFamilyAtPrimes} (h : UnB t) (h' : UnB t') (x) : B.act 1 t (B.act 1 t' x) = B.act 1 (t * t') x := by
  rw [← B.act_mul _ _ _ _ h h', mul_one]
theorem nu_unit {Ω Γ : Type} [Fintype Ω] [Fintype Γ] {_ : Fintype (Unit → Γ)} {ε} {f : Ω → Γ} (h : IsNearUniform ε f) :
    IsNearUniform ε fun ω (_ : Unit) => f ω := by
  refine le_trans (le_of_eq ?_) h
  rw [← (Equiv.funUnique Unit Γ).symm.sum_comp, card_congr (Equiv.funUnique Unit Γ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 5
  ext ω
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ => ⟨fun e => congrFun e (), fun e => funext fun _ => e⟩

variable (hu : ∀ j P, IsUnit (ev S j P))
include hu
theorem isUnitAtPrimes_evalInverse : UnB (limitLawOperatorFamily S) := .of_forall fun j P => isUnit_nonsing_inv_iff.2 (hu j P)
theorem evalInverse_mul_eval : limitLawOperatorFamily S * ev S = 1 := funext₂ fun j P => nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hu j P))
theorem conj {t : S.reg.OperatorFamilyAtPrimes} (ht : UnB t) {x x'} (h : B.act 1 (ev S * t * limitLawOperatorFamily S) x = x') :
    B.act 1 t (B.act 1 (limitLawOperatorFamily S) x) = B.act 1 (limitLawOperatorFamily S) x' := by
  have a := isUnitAtPrimes_evalInverse hu
  rw [← h, act1 B ht a, act1 B a (isUnitAtPrimes_mul (isUnitAtPrimes_mul (.of_forall hu) ht) a), ← mul_assoc, ← mul_assoc, evalInverse_mul_eval hu, one_mul]

variable (hN : MonomialMatrixLimitStatement)
include hN
theorem sys : PtSys S.reg.most (fun i => S.LevelLogScale i.1) (ptB B) := by
  classical
  have I := B.act_iso 1 _ (isUnitAtPrimes_evalInverse hu)
  have nr : ∀ {ι : Type} [Fintype ι] {Ψ : (ι → ℝ≥0) → S.reg.FamilyAtPrimes A} {c : ι → ℝ}, (∀ (t : ℝ≥0) a i, Ψ (t • a) i = t • Ψ a i) →
      (∀ a b, Tendsto (fun i => dist (Ψ a i) (Ψ b i) ^ 2) S.reg.most (𝓝 (∑ k, c k * ((a k : ℝ) - b k) ^ 2))) → ∀ a,
      Tendsto (fun i => nrm (Ψ a i)) S.reg.most (𝓝 √(∑ k, c k * (a k : ℝ) ^ 2)) := fun {ι _ Ψ c} h₂ h₄ a => by
    have z : ∀ i, Ψ 0 i = 0 := fun i => by simpa using h₂ 0 0 i
    simpa [z, Real.sqrt_sq dist_nonneg, nrm] using (h₄ a 0).sqrt
  refine ⟨fun y y' m hs hm hd => ?_, fun y Γ _ f c hs hf hc hl => ?_, fun {ι _ Γ _} f c hf hc => ?_⟩
  · have d : Tendsto (fun i => dist (partitionFamilyAtPrimes A y i) (partitionFamilyAtPrimes A y' i)) S.reg.most (𝓝 0) := by
      have t := hm.sqrt.const_mul 2
      rw [Real.sqrt_zero, mul_zero] at t
      refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (hd.mono fun i h => ?_) t
      rw [HCone.dist_smul]
      exact sc_le _ ((hN.2.1 _ _ _ _ _).det _ _ _ h.1 h.2) (div_mul_cancel₀ _ (levelLogScale_pos _).ne').ge
    obtain ⟨C, hC⟩ := small_norm_bound (A := A) hN hs
    exact congrArg (B.act 1 (limitLawOperatorFamily S)) (dist_eq_zero.1 (B.par_dist _ _ 0 (tight_of_norm_le hN hC) (tight_near hN hC d) d))
  · obtain ⟨Ψ, -, h₂, -, h₄, h₅⟩ := flat_fin (A := A) hN (ι := Unit) (Γ := fun _ => Γ) (fun _ => f) (fun _ => c)
      (fun ε hε => (hf ε hε).mono fun _ h => nu_unit h) fun _ => hc
    have n := nr h₂ h₄ (Set.univ.indicator 1)
    have d := h₅ Set.univ
    have e : (fun i => Setoid.ker fun ω (_ : (Set.univ : Set Unit)) => f i ω) = fun i => Setoid.ker (f i) :=
      funext fun i => Setoid.ext fun a b => ⟨fun h => congrFun h ⟨(), trivial⟩, fun h => funext fun _ => h⟩
    rw [e] at d
    have n' : Tendsto (fun i => nrm (partitionFamilyAtPrimes A (fun i => Setoid.ker (f i)) i) - nrm (Ψ (Set.univ.indicator 1) i))
        S.reg.most (𝓝 0) := squeeze_zero_norm (fun i => by rw [dist_comm]; exact abs_dist_sub_le _ _ 0) d
    have q := h₄ (Set.univ.indicator 1) 0
    have z : ∀ i, Ψ 0 i = 0 := fun i => by simpa using h₂ 0 0 i
    have t := (n'.mul (n'.add (n.const_mul 2))).add q
    refine (map_coneInner I.1 I.zero' _ _).trans (B.inner_partitionPoint_of_tight _ _ c (tight_of_small hN hs)
      (tight_near hN (n.eventually (ge_mem_nhds (lt_add_one _))) d) ?_)
    simp only [zero_mul, zero_add, z] at t
    refine Tendsto.congr' (hl.mono fun i h => ?_) (by simpa using t)
    simp only [coneInner_smul_smul, (hN.2.1 _ _ _ _ _).ip_le _ _ h, nrm_smul]
    unfold nrm
    ring
  · obtain ⟨Ψ, h₁, h₂, h₃, h₄, h₅⟩ := flat_fin (A := A) hN f c hf hc
    have n := fun a => (nr h₂ h₄ a).eventually (ge_mem_nhds (lt_add_one _))
    have L := fun i : S.reg.PrimePointIndex => hN.2.1 _ _ (S.ν i.1) _ (A.res i.2.1)
    have tt : ∀ a, Tight (Ψ a) := fun a => by
      rw [pi_eq_sum_univ' a]
      refine Finset.sum_induction _ (fun a => Tight (Ψ a)) (fun a b ha hb => ?_) ?_ fun k _ => ?_
      · rw [funext (h₁ a b)]; exact (B.par_box _ _ ha hb).1
      · exact tight_of hN (n 0) fun i => ⟨_, (L i).plus ⊤, by rw [(L i).top]; simpa using h₂ 0 0 i⟩
      · rw [funext (h₂ _ _)]; exact (B.par_smul _ _ (tight_of hN (n _) (h₃ k))).1
    refine ⟨fun a => B.act 1 (limitLawOperatorFamily S) (B.par (Ψ a)), fun a b => ?_, fun t a => ?_, fun a b => ?_, fun J => ?_⟩
    · simp only [funext (h₁ a b), (B.par_box _ _ (tt a) (tt b)).2, I.2.2]
    · simp only [funext (h₂ t a), (B.par_smul _ _ (tt a)).2, I.2.1]
    · have t := (h₄ a b).sqrt
      simp only [Real.sqrt_sq dist_nonneg] at t
      rw [I.1.dist_eq, B.par_dist _ _ _ (tt a) (tt b) t]
      rcases S.reg.most.eq_or_neBot with e | e
      · have := B.par_dist _ _ (-1) (tt a) (tt b) (by rw [e]; exact tendsto_bot)
        linarith [dist_nonneg (x := B.par (Ψ a)) (y := B.par (Ψ b))]
      · exact Real.sq_sqrt (ge_of_tendsto' (h₄ a b) fun _ => sq_nonneg _)
    · exact congrArg (B.act 1 (limitLawOperatorFamily S)) (dist_eq_zero.1 (B.par_dist _ _ 0 (tt _) (tight_near hN (n _) (h₅ J)) (h₅ J)))

theorem act_perm_partitionPoint (g : ∀ j, S.Pm j → Equiv.Perm (S.Hat j)) (Y) (h : HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) Y) :
    B.act (fun j P => (S.ν j).π (g j P)) 1 (ptB B Y) = ptB B fun i => Setoid.comap (g i.1 i.2.1).symm (Y i) := by
  have a := isUnitAtPrimes_evalInverse hu
  have e₁ := B.act_mul (fun j P => (S.ν j).π (g j P)) 1 1 _ unB_one a (B.par (partitionFamilyAtPrimes A Y))
  have e₂ := B.act_mul 1 (fun j P => (S.ν j).π (g j P)) _ 1 a unB_one (B.par (partitionFamilyAtPrimes A Y))
  rw [mul_one, one_mul] at e₁ e₂
  refine (e₁.symm.trans e₂).trans (congrArg (B.act 1 (limitLawOperatorFamily S)) ((B.partition_rename _ _ (tight_of_small hN h)).trans (congrArg B.par (funext fun i => ?_))))
  rw [LeveledPartitionPartyModel.mv_smul, (hN.2.1 _ _ _ _ _).mv]

theorem const (t) (Y : ∀ j, Setoid (S.Hat j)) (ht : UnB t) (h : HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) fun i => Y i.1) :
    B.act 1 t (ptB B fun i => Y i.1) = ptB B fun i => Y i.1 := by
  have u := isUnitAtPrimes_mul (isUnitAtPrimes_mul (.of_forall hu) ht) (isUnitAtPrimes_evalInverse hu)
  refine conj B hu ht (B.par_near _ _ _ u (tight_of_small hN h) (tight_of_small hN h) fun ε hε => u.mono fun j e P a => ?_)
  exact ((congrArg (ValLat.d1 · _) (directSum_const_map_of_isUnit (M := (A.res P).M) (ι := S.reg.σ j) (e P)
    ((S.sc j • (A.res P).F ((S.ν j).par (Y j))).step a))).trans (ValLat.d1_self _)).trans_le (by positivity)

omit hu hN in
theorem cast_ev {V : Type} (T : ℕ) (F : Type) [CommRing F] : intCastMatrix₂ F (evM T (ptM (V := V) ℤ)) = evM T (ptM F) := by
  ext s e
  simp [intCastMatrix₂, evM, ptM, Finsupp.prod]

theorem red (hT : MonomialMatrixTauStatement) (hP : ∀ j, S.T j ≤ S.P₀ j) (Y : ∀ j, S.σ j → Setoid (S.Hat j))
    (h : ∃ c : ℕ, ∀ j s, Det (S.P₀ j ^ c) ⊤ (Y j s)) :
    ∃ x ∈ Z.K, B.φ.fam (fun _ => x) = ptB B fun i => Y i.1 i.2.2 := by
  obtain ⟨c, h⟩ := h
  let z : ∀ j, S.σ j → A.M.F := fun j s => S.sc j • A.F ((S.ν j).par (Y j s))
  have L := fun j => hN.2.1 _ _ (S.ν j) _ A.toLeveledPartitionPartyModel
  have hz : Reg.Par (R := S.reg) z := ⟨2 * √c, .of_forall fun j s => ⟨⟨_, _, (L j).plus _, rfl⟩, by
    rw [nrm_smul]
    exact sc_le _ (nrm_le (L j) (h j s)) (by rw [Nat.cast_pow, Real.log_pow]; rfl)⟩⟩
  let e : ∀ j, Matrix (S.σ j) (S.σ j) ℤ := fun j => evM (S.T j) (ptM ℤ)
  have u : ∀ j, IsUnit (intCastMatrix₂ ℚ (e j)) := fun j => by
    rw [cast_ev]; exact (hT.2 _ _).unit ℚ fun k a _ => by positivity
  have m : Z.mv 1 (fun j => intCastMatrix₂ ℚ (e j)) (Z.mv 1 (fun j => (intCastMatrix₂ ℚ (e j))⁻¹) (Z.par z)) = Z.par z := by
    rw [← Z.mv_mul _ _ _ _ (.of_forall u) (.of_forall fun j => isUnit_nonsing_inv_iff.2 (u j))]
    exact Z.mv_one _ _ (.of_forall fun j => ⟨mul_one _, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (u j))⟩) _
  have sz : IsInvertibleOfBoundedSize (R := S.reg) (P := fun _ => Unit) fun j _ => e j := ⟨1, .of_forall fun j _ => ⟨fun h0 => ?_, fun a b => ?_⟩⟩
  · have k := (Z.mv_mem 1 e sz _).1 (m ▸ Z.par_mem z hz)
    refine ⟨_, k, ?_⟩
    have ce : (fun j (P : S.Pm j) => intCastMatrix₂ (Kbar P) (e j)) = ev S := funext₂ fun j P => cast_ev _ _
    have f := B.act_fam 1 (fun j _ => e j) (ce ▸ .of_forall hu) _ k _ (Z.par_mem z hz) fun _ => m
    rw [B.par_red z hz] at f
    have r : (fun i : S.reg.PrimePointIndex => A.reduceFiltration i.2.1 (z i.1 i.2.2)) = partitionFamilyAtPrimes A fun i => Y i.1 i.2.2 := funext fun i =>
      (Fil.mapVal_smul _ _ _ _ _).trans (congrArg _ (A.reduceFiltration_F _ ((L _).plus _)))
    rw [r] at f
    change _ = B.act 1 (limitLawOperatorFamily S) (B.par (partitionFamilyAtPrimes A _))
    rw [← f]
    erw [ce]
    rw [act1 B (isUnitAtPrimes_evalInverse hu) (.of_forall hu), evalInverse_mul_eval hu, B.act_one 1 1 (.of_forall fun _ => ⟨rfl, rfl⟩)]
  · have := ((isUnit_iff_isUnit_det _).1 (u j)).ne_zero
    apply this
    have d := (Int.castRingHom ℚ).map_det (e j)
    rw [h0, map_zero] at d
    exact d.symm
  · have p : (1 : ℝ) ≤ S.P₀ j := by have := S.P₀_ge j; exact_mod_cast (by omega)
    have l : |((e j a b : ℤ) : ℝ)| ≤ (S.P₀ j : ℝ) ^ b.1.degree := by
      simp only [e, evM, ptM, Finsupp.prod, Finsupp.degree_apply]
      push_cast
      rw [abs_of_nonneg (by positivity), ← Finset.prod_pow_eq_pow_sum]
      gcongr with v
      exact_mod_cast ((Finsupp.le_degree v a.1).trans a.2).trans (hP j)
    refine l.trans ((pow_le_pow_right₀ p (b.2.trans (Nat.le_succ _))).trans ?_)
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, one_mul]
    exact_mod_cast S.T_le j

end Ba
end HeightLimitLattices
