import Gln.ArtinConjecture.AllFieldsProofs.EveryField.HolomorphicForms.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.DevissageCocycles
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.SecondCohomology
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.ScalarChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFieldsProofs.CochainLinearForms.CramerAux
open ArtinAllFields.EF ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk Module

section coh
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C ν n m : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

theorem continuous_tw {Z : Type} [TopologicalSpace Z] (ρ : ContinuousWeilRep K C n) {f : Z → weil K} {g : Z → n → Per p C} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => Blk.tw ρ (f z) (g z) := by
  refine continuous_pi fun i => ?_
  simp only [Blk.tw_apply]
  exact continuous_finsetSum _ fun j _ => ((ρ.continuous.comp hf).matrix_elem i j).smul
    ((continuous_subtype_val.comp hf).smul ((continuous_apply j).comp hg))

theorem sub_mul_eq (X : Matrix n ν C) (T : Matrix ν n C) (Y : Matrix m n C) (S : Matrix n m C) (d : X * T + S * Y = 1) (x : n → Per p C) :
    Pull.mv p X (Pull.mv p T x) + Pull.mv p S (Pull.mv p Y x) = x := by
  rw [Pull.mv_mv, Pull.mv_mv, Pull.mv_apply, Pull.mv_apply, ← Matrix.add_mulVec, ← Matrix.map_add _ (map_add _), d]
  simp

theorem mul_surjective [HasQuad K] (hp : p ≠ 2) {δ : Kˣ →ₜ* Cˣ} (o : AvoidsH2Collisions δ) {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C m} {X : Matrix n Unit C} {Y : Matrix m n C}
    (s : LocalAtP.IsShortExactSequence (ofChar δ) U U' X Y) : Function.Surjective (LocalAtP.LinearDevissage.snd s).per.mul := by
  obtain ⟨T, S, hT, hS, -, hd⟩ := LocalAtP.LinearDevissage.split s
  intro y
  obtain ⟨c, z, rfl⟩ := y.exists_cls
  have tw_mul : ∀ u v x, Blk.tw U u (Blk.tw U v x) = Blk.tw U (u * v) x := fun u v x => (LinearMap.congr_fun ((Pull.rep U).map_mul u v) x).symm
  have msm {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (A : Matrix a b C) (r : C) (x : b → Per p C) :
      Pull.mv p A (r • x) = r • Pull.mv p A x := by simp [Pull.mv_apply, Matrix.mulVec_smul]
  have eX : ∀ w x, Pull.mv p X (Blk.tw (ofChar δ) w x) = Blk.tw U w (Pull.mv p X x) := (LocalAtP.LinearDevissage.fst s).per.mor.comm
  have eY : ∀ w x, Pull.mv p Y (Blk.tw U w x) = Blk.tw U' w (Pull.mv p Y x) := (LocalAtP.LinearDevissage.snd s).per.mor.comm
  have inj : Function.Injective (Pull.mv p X) := Function.LeftInverse.injective (g := Pull.mv p T) fun x => by rw [Pull.mv_mv, hT, Pull.mv_one]
  let l : weil K → n → Per p C := fun w => Pull.mv p S (c w)
  let d : weil K → weil K → n → Per p C := fun u v => Blk.tw U u (l v) + l u - l (u * v)
  have hl : Continuous l := (Pull.mv_cont S).comp z.1
  have dY (u v) : Pull.mv p Y (d u v) = 0 := by
    simp only [d, l, map_add, map_sub, eY, Pull.mv_mv, hS, Pull.mv_one, z.2 u v]; abel
  have key (u v) : Pull.mv p X (Pull.mv p T (d u v)) = d u v := by
    have := sub_mul_eq X T Y S hd (d u v)
    rwa [dY, map_zero, add_zero] at this
  obtain ⟨M, t, γ, Φ, I, J, fund, gen, two⟩ := BlockBundleRank.model_two hp δ
  obtain ⟨g, g1, g2⟩ := BlockBundleRank.exists_top M.e_e M.e_d
  obtain ⟨i, ne⟩ := g2 _ (RingHom.id C) ((BlockBundleRank.ranks hp t (f := RingHom.id C) (.refl δ)).2.1 o)
  obtain ⟨Q, e⟩ := g1 i
  obtain ⟨b, cb, hb⟩ := Two.kills (c := fun u v => Pull.mv p T (d u v))
    ((Pull.mv_cont T).comp (((continuous_tw U continuous_fst (hl.comp continuous_snd)).add (hl.comp continuous_fst)).sub
      (hl.comp (continuous_fst.mul continuous_snd))))
    (fun u v w => inj (by simp only [map_add, eX, key]; simp only [d, map_add, map_sub, tw_mul, mul_assoc]; abel))
    gen fund (two _ Q e)
  have h0 : (g i : C) ≠ 0 := ne
  let w' : weil K → n → Per p C := fun w => l w - (g i)⁻¹ • Pull.mv p X (b w)
  have e' (u v) : d u v = (g i)⁻¹ • (Blk.tw U u (Pull.mv p X (b v)) - Pull.mv p X (b (u * v)) + Pull.mv p X (b u)) := by
    rw [eq_inv_smul_iff₀ h0, ← eX, ← map_sub, ← map_add, ← hb, msm, key]
  have mem : w' ∈ Z1 U := ⟨hl.sub ((show Continuous fun w => Pull.mv p X (b w) from (Pull.mv_cont X).comp cb).const_smul (g i)⁻¹), fun u v => by
    have := e' u v
    simp only [smul_add, smul_sub, d] at this
    simp only [w', map_sub, map_smul]
    linear_combination (norm := abel) -this⟩
  refine ⟨cls U w', ((LocalAtP.LinearDevissage.snd s).per.mul_cls mem).trans (congrArg _ (funext fun w => ?_))⟩
  show Pull.mv p Y (w' w) = c w
  simp only [w', l, map_sub, msm, Pull.mv_mv, hS, Pull.mv_one, LocalAtP.LinearDevissage.comp_zero s]
  simp [Pull.mv_apply]

theorem finrank_coh [HasQuad K] (hp : p ≠ 2) {U : ContinuousWeilRep K C n} (h : LocalAtP.Solv U Off) : Function.Injective (Blk.cob U) ∧
    Module.Finite C (Coh U) ∧ finrank C (Coh U) = finrank ℚ_[p] K * Fintype.card n := by
  refine LocalAtP.LinearDevissage.solv_ind (fun n _ _ U => Function.Injective (Blk.cob U) ∧
    Module.Finite C (Coh U) ∧ finrank C (Coh U) = finrank ℚ_[p] K * Fintype.card n) h (fun n _ _ _ U => ?_) ?_
  · have : Subsingleton (Coh U) := ⟨fun x y => by
      obtain ⟨a, -, rfl⟩ := x.exists_cls; obtain ⟨b, -, rfl⟩ := y.exists_cls
      exact congrArg _ (funext₂ fun _ i => isEmptyElim i)⟩
    refine ⟨fun x y _ => funext fun i => isEmptyElim i, inferInstance, ?_⟩
    rw [Module.finrank_zero_of_subsingleton]; simp
  · intro n m _ _ _ _ U U' δ X Y s o _ ⟨b1, b2, b3⟩
    have a1 : Function.Injective (Blk.cob (ofChar δ)) := AvoidsH0Collisions.cob_injective hp o.1
    have a2 : Module.Finite C (Coh (ofChar δ)) := BlockBundleRank.finite_H hp δ
    have a3 : finrank C (Coh (ofChar δ)) = finrank ℚ_[p] K := (finrank_eq_of_rank_eq (rank_H hp δ)).trans (by rw [if_pos o, add_zero])
    have i := LocalAtP.LinearDevissage.mul_injective s b1
    have e := Pull.exact (LocalAtP.LinearDevissage.fst s).per (LocalAtP.LinearDevissage.snd s).per s.inj s.exact s.surj
    have su := mul_surjective hp o.2 s
    have fin : Module.Finite C (Coh U) := Module.Finite.of_exact e su
    refine ⟨LocalAtP.LinearDevissage.cob_injective s a1 b1, fin, ?_⟩
    have := (LocalAtP.LinearDevissage.snd s).per.mul.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 su, finrank_top, e.linearMap_ker_eq, LinearMap.finrank_range_of_inj i, a3, b3] at this
    rw [← this, LocalAtP.LinearDevissage.card s]; simp [mul_add]

theorem off_of_wt (f : K.fixingSubgroup →ₜ* Cˣ) {σ : Emb p K} {k : ℤ} (hk : 2 ≤ k) (h : L.wt ⇑(onUnits f) σ = (k : C)) : Off (onUnits f) := by
  have := Sen.char0 p C
  refine ⟨fun μ hμ => BlockBundleRank.avoids0.2 fun e => ?_, fun μ hμ => BlockBundleRank.avoids2.2 fun e => ?_⟩
  · rw [e, BlockBundleRank.wt_X, Int.cast_inj] at h
    have := hμ σ; omega
  · have hw := h
    rw [e, BlockBundleRank.wt_mul', BlockBundleRank.wt_X, BlockBundleRank.wt_Abs, add_zero, Int.cast_inj] at hw
    have one : ‖(onUnits f (BlockBundleRank.P K) : C)‖ = 1 := LocalAtP.CriticalPoints₂.norm_eq_one f _
    have p1 : ‖(p : C)‖ < 1 := (inferInstance : Coef p C).norm_p
    have p0 : (p : C) ≠ 0 := NeZero.ne _
    have ab : (BlockBundleRank.Abs K C (BlockBundleRank.P K) : C) = (p : C) ^ (-BlockBundleRank.ord (BlockBundleRank.P K)) := by rw [BlockBundleRank.Abs_val, absK, map_zpow₀, map_natCast]; rfl
    rw [e, BlockBundleRank.mul_val, BlockBundleRank.X_P, ab, ← zpow_add₀ p0, norm_zpow, zpow_eq_one_iff_right₀ (norm_nonneg _) p1.ne, BlockBundleRank.ord_P] at one
    have lt : ∑ _τ : Emb p K, (1 : ℤ) < ∑ τ, μ τ := Finset.sum_lt_sum (fun τ _ => hμ τ) ⟨σ, Finset.mem_univ _, by omega⟩
    rw [Finset.sum_const, Finset.card_univ, BlockBundleRank.card_emb, nsmul_eq_mul, mul_one] at lt
    omega

theorem finrank_cocycles [HasQuad K] (hp : p ≠ 2) {r : K.fixingSubgroup →ₜ* Matrix n n C} {ρ : ContinuousWeilRep K C n} (h : ∀ w, r (weilToGalois w) = ρ w)
    (s : LocalAtP.Solv ρ Off) : FiniteDimensional C (cocycles r) ∧ finrank C (cocycles r) = finrank ℚ_[p] K * Fintype.card n + Fintype.card n ∧
      Function.Injective fun (v : n → C) g => r g *ᵥ v - v := by
  obtain ⟨ci, cf, cd⟩ := finrank_coh hp s
  let L : cocycles r →ₗ[C] Coh ρ :=
    { toFun z := ofGal ρ z.1
      map_add' a b := ofGal_add h a.2 b.2
      map_smul' a z := ofGal_smul h z.2 a }
  let B : (n → C) →ₗ[C] cocycles r :=
    { toFun v := ⟨fun g => r g *ᵥ v - v, ((map_continuous r).matrix_mulVec continuous_const).sub continuous_const,
        fun a b => by simp [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]⟩
      map_add' a b := Subtype.ext (funext fun g => by simp [Matrix.mulVec_add]; abel)
      map_smul' a v := Subtype.ext (funext fun g => by simp [Matrix.mulVec_smul, smul_sub]) }
  have inj : Function.Injective B := (injective_iff_map_eq_zero B).2 fun v e => by
    have k : (fun i => algebraMap C (Per p C) (v i)) = 0 := ci (by
      rw [map_zero]; funext w; rw [cob_apply]
      funext i
      have e' : (r (weilToGalois w) *ᵥ v - v) i = 0 := congrFun (congrFun (congrArg Subtype.val e) (weilToGalois w)) i
      refine Eq.trans ?_ ((congrArg (algebraMap C (Per p C)) e').trans (map_zero _))
      simp only [Pi.sub_apply, Blk.tw_apply, smul_algebraMap]
      simp [h, Matrix.mulVec, dotProduct, Algebra.smul_def])
    exact funext fun i => Per.isClosedEmbedding_algebraMap.injective ((congrFun k i).trans (map_zero _).symm)
  have surj : Function.Surjective L := fun x => let ⟨z, m, e⟩ := exists_ofGal h x; ⟨⟨z, m⟩, e⟩
  have ker : LinearMap.ker L = LinearMap.range B := by
    ext z
    refine (ofGal_eq_zero h z.2).trans ⟨fun ⟨v, e⟩ => ⟨v, Subtype.ext (funext fun g => (e g).symm)⟩, fun ⟨v, e⟩ => ⟨v, fun g => ?_⟩⟩
    rw [← e]; rfl
  have fin : FiniteDimensional C (cocycles r) := Module.Finite.of_exact (f := B) (g := L) (LinearMap.exact_iff.2 ker) surj
  refine ⟨fin, ?_, fun a b e => inj (Subtype.ext e)⟩
  have := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 surj, finrank_top, ker, LinearMap.finrank_range_of_inj inj, cd, finrank_fintype_fun_eq_card] at this
  exact this.symm

end coh

section minors
variable {k : Type} [Field k]

theorem exists_points {W Q : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W] (f : W →ₗ[k] Q → k) {σ : Type} [Fintype σ]
    (hc : Fintype.card σ + finrank k (LinearMap.ker f) = finrank k W) :
    ∃ (q : σ → Q) (y : σ → W), (∀ j i, f (y j) (q i) = if i = j then 1 else 0) ∧ ∀ z, (∀ i, f z (q i) = 0) → f z = 0 := by
  have hr := f.finrank_range_add_finrank_ker
  let ev : Q → Dual k (LinearMap.range f) := fun q => (LinearMap.proj q).comp (LinearMap.range f).subtype
  have top : Submodule.span k (Set.range ev) = ⊤ := by
    by_contra h
    obtain ⟨F, F0, hF⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    obtain ⟨v, rfl⟩ := (evalEquiv k (LinearMap.range f)).surjective F
    refine F0 ?_
    have : v = 0 := Subtype.ext (funext fun q => hF (Submodule.subset_span ⟨q, rfl⟩))
    simp [this]
  obtain ⟨φ, mem, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq k (Set.range ev)
  choose q hq using mem
  have cd : finrank k (Submodule.span k (Set.range ev)) = Fintype.card σ := by rw [top, finrank_top, Subspace.dual_finrank_eq]; omega
  let e : σ ≃ Fin (finrank k (Submodule.span k (Set.range ev))) := (Fintype.equivFin σ).trans (finCongr cd.symm)
  let P : LinearMap.range f →ₗ[k] σ → k := LinearMap.pi fun i => ev (q (e i))
  have inj : Function.Injective P := (injective_iff_map_eq_zero P).2 fun v hv => (Module.forall_dual_apply_eq_zero_iff k v).1 fun φ' => by
    have : φ' ∈ Submodule.span k (Set.range φ) := by rw [sp, top]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun φ' _ => φ' v = 0) ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) this
    rintro _ ⟨j, rfl⟩
    simpa [P, hq] using congrFun hv (e.symm j)
  have su : Function.Surjective P := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [finrank_fintype_fun_eq_card]; omega)).1 inj
  choose v hv using fun j => su (fun i => if i = j then (1 : k) else 0)
  choose y hy using fun j => (v j).2
  refine ⟨fun i => q (e i), y, fun j i => ?_, fun z h => ?_⟩
  · exact (congrFun (hy j) _).trans (congrFun (hv j) i)
  · exact congrArg Subtype.val (inj (a₁ := ⟨f z, z, rfl⟩) (a₂ := 0) (funext fun i => by simpa [P, ev] using h i))

theorem exists_minors {Γ ν X τ σ : Type} [Fintype τ] [Fintype σ] (S : Subalgebra k (X → k)) (u : X → τ → Γ → ν → k)
    (hu : ∀ j g i, (fun x => u x j g i) ∈ S) (x₀ : X) (Z : Submodule k (Γ → ν → k)) [FiniteDimensional k Z]
    (le : ∀ j, u x₀ j ∈ Z) (li : LinearIndependent k (u x₀)) (rk : finrank k Z = Fintype.card τ + Fintype.card σ) :
    ∃ (s : Finset (Γ × ν)) (h : X → σ → MC.Form Γ ν k), (∀ x i, (h x i).support ⊆ s) ∧ (∀ i a, (fun x => h x i a) ∈ S) ∧
      (∀ x j i, (h x i).val (u x j) = 0) ∧ (∃ y : σ → Γ → ν → k, (∀ j, y j ∈ Z) ∧ (Matrix.of fun i j => (h x₀ i).val (y j)).det ≠ 0) ∧
      ∀ z ∈ Z, (∀ i, (h x₀ i).val z = 0) → z ∈ Submodule.span k (Set.range (u x₀)) := by
  let flat : (Γ → ν → k) →ₗ[k] Γ × ν → k := LinearMap.pi fun q => (LinearMap.proj (R := k) (φ := fun _ : ν => k) q.2).comp (LinearMap.proj (R := k) (φ := fun _ : Γ => ν → k) q.1)
  have flat0 (z) (h : flat z = 0) : z = 0 := funext₂ fun g i => congrFun h (g, i)
  let E := flat ∘ₗ Fintype.linearCombination k (u x₀)
  have kerE : LinearMap.ker E = ⊥ := LinearMap.ker_eq_bot'.2 fun a h =>
    funext (Fintype.linearIndependent_iff.1 li a ((Fintype.linearCombination_apply (R := k) (u x₀) a).symm.trans (flat0 _ h)))
  obtain ⟨b, -, -, hb⟩ := exists_points E (σ := τ) (by rw [kerE, finrank_bot, finrank_fintype_fun_eq_card, add_zero])
  let M : X → Matrix τ τ k := fun x => .of fun j l => u x j (b l).1 (b l).2
  have det0 : (M x₀).det ≠ 0 := fun h => by
    obtain ⟨a, a0, ha⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    refine a0 (LinearMap.ker_eq_bot'.1 kerE a (hb a fun l => ?_))
    simpa [E, flat, Fintype.linearCombination_apply, Finset.sum_apply, Matrix.vecMul, dotProduct, M] using congrFun ha l
  let F : X → Γ × ν → MC.Form Γ ν k := fun x q =>
    Finsupp.single q (M x).det - ∑ l, Finsupp.single (b l) (((M x).adjugate *ᵥ fun j => u x j q.1 q.2) l)
  have lin (z : Γ → ν → k) (c : MC.Form Γ ν k) : c.val z = Finsupp.linearCombination k (fun a => z a.1 a.2) c := rfl
  have val (x q z) : (F x q).val z = (M x).det * z q.1 q.2 - ∑ l, ((M x).adjugate *ᵥ fun j => u x j q.1 q.2) l * z (b l).1 (b l).2 := by
    simp [lin, F, map_sub, map_sum]
  have kill (x j q) : (F x q).val (u x j) = 0 := by
    have := congrFun (Matrix.mulVec_mulVec (fun j => u x j q.1 q.2) (M x) (M x).adjugate) j
    rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    rw [val, sub_eq_zero]
    simpa [Matrix.mulVec, dotProduct, M, mul_comm] using this.symm
  let G : Z →ₗ[k] Γ × ν → k :=
    { toFun z q := (F x₀ q).val z.1
      map_add' a b := funext fun q => by simp [val, mul_add, Finset.sum_add_distrib]; ring
      map_smul' a z := funext fun q => by simp [val, Finset.mul_sum, mul_sub, mul_left_comm] }
  have ker (z : Z) : G z = 0 ↔ z.1 ∈ Submodule.span k (Set.range (u x₀)) := by
    constructor
    · intro h
      let c : τ → k := (fun l => z.1 (b l).1 (b l).2) ᵥ* (M x₀)⁻¹
      have hc : c ᵥ* M x₀ = fun l => z.1 (b l).1 (b l).2 := by
        simp [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det0)]
      have hb' (l) : (z.1 - ∑ j, c j • u x₀ j) (b l).1 (b l).2 = 0 := by
        rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero, ← congrFun hc l]; simp [Matrix.vecMul, dotProduct, M, Finset.sum_apply]
      have h0 : z.1 - ∑ j, c j • u x₀ j = 0 := funext₂ fun g i => by
        have h1 : (F x₀ (g, i)).val z.1 = 0 := congrFun h (g, i)
        have h2 : (F x₀ (g, i)).val (∑ j, c j • u x₀ j) = 0 := by
          have k0 (j) := kill x₀ j (g, i)
          simp only [val] at k0 ⊢
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j _ => by
            have := congrArg (c j * ·) (k0 j)
            simpa [mul_sub, Finset.mul_sum, mul_left_comm] using this
        have h3 : (F x₀ (g, i)).val (z.1 - ∑ j, c j • u x₀ j) = 0 := by
          simp only [val, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib] at h1 h2 ⊢
          linear_combination h1 - h2
        rw [val] at h3
        simpa [hb', det0] using h3
      rw [sub_eq_zero] at h0
      rw [h0]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · intro h
      have hz : ∀ q, (F x₀ q).val z.1 = 0 := fun q => by
        refine Submodule.span_induction (p := fun v _ => (F x₀ q).val v = 0) (by rintro _ ⟨j, rfl⟩; exact kill x₀ j q) (by simp [val]) ?_ ?_ h
        · intro a b _ _ ha hb
          simp only [val, Pi.add_apply, mul_add, Finset.sum_add_distrib] at ha hb ⊢
          linear_combination ha + hb
        · intro c a _ ha
          simp only [val, Pi.smul_apply, smul_eq_mul] at ha ⊢
          simp only [mul_left_comm _ c, ← Finset.mul_sum, ← mul_sub, ha, mul_zero]
      exact funext hz
  have kd : finrank k (LinearMap.ker G) = Fintype.card τ := by
    have e : (LinearMap.ker G).map Z.subtype = Submodule.span k (Set.range (u x₀)) := by
      ext v
      refine ⟨?_, fun h => ⟨⟨v, Submodule.span_le.2 (Set.range_subset_iff.2 le) h⟩, (ker _).2 h, rfl⟩⟩
      rintro ⟨z, hz, rfl⟩; exact (ker z).1 hz
    rw [← Submodule.finrank_map_subtype_eq, e, finrank_span_eq_card li]
  obtain ⟨q, y, hy, hq⟩ := exists_points G (σ := σ) (by rw [kd, rk, add_comm])
  refine ⟨Finset.univ.image q ∪ Finset.univ.image b, fun x i => F x (q i), fun x i => ?_, fun i a => ?_, fun x j i => kill x j _,
    ⟨fun j => (y j).1, fun j => (y j).2, ?_⟩, fun z hz h => (ker ⟨z, hz⟩).1 (hq _ h)⟩
  · intro a ha
    by_contra hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at hn
    exact Finsupp.mem_support_iff.1 ha (by simp [F, hn.1, hn.2])
  · have hM (j l) : (fun x => M x j l) ∈ S := hu j _ _
    let Mh : Matrix τ τ S := .of fun j l => ⟨_, hM j l⟩
    let ev : X → S →+* k := fun x => (Pi.evalRingHom _ x).comp S.subtype
    have hm (x) : Mh.map (ev x) = M x := rfl
    let vh : τ → S := fun j => ⟨_, hu j (q i).1 (q i).2⟩
    have : (fun x => F x (q i) a) = ((if q i = a then Mh.det else 0) - ∑ l, if b l = a then (Mh.adjugate *ᵥ vh) l else 0 : S).1 := by
      funext x
      have evv : ∀ e : S, e.1 x = ev x e := fun _ => rfl
      rw [evv]
      rw [map_sub, map_sum]
      simp only [F, Finsupp.sub_apply, Finsupp.finsetSum_apply, Finsupp.single_apply, apply_ite (ev x), map_zero, RingHom.map_det, RingHom.map_mulVec,
        RingHom.mapMatrix_apply]
      rw [← RingHom.mapMatrix_apply (ev x) Mh.adjugate, RingHom.map_adjugate, RingHom.mapMatrix_apply, hm]
      rfl
    rw [this]; exact Subtype.prop _
  · have : (Matrix.of fun i j => (F x₀ (q i)).val (y j).1) = 1 := Matrix.ext fun i j => (hy j i).trans (Matrix.one_apply).symm
    rw [this]; simp

end minors
end ArtinAllFieldsProofs.CochainLinearForms.CramerAux
