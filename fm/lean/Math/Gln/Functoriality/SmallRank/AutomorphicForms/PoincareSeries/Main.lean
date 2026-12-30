import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.PureTensorContourShift
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.UnipotentHaarMeasure
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n}
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {Γ : Subgroup H}
  {𝒩 : Set (Subgroup H)} {μ : Measure H} {D : Set H}
theorem eLp_star (f : H → ℂ) (μ : Measure H) : eLpNorm (star f) 2 μ = eLpNorm f 2 μ :=
  eLpNorm_star
theorem C2_star {φ : H → ℂ} (h : φ ∈ C2 Γ 𝒩 μ D) : star φ ∈ C2 Γ 𝒩 μ D := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.star, fun γ hγ g => by simp [h2 γ hγ g], h3.star, fun U hU ν E hq g => ?_⟩
  have := congrArg (starRingEnd ℂ) (h4 U hU ν E hq g)
  rwa [← integral_conj, map_zero] at this
def cj (σ : Submodule ℂ (H → ℂ)) : Submodule ℂ (H → ℂ) where
  carrier := {φ | star φ ∈ σ}
  zero_mem' := by simp
  add_mem' := fun a b => by simpa [star_add] using σ.add_mem a b
  smul_mem' := fun c φ a => by simpa [star_smul] using σ.smul_mem (star c) a
theorem mem_conjSubmodule₃ {σ : Submodule ℂ (H → ℂ)} {φ} : φ ∈ cj σ ↔ star φ ∈ σ := Iff.rfl
theorem conjSubmodule_conjSubmodule (σ : Submodule ℂ (H → ℂ)) : cj (cj σ) = σ := by ext; simp [mem_conjSubmodule₃]
theorem conjSubmodule_bot : cj (⊥ : Submodule ℂ (H → ℂ)) = ⊥ := by ext; simp [mem_conjSubmodule₃]
theorem closedInv_cj {σ} (h : ClosedInv Γ 𝒩 μ D σ) : ClosedInv Γ 𝒩 μ D (cj σ) := by
  refine ⟨fun φ hφ => star_star φ ▸ C2_star (h.1 hφ), fun g φ hφ => h.2.1 g _ hφ, fun φ hφ ha =>
    h.2.2 _ (C2_star hφ) fun ε hε => ?_⟩
  obtain ⟨φ', h1, h2⟩ := ha ε hε
  exact ⟨star φ', h1, by rwa [← star_sub, eLp_star]⟩
theorem cuspRep_cj {σ} (h : CuspRep Γ 𝒩 μ D σ) : CuspRep Γ 𝒩 μ D (cj σ) := by
  refine ⟨closedInv_cj h.1, fun e => h.2.1 (by rw [← conjSubmodule_conjSubmodule σ, e, conjSubmodule_bot]), fun σ' hle hc => ?_⟩
  rcases h.2.2 (cj σ') (fun φ hφ => by simpa [mem_conjSubmodule₃] using hle hφ) (closedInv_cj hc) with e | e
  · left; rw [← conjSubmodule_conjSubmodule σ', e, conjSubmodule_bot]
  · right; rw [← e, conjSubmodule_conjSubmodule]
theorem C2_sub [IsTopologicalGroup H] [BorelSpace H] [T2Space H] {A B : H → ℂ} (hA : A ∈ C2 Γ 𝒩 μ D)
    (hB : B ∈ C2 Γ 𝒩 μ D) : A - B ∈ C2 Γ 𝒩 μ D := by
  refine ⟨hA.1.sub hB.1, fun γ hγ g => by simp [hA.2.1 γ hγ g, hB.2.1 γ hγ g], hA.2.2.1.sub hB.2.2.1,
    fun U hU ν E hq g => ?_⟩
  obtain ⟨K, hK, hE⟩ := hq.2.2.2
  have := hq.1
  have i : ∀ f : H → ℂ, Continuous f → IntegrableOn (fun u : U => f (u.1 * g)) E ν := fun f hf =>
    ((hf.comp (continuous_subtype_val.mul continuous_const)).continuousOn.integrableOn_compact hK).mono_set hE
  simp only [Pi.sub_apply]
  rw [integral_sub (i A hA.1) (i B hB.1), hA.2.2.2 U hU ν E hq g, hB.2.2.2 U hU ν E hq g, sub_zero]
theorem pair_dense {μ : Measure H} {A φ : H → ℂ} (hA : MemLp A 2 μ) (hφ : MemLp φ 2 μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ φ', MemLp φ' 2 μ ∧ eLpNorm (φ - φ') 2 μ < ENNReal.ofReal ε ∧
      ∫ g, A g * φ' g ∂μ = 0) : ∫ g, A g * φ g ∂μ = 0 := by
  have key : ∀ f (hf : MemLp f 2 μ), ∫ g, A g * f g ∂μ = inner ℂ (hA.star.toLp _) (hf.toLp f) := fun f hf => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA.star.coeFn_toLp, hf.coeFn_toLp] with g h1 h2
    simp [h1, h2, mul_comm]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨φ', h1, h2, h3⟩ := h (ε / (‖hA.star.toLp _‖ + 1)) (by positivity)
  rw [key φ' h1] at h3
  rw [key φ hφ, ← sub_zero (inner ℂ _ _), ← h3, ← inner_sub_right, ← MemLp.toLp_sub, zero_add]
  refine (norm_inner_le_norm _ _).trans ?_
  have h4 : ‖(hφ.sub h1).toLp _‖ ≤ ε / (‖hA.star.toLp _‖ + 1) := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2.le
  rw [le_div_iff₀ (by positivity)] at h4
  nlinarith [norm_nonneg ((hφ.sub h1).toLp _)]
end abs
theorem app_smooth (t : TestVec σ0) {φ : GA F S0 n → ℂ} (h : IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ = φ}) :
    IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) (t.app φ) = t.app φ} := by
  have key : ∀ k : FiniteAdelicSymplecticGroup F S0 n, rt (1, k) φ = φ → rt (1, k) (t.app φ) = t.app φ := fun k hk => by
    ext g
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have e : g * (1, k) * (x, 1) = g * (x, 1) * (1, k) := by simp [mul_assoc]
    show t.mR x * φ (g * (1, k) * (x, 1)) = t.mR x * φ (g * (x, 1))
    rw [e]
    exact congrArg _ (congrFun hk (g * (x, 1)))
  have e : ∀ f : GA F S0 n → ℂ, {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) f = f} =
    ((stab f).comap (MonoidHom.inr (SAdicSymplecticGroup F S0 n) (FiniteAdelicSymplecticGroup F S0 n)) : Subgroup (FiniteAdelicSymplecticGroup F S0 n)) := fun _ => rfl
  rw [e] at h ⊢
  exact Subgroup.isOpen_mono key h
theorem t36 : GlobalZetaUnfoldingObligation := by
  intro F _ _ _ S0 n κ ψ m σ0 hn I b0 ℒ φ M pk hb gam de h34 wb h35 un hκ hL hN t fA fB Φ ς u Rp hς hu
    hA hB hΦ hR T' hZ
  obtain ⟨c, -, un⟩ := un hκ
  have hς' : b0 + 1 < ς := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  obtain ⟨a1, KA, a2⟩ := ell_line pk.hA (Or.inl rfl) hς'
  obtain ⟨b1, KB, b2⟩ := ell_line pk.hB (Or.inr rfl) hς'
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul] at a1 a2 b1 b2
  obtain ⟨c0, A0, -, hA0, eR⟩ := φ.realEpsilonEqExponential
  obtain ⟨g1, Cγ, k, g2⟩ := gam φ.LR φ.LRd c0 A0 ς (b0 + 1) hA0 hς'.le φ.reg.2.1 φ.reg.2.2
    fun j => (φ.reg.1.2 j).1
  rw [← funext eR] at g1 g2
  have iA := gauss_int ς hu a1 (C := KA) (k := 0) (by simpa using a2)
  have iB := gauss_int (-ς) hu (g1.measurable.mul b1) (C := Cγ * KB) (k := k) fun τ => by
    rw [Pi.mul_apply, norm_mul, mul_right_comm]
    exact mul_le_mul (g2 τ) (b2 τ) (norm_nonneg _) ((norm_nonneg _).trans (g2 τ))
  simp only [Pi.mul_apply, Complex.ofReal_neg, ← mul_assoc] at iB
  have CA := ((h35 hκ t _ 1 fA Φ ς Rp (Or.inl rfl) hς hA hΦ hR).2 _ iA).2
  have CB := ((h35 hκ t _ (-1) fB Φ ς Rp (Or.inr rfl) hς hB hΦ hR).2 _ iB).2
  have uA := fun φ => un t _ 1 fA Φ ς Rp _ φ (Or.inl rfl) hς hA hΦ hR iA
  have uB := fun φ => un t _ (-1) fB Φ ς Rp _ φ (Or.inr rfl) hς hB hΦ hR iB
  generalize poincareSeries Rp (wInt t M Φ fA 1 ς _) = A at CA uA
  generalize poincareSeries Rp (wInt t M Φ fB (-1) ς _) = B at CB uB
  have CC := C2_sub CA CB
  have key : ∀ σ, IsCusp m σ → ∀ f ∈ σ, ∫ g in m.D, (A - B) g * f g ∂m.μ = 0 := fun σ hσ f hf => by
    refine pair_dense CC.2.2.1 (hσ.1.1 hf).2.2.1 fun ε hε => ?_
    obtain ⟨f, hf, hbd, hsm, h1, -⟩ := de σ hσ f hf ∅ isCompact_empty ε hε
    have Cf := hσ.1.1 hf
    refine ⟨f, Cf.2.2.1, h1, ?_⟩
    simp only [Pi.sub_apply, sub_mul]
    refine (integral_sub (CA.2.2.1.integrable_mul Cf.2.2.1) (CB.2.2.1.integrable_mul Cf.2.2.1)).trans
      (sub_eq_zero.2 ?_)
    show ∫ g in m.D, A g * f g ∂m.μ = ∫ g in m.D, B g * f g ∂m.μ
    by_cases h0 : ∀ x, Wφ ψ m (t.app f) (1, x) = 0
    · rw [uA f Cf.1 hbd Cf.2.1 Empty (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (by simpa using h0),
        uB f Cf.1 hbd Cf.2.1 Empty (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (by simpa using h0)]
      simp
    obtain ⟨x, hx⟩ := not_forall.1 h0
    obtain ⟨s1, s2⟩ := h34 hκ t σ hσ f hf hbd
    have hG : Generic ψ m σ := ⟨_, hσ.1.2.1 (1, x) _ s1, by simpa [Wφ, rt] using hx⟩
    have hT : InT ψ m σ0 σ := ⟨hσ, hG, s2 fun e => hx (by simp [e, Wφ])⟩
    obtain ⟨𝒲, hC⟩ := I.flath σ hσ hG
    obtain ⟨N, a, w, e⟩ := Submodule.mem_span_set'.1 (hC.2.2 _ s1 (app_smooth t hsm) 1)
    choose W hW eW using fun i => (w i).2
    have p1 := fun i => (⟨fun v => And.intro ((hC.1 v).1.2.2.1 _ ((hW i).1 v)) ((wb σ 𝒲 hT hC _ (hW i)).1 v),
      (hW i).2,
      (wb σ 𝒲 hT hC _ (hW i)).2, fun v => (hC.1 v).2 _ ((hW i).1 v)⟩ : _ ∧ _ ∧ _ ∧ _)
    have p2 : ∀ x, Wφ ψ m (t.app f) (1, x) = ∑ i, a i * ∏ᶠ v, W i v (spMap (finiteAdeleEval v) x) := fun x => by
      have := congrFun e x
      simpa [eW] using this.symm
    rw [uA f Cf.1 hbd Cf.2.1 _ a W p1 p2, uB f Cf.1 hbd Cf.2.1 _ a W p1 p2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    choose R r1 r2 r3 r4 using fun v => hZ σ 𝒲 hT hC v _ ((hW i).1 v) (Φ v)
    simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul]
    refine pure36 pk hn hb hL hN hT hC (hA.2.mono fun v h => h.1) hς hu
      (ZA := fun v s => Zeta (M v) (W i v) (Φ v) (fA v s)) (ZB := fun v s => Zeta (M v) (W i v) (Φ v) (fB v s))
      r1 ?_ r3 r4
    filter_upwards [T'.eventually_cofinite_notMem, (hW i).2, hΦ] with v h1 h2 h3 using r2 v h1 h2 h3
  exact sub_eq_zero.1 (I.spec _ CC fun σ hσ f hf =>
    key _ (cuspRep_cj hσ) (star f) (by simpa [mem_conjSubmodule₃] using hf))
end SymplecticTransfer.AbstractUnfolding
end
end
section
namespace SymplecticTransfer
theorem tUnfold : SymplecticTransfer.TUnfold := AbstractUnfolding.tUnfold
theorem t36 : SymplecticTransfer.GlobalZetaUnfoldingObligation := AbstractUnfolding.t36
end SymplecticTransfer
end
