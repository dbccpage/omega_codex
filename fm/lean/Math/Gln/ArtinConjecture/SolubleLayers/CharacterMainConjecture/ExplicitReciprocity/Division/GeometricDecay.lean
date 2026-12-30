import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Division.Remainder
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.Div
open Disc
variable {p : ℕ} [hp : Fact p.Prime] {ι κ σ X Y : Type} [Fintype ι] [Fintype κ]
  {D : Disc p ι X} {g g' : X → ℂ_[p]} {P : ι → X → ℂ_[p]} {f : σ → X → ℂ_[p]} {α β : M p ι}

theorem mul_mon (b : ι → PInvertedNaturals p) (α : M p ι) (a : Pole p ι) : D.mul (D.mon b) α a = α (a.add b) := by
  rw [← (hasSum_mul (mon_mem b) α a).tsum_eq]; simp [coeff_mon]

theorem mul_eq (h : ∀ a, HasSum (fun b => D.coeff g b * α (a.add b)) (β a)) : D.mul g α = β := by
  unfold Disc.mul
  simp_rw [fun a => (h a).tsum_eq]
  exact DFunLike.coe_injective (M.ofFun_apply β.tendsto)

@[simp] theorem mul_nil (g : X → ℂ_[p]) : D.mul g 0 = 0 := mul_eq fun a => by simp
@[simp] theorem nil_mul (α : M p ι) : D.mul 0 α = 0 := (Disc.mul_const 0 α).trans (zero_smul _ _)
@[simp] theorem unit_mul (α : M p ι) : D.mul 1 α = α := (Disc.mul_const 1 α).trans (one_smul _ _)

variable (D) in
def Dec (α : M p ι) : Prop := ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ B, 0 ≤ B ∧ ∀ b, ‖D.mul (D.mon b) α‖ ≤ ρ ^ deg b * B

theorem dec (h : D.IsFin α) : Dec D α := by
  obtain ⟨P, h, h0⟩ := h
  obtain ⟨n, hn, H⟩ := div_mon (R := padicComplexIntegers₄ p) h h.1
  obtain ⟨ρ, r0, r1, hρ⟩ := hn _ (p_pos (p := p)) p_lt
  refine ⟨ρ, r0, r1, ‖α‖ / ‖(p : ℂ_[p])‖, by positivity, fun b => ?_⟩
  obtain ⟨u, hu, q, hq, e, -⟩ := H b
  obtain ⟨L, hL⟩ := D.exists_mulHom
  have hu' := smul_mem (pow_mem (natCast_mem (padicComplexIntegers₄ p) p) (n b)) hu
  have e' : (⟨D.mon b, mon_mem b⟩ : D.int) = ⟨_, hu'⟩ + ∑ i, (⟨q i, hq i⟩ * ⟨P i, h.1 i⟩ : D.int) := by
    ext x; simpa using e x
  have h1 := congrArg L e'
  simp only [map_add, map_sum, map_mul] at h1
  have h2 : D.mul (D.mon b) α = D.mul ((p : ℂ_[p]) ^ n b • u) α := by simpa [hL, h0] using DFunLike.congr_fun h1 α
  rw [h2]
  refine (Disc.norm_mul_le (mem_hol hu') (fun x => norm_mul_le_of_le ((norm_pow _ _).trans_le (hρ b)) (le_one hu x)) α).trans_eq ?_
  ring

omit [Fintype ι] in
theorem hasSum_apply {v : σ → M p ι} (h : HasSum v α) (a : Pole p ι) : HasSum (v · a) (α a) :=
  h.map (AddMonoidHom.mk' (fun α : M p ι => α a) fun _ _ => rfl)
    (AddMonoidHomClass.continuous_of_bound _ 1 fun β => by simpa using M.norm_le_iff.1 (le_refl ‖β‖) a)

theorem tendsto_prod {τ : Type} {u : σ → ℝ} {v : τ → ℝ} (hu : Tendsto u cofinite (𝓝 0)) (hv : Tendsto v cofinite (𝓝 0)) :
    Tendsto (fun s : σ × τ => u s.1 * v s.2) cofinite (𝓝 0) := tendsto_mul_cofinite_nhds_zero hu hv

namespace Dec
theorem hasSum_mon (h : Dec D α) (hg : g ∈ D.hol) : HasSum (fun b => D.coeff g b • D.mul (D.mon b) α) (D.mul g α) := by
  obtain ⟨ρ, r0, r1, B, -, hB⟩ := h
  have := ((isSeries_coeff hg).conv ρ r0 r1).mul_const B
  rw [MulZeroClass.zero_mul] at this
  obtain ⟨β, hβ⟩ : Summable fun b => D.coeff g b • D.mul (D.mon b) α :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (squeeze_zero_norm (fun b => by rw [norm_smul, mul_assoc]; gcongr; exact hB b) this)
  rwa [mul_eq (g := g) (β := β) fun a => by simpa [mul_mon] using hasSum_apply hβ a]

theorem hasSum (h : Dec D α) (hg : g ∈ D.hol) (a : Pole p ι) :
    HasSum (fun b => D.coeff g b * α (a.add b)) (D.mul g α a) := by
  simpa [mul_mon] using hasSum_apply (h.hasSum_mon hg) a

theorem norm_mul_le (h : Dec D α) :
    ∃ ρ < 1, ∃ B, ∀ g ∈ D.hol, ∀ ε, (∀ x, D.rad x ≤ ρ → ‖g x‖ ≤ ε) → ‖D.mul g α‖ ≤ B * ε := by
  obtain ⟨ρ, r0, r1, B, B0, hB⟩ := id h
  refine ⟨ρ, r1, B, fun g hg ε hε => ?_⟩
  rw [← (h.hasSum_mon hg).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun b => ?_
  grw [norm_smul, hB b, ← (norm_le_iff_on hg r0 r1).1 hε b]
  exact le_of_eq (by ring)

protected theorem mul_add (h : Dec D α) (h' : Dec D β) (hg : g ∈ D.hol) : D.mul g (α + β) = D.mul g α + D.mul g β :=
  mul_eq fun a => by simpa [_root_.mul_add] using (h.hasSum hg a).add (h'.hasSum hg a)

protected theorem add_mul (h : Dec D α) (hg : g ∈ D.hol) (hg' : g' ∈ D.hol) : D.mul (g + g') α = D.mul g α + D.mul g' α :=
  mul_eq fun a => by simpa [coeff_add hg hg', _root_.add_mul] using (h.hasSum hg a).add (h.hasSum hg' a)

protected theorem smul_mul (h : Dec D α) (c : ℂ_[p]) (hg : g ∈ D.hol) : D.mul (c • g) α = c • D.mul g α :=
  mul_eq fun a => by simpa [coeff_smul c hg, mul_assoc] using (h.hasSum hg a).mul_left c

protected theorem mul_mul (h : Dec D α) (hg : g ∈ D.hol) (hg' : g' ∈ D.hol) : D.mul (g * g') α = D.mul g (D.mul g' α) := by
  refine (mul_eq fun a => ?_).symm
  obtain ⟨ρ, r0, r1, B, -, hB⟩ := id h
  have := (tendsto_prod ((isSeries_coeff hg).conv ρ r0 r1) ((isSeries_coeff hg').conv ρ r0 r1)).mul_const B
  rw [MulZeroClass.zero_mul] at this
  let F (b : (ι → PInvertedNaturals p) × (ι → PInvertedNaturals p)) := D.coeff g b.1 * D.coeff g' b.2 * α (a.add (b.1 + b.2))
  obtain ⟨s, hs⟩ : Summable F := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| squeeze_zero_norm (fun b => by
    have h1 := M.norm_le_iff.1 (hB (b.1 + b.2)) a
    rw [mul_mon, show deg (b.1 + b.2) = deg b.1 + deg b.2 by simp [deg, Finset.sum_add_distrib], Real.rpow_add r0] at h1
    refine (norm_mul_le_of_le (norm_mul _ _).le h1).trans_eq ?_
    ring) this
  have e : D.mul (g * g') α a = s := (h.hasSum (mul_mem hg hg') a).unique <|
    (hs.tsum_fiberwise fun b => b.1 + b.2).congr_fun fun c => by
      rw [tsum_subtype, ← ((coeff_mul hg hg' c).mul_right _).tsum_eq]
      refine tsum_congr fun b => ?_
      by_cases e : b.1 + b.2 = c <;> simp [e, F]
  rw [e]
  exact hs.prod_fiberwise fun b => ((h.hasSum hg' (a.add b)).mul_left _).congr_fun fun c => by
    simp [F, Pole.add, add_assoc, mul_assoc]

theorem comm (h : Dec D α) (hg : g ∈ D.hol) (hg' : g' ∈ D.hol) : D.mul g (D.mul g' α) = D.mul g' (D.mul g α) := by
  rw [← h.mul_mul hg hg', _root_.mul_comm, h.mul_mul hg' hg]

variable [Fintype σ]
theorem kill (h : Dec D α) (hf : ∀ i, f i ∈ D.hol) (h0 : ∀ i, D.mul (f i) α = 0) (hg : g ∈ D.ideal f) : D.mul g α = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact h0 i
  | zero => simp
  | add u v hu hv eu ev => rw [h.add_mul (hol_of_ideal hf hu) (hol_of_ideal hf hv), eu, ev, add_zero]
  | smul a u hu eu => exact (h.mul_mul a.2 (hol_of_ideal hf hu)).trans (by simp [eu])

theorem congr (h : Dec D α) (hf : ∀ i, f i ∈ D.hol) (h0 : ∀ i, D.mul (f i) α = 0) (hg' : g' ∈ D.hol)
    (e : g - g' ∈ D.ideal f) : D.mul g α = D.mul g' α := by
  simpa [h.kill hf h0 e] using h.add_mul (hol_of_ideal hf e) hg'
end Dec

theorem sys_hol (h : D.IsSys P) (i : ι) : P i ∈ D.hol := mem_hol (h.1 i)

theorem mulVec_mem {A : Matrix ι ι (X → ℂ_[p])} (hA : ∀ i j, A i j ∈ D.hol) (i : ι) : A.mulVec P i ∈ D.ideal P :=
  mem_ideal.2 ⟨A i, hA i, rfl⟩

theorem fin_add (h : D.IsFin α) (h' : D.IsFin β) : D.IsFin (α + β) := by
  obtain ⟨P, hP, h0⟩ := id h
  obtain ⟨Q, hQ, h0'⟩ := id h'
  obtain ⟨A, B, hA, hB, e, hS⟩ := hP.exists_le hQ
  refine ⟨_, hS, fun i => ?_⟩
  rw [(dec h).mul_add (dec h') (sys_hol hS i), (dec h).kill (sys_hol hP) h0 (mulVec_mem (fun i j => mem_hol (hA i j)) i), e,
    (dec h').kill (sys_hol hQ) h0' (mulVec_mem (fun i j => mem_hol (hB i j)) i), add_zero]

theorem fin_mul (h : D.IsFin α) (hg : g ∈ D.hol) : D.IsFin (D.mul g α) := by
  obtain ⟨P, hP, h0⟩ := id h
  exact ⟨P, hP, fun i => by rw [(dec h).comm (sys_hol hP i) hg, h0, mul_nil]⟩

theorem ideal_comp [Fintype σ] {E : Disc p κ Y} {φ : Y → X} (hφ : E.IsMor D ⊤ φ) (h : g ∈ D.ideal f) :
    g ∘ φ ∈ E.ideal (f · ∘ φ) := by
  obtain ⟨q, hq, rfl⟩ := mem_ideal.1 h
  exact mem_ideal.2 ⟨(q · ∘ φ), fun i => hφ.comp_mem (hq i), by ext; simp⟩

local instance instNonarchimedeanRingPadicComplex : NonarchimedeanRing ℂ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩

theorem coeff_prod {E : Disc p κ Y} {g' : Y → ℂ_[p]} (hg : g ∈ D.hol) (hg' : g' ∈ E.hol) :
    (D.prod E).coeff (fun x => g x.1 * g' x.2) = fun b => D.coeff g (b ∘ .inl) * E.coeff g' (b ∘ .inr) := by
  let e := Equiv.sumArrowEquivProdArrow ι κ (PInvertedNaturals p)
  have he (b) : e b = (b ∘ .inl, b ∘ .inr) := rfl
  refine IsSeries.coeff_eq ⟨fun ρ r0 r1 => ?_, fun x => ?_⟩
  · refine ((tendsto_prod ((isSeries_coeff hg).conv ρ r0 r1) ((isSeries_coeff hg').conv ρ r0 r1)).comp
      e.injective.tendsto_cofinite).congr fun b => ?_
    simp only [Function.comp_apply, he, deg, Fintype.sum_sum_type, Real.rpow_add r0, norm_mul]; ring
  · refine (e.hasSum_iff.2 (((isSeries_coeff hg).sum x.1).mul_of_nonarchimedean ((isSeries_coeff hg').sum x.2))).congr_fun fun b => ?_
    simp only [Function.comp_apply, he, mon, Fintype.prod_sum_type, Disc.prod, Sum.elim_inl, Sum.elim_inr]; ring

theorem Dec.mul_tmul {E : Disc p κ Y} {g' : Y → ℂ_[p]} {β : M p κ} (h : Dec D α) (h' : Dec E β) (hg : g ∈ D.hol)
    (hg' : g' ∈ E.hol) : (D.prod E).mul (fun x => g x.1 * g' x.2) (α.tmul β) = (D.mul g α).tmul (E.mul g' β) := by
  refine mul_eq fun a => ?_
  rw [M.tmul_apply, coeff_prod hg hg']
  refine ((Equiv.sumArrowEquivProdArrow ι κ (PInvertedNaturals p)).hasSum_iff.2
    ((h.hasSum hg _).mul_of_nonarchimedean (h'.hasSum hg' _))).congr_fun fun b => ?_
  rw [M.tmul_apply, mul_mul_mul_comm]; rfl

variable [DecidableEq ι]

theorem fin_pull {E : Disc p ι Y} {φ : Y → X} (h : D.IsFin α) (hφ : E.IsAdic D φ) : E.IsFin (E.pull D φ α) := by
  obtain ⟨P, hP, h0⟩ := h
  exact ⟨_, hφ.isSys hP, fun i => by rw [← hφ.pull_mul (hP.1 i), h0, map_zero]⟩

theorem pull_mul {E : Disc p ι Y} {φ : Y → X} (h : D.IsFin α) (hφ : E.IsAdic D φ) (hg : g ∈ D.hol) :
    E.pull D φ (D.mul g α) = E.mul (g ∘ φ) (E.pull D φ α) := by
  obtain ⟨P, hP, h0⟩ := id h
  obtain ⟨n, r, hr, e⟩ := exists_rem (R := padicComplexIntegers₄ p) hP hP.1 hg fun _ => exists_pow_mul_mem_integers₂ _
  have h' := dec (fin_pull h hφ)
  rw [← smul_right_inj (pow_ne_zero n (p_ne (p := p))), ← map_smul, ← (dec h).smul_mul _ hg, ← h'.smul_mul _ (hφ.1.comp_mem hg),
    (dec h).congr (sys_hol hP) h0 (mem_hol hr) e, hφ.pull_mul hr]
  exact (h'.congr (sys_hol (hφ.isSys hP)) (fun i => by rw [← hφ.pull_mul (hP.1 i), h0, map_zero])
    (hφ.1.comp_mem (mem_hol hr)) (ideal_comp hφ.1 e)).symm

theorem dec_inv (h : D.IsSys P) : Dec D (D.inv P) := dec ⟨P, h, h.mul_inv⟩

theorem inv_congr (h : D.IsSys P) (hg' : g' ∈ D.hol) (e : g - g' ∈ D.ideal P) : D.mul g (D.inv P) = D.mul g' (D.inv P) :=
  (dec_inv h).congr (sys_hol h) h.mul_inv hg' e

omit [Fintype κ] in
theorem det_mem {R : Subring ℂ_[p]} {A : Matrix ι ι (X → ℂ_[p])} (hA : ∀ i j, A i j ∈ D.holIn R) : A.det ∈ D.holIn R := by
  rw [Matrix.det_apply']
  exact sum_mem fun s _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hA _ _)

theorem exists_lift {T : Type} [CommRing T] {S : Subring T} {A : Matrix ι ι T} (hA : ∀ i j, A i j ∈ S) :
    ∃ B : Matrix ι ι S, (B.det : T) = A.det ∧ ∀ v i, (B.mulVec v i : T) = A.mulVec (fun j => v j) i :=
  ⟨.of fun i j => ⟨A i j, hA i j⟩, S.subtype.map_det _, fun v i => S.subtype.map_mulVec _ v i⟩

end ArtinSoluble.C.Rec.Div
