import Gln.GaussianModel.FiniteCovers.Converse.GlobalFlags.SubbundleProportion

noncomputable section
namespace FiniteCoverTheory.Converse.Global
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Values Filter Topology MeasureTheory Set Real
open GaussianFoundations.Rules (IsOpenProfile mass comass)

variable {L : Lin} [World L] {Z Z' : Flow} {w N : ℕ} {β : ℝ}

structure IsStepFlag (β : ℝ) (N : ℕ) (g : ℕ → ℝ) (y : L.SubspaceFlag) : Prop where
  mono : StrictMono g
  mem {k} : k ≤ N → g k ∈ Icc (-β) β
  top : y (g 0) = ⊤
  bot : y (g N) = ⊥
  step (k) : ∀ τ ∈ Ioc (g k) (g (k + 1)), y τ = y (g (k + 1))
  mean : y.mean = 0
  neutral : y.In (Neutral ·)

theorem IsStepFlag.lawSupportedIn_of_isStepFlag {g} {y : L.SubspaceFlag} (h : IsStepFlag β N g y) : y.LawSupportedIn (Icc (-β) β) := lawSupportedIn_Icc_iff.2
  ⟨top_unique (h.top ▸ y.step_le (h.mem N.zero_le).1), fun _ l => bot_unique (h.bot ▸ y.step_le ((h.mem le_rfl).2.trans l.le))⟩

theorem IsStepFlag.mul_le_corank_inf_sup {g} {y : L.SubspaceFlag} (h : IsStepFlag β N g y) {K : ℕ → L.Sub Unit} {c : ℝ} (p : 0 ≤ c) (i : ∀ τ k, Indep (y τ) (K k))
    (r : ∀ k ≤ N, rk (K k) = 1 - c * (β - g k)) : c * β ≤ 1 - rk ((Finset.range N).inf fun k => y (g (k + 1)) ⊔ K k) := by
  have k : ∀ n ≤ N, c * (β - (β - g n) * rk (y (g n)) + surplus y (g n)) ≤ 1 - rk ((Finset.range n).inf fun k => y (g (k + 1)) ⊔ K k) := by
    intro n l
    induction n with
    | zero => simp [h.top, surplus_of_le (lawSupportedIn_Ici_iff.2 h.top), h.mean]
    | succ n ih =>
      have a : y (g n) ≤ (Finset.range n).inf fun k => y (g (k + 1)) ⊔ K k :=
        Finset.le_inf fun k m => le_sup_of_le_left (y.step_le (h.mono.monotone (by simpa using m)))
      have lt := h.mono n.lt_succ_self
      have b := excess_mono₃ a (le_refl (y (g (n + 1)) ⊔ K n))
      have e τ : rk (y τ ⊔ K n) = 1 - (1 - rk (y τ)) * (c * (β - g n)) := by
        have := rk_sup_add_inf (y τ) (K n); rw [(i τ n).rk_inf, r n (by lia)] at this; linarith
      rw [exc, ← sup_assoc, sup_eq_left.2 (y.step_le lt.le), e, e, excess_eq_rank_sub_rank_inf₂] at b
      rw [Finset.range_add_one, Finset.inf_insert, inf_comm]
      linarith [ih (by lia), mul_le_mul_of_nonneg_left (le_surplus_sub y lt.le) p]
  grw [← k N le_rfl, h.bot, ← surplus_nonneg]; simp

variable (L Z) in
structure Board where
  I : Type
  [fintype : Fintype I]
  U : I → Set Z
  mark : I → L.SubspaceFlag
  (a b β μ : ℝ)
  N : ℕ
  g : I → ℕ → ℝ
  stairs (i) : IsStepFlag β N (g i) (mark i)
  one_le : 1 ≤ b - a
  β_pos : 0 < β
  μ_pos : 0 < μ
  narrow : β * μ * (b - a) < 1 / 2
  isOpen (i) : IsOpen (U i)
  disjoint : Pairwise fun i j => Disjoint (U i) (U j)
  subset (i) : U i ⊆ Z.pos ⁻¹' Ioo a b
  full : ∀ᵐ z, Z.pos z ∈ Icc a b → ∃ i, z ∈ U i

theorem slab_pos_iff_mem {h : ℝ} (p : 0 < h) {U : Set Z} {z} : 0 < constIndicatorProfile h U z ↔ z ∈ U := by by_cases m : z ∈ U <;> simp [constIndicatorProfile, m, p]

theorem mass_slab' (h : ℝ) {U : Set Z} (o : IsOpen U) : mass (constIndicatorProfile h U) = volume.real U * h := integral_indicator_const _ o.measurableSet

theorem slab_eq_smul_slab_one (h : ℝ) (U : Set Z) : constIndicatorProfile h U = h • constIndicatorProfile 1 U := by ext z; by_cases m : z ∈ U <;> simp [constIndicatorProfile, m]

theorem sum_volume {I : Type} [Fintype I] {U : I → Set Z} {a b : ℝ} (l : a ≤ b) (o : ∀ i, IsOpen (U i)) (d : Pairwise fun i j => Disjoint (U i) (U j))
    (s : ∀ i, U i ⊆ Z.pos ⁻¹' Ioo a b) (f : ∀ᵐ z, Z.pos z ∈ Icc a b → ∃ i, z ∈ U i) : ∑ i, volume.real (U i) = b - a := by
  have c : IsPartition (constIndicatorProfile 1 (Z.pos ⁻¹' Ioo a b)) .univ U := ⟨o, fun _ _ _ _ n => d n, f.mono fun z k n => by
    simpa using k (Ioo_subset_Icc_self (mem_of_indicator_ne_zero (s := Z.pos ⁻¹' Ioo a b) n))⟩
  have := c.sum_mass (isOpenProfile_slab_preimage_Ioo zero_le_one a b).profile.integrable
  rw [Values.mass_constIndicatorProfile_preimage _ measurableSet_Ioo, volume_real_Ioo_of_le l, mul_one] at this
  refine (Finset.sum_congr rfl fun i _ => ?_).trans this
  rw [constIndicatorProfile, indicator_indicator, inter_eq_left.2 (s i), ← constIndicatorProfile, mass_slab' _ (o i), mul_one]

namespace Board
attribute [instance] fintype
variable (B : Board L Z)

abbrev ψ (i : B.I) : Z → ℝ := constIndicatorProfile B.μ (B.U i)

def top : ℝ := B.β * B.μ * (B.b - B.a)

theorem top_pos : 0 < B.top := mul_pos (mul_pos B.β_pos B.μ_pos) (one_pos.trans_le B.one_le)

theorem top_lt : B.top < 1 / 2 := B.narrow

theorem isOpen_ψ (i) : IsOpenProfile (B.ψ i) :=
  Local.isOpenProfile_constIndicatorProfile_Icc B.μ_pos.le (B.isOpen i) ((B.subset i).trans (preimage_mono Ioo_subset_Icc_self))

theorem sum_mass : ∑ i, mass (B.ψ i) = B.μ * (B.b - B.a) := by
  simp only [mass_slab' _ (B.isOpen _)]
  rw [← Finset.sum_mul, sum_volume (by linarith [B.one_le]) B.isOpen B.disjoint B.subset B.full, mul_comm]

def poly (K : (Z → ℝ) → L.Sub Unit) : L.Sub Unit :=
  Finset.univ.inf fun i => (Finset.range B.N).inf fun k => B.mark i (B.g i (k + 1)) ⊔ K ((B.β - B.g i k) • B.ψ i)

abbrev comap (f : Onto Z' Z) : Board L Z' := { B with
  U i := f ⁻¹' B.U i
  isOpen i := (B.isOpen i).preimage f.hom.continuous
  disjoint _ _ n := (B.disjoint n).preimage f
  subset i z m := by simpa [f.pos_hom] using B.subset i m
  full := (f.measurePreserving.quasiMeasurePreserving.ae B.full).mono fun z h => f.pos_hom z ▸ h }

theorem poly_comap (f : Onto Z' Z) {K K'} (e : ∀ ψ, K' (ψ ∘ f) = K ψ) : (B.comap f).poly K' = B.poly K := by simp only [poly, ← e]; rfl

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

structure Fits (C : Motives.Curve D Z) : Prop where
  finite (i) : C.energy (B.ψ i) ≠ ⊤
  on (i) : (B.mark i).In (On C.sitesᶜ ·)
  isPart (p U) : MeasurableSet U → IsPart D p {v | C.frob (p, v) ∈ U}

namespace Fits
variable {B} {C : Motives.Curve D Z} (h : B.Fits C) (n : 0 < w)

abbrev back : Background C w where
  I := B.I
  bound := B.β
  ψ := B.ψ
  mark := B.mark
  height := 0
  bound_pos := B.β_pos
  profiles := ⟨B.isOpen_ψ, h.finite, fun a b => B.disjoint.eq (not_disjoint_iff.2 ⟨_, (slab_pos_iff_mem B.μ_pos).1 a, (slab_pos_iff_mem B.μ_pos).1 b⟩)⟩
  isMark i := ⟨(B.stairs i).lawSupportedIn_of_isStepFlag, (B.stairs i).mean, h.on i⟩
  ht_mark i τ := ⟨((B.stairs i).neutral τ).1, ((B.stairs i).neutral τ).2.le⟩
  wide := by rw [B.sum_mass]; linarith [B.narrow, show (1 : ℝ) ≤ w from mod_cast n]

@[simp] theorem top_eq : (h.back n).top = B.top := (congrArg (B.β * ·) B.sum_mass).trans (mul_assoc ..).symm

theorem sections_eq : (h.back n).sections = B.poly (C.K w) := by
  have S := (h.back n).isSections
  have w0 : (0 : ℝ) < w := mod_cast n
  have β0 := B.β_pos
  have r i {τ} (m : τ ∈ Icc (-B.β) B.β) : rk (C.K w ((B.β - τ) • B.ψ i)) = 1 - mass (B.ψ i) / w * (B.β - τ) :=
    (C.K_smul (B.isOpen_ψ i) (h.finite i) (b := 2 * B.β) (by grind) ((h.back n).mass_lt i)).2.2
  have anti i {σ τ} (m : -B.β ≤ σ) (l : σ ≤ τ) (k : τ ≤ B.β) : C.K w ((B.β - σ) • B.ψ i) ≤ C.K w ((B.β - τ) • B.ψ i) :=
    C.K_anti ((B.isOpen_ψ i).smul (by linarith)) ((B.isOpen_ψ i).smul (by linarith)) ((h.back n).mass_smul_lt i (by dsimp only; linarith))
      (smul_le_smul_of_nonneg_right (by linarith) (B.isOpen_ψ i).1)
  refine eq_of_le_of_rk_le (Finset.le_inf fun i _ => Finset.le_inf fun k m => ?_) ?_
  · rw [Finset.mem_range] at m
    have a := (B.stairs i).mem m.le; have b := (B.stairs i).mem (k := k + 1) m
    have : ∀ τ ∈ Ioc (B.g i k) (B.g i (k + 1)), exc (h.back n).sections (B.mark i (B.g i (k + 1)) ⊔ C.K w ((B.β - B.g i k) • B.ψ i)) ≤
        mass (B.ψ i) / w * (τ - B.g i k) := fun τ t => by
      have c : τ ∈ Icc (-B.β) B.β := ⟨a.1.trans t.1.le, t.2.trans b.2⟩
      grw [excess_mono₃ (S.le i τ c) le_rfl, excess_sup_sup]
      dsimp only
      rw [(B.stairs i).step k τ t, excess_self₃, excess_of_ge₂ (anti i a.1 t.1.le c.2), r i a, r i c]; linarith
    refine excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ?_)
    simpa only [sub_self, mul_zero] using ge_of_tendsto (x := 𝓝[>] B.g i k) (ContinuousAt.continuousWithinAt (by fun_prop))
      (eventually_of_mem (Ioc_mem_nhdsGT ((B.stairs i).mono k.lt_succ_self)) this)
  have p : 0 < B.β - -B.β := by linarith
  have P : C.Profiles fun i => (B.β - -B.β) • B.ψ i := ⟨fun i => (B.isOpen_ψ i).smul p.le,
    fun i => by rw [C.energy_const_smul (B.isOpen_ψ i) p]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h.finite i),
    fun a b => (h.back n).profiles.disjoint (pos_of_mul_pos_right a p.le) (pos_of_mul_pos_right b p.le)⟩
  have m : ∑ i, mass ((B.β - -B.β) • B.ψ i) < w := by
    simp only [Rules.mass_smul, ← Finset.mul_sum]; linarith [show 2 * (B.β * ∑ i, mass (B.ψ i)) < w from (h.back n).wide]
  have co (X : L.Sub Unit) : cork X = 1 - rk X := by simp [cork]
  have sp : FiniteCoverTheory.Splits (C.K w (∑ i, (B.β - -B.β) • B.ψ i)) .univ fun i => C.K w ((B.β - -B.β) • B.ψ i) :=
    ⟨fun i k => (P.K_sum m).trans_le (Finset.inf_le k), (P.K_sum m).symm, by
      simp only [co, P.one_sub_rank_eq_mass_div m]; rw [C.rk_K (P.isOpen_sum _) (P.mass_sum _ ▸ m), P.mass_sum, Finset.sum_div, sub_sub_cancel]⟩
  let X i := (Finset.range B.N).inf fun k => B.mark i (B.g i (k + 1)) ⊔ C.K w ((B.β - B.g i k) • B.ψ i)
  have le i : X i ⊔ C.K w ((B.β - -B.β) • B.ψ i) = X i := sup_eq_left.2 <| Finset.le_inf fun k m =>
    have a := (B.stairs i).mem (Finset.mem_range.1 m).le; le_sup_of_le_right (anti i le_rfl a.1 a.2)
  have e := sp.corank_glue₂ X
  simp only [glue, le, co] at e
  have k := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (B.stairs i).mul_le_corank_inf_sup (K := fun k => C.K w ((B.β - B.g i k) • B.ψ i))
    (div_nonneg (Rules.mass_nonneg (B.isOpen_ψ i).profile) w0.le) (fun τ _ => On.indep (h.on i τ) (C.on_K ..) disjoint_compl_left)
    fun k l => r i ((B.stairs i).mem l)
  rw [← e, ← Finset.sum_mul, ← Finset.sum_div, div_mul_eq_mul_div, div_le_iff₀ w0] at k
  refine le_of_mul_le_mul_left (le_trans ?_ S.le_rk) w0
  change w * rk (Finset.univ.inf X) ≤ w - B.β * ∑ i, mass (B.ψ i); linarith

end Fits
end Board
end FiniteCoverTheory.Converse.Global
