import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicCharacterModule.FiniteRank

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.B3axis

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
variable {H : Subgroup Γ} {c : Γ} {Z : Set Γ} {d : ℕ}

def av (b : Module.Basis (Fin d) ℤ_[p] (Lam p H c Z)) (h : Γ) : Fin d → ℤ_[p] :=
  fun i => (b i : Γ → ℤ_[p]) h

variable (b : Module.Basis (Fin d) ℤ_[p] (Lam p H c Z))

theorem av_mul₂ : ∀ x ∈ H, ∀ y ∈ H, av b (x * y) = av b x + av b y :=
  fun x hx y hy => funext fun i => (b i).2.1.hom x hx y hy

theorem continuousOn_av : ContinuousOn (av b) H := continuousOn_pi.2 fun i => (b i).2.1.cont

theorem av_conj_eq_neg : ∀ h ∈ H, av b (c * h * c⁻¹) = -av b h := fun h hh => funext fun i => (b i).2.1.inv h hh

theorem av_eq_zero_of_mem : ∀ z ∈ Z, av b z = 0 := fun z hz => funext fun i => (b i).2.1.zero z hz

theorem basisCharacterMap_one : av b 1 = 0 := funext fun i => (b i).2.1.one

theorem av_pow_eq_nsmul {h : Γ} (hh : h ∈ H) (n : ℕ) : av b (h ^ n) = n • av b h :=
  funext fun i => by simp only [av, Pi.smul_apply]; exact (b i).2.1.npow hh n

theorem eval_repr (l : Lam p H c Z) (h : Γ) : (l : Γ → ℤ_[p]) h = ∑ i, b.repr l i * av b h i := by
  have e := congrArg (fun x : Lam p H c Z => (x : Γ → ℤ_[p]) h) (b.sum_repr l)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at e
  exact e.symm

theorem modp (y : Fin d → ℤ_[p]) : ∃ h ∈ H, ∀ i, (p : ℤ_[p]) ∣ y i - av b h i := by
  classical
  let T : AddSubgroup (Fin d → ZMod p) :=
    { carrier := {v | ∃ h ∈ H, (fun i => PadicInt.toZMod (av b h i)) = v}
      zero_mem' := ⟨1, one_mem _, by funext i; simp [basisCharacterMap_one]⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, mul_mem hx hy, by funext i; simp [av_mul₂ b x hx y hy]⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x⁻¹, inv_mem hx, funext fun i => ?_⟩
        have e := av_mul₂ b x hx x⁻¹ (inv_mem hx)
        rw [mul_inv_cancel, basisCharacterMap_one] at e
        have : av b x⁻¹ = -av b x := by rw [eq_neg_iff_add_eq_zero, add_comm, ← e]
        simp [this] }
  have htop : AddSubgroup.toZModSubmodule p T = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hW⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    let F : Fin d → ℤ_[p] := fun i => (((f fun j => if i = j then 1 else 0).val : ℕ) : ℤ_[p])
    have hFz : ∀ i, PadicInt.toZMod (F i) = f fun j => if i = j then 1 else 0 := fun i => by
      simp only [F, map_natCast, ZMod.natCast_zmod_val]
    let μ : Lam p H c Z := ∑ i, F i • b i
    have e1 : ∀ h, (μ : Γ → ℤ_[p]) h = ∑ i, F i * av b h i := fun h => by
      simp [μ, av, Submodule.coe_sum, Finset.sum_apply]
    have hμ : ∀ h ∈ H, (p : ℤ_[p]) ∣ (μ : Γ → ℤ_[p]) h := by
      intro h hh
      rw [← toZMod_eq_zero_iff]
      have hmem : (fun i => PadicInt.toZMod (av b h i)) ∈ AddSubgroup.toZModSubmodule p T := ⟨h, hh, rfl⟩
      have h0 := hW hmem
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at h0
      rw [e1, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
      rw [map_mul, hFz, smul_eq_mul, mul_comm]
    obtain ⟨ν, hν, hμν⟩ := divp μ.2 hμ
    have hμ' : μ = (p : ℤ_[p]) • (⟨ν, hν⟩ : Lam p H c Z) := Subtype.ext hμν
    have hF : ∀ i, F i = p * b.repr ⟨ν, hν⟩ i := by
      intro i
      have h1 : b.repr μ = (p : ℤ_[p]) • b.repr ⟨ν, hν⟩ := by rw [hμ', map_smul]
      have h2 : b.repr μ i = F i := congrFun (b.repr_sum_self F) i
      rw [← h2, h1, Finsupp.smul_apply, smul_eq_mul]
    have hfi : ∀ i, (f fun j => if i = j then 1 else 0) = 0 := fun i => by
      rw [← hFz, toZMod_eq_zero_iff]
      exact ⟨_, hF i⟩
    apply hf0
    apply LinearMap.ext
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [hfi]
  have hy : (fun i => PadicInt.toZMod (y i)) ∈ (AddSubgroup.toZModSubmodule p T : Set (Fin d → ZMod p)) := by
    rw [htop]; trivial
  rw [AddSubgroup.coe_toZModSubmodule] at hy
  obtain ⟨h, hh, he⟩ := hy
  refine ⟨h, hh, fun i => ?_⟩
  rw [← toZMod_eq_zero_iff, map_sub, ← congrFun he i, sub_self]

theorem approx (y : Fin d → ℤ_[p]) (k : ℕ) : ∃ h ∈ H, ∃ z : Fin d → ℤ_[p], y = av b h + (p : ℤ_[p]) ^ k • z := by
  induction k with
  | zero => exact ⟨1, one_mem _, y, by simp [basisCharacterMap_one]⟩
  | succ k ih =>
    obtain ⟨h, hh, z, hz⟩ := ih
    obtain ⟨h', hh', hd⟩ := modp b z
    choose w hw using hd
    refine ⟨h * h' ^ (p ^ k), mul_mem hh (pow_mem hh' _), w, ?_⟩
    rw [av_mul₂ b _ hh _ (pow_mem hh' _), av_pow_eq_nsmul b hh', hz]
    funext i
    have := hw i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Pi.mul_apply, Pi.pow_apply,
      Pi.natCast_apply]
    rw [pow_succ]
    linear_combination ((p : ℤ_[p]) ^ k) * this

theorem exists_mem_av_eq_of_isCompact (hHc : IsCompact (H : Set Γ)) (y : Fin d → ℤ_[p]) : ∃ h ∈ H, av b h = y := by
  have hcl : IsClosed (av b '' H) := (hHc.image_of_continuousOn (continuousOn_av b)).isClosed
  have hy : y ∈ closure (av b '' H) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hlt
    obtain ⟨h, hh, z, hz⟩ := approx b y k
    refine ⟨av b h, ⟨h, hh, rfl⟩, lt_of_le_of_lt ?_ hk⟩
    rw [dist_eq_norm, hz, add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  rw [hcl.closure_eq] at hy
  obtain ⟨h, hh, e⟩ := hy
  exact ⟨h, hh, e⟩

theorem exists_W (hHc : IsCompact (H : Set Γ)) (N : Subgroup Γ) [Finite (Γ ⧸ N)] (hNH : N ≤ H)
    (hN : ∀ l, Good p H c Z l → ∀ n ∈ N, (p : ℤ_[p]) ∣ l n) :
    ∃ (d : ℕ) (a : Γ → Fin d → ℤ_[p]), (∀ x ∈ H, ∀ y ∈ H, a (x * y) = a x + a y) ∧ ContinuousOn a H ∧
      (∀ h ∈ H, a (c * h * c⁻¹) = -a h) ∧ (∀ z ∈ Z, a z = 0) ∧ (∀ y, ∃ h ∈ H, a h = y) ∧
      ∀ lam : Γ → ℤ_[p], Good p H c Z lam →
        ∃! ℓ : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] ℤ_[p], ∀ h ∈ H, lam h = ℓ (a h) := by
  have := fin_Lam (p := p) (c := c) (Z := Z) N hNH fun l hl n hn => hN l hl.1 n hn
  let b := Module.finBasis ℤ_[p] (Lam p H c Z)
  refine ⟨_, av b, av_mul₂ b, continuousOn_av b, av_conj_eq_neg b, av_eq_zero_of_mem b, fun y => exists_mem_av_eq_of_isCompact b hHc y, fun lam hlam => ?_⟩
  obtain ⟨l', hl', he⟩ := trunc hlam
  refine ⟨∑ i, b.repr ⟨l', hl'⟩ i • LinearMap.proj i, fun h hh => ?_, fun ℓ hℓ => ?_⟩
  · rw [← he h hh]
    have := eval_repr b ⟨l', hl'⟩ h
    dsimp only at this
    rw [this]
    simp
  · apply LinearMap.ext
    intro y
    obtain ⟨h, hh, rfl⟩ := exists_mem_av_eq_of_isCompact b hHc y
    have := eval_repr b ⟨l', hl'⟩ h
    dsimp only at this
    rw [← hℓ h hh, ← he h hh, this]
    simp

end ArtinGaloisProofs.B3axis
