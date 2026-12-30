import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwoFlagLocus.LocalConditionStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinAllFieldsProofs.TwoFlagLocus.W
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing

section Base
set_option linter.unusedSectionVars false
variable (O : Type) [CommRing O] [IsCNL O] [IsRegularLocalRing O] (σ : Type) [Fintype σ] [DecidableEq σ]

theorem ser_regular : IsRegularLocalRing (Ser O σ) := by
  obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := σ)
  exact IsRegularLocalRing.of_ringEquiv (R := MvPowerSeries σ O) e.symm.toRingEquiv

theorem ser_isDomain : IsDomain (Ser O σ) := by
  have := ser_regular O σ
  exact ArtinAllFields.RegularLocalRings.isDomain _

variable {O σ}

theorem coeff_one_mul (s : σ) (a b : MvPowerSeries σ O) :
    MvPowerSeries.coeff (Finsupp.single s 1) (a * b) =
      MvPowerSeries.constantCoeff a * MvPowerSeries.coeff (Finsupp.single s 1) b +
        MvPowerSeries.coeff (Finsupp.single s 1) a * MvPowerSeries.constantCoeff b := by
  rw [MvPowerSeries.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem mem_max_equiv (e : Ser O σ ≃ₐ[O] MvPowerSeries σ O) (r : Ser O σ) :
    r ∈ maximalIdeal (Ser O σ) ↔ MvPowerSeries.constantCoeff (e r) ∈ maximalIdeal O := by
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    ← MvPowerSeries.isUnit_iff_constantCoeff, isUnit_map_iff e]

theorem indep_one (s : σ) (x : Ser O σ) (e : Ser O σ ≃ₐ[O] MvPowerSeries σ O) (_he : ∀ i, e (Ser.X O i) = MvPowerSeries.X i)
    (h0 : MvPowerSeries.constantCoeff (e x) = 0) (h1 : MvPowerSeries.coeff (Finsupp.single s 1) (e x) = 1) :
    ArtinAllFields.RegularLocalRings.Indep (A := Ser O σ) (fun _ : Fin 1 => x) := by
  classical
  have mem : ∀ r : Ser O σ, r ∈ maximalIdeal (Ser O σ) ↔ MvPowerSeries.constantCoeff (e r) ∈ maximalIdeal O := fun r => by
    exact mem_max_equiv e r
  let L : Ser O σ → O := fun r => MvPowerSeries.coeff (Finsupp.single s 1) (e r)
  have Lmul : ∀ a b : Ser O σ, L (a * b) = MvPowerSeries.constantCoeff (e a) * L b + L a * MvPowerSeries.constantCoeff (e b) := by
    intro a b
    simp only [L, map_mul, MvPowerSeries.coeff_mul]
    rw [Finsupp.antidiagonal_single, Finset.sum_map]
    simp [Finset.Nat.antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  let K : Ideal (Ser O σ) :=
    { carrier := {r | MvPowerSeries.constantCoeff (e r) ∈ maximalIdeal O ∧ L r ∈ maximalIdeal O}
      add_mem' := fun {a b} ha hb => ⟨by simpa using add_mem ha.1 hb.1, by simpa [L] using add_mem ha.2 hb.2⟩
      zero_mem' := ⟨by simp, by simp [L]⟩
      smul_mem' := fun c {r} hr => by
        refine ⟨by simpa using Ideal.mul_mem_left _ _ hr.1, ?_⟩
        show L (c * r) ∈ _
        rw [Lmul]; exact add_mem (Ideal.mul_mem_left _ _ hr.2) (Ideal.mul_mem_left _ _ hr.1) }
  have sq : maximalIdeal (Ser O σ) ^ 2 ≤ K := by
    rw [pow_two]
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    rw [mem] at ha hb
    refine ⟨by simpa using Ideal.mul_mem_left _ _ hb, ?_⟩
    show L (a * b) ∈ _
    rw [Lmul]; exact add_mem (Ideal.mul_mem_right _ _ ha) (Ideal.mul_mem_left _ _ hb)
  refine ⟨fun _ => (mem x).2 (by rw [h0]; exact zero_mem _), fun c hc i => ?_⟩
  fin_cases i
  have := (sq (by simpa using hc)).2
  rw [Lmul] at this
  have hL : L x = 1 := h1
  rw [hL, h0, mul_one, mul_zero, add_zero] at this
  exact (mem _).2 this

end Base

section W
variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] [IsScal p O] {D : Setting p} (k : ℕ)

def gW : Ser O (LocusBaseVariable (k + k + 1)) →ₐ[O] Ser O (WCo D k) := Ser.ev O fun
  | .beta => βW O k
  | .tau => τW O k
  | .t j => Ser.X O (.inl (.loc (.t j)))

theorem gW_apply_X (i : LocusBaseVariable (k + k + 1)) : gW O k (D := D) (Ser.X O i) = match i with
    | .beta => βW O k
    | .tau => τW O k
    | .t j => Ser.X O (.inl (.loc (.t j))) :=
  Ser.ev_X (fun i => by cases i <;> exact Ser.X_mem _) i

def tB : Ser O (LocusBaseVariable (k + k + 1)) := ∏ j, Ser.X O (.t j)
def aB (σ : ℤ) (e : ℕ) : Ser O (LocusBaseVariable (k + k + 1)) :=
  Ser.X O .tau - (σ : Ser O (LocusBaseVariable (k + k + 1))) * tB O k * Ser.X O .beta * (p : Ser O (LocusBaseVariable (k + k + 1))) ^ (e + 1)
def mB (σ : ℤ) (e : ℕ) : Ser O (LocusBaseVariable (k + k + 1)) :=
  (σ : Ser O (LocusBaseVariable (k + k + 1))) * (p : Ser O (LocusBaseVariable (k + k + 1))) ^ (e + 1) * tB O k * Ser.X O .tau

theorem solutionInclusion_X_eq_inl (s : SCo D.K (k + k + 1)) : solutionInclusion O k (Ser.X O s) = Ser.X O (.inl s) :=
  Ser.ev_X (fun _ => Ser.X_mem _) s

theorem gW_apply_tB : gW O k (D := D) (tB O k) = solutionInclusion O k (tHat O k) := by
  simp only [tB, tHat, map_prod, gW_apply_X]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (solutionInclusion_X_eq_inl O k (.loc (.t j))).symm

theorem gW_apply_aB (σ : ℤ) (e : ℕ) : gW O k (D := D) (aB (p := p) O k σ e) = aE O k σ e := by
  simp only [aB, aE, zeta, map_sub, map_mul, map_pow, map_intCast, map_natCast, gW_apply_X, gW_apply_tB]

theorem gW_apply_mB (σ : ℤ) (e : ℕ) : gW O k (D := D) (mB (p := p) O k σ e) = mE O k σ e := by
  simp only [mB, mE, zeta, map_mul, map_pow, map_intCast, map_natCast, gW_apply_X, gW_apply_tB]

theorem restrW_mem (i : WCo D k) : Sum.elim (Ser.X O) (fun _ => 0) i ∈ maximalIdeal (𝒰 O D.K (k + k + 1)) := by
  rcases i with i | i
  exacts [Ser.X_mem _, zero_mem _]

theorem restrW_inr (x : LocusNewCoordinate D k) : restrW O k (Ser.X O (.inr x)) = 0 :=
  Ser.ev_X (restrW_mem O k) (.inr x)

theorem restrW_inl (s : SCo D.K (k + k + 1)) : restrW O k (Ser.X O (.inl s)) = Ser.X O s :=
  Ser.ev_X (restrW_mem O k) (.inl s)

theorem restriction_solutionInclusion_eq (r : 𝒰 O D.K (k + k + 1)) : restrW O k (solutionInclusion O k r) = r := by
  have : (restrW O k (D := D)).comp (solutionInclusion O k) = AlgHom.id O _ := Ser.hom_ext _ _ fun s => by
    rw [AlgHom.comp_apply, solutionInclusion_X_eq_inl, restrW_inl, AlgHom.id_apply]
  exact congrArg (fun f : 𝒰 O D.K (k + k + 1) →ₐ[O] 𝒰 O D.K (k + k + 1) => f r) this

variable {O k}

theorem tied_std {b b₀ : ℕ} (hb : b + 2 * D.b ≤ k) (hb₀ : b₀ = b ∨ b₀ = k + 1 + b) :
    (tied D b₀).Std (k + k + 1) b₀ := by
  refine ⟨fun v i _ => rfl, fun v hv => ⟨hv, ⟨k, by ring⟩, by simp [tied, RankInduction₂.blk], ?_⟩⟩
  rcases hb₀ with rfl | rfl
  · left; omega
  · right; omega

theorem sub_subst {σ : Type} [DecidableEq σ] (s : σ) (c : Ser O σ) (hc : c ∈ maximalIdeal (Ser O σ)) (r : Ser O σ) :
    r - Ser.ev O (fun i => if i = s then c else Ser.X O i) r ∈ Ideal.span {Ser.X O s - c} := by
  have m : ∀ i, (if i = s then c else Ser.X O i) ∈ maximalIdeal (Ser O σ) := fun i => by
    split_ifs; exacts [hc, Ser.X_mem _]
  refine Ser.sub_mem (AlgHom.id O _) (Ser.ev O fun i => if i = s then c else Ser.X O i) (fun i => ?_) r
  rw [AlgHom.id_apply, Ser.ev_X m]
  split_ifs with h
  · subst h; exact Ideal.subset_span rfl
  · rw [sub_self]; exact zero_mem _

theorem subst_X {σ : Type} [DecidableEq σ] (s : σ) (c : Ser O σ) (hc : c ∈ maximalIdeal (Ser O σ)) (i : σ) :
    Ser.ev O (fun i => if i = s then c else Ser.X O i) (Ser.X O i) = if i = s then c else Ser.X O i :=
  Ser.ev_X (fun i => by split_ifs; exacts [hc, Ser.X_mem _]) i

variable (O k) in
theorem wReg_of (H : ∀ (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (S : D.K.Lev), IsUnobstructed₃ 𝔶 S → ∀ b b₀ : ℕ, b + 2 * D.b ≤ k →
    (b₀ = b ∨ b₀ = k + 1 + b) → SmoothAt (gW O k) ⊥ (wAll O k S b₀) (centre O k 𝔶 S b₀)) : WRegHead O D k := by
  intro 𝔶 S U b b₀ hb hb₀
  have h := H 𝔶 S U b b₀ hb hb₀
  have := h.prime
  have hAt : (tied D b₀).At 𝔶 := U.at_of_std (tied_std hb hb₀)
  set 𝔮 := (centre O k 𝔶 S b₀).comap (gW O k) with h𝔮
  have q : 𝔮.IsPrime := Ideal.comap_isPrime _ _
  have mem0 : ∀ x : Ser O (LocusBaseVariable (k + k + 1)), restrW O k (gW O k (D := D) x) = 0 → x ∈ 𝔮 := fun x hx => by
    show restrW O k (gW O k (D := D) x) ∈ (tied D b₀).locus 𝔶 S
    rw [hx]; exact zero_mem _
  have hβ : Ser.X O LocusBaseVariable.beta ∈ 𝔮 := mem0 _ (by rw [gW_apply_X]; exact restrW_inr O k _)
  have ha : ∀ σ e, aB (p := p) O k σ e ∈ 𝔮 := fun σ e => mem0 _ (by
    rw [gW_apply_aB]; simp only [aE, βW, τW, map_sub, map_mul, restrW_inr]; ring)
  have hp : (p : Ser O (LocusBaseVariable (k + k + 1))) ∉ 𝔮 := fun m => by
    have m' : restrW O k (gW O k (D := D) (p : Ser O (LocusBaseVariable (k + k + 1)))) ∈ (tied D b₀).locus 𝔶 S := m
    rw [map_natCast, map_natCast] at m'
    exact absurd ((U.p_mem hAt).1 m') (by simp [tied, RankInduction₂.blk])
  have reg : IsRegularLocalRing (Ser O (LocusBaseVariable (k + k + 1))) := ser_regular O _
  have dom : IsDomain (Ser O (LocusBaseVariable (k + k + 1))) := ser_isDomain O _
  obtain ⟨E, hE⟩ := Ser.exists_equiv (O := O) (σ := LocusBaseVariable (k + k + 1))
  have ne_X : ∀ i, (Ser.X O i : Ser O (LocusBaseVariable (k + k + 1))) ≠ 0 := fun i e0 => by
    have := congrArg (fun r => MvPowerSeries.coeff (Finsupp.single i 1) (E r)) e0
    simp [hE, MvPowerSeries.coeff_X] at this
  have regq : ∀ x : Ser O (LocusBaseVariable (k + k + 1)), ArtinAllFields.RegularLocalRings.Indep (fun _ : Fin 1 => x) → IsRegularLocalRing (Ser O (LocusBaseVariable (k + k + 1)) ⧸ (⊥ ⊔ Ideal.span {x})) :=
    fun x hx => by
      rw [bot_sup_eq, ← Set.range_const (ι := Fin 1) (c := x)]
      exact hx.quotient
  have hsup : ∀ x : Ser O (LocusBaseVariable (k + k + 1)), x ∈ 𝔮 → SmoothAt (gW O k) (⊥ ⊔ Ideal.span {x}) (wAll O k S b₀ ⊔ Ideal.span {gW O k x}) (centre O k 𝔶 S b₀) :=
    fun x hx => by
      have := h.sup (𝔠' := Ideal.span {x}) (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hx)
      rwa [Ideal.map_span, Set.image_singleton] at this
  have indβ : ArtinAllFields.RegularLocalRings.Indep (fun _ : Fin 1 => (Ser.X O LocusBaseVariable.beta : Ser O (LocusBaseVariable (k + k + 1)))) :=
    indep_one LocusBaseVariable.beta _ E hE (by simp [hE]) (by simp [hE, MvPowerSeries.coeff_X])
  refine ⟨h.regAt' (.of_ringEquiv (RingEquiv.quotientBot _).symm), ?_, ?_, fun e σ hσ => ⟨?_, ?_⟩⟩
  · have h2 := hsup _ hβ
    rw [gW_apply_X] at h2
    exact h2.regAt' (regq _ indβ)
  · intro hm
    have h2 := hsup _ hβ
    rw [gW_apply_X] at h2
    have hτ : Ser.X O LocusBaseVariable.tau ∈ sat (⊥ ⊔ Ideal.span {Ser.X O LocusBaseVariable.beta}) 𝔮 := by
      rw [← h2.comap_sat, Ideal.mem_comap, gW_apply_X]; exact hm
    obtain ⟨u, hu, hm'⟩ := (mem_sat_iff q).1 hτ
    rw [bot_sup_eq] at hm'
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm'
    set φ := Ser.ev O (fun i => if i = LocusBaseVariable.beta then (0 : Ser O (LocusBaseVariable (k + k + 1))) else Ser.X O i)
    have φX : ∀ i, φ (Ser.X O i) = if i = LocusBaseVariable.beta then 0 else Ser.X O i := subst_X _ _ (zero_mem _)
    have e1 := congrArg φ hc
    rw [map_mul, map_mul, φX, φX, if_pos rfl, if_neg (by simp), mul_zero] at e1
    have φu : φ u = 0 := (mul_eq_zero.1 e1.symm).resolve_right (ne_X _)
    have := sub_subst LocusBaseVariable.beta (0 : Ser O (LocusBaseVariable (k + k + 1))) (zero_mem _) u
    rw [φu, sub_zero, sub_zero] at this
    exact hu ((Ideal.span_le.2 (Set.singleton_subset_iff.2 hβ)) this)
  · have h2 := hsup _ (ha σ e)
    rw [gW_apply_aB] at h2
    refine h2.regAt' (regq _ (indep_one LocusBaseVariable.tau _ E hE ?_ ?_))
    · simp [aB, hE]
    · have : E (aB (p := p) O k σ e) = MvPowerSeries.X LocusBaseVariable.tau -
          ((σ : MvPowerSeries (LocusBaseVariable (k + k + 1)) O) * E (tB O k) * (p : MvPowerSeries (LocusBaseVariable (k + k + 1)) O) ^ (e + 1)) *
            MvPowerSeries.X LocusBaseVariable.beta := by
        simp only [aB, map_sub, map_mul, map_pow, map_intCast, map_natCast, hE]; ring
      have hne : (Finsupp.single LocusBaseVariable.tau 1 : LocusBaseVariable (k + k + 1) →₀ ℕ) ≠ Finsupp.single LocusBaseVariable.beta 1 := by
        rw [Ne, Finsupp.single_left_inj one_ne_zero]; simp
      rw [this, map_sub, coeff_one_mul]
      simp [MvPowerSeries.coeff_X, hne]
  · intro hm
    have h2 := hsup _ (ha σ e)
    rw [gW_apply_aB] at h2
    have hτ : mB (p := p) O k σ e ∈ sat (⊥ ⊔ Ideal.span {aB (p := p) O k σ e}) 𝔮 := by
      rw [← h2.comap_sat, Ideal.mem_comap, gW_apply_mB]; exact hm
    obtain ⟨u, hu, hm'⟩ := (mem_sat_iff q).1 hτ
    rw [bot_sup_eq] at hm'
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hm'
    set z : Ser O (LocusBaseVariable (k + k + 1)) := (σ : Ser O (LocusBaseVariable (k + k + 1))) * tB O k * Ser.X O LocusBaseVariable.beta * (p : Ser O (LocusBaseVariable (k + k + 1))) ^ (e + 1)
    have hz : z ∈ maximalIdeal (Ser O (LocusBaseVariable (k + k + 1))) := Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ser.X_mem _))
    set φ := Ser.ev O (fun i => if i = LocusBaseVariable.tau then z else Ser.X O i)
    have φX : ∀ i, φ (Ser.X O i) = if i = LocusBaseVariable.tau then z else Ser.X O i := subst_X _ _ hz
    have φt : φ (tB O k) = tB O k := by
      simp only [tB, map_prod, φX]; simp
    have φz : φ z = z := by
      simp only [z, map_mul, map_pow, map_intCast, map_natCast, φt, φX]; simp
    have φa : φ (aB (p := p) O k σ e) = 0 := by
      have : aB (p := p) O k σ e = Ser.X O LocusBaseVariable.tau - z := rfl
      rw [this, map_sub, φz, φX, if_pos rfl, sub_self]
    have e1 := congrArg φ hc
    rw [map_mul, map_mul, φa, mul_zero] at e1
    have hmz : φ (mB (p := p) O k σ e) ≠ 0 := by
      have : φ (mB (p := p) O k σ e) = (σ : Ser O (LocusBaseVariable (k + k + 1))) * (p : Ser O (LocusBaseVariable (k + k + 1))) ^ (e + 1) * tB O k * z := by
        simp only [mB, map_mul, map_pow, map_intCast, map_natCast, φt, φX]; simp
      rw [this]
      have hσ0 : (σ : Ser O (LocusBaseVariable (k + k + 1))) ≠ 0 := by rcases hσ with rfl | rfl <;> simp
      have hp0 : (p : Ser O (LocusBaseVariable (k + k + 1))) ≠ 0 := fun e0 => hp (e0 ▸ zero_mem _)
      have ht0 : tB O k ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ne_X _
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ0 (pow_ne_zero _ hp0)) ht0)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hσ0 ht0) (ne_X _)) (pow_ne_zero _ hp0))
    have φu : φ u = 0 := (mul_eq_zero.1 e1.symm).resolve_right hmz
    have := sub_subst LocusBaseVariable.tau z hz u
    rw [φu, sub_zero] at this
    exact hu ((Ideal.span_le.2 (Set.singleton_subset_iff.2 (ha σ e))) this)

end W
end ArtinAllFieldsProofs.TwoFlagLocus.W
