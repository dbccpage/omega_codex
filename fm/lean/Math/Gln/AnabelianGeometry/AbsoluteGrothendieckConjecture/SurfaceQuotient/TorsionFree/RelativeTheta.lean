import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Theta.Theta

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.DualityKoszulLatticeNorm Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime] {H : Type} [Group H] [TopologicalSpace H]

def commonCharacterKernel (S : Set H) (j : ℕ) : Subgroup H where
  carrier := {g | ∀ t : H →* Multiplicative (ZMod (p ^ j)), IsLocallyConstant t →
    (∀ r ∈ S, t r = 1) → t g = 1}
  mul_mem' := fun {a b} ha hb t ht hs => by rw [map_mul, ha t ht hs, hb t ht hs, one_mul]
  one_mem' := fun t _ _ => map_one t
  inv_mem' := fun {a} ha t ht hs => by rw [map_inv, ha t ht hs, inv_one]

theorem hom_eq_one_of_mem_K [CompactSpace H] (S : Set H) {M : Type} [CommMonoid M] (j : ℕ) (φ : H →* M)
    (hφ : IsLocallyConstant φ) (hexp : ∀ h, φ h ^ p ^ j = 1) (hS : ∀ r ∈ S, φ r = 1) {h : H}
    (hh : h ∈ commonCharacterKernel p S j) : φ h = 1 := by
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hev := (IsLocallyConstant.iff_eventually_eq _).1 hφ
  let ψ : H →* Mˣ := φ.toHomUnits
  have hψ : IsLocallyConstant ψ := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    (hev x).mono fun y hy => Units.ext (by simpa [ψ] using hy)
  have hρ : IsLocallyConstant ψ.rangeRestrict := (IsLocallyConstant.iff_eventually_eq _).2
    fun x => (hev x).mono fun y hy => Subtype.ext (Units.ext (by simpa [ψ] using hy))
  have : Finite ψ.range := by
    have hf := hψ.range_finite
    rw [← MonoidHom.coe_range] at hf
    exact hf.to_subtype
  by_contra hne
  have hne' : ψ.rangeRestrict h ≠ 1 := fun e => hne (by
    have := congrArg (fun u : ψ.range => ((u : Mˣ) : M)) e
    simpa [ψ] using this)
  obtain ⟨t, ht⟩ := th_sep (G := ψ.range) (p ^ j) (fun x => by
    obtain ⟨v, hv⟩ := x
    obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 hv
    apply Subtype.ext
    apply Units.ext
    simpa [ψ] using hexp y) hne'
  refine ht (hh (t.comp ψ.rangeRestrict) (by rw [MonoidHom.coe_comp]; exact hρ.comp t)
    fun r hr => ?_)
  have e : ψ.rangeRestrict r = 1 := Subtype.ext (Units.ext (by simpa [ψ] using hS r hr))
  rw [MonoidHom.comp_apply, e, map_one]

theorem X_pow_dvd_sub_one_of_mem_K [CompactSpace H] (S : Set H) (j n : ℕ) (f : H → (ZMod p)[X])
    (hf : IsLocallyConstant f) (h1 : f 1 = 1) (hmul : ∀ a b, X ^ n ∣ f (a * b) - f a * f b)
    (hexp : ∀ h, X ^ n ∣ f h ^ p ^ j - 1) (hS : ∀ r ∈ S, f r = 1) {h : H}
    (hh : h ∈ commonCharacterKernel p S j) : X ^ n ∣ f h - 1 := by
  let I : Ideal (ZMod p)[X] := Ideal.span {X ^ n}
  let φ : H →* (ZMod p)[X] ⧸ I :=
    { toFun := fun y => Ideal.Quotient.mk _ (f y)
      map_one' := by simp only [h1, map_one]
      map_mul' := fun a b => by
        show Ideal.Quotient.mk I (f (a * b)) = Ideal.Quotient.mk I (f a) * Ideal.Quotient.mk I (f b)
        rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
        exact hmul a b }
  have hlc : IsLocallyConstant φ := by
    show IsLocallyConstant (fun y => Ideal.Quotient.mk I (f y))
    exact hf.comp _
  have key := hom_eq_one_of_mem_K p S j φ hlc (fun y => by
    show Ideal.Quotient.mk I (f y) ^ p ^ j = 1
    rw [← map_pow, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact hexp y) (fun r hr => by
    show Ideal.Quotient.mk I (f r) = 1
    rw [hS r hr, map_one]) hh
  change Ideal.Quotient.mk I (f h) = 1 at key
  rwa [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq,
    Ideal.mem_span_singleton] at key

variable (S : Set H) (U : Subgroup H) [U.Normal] (c : H → QuotientGroupAlgebra p U)

theorem thetaSeq_eq_one_of_eq_zero (hS : ∀ r ∈ S, c r = 0) (a : ℕ) : ∀ r ∈ S, th_seq p U c a r = 1 := by
  intro r hr
  cases a with
  | zero => rfl
  | succ a => rw [th_seq_succ, hS r hr, th_L_zero, mul_zero, add_zero]

theorem X_pow_dvd_thetaSeq_mul_sub [CompactSpace H] (hcl : IsLocallyConstant c)
    (hc : ∀ g h, c (g * h) = c g + bar p U g * c h) (hS : ∀ r ∈ S, c r = 0) (j : ℕ)
    (hU : U ≤ commonCharacterKernel p S j) : ∀ a, a + 1 ≤ p ^ j → ∀ g h,
      X ^ (a + 1) ∣ th_seq p U c a (g * h) - th_seq p U c a g * th_seq p U c a h := by
  intro a
  induction a with
  | zero => intro _ g h; simp [th_seq_zero]
  | succ a ih =>
    intro ha g h
    have hP := ih (by omega)
    have hK : ∀ u ∈ U, X ^ (a + 1) ∣ th_seq p U c a u - 1 := fun u hu =>
      X_pow_dvd_sub_one_of_mem_K p S j (a + 1) _ (th_seq_lc p U c hcl a) (th_seq_one p U c hc a) hP
        (fun y => th_pow_char p (a + 1) j (by omega) _ (th_seq_X p U c a y))
        (thetaSeq_eq_one_of_eq_zero p S U c hS a) (hU hu)
    have hW := th_L_bar p U (a + 1) _ hP hK g (c h)
    have hQ := th_seq_Q p U c a g
    rw [th_seq_succ] at hQ
    rw [th_seq_succ, th_seq_succ, th_seq_succ, hc, th_L_add]
    have e : ∀ Lg Lb Lh t : (ZMod p)[X], (1 + X * (Lg + Lb)) - (1 + X * Lg) * (1 + X * Lh) =
        X * (Lb - t * Lh) - X * ((1 + X * Lg - t) * Lh) := by intros; ring
    rw [e _ _ _ (th_seq p U c a g), pow_succ']
    exact dvd_sub (mul_dvd_mul_left X hW) (mul_dvd_mul_left X (dvd_mul_of_dvd_left hQ _))

theorem aug_crossedHom_eq_zero_of_pow_mem_K [CompactSpace H] (hcl : IsLocallyConstant c)
    (hc : ∀ g h, c (g * h) = c g + bar p U g * c h) (hS : ∀ r ∈ S, c r = 0) (k : ℕ)
    (hU : U ≤ commonCharacterKernel p S (k + 1)) (g : H) (hg : g ^ p ^ k ∈ commonCharacterKernel p S (k + 1)) :
    aug p U (c g) = 0 := by
  have hp : p.Prime := Fact.out
  have hN : p ^ k + 1 ≤ p ^ (k + 1) := by
    have h2 := hp.two_le
    have h1 := Nat.one_le_pow k p hp.pos
    rw [pow_succ]
    nlinarith
  have hP := X_pow_dvd_thetaSeq_mul_sub p S U c hcl hc hS (k + 1) hU (p ^ k) hN
  have hone := th_seq_one p _ c hc (p ^ k)
  have hK := X_pow_dvd_sub_one_of_mem_K p S (k + 1) (p ^ k + 1) _ (th_seq_lc p _ c hcl (p ^ k)) hone hP
    (fun y => th_pow_char p _ _ hN _ (th_seq_X p _ c _ y)) (thetaSeq_eq_one_of_eq_zero p S U c hS _) hg
  have hpow := th_pow_congr p (p ^ k + 1) _ hone hP (p ^ k) g
  have hmod : X ^ (p ^ k + 1) ∣ th_seq p _ c (p ^ k) g ^ p ^ k - 1 := by
    have := dvd_sub hK hpow
    rwa [sub_sub_sub_cancel_left] at this
  refine th_end p k _ _ ?_ hmod
  have h1 : th_seq p _ c 1 g = 1 + X * C (aug p U (c g)) := by
    rw [th_seq_succ, th_seq_zero, th_L_one]
  rw [← h1]
  exact th_seq_near p _ c g (p ^ k) (Nat.one_le_pow k p hp.pos)

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
