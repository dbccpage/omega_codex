import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
noncomputable section
variable (l : ℕ) [Fact l.Prime]

section
variable {Q V : Type} [Group Q] [AddCommGroup V] [Module (ZMod l) V] (r : Q →* Module.End (ZMod l) V)

def ascendingFixedSeries : ℕ → Submodule (ZMod l) V
  | 0 => ⊥
  | k + 1 => ⨅ g : Q, (ascendingFixedSeries k).comap (r g - 1)

theorem asc_mem (k : ℕ) (v : V) : v ∈ ascendingFixedSeries l r (k + 1) ↔ ∀ g : Q, r g v - v ∈ ascendingFixedSeries l r k := by
  simp [ascendingFixedSeries, Submodule.mem_iInf]

theorem asc_succ (k : ℕ) : ascendingFixedSeries l r k ≤ ascendingFixedSeries l r (k + 1) := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    intro v hv
    rw [asc_mem] at hv ⊢
    exact fun g => ih (hv g)

theorem asc_mono : Monotone (ascendingFixedSeries l r) := monotone_nat_of_le_succ (asc_succ l r)

theorem asc_stab (k : ℕ) (g : Q) (v : V) (hv : v ∈ ascendingFixedSeries l r k) : r g v ∈ ascendingFixedSeries l r k := by
  cases k with
  | zero => simp only [ascendingFixedSeries, Submodule.mem_bot] at hv ⊢; simp [hv]
  | succ k =>
    have h := asc_succ l r k ((asc_mem l r k v).1 hv g)
    simpa using add_mem h hv

theorem asc_lt [Finite V] (hQ : IsPGroup l Q) (k : ℕ) (hk : ascendingFixedSeries l r k ≠ ⊤) :
    ascendingFixedSeries l r k ≠ ascendingFixedSeries l r (k + 1) := by
  intro he
  let W := ascendingFixedSeries l r k
  let m : Q → Module.End (ZMod l) (V ⧸ W) := fun g =>
    W.mapQ W (r g) (fun v hv => asc_stab l r k g v hv)
  have hm : ∀ (g : Q) (v : V), m g (W.mkQ v) = W.mkQ (r g v) := fun g v => rfl
  letI : MulAction Q (V ⧸ W) :=
    { smul := fun g x => m g x
      one_smul := fun x => by
        obtain ⟨v, rfl⟩ := W.mkQ_surjective x
        show m 1 _ = _
        rw [hm]; simp
      mul_smul := fun g h x => by
        obtain ⟨v, rfl⟩ := W.mkQ_surjective x
        show m (g * h) _ = m g (m h _)
        rw [hm, hm, hm]; simp }
  haveI : Finite (V ⧸ W) := Finite.of_surjective _ W.mkQ_surjective
  haveI : Nontrivial (V ⧸ W) := Submodule.Quotient.nontrivial_iff.2 hk
  haveI : Module.Finite (ZMod l) (V ⧸ W) := Module.Finite.of_finite
  have hc : l ∣ Nat.card (V ⧸ W) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod l), Nat.card_zmod]
    exact dvd_pow_self l (Module.finrank_pos (R := ZMod l)).ne'
  have h0 : (0 : V ⧸ W) ∈ MulAction.fixedPoints Q (V ⧸ W) := fun g => map_zero (m g)
  obtain ⟨b, hb, hb0⟩ := hQ.exists_fixed_point_of_prime_dvd_card_of_fixed_point (V ⧸ W) hc h0
  obtain ⟨v, rfl⟩ := W.mkQ_surjective b
  have hv : v ∈ ascendingFixedSeries l r (k + 1) := by
    rw [asc_mem]
    intro g
    have h1 : m g (W.mkQ v) = W.mkQ v := hb g
    rw [hm] at h1
    exact (Submodule.Quotient.eq W).1 h1
  rw [← he] at hv
  exact hb0 ((Submodule.Quotient.mk_eq_zero W).2 hv).symm

theorem asc_top [Finite V] (hQ : IsPGroup l Q) : ∃ N : ℕ, ascendingFixedSeries l r N = ⊤ := by
  by_contra h
  push_neg at h
  have hs : StrictMono (ascendingFixedSeries l r) := strictMono_nat_of_lt_succ fun k =>
    lt_of_le_of_ne (asc_succ l r k) (asc_lt l r hQ k (h k))
  haveI : Finite (Submodule (ZMod l) V) := Finite.of_injective _ SetLike.coe_injective
  exact not_injective_infinite_finite _ hs.injective

def seriesLoweringOperators (k : ℕ) : Submodule (ZMod l) (Module.End (ZMod l) V) where
  carrier := {s | ∀ j : ℕ, ∀ v ∈ ascendingFixedSeries l r j, s v ∈ ascendingFixedSeries l r (j - k)}
  add_mem' := fun {a b} ha hb j v hv => add_mem (ha j v hv) (hb j v hv)
  zero_mem' := fun j v _ => zero_mem _
  smul_mem' := fun c a ha j v hv => Submodule.smul_mem _ c (ha j v hv)

theorem low_filt (N : ℕ) (hN : ascendingFixedSeries l r N = ⊤) : Filt l (seriesLoweringOperators l r) N := by
  refine ⟨fun j v hv => by simpa using hv, fun k s hs j v hv => ?_, fun j k s hs t ht i v hv => ?_, ?_⟩
  · exact asc_mono l r (by omega) (hs j v hv)
  · have h := hs _ _ (ht i v hv)
    have e : i - k - j = i - (j + k) := by omega
    rw [e] at h
    exact h
  · rw [eq_bot_iff]
    intro s hs
    rw [Submodule.mem_bot]
    ext v
    have h := hs N v (by rw [hN]; trivial)
    rw [Nat.sub_self] at h
    simpa [ascendingFixedSeries] using h

theorem sub_one_mem_seriesLoweringOperators (g : Q) : r g - 1 ∈ seriesLoweringOperators l r 1 := by
  intro j v hv
  cases j with
  | zero =>
    have h : v = 0 := by simpa [ascendingFixedSeries] using hv
    simp [h]
  | succ j => simpa using (asc_mem l r j v).1 hv g
end

theorem pGroupEmbedsUnipotentUnits_holds : PGroupEmbedsUnipotentUnits l := by
  intro Q _ _ hQ
  let r : Q →* Module.End (ZMod l) (Q → ZMod l) :=
    { toFun := fun g => LinearMap.funLeft (ZMod l) (ZMod l) (fun x => x * g)
      map_one' := by ext f x; simp
      map_mul' := fun g h => by
        refine LinearMap.ext fun f => funext fun x => ?_
        simp [LinearMap.funLeft_apply, mul_assoc] }
  haveI : NeZero l := ⟨(Fact.out : l.Prime).ne_zero⟩
  obtain ⟨N, hN⟩ := asc_top l r hQ
  refine ⟨Module.End (ZMod l) (Q → ZMod l), inferInstance, inferInstance, seriesLoweringOperators l r, N, r.toHomUnits,
    low_filt l r N hN, ?_, fun g => sub_one_mem_seriesLoweringOperators l r g⟩
  rw [injective_iff_map_eq_one]
  intro g hg
  classical
  have h1 : r g = 1 := by simpa using congrArg Units.val hg
  have h2 : r g (Pi.single g 1) 1 = (Pi.single g 1 : Q → ZMod l) 1 := by rw [h1]; rfl
  have h3 : r g (Pi.single g 1) 1 = 1 := by simp [r, LinearMap.funLeft_apply]
  by_contra hne
  rw [h3, Pi.single_eq_of_ne (Ne.symm hne)] at h2
  exact one_ne_zero h2

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
