import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Ground

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem
namespace Lq
section
variable {G G' O O' : Type} [CommRing O] [CommRing O']
theorem lin_apply [Fintype G] (θ : Matrix G G O) (v) : lin θ v = θ *ᵥ v := rfl
theorem endomorphism_mul_apply₂ (f f' : En G O) (v) : (f * f') v = f (f' v) := rfl
theorem proportion_nonneg (s : AddSubgroup (G → O)) : 0 ≤ jetGapDef4 s :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
theorem shr_range (E : (G → O) ≃+ (G' → O')) {f : En G O} {f' : En G' O'} (h : ∀ y, f' (E y) = E (f y)) :
    jetGapDef4 (AddMonoidHom.range f') = jetGapDef4 (AddMonoidHom.range f) := by
  have e : AddMonoidHom.range f' = (AddMonoidHom.range f).map E.toAddMonoidHom := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨y, rfl⟩ := E.surjective y
      exact ⟨_, ⟨y, rfl⟩, (h y).symm⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨_, h y⟩
  rw [jetGapDef4, jetGapDef4, e, AddSubgroup.card_map_of_injective E.injective, Nat.card_congr E.toEquiv]
theorem shr_add (h : 1 < Nat.card (G → O)) (f : En G O) :
    jetGapDef4 (AddMonoidHom.ker f) + jetGapDef4 (AddMonoidHom.range f) = 1 := by
  have e := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddMonoidHom.ker f)
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv] at e
  have p : Real.log (Nat.card (G → O)) ≠ 0 := (Real.log_pos (by exact_mod_cast h)).ne'
  have z := e ▸ (zero_lt_one.trans h).ne'
  rw [jetGapDef4, jetGapDef4, ← add_div, div_eq_one_iff_eq p, add_comm, ← Real.log_mul (Nat.cast_ne_zero.2 (left_ne_zero_of_mul z))
    (Nat.cast_ne_zero.2 (right_ne_zero_of_mul z)), ← Nat.cast_mul]
  exact congrArg _ (congrArg _ e.symm)
end

variable {L G : Type} [Field L] [NumberField L] {n : ℕ} (r : Res L n)
def ez (G : Type) : (G × B L → ℤ) →+ (G → r.O) where
  toFun z g := ∑ b, (z (g, b) : r.O) * r.ρ (RingOfIntegers.basis L b)
  map_zero' := funext fun g => by simp
  map_add' z z' := funext fun g => by simp [add_mul, Finset.sum_add_distrib]
theorem integralCoordMap_apply (z : G × B L → ℤ) (g) : ez r G z g = ∑ b, (z (g, b) : r.O) * r.ρ (RingOfIntegers.basis L b) := rfl
theorem integralCoordMap_eq_equivFun_symm (z : G × B L → ℤ) (g) : ez r G z g = r.ρ ((RingOfIntegers.basis L).equivFun.symm fun b => z (g, b)) := by
  simp [integralCoordMap_apply]
theorem integralCoordinates_surjective : Function.Surjective (ez r G) := fun v => by
  choose a ha using fun g => r.surj (v g)
  refine ⟨fun p => (RingOfIntegers.basis L).equivFun (a p.1) p.2, funext fun g => ?_⟩
  exact (integralCoordMap_eq_equivFun_symm r _ g).trans ((congrArg r.ρ ((RingOfIntegers.basis L).equivFun.symm_apply_apply (a g))).trans (ha g))
theorem integralCoordMap_eq_zero_iff {z : G × B L → ℤ} : ez r G z = 0 ↔ ∀ p, (n : ℤ) ∣ z p := by
  constructor
  · rintro h ⟨g, b⟩
    obtain ⟨c, e⟩ := (r.ker _).1 ((integralCoordMap_eq_equivFun_symm r z g).symm.trans (congrFun h g))
    have := congrFun (congrArg (RingOfIntegers.basis L).equivFun e) b
    rw [LinearEquiv.apply_symm_apply, ← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul] at this
    exact ⟨_, this⟩
  · intro h
    have z0 : (n : r.O) = 0 := by rw [← map_natCast r.ρ]; exact (r.ker _).2 dvd_rfl
    refine funext fun g => Finset.sum_eq_zero fun b _ => ?_
    obtain ⟨c, e⟩ := h (g, b)
    simp [e, z0]
theorem exists_E (G : Type) : ∃ E : (G × B L → ZMod n) ≃+ (G → r.O), ∀ z : G × B L → ℤ, E (fun p => z p) = ez r G z := by
  have k : ∀ z z' : G × B L → ℤ, ez r G z = ez r G z' ↔ ∀ p, (z p : ZMod n) = z' p := fun z z' => by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, integralCoordMap_eq_zero_iff]
    exact forall_congr' fun p => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm
  let F : (G × B L → ZMod n) →+ (G → r.O) := AddMonoidHom.mk' (fun y => ez r G fun p => (y p).cast) fun y y' => by
    rw [← map_add, k]; simp
  have hF : ∀ z : G × B L → ℤ, F (fun p => z p) = ez r G z := fun z => (k (fun p => (z p : ZMod n).cast) z).2 fun p => by simp
  refine ⟨AddEquiv.ofBijective F ⟨fun y y' e => funext fun p => by simpa using (k (fun p => (y p).cast) fun p => (y' p).cast).1 e p, fun v => ?_⟩, hF⟩
  obtain ⟨z, rfl⟩ := integralCoordinates_surjective r v
  exact ⟨_, hF z⟩
theorem card_V [Fintype G] : Nat.card (G → r.O) = n ^ card (G × B L) := by
  obtain ⟨E, -⟩ := exists_E r G
  rw [← Nat.card_congr E.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
theorem one_lt [Fintype G] [Nonempty G] (h : 1 < n) : 1 < Nat.card (G → r.O) := by
  rw [card_V]; exact Nat.one_lt_pow card_ne_zero h

variable [Fintype G] [DecidableEq G] {r} {f f' : En G r.O} {t t' : Matrix (G × B L) (G × B L) ℤ}
open Classical in
theorem representsMatrix_iff : Mx r f t ↔ ∀ z, f (ez r G z) = ez r G (t *ᵥ z) := by
  have s : ∀ g b, ez r G (Pi.single (g, b) 1) = Pi.single g (r.ρ (RingOfIntegers.basis L b)) := fun g b => funext fun g' => by
    by_cases h : g' = g <;> simp [integralCoordMap_apply, Pi.single_apply, h]
  constructor
  · intro h z
    have : (f : _ →+ _).comp (ez r G) = (ez r G).comp t.mulVecLin.toAddMonoidHom := by
      refine AddMonoidHom.functions_ext' _ _ _ fun p => AddMonoidHom.ext_int ?_
      change f (ez r G (Pi.single p 1)) = ez r G (t *ᵥ Pi.single p 1)
      rw [s, mulVec_single_one]
      exact funext fun g' => h _ _ g'
    exact DFunLike.congr_fun this z
  · intro h g b g'
    rw [← s, h, mulVec_single_one]; rfl
theorem exists_representingMatrix (f : En G r.O) : ∃ t, Mx r f t := by
  choose z hz using fun p : G × B L => integralCoordinates_surjective r (f (Pi.single p.1 (r.ρ (RingOfIntegers.basis L p.2))))
  exact ⟨.of fun a p => z p a, fun g b g' => (congrFun (hz (g, b)) g').symm⟩
theorem representingMatrix_mul (h : Mx r f t) (h' : Mx r f' t') : Mx r (f * f') (t * t') := representsMatrix_iff.2 fun z => by
  rw [endomorphism_mul_apply₂, representsMatrix_iff.1 h', representsMatrix_iff.1 h, mulVec_mulVec]
theorem representingMatrix_add (h : Mx r f t) (h' : Mx r f' t') : Mx r (f + f') (t + t') := representsMatrix_iff.2 fun z => by
  rw [add_mulVec, map_add, ← representsMatrix_iff.1 h', ← representsMatrix_iff.1 h]; rfl
theorem representingMatrix_sub (h : Mx r f t) (h' : Mx r f' t') : Mx r (f - f') (t - t') := representsMatrix_iff.2 fun z => by
  rw [sub_mulVec, map_sub, ← representsMatrix_iff.1 h', ← representsMatrix_iff.1 h]; rfl
theorem representingMatrix_zero : Mx r (0 : En G r.O) 0 := representsMatrix_iff.2 fun z => by rw [zero_mulVec, map_zero]; rfl
theorem representingMatrix_one [DecidableEq (G × B L)] : Mx r (1 : En G r.O) 1 := representsMatrix_iff.2 fun z => by rw [one_mulVec]; rfl
theorem representingMatrix_unique_mod (h : Mx r f t) (h' : Mx r f t') : ∃ s, t' = t + (n : ℤ) • s := by
  have : ∀ a p, (n : ℤ) ∣ (t' - t) a p := fun a p => (integralCoordMap_eq_zero_iff r (z := fun a => (t' - t) a p)).1 (funext fun g' =>
    (representingMatrix_sub h' h p.1 p.2 g').symm.trans (by rw [sub_self]; rfl)) a
  choose s hs using this
  exact ⟨.of s, Matrix.ext fun a p => eq_add_of_sub_eq' (hs a p)⟩
theorem mx_range (h : Mx r f t) : jetGapDef4 (AddMonoidHom.range (lin (intCastMatrix₂ (ZMod n) t))) = jetGapDef4 (AddMonoidHom.range f) := by
  obtain ⟨E, hE⟩ := exists_E r G
  refine (shr_range E fun y => ?_).symm
  obtain ⟨z, rfl⟩ : ∃ z : G × B L → ℤ, y = fun p => (z p : ZMod n) := ⟨fun p => (y p).cast, funext fun p => by simp⟩
  rw [hE, representsMatrix_iff.1 h, ← hE]
  exact congrArg _ (funext fun p => (RingHom.map_mulVec (Int.castRingHom (ZMod n)) t z p))
def zM {G' : Type} (θ : Matrix G' G (𝓞 L)) : Matrix (G' × B L) (G × B L) ℤ :=
  fun p q => (RingOfIntegers.basis L).repr (θ p.1 q.1 * RingOfIntegers.basis L q.2) p.2
omit [Fintype G] [DecidableEq G] in
theorem cast_integralMatrix_eq_rationalMatrix {G' : Type} (θ : Matrix G' G (𝓞 L)) : intCastMatrix₂ ℚ (zM θ) = ratM (θ.map (algebraMap _ L)) := by
  ext p q
  rw [ratM, map_apply, integralBasis_apply, ← map_mul, integralBasis_repr_apply]; rfl
theorem representingMatrix_linear (θ : Matrix G G (𝓞 L)) : Mx r (lin (θ.map r.ρ)) (zM θ) := fun g b g' => by
  rw [lin_apply, mulVec_single]
  change r.ρ (θ g' g) * _ = _
  rw [MulOpposite.unop_op, ← map_mul, ← (RingOfIntegers.basis L).sum_repr (θ g' g * _), map_sum]
  simp [zM]
open Classical in
def pj (O : Type) [CommRing O] (P : G → Prop) : En G O := lin (diagonal fun a => if P a then 1 else 0)
open Classical in
theorem predicateProjection_apply {O : Type} [CommRing O] (P : G → Prop) (v : G → O) (a) : pj O P v a = if P a then v a else 0 := by
  simp [pj, lin_apply, mulVec_diagonal]
open Classical in
theorem representsMatrix_projection (P : G → Prop) : Mx r (pj r.O P) (.of fun a b => if a = b ∧ P a.1 then 1 else 0) := fun g b g' => by
  rw [predicateProjection_apply]
  by_cases h : g' = g <;> by_cases k : P g' <;> simp [h, k, Pi.single_apply] <;> simp [← h, k]

section
variable {A : Arith} {q : Nat.Primes} {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (w : Wn A q d ι)
theorem mass_tupleModel_eq_one : mass (Tm A.toLeveledPartitionPartyModel ι) = 1 := by
  unfold AbcFoundations.mass
  rw [val_eq_inv_card_mul_length]
  change _ * lg (⊤ : A.M.Sub ι) = _
  rw [length_top_eq, A.mass, mul_one, inv_mul_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero)]
theorem interval_mass_eq_one : mass w.T = 1 := by unfold AbcFoundations.mass; rw [← w.red.ht, w.red.hv]; exact mass_tupleModel_eq_one
theorem mp_zero (x) : w.mp 0 x = ⊥ := by simpa using w.mp_pow 0 x
theorem mp_bot (t) : w.mp t ⊥ = ⊥ := (w.le_ker t ⊥).1 bot_le
theorem mp_cong (t s x) : w.mp (t + ((q.1 ^ d : ℕ) : ℤ) • s) x = w.mp t x := by
  have k : ∀ t s, w.mp (t + ((q.1 ^ d : ℕ) : ℤ) • s) x ≤ w.mp t x := fun t s =>
    (w.mp_add _ _ _).trans (by rw [Nat.cast_pow, w.mp_pow, sup_bot_eq])
  refine le_antisymm (k _ _) ?_
  have := k (t + ((q.1 ^ d : ℕ) : ℤ) • s) (-s)
  rwa [smul_neg, add_neg_cancel_right] at this
theorem mp_val_le (t x) : val (w.mp t x) ≤ val x := by
  linarith [w.rank t x, RkLat.val_nonneg (x ⊓ w.ker t)]
theorem mp_lip (t) {a b} (h : b ≤ a) : val (w.mp t a) - val (w.mp t b) ≤ val a - val b := by
  linarith [w.rank t a, w.rank t b, ValLat.val_mono (inf_le_inf_right (w.ker t) h)]
end
variable {A : Arith} {q : Nat.Primes} {d : ℕ} [Nonempty G] {dc : DecidableEq (G × B L)} (w : Wn A q d (G × B L))
  {r : Res L (q.1 ^ d)} {f f' : En G r.O}
theorem map_eq_of_representsMatrix (h : Mx r f t) (h' : Mx r f t') (x) : w.mp t' x = w.mp t x := by
  obtain ⟨s, rfl⟩ := representingMatrix_unique_mod h h'
  exact mp_cong w t s x
theorem val_top (h : Mx r f t) : val (w.mp t ⊤) = jetGapDef4 (AddMonoidHom.range f) := (w.top t).trans (mx_range h)
theorem val_ker (hd : 0 < d) (h : Mx r f t) : val (w.ker t) = jetGapDef4 (AddMonoidHom.ker f) := by
  have a := w.rank t ⊤
  have b := shr_add (one_lt r (Nat.one_lt_pow hd.ne' q.2.one_lt)) f
  have c : val (⊤ : w.T) = 1 := interval_mass_eq_one w
  rw [top_inf_eq, val_top w h] at a
  linarith
theorem le_val_mp (hd : 0 < d) (h : Mx r f t) (x) : val x ≤ val (w.mp t x) + jetGapDef4 (AddMonoidHom.ker f) := by
  linarith [w.rank t x, val_ker w hd h, ValLat.val_mono (inf_le_right : x ⊓ w.ker t ≤ _)]
end Lq

end PeriodBoundJetGap
