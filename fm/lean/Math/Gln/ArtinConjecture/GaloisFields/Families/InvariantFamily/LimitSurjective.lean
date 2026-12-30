import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.LimitBase
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.IntegralityCongruence
set_option autoImplicit false
open Filter Topology NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Ql Qb Zb Gal)

variable {B : Base} (D : Datum B) (c : Coef B)

def red (n : ℕ) : Dg D →* DiamondGroupModPow D n := AddMonoidHom.toMultiplicative
  { toFun := fun v i => PadicInt.toZModPow n (v i)
    map_zero' := funext fun _ => map_zero _
    map_add' := fun v v' => funext fun _ => map_add _ _ _ }

theorem red_liftD (n : ℕ) (e : DiamondGroupModPow D n) : red D n (diamondRepresentativeLift e) = e := by
  have : NeZero (B.p ^ n) := ⟨pow_ne_zero _ B.fp.out.ne_zero⟩
  apply Multiplicative.toAdd.injective
  funext i
  show PadicInt.toZModPow n (((Multiplicative.toAdd e i).val : ℤ_[B.p])) = _
  rw [map_natCast, ZMod.natCast_zmod_val]

def lev (V : OpenSubgroup (WeightGroup D)) (n : ℕ) : OpenSubgroup (WeightGroup D × Dg D) where
  toSubgroup := V.toSubgroup.prod (red D n).ker
  isOpen' := by
    refine IsOpen.prod V.isOpen' ?_
    show IsOpen ((red D n).ker : Set (Dg D))
    have e : ((red D n).ker : Set (Dg D)) = Multiplicative.toAdd ⁻¹' {v | ∀ i, ‖v i‖ ≤ (B.p : ℝ) ^ (-(n : ℤ))} := by
      ext d
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_setOf_eq, PadicInt.norm_le_pow_iff_mem_span_pow,
        ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      exact ⟨fun h i => congrFun (congrArg Multiplicative.toAdd h) i,
        fun h => Multiplicative.toAdd.injective (funext h)⟩
    rw [e]
    refine IsOpen.preimage continuous_toAdd ?_
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    have hr : ((B.p : ℝ) ^ (-(n : ℤ))) ≠ 0 := zpow_ne_zero _ (Nat.cast_ne_zero.2 B.fp.out.ne_zero)
    have h0 := (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[B.p]) hr).preimage (continuous_apply (A := fun _ : Fin D.r => ℤ_[B.p]) i)
    simpa [Metric.closedBall, dist_eq_norm, Set.preimage] using h0

theorem mem_lev {V : OpenSubgroup (WeightGroup D)} {n : ℕ} {g : WeightGroup D × Dg D} :
    g ∈ lev D V n ↔ g.1 ∈ V ∧ red D n g.2 = 1 := Iff.rfl

section gen
variable {A W Δ E : Type} [CommRing A] [CommGroup W] [TopologicalSpace W] [CommGroup Δ] [TopologicalSpace Δ] [CommGroup E]

theorem out_gen (f : Δ →* E) (L : OpenSubgroup (W × Δ)) (V : OpenSubgroup W) (hL : ∀ g ∈ L, g.1 ∈ V ∧ f g.2 = 1) (g : W × Δ) :
    f (Quotient.out (g : (W × Δ) ⧸ L.toSubgroup)).2 = f g.2 ∧
      ((Quotient.out (g : (W × Δ) ⧸ L.toSubgroup)).1 : W ⧸ V.toSubgroup) = (g.1 : W ⧸ V.toSubgroup) := by
  have h : (Quotient.out (g : (W × Δ) ⧸ L.toSubgroup))⁻¹ * g ∈ L :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  obtain ⟨h1, h2⟩ := hL _ h
  refine ⟨?_, QuotientGroup.eq.2 h1⟩
  rw [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv] at h2
  exact inv_mul_eq_one.1 h2

variable (A) in
def part (f : Δ →* E) (L : OpenSubgroup (W × Δ)) (V : OpenSubgroup W) (e : E) :
    ArtinSoluble.Iwasawa.Level A L →+ ArtinSoluble.Iwasawa.Level A V :=
  MonoidAlgebra.liftNC (MonoidAlgebra.singleOneRingHom (R := A) (M := W ⧸ V.toSubgroup)).toAddMonoidHom fun q =>
    if f (Quotient.out q).2 = e then MonoidAlgebra.single ((Quotient.out q).1 : W ⧸ V.toSubgroup) 1 else 0

theorem part_single (f : Δ →* E) (L : OpenSubgroup (W × Δ)) (V : OpenSubgroup W) (hL : ∀ g ∈ L, g.1 ∈ V ∧ f g.2 = 1)
    (e : E) (g : W × Δ) (a : A) :
    part A f L V e (MonoidAlgebra.single (g : (W × Δ) ⧸ L.toSubgroup) a) =
      if f g.2 = e then MonoidAlgebra.single (g.1 : W ⧸ V.toSubgroup) a else 0 := by
  obtain ⟨h1, h2⟩ := out_gen f L V hL g
  rw [part, MonoidAlgebra.liftNC_single, h1, h2]
  split_ifs <;> simp

theorem part_transition (f : Δ →* E) {L L' : OpenSubgroup (W × Δ)} {V V' : OpenSubgroup W}
    (hL : ∀ g ∈ L, g.1 ∈ V ∧ f g.2 = 1) (hL' : ∀ g ∈ L', g.1 ∈ V' ∧ f g.2 = 1) (h : L ≤ L') (hV : V ≤ V') (e : E)
    (x : ArtinSoluble.Iwasawa.Level A L) :
    ArtinSoluble.Iwasawa.transition A hV (part A f L V e x) = part A f L' V' e (ArtinSoluble.Iwasawa.transition A h x) := by
  induction x using ArtinSoluble.Iwasawa.Level.induction with
  | single g a => rw [ArtinSoluble.Iwasawa.transition_single, part_single f L V hL, part_single f L' V' hL']; split_ifs <;> simp
  | add x y hx hy => simp only [map_add, hx, hy]

theorem sum_part [Fintype E] (f : Δ →* E) (L U : OpenSubgroup (W × Δ)) (V : OpenSubgroup W) (hL : ∀ g ∈ L, g.1 ∈ V ∧ f g.2 = 1)
    (ι : W →ₜ* W × Δ) (hι : ∀ w, ι w = (w, 1)) (hV : ∀ w ∈ V, ι w ∈ U) (hle : L ≤ U) (r : E → Δ)
    (hr : ∀ d, ((1 : W), (r (f d))⁻¹ * d) ∈ U) (y : ArtinSoluble.Iwasawa.Level A L) :
    ∑ e, ArtinSoluble.Iwasawa.levelMap A ι V U hV (part A f L V e y) *
        MonoidAlgebra.single (((1 : W), r e) : (W × Δ) ⧸ U.toSubgroup) 1 = ArtinSoluble.Iwasawa.transition A hle y := by
  induction y using ArtinSoluble.Iwasawa.Level.induction with
  | add x y hx hy => simp only [map_add, add_mul, Finset.sum_add_distrib, hx, hy]
  | single g a =>
    rw [Finset.sum_eq_single (f g.2)]
    · rw [part_single f L V hL, if_pos rfl, ArtinSoluble.Iwasawa.levelMap_single, MonoidAlgebra.single_mul_single, mul_one,
        ArtinSoluble.Iwasawa.transition_single, ← QuotientGroup.mk_mul]
      congr 1
      refine QuotientGroup.eq.2 ?_
      rw [hι]
      have e : ((g.1, (1 : Δ)) * ((1 : W), r (f g.2)))⁻¹ * g = ((1 : W), (r (f g.2))⁻¹ * g.2) := by ext <;> simp
      rw [e]; exact hr _
    · intro b _ hb
      rw [part_single f L V hL, if_neg (Ne.symm hb), map_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
end gen

theorem lev_mono {U V : OpenSubgroup (WeightGroup D)} (h : U ≤ V) (n : ℕ) : lev D U n ≤ lev D V n :=
  fun _ hg => ⟨h ((mem_lev D).1 hg).1, ((mem_lev D).1 hg).2⟩

set_option maxHeartbeats 800000 in
def slice (z : WeightDiamondIwasawaAlgebra D c) {n : ℕ} (e : DiamondGroupModPow D n) : WeightIwasawaAlgebra D c :=
  ArtinSoluble.Iwasawa.mk (fun V => part c.O (red D n) (lev D V n) V e (ArtinSoluble.Iwasawa.proj (lev D V n) z)) fun U V h => by
    rw [← ArtinSoluble.Iwasawa.transition_proj (lev_mono D h n) z]
    exact part_transition (red D n) (fun g hg => (mem_lev D).1 hg) (fun g hg => (mem_lev D).1 hg) _ h e _

def approx (z : WeightDiamondIwasawaAlgebra D c) (n : ℕ) : LevelWeightDiamondAlgebra D c n :=
  show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from ∑ e : DiamondGroupModPow D n, MonoidAlgebra.single e (slice D c z e)

set_option maxHeartbeats 800000 in
theorem eventually_proj_liftS_approx (z : WeightDiamondIwasawaAlgebra D c) (U : OpenSubgroup (WeightGroup D × Dg D)) : ∀ᶠ n in atTop,
    ArtinSoluble.Iwasawa.proj U (liftLevelToIwasawa D c (approx D c z n)) = ArtinSoluble.Iwasawa.proj U z := by
  filter_upwards [eventually_sub U] with n hn
  let V : OpenSubgroup (WeightGroup D) := U.comap (inl' D).toMonoidHom (inl' D).continuous
  have hd : ∀ d : Dg D, red D n d = 1 → ((1 : WeightGroup D), d) ∈ U := fun d hd => by
    refine hn (Multiplicative.toAdd d) fun i => ?_
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact congrFun (congrArg Multiplicative.toAdd hd) i
  have hle : lev D V n ≤ U := fun g hg => by
    obtain ⟨h1, h2⟩ := (mem_lev D).1 hg
    have e := U.mul_mem (show inl' D g.1 ∈ U from h1) (hd _ h2)
    rwa [show inl' D g.1 * ((1 : WeightGroup D), g.2) = g by
      refine Prod.ext ?_ ?_
      · exact mul_one _
      · exact one_mul _] at e
  have hc : ∀ e : DiamondGroupModPow D n, MonoidAlgebra.coeff (show MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D n) from approx D c z n) e = slice D c z e :=
    fun e => by simp [approx, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [liftS_eq_sum, map_sum]
  simp only [hc, map_mul, inW_apply, ArtinSoluble.Iwasawa.proj_of]
  rw [← ArtinSoluble.Iwasawa.transition_proj hle z]
  have hp : ∀ x : WeightIwasawaAlgebra D c, ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.push c.O (inl' D) x) =
      ArtinSoluble.Iwasawa.levelMap c.O (inl' D) V U (ArtinSoluble.Iwasawa.mem_of_mem_comap _ U) (ArtinSoluble.Iwasawa.proj V x) := fun x => rfl
  simp only [hp, slice, ArtinSoluble.Iwasawa.proj_mk]
  refine sum_part (red D n) (lev D V n) U V (fun g hg => (mem_lev D).1 hg) (inl' D) (fun w => rfl) _ hle diamondRepresentativeLift
    (fun d => hd _ ?_) _
  rw [map_mul, map_inv, red_liftD, inv_mul_cancel]

theorem lim_surjective (l : bS D c →+* WeightDiamondIwasawaAlgebra D c) (hl : ∀ s x, IsLimS D c s x ↔ l s = x) : Function.Surjective l := fun z =>
  ⟨show ∀ n, LevelWeightDiamondAlgebra D c n from approx D c z, (hl _ _).1 <| isIwasawaUltralimit_of_cLim (finite_level D) <| cLim_of_eventually_proj_eq
    (fun U => by
      have hfree : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
      filter_upwards [hfree (eventually_proj_liftS_approx D c z U)] with n hn
      exact hn.symm) (cLim_const_seq z)⟩

end ArtinGaloisProofs.f2_22
