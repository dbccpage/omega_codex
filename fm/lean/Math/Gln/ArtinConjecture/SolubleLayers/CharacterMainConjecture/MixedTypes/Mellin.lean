import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Limit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocity
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.FiniteOrderArtin
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.LinearFormSeries

noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion PowerSeries Lines
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {f g : (Multiplicative ℤ_[p] →* (𝕌 p)ˣ) → 𝕌 p} {χ : K.toSubgroup →* (𝕌 p)ˣ}

variable (f) in
def Mellin : Prop := ∃ M : ℝ, ∀ N : ℕ, ∃ P : Polynomial (𝕌 p), (∀ i, ‖P.coeff i‖ ≤ M) ∧
  ∀ ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ, (∀ x, ν x ^ p ^ N = 1) → f ν = P.eval ↑(ν (.ofAdd 1))

theorem Mellin.mul (a : Mellin f) (b : Mellin g) : Mellin fun ν => f ν * g ν := by
  choose M P a e using a
  choose M' Q b e' using b
  exact ⟨_, fun N => ⟨_, Amice.Bd.mul (a N) (b N), fun ν h => by simp [e N ν h, e' N ν h]⟩⟩

theorem Mellin.sub (a : Mellin f) (b : Mellin g) : Mellin fun ν => f ν - g ν := by
  choose M P a e using a
  choose M' Q b e' using b
  exact ⟨_, fun N => ⟨_, Amice.Bd.sub (a N) (b N), fun ν h => by simp [e N ν h, e' N ν h]⟩⟩

theorem Mellin.eq_zero (a : Mellin f) (n : ℕ)
    (h : ∀ (N : ℕ) (ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ), n < N → (∀ x, ν x ^ p ^ N = 1) → orderOf (ν (.ofAdd 1)) = p ^ N → f ν = 0) :
    f 1 = 0 := by
  choose M P a e using a
  have lt : ‖(p : 𝕌 p)‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (by
    simpa only [Function.comp_def, map_pow, map_natCast, map_zero] using (Z.continuous_ofPadicInt.tendsto _).comp
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (PadicInt.mem_nonunits.1 (PadicInt.p_nonunit (p := p)))))
  suffices ‖f 1 * (p ^ n : ℕ)‖ ≤ M * 0 by rw [mul_zero, norm_le_zero_iff] at this; simpa [NeZero.ne p] using this
  refine ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).const_mul M) fun N => ?_
  rw [e N 1 (by simp), ← norm_pow, ← Nat.cast_pow]
  refine Amice.Bd.norm_eval (a N) _ _ fun z h1 h2 => ?_
  obtain ⟨m, le, o⟩ := (Nat.dvd_prime_pow Fact.out).1 (orderOf_dvd_of_pow_eq_one h1)
  obtain ⟨ν, hν, rfl⟩ := Amice.exists_char (p := p) (N := m) (o ▸ pow_orderOf_eq_one z)
  have up {k} (le : m ≤ k) (x) : ν x ^ p ^ k = 1 := orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_of_pow_eq_one (hν x)).trans (pow_dvd_pow p le))
  exact (e N ν (up le)).symm.trans (h m ν (not_le.1 fun k => h2 (congrArg Units.val (up k _))) hν (orderOf_units.symm.trans o))

def chr (l : Dir p (Cl K.toSubgroup T)) (ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ) : K.toSubgroup →* (𝕌 p)ˣ :=
  (ν.comp l.toMonoidHom).comp (toCl K.toSubgroup T).toMonoidHom

theorem Zero.map_toCl (hL : L.toSubgroup ≤ K.toSubgroup) (h : S ⊆ T) (g : L.toSubgroup) :
    Cl.map hL h (toCl _ T g) = toCl _ S (Subgroup.inclusion hL g) := by rw [← cl_coe, Cl.map_cl _ _ g.2, ← cl_coe]; rfl

theorem Zero.isCh_mul_chr (h : IsCh T χ) (l : Dir p (Cl K.toSubgroup T)) {ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ} {N : ℕ}
    (hν : ∀ x, ν x ^ p ^ N = 1) : IsCh T (χ * chr l ν) := h.mul (.of_cl h.level (ν.comp l.toMonoidHom) fun _ => hν _)

theorem mellin_along (h : IsCh T χ) (F : fr.Form T W) (c) (l m : Dir p (Cl K.toSubgroup T)) (n) :
    Mellin fun ν => coeff n (along F (pt W T (χ * chr l ν)) c m) := by
  have := System.zpFinite h.level
  have (y : Iwasawa W (Cl K.toSubgroup T)) (N : ℕ) : ∃ P : Polynomial (𝕌 p), Amice.Bd 1 P ∧
      ∀ ν : Multiplicative ℤ_[p] →* (𝕌 p)ˣ, (∀ x, ν x ^ p ^ N = 1) → pt W T (χ * chr l ν) y = P.eval ↑(ν (.ofAdd 1)) := by
    obtain ⟨k, hk⟩ := h.pow_eq
    have one (g) : χ g ^ p ^ k = 1 := DFunLike.congr_fun hk g
    let U : OpenSubgroup (Cl K.toSubgroup T) := ⟨_, IsFiniteZpModule.isOpen_range_pow (Cl K.toSubgroup T) (k + N)⟩
    induction y using measure_induction (p := p) (W := W) U with
    | add x y a b =>
      obtain ⟨P, a, e⟩ := a
      obtain ⟨Q, b, e'⟩ := b
      exact ⟨_, a.add b, fun ν h => by simp [e ν h, e' ν h]⟩
    | mono a g =>
      obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
      have : ‖(χ g : 𝕌 p)‖ = 1 := (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, NeZero.pos _, congrArg Units.val (one g)⟩).norm_eq_one
      refine ⟨_, Amice.bd_monomial (a := algebraMap W (𝕌 p) a * χ g) (by simpa [this] using Coef.le (p := p) a)
        (Amice.rs N (l (toCl _ T g)).toAdd), fun ν hν => ?_⟩
      rw [map_mul, (Zero.isCh_mul_chr h l hν).pt_of, AlgHom.commutes, Polynomial.eval_monomial, ← Amice.char_eq hν, mul_assoc]; rfl
    | aug r u hu =>
      obtain ⟨g, rfl⟩ := hu
      obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
      refine ⟨0, fun _ => by simp, fun ν hν => ?_⟩
      rw [map_mul, map_sub, powMonoidHom_apply, ← map_pow, (Zero.isCh_mul_chr h l hν).pt_of, map_pow, pow_add, pow_mul, MonoidHom.mul_apply,
        mul_pow, one, one_mul, pow_right_comm, show chr l ν g ^ p ^ N = 1 from hν _]
      simp
  choose P b e using fun g => this (coeff n (arc W m (F g)))
  simp only [along, coeff_mk, Gal.app]
  generalize Fintype.piFinset (δ := fun _ : Fin fr.n => 𝔾 p) _ = s
  refine ⟨∑ g ∈ s, ‖∏ i, c i (g i)‖ * 1, fun N => ⟨∑ g ∈ s, (∏ i, c i (g i)) • P g N, fun i => ?_, fun ν hν => ?_⟩⟩
  · rw [Polynomial.finset_sum_coeff]
    exact norm_sum_le_of_le _ fun g _ => by rw [Polynomial.coeff_smul]; exact norm_mul_le_of_le le_rfl (b g N i)
  · simp [Polynomial.eval_finset_sum, ← e _ N ν hν, ser]

theorem mellin_thetaZeroGerms₂ (z : t.IsZero K T (t.zero K T)) (h : IsCh T χ) {l m} (hl : l ∈ V t K T) (hm : m ∈ V t K T) (n) :
    Mellin fun ν => coeff n (thetaZeroGerms t K T (χ * chr l ν) m) := by
  obtain ⟨k, hk⟩ := h.pow_eq
  obtain ⟨M, P, b, e, -⟩ := Zero.isMellinTransform_thetaZeroSeries z h.level hl (Zero.admissible h hm hk (Z.continuous_ofPadicInt.comp (PadicInt.continuous_choose n)))
  refine ⟨M, fun N => ⟨P N, b N, fun ν hν => ?_⟩⟩
  simp only [← e N ν hν, thetaZeroGerms, Typ.thetaZeroSeries, coeff_mk]
  exact congrArg _ (funext fun g => mul_right_comm _ _ _)

theorem isGerms_thetaZeroGerms (hp : p ≠ 2) (ht : t.Good) (H : Zeta.HasCochains t) : IsGerms t (thetaZeroGerms t) := by
  refine ⟨fun a n => PolyFn.comp_mem (Subgroup.subtype _) (Zero.poly a.level _ n), fun _ _ _ _ _ => Zero.double,
    fun {K T χ} a w hw φ hφ => ⟨1, norm_one, fun l hl => ⟨1, map_one _, PowerSeries.ext fun n => ?_⟩⟩, fun {K T χ} a L hL ψ hψ ker => ?_⟩
  · obtain ⟨k, hk⟩ := a.pow_eq
    have c := Zero.admissible a.toIsCh hl hk (Z.continuous_ofPadicInt.comp (PadicInt.continuous_choose n))
    beta_reduce
    rw [one_mul, one_sub_mul, map_sub, ← Zero.translate]
    simp only [thetaZeroGerms, Typ.thetaZeroSeries, coeff_mk, ← map_sub, ContinuousMonoidHom.comp_toFun, Zero.map_toCl]
    exact H.zero_norm ht a.le a.level (Zero.not_subset a) hw hφ (NeZero.pos _) c.1 c.2
  · obtain ⟨u, u1, hu⟩ := Zero.artin hp ht H ⟨hψ, a.le, a.et⟩ hL ker
    refine ⟨u, u1, fun l hl => ⟨.C u, by simp, (Zero.mellin_thetaZeroGerms (l := l.comp (Cl.map hL subset_rfl)) (Zero.isZero ht H (Zero.at_res a hL))
      (a.toIsCh.res hL) fun w hw g => by
        rw [ContinuousMonoidHom.comp_toFun, Zero.map_toCl]; exact hl w hw (Subgroup.inclusion hL g)).ext Z.continuous_ofPadicInt
      ((Amice.IsMellinTransform.const u).mul (.prod (fun i => Zero.mellin_thetaZeroGerms (Zero.isZero ht H a) (a.toIsCh.mul (hψ.pow i)) hl) _)) fun N ν hν => ?_⟩⟩
    simp only [ContinuousMonoidHom.comp_toFun, Zero.map_toCl]
    refine (hu _ (Zero.isCh_mul_chr a.toIsCh l hν)).trans ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    exact congrArg (u * ·) (Finset.prod_congr rfl fun i _ => congrArg _ (funext fun g => mul_right_comm _ _ _))

end ArtinSoluble.C.Mix
