import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.PointIntegral
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.FreenessAtPrimes
noncomputable section
open scoped Matrix Classical
namespace ArtinAllFields.EF.MC.ParallelDensity.PointIntegrality
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri frob)
open RankInduction₂ LocalAtP
variable {p n : ℕ} [hp : Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : ParallelDensity.Mark D S} {O R κ : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Field κ]
  {A : D.Cls} {X : Set (RankInduction₂.WildPrime D.K)} {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : MC.Rep p n R} {Y : ParallelSolutionData M n R} {g a : 𝔾 p}
variable (ι : ℤ_[p] →+* κ)

def bin (a : ℤ_[p]) : PowerSeries κ := (PowerSeries.binomialSeries ℤ_[p] a).map ι

theorem bin_add (a b) : bin ι (a + b) = bin ι a * bin ι b := by simp [bin]
theorem bin_zero : bin ι 0 = 1 := by simp [bin]
theorem bin_one : bin ι 1 = 1 + .X := by rw [bin, ← Nat.cast_one, PowerSeries.binomialSeries_nat]; simp
theorem bin_mul (m : ℕ) (a) : bin ι (m * a) = bin ι a ^ m := by induction m <;> simp [bin_zero, add_mul, bin_add, pow_succ, *]
theorem bin_ne (a) : bin ι a ≠ 0 := left_ne_zero_of_mul_eq_one (b := bin ι (-a)) (by rw [← bin_add, add_neg_cancel, bin_zero])

theorem sep_of (f : R →+* κ) {t} {y : Mat n R} (h : ((toMat t y).charpoly.map f).Separable) {𝔮} (le : 𝔮 ≤ RingHom.ker f) : ParallelDensity.Sep t y 𝔮 := fun _ _ g l =>
  (LocalAtP.TwistedMatrixFreeness.sep_iff (Matrix.charpoly_monic _) g).2 fun z => (LocalAtP.TwistedMatrixFreeness.sep_iff (Matrix.charpoly_monic _) f).1 h (le (l z))

theorem charpoly_toMat_diagonal {B : Type} [CommRing B] (t : Fin n → B) (d) : (toMat t (.diagonal d)).charpoly = ∏ i, (.X - .C (d i)) := by
  rw [← Matrix.charpoly_diagonal]; congr 1; ext i k; by_cases e : i = k <;> simp [Gal.toMat_apply, e]

variable [CharP κ p]

theorem frob_sub (f : PowerSeries κ) (k : ℕ) : (f - 1) ^ p ^ k = f ^ p ^ k - 1 := by
  have : CharP (PowerSeries κ) p := charP_of_injective_algebraMap' κ p
  rw [sub_pow_char_pow, one_pow]

theorem bin_inj : (bin ι).Injective := fun a b e => by_contra fun ne => by
  have e : bin ι (a - b) = 1 := by rw [sub_eq_add_neg, bin_add, e, ← bin_add, add_neg_cancel, bin_zero]
  rw [PadicInt.unitCoeff_spec (sub_ne_zero.2 ne), mul_comm, ← Nat.cast_pow, bin_mul, ← sub_eq_zero, ← frob_sub] at e
  exact ((PadicInt.unitCoeff (sub_ne_zero.2 ne)).isUnit.map ι).ne_zero (by simpa [bin] using congrArg (PowerSeries.coeff 1) (eq_zero_of_pow_eq_zero e))

theorem bin_reg {a} (h : a ≠ 0) : Function.Injective fun i : Fin (n + 1) => bin ι (p ^ i.1 * a) := fun i k e =>
  Fin.ext (Nat.pow_right_injective hp.1.two_le (by exact_mod_cast mul_right_cancel₀ h (bin_inj ι e)))

variable {ι} [PComplete p R] [Finite (ResidueField R)] {σ : R →+* PowerSeries κ} [IsLocalHom σ]

theorem power {b c α β} (eb : σ b = bin ι α) (ec : σ c = bin ι β) (d : α ∣ β) (e : ℕ) : ∃ m : ℕ, c - b ^ m ∈ RingHom.ker σ ⊔ maximalIdeal R ^ e := by
  obtain ⟨a, rfl⟩ := d
  obtain ⟨r, cv⟩ := DensityLemmas.exists_conv fun k => b ^ a.appr k
  have : σ c - σ r = 0 := (Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (PowerSeries κ)) Ideal.IsPrime.ne_top').le <| Ideal.mem_iInf.2 fun e => by
    obtain ⟨k, m, le⟩ := ((cv e).and (Nat.hyperfilter_le_atTop (eventually_ge_atTop e))).exists
    obtain ⟨u, eu⟩ := Ideal.mem_span_singleton.1 (a.appr_spec k)
    replace m := Ideal.pow_right_mono (map_maximalIdeal_le σ) e (Ideal.map_pow σ _ e ▸ Ideal.mem_map_of_mem σ m)
    convert add_mem m (Ideal.mul_mem_left _ (bin ι α ^ a.appr k) (Ideal.pow_le_pow_right (le.trans (Nat.lt_pow_self hp.1.one_lt).le)
      (Ideal.pow_mem_pow (I := maximalIdeal _) (x := bin ι (u * α) - 1) (by simp [PowerSeries.isUnit_iff_constantCoeff, bin, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, -PowerSeries.coeff_zero_eq_constantCoeff]) _))) using 1
    rw [ec, show α * a = a.appr k * α + (p ^ k : ℕ) * (u * α) by push_cast; linear_combination α * eu, bin_add, bin_mul, bin_mul, frob_sub, map_sub, map_pow, eb]; ring
  obtain ⟨k, m⟩ := (cv e).exists
  exact ⟨_, sub_sub_sub_cancel_right c (b ^ a.appr k) r ▸ sub_mem (Ideal.mem_sup_left ((σ.map_sub ..).trans this)) (Ideal.mem_sup_right m)⟩

variable {γ : 𝔾 p → ℤ_[p]} (sl : Y.AtLim) (an : IsAnti D D.F ∅ γ) (hx : ∀ g ∈ D.k.toSubgroup, (Y.x g).map σ = .diagonal fun i => bin ι (p ^ i.1 * γ g))
include sl an hx

theorem tame_sum (v) (ne : γ (ofSeq p (M.φ v)) ≠ 0) : (∀ i, Y.η v i ∈ RingHom.ker σ) ∧ ParallelDensity.Sep Y.t (Y.x (ofSeq p (M.φ v))) (RingHom.ker σ) := by
  obtain ⟨K, _, f, inj⟩ : ∃ (K : Type) (_ : Field K) (f : PowerSeries κ →+* K), Function.Injective f := ⟨FractionRing (PowerSeries κ), inferInstance, _, IsFractionRing.injective _ _⟩
  have sep : ((toMat (σ ∘ Y.t) ((Y.x (ofSeq p (M.φ v))).map σ)).charpoly.map f).Separable := by
    rw [hx _ (K_le D (M.isFrob v).mem), charpoly_toMat_diagonal]
    simpa [Polynomial.map_prod] using Polynomial.separable_prod_X_sub_C_iff.2 (inj.comp (bin_reg (n := n) ι ne))
  refine ⟨congrFun (f := σ ∘ Y.η v) (g := 0) (ChartTransfer₂.orderPoly_injective_of_separable f inj sep ?_), sep_of (f.comp σ) (by rwa [← Polynomial.map_map, ← Matrix.charpoly_map, Gal.map_toMat]) fun r m => (congrArg f m).trans f.map_zero⟩
  have m := (M.pair v).inertia.le rfl
  have := congrArg σ.mapMatrix (sl.chart v)
  rw [map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hx _ m.2, an.unr _ (by simpa using (M.tame.mem v).2) _ m.2 m.1, Gal.map_orderPolyShift] at this
  rw [map_zero, ChartTransfer₂.orderPoly_eq_of_orderPolyShift]; simpa [bin_zero] using this

theorem isSum (sp : Y.Spans) (ht : ∀ j, σ (Y.t j) = .X) (hj : ∀ v, ∃ g ∈ D.k.toSubgroup, (Y.j v).map σ = (Y.x g).map σ) (ram : ∀ w ∈ pPlaces p, ∃ g ∈ w.I ⊓ D.k.toSubgroup, γ g ≠ 0)
    (tame : ∃ 𝔯 ≤ RingHom.ker σ, 𝔯.IsPrime ∧ (p : R) ∈ 𝔯 ∧ ∀ v, ∃ 𝔮, (𝔮 = 𝔯 ∨ 𝔮 = RingHom.ker σ) ∧ (∀ i, Y.η v i ∈ 𝔮) ∧ ParallelDensity.Sep Y.t (Y.x (ofSeq p (M.φ v))) 𝔮) :
    ParallelDensity.IsSum Y (RingHom.ker σ) := by
  have ii {g} (m : g ∈ D.k.toSubgroup) (i : Fin (n + 1)) : σ (Y.x g i i) = bin ι (p ^ i.1 * γ g) := by simpa using congr($(hx g m) i i)
  have off (g) (m : g ∈ D.k.toSubgroup) : Pairwise fun i k => σ (Y.x g i k) = 0 := fun i k e => by simpa [e] using congr($(hx g m) i k)
  have hc {v g} (m : g ∈ (M.w v).I ⊓ D.k.toSubgroup) (i : Fin (n + 1)) : σ (Y.c v g i i) = bin ι (p ^ i.1 * γ g) := by
    obtain ⟨a, ma, e⟩ := hj v
    have := congrArg (·.map σ) (sl.frame v g ⟨(M.w v).I_le_D m.1, m.2⟩)
    simp only [Gal.map_orderMul, e, hx a ma, hx g m.2] at this
    refine mul_left_cancel₀ (bin_ne ι (p ^ i.1 * γ a)) (.trans ?_ (mul_comm ..))
    simpa [Gal.orderMul_apply, Matrix.diagonal_apply] using congr($this.symm i i)
  obtain ⟨g, ⟨gi, (m : g ∈ D.k.toSubgroup)⟩, ne⟩ := ram _ (D.B.place_mem 1)
  refine ⟨fun j => by simp [ht, PowerSeries.X_ne_zero], off, fun v i k e => (hj v).elim fun a h => Eq.trans (congrFun₂ h.2 i k) (off a h.1 e), ?_, fun v => ?_, ?_, ?_, tame⟩
  · have mc := D.galois_k.conj_mem _ D.c_mem _ m
    have m' := mul_mem (inv_mem m) mc
    refine ⟨_, m', by rw [sl.mul _ (inv_mem m) _ mc, Gal.orderMul_transpose, ← DensityLemmas.transpose_complexConjugation_conj_eq_inv sl.toIsPr m]; rfl, fun i k e => ?_⟩
    beta_reduce; rw [RingHom.sub_mem_ker_iff, ii m', ii m']
    refine (bin_reg ι fun z => ne ?_).ne e
    have := an.add _ m _ m'
    rwa [z, mul_inv_cancel_left, an.anti _ m, add_zero, CharZero.neg_eq_self_iff] at this
  · obtain ⟨g, m, ne⟩ := ram _ (M.wild.mem v)
    exact ⟨g, ⟨(M.w v).I_le_D m.1, m.2⟩, fun i k e => by beta_reduce; rw [RingHom.sub_mem_ker_iff, ii m.2, hc m]; exact (bin_reg ι ne).ne e⟩
  · refine (dim_quot_le_card (y := fun _ : Unit => Y.x g 0 0 - 1) (fun _ => by simpa using sl.near g m 0 0) ?_).trans (by simp)
    set I := RingHom.ker σ ⊔ _
    have ker {r} (z : σ r = 0) : r ∈ I.radical := Ideal.le_radical (Ideal.mem_sup_left z)
    have key {c β} (ec : σ c = bin ι β) : c - 1 ∈ I.radical := by
      refine ⟨p ^ (γ g).valuation, DensityLemmas.mem_of_sup fun e => ?_⟩
      obtain ⟨k, h⟩ := power (ii m 0) (c := (c - 1) ^ p ^ (γ g).valuation + 1) (β := ((p ^ (γ g).valuation : ℕ) : ℤ_[p]) * β) (by rw [bin_mul]; simp [ec, frob_sub])
        (.mul_right (by simpa using (PadicInt.unitCoeff_spec ne).dvd) _) e
      convert add_mem (sup_le_sup_right (le_sup_left : _ ≤ I) _ h) (Ideal.mem_sup_left (I.mem_of_dvd (sub_one_dvd_pow_sub_one (Y.x g 0 0) k) (Ideal.mem_sup_right (Ideal.subset_span ⟨(), rfl⟩)))) using 1
      ring
    have mat {y : Mat n R} (h : ∃ g ∈ D.k.toSubgroup, y.map σ = (Y.x g).map σ) (i k) : (y - 1) i k ∈ I.radical := by
      obtain ⟨a, m, e⟩ := h
      replace e : σ (y i k) = σ (Y.x a i k) := congr($e i k)
      rcases eq_or_ne i k with rfl | q
      · simpa using key (e.trans (ii m i))
      · simpa [q] using ker (e.trans (off a m q))
    obtain ⟨𝔯, le, -, mp, tm⟩ := tame
    refine sp _ (ker (le mp)) (fun j => by simpa using key (c := 1 + Y.t j) (β := 1) (by simp [ht, bin_one])) (fun a m => mat ⟨a, m, rfl⟩) (fun v => mat (hj v)) fun v i => ?_
    obtain ⟨_, rfl | rfl, h, -⟩ := tm v
    exacts [ker (le (h i)), ker (h i)]
  · obtain ⟨u₀, n₀⟩ : ∃ u : M.U, γ (M.u u.1 u.2) ≠ 0 := by
      by_contra! z
      obtain ⟨δ, (one : ∀ i, σ (δ i) = 1), e⟩ := wt_mem sl (U := MonoidHom.mker σ)
        (fun r h => ((RingHom.sub_mem_ker_iff σ).1 (DensityLemmas.mem_of_sup fun e => let ⟨y, a, b⟩ := h e
          sub_add_sub_cancel r y 1 ▸ add_mem (Ideal.mem_sup_right b) (Ideal.mem_sup_left ((RingHom.sub_mem_ker_iff σ).2 (Eq.trans a σ.map_one.symm))))).trans σ.map_one)
        (fun v a i => by rw [MonoidHom.mem_mker, hc ((M.units v).mem a), z ⟨v, a⟩, mul_zero, bin_zero]) (D.B.place_mem 1) ⟨gi, m⟩
      have r : ((cp Y g).map σ).eval (bin ι (γ g)) = 0 := by
        rw [← Matrix.charpoly_map, Gal.map_toMat, hx g m, charpoly_toMat_diagonal, Fin.prod_univ_succ]; simp
      exact ne (bin_inj ι (by simpa [e, Polynomial.map_prod, one, sub_eq_zero, bin_zero] using r))
    have : Nonempty M.U := ⟨u₀⟩
    have : IsTrans ℤ_[p] fun a b => b ∣ a := ⟨fun _ _ _ a b => b.trans a⟩
    obtain ⟨u, min⟩ := Directed.finite_le (r := fun a b : ℤ_[p] => b ∣ a) (f := fun u : M.U => γ (M.u u.1 u.2))
      (fun a b => (ValuationRing.dvd_total _ _).elim (⟨a, dvd_rfl, ·⟩) (⟨b, ·, dvd_rfl⟩)) id
    have e := hc ((M.units u.1).mem u.2) 0
    rw [Fin.val_zero, pow_zero, one_mul] at e
    refine ⟨u.1, u.2, 0, fun z => n₀ (zero_dvd_iff.1 ?_), fun v a i => power e (hc ((M.units v).mem a) i) ((min ⟨v, a⟩).mul_left _)⟩
    rw [RingHom.sub_mem_ker_iff, e, map_one, ← bin_zero ι] at z
    exact bin_inj ι z ▸ min u₀

end ArtinAllFields.EF.MC.ParallelDensity.PointIntegrality
