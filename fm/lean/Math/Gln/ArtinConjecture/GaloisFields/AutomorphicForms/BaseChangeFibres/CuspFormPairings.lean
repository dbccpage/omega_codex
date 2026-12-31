import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BaseChangeFibres
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedDatumApproximation

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def HasPowerSaving (a : Dat F) : Prop := ∃ ϑ : ℝ, 0 < ϑ ∧ Bd ϑ a

theorem one_le_residueCard₄ (v : RamanujanSelberg.Pl F) : 1 ≤ RamanujanSelberg.q v := by
  have : 0 < Ideal.absNorm v.asIdeal :=
    Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  exact Nat.one_le_cast.2 this

theorem bd_mono {ϑ η : ℝ} {a : Dat F} (h : η ≤ ϑ) (ha : Bd ϑ a) : Bd η a := by
  obtain ⟨C, C0, hC⟩ := ArtinGaloisProofs.e_adj.bd_pos ha
  refine ⟨C, fun v m hm => (hC v m hm).trans (mul_le_mul_of_nonneg_left ?_ C0)⟩
  exact Real.rpow_le_rpow_of_exponent_le (one_le_residueCard₄ v) (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg m))

theorem hasPowerSaving_formDatum (hl : LuoRudnickSarnakExponentBound) (f : RamanujanSelberg.Form F) (hf : Sph f.φ) : HasPowerSaving (cuspFormDatum f) := hl F f hf

theorem bd_zero : Bd (F := F) 1 (fun _ _ => (0 : ℂ)) := ⟨0, fun v m _ => by simp⟩

theorem hasPowerSaving_sum {ι : Type} [Fintype ι] {a : ι → Dat F} (h : ∀ i, HasPowerSaving (a i)) :
    HasPowerSaving (fun v m => ∑ i, a i v m) := by
  have key : ∀ s : Finset ι, HasPowerSaving (fun v m => ∑ i ∈ s, a i v m) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simpa using bd_zero (F := F)⟩
    | @insert j s hj ih =>
      obtain ⟨ϑ, h0, hb⟩ := ih
      obtain ⟨η, e0, he⟩ := h j
      obtain ⟨C, hC⟩ := bd_mono (min_le_left ϑ η) hb
      obtain ⟨D, hD⟩ := bd_mono (min_le_right ϑ η) he
      refine ⟨min ϑ η, lt_min h0 e0, D + C, fun v m hm => ?_⟩
      simp only [Finset.sum_insert hj]
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hD v m hm) (hC v m hm))
  exact key _

theorem hasPowerSaving_res {a : Dat F} (h : HasPowerSaving a) : HasPowerSaving (res K a) := by
  obtain ⟨ϑ, h0, C, hC⟩ := h
  refine ⟨ϑ, h0, C, fun w m hm => ?_⟩
  have hf : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos _ _
  refine (hC (w.under (𝓞 F)) (w.asIdeal.inertiaDeg (𝓞 F) * m) (Nat.mul_pos hf hm)).trans (le_of_eq ?_)
  rw [ArtinGaloisProofs.e_adj.q_under (F := F) w, ← Real.rpow_natCast (RamanujanSelberg.q (w.under (𝓞 F))) (ArtinGaloisProofs.e_adj.fd F w),
    ← Real.rpow_mul (ArtinGaloisProofs.e_adj.qpos _).le]
  congr 2
  unfold ArtinGaloisProofs.e_adj.fd
  push_cast
  ring

theorem hasPowerSaving_ind {b : Dat K} (h : HasPowerSaving b) : HasPowerSaving (ind F b) := by
  obtain ⟨ϑ, h0, hb⟩ := h
  obtain ⟨C, C0, hC⟩ := ArtinGaloisProofs.e_adj.bd_pos hb
  refine ⟨ϑ, h0, Module.finrank F K * C, fun v m hm => ?_⟩
  rw [ArtinGaloisProofs.e_adj.ind_eq]
  refine (norm_sum_le _ _).trans ?_
  have key : ∀ w ∈ ArtinGaloisProofs.e_adj.placesOverDegreeDvd K v m, ‖(ArtinGaloisProofs.e_adj.fd F w : ℂ) * b w (m / ArtinGaloisProofs.e_adj.fd F w)‖ ≤
      (w.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F w : ℕ) * (C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m)) := by
    intro w hw
    obtain ⟨hv, hd⟩ := Finset.mem_filter.1 hw
    have hv' : w.under (𝓞 F) = v := by simpa using hv
    have hf := ArtinGaloisProofs.e_adj.fd_pos (F := F) w
    rw [norm_mul, RCLike.norm_natCast]
    have e : RamanujanSelberg.q w ^ ((1 / 2 - ϑ) * (m / ArtinGaloisProofs.e_adj.fd F w : ℕ)) = RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m) := by
      rw [ArtinGaloisProofs.e_adj.q_under (F := F) w, hv', ← Real.rpow_natCast (RamanujanSelberg.q v) (ArtinGaloisProofs.e_adj.fd F w),
        ← Real.rpow_mul (ArtinGaloisProofs.e_adj.qpos _).le, Nat.cast_div hd (by exact_mod_cast hf.ne')]
      congr 1
      field_simp
    have h1 := hC w (m / ArtinGaloisProofs.e_adj.fd F w) (Nat.div_pos (Nat.le_of_dvd hm hd) hf)
    rw [e] at h1
    have he : 1 ≤ w.asIdeal.ramificationIdx (𝓞 F) :=
      w.asIdeal.ramificationIdx_pos (𝓞 F)
    refine mul_le_mul ?_ h1 (norm_nonneg _) (Nat.cast_nonneg _)
    exact_mod_cast Nat.le_mul_of_pos_left _ he
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.sum_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg C0 (Real.rpow_nonneg (ArtinGaloisProofs.e_adj.qpos v).le _))
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 ?_
  rw [← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem pair_symm {a b : Dat F} {c : ℂ} (h : Pair a b c) : Pair b a (star c) := by
  obtain ⟨ha, hb, hl⟩ := h
  refine ⟨hb, ha, (hl.star).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [star_div₀]
  congr 1
  · unfold Z
    rw [← starRingEnd_apply, RCLike.conj_tsum]
    refine tsum_congr fun p => ?_
    simp only [term, map_div₀, map_mul, starRingEnd_apply, star_star]
    simp only [← starRingEnd_apply]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (ArtinGaloisProofs.e_adj.qpos p.1).ne'), ← Complex.exp_conj,
      ← Complex.ofReal_log (ArtinGaloisProofs.e_adj.qpos p.1).le]
    simp [mul_comm]
  · exact Complex.conj_ofReal _

theorem pair_unique {a b : Dat F} {c c' : ℂ} (h : Pair a b c) (h' : Pair a b c') : c = c' :=
  tendsto_nhds_unique h.2.2 h'.2.2

theorem pair_left {a a' b : Dat F} {c : ℂ} (h : Pair a b c) (he : EqAtAlmostAllPlaces a a') (ha : HasPowerSaving a) (ha' : HasPowerSaving a')
    (hb : HasPowerSaving b) : Pair a' b c := by
  obtain ⟨ϑ, p1, b1⟩ := ha
  obtain ⟨η, p2, b2⟩ := ha'
  obtain ⟨ζ, p3, b3⟩ := hb
  exact ArtinGaloisProofs.e_adj.pair_ae (ϑ := min ϑ (min η ζ)) (lt_min p1 (lt_min p2 p3)) (bd_mono (min_le_left _ _) b1)
    (bd_mono ((min_le_right _ _).trans (min_le_left _ _)) b2)
    (bd_mono ((min_le_right _ _).trans (min_le_right _ _)) b3) he h

theorem pair_right {a b b' : Dat F} {c : ℂ} (h : Pair a b c) (he : EqAtAlmostAllPlaces b b') (ha : HasPowerSaving a) (hb : HasPowerSaving b)
    (hb' : HasPowerSaving b') : Pair a b' c := by
  simpa using pair_symm (pair_left (pair_symm h) he hb hb' ha)

theorem pair_adj {b : Dat K} {a : Dat F} {c : ℂ} (hb : Conv b) (h : Pair (ind F b) a c) :
    Pair b (res K a) c := by
  refine ⟨hb, ArtinGaloisProofs.e_adj.res_conv h.2.1, h.2.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [ArtinGaloisProofs.e_adj.ind_Z hb h.2.1 (by simpa using Set.mem_Ioi.1 hx)]

def formFamilySum {ι : Type} [Fintype ι] (f : ι → RamanujanSelberg.Form F) : Dat F := fun v m => ∑ i, cuspFormDatum (f i) v m

theorem hasPowerSaving_formFamilySum (hl : LuoRudnickSarnakExponentBound) {ι : Type} [Fintype ι] {f : ι → RamanujanSelberg.Form F} (hf : ∀ i, Sph (f i).φ) : HasPowerSaving (formFamilySum f) :=
  hasPowerSaving_sum fun i => hasPowerSaving_formDatum hl (f i) (hf i)

theorem datS_formFamilySum {S : RamanujanSelberg.RealIsobaricSum F} (hS : IsSum S) : isobaricSumDatum S = formFamilySum S.f := by
  funext v m
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [hS.1 i]

theorem conv_sum {ι : Type} [Fintype ι] {a : ι → Dat F} (h : ∀ i, Conv (a i)) :
    Conv (fun v m => ∑ i, a i v m) := by
  intro x hx
  refine Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_)
    ((summable_sum fun i (_ : i ∈ Finset.univ) => h i x hx).mul_left (Fintype.card ι : ℝ))
  simp only [term, norm_div, norm_mul, norm_star, ← Finset.sum_div]
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine (mul_le_mul (norm_sum_le _ _) (norm_sum_le _ _) (norm_nonneg (∑ i, a i p.1 (p.2 + 1)))
    (Finset.sum_nonneg fun i _ => norm_nonneg (a i p.1 (p.2 + 1)))).trans ?_
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖a i p.1 (p.2 + 1)‖)
  simp only [← sq, Finset.card_univ] at this ⊢
  exact this

theorem pair_sum {ι : Type} [Fintype ι] {a : ι → Dat F} {b : Dat F} {c : ι → ℂ} (ha : ∀ i, Conv (a i))
    (hb : Conv b) (h : ∀ i, Pair (a i) b (c i)) : Pair (fun v m => ∑ i, a i v m) b (∑ i, c i) := by
  refine ⟨conv_sum ha, hb, (tendsto_finsetSum _ fun i _ => (h i).2.2).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← Finset.sum_div, Z]
  congr 1
  simp only [Z]
  rw [← Summable.tsum_finsetSum fun i _ => ArtinGaloisProofs.e_adj.summable_term (ha i) hb (by simpa using Set.mem_Ioi.1 hx)]
  refine tsum_congr fun p => ?_
  simp [term, Finset.sum_mul, Finset.sum_div]

def cnt {ι : Type} [Fintype ι] (f : ι → RamanujanSelberg.Form F) (g : RamanujanSelberg.Form F) : ℕ :=
  (Finset.univ.filter fun i => Pair.Near (f i) g).card

theorem conv_form (ho : Orth) {g : RamanujanSelberg.Form F} (hg : Sph g.φ) : Conv (cuspFormDatum g) := (ho F g g hg hg).2.1

theorem pair_formFamilySum (ho : Orth) {ι : Type} [Fintype ι] {f : ι → RamanujanSelberg.Form F} (hf : ∀ i, Sph (f i).φ)
    {g : RamanujanSelberg.Form F} (hg : Sph g.φ) : Pair (formFamilySum f) (cuspFormDatum g) (cnt f g : ℂ) := by
  have h := pair_sum (a := fun i => cuspFormDatum (f i)) (fun i => conv_form ho (hf i)) (conv_form ho hg)
    fun i => (ho F (f i) g (hf i) hg).2
  rw [Finset.sum_boole] at h
  exact h

theorem cnt_ae (ho : Orth) (hl : LuoRudnickSarnakExponentBound) {ι κ : Type} [Fintype ι] [Fintype κ] {f : ι → RamanujanSelberg.Form F}
    {f' : κ → RamanujanSelberg.Form F} (hf : ∀ i, Sph (f i).φ) (hf' : ∀ i, Sph (f' i).φ) (he : EqAtAlmostAllPlaces (formFamilySum f) (formFamilySum f'))
    {g : RamanujanSelberg.Form F} (hg : Sph g.φ) : cnt f g = cnt f' g := by
  exact_mod_cast pair_unique
    (pair_left (pair_formFamilySum ho hf hg) he (hasPowerSaving_formFamilySum hl hf) (hasPowerSaving_formFamilySum hl hf') (hasPowerSaving_formDatum hl g hg)) (pair_formFamilySum ho hf' hg)

theorem cnt_adj (ho : Orth) (hl : LuoRudnickSarnakExponentBound) {ι κ : Type} [Fintype ι] [Fintype κ] {q : ι → RamanujanSelberg.Form F}
    {f : κ → RamanujanSelberg.Form K} (hP : ∀ i, Sph (q i).φ) (hf : ∀ i, Sph (f i).φ) {g : RamanujanSelberg.Form K} (hg : Sph g.φ)
    {p : RamanujanSelberg.Form F} (hp : Sph p.φ) (h1 : EqAtAlmostAllPlaces (formFamilySum q) (ind F (cuspFormDatum g))) (h2 : EqAtAlmostAllPlaces (formFamilySum f) (res K (cuspFormDatum p))) :
    cnt q p = cnt f g := by
  have gg := hasPowerSaving_formDatum hl g hg
  have gp := hasPowerSaving_formDatum hl p hp
  have a := pair_symm (pair_adj (conv_form ho hg)
    (pair_left (pair_formFamilySum ho hP hp) h1 (hasPowerSaving_formFamilySum hl hP) (hasPowerSaving_ind gg) gp))
  have h2' : EqAtAlmostAllPlaces (res K (cuspFormDatum p)) (formFamilySum f) := by
    filter_upwards [h2] with v hv m hm using (hv m hm).symm
  have b := pair_left a h2' (hasPowerSaving_res gp) (hasPowerSaving_formFamilySum hl hf) gg
  simpa using pair_unique b (pair_formFamilySum ho hf hg)

theorem mem_iff (ho : Orth) (hl : LuoRudnickSarnakExponentBound) {ι : Type} [Fintype ι] {f : ι → RamanujanSelberg.Form F} (hf : ∀ i, Sph (f i).φ)
    {a : Dat F} (ha : HasPowerSaving a) (he : EqAtAlmostAllPlaces (formFamilySum f) a) {g : RamanujanSelberg.Form F} (hg : Sph g.φ) :
    ¬ Pair a (cuspFormDatum g) 0 ↔ 0 < cnt f g := by
  have h := pair_left (pair_formFamilySum ho hf hg) he (hasPowerSaving_formFamilySum hl hf) ha (hasPowerSaving_formDatum hl g hg)
  constructor
  · intro h0
    rcases Nat.eq_zero_or_pos (cnt f g) with e | e
    · exact absurd (by simpa [e] using h) h0
    · exact e
  · intro hp h0
    exact hp.ne' (by exact_mod_cast pair_unique h h0)

theorem cnt_pos {ι : Type} [Fintype ι] {f : ι → RamanujanSelberg.Form F} {g : RamanujanSelberg.Form F} :
    0 < cnt f g ↔ ∃ i, Pair.Near (f i) g := by
  simp [cnt, Finset.card_pos, Finset.Nonempty]

end ArtinGaloisProofs.BaseChangeFibres
