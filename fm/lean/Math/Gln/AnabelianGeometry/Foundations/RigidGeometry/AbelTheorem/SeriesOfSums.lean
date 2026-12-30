import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.ReductionOfPowers
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.ShiftedSeriesProduct
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section AfS
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B} {M : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem norm_algebraMap_residue_le_one (Y : TiltedEllipticCover E B) (x : κ) : ‖algebraMap κ B x‖ ≤ 1 := by
  obtain ⟨c, rfl⟩ := b.ok.2.1 x
  have h1 := (Y.tt.1.ul.2.2.2.2 c).1
  have h2 := (Y.tt.1.iv.1 (algebraMap κ B (b.r c))).1
  have h3 : ‖b.j c.1‖ ≤ 1 := ((b.ok.2.2.1 c.1).1 c.2)
  rw [← h2]
  calc ‖Y.sh (algebraMap κ B (b.r c))‖ = ‖(Y.sh (algebraMap κ B (b.r c)) - b.j c) + b.j c‖ := by rw [sub_add_cancel]
    _ ≤ max ‖Y.sh (algebraMap κ B (b.r c)) - b.j c‖ ‖b.j c.1‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le h1.le h3

theorem exists_isDiscSeriesOf_red (hM2 : M2) (U : TiltedModelCover X Y) {a : F} (ha : a ∈ IntegralOverChart b M.t) :
    ∃ x ∈ U.C.A, IsDiscSeriesOf U x (fun i => algebraMap (M.Fb i) (U.L i) (M.red i a)) := by
  have haV : ∀ i, a ∈ M.V i := (regular_of_mem_integralOverChart M ha).1
  have hnorm : ∀ j n, ‖S.C.co (X.ex a) j n‖ ≤ 1 := fun j => (((X.xp.2.2 a).2.2.2 j).1).1 (haV _)
  choose cc hcc using fun j n => exists_j_eq_coeff_of_norm_le_one X a j n (hnorm j n)
  have hrd : ∀ j n, U.rd (S.C.co (X.ex a) j n) = algebraMap κ B (b.r (cc j n)) := fun j n => by
    rw [← hcc j n]; exact U.xt.2.1 (cc j n)
  choose NN hNN using fun j => exists_norm_coeff_lt_one_of_lt_neg S.C.toLr (X.ex a) j
  have hz : ∀ j (m : ℤ), m < -(NN j : ℤ) → U.rd (S.C.co (X.ex a) j m) = 0 := fun j m hm => by
    rw [hrd]
    have h := hNN j m hm
    rw [← hcc] at h
    rw [residue_eq_zero_of_norm_j_lt_one _ h, map_zero]
  set cf : LaurentCoefficientFamily r B := fun j n => U.rd (S.C.co (X.ex a) j n) with hcf
  have hex : ∃ x, U.C.co x = cf := by
    refine (U.C.rg cf).2 ⟨⟨1, fun j i => ?_⟩, fun j => ?_⟩
    · simp only [hcf]; rw [hrd]; exact norm_algebraMap_residue_le_one Y _
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_lt_atBot (-(NN j : ℤ))] with m hm
      simp only [hcf]; rw [hz j m hm]
  set x := U.C.of cf with hx
  have hco : U.C.co x = cf := Classical.epsilon_spec hex
  have hSA := (S.C.ft (X.ex a)).1.1 (expansion_mem_A_of_mem_integralOverChart hM2 X ha)
  have hι : S.C.ι = (IntegerSubring₃ k).subtype := X.pl.2.1
  choose dd hdd using fun (p : PolarIndex r) j n => exists_j_eq_polar_coeff (b := b) (S := S) p j n
  have hxA : x ∈ U.C.A := by
    refine (U.C.ft x).1.2 fun j n => ?_
    have h1 := hSA j n
    let fp : PolarIndex r → b.O := fun p => cc p.1 (-((p.2 : ℤ) + 1)) * dd p j n
    let s0 : b.O := cc j n - if n = 0 then cc 0 0 else 0
    have hf : HasSum (fun p => b.j (fp p)) (b.j s0) := by
      convert h1 using 1
      · funext p; simp only [fp, po, hι]; push_cast; rw [map_mul, hcc, hdd]; rfl
      · simp only [s0]; split_ifs <;> push_cast <;> simp [hcc]
    have hfin : {p : PolarIndex r | ¬ ‖b.j (fp p)‖ < 1}.Finite := by
      refine (Finset.univ ×ˢ Finset.range (∑ j', NN j')).finite_toSet.subset fun p hp => ?_
      simp only [Set.mem_ofPred_eq] at hp
      have hle : ‖b.j (fp p)‖ ≤ ‖S.C.co (X.ex a) p.1 (-((p.2 : ℤ) + 1))‖ := by
        simp only [fp]; push_cast; rw [map_mul, norm_mul, hcc, hdd]
        exact mul_le_of_le_one_right (norm_nonneg _) ((S.D.ec p).2.2.2 j n)
      have hlt : ¬ (-((p.2 : ℤ) + 1) < -(NN p.1 : ℤ)) := fun h => hp (lt_of_le_of_lt hle (hNN _ _ h))
      have h3 : p.2 < NN p.1 := by omega
      have h4 : NN p.1 ≤ ∑ j', NN j' := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, Finset.coe_range, Set.mem_Iio, true_and]
      omega
    have h2 := hasSum_algebraMap_residue (B := B) fp s0 hf hfin
    convert h2 using 1
    · funext p
      simp only [fp, po, hco, hcf]
      rw [hrd, U.xt.2.2.1, ← hdd, U.xt.2.1 (dd p j n), map_mul, map_mul]
    · simp only [s0, hco, hcf]; split_ifs <;> simp [hrd, map_sub]
  refine ⟨x, hxA, fun j => ?_⟩
  have htaV := parameter_mem_valuationSubring X j
  have hsh : ∀ m, S.C.co (X.ex (X.ta j ^ NN j * a)) j m = S.C.co (X.ex a) j (m - NN j) := fun m => by
    rw [map_mul, map_pow]; exact coeff_parameter_pow_mul S.C.toLr _ j (X.pl.2.2.2.2 j).2.2.2 _ _ _
  refine ⟨NN j, 1, fun _ => 1, fun _ => X.ta j ^ NN j * a, fun _ => ?_, ?_, fun n => ?_⟩
  · refine ⟨(M.V _).mul_mem _ _ ((M.V _).pow_mem htaV _) (haV _), fun m hm => ?_⟩
    rw [hsh]; exact hNN j _ (by omega)
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
    rw [red_mul_of_mem₅ ((M.V _).pow_mem htaV _) (haV _), red_pow_of_mem₃ htaV, map_mul, map_pow]
  · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul, DiscPowerSeries, PowerSeries.coeff_mk, hco, hcf]
    split_ifs with hn
    · exact hz j n (by omega)
    · rw [hsh]; congr 2
      rw [Int.toNat_of_nonneg (by omega)]; ring

theorem reduction_coeff_eq_zero_of_norm_lt_one (U : TiltedModelCover X Y) (y : F) (j : Fin (r + 1)) (m : ℤ) (h : ‖S.C.co (X.ex y) j m‖ < 1) :
    U.rd (S.C.co (X.ex y) j m) = 0 := by
  obtain ⟨c, hc⟩ := exists_j_eq_coeff_of_norm_le_one X y j m h.le
  rw [← hc, U.xt.2.1 c, residue_eq_zero_of_norm_j_lt_one c (hc ▸ h), map_zero]

theorem discPowerSeries_parameter_pow_mul (U : TiltedModelCover X Y) (j : Fin (r + 1)) {y : F} (hy : y ∈ DiscRegularFunctions X j) (N : ℕ) :
    DiscPowerSeries X U.rd j (X.ta j ^ N * y) = PowerSeries.X ^ N * DiscPowerSeries X U.rd j y := by
  ext m
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [DiscPowerSeries, PowerSeries.coeff_mk]
  rw [map_mul, map_pow, coeff_parameter_pow_mul S.C.toLr _ j (X.pl.2.2.2.2 j).2.2.2 _ _ _]
  split_ifs with hm
  · congr 2; push_cast [hm]; ring
  · exact reduction_coeff_eq_zero_of_norm_lt_one U y j _ (hy.2 _ (by omega))

theorem parameter_pow_mul_mem_discRegularFunctions (j : Fin (r + 1)) {y : F} (hy : y ∈ DiscRegularFunctions X j) (N : ℕ) : X.ta j ^ N * y ∈ DiscRegularFunctions X j := by
  refine ⟨(M.V _).mul_mem _ _ ((M.V _).pow_mem (parameter_mem_valuationSubring X j) _) hy.1, fun m hm => ?_⟩
  rw [map_mul, map_pow, coeff_parameter_pow_mul S.C.toLr _ j (X.pl.2.2.2.2 j).2.2.2 _ _ _]
  exact hy.2 _ (by omega)

theorem isDiscSeriesOf_zero (U : TiltedModelCover X Y) : IsDiscSeriesOf U 0 0 := fun j =>
  ⟨0, 0, Fin.elim0, Fin.elim0, fun e => e.elim0, by simp, fun n => by simp⟩

theorem isDiscSeriesOf_smul (U : TiltedModelCover X Y) (c : B) {x : U.K} {g : ∀ i, U.L i} (h : IsDiscSeriesOf U x g) :
    IsDiscSeriesOf U (U.C.c c * x) (c • g) := by
  intro j
  obtain ⟨N, q, cs, xs, hxs, he, hc⟩ := h j
  refine ⟨N, q, fun e => c * cs e, xs, hxs, ?_, fun n => ?_⟩
  · rw [Pi.smul_apply, mul_smul_comm, he, Finset.smul_sum]; simp only [smul_smul]
  · have hm := U.C.mu (U.C.c c) x j n
    have h2 : HasSum (fun i : ℤ => U.C.co (U.C.c c) j i * U.C.co x j (n - i)) (c * U.C.co x j n) := by
      have e : (fun i : ℤ => U.C.co (U.C.c c) j i * U.C.co x j (n - i)) = fun i => if i = 0 then c * U.C.co x j n else 0 := by
        funext i; rw [U.C.cs]; split_ifs with hi <;> simp [hi]
      rw [e]; exact hasSum_ite_eq 0 _
    rw [hm.unique h2, hc n]
    simp_rw [← smul_smul, ← Finset.smul_sum]
    split_ifs <;> simp [PowerSeries.coeff_smul]

theorem isDiscSeriesOf_add (U : TiltedModelCover X Y) {x x' : U.K} {g g' : ∀ i, U.L i} (h : IsDiscSeriesOf U x g) (h' : IsDiscSeriesOf U x' g') :
    IsDiscSeriesOf U (x + x') (g + g') := by
  intro j
  obtain ⟨N, q, cs, xs, hxs, he, hc⟩ := h j
  obtain ⟨N', q', cs', xs', hxs', he', hc'⟩ := h' j
  have hta := parameter_mem_valuationSubring X j
  refine ⟨N + N', q + q', Fin.append cs cs', Fin.append (fun e => X.ta j ^ N' * xs e) (fun e => X.ta j ^ N * xs' e), ?_, ?_, ?_⟩
  · intro e; refine Fin.addCases (fun e => ?_) (fun e => ?_) e
    · simp only [Fin.append_left]; exact parameter_pow_mul_mem_discRegularFunctions j (hxs e) N'
    · simp only [Fin.append_right]; exact parameter_pow_mul_mem_discRegularFunctions j (hxs' e) N
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, Pi.add_apply]
    have r1 : ∀ e, M.red (X.w j).1 (X.ta j ^ N' * xs e) = M.red _ (X.ta j) ^ N' * M.red _ (xs e) := fun e => by
      rw [red_mul_of_mem₅ ((M.V _).pow_mem hta _) (hxs e).1, red_pow_of_mem₃ hta]
    have r2 : ∀ e, M.red (X.w j).1 (X.ta j ^ N * xs' e) = M.red _ (X.ta j) ^ N * M.red _ (xs' e) := fun e => by
      rw [red_mul_of_mem₅ ((M.V _).pow_mem hta _) (hxs' e).1, red_pow_of_mem₃ hta]
    simp only [r1, r2, map_mul, map_pow]
    set T := algebraMap (M.Fb (X.w j).1) (U.L (X.w j).1) (M.red (X.w j).1 (X.ta j))
    have s1 : ∀ (Nx q0 : ℕ) (c0 : Fin q0 → B) (y0 : Fin q0 → F), ∑ x, c0 x • (T ^ Nx * algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (y0 x))) =
        T ^ Nx * ∑ x, c0 x • algebraMap _ (U.L (X.w j).1) (M.red (X.w j).1 (y0 x)) := fun Nx q0 c0 y0 => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun x _ => (mul_smul_comm _ _ _).symm)
    rw [s1, s1, ← he, ← he']
    ring
  · intro n
    rw [map_add, Pi.add_apply, Pi.add_apply, hc n, hc' n, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, discPowerSeries_parameter_pow_mul U j (hxs _), discPowerSeries_parameter_pow_mul U j (hxs' _),
      mul_smul_comm, ← Finset.mul_sum]
    have e1 := coeff_X_pow_mul_shift (∑ e, cs e • DiscPowerSeries X U.rd j (xs e)) N N' n
    have e2 := coeff_X_pow_mul_shift (∑ e, cs' e • DiscPowerSeries X U.rd j (xs' e)) N' N n
    rw [Nat.add_comm N' N] at e2
    rw [← e1, ← e2]
    split_ifs <;> simp [Finset.mul_sum, map_sum, mul_smul_comm, PowerSeries.coeff_smul]

theorem isDiscSeriesOf_sum (U : TiltedModelCover X Y) {ι : Type} (s : Finset ι) (cs : ι → B) (xs : ι → U.K) (gs : ι → ∀ i, U.L i)
    (h : ∀ e ∈ s, IsDiscSeriesOf U (xs e) (gs e)) :
    IsDiscSeriesOf U (∑ e ∈ s, U.C.c (cs e) * xs e) (∑ e ∈ s, cs e • gs e) := by
  induction s using Finset.induction_on with
  | empty => simpa using isDiscSeriesOf_zero U
  | insert e s he ih =>
    rw [Finset.sum_insert he, Finset.sum_insert he]
    exact isDiscSeriesOf_add U (isDiscSeriesOf_smul U _ (h e (Finset.mem_insert_self _ _)))
      (ih fun e' he' => h e' (Finset.mem_insert_of_mem he'))
end AfS
end PadicSections.G.LocalCurveModels
