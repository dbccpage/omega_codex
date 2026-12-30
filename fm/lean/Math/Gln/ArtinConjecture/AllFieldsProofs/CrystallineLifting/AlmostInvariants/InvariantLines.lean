import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.AlmostInvariants.Limits

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open PadicHodge PadicHodge.G SemistableCompatibility.PXiAdicSmallness SemistableCompatibility.CyclotomicTwistedAction₂ Filter

noncomputable section
namespace ArtinAllFieldsProofs.BdRAlmostInvariants

variable {p : ℕ} [Fact p.Prime]

structure Dat (H : Subgroup (Γ p)) (K : PadicCoeffField p) (e : Γ p → Qp p) : Prop where
  hopen : IsOpen (H : Set (Γ p))
  fix : ∀ g ∈ H, ∀ a ∈ K, g a = a
  mem : ∀ g ∈ H, e g ∈ K
  le : ∀ g ∈ H, ‖e g‖ ≤ 1
  cont : ContinuousOn e H

theorem chi_near (L : ℕ) : ∀ᶠ g : Γ p in nhds 1, (p : ℤ_[p]) ^ L ∣ chi g - 1 := by
  have hc : Continuous (chi (p := p)) := Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))
  have hq : (0 : ℝ) < (p : ℝ) ^ (-(L : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  refine ((hc.tendsto 1).eventually (Metric.closedBall_mem_nhds _ hq)).mono fun g hg => ?_
  rw [dist_eq_norm, chi_one, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton] at hg
  exact hg

theorem ev_open {P : Γ p → Prop} (h : ∀ᶠ g in nhds 1, P g) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, P g := by
  obtain ⟨E, _, h⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 h
  exact ⟨_, E.fixingSubgroup_isOpen, h⟩

theorem padicInt_toBdRPlus_eq_algebraMap (z : ℤ_[p]) : zD z = fD p (algebraMap ℤ_[p] (Qp p) z) := (algClosureToBdRPlus_padicInt z).symm

variable {H : Subgroup (Γ p)} {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {e : Γ p → Qp p} {κ : ℕ}

theorem galois_fixes_coefficient_bdRPlus (D : Dat H K e) {g : Γ p} (hg : g ∈ H) {a : Qp p} (ha : a ∈ K) : σDp g (fD p a) = fD p a := by
  rw [galois_algClosureToBdRPlus, D.fix g hg a ha]

theorem net (D : Dat H K e) (κ m : ℕ) : ∃ (C : ℕ) (T : Finset (BdRPlus p)), ∀ x, MemPowAinfAddFiltration κ 0 x →
    (∀ g ∈ H, MemPowAinfAddFiltration κ (m + C) (fD p (e g) * σDp g x - x)) → ∃ t ∈ T, MemPowAinfAddFiltration κ m (x - t) := by
  classical
  have := W.fin_OE K
  have := W.free_coeffFieldIntegers K
  let bs := Module.Free.chooseBasis ℤ_[p] (OE K)
  obtain ⟨cK, hcK⟩ := exists_bdd K κ
  let en : Γ p → OE K := fun g => if hg : g ∈ H then ⟨e g, D.mem g hg, D.le g hg⟩ else 0
  let rho : Γ p → Matrix (Module.Free.ChooseBasisIndex ℤ_[p] (OE K)) (Module.Free.ChooseBasisIndex ℤ_[p] (OE K)) ℤ_[p] :=
    fun g i k => bs.repr (en g * bs i) k
  have hb : ∀ i, ((bs i : OE K) : Qp p) ∈ K ∧ ‖((bs i : OE K) : Qp p)‖ ≤ 1 := fun i => (bs i).2
  have hrho : ∀ g ∈ H, ∀ i, ∑ k, zD (rho g i k) * fD p (bs k : Qp p) = fD p (e g) * fD p (bs i : Qp p) := by
    intro g hg i
    have h1 := congrArg (fun x : OE K => fD p (x : Qp p)) (bs.sum_repr (en g * bs i))
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, Algebra.smul_def, map_sum, map_mul,
      algClosureToBdRPlus_padicInt, Subalgebra.coe_mul] at h1
    simp only [en, dif_pos hg] at h1
    simpa [rho, padicInt_toBdRPlus_eq_algebraMap, en, dif_pos hg] using h1
  have hc : ∀ L : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
      ∀ g ∈ U, (p : ℤ_[p]) ^ L ∣ chi g - 1 ∧ ∀ i k, (p : ℤ_[p]) ^ L ∣ rho g i k - rho 1 i k := by
    intro L
    have hq : (0 : ℝ) < ‖(p : Qp p)‖ ^ L :=
      pow_pos (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) L
    have h1 := (D.cont.continuousAt (D.hopen.mem_nhds H.one_mem)).eventually (Metric.closedBall_mem_nhds (e 1) hq)
    obtain ⟨U, hU, hU'⟩ := ev_open (h1.and (Filter.Eventually.and (D.hopen.mem_nhds H.one_mem) (chi_near L)))
    refine ⟨U, hU, fun g hg => (hU' g hg).2.1, fun g hg => ?_⟩
    obtain ⟨hb1, hgH, hg0⟩ := hU' g hg
    refine ⟨hg0, fun i k => ?_⟩
    rw [dist_eq_norm] at hb1
    have hn : ‖(e g - e 1) / (p : Qp p) ^ L‖ ≤ 1 := by
      rw [norm_div, norm_pow]; exact (div_le_one hq).2 hb1
    let z : OE K := ⟨(e g - e 1) / (p : Qp p) ^ L,
      div_mem (sub_mem (D.mem g hgH) (D.mem 1 H.one_mem)) (pow_mem (natCast_mem K p) L), hn⟩
    have hz : (en g - en 1) * bs i = ((p : ℤ_[p]) ^ L) • (z * bs i) := by
      apply Subtype.ext
      have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      have e1 : ((en g : OE K) : Qp p) = e g := by simp only [en, dif_pos (show g ∈ H from hgH)]
      have e2 : ((en 1 : OE K) : Qp p) = e 1 := by simp only [en, dif_pos H.one_mem]
      have e3 : ((((p : ℤ_[p]) ^ L) • (z * bs i) : OE K) : Qp p) = (p : Qp p) ^ L * ((z : Qp p) * (bs i : Qp p)) := by
        simp [Algebra.smul_def]
      rw [e3, Subalgebra.coe_mul, Subalgebra.coe_sub, e1, e2, show (z : Qp p) = (e g - e 1) / (p : Qp p) ^ L from rfl,
        ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero L hp0)]
    refine ⟨bs.repr (z * bs i) k, ?_⟩
    have := congrArg (fun x => bs.repr x k) hz
    simpa [rho, sub_mul] using this
  obtain ⟨C, T, hT⟩ := SemistableCompatibility.TwistedAlmostInvariantFiniteness.fv H H.one_mem rho hc κ 0 (m + cK)
  let r : Module.Free.ChooseBasisIndex ℤ_[p] (OE K) → ℤ_[p] := fun i => bs.repr 1 i
  have h1r : ∑ i, zD (r i) * fD p (bs i : Qp p) = 1 := by
    have h1 := congrArg (fun x : OE K => fD p (x : Qp p)) (bs.sum_repr 1)
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_smul, Algebra.smul_def, map_sum, map_mul,
      algClosureToBdRPlus_padicInt, Subalgebra.coe_one, map_one] at h1
    simpa [r, padicInt_toBdRPlus_eq_algebraMap] using h1
  refine ⟨cK + C, T.image fun t => ip p ^ cK * ∑ i, zD (r i) * t i, fun x hx hinv => ?_⟩
  let vec : Module.Free.ChooseBasisIndex ℤ_[p] (OE K) → BdRPlus p := fun i => (p : BdRPlus p) ^ cK * fD p (bs i : Qp p) * x
  have hv : SmV κ 0 vec := fun i => smallModXi_mul (hcK _ (hb i).1 (hb i).2) hx
  have hta : TAv H rho κ 0 (m + cK + C) vec := by
    intro g hg i
    have e1 : act rho 0 g vec i - vec i
        = (p : BdRPlus p) ^ cK * fD p (bs i : Qp p) * (fD p (e g) * σDp g x - x) := by
      have e2 : act rho 0 g vec i = ∑ k, zD (rho g i k) * ((p : BdRPlus p) ^ cK * fD p (bs k : Qp p) * σDp g x) := by
        rw [act_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [tw_zero]
        simp only [vec, map_mul, map_pow, map_natCast, galois_fixes_coefficient_bdRPlus D hg (hb k).1]
      have e3 : ∑ k, zD (rho g i k) * ((p : BdRPlus p) ^ cK * fD p (bs k : Qp p) * σDp g x)
          = (∑ k, zD (rho g i k) * fD p (bs k : Qp p)) * ((p : BdRPlus p) ^ cK * σDp g x) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e2, e3, hrho g hg i]; simp only [vec]; ring
    show MemPowAinfAddFiltration κ (m + cK + C) ((act rho 0 g vec - vec) i)
    rw [Pi.sub_apply, e1]
    exact smallModXi_mul (hcK _ (hb i).1 (hb i).2) (by rw [add_assoc]; exact hinv g hg)
  obtain ⟨t, ht, htv⟩ := hT vec hv hta
  refine ⟨_, Finset.mem_image_of_mem _ ht, smallModXi_of_prime_pow_mul (j := cK) ?_⟩
  have e4 : (p : BdRPlus p) ^ cK * (x - ip p ^ cK * ∑ i, zD (r i) * t i) = ∑ i, zD (r i) * (vec i - t i) := by
    have e5 : ∑ i, zD (r i) * (vec i - t i)
        = (∑ i, zD (r i) * fD p (bs i : Qp p)) * ((p : BdRPlus p) ^ cK * x) - ∑ i, zD (r i) * t i := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by simp only [vec]; ring
    rw [e5, h1r]
    linear_combination -(∑ i, zD (r i) * t i) * invPrime_pow_mul_prime_pow (p := p) cK
  rw [e4]
  exact smallModXi_sum _ _ fun i _ => smallModXi_mul (smallModXi_ainf _) (htv i)

def Aff (H : Subgroup (Γ p)) (κ m : ℕ) (f : Γ p → Qp p) (c : Γ p → BdRPlus p) (x : BdRPlus p) : Prop :=
  ∀ g ∈ H, MemPowAinfAddFiltration κ m (fD p (f g) * σDp g x - x - c g)

def Inv (H : Subgroup (Γ p)) (κ : ℕ) (f : Γ p → Qp p) (c : Γ p → BdRPlus p) (x : BdRPlus p) : Prop :=
  ∀ g ∈ H, xiBdRPlus p ^ κ ∣ fD p (f g) * σDp g x - x - c g

theorem inv_scale {f : Γ p → Qp p} {c : Γ p → BdRPlus p} {x : BdRPlus p} (h : Inv H κ f c x) {u : BdRPlus p}
    (hu : ∀ g ∈ H, σDp g u = u) : Inv H κ f (fun g => u * c g) (u * x) := fun g hg => by
  have := dvd_mul_of_dvd_right (h g hg) u
  rw [map_mul, hu g hg]
  convert this using 1; ring

theorem inv_add {f : Γ p → Qp p} {c c' : Γ p → BdRPlus p} {x y : BdRPlus p} (h : Inv H κ f c x) (h' : Inv H κ f c' y) :
    Inv H κ f (fun g => c g + c' g) (x + y) := fun g hg => by
  have := dvd_add (h g hg) (h' g hg)
  rw [map_add]
  convert this using 1; ring

theorem aff_of_inv {f : Γ p → Qp p} {c c' : Γ p → BdRPlus p} {x : BdRPlus p} {cK m : ℕ}
    (hcK : ∀ a : Qp p, a ∈ K → ‖a‖ ≤ 1 → MemPowAinfAddFiltration κ 0 ((p : BdRPlus p) ^ cK * fD p a)) (D : Dat H K e)
    (hf : ∀ g ∈ H, f g ∈ K) (hx : MemPowAinfAddFiltration κ 0 x) (hi : Inv H κ f c x)
    (he : ∀ g ∈ H, ‖f g - e g‖ ≤ ‖(p : Qp p)‖ ^ (m + cK)) (hc : ∀ g ∈ H, MemPowAinfAddFiltration κ m (c g - c' g)) :
    Aff H κ m e c' x := fun g hg => by
  have h1 : MemPowAinfAddFiltration κ (m + cK) ((p : BdRPlus p) ^ cK * fD p (e g - f g) * σDp g x) := by
    rw [mul_comm ((p : BdRPlus p) ^ cK * fD p (e g - f g))]
    exact smallModXi_mul (smallModXi_galoisAction g hx) (small hcK (sub_mem (D.mem g hg) (hf g hg)) (by rw [norm_sub_rev]; exact he g hg))
  rw [mul_assoc] at h1
  have := smallModXi_add (smallModXi_add (smallModXi_of_prime_pow_mul h1) (small_of_xi_pow_dvd (m := m) (hi g hg))) (hc g hg)
  convert this using 1
  rw [map_sub]; ring

theorem compact (D : Dat H K e) (κ : ℕ) (X : ℕ → BdRPlus p) (c : Γ p → BdRPlus p) (hX : ∀ n, MemPowAinfAddFiltration κ 0 (X n))
    (h : ∀ m, ∀ᶠ n in atTop, Aff H κ m e c (X n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L, MemPowAinfAddFiltration κ 0 L ∧ Inv H κ e c L ∧ ∀ m, ∀ᶠ n in atTop, MemPowAinfAddFiltration κ m (X (φ n) - L) := by
  classical
  obtain ⟨φ, hφ, L, hL⟩ := diag (κ := κ) (X := X) fun m => by
    obtain ⟨C, T, hT⟩ := net D κ m
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h (m + C))
    refine ⟨T.image fun t => X N + t, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
    obtain ⟨t, ht, hs⟩ := hT (X n - X N) (smallModXi_sub (hX n) (hX N)) fun g hg => by
      convert smallModXi_sub (hN n hn g hg) (hN N le_rfl g hg) using 1
      rw [map_sub]; ring
    exact ⟨_, Finset.mem_image_of_mem _ ht, by convert hs using 1; ring⟩
  obtain ⟨cK, hcK⟩ := exists_bdd K κ
  refine ⟨φ, hφ, L, ?_, fun g hg => sep κ _ fun m => ?_, hL⟩
  · obtain ⟨n, hn⟩ := (hL 0).exists
    simpa using smallModXi_sub (hX (φ n)) hn
  obtain ⟨n, hn1, hn2, hn3⟩ :=
    ((hL m).and ((hL (m + cK)).and (hφ.tendsto_atTop.eventually (h m)))).exists
  have h1 : MemPowAinfAddFiltration κ (m + cK) ((p : BdRPlus p) ^ cK * (fD p (e g) * σDp g (X (φ n) - L))) := by
    rw [← mul_assoc]; exact smallModXi_mul (hcK _ (D.mem g hg) (D.le g hg)) (smallModXi_galoisAction g hn2)
  have := smallModXi_add (smallModXi_sub (hn3 g hg) (smallModXi_of_prime_pow_mul h1)) hn1
  convert this using 1
  rw [map_sub]; ring

theorem normalize (κ : ℕ) {z : BdRPlus p} (hz : ¬ xiBdRPlus p ^ κ ∣ z) :
    ∃ u, (∀ g : Γ p, σDp g u = u) ∧ MemPowAinfAddFiltration κ 0 (u * z) ∧ ¬ MemPowAinfAddFiltration κ 1 (u * z) := by
  classical
  obtain ⟨c, hc⟩ := exists_smallModXi_prime_pow_mul κ z
  have hne : ∃ j, ¬ MemPowAinfAddFiltration κ j ((p : BdRPlus p) ^ c * z) := by
    by_contra hall
    push Not at hall
    exact hz (((G.isUnit_p_bdRPlus (p := p)).pow c).dvd_mul_left.1 (sep κ _ hall))
  have h0 : Nat.find hne ≠ 0 := fun h => (h ▸ Nat.find_spec hne) hc
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hjs : MemPowAinfAddFiltration κ j ((p : BdRPlus p) ^ c * z) := not_not.1 (Nat.find_min hne (by omega))
  have hjn : ¬ MemPowAinfAddFiltration κ (j + 1) ((p : BdRPlus p) ^ c * z) := by have := Nat.find_spec hne; rwa [hj] at this
  refine ⟨ip p ^ j * (p : BdRPlus p) ^ c, fun g => by rw [map_mul, map_pow, map_pow, galois_invPrime, map_natCast], ?_, fun hs => hjn ?_⟩
  · refine smallModXi_of_prime_pow_mul (j := j) ?_
    rw [Nat.zero_add, show (p : BdRPlus p) ^ j * (ip p ^ j * (p : BdRPlus p) ^ c * z) = (ip p ^ j * (p : BdRPlus p) ^ j) * ((p : BdRPlus p) ^ c * z) by ring,
      invPrime_pow_mul_prime_pow, one_mul]
    exact hjs
  · have := smallModXi_prime_pow_mul j hs
    rw [show (p : BdRPlus p) ^ j * (ip p ^ j * (p : BdRPlus p) ^ c * z) = (ip p ^ j * (p : BdRPlus p) ^ j) * ((p : BdRPlus p) ^ c * z) by ring,
      invPrime_pow_mul_prime_pow, one_mul, Nat.add_comm 1 j] at this
    exact this

theorem lim_line (D : Dat H K e) (κ : ℕ) (f : ℕ → Γ p → Qp p) (c : ℕ → Γ p → Qp p) (ci : Γ p → Qp p)
    (y z : ℕ → BdRPlus p) (hfK : ∀ n, ∀ g ∈ H, f n g ∈ K) (hcK : ∀ n, ∀ g ∈ H, c n g ∈ K) (hciK : ∀ g ∈ H, ci g ∈ K)
    (hc1 : ∀ n, ∀ g ∈ H, ‖c n g‖ ≤ 1)
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ g ∈ H, ‖f n g - e g‖ < ε)
    (hc : ∀ ε > 0, ∀ᶠ n in atTop, ∀ g ∈ H, ‖c n g - ci g‖ < ε)
    (hy : ∀ n, Inv H κ (f n) (fun g => fD p (c n g)) (y n))
    (hz : ∀ n, Inv H κ (f n) 0 (z n)) (hz0 : ∀ n, ¬ xiBdRPlus p ^ κ ∣ z n)
    (z₀ : BdRPlus p) (uniq : ∀ x, Inv H κ e 0 x → ∃ a ∈ K, xiBdRPlus p ^ κ ∣ x - fD p a * z₀) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Y : ℕ → BdRPlus p) (L : BdRPlus p),
      (∀ n, Inv H κ (f (φ n)) (fun g => fD p (c (φ n) g)) (Y n)) ∧
      Inv H κ e (fun g => fD p (ci g)) L ∧ ∀ m, ∀ᶠ n in atTop, MemPowAinfAddFiltration κ m (Y n - L) := by
  classical
  obtain ⟨cK, hK⟩ := exists_bdd K κ
  choose u hu hZ0 hZ1 using fun n => normalize κ (hz0 n)
  let Z : ℕ → BdRPlus p := fun n => u n * z n
  have hZ : ∀ n, Inv H κ (f n) 0 (Z n) := fun n g hg => by
    simpa [Z] using inv_scale (hz n) (fun g _ => hu n g) g hg
  let Pn : ℕ → ℕ → Prop := fun n N => ∃ a ∈ K, MemPowAinfAddFiltration κ 0 ((p : BdRPlus p) ^ N * y n + fD p a * Z n)
  have hex : ∀ n, ∃ N, Pn n N := fun n => by
    obtain ⟨N, hN⟩ := exists_smallModXi_prime_pow_mul κ (y n)
    exact ⟨N, 0, zero_mem K, by simpa using hN⟩
  have hPinv : ∀ n N, ∀ a ∈ K,
      Inv H κ (f n) (fun g => (p : BdRPlus p) ^ N * fD p (c n g)) ((p : BdRPlus p) ^ N * y n + fD p a * Z n) := by
    intro n N a ha g hg
    have := inv_add (inv_scale (hy n) (u := (p : BdRPlus p) ^ N) fun g _ => by simp)
      (inv_scale (hZ n) (u := fD p a) fun g hg => galois_fixes_coefficient_bdRPlus D hg ha) g hg
    simpa using this
  have hq : (0 : ℝ) < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hnear : ∀ m, ∀ᶠ n in atTop, ∀ g ∈ H, ‖f n g - e g‖ ≤ ‖(p : Qp p)‖ ^ m := fun m =>
    (hf _ (pow_pos hq m)).mono fun n h g hg => (h g hg).le
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, Pn n N := by
    suffices ∃ N, ∀ n, Nat.find (hex n) ≤ N by
      obtain ⟨N, hN⟩ := this
      refine ⟨N, fun n => ?_⟩
      obtain ⟨a, ha, hs⟩ := Nat.find_spec (hex n)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hN n)
      refine ⟨(p : Qp p) ^ d * a, mul_mem (pow_mem (natCast_mem K p) d) ha, ?_⟩
      rw [hd]
      convert smallModXi_mono (smallModXi_prime_pow_mul d hs) (Nat.zero_le _) using 1
      rw [map_mul, map_pow, coefficientMap_natCast_prime]; ring
    by_contra hu'
    push Not at hu'
    have big : ∀ i, ∃ n, i < n ∧ i < Nat.find (hex n) := fun i => by
      obtain ⟨n, hn⟩ := hu' (i + (Finset.range (i + 1)).sup fun n => Nat.find (hex n))
      refine ⟨n, ?_, by omega⟩
      by_contra hle
      have := Finset.le_sup (f := fun n => Nat.find (hex n)) (Finset.mem_range.2 (show n < i + 1 by omega))
      omega
    choose ψ hψ1 hψ2 using big
    have hψ : Tendsto ψ atTop atTop := tendsto_atTop_mono (fun i => (hψ1 i).le) tendsto_id
    choose a ha hX using fun i => Nat.find_spec (hex (ψ i))
    let X : ℕ → BdRPlus p := fun i => (p : BdRPlus p) ^ Nat.find (hex (ψ i)) * y (ψ i) + fD p (a i) * Z (ψ i)
    obtain ⟨φ₁, hφ₁, LZ, -, hLZ, hcZ⟩ := compact D κ (fun i => Z (ψ i)) 0 (fun i => hZ0 _) fun m =>
      (hψ.eventually (hnear (m + cK))).mono fun i hi =>
        aff_of_inv hK D (hfK _) (hZ0 _) (hZ _) hi fun g _ => by simpa using smallModXi_zero
    obtain ⟨φ₂, hφ₂, LX, -, hLX, hcX⟩ := compact D κ (fun i => X (φ₁ i)) 0 (fun i => hX _) fun m =>
      (((hψ.comp hφ₁.tendsto_atTop).eventually (hnear (m + cK))).and (eventually_ge_atTop (m + cK))).mono fun i hi =>
        aff_of_inv hK D (hfK _) (hX _) (hPinv _ _ _ (ha _)) hi.1 fun g hg => by
          rw [Pi.zero_apply, sub_zero]
          have h2 := hψ2 (φ₁ i)
          have h3 : i ≤ φ₁ i := hφ₁.id_le i
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show m + cK ≤ Nat.find (hex (ψ (φ₁ i))) by omega)
          rw [hd, show m + cK + d = (m + d) + cK by omega, pow_add, mul_assoc]
          exact smallModXi_mono (smallModXi_prime_pow_mul (m + d) (hK _ (hcK _ g hg) (hc1 _ g hg))) (by omega)
    obtain ⟨α, hα, hα'⟩ := uniq LZ hLZ
    obtain ⟨β, hβ, hβ'⟩ := uniq LX hLX
    have α0 : α ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul, sub_zero] at hα'
      obtain ⟨i, hi⟩ := (hcZ 1).exists
      exact hZ1 _ (by simpa using smallModXi_add hi (small_of_xi_pow_dvd hα'))
    obtain ⟨γ, hγ, hγα⟩ : ∃ γ ∈ K, γ * α = β := ⟨β / α, div_mem hβ hα, div_mul_cancel₀ β α0⟩
    have hrel : xiBdRPlus p ^ κ ∣ LX - fD p γ * LZ := by
      have := dvd_sub hβ' (dvd_mul_of_dvd_right hα' (fD p γ))
      convert this using 1
      rw [← hγα, map_mul]; ring
    obtain ⟨cg, hcg⟩ := exists_smallModXi_prime_pow_mul κ (fD p γ)
    obtain ⟨i, hi1, hi2⟩ := ((hcX 1).and (hφ₂.tendsto_atTop.eventually (hcZ (1 + cg)))).exists
    have h4 : MemPowAinfAddFiltration κ 1 (fD p γ * (Z (ψ (φ₁ (φ₂ i))) - LZ)) := by
      refine smallModXi_of_prime_pow_mul (j := cg) ?_
      rw [← mul_assoc]
      exact smallModXi_mul hcg hi2
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero
      (show Nat.find (hex (ψ (φ₁ (φ₂ i)))) ≠ 0 from fun h0 => by have := hψ2 (φ₁ (φ₂ i)); omega)
    refine Nat.find_min (hex (ψ (φ₁ (φ₂ i)))) (show n' < _ by omega)
      ⟨(a (φ₁ (φ₂ i)) - γ) / (p : Qp p), div_mem (sub_mem (ha _) hγ) (natCast_mem K p), smallModXi_of_prime_pow_mul (j := 1) ?_⟩
    have h5 := smallModXi_add (smallModXi_sub hi1 h4) (small_of_xi_pow_dvd (m := 1) hrel)
    rw [Nat.zero_add]
    convert h5 using 1
    have e1 : fD p (a (φ₁ (φ₂ i)) - γ) = (p : BdRPlus p) * fD p ((a (φ₁ (φ₂ i)) - γ) / (p : Qp p)) := by
      rw [← coefficientMap_natCast_prime, ← map_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]
    rw [map_sub] at e1
    simp only [X, hn', Nat.succ_eq_add_one, pow_succ]
    linear_combination -(Z (ψ (φ₁ (φ₂ i)))) * e1
  choose a ha hX using hN
  let X : ℕ → BdRPlus p := fun n => (p : BdRPlus p) ^ N * y n + fD p (a n) * Z n
  obtain ⟨φ, hφ, L, -, hL, hcL⟩ := compact D κ X (fun g => (p : BdRPlus p) ^ N * fD p (ci g)) hX fun m =>
    ((hnear (m + cK)).and (hc _ (pow_pos hq (m + cK)))).mono fun n hn =>
      aff_of_inv hK D (hfK n) (hX n) (hPinv n N _ (ha n)) hn.1 fun g hg => by
        have h1 := small hK (sub_mem (hcK n g hg) (hciK g hg)) (hn.2 g hg).le
        have h2 := smallModXi_mono (smallModXi_prime_pow_mul N (smallModXi_of_prime_pow_mul h1)) (Nat.le_add_right m N)
        convert h2 using 1
        rw [map_sub]; ring
  have hback : ∀ {f' : Γ p → Qp p} {c' : Γ p → Qp p} {x : BdRPlus p},
      Inv H κ f' (fun g => (p : BdRPlus p) ^ N * fD p (c' g)) x → Inv H κ f' (fun g => fD p (c' g)) (ip p ^ N * x) := by
    intro f' c' x h g hg
    have := inv_scale h (u := ip p ^ N) (fun g _ => by rw [map_pow, galois_invPrime]) g hg
    simpa only [← mul_assoc, invPrime_pow_mul_prime_pow, one_mul] using this
  refine ⟨φ, hφ, fun n => ip p ^ N * X (φ n), ip p ^ N * L, fun n => hback (hPinv _ N _ (ha _)), hback hL, fun m =>
    (hcL (m + N)).mono fun n hn => smallModXi_of_prime_pow_mul (j := N) ?_⟩
  convert hn using 1
  linear_combination (X (φ n) - L) * invPrime_pow_mul_prime_pow (p := p) N

end ArtinAllFieldsProofs.BdRAlmostInvariants
