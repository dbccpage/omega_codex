import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.TorusShift
import Gln.AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.InfinitelyManyPlaces
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k a : ℕ}

theorem rankin_selberg_unequal_rank_holds : Howe → WhittakerPartialMean → PoincareSeriesUnfolding → SL → LC → ShintaniFormulaPlacewise → FormDeterminedByMirabolicWhittaker → EulerProductRankinSelbergExpansion → G0 → G1 → T0 → UnipotentGroupFacts → C0 → B0 → WhittakerFunctionUniqueness₂ → Four → CuspFormTwistsAndAdjoints → Lo.HoweSubgroupProperties → SymmetricFunctionAlgebra.SchurFunctionExistsUnique → R2 := by
  intro how wp unf sl lc sw ln eu g0 g1 tt na c0 b0 wu fo tw hl se ka K Om _ _ _ _ gen K1 om1 ψ k fr1 sq S k' A A' hsq hk ⟨_, φ₀, hφ⟩ ⟨hk', φ₀', hφ'⟩
  obtain ⟨a, rfl⟩ : ∃ a, k' = a + 1 := ⟨k' - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = a + 1 + m + 1 := ⟨k - (a + 2), by omega⟩
  obtain ⟨K0, om, wd, hK⟩ := ((g1 ka K Om gen K1 om1 ψ 0 fr1).2 S).1
  have fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ := ⟨fr1.1, fr1.2.1, fr1.2.2.1, fr1.2.2.2.1, wd, fr1.2.2.2.2.2⟩
  have fi : IsGlobalCharacterFrame ka K Om gen K0 om ψ⁻¹ := ⟨fr1.1, fr1.2.1, fr1.2.2.1, fr1.2.2.2.1, wd, fun h => fr1.2.2.2.2.2 (inv_eq_one.1 h)⟩
  have := fr.1
  have := fr.2.2.1
  have hI := FunctionFieldLFunctionRoots.infPl_holds ka K fr.2.1
  obtain ⟨V₀⟩ : Nonempty (B.HPlace ka K) := inferInstance
  choose pi' hpi' using wd.2.2.1
  let pi : B.HPlace ka K → Kˣ := fun V => Units.mk0 (pi' V) fun h => B.Voc_unif_ne_zero V (hpi' V) (by simp [h])
  have hpi : ∀ V, B.IsUnif V (pi V : K) := hpi'
  clear_value pi
  obtain ⟨m₁, H1⟩ := (how ka K Om gen K0 om ψ⁻¹ _ fi sq pi S A hsq hpi hK).2 φ₀ hφ
  obtain ⟨m₂, H2⟩ := (how ka K Om gen K0 om ψ _ fr sq pi S A' hsq hpi hK).2 φ₀' hφ'
  obtain ⟨φ₁, E1, H1, -⟩ := H1 (m₁ + m₂ + 1) (by omega)
  obtain ⟨φ₂, E2, H2, -⟩ := H2 (m₁ + m₂ + 1) (by omega)
  have hM : 1 ≤ m₁ + m₂ + 1 := by omega
  generalize m₁ + m₂ + 1 = M at H1 H2 hM
  obtain ⟨N₁, W, p1, q1, G⟩ := exists_isHoweTypeEigenform_translate g0 g1 wu fo tw hl fi hsq hpi hM E1 H1
  obtain ⟨N₂, W', p2, q2, G'⟩ := exists_isHoweTypeEigenform_translate g0 g1 wu fo tw hl fr hsq hpi hM E2 H2
  let N₃ : B.HDiv ka K := Finsupp.onFinset S (fun V => if V ∈ S then M + 2 * M * a else 0) fun V h => by_contra fun c => h (if_neg c)
  have p3 : 0 ≤ N₃ := fun V => by
    show (0 : ℤ) ≤ if V ∈ S then (M : ℤ) + 2 * M * a else 0
    split_ifs <;> positivity
  obtain ⟨N, n1, n2, n3, q⟩ : ∃ N, N₁ ≤ N ∧ N₂ ≤ N ∧ N₃ ≤ N ∧ ∀ V, V ∉ S → N V = 0 :=
    ⟨N₁ + N₂ + N₃, (le_add_of_nonneg_right p2).trans (le_add_of_nonneg_right p3), (le_add_of_nonneg_left p1).trans (le_add_of_nonneg_right p3),
      le_add_of_nonneg_left (add_nonneg p1 p2), fun V hV => by simp [N₃, q1 V hV, q2 V hV, hV]⟩
  have p := p1.trans n1
  replace G := G N n1 q
  replace G' := G' N n2 q
  generalize (fun g => φ₁ (g * HoweTorusElement _ pi S M)) = φ at G
  generalize (fun g => φ₂ (g * HoweTorusElement _ pi S M)) = φ' at G'
  have hs : ∀ V, ∃ (s : (Fin (a + 1 + (m + 1)) → ℤ) → Om) (s' : (Fin (a + 1) → ℤ) → Om), V ∉ S → SymmetricFunctionAlgebra.IsSch (A V) s ∧ SymmetricFunctionAlgebra.IsSch (A' V) s' := fun V => by
    by_cases hV : V ∈ S
    · exact ⟨0, 0, fun h => absurd hV h⟩
    obtain ⟨s, h, -⟩ := se Om _ _ (G.2.2.1.2 V hV).2.2.1 (G.2.2.1.2 V hV).2.1
    obtain ⟨s', h', -⟩ := se Om _ _ (G'.2.2.1.2 V hV).2.2.1 (G'.2.2.1.2 V hV).2.1
    exact ⟨s, s', fun _ => ⟨h, h'⟩⟩
  choose s s' hs using hs
  have ad1 : ∀ b, IsAdelicFamily (1 : Fam ka K b) := fun b => ad_of_forall_mem_Kx fun V => one_mem _
  have adb : ∀ b (x : Fam ka K (a + 1)), IsAdelicFamily x → IsAdelicFamily (bd x (1 : Fam ka K b)) := fun b x h =>
    (b0 ka K Om gen K0 om ψ _ fr b x x 1 1).2.1.2 ⟨h, ad1 b⟩
  have at' := adelic_torus_power pi (CanonicalTorusShift a m K0)
  have tc := bd_tp_canonicalTorusShift_comm (a := a) m pi K0
  let κ : Fam ka K (a + 1) → Om := fun h => W (bd h (1 : Fam ka K (m + 1)) * tp pi (CanonicalTorusShift a m K0))
  have κr : ∀ g h, κ (g * h) = W (bd g (1 : Fam ka K (m + 1)) * tp pi (CanonicalTorusShift a m K0) * bd h (1 : Fam ka K (m + 1))) := fun g h => by
    simp only [κ]
    rw [blockDiagonal_mul_one, mul_assoc, tc h, mul_assoc]
  have κK : ∀ g h, IsInPrincipalCongruenceLevel N h → κ (g * h) = κ g := fun g h hh => by
    rw [κr]
    exact G.2.2.2.2.1 _ _ (((b0 ka K Om gen K0 om ψ _ fr (m + 1) h h 1 1).2.2.1 N).2 ⟨hh, fun V => cong_one₂ V _⟩)
  have pi1 : ∀ x, ψ x * ψ⁻¹ x = 1 := fun x => by rw [← AddChar.mul_apply, mul_inv_cancel, AddChar.one_apply]
  have c1 : (cst 1 : Fam ka K (a + 1)) = 1 := rfl
  have wb : IsDualWhittakerEquivariant om ψ N κ := by
    refine ⟨⟨p, fun g _ γ hγ h hh => by rw [Subgroup.mem_bot.1 hγ, c1, one_mul, κK g h hh]⟩, fun n g hn hg => ?_⟩
    simp only [κ]
    have un : Up (bd n (1 : Fam ka K (m + 1))) := ⟨adb _ n hn.1, fun V => (unipotent_upperLeftEmbedding_iff (x := n V) (m + 1)).2 (hn.2 V)⟩
    rw [blockDiagonal_mul_one, mul_assoc, G.2.1.1 _ _ un (adelic_mul (adb (m + 1) g hg) at'), ← mul_assoc]
    have : psN om ψ⁻¹ (k := a + 1 + m) (bd (a := a + 1) (b := m + 1) n (1 : Fam ka K (m + 1))) = psN om ψ⁻¹ n := congrArg (fun x => ψ⁻¹ (om x)) (funext fun V => superdiagonal_sum_upperLeftEmbedding m (n V))
    rw [this, psN, psN, pi1, one_mul]
  have im : IsMirabolicCuspidal₂ N φ := by
    obtain ⟨h1, h2⟩ := (c0 ka K Om gen K0 om ψ _ fr N φ).1.1 G.1
    exact ⟨⟨p, fun g hg γ _ => h1.2 g hg γ trivial⟩, fun j h3 h4 => h2 j h3 (by omega)⟩
  have e : a + 1 + 1 + m = a + 1 + m + 1 := by omega
  obtain ⟨φ'', w1, w2⟩ := wp ka K Om gen K0 om ψ⁻¹ (a + 1) fi m (a + 1 + m) e N φ W _ im G.2.1 at'
  have po := fun g hg => finite_and_po_bd_eq V₀ (na ka K Om gen K0 om ψ⁻¹ (a + 1) fi).2.1 (fun γ => ((g0 ka K Om gen K0 om ψ _ fr).2.1 γ).1) w1 (adb 1 g hg)
  simp only [cast_blockDiagonal_one_assoc] at po
  obtain ⟨C, hC⟩ := sl ka K Om gen K0 om ψ (a + 1 + m + 1) fr N
  obtain ⟨d₀, hd₀⟩ := degree_lt_of_blockDiagonal_torus_ne_zero (φ := φ) (C := C) hpi (fun g D h1 h2 => by simpa using hC φ g D 1 G.1 h1 h2 (by omega)) G.1.2.1
    (g0 ka K Om gen K0 om ψ _ fr).2.1 (fun g hg => ⟨((g0 ka K Om gen K0 om ψ _ fr).1 g g hg hg).2.1, by
      obtain ⟨⟨D, hD, -⟩, h⟩ := tt ka K Om gen K0 om ψ _ fr g hg
      exact ⟨D, hD, (h D pi hpi).2 hD⟩⟩) _ at'
  obtain ⟨c, hc, hu⟩ := unf ka K Om gen K0 om ψ a fr
  obtain ⟨c', hc', hL⟩ := lc ka K Om gen K0 om ψ a fr pi S M N hpi hM ⟨p, by simp⟩ q fun z hz h hh =>
    hm_of_cong_of_le (hpi z) (by simpa [N₃, hz] using n3 z) hh
  refine ⟨(d₀ - hd (t0 a K0) (a + 1)).toNat, fun d hd' => ?_⟩
  obtain ⟨fin, u⟩ := hu pi N (hd (t0 a K0) (a + 1) + d) φ' W' κ hpi G'.1 G'.2.1 wb fun g hg => (po g hg).1
  have sq0 : sq ≠ 0 := fun h => by
    rw [h] at hsq
    exact (Nat.card_pos (α := ka)).ne' (by exact_mod_cast (hsq.symm.trans (zero_pow two_ne_zero)))
  rw [itg_eq_zero_of_eq_zero, hL _ _ _ _ _ fin, finsum_divisors_eq_finprod_append hs (fun x => (Nat.card ka : Om) ^ de x * (κ * W') (tp pi x)) _ (fun i z hz => by simp [t0, hK z hz])
    (sq ^ (2 * de (t0 a K0) - (m + 1) * d) * W (tp pi (t0 _ K0)) * W' (tp pi (t0 _ K0))) d,
    eu ka K Om gen K0 om ψ _ fr (m + 1) S A A' s s' d fun V hV => ⟨(G.2.2.1.2 V hV).2.2.1, (G'.2.2.1.2 V hV).2.2.1, (G.2.2.1.2 V hV).2.1, (G'.2.2.1.2 V hV).2.1, hs V hV⟩] at u
  · simpa [hc.ne', hc'.ne', zpow_ne_zero _ sq0, whittaker_ne_zero_at_base_torus g1 ln hl fi hsq hpi hK hM G, whittaker_ne_zero_at_base_torus g1 ln hl fr hsq hpi hK hM G'] using u
  · intro E hE T t1 t2
    simp only [Pi.mul_apply, κ]
    rw [bd_mul_tp_canonicalTorusShift, whittaker_tp_add_eq_prod_mul sw fi hsq hpi G.2.2.1 G.2.1 (fun V hV => (hs V hV).1) T t1 _ (fun i V hV => by
        refine Fin.addCases (m := a + 1) (n := m + 1) (fun i => ?_) (fun i => ?_) i <;> simp [t2 _ V hV]),
      whittaker_tp_add_eq_prod_mul sw fr hsq hpi G'.2.2.1 G'.2.1 (fun V hV => (hs V hV).2) T t1 _ t2, de_torusShift_eq, hE, modulus_degree_add, ← hsq, Finset.prod_mul_distrib,
      ← zpow_natCast, ← zpow_mul]
    have h1 : (∏ V ∈ T, s V fun i => Fin.append E (0 : Fin (m + 1) → B.HDiv ka K) i V) = ∏ V ∈ T, s V (Fin.append (fun i => E i V) 0) :=
      Finset.prod_congr rfl fun V _ => congrArg _ (append_zero_divisor_apply E V)
    have h2 : sq ^ (2 * de (t0 a K0) - (m + 1) * d) = sq ^ (((2 : ℕ) : ℤ) * (de (t0 a K0) + de E)) * sq ^ (-(de E + (m + 1) * d)) * sq ^ (-de E) := by
      rw [← zpow_add₀ sq0, ← zpow_add₀ sq0]; congr 1; push_cast; ring
    rw [h2, ← h1]
    exact (by intros; ring : ∀ x y z u v w r : Om, x * (y * u * v * (z * w * r)) = x * y * z * v * r * (u * w)) _ _ _ _ _ _ _
  · exact ⟨p, fun g _ γ hγ h hh => by rw [Subgroup.mem_bot.1 hγ, c1, one_mul, Pi.mul_apply, Pi.mul_apply, κK g h hh, G'.2.2.2.2.1 g h hh]⟩
  · intro n g hn hg
    rw [Pi.mul_apply, Pi.mul_apply, G'.2.1.1 n g hn hg, ← wb.2 n g hn hg]
    ring
  · intro g hg z hz
    refine ⟨fun h0 => ?_, fun h hh => ?_⟩
    · have tz : (bd g (1 : Fam ka K (m + 1)) * tp pi (CanonicalTorusShift a m K0)) z = UpperLeftEmbedding (m + 1) (g z) := by
        rw [Pi.mul_apply, show tp pi (CanonicalTorusShift a m K0) z = 1 from torusPow_eq_one_of_forall_eq_zero _ fun i => by simp only [CanonicalTorusShift, Finsupp.smul_apply, hK z hz, smul_zero], mul_one]
        rfl
      obtain ⟨⟨n, h, h1, h2, h3⟩, -⟩ := mirabolic_mem_unipotent_mul_howe_of_ne_zero g1 hl fi hpi hK hM G hz (left_ne_zero_of_mul h0) (tz ▸ mir_blockEmbedding m (g z))
      exact unipotent_mul_howe_of_upperLeftEmbedding (b := m + 1) h1 h2 (tz.symm.trans h3)
    · rw [Pi.mul_apply, Pi.mul_apply, κr, blockDiagonal_mulSingle_one, G.2.2.2.2.2 z hz _ (hm_upperLeftEmbedding (m + 1) hh), G'.2.2.2.2.2 z hz _ hh, superdiagonal_sum_upperLeftEmbedding]
      linear_combination (κ g * W' g) * pi1 (om (Pi.single z (Lo.sd h)))
  · intro g hg hd1
    rw [Pi.mul_apply, (po g hg).2]
    refine mul_eq_zero_of_left (by_contra fun h0 => ?_) _
    obtain ⟨n, h1, h2⟩ := w2 _ (adb 1 g hg) h0
    rw [cast_blockDiagonal_one_assoc] at h2
    have := hd₀ n g _ h1 (adb (m + 1) g hg) hd1 h2
    omega
end PadicSections.G.FunctionFieldLanglands.B2
