import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.Part09
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
open Cv B2 HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {sq : Om}

def CentralUniformiserPow (pi : P ka K → Kˣ) (v : P ka K) (n : ℤ) : Fam ka K k := tp pi fun _ => Finsupp.single v n
theorem centralUniformiserPow_add (v : P ka K) (n m : ℤ) : (CentralUniformiserPow pi v (n + m) : Fam ka K k) = CentralUniformiserPow pi v n * CentralUniformiserPow pi v m := by
  rw [CentralUniformiserPow, CentralUniformiserPow, CentralUniformiserPow, ← WhittakerUnfolding.torus_family_add]; congr 1; funext _; simp [Finsupp.single_add]
theorem Zc_natCast_mul_eq_pow₂ (v : P ka K) (n : ℤ) (m : ℕ) : (CentralUniformiserPow pi v (m * n) : Fam ka K k) = CentralUniformiserPow pi v n ^ m := by
  induction m with
  | zero => funext V; simp only [CentralUniformiserPow, tp, Nat.cast_zero, zero_mul, Finsupp.single_zero, pow_zero]; exact WhittakerUnfolding.uniformizerDiagonal_zero₂
  | succ m ih => rw [pow_succ, ← ih, ← centralUniformiserPow_add]; congr 1; push_cast; ring
theorem mul_Zc_comm (v : P ka K) (n : ℤ) (g : Fam ka K k) : g * CentralUniformiserPow pi v n = CentralUniformiserPow pi v n * g := funext fun V => (WhittakerUnfolding.pw_const_mul_eq_mul_pw_const _ (g V)).symm
theorem centralUniformiserPow_mem_center (v : P ka K) (n : ℤ) : (CentralUniformiserPow pi v n : Fam ka K k) ∈ Subgroup.center _ := Subgroup.mem_center_iff.2 (mul_Zc_comm v n)
theorem ad_Zc (v : P ka K) (n : ℤ) : IsAdelicFamily (CentralUniformiserPow pi v n : Fam ka K k) := WhittakerUnfolding.isAdelicFamily_tp_of_units _ _
theorem isDeg_Zc (hp : ∀ V, B.IsUnif V (pi V : K)) (v : P ka K) (n : ℤ) : IsDeg (CentralUniformiserPow pi v n : Fam ka K k) (k * (n * v.deg)) := by
  have := WhittakerUnfolding.isDeg_tp_hd hp (k := k) fun _ => Finsupp.single v n
  rwa [WhittakerUnfolding.hd_eq_sum_deg, Finset.sum_const, WhittakerUnfolding.deg_single, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem sum_integral_central_periodization (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (kt : EigenformDecompositionPremises) {N} {v : P ka K} {t χ} {D : Fam ka K (k + 1) → Om} (hD : IsLeftRightInvariantOfLevel ⊤ N D) (hs : ScT False v t χ D)
    (m : ℕ) (hm : 1 ≤ m) (d : ℤ) : ∃ D' : Fam ka K (k + 1) → Om, (∀ g, ¬ IsAdelicFamily g → D' g = 0) ∧ IsCuspFormWithoutCentralCharacter N D' ∧ ScT False v t χ D' ∧
      (∀ g, D' (g * CentralUniformiserPow pi v m) = D' g) ∧ ∀ N' f, IsCuspFormWithoutCentralCharacter N' f → (∀ (n : ℤ) g, f (g * CentralUniformiserPow pi v (m * n)) = f g) →
        ∑ d' ∈ Finset.range ((k + 1) * (m * v.deg)), NormalisedIntegralInDegree d' (D' * f) = NormalisedIntegralInDegree d (D * f) := by
  set e : ℕ := (k + 1) * (m * v.deg) with he
  have he0 : (0 : ℤ) < e := by have := E.deg v; exact_mod_cast (by positivity : 0 < (k + 1) * (m * v.deg))
  have hz : ∀ n : ℤ, IsDeg (CentralUniformiserPow pi v (m * n) : Fam ka K (k + 1)) (e * n) := fun n => by
    convert isDeg_Zc (k := k + 1) E.un v (m * n) using 1; rw [he]; push_cast; ring
  let D' : Fam ka K (k + 1) → Om := fun g => if IsAdelicFamily g ∧ (e : ℤ) ∣ d - dg g then D (g * CentralUniformiserPow pi v (m * ((d - dg g) / e))) else 0
  have dm : ∀ g y : Fam ka K (k + 1), IsAdelicFamily g → IsAdelicFamily y → ∀ a, IsDeg y a → dg (g * y) = dg g + a := fun g y hg hy a ha =>
    (isDeg_iff_degree_eq E (ad_mul hg hy)).1 (WhittakerUnfolding.deg_mul ((isDeg_iff_degree_eq E hg).2 rfl) ha)
  have hK : ∀ g y : Fam ka K (k + 1), IsAdelicFamily g → (∀ V, y V ∈ Kx _ V) → ∀ c, (∀ g, IsAdelicFamily g → D (g * y) = c * D g) → D' (g * y) = c * D' g := fun g y hg hy c h => by
    simp only [D', ad_iff (WhittakerUnfolding.ad_K hy), dm g y hg (WhittakerUnfolding.ad_K hy) 0 (WhittakerUnfolding.deg_K hy), add_zero]
    split_ifs
    · rw [mul_assoc, mul_Zc_comm, ← mul_assoc, h _ (ad_mul hg (ad_Zc _ _))]
    · simp
  have s1 : ScT False v t χ D' := ⟨hs.1, hs.2.1, hs.2.2.1, fun g hg h hh a b => hK g _ hg (fun V => by
    by_cases e : V = v
    · subst e; simpa using hh
    · rw [Pi.mulSingle_eq_of_ne e]; exact one_mem _) _ fun g hg => hs.2.2.2 g hg h hh a b⟩
  have s2 : IsCuspFormWithoutCentralCharacter N D' := kt.sc ka K Om gen K0 om ψ k E.fr N v D' hD.1 (fun g hg γ => by
      have : dg (cst γ * g) = dg g := by
        rw [dm _ g (E.cst γ) hg _ ((isDeg_iff_degree_eq E hg).2 rfl), (isDeg_iff_degree_eq E (E.cst γ)).1 ((E.p.g0 ka K Om gen K0 om ψ _ E.fr).2.1 γ).2, zero_add]
      simp only [D', WhittakerUnfolding.ad_mul_iff' (E.cst γ), this]
      split_ifs
      · rw [← hD.2 _ (ad_mul hg (ad_Zc _ _)) γ trivial 1 fun V => cong_one V _, mul_one, mul_assoc]
      · rfl)
    (fun g h hg hh => by
      rw [hK g h hg (fun V => (hh V).1) 1 fun g hg => by
        have := hD.2 g hg 1 trivial h hh
        rwa [show (cst 1 : Fam ka K (k + 1)) = 1 from rfl, one_mul, ← one_mul (D g)] at this, one_mul])
    ⟨t, χ, s1.1, s1.2.1, s1.2.2.1, fun g hg h hh a => s1.2.2.2 g hg h hh a False.elim⟩
  refine ⟨D', fun g hg => if_neg fun h => hg h.1, s2, s1, fun g => ?_, fun N' f hf hi => ?_⟩
  · by_cases hg : IsAdelicFamily g
    · have h1 := hz 1
      rw [mul_one, mul_one] at h1
      simp only [D', ad_iff (ad_Zc v m), dm g _ hg (ad_Zc v m) _ h1, ← sub_sub, dvd_sub_self_right]
      split_ifs with h
      · rw [mul_assoc, ← centralUniformiserPow_add, Int.sub_ediv_of_dvd _ (dvd_refl _), Int.ediv_self he0.ne']; congr 3; ring
      · rfl
    · simp only [D', ad_iff (ad_Zc v m), hg, false_and, if_false]
  · have hm1 := Int.emod_nonneg d he0.ne'
    have hm2 := Int.emod_lt_of_pos d he0
    rw [Finset.sum_eq_single (d % e).toNat]
    · rw [Int.toNat_of_nonneg hm1, ← II_sub_deg_mul_central E kt (hasFiniteMassInDegree_mul E kt hD hf d) (ad_Zc _ _) (hz (d / e)) (centralUniformiserPow_mem_center _ _), Int.emod_def, NormalisedIntegralInDegree, NormalisedIntegralInDegree]
      congr 1; funext g
      simp only [cut]
      split_ifs with h
      · simp only [Pi.mul_apply, hi, D', h.1, (isDeg_iff_degree_eq E h.1).1 h.2, sub_sub_cancel, dvd_mul_right, and_self, if_true, Int.mul_ediv_cancel_left _ he0.ne']
      · rfl
    · intro b hb hne
      refine normalisedIntegralInDegree_eq_zero E kt fun g hg hd => ?_
      simp only [Pi.mul_apply, D', (isDeg_iff_degree_eq E hg).1 hd]
      rw [if_neg, zero_mul]
      rintro ⟨-, c, hc⟩
      apply hne
      rw [show d = b + e * c by omega, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by simp only [Finset.mem_range] at hb; omega)]; simp
    · intro h; exfalso; apply h; simp only [Finset.mem_range]; omega

theorem orth (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (kt : EigenformDecompositionPremises) {S : Finset (P ka K)} {v : P ka K} (hv : v ∉ S) (hS : ∃ V, V ∉ insert v S) {N : B.HDiv ka K}
    (hN : ∀ V, V ∉ insert v S → N V = 0) {t} {χ : AddChar K Om} {D φ₀ φ : Fam ka K (k + 1) → Om} {A} (hD : IsLeftRightInvariantOfLevel ⊤ N D) (hs : ScT False v t χ⁻¹ D)
    (h0 : IsCuspidalEigenformOrZero sq (insert v S) A φ₀) (hne : φ₀ ≠ 0) (hs0 : ScT False v t χ φ₀) (h1 : IsCuspidalEigenformOrZero sq (insert v S) A φ) (d : ℤ)
    (h : ∀ y, IsSupportedOnPlaces₂ S y → NormalisedIntegralInDegree d (D * fun g => φ₀ (g * y)) = 0) : NormalisedIntegralInDegree d (D * φ) = 0 := by
  have := E.fr.2.2.1
  have eg := fun {A} {φ : Fam ka K (k + 1) → Om} (h : IsCuspidalEigenformOrZero sq (insert v S) A φ) => eq_zero_or_eigenform_of_eigen_cuspidal E (Finset.insert_nonempty v S) hS h
  have per : ∀ φ : Fam ka K (k + 1) → Om, IsCuspidalEigenformOrZero sq (insert v S) A φ → ∃ M : ℕ, 1 ≤ M ∧ ∀ (n : ℤ) g, φ (g * CentralUniformiserPow pi v (M * n)) = φ g := fun φ h => by
    rcases eg h with rfl | ⟨N, ⟨-, -, -, ⟨M, a, b⟩, -⟩, -⟩
    · exact ⟨1, le_rfl, fun _ _ => rfl⟩
    · refine ⟨M, a, fun n g => ?_⟩
      by_cases hg : IsAdelicFamily g
      · rw [mul_Zc_comm, Zc_natCast_mul_eq_pow₂, b g _ hg (ad_Zc _ _) (centralUniformiserPow_mem_center _ _)]
      · rw [h.1 g hg, h.1 _ (by rwa [ad_iff (ad_Zc _ _)])]
  obtain ⟨M, a1, a2⟩ := per φ₀ h0
  obtain ⟨M', b1, b2⟩ := per φ h1
  have hm : 1 ≤ M * M' := Nat.mul_pos a1 b1
  obtain ⟨D', d0, d1, d2, d3, d4⟩ := sum_integral_central_periodization E kt hD hs (M * M') hm d
  have hz := isDeg_Zc (k := k + 1) E.un v (M * M' : ℕ)
  rw [← Nat.cast_mul, ← Nat.cast_mul] at hz
  have a3 : ∀ (n : ℤ) g, φ₀ (g * CentralUniformiserPow pi v ((M * M' : ℕ) * n)) = φ₀ g := fun n g => by rw [Nat.cast_mul, mul_assoc (M : ℤ), a2]
  have b3 : ∀ (n : ℤ) g, φ (g * CentralUniformiserPow pi v ((M * M' : ℕ) * n)) = φ g := fun n g => by rw [mul_comm M, Nat.cast_mul, mul_assoc (M' : ℤ), b2]
  have he : 1 ≤ (k + 1) * (M * M' * v.deg) := by have := E.deg v; exact Nat.mul_pos (by omega) (Nat.mul_pos hm this)
  generalize M * M' = m at *
  generalize (k + 1) * (m * v.deg) = e at *
  obtain ⟨n, f, f', A', _, -, -, c1, c2⟩ := kt.cl ka K Om gen K0 om ψ k E.fr sq N e _ E.sq hD.1 he (ad_Zc v m) (centralUniformiserPow_mem_center v m) hz
  obtain ⟨c, hc⟩ := c1 D' d1 fun g _ => by rw [← mul_Zc_comm, d3]
  obtain ⟨ι, s, u, u1, u2⟩ := decomp E kt.c0 (insert v S) hN d0 c f A' hc fun i => ⟨(c2 i).1, fun V hV => ((c2 i).2.2.2 V hV).1⟩
  have uz : ∀ j g, u j (g * CentralUniformiserPow pi v m) = u j g := fun j g => by
    simpa using (u2 j).2.1 (CentralUniformiserPow pi v m) 1 1 (fun V _ h => WhittakerUnfolding.pw_const_mul_eq_mul_pw_const _ h) (by simpa using d3) g
  have gf : ∀ {A A'} {a b : Fam ka K (k + 1) → Om}, IsCuspidalEigenformOrZero sq (insert v S) A a → IsCuspidalEigenformOrZero sq (insert v S) A' b → ∀ d, HasFiniteMassInDegree d (a * b) := fun ha hb d =>
    hasFiniteMassInDegree_mul E kt (au_top_of_isC0_of_adelic_cst E.cst (exists_isC0_of_ec ha).choose_spec) (exists_isC0_of_ec hb).choose_spec d
  have pe : ∀ a : Fam ka K (k + 1) → Om, (∀ d, HasFiniteMassInDegree d a) → (∀ g, a (g * CentralUniformiserPow pi v m) = a g) → ∀ d, NormalisedIntegralInDegree (d + e) a = NormalisedIntegralInDegree d a := fun a ha h d => by
    rw [← II_sub_deg_mul_central E kt (ha _) (ad_Zc _ _) hz (centralUniformiserPow_mem_center _ _), add_sub_cancel_right]; simp only [h]
  set w := ∑ j ∈ s with IsCuspidalEigenformOrZero sq (insert v S) A.inv (u j), u j with hw
  have w1 : IsCuspidalEigenformOrZero sq (insert v S) A.inv w := (E.CuspidalEigenspace k _ A.inv).sum_mem fun j hj => (Finset.mem_filter.mp hj).2
  have key : ∀ b : Fam ka K (k + 1) → Om, IsCuspidalEigenformOrZero sq (insert v S) A b → (∀ (n : ℤ) g, b (g * CentralUniformiserPow pi v (m * n)) = b g) →
      NormalisedIntegralInDegree d (D * b) = ∑ d' ∈ Finset.range e, NormalisedIntegralInDegree d' (w * b) := fun b hb hi => by
    have s1 : ∀ (s : Finset ι) d', NormalisedIntegralInDegree d' ((∑ j ∈ s, u j) * b) = ∑ j ∈ s, NormalisedIntegralInDegree d' (u j * b) := fun s d' => by
      rw [Finset.sum_mul]; exact (normalisedIntegralInDegree_sum E kt s _ d' fun j _ => gf (u2 j).1.choose_spec hb d').2
    rw [← d4 _ b (exists_isC0_of_ec hb).choose_spec hi, u1]
    simp only [hw, s1]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range e), Finset.sum_filter_of_ne]
    intro j _ hj
    obtain ⟨A₁, hu⟩ := (u2 j).1
    refine ec_congr_off_places hu fun V hV => ?_
    have z : ∀ a : Fam ka K (k + 1) → Om, a = 0 → ∑ d' ∈ Finset.range e, NormalisedIntegralInDegree d' a = 0 := fun a ha =>
      Finset.sum_eq_zero fun _ _ => normalisedIntegralInDegree_eq_zero E kt fun g _ _ => by rw [ha]; rfl
    obtain ⟨-, N₁, p1, p2⟩ := hu.2.resolve_left fun e => hj (z _ (by simp [e]))
    obtain ⟨-, N₂, q1, q2⟩ := hb.2.resolve_left fun e => hj (z _ (by simp [e]))
    obtain ⟨c, c0, hc⟩ := exists_Itg_eq_const_mul_II (k := k + 1) E kt (add_nonneg q1.1 p1.1)
    have au := automorphic_mul_level_add E (au_top_of_isC0_of_adelic_cst E.cst q1) (au_top_of_isC0_of_adelic_cst E.cst p1)
    have it := fun d => hc d _ au (gf hb hu d)
    refine (kt.ot ka K Om gen K0 om ψ _ E.fr sq (N₂ + N₁) e b (u j) V _ _ E.sq (c0_mono E.un (le_add_of_nonneg_right p1.1) q1)
      (au_top_of_isC0_of_adelic_cst E.cst (c0_mono E.un (le_add_of_nonneg_left q1.1) p1)) (by simp [(p2 V hV).1, (q2 V hV).1]) (q2 V hV).2 (p2 V hV).2
      ⟨he, au, fun d => ?_⟩ ?_).symm
    · rw [it, it, pe _ (gf hb hu) fun g => by have := hi 1 g; rw [mul_one] at this; simp [this, uz]]
    · simp only [it, ← Finset.mul_sum]; rw [mul_comm b]; exact mul_ne_zero c0 hj
  rw [key φ h1 b3]
  rcases eg w1 with w0 | w2
  · exact Finset.sum_eq_zero fun _ _ => normalisedIntegralInDegree_eq_zero E kt fun g _ _ => by simp [w0]
  exfalso
  have w3 : ScT False v t χ⁻¹ w := ⟨hs.1, hs.2.1, hs.2.2.1, fun g hg y hy a b => by
    simp only [hw, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (mul_one _).symm.trans ((u2 j).2.1 (Pi.mulSingle v y) 1 _ (fun V hV h => ?_) (fun g => ?_) g)
    · rw [Pi.mulSingle_eq_of_ne fun e : V = v => hV (e ▸ Finset.mem_insert_self _ _)]; simp
    · by_cases hg : IsAdelicFamily g
      · rw [mul_one]; exact d2.2.2.2 g hg y hy a b
      · rw [d0 g hg, d0 _ (by rwa [ad_iff (ad_single _ _)])]; simp⟩
  obtain ⟨y, N', e', y1, ⟨p1, p2, p3⟩, p4⟩ := kt.ir ka K Om gen K0 om ψ k E.fr sq S v A t χ φ₀ w E.sq hv ((eg h0).resolve_left hne) w2 hs0 w3
  have t1 := E.ec_right_translate h0 (u := y) fun V hV => y1 V fun e => hV (Finset.mem_insert_of_mem e)
  have t2 : ∀ (n : ℤ) g, φ₀ (g * CentralUniformiserPow pi v (m * n) * y) = φ₀ (g * y) := fun n g => by rw [mul_assoc, ← mul_Zc_comm, ← mul_assoc, a3]
  have t3 := key _ t1 t2
  rw [h y y1, mul_comm w] at t3
  obtain ⟨c, c0, hc⟩ := exists_Itg_eq_const_mul_II (k := k + 1) E kt p2.1
  have it := fun d => hc d _ p2 (gf t1 w1 d)
  have r1 := per_sum (fun d => DegreeClassIntegral N' d fun g => φ₀ (g * y) * w g) e' p3 e
  have r2 := per_sum (fun d => NormalisedIntegralInDegree d ((fun g => φ₀ (g * y)) * w)) e (pe _ (gf t1 w1) fun g => by
    have := t2 1 g; rw [mul_one] at this; simp [this, hw, uz]) e'
  rw [← t3, mul_zero, mul_comm e] at r2
  refine mul_ne_zero (Nat.cast_ne_zero.2 (by omega : e ≠ 0)) p4 (r1.symm.trans ?_)
  simp only [it, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ r2
end PadicSections.G.FunctionFieldLanglands.ConverseTheoremTwists
