import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.EpsilonSize
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.GammaRatio
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonGammaBounds
open ArtinGalois.Par ArtinGalois.FieldTowers DworkFamily.St ArtinGalois.PW
open ArtinGalois.Aut (Sph)

variable {k : Fld} [NumberField k] [IsCMField k]

theorem one_add_le_prod {m : Multiset ℂ} {z : ℂ} (h : z ∈ m) : 1 + ‖z‖ ≤ (m.map fun z => 1 + ‖z‖).prod := by
  rw [← Multiset.cons_erase h, Multiset.map_cons, Multiset.prod_cons]
  refine le_mul_of_one_le_right (by positivity) ?_
  refine Multiset.prod_induction (fun y : ℝ => 1 ≤ y) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun y hy => ?_
  obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hy
  exact le_add_of_nonneg_right (norm_nonneg w)

theorem one_add_norm_le_cond_of_mem_infinitesimalChar (f : RamanujanSelberg.Form k) (τ : k →+* ℂ) {z : ℂ} (h : z ∈ ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f τ) : 1 + ‖z‖ ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  have one : ∀ σ, (1 : ℝ) ≤ ((ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f σ).map fun z => 1 + ‖z‖).prod := fun σ => by
    refine Multiset.prod_induction (fun y : ℝ => 1 ≤ y) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun y hy => ?_
    obtain ⟨w, -, rfl⟩ := Multiset.mem_map.1 hy
    exact le_add_of_nonneg_right (norm_nonneg w)
  refine (one_add_le_prod h).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_left ?_ (one_le_cF f))
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ)]
    exact le_mul_of_one_le_right (zero_le_one.trans (one τ)) (Finset.one_le_prod₀ fun σ _ => one σ)
  · exact zero_le_one.trans (Finset.one_le_prod₀ fun σ _ => one σ)

theorem inf_par (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) {f : RamanujanSelberg.Form k} (hf : Sph f.φ) :
    ∃ P : InfinitePlace k → Multiset (ℤ × ℂ),
      (∀ w, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ, OfForm r f φ → φ.co w (IsTotallyComplex.isComplex w) = P w) ∧
      (∀ w, (P w).card = f.n) ∧
      ∀ w, ∀ c ∈ P w, |c.2.re| ≤ 1 / 2 - 1 / ((f.n : ℝ) ^ 2 + 1) ∧ ‖c.2‖ ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f ∧
        |(c.1 : ℝ)| ≤ 2 * ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  obtain ⟨a, ε, r, h⟩ := hT.llc.2.2.1
  obtain ⟨φ, hφ⟩ := ofForm_ex hT.comp h hf
  refine ⟨fun w => φ.co w (IsTotallyComplex.isComplex w), fun w a' ε' r' h' φ' hφ' => ?_, fun w => ?_, fun w c hc => ?_⟩
  · obtain ⟨⟨-, he⟩, -, -⟩ := ArtinGaloisProofs.LocalParameterResInd.family_iso_iff.1 (fIso_of_ofForm hT.comp h hf (ofForm_r hT.llc h' h hφ') hφ)
    exact congrFun (congrFun he w) _
  · obtain ⟨hn, -⟩ := id hφ
    rw [hn]
    exact φ.dimC w _
  · have he := (hT.ms a ε r h k f φ hf hφ).2.2 w (IsTotallyComplex.isComplex w) c hc
    obtain ⟨e1, e2⟩ := (hT.conductorInfCharCompat₂ k f hf).2.2 a ε r h φ hφ w (IsTotallyComplex.isComplex w)
    have m1 := one_add_norm_le_cond_of_mem_infinitesimalChar f _ (z := c.2 + (c.1 : ℂ) / 2) (by rw [e1]; exact Multiset.mem_map_of_mem _ hc)
    have m2 := one_add_norm_le_cond_of_mem_infinitesimalChar f _ (z := c.2 - (c.1 : ℂ) / 2) (by rw [e2]; exact Multiset.mem_map_of_mem _ hc)
    refine ⟨he, ?_, ?_⟩
    · have := norm_add_le (c.2 + (c.1 : ℂ) / 2) (c.2 - (c.1 : ℂ) / 2)
      rw [show c.2 + (c.1 : ℂ) / 2 + (c.2 - (c.1 : ℂ) / 2) = 2 * c.2 by ring, norm_mul, Complex.norm_two] at this
      linarith
    · have := norm_sub_le (c.2 + (c.1 : ℂ) / 2) (c.2 - (c.1 : ℂ) / 2)
      rw [show c.2 + (c.1 : ℂ) / 2 - (c.2 - (c.1 : ℂ) / 2) = (c.1 : ℂ) by ring, Complex.norm_intCast] at this
      linarith

theorem prod_bd {α : Type} (g : α → ℂ) (m : Multiset α) {B : ℝ} (h : ∀ x ∈ m, ‖g x‖ ≤ B) :
    ‖(m.map g).prod‖ ≤ B ^ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x m ih =>
    have hx := h x (Multiset.mem_cons_self x m)
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul hx (ih fun y hy => h y (Multiset.mem_cons_of_mem hy)) (norm_nonneg _) ((norm_nonneg _).trans hx)

def gammaIndices (Tw : Tower2 k) (P : InfinitePlace k → Multiset (ℤ × ℂ)) : Multiset (ℕ × ℂ) :=
  ∑ w : InfinitePlace k, (Tw.l w.embedding ×ˢ P w).map fun x => ((2 * x.1 + x.2.1).natAbs, x.2.2)

theorem gamInf_eq (Tw : Tower2 k) (P : InfinitePlace k → Multiset (ℤ × ℂ)) (s : ℂ) :
    gamInf Tw P s = ((gammaIndices Tw P).map fun y => fac y.1 y.2 s).prod := by
  unfold gamInf gammaIndices
  have key : ∀ (T : Finset (InfinitePlace k)) (g : InfinitePlace k → Multiset (ℕ × ℂ)) (φ : ℕ × ℂ → ℂ),
      ((∑ w ∈ T, g w).map φ).prod = ∏ w ∈ T, ((g w).map φ).prod := fun T g φ => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert w T hw ih => rw [Finset.sum_insert hw, Finset.prod_insert hw, Multiset.map_add, Multiset.prod_add, ih]
  rw [key]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun x _ => ?_)
  simp only [Function.comp_apply, fac, Int.natAbs_abs]
  rw [show ((|2 * x.1 + x.2.1| : ℤ) : ℂ) = (((2 * x.1 + x.2.1).natAbs : ℕ) : ℂ) by
    rw [← Int.natCast_natAbs, Int.cast_natCast]]

set_option maxHeartbeats 800000 in
theorem gam_facts (hT : ArtinGalois.AutomorphicAnalyticInputs.Tree) (Tw : Tower2 k) (R : ℕ) (x₀ : ℝ) :
    ∃ (A K₁ : ℝ) (J : ℕ), ∀ π : Form k, π.out.1.n ≤ R →
      DifferentiableOn ℂ (ArtinGalois.AsaiFamilyMasses.gam Tw π) {u | u.re < ArtinGalois.AsaiFamilyMasses.th R} ∧
      (∀ u : ℂ, -x₀ ≤ u.re → u.re ≤ ArtinGalois.AsaiFamilyMasses.th R / 2 →
        ‖ArtinGalois.AsaiFamilyMasses.gam Tw π u‖ ≤ K₁ * (ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 * (1 + ‖u‖)) ^ A) ∧
      ∃ Z : Finset ℂ, Z.card ≤ J ∧ (∀ z ∈ Z, z.re ≤ -ArtinGalois.AsaiFamilyMasses.th R) ∧ ∀ (u : ℂ) (ρ : ℝ), -x₀ ≤ u.re →
        u.re ≤ ArtinGalois.AsaiFamilyMasses.th R / 2 → 0 < ρ → ρ ≤ 1 → (∀ z ∈ Z, ρ ≤ ‖u - z‖) → ArtinGalois.AsaiFamilyMasses.gam Tw π u ≠ 0 ∧
          ‖(ArtinGalois.AsaiFamilyMasses.gam Tw π u)⁻¹‖ ≤ K₁ * ρ ^ (-(J : ℝ)) * (ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 * (1 + ‖u‖)) ^ A := by
  set t := ArtinGalois.AsaiFamilyMasses.th R with ht
  have t0 : 0 < t := by rw [ht, ArtinGalois.AsaiFamilyMasses.th]; positivity
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge (x₀ + 1)
  obtain ⟨A, K, hA, hK, hfac⟩ := fac_bd hT.stirlingBound x₀ t J₀ t0 hJ₀
  let L : ℕ := (∑ w : InfinitePlace k, ((Tw.l w.embedding).map Int.natAbs).sum)
  let c : ℝ := 4 + 2 * L
  let q : ℕ := Fintype.card (InfinitePlace k) * (Tw.N * R)
  let B : ℝ := K * c ^ A
  have hc : 1 ≤ c := by simp only [c]; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hK (Real.one_le_rpow hc hA.le)
  refine ⟨A * q, B ^ q, J₀ * q, fun π hπ => ?_⟩
  set f := π.out.1
  obtain ⟨P, hP, hcard, hb⟩ := inf_par hT (f := f) π.out.2.1
  have descentField2 : ∀ u, ArtinGalois.AsaiFamilyMasses.gam Tw π u = ((gammaIndices Tw P).map fun y => fac y.1 y.2 u).prod := fun u => by
    rw [ArtinGalois.AsaiFamilyMasses.gam, ← gamInf_eq]
    congr 1
    funext w
    have ex : ∃ Q, ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ φ, OfForm r π.out.1 φ → φ.co w (IsTotallyComplex.isComplex w) = Q :=
      ⟨P w, hP w⟩
    rw [dif_pos ex]
    obtain ⟨a, ε, r, h⟩ := hT.llc.2.2.1
    obtain ⟨φ, hφ⟩ := ofForm_ex hT.comp h π.out.2.1
    exact (ex.choose_spec a ε r h φ hφ).symm.trans (hP w a ε r h φ hφ)
  have hn : (f.n : ℝ) ≤ R := by exact_mod_cast hπ
  have hC : 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := ArtinGaloisProofs.a12_ht.cond_one_le f
  have hy : ∀ y ∈ gammaIndices Tw P, |y.2.re| ≤ 1 / 2 - t ∧ ∀ u : ℂ,
      1 + ‖y.2‖ + (y.1 : ℝ) + ‖u‖ ≤ c * (ArtinGalois.AutomorphicAnalyticInputs.cond f * (1 + ‖u‖)) := fun y hy => by
    obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hy
    obtain ⟨⟨l, m⟩, hx, rfl⟩ := Multiset.mem_map.1 hw
    obtain ⟨hl, hm⟩ := Multiset.mem_product.1 hx
    obtain ⟨b1, b2, b3⟩ := hb w m hm
    refine ⟨b1.trans ?_, fun u => ?_⟩
    · rw [ht, ArtinGalois.AsaiFamilyMasses.th]
      gcongr
    · have hL : l.natAbs ≤ L :=
        (Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Int.natAbs hl)).trans
          (Finset.single_le_sum (f := fun w : InfinitePlace k => ((Tw.l w.embedding).map Int.natAbs).sum)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
      have h1 : ((2 * l + m.1).natAbs : ℝ) ≤ 2 * L + 2 * ArtinGalois.AutomorphicAnalyticInputs.cond f := by
        have e1 : (2 * l + m.1).natAbs ≤ 2 * l.natAbs + m.1.natAbs := by omega
        have e2 : ((2 * l + m.1).natAbs : ℝ) ≤ 2 * (L : ℝ) + (m.1.natAbs : ℝ) := by
          exact_mod_cast e1.trans (by omega)
        have e3 : (m.1.natAbs : ℝ) = |(m.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        linarith
      have hu := norm_nonneg u
      have hL0 := Nat.cast_nonneg (α := ℝ) L
      simp only [c]
      nlinarith [mul_nonneg (sub_nonneg.2 hC) hu, mul_nonneg hL0 hu, mul_nonneg hL0 (sub_nonneg.2 hC),
        mul_nonneg (mul_nonneg hL0 hu) (sub_nonneg.2 hC)]
  have hq : (gammaIndices Tw P).card ≤ q := by
    rw [gammaIndices, Multiset.card_sum]
    refine (Finset.sum_le_sum (g := fun _ => Tw.N * R) fun w _ => ?_).trans (le_of_eq ?_)
    · rw [Multiset.card_map, Multiset.card_product, Tw.card, hcard]
      exact Nat.mul_le_mul le_rfl hπ
    · simp [q]
  have hX : ∀ u : ℂ, 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f * (1 + ‖u‖) := fun u =>
    one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right (norm_nonneg u))
  have hpow : ∀ u : ℂ, ∀ y ∈ gammaIndices Tw P, K * (1 + ‖y.2‖ + (y.1 : ℝ) + ‖u‖) ^ A ≤
      B * (ArtinGalois.AutomorphicAnalyticInputs.cond f * (1 + ‖u‖)) ^ A := fun u y h => by
    rw [show B = K * c ^ A from rfl, mul_assoc, ← Real.mul_rpow (zero_le_one.trans hc) (zero_le_one.trans (hX u))]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ((hy y h).2 u) hA.le) (zero_le_one.trans hK)
  have htop : ∀ (u : ℂ) (z : ℝ), 1 ≤ z → (B * (ArtinGalois.AutomorphicAnalyticInputs.cond f * (1 + ‖u‖)) ^ A * z) ^ (gammaIndices Tw P).card ≤
      B ^ q * z ^ q * (ArtinGalois.AutomorphicAnalyticInputs.cond f * (1 + ‖u‖)) ^ (A * q) := fun u z hz => by
    refine (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB
      (Real.one_le_rpow (hX u) hA.le)) hz) hq).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.rpow_mul (zero_le_one.trans (hX u)), Real.rpow_natCast]
    ring
  refine ⟨?_, fun u hu hu' => ?_, (gammaIndices Tw P).toFinset.biUnion (fun y => (Finset.range J₀).image
    fun j : ℕ => -(1 / 2 + y.2 + (y.1 : ℂ) / 2) - j), ?_, fun z hz => ?_, fun u ρ hu hu' hρ hρ' hZ => ?_⟩
  · rw [funext descentField2]
    suffices ∀ m : Multiset (ℕ × ℂ), (∀ y ∈ m, |y.2.re| ≤ 1 / 2 - t) →
        DifferentiableOn ℂ (fun u => (m.map fun y => fac y.1 y.2 u).prod) {u | u.re < t} from
      this _ fun y h => (hy y h).1
    intro m
    induction m using Multiset.induction_on with
    | empty => intro; simp only [Multiset.map_zero, Multiset.prod_zero]; exact differentiableOn_const 1
    | cons y m ih =>
      intro hm
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (fac_diff y.1 y.2 (by linarith [(abs_le.1 (hm y (Multiset.mem_cons_self y m))).2])).mul
        (ih fun z hz => hm z (Multiset.mem_cons_of_mem hz))
  · rw [descentField2]
    refine (prod_bd _ _ fun y h => ((hfac y.1 y.2 u (hy y h).1 hu hu').1.trans (hpow u y h))).trans ?_
    simpa using htop u 1 le_rfl
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun y _ => Finset.card_image_le).trans ?_)
    simp only [Finset.card_range, Finset.sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul ((Multiset.toFinset_card_le _).trans hq) le_rfl).trans (le_of_eq (Nat.mul_comm _ _))
  · obtain ⟨y, hy', hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨b1, b2⟩ := abs_le.1 (hy y (Multiset.mem_toFinset.1 hy')).1
    have := Nat.cast_nonneg (α := ℝ) y.1
    have := Nat.cast_nonneg (α := ℝ) j
    simp
    linarith
  · have hy' : ∀ y ∈ gammaIndices Tw P, fac y.1 y.2 u ≠ 0 ∧
        ‖(fac y.1 y.2 u)⁻¹‖ ≤ K * ρ ^ (-(J₀ : ℝ)) * (1 + ‖y.2‖ + (y.1 : ℝ) + ‖u‖) ^ A := fun y h =>
      (hfac y.1 y.2 u (hy y h).1 hu hu').2 ρ hρ hρ' fun j hj => hZ _ (Finset.mem_biUnion.2
        ⟨y, Multiset.mem_toFinset.2 h, Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, rfl⟩⟩)
    rw [descentField2]
    refine ⟨Multiset.prod_ne_zero fun h => ?_, ?_⟩
    · obtain ⟨y, h1, h2⟩ := Multiset.mem_map.1 h
      exact (hy' y h1).1 h2
    · rw [← Multiset.prod_map_inv]
      have z1 : 1 ≤ ρ ^ (-(J₀ : ℝ)) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ' (by simp)
      refine (prod_bd _ _ fun y h => ?_).trans ((htop u _ z1).trans (le_of_eq ?_))
      · refine (hy' y h).2.trans (le_trans (le_of_eq (mul_right_comm _ _ _)) ?_)
        exact mul_le_mul_of_nonneg_right (hpow u y h) (zero_le_one.trans z1)
      · rw [← Real.rpow_natCast (ρ ^ (-(J₀ : ℝ))) q, ← Real.rpow_mul hρ.le]
        push_cast
        rw [neg_mul]

end ArtinGaloisProofs.EpsilonGammaBounds
