import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.CircleDiscRings
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VolumeForm.ChangeAtUniformiser
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.StrictBoundaryNorms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
open Filter Topology Function
noncomputable section
namespace ArtinSoluble.L.Blk.BlockVolumeForm
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
open Circ (reg)

abbrev limitFamilyOfRegular (Δ : Kˣ →ₜ* (reg R)ˣ) : Fam K := ⟨push (reg R).subtype continuous_subtype_val Δ⟩

def toBoundaryRing (Δ : Kˣ →ₜ* (reg R)ˣ) : Hom ⟨Δ⟩ (limitFamilyOfRegular Δ) := ⟨(reg R).subtype, continuous_subtype_val, fun _ => rfl, fun _ => rfl⟩

def Linked (c : ℕ) {A B B' : Fam K} (i : Hom A B) (k : Hom A B') : Prop :=
  ∃ (E E₁ : Fam K) (a : Hom A E) (b : Hom E B') (j : Hom E E₁) (r : Hom B E₁),
    Near c E.δ ∧ Injective j.f ∧ (∀ x, b.f (a.f x) = k.f x) ∧ ∀ x, j.f (a.f x) = r.f (i.f x)

theorem norm_algebraNorm_sub_one_lt_of_mem_prin {u : Kˣ} (h : u ∈ StrictBoundaryNorm.principalUnits₄ K) : ‖Algebra.norm ℚ_[p] (u : K) - 1‖ < 1 := by
  have c : Continuous (Algebra.norm ℚ_[p] (S := K)) := ((Algebra.leftMulMatrix (Module.finBasis ℚ_[p] K)).toLinearMap.continuous_of_finiteDimensional
    ).matrix_det.congr fun x => (Algebra.norm_eq_matrix_det _ x).symm
  obtain ⟨k, e⟩ := (Metric.tendsto_nhds.1 (((c.comp Units.continuous_val).tendsto _).comp (StrictBoundaryNorm.mem_principalUnits_iff_tendsto.1 h)) 1 one_pos).exists
  exact Pow.lt_of_pow p (k := k) (by simpa [dist_eq_norm] using e)

theorem exists_logNorm_hom (hp : p ≠ 2) {ϖ : Kˣ} (O : Ord ϖ) : ∃ (lg : Kˣ →ₜ* Multiplicative ℤ_[p]) (u : Kˣ) (n : ℕ), u ∈ StrictBoundaryNorm.principalUnits₄ K ∧
    Algebra.norm ℚ_[p] (StrictBoundaryNorm.gen K / u ^ p ^ n).1 = 1 ∧ (lg u).toAdd = 1 ∧
    ∀ d : Kˣ, d = ϖ ∨ ‖(d : K) - 1‖ < 1 ∧ Algebra.norm ℚ_[p] (d : K) = 1 → (lg d).toAdd = 0 := by
  obtain ⟨ℓ, -, hℓ⟩ := Vec.CoefficientExtension₂.exists_ℓ p K
  obtain ⟨π, hπ⟩ := Vec.CoefficientExtension₂.exists_retract p K
  have : CompactSpace (Vec.CoefficientExtension₂.U K) := isCompact_iff_compactSpace.1 (StrictBoundaryNorm.isCompact_prin_of_finiteDimensional (K := K))
  have c : Continuous fun u => (ℓ u).toAdd := ℓ.2
  have ker u : (ℓ u).toAdd = 0 ↔ Algebra.norm ℚ_[p] (u.1 : K) = 1 := by rw [← norm_eq_zero, hℓ, StrictBoundaryNorm.norm_padicLog hp (norm_algebraNorm_sub_one_lt_of_mem_prin u.2), norm_sub_eq_zero_iff]
  let g : Vec.CoefficientExtension₂.U K := ⟨StrictBoundaryNorm.gen K, StrictBoundaryNorm.gen_lt⟩
  have g0 := mt (ker g).1 (StrictBoundaryNorm.norm_gen.trans_ne (StrictBoundaryNorm.pow_ne Module.finrank_pos.ne'))
  obtain ⟨u, n, max, e⟩ : ∃ (u : _) (n : ℕ), (∀ v, ‖(ℓ v).toAdd / (ℓ u).toAdd‖ ≤ 1) ∧ (ℓ g).toAdd = (p : ℚ_[p]) ^ n * (ℓ u).toAdd := by
    obtain ⟨v, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty c.norm.continuousOn
    rw [isMaxOn_univ_iff] at m
    have v0 := norm_pos_iff.1 ((norm_pos_iff.2 g0).trans_le (m g))
    have le w : ‖(ℓ w).toAdd / (ℓ v).toAdd‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ (m w) (norm_nonneg _)
    obtain ⟨n, a, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (R := ℤ_[p]) (x := ⟨_, le g⟩)
      (fun h => div_ne_zero g0 v0 (congrArg Subtype.val h)) PadicInt.irreducible_p
    have (a : ℤ_[p]) : a * (ℓ v).toAdd ∈ Set.range fun u => (ℓ u).toAdd := PadicInt.denseRange_natCast.induction_on a
      ((isCompact_range c).isClosed.preimage (continuous_subtype_val.mul continuous_const)) fun n => ⟨v ^ n, by simp⟩
    obtain ⟨u, hu : (ℓ u).toAdd = _⟩ := this a
    have e : (ℓ g).toAdd / (ℓ v).toAdd = (a.1 : ℚ_[p]) * (p : ℚ_[p]) ^ n := congrArg Subtype.val e
    exact ⟨u, n, fun w => by simpa [hu] using le w, by rw [hu, (div_eq_iff v0).1 e]; ring⟩
  have fix (v : Vec.CoefficientExtension₂.U K) : π (O.un v) = v := by rw [O.un_eq_self_of_norm_eq_one (Pow.norm_of_sub_one v.2), hπ]
  let f (x : Kˣ) : ℤ_[p] := ⟨_, max (π (O.un x))⟩
  have hf x : (f x : ℚ_[p]) = (ℓ (π (O.un x))).toAdd / (ℓ u).toAdd := rfl
  refine ⟨⟨.mk' (fun x => .ofAdd (f x)) fun x y => PadicInt.ext (x := f _) (y := f x + f y) (by simp [hf, add_div]),
    (((c.comp π.2).comp O.un.2).div_const _).subtype_mk _⟩, u, n, u.2, (ker (g / u ^ p ^ n)).1 (by simp [e]),
    PadicInt.ext (x := f _) (by rw [hf, fix]; exact div_self (right_ne_zero_of_mul (e ▸ g0))), fun d h => PadicInt.ext (x := f _) ?_⟩
  rcases h with rfl | ⟨a, b⟩
  · simp [hf, O.un_uniformiser_eq_one]
  · rw [hf, fix ⟨d, a⟩, (ker ⟨d, a⟩).2 b]; simp

theorem exists_power {t : R} (h : Tendsto (t ^ ·) atTop (𝓝 0)) : ∃ κ : AddChar ℤ_[p] R, Continuous κ ∧ κ 1 = 1 + t := by
  let j := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom
  let _ := Algebra.compHom R j
  have : IsBoundedSMul ℤ_[p] R := .of_norm_smul_le fun a x => (norm_smul (j a) x).le.trans (by gcongr; exact (norm_algebraMap' (PadicAlgCl p) (a : ℚ_[p])).le)
  exact ⟨_, PadicInt.continuous_addChar_of_value_at_one h, PadicInt.addChar_of_value_at_one_def h⟩

theorem exists_scalar {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝 1, P r) : ∃ ρ : PadicAlgCl p, 1 < ‖ρ‖ ∧ P ‖ρ‖ := by
  obtain ⟨a, b, m, h⟩ := h.exists_Ioo_subset
  obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm (PadicAlgCl p)
  obtain ⟨n, n0, hn⟩ := ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt m.2).eventually_gt_atTop ‖x‖)).exists
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x n0
  rw [norm_pow] at hx hn
  have := (one_lt_pow_iff_of_nonneg (norm_nonneg _) n0.ne').1 hx
  exact ⟨ρ, this, h ⟨m.1.trans this, lt_of_pow_lt_pow_left₀ _ (one_pos.trans m.2).le hn⟩⟩

theorem pow_bound {z : R} (h : ∀ᶠ O in StrictBoundaryNorm.big R, z ∈ O) : ∃ M, ∀ n : ℕ, ‖z ^ n‖ ≤ M :=
  (StrictBoundaryNorm.big_exists h).elim fun _ h => h.1.exists_norm_le.imp fun _ k n => k _ (pow_mem h.2 n)

def Small (c : ℕ) (δ : Kˣ →ₜ* Rˣ) (x : R) : Prop :=
  ∃ τ, τ * x = 1 ∧ ∀ᶠ O in StrictBoundaryNorm.big R, τ ^ c * p ∈ O ∧ ∀ d ∈ StrictBoundaryNorm.principalUnits₄ K, Algebra.norm ℚ_[p] (d : K) = 1 → τ ^ c * (δ d - 1) ∈ O

theorem near_iff_small {c n : ℕ} {δ : Kˣ →ₜ* Rˣ} {u : Kˣ} (hu : u ∈ StrictBoundaryNorm.principalUnits₄ K) (N : Algebra.norm ℚ_[p] (StrictBoundaryNorm.gen K / u ^ p ^ n).1 = 1) :
    Near (c + 2) δ ↔ Small (c + 2) δ (((δ u).1 - 1) ^ p ^ n) := by
  have hd : StrictBoundaryNorm.gen K / u ^ p ^ n ∈ StrictBoundaryNorm.principalUnits₄ K := div_mem StrictBoundaryNorm.gen_lt (pow_mem hu _)
  have T : tOf δ = δ (StrictBoundaryNorm.gen K / u ^ p ^ n) * (δ u).1 ^ p ^ n - 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, map_div, map_pow, div_mul_cancel]; rfl
  generalize StrictBoundaryNorm.gen K / u ^ p ^ n = d at *
  have key {x y : R} (a b : R) (nil : Tendsto (x ^ ·) atTop (𝓝 0)) (ab : ∀ᶠ O in StrictBoundaryNorm.big R, a ∈ O ∧ b ∈ O) (e : y = x - p * a - (δ d - 1) * b) :
      Small (c + 2) δ x → Small (c + 2) δ y := by
    rintro ⟨τ, h, big⟩
    obtain ⟨m, m0, hm⟩ := ((eventually_gt_atTop 0).and (NormedAddGroup.tendsto_nhds_zero.1 nil 1 one_pos)).exists
    obtain ⟨v, hv, vb⟩ := StrictBoundaryNorm.big_inv (x := x ^ c * (τ ^ (c + 2) * p * a + τ ^ (c + 2) * (δ d - 1) * b)) nil (by
      filter_upwards [big, ab, StrictBoundaryNorm.big_root m0 ((StrictBoundaryNorm.big_ball R).mono fun _ h => h _ hm.le)] with O h k l
      exact mul_mem (pow_mem l _) (add_mem (mul_mem h.1 k.1) (mul_mem (h.2 d hd N) k.2)))
    refine ⟨v * τ, by rw [e]; linear_combination hv + v * h + v * τ * (p * a + (δ d - 1) * b) * pow_mul_pow_eq_one (c + 1) h, ?_⟩
    filter_upwards [big, vb] with O h k
    simp only [mul_pow, mul_assoc]
    exact ⟨mul_mem (pow_mem k _) h.1, fun d a b => mul_mem (pow_mem k _) (h.2 d a b)⟩
  obtain ⟨O, bd, hO⟩ := StrictBoundaryNorm.big_exists (StrictBoundaryNorm.big_char δ)
  let x : O := ⟨_, hO u hu⟩
  obtain ⟨a, ha⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (x - 1) 1 n
  have ha := congrArg Subtype.val ha
  push_cast [x] at ha
  have ab : ∀ᶠ O in StrictBoundaryNorm.big R, ((δ u).1 - 1) * a.1 ∈ O ∧ (δ u).1 ^ p ^ n ∈ O := (StrictBoundaryNorm.big_of bd).mono fun _ h => ⟨h ((x - 1) * a).2, pow_mem (h x.2) _⟩
  exact StrictBoundaryNorm.near_iff.trans ⟨key (x := tOf δ) _ _ (StrictBoundaryNorm.nil δ StrictBoundaryNorm.gen_lt) ab (by linear_combination -T - ha),
    key _ _ (by simpa [pow_right_comm _ (p ^ n), NeZero.ne p] using (StrictBoundaryNorm.nil δ hu).pow (p ^ n))
      (ab.mono fun _ h => ⟨neg_mem h.1, neg_mem h.2⟩) (by linear_combination T + ha)⟩

def discVariable : reg R := ⟨_, Circ.single_mem zero_le_one 1⟩

set_option maxHeartbeats 800000 in
open Circ (coeff single) in
theorem exists_annulus {Δ : Kˣ →ₜ* (reg R)ˣ} {B : Fam K} (k : Hom ⟨Δ⟩ B) (hz : IsUnit (k.f discVariable)) :
    ∃ (E E₁ : Fam K) (a : Hom ⟨Δ⟩ E) (b : Hom E B) (j : Hom E E₁) (r : Hom (limitFamilyOfRegular Δ) E₁),
      (Injective j.f ∧ (∀ x, b.f (a.f x) = k.f x) ∧ ∀ x, j.f (a.f x) = r.f ((toBoundaryRing Δ).f x)) ∧
      ∃ i : B.R →+* E.R, Continuous i ∧ (∀ x, i (k.f (Circ.regConst x)) = a.f (Circ.regConst x)) ∧
        ∃ w, w * a.f discVariable = i (k.f discVariable) ∧ ∀ᶠ O in StrictBoundaryNorm.big _, w ∈ O := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨M, hM⟩ := pow_bound (z := z.1) (((StrictBoundaryNorm.big_map p k.cont).eventually (StrictBoundaryNorm.big_ball _)).mono fun _ h =>
    hz ▸ h discVariable ((Circ.norm_single _ _).trans norm_one).le)
  let φ := k.f.comp Circ.regConst
  have φc : Continuous φ := k.cont.comp (Circ.continuous_const.subtype_mk _)
  let f := (Circ.map φ φc).comp (reg R).subtype
  have fc : Continuous f := (Circ.continuous_map φ φc).comp continuous_subtype_val
  have fl : IsLin p f := fun a => (Circ.map_const φ φc _).trans (congrArg _ (k.lin a))
  obtain ⟨g, gc, -, hg⟩ := Circ.exists_regHom (Circ.const.comp φ) (Circ.continuous_const.comp φc) (z := single 1 z.1) (M := M) (by simpa [Circ.single_pow])
  have hg x : HasSum (fun n => single n (φ (coeff n (Subtype.val x)) * (z ^ n).1)) (g x) := (hg x).congr_fun <| by
    rintro (n | n)
    · simp [Circ.single_pow, Circ.const_eq, Circ.single_mul]
    · simp [x.2 _ (Int.negSucc_lt_zero n)]
  have cst (r : B.R) n : coeff n (Circ.const r) = coeff n (Circ.const r) * (z ^ n).1 := by
    rcases eq_or_ne 0 n with rfl | h
    exacts [by simp, by simp [Circ.const_eq, h]]
  let S : Subalgebra (PadicAlgCl p) (Circ B.R × Circ B.R) := {
    carrier := {x | ∀ n, coeff n x.2 = coeff n x.1 * (z ^ n).1}
    add_mem' h k n := by simp [h n, k n, add_mul]
    mul_mem' {x y} h k n := (Circ.hasSum_coeff_mul x.2 y.2 n).unique (((Circ.hasSum_coeff_mul x.1 y.1 n).mul_right (z ^ n).1).congr_fun fun m => by
      rw [h, k, mul_mul_mul_comm, ← Units.val_mul, ← zpow_add, add_sub_cancel])
    algebraMap_mem' c := cst (algebraMap _ _ c) }
  have mem x : (f x, g x) ∈ S := fun n =>
    (((hg x).map _ (Circ.continuous_coeff n)).unique (hasSum_single n fun m h => by simp [h])).trans (by simp [f])
  obtain ⟨E, j, j', m, norm, surj, lift⟩ := exists_sub ⟨push f fc Δ⟩ ⟨push g gc Δ⟩ S (by
    change IsClosed {x : Circ B.R × Circ B.R | ∀ n, _ = _}
    rw [Set.setOf_forall]; exact isClosed_iInter fun n => isClosed_eq (by fun_prop) (by fun_prop)) fun _ => mem _
  have inj : Injective j.f := (injective_iff_map_eq_zero _).2 fun x h => by
    rw [← norm_eq_zero, norm, h, show j'.f x = 0 from Circ.ext fun n => (m x n).trans (by simp [h])]; simp
  obtain ⟨a, ac, a1, a2⟩ := lift _ f g fc gc mem
  obtain ⟨i, ic, i1, -⟩ := lift _ Circ.const Circ.const Circ.continuous_const Circ.continuous_const cst
  obtain ⟨w, w1, w2⟩ := surj (single (-1) z.1) (single (-1) 1) fun n => by
    rcases eq_or_ne (-1) n with rfl | h
    exacts [by simp, by simp [h]]
  obtain ⟨e, ec, es⟩ := Circ.exists_hom (.id B.R) continuous_id (w := fun _ => 1) (fun _ => le_rfl) rfl (by simp)
  have eg x : e (g x) = k.f x := by
    have : HasSum (fun n : ℤ => Circ.regConst (coeff n x.1) * discVariable ^ n.toNat) x :=
      (IsInducing.subtypeVal.hasSum_iff (g := (reg R).subtype) _ _).1 (x.1.hasSum.congr_fun fun n => by
        change single 0 (coeff n x.1) * single 1 1 ^ n.toNat = _
        rcases lt_or_ge n 0 with h | h
        exacts [by simp [x.2 n h], by simp [Circ.single_pow, Circ.single_mul, h]])
    refine ((hg x).map e ec).unique ((this.map k.f k.cont).congr_fun ?_)
    rintro (n | n)
    · simp [es, hz, φ]
    · simp [x.2 _ (Int.negSucc_lt_zero n)]
  refine ⟨E, _, ⟨a, ac, fun c => inj (by rw [a1, j.lin]; exact fl c), fun u => inj ((a1 _).trans (j.eq u).symm)⟩,
    ⟨e.comp j'.f, ec.comp j'.cont, fun c => (congrArg e (j'.lin c)).trans ((es 0 _).trans (mul_one _)),
      fun u => (congrArg e (j'.eq u)).trans ((eg _).trans (k.eq u))⟩, j, ⟨Circ.map φ φc, Circ.continuous_map _ _, fl, fun _ => rfl⟩,
    ⟨inj, fun x => (congrArg e (a2 x)).trans (eg x), a1⟩, i, ic, fun x => inj ((i1 _).trans ((a1 _).trans (Circ.map_const φ φc x)).symm), w, inj ?_, ?_⟩
  · rw [map_mul, w1, a1, i1, ← hz]; simp [f, discVariable, Circ.single_mul, Circ.const_eq]
  refine (StrictBoundaryNorm.big_monoid (.powers w) (isBounded_iff_forall_norm_le.2 ⟨M, ?_⟩)).mono fun _ h => h _ (Submonoid.mem_powers w)
  rintro _ ⟨n, rfl⟩
  rw [norm]; simpa [w1, w2, Circ.single_pow, hM n] using hM 0

theorem exists_disc (hp : p ≠ 2) {ϖ : Kˣ} (hϖ : ‖(ϖ : K)‖ ≠ 1) (gen : ∀ u : Kˣ, ∃ n : ℤ, ‖(u : K)‖ = ‖(ϖ : K)‖ ^ n) (c : ℕ) :
    ∃ c' ≥ c, ∀ A : Fam K, ∃ (Δ : Kˣ →ₜ* (reg A.R)ˣ) (_ : Hom ⟨Δ⟩ A),
      (∀ d : Kˣ, d = ϖ ∨ ‖(d : K) - 1‖ < 1 ∧ Algebra.norm ℚ_[p] (d : K) = 1 → (Δ d).1 = Circ.regConst (A.δ d).1) ∧
      Near c' (limitFamilyOfRegular Δ).δ ∧ ∀ (B : Fam K) (k : Hom ⟨Δ⟩ B), Near c' B.δ → Linked c (toBoundaryRing Δ) k := by
  obtain ⟨O⟩ := nonempty_ord hϖ gen
  obtain ⟨lg, u, n, hu, N, l1, l0⟩ := exists_logNorm_hom hp O
  refine ⟨c + 2, by omega, fun A => ?_⟩
  have nil := StrictBoundaryNorm.nil A.δ hu
  obtain ⟨m, m0, hm⟩ := ((eventually_gt_atTop 0).and (NormedAddGroup.tendsto_nhds_zero.1 nil 1 one_pos)).exists
  obtain ⟨κ, κc, κ1⟩ := exists_power (p := p) nil
  let δ₁ := A.δ * (mkChar (κ.toMonoidHom.comp lg.1) (κc.comp lg.2))⁻¹
  have hδ x : κ (lg x).toAdd * δ₁ x = A.δ x := (mul_comm _ _).trans (Units.inv_mul_cancel_right _ (mkChar (κ.toMonoidHom.comp lg.1) (κc.comp lg.2) x))
  clear_value δ₁
  have δu : (δ₁ u).1 = 1 := (A.δ u).isUnit.mul_eq_left.1 (by simpa [l1, κ1] using hδ u)
  obtain ⟨c₂, twist⟩ := StrictBoundaryNorm.near_twist (by simpa using (NeZero.natCast_ne p (PadicAlgCl p)).isUnit.map (algebraMap _ A.R)) δ₁ (c + 2)
  obtain ⟨ρ, ρ1, ρt, ρp⟩ : ∃ ρ : PadicAlgCl p, 1 < ‖ρ‖ ∧ ‖ρ‖ ^ m * ‖((A.δ u).1 - 1) ^ m‖ ≤ 1 ∧ ‖ρ‖ ^ (p ^ n * (c₂ + 2)) * ‖(p : A.R)‖ ≤ 1 :=
    have e (m : ℕ) {a : ℝ} (h : a < 1) : ∀ᶠ r : ℝ in 𝓝 1, r ^ m * a ≤ 1 := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).eventually_le_const h
    exists_scalar ((e _ hm).and (e _ (inferInstance : Coef p A.R).norm_p))
  have inv : algebraMap _ A.R ρ * algebraMap _ _ ρ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans ρ1)), map_one]
  let T : reg A.R := ⟨_, Circ.single_mem zero_le_one (algebraMap _ _ ρ⁻¹)⟩
  obtain ⟨θ, θc, θ1⟩ := exists_power (p := p) (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := T)
    ((Circ.norm_single _ _).trans_lt (by rw [norm_algebraMap', norm_inv]; exact inv_lt_one_of_one_lt₀ ρ1)))
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Kˣ →ₜ* (reg A.R)ˣ, ∀ x, (Θ x).1 = θ (lg x).toAdd := ⟨mkChar (θ.toMonoidHom.comp lg.1) (θc.comp lg.2), fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Kˣ →ₜ* (reg A.R)ˣ, ∀ x, (Δ x).1 = Θ x * Circ.regConst (δ₁ x).1 :=
    ⟨Θ * push Circ.regConst (Circ.continuous_const.subtype_mk _) δ₁, fun _ => rfl⟩
  have Θu : (Θ u).1 - 1 = T := by rw [hΘ, l1, θ1, add_sub_cancel_left]
  obtain ⟨M, hM⟩ := pow_bound (StrictBoundaryNorm.big_root (x := ρ • ((A.δ u).1 - 1)) m0 ((StrictBoundaryNorm.big_ball _).mono fun O h => h _ (by rwa [smul_pow, norm_smul, norm_pow ρ])))
  obtain ⟨e, ec, es, -⟩ := Circ.exists_regHom (.id _) continuous_id hM
  have e0 r : e (Circ.regConst r) = r := (es 0 le_rfl r).trans (by simp)
  have eθ : e.toMonoidHom.compAddChar θ = κ := PadicInt.denseRange_natCast.addChar_eq_of_eval_one_eq (ec.comp θc) κc (by
    change e (θ 1) = _
    rw [θ1, κ1, map_add, map_one, es 1 zero_le_one, Int.toNat_one, pow_one, Algebra.smul_def, RingHom.id_apply, mul_left_comm, ← mul_assoc, inv, one_mul])
  have const d (hd : d = ϖ ∨ ‖(d : K) - 1‖ < 1 ∧ Algebra.norm ℚ_[p] (d : K) = 1) : (Δ d).1 = Circ.regConst (A.δ d).1 := by rw [hΔ, hΘ, ← hδ, l0 d hd]; simp
  refine ⟨Δ, ⟨e, ec, fun _ => e0 _, fun x => ?_⟩, const, ?_, fun B k h => ?_⟩
  · change e (Δ x).1 = _
    rw [hΔ, map_mul, e0, hΘ, ← hδ, ← eθ]; rfl
  · refine twist _ Circ.const (limitFamilyOfRegular Θ).δ _ Circ.continuous_const (fun d _ => congrArg Subtype.val (hΔ d)) (StrictBoundaryNorm.near_mono
      ((near_iff_small (c := c₂) hu N).2 ⟨Circ.single (-1) (algebraMap _ _ ρ) ^ p ^ n, ?_, ?_⟩) (by omega))
    · rw [show ((limitFamilyOfRegular Θ).δ u).1 - 1 = T.1 from congrArg Subtype.val Θu, ← mul_pow, Circ.single_mul, inv]; simp
    refine (StrictBoundaryNorm.big_ball _).mono fun O h => ⟨h _ ((norm_mul_le _ _).trans ?_), fun d a b => ?_⟩
    · rwa [← pow_mul, Circ.single_pow, Circ.norm_single, ← map_pow, norm_algebraMap', norm_pow, ← map_natCast (Circ.const (R := A.R)), Circ.norm_const]
    · rw [show ((limitFamilyOfRegular Θ).δ d).1 = 1 from congrArg Subtype.val (show (Θ d).1 = 1 by simp [hΘ, l0 d (.inr ⟨a, b⟩)]), sub_self, mul_zero]; exact O.zero_mem
  obtain ⟨ξ, hξ, big⟩ := (near_iff_small hu N).1 h
  have t {B : Fam K} (k : Hom ⟨Δ⟩ B) : (B.δ u).1 - 1 = k.f (Circ.regConst (algebraMap _ A.R ρ⁻¹)) * k.f discVariable := by
    rw [← k.eq, ← map_mul, ← map_one k.f, ← map_sub, hΔ, δu, map_one, mul_one, Θu]
    exact congrArg _ (Subtype.ext ((Circ.single_mul 0 1 _ _).trans (by simp [T])).symm)
  obtain ⟨E, E₁, a, b, j, r, link, i, ic, hi, w, hw, wb⟩ := exists_annulus k
    (isUnit_of_mul_isUnit_right (t k ▸ (isUnit_pow_iff (NeZero.ne (p ^ n))).1 (.of_mul_eq_one_right _ hξ)))
  refine ⟨E, E₁, a, b, j, r, StrictBoundaryNorm.near_mono ((near_iff_small (c := c) hu N).2 ⟨w ^ p ^ n * i ξ, ?_, ?_⟩) (by omega), link⟩
  · rw [t a, ← i.map_one, ← hξ, t k, map_mul, map_pow, map_mul, hi, ← hw]; ring
  filter_upwards [wb, (StrictBoundaryNorm.big_map p ic).eventually big] with O h1 h2
  simp only [Subring.mem_comap, map_mul, map_pow, map_natCast, map_sub, map_one] at h2
  simp only [mul_pow, mul_assoc]
  refine ⟨mul_mem (pow_mem (pow_mem h1 _) _) h2.1, fun d x y => mul_mem (pow_mem (pow_mem h1 _) _) ?_⟩
  have := h2.2 d x y
  rwa [← k.eq, const d (.inr ⟨x, y⟩), hi, ← const d (.inr ⟨x, y⟩), a.eq] at this

variable (K) in
theorem exists_normOne [HasQuad K] (hp : p ≠ 2) :
    ∃ d : Kˣ, ‖(d : K) - 1‖ < 1 ∧ Algebra.norm ℚ_[p] (d : K) = 1 ∧ ¬ IsOfFinOrder d := by
  obtain ⟨σ, τ, ne⟩ : Nontrivial (Emb p K) := by
    have := IntermediateField.finrank_le_of_le_right (Loc.unramifiedQuadratic_le_iff_hasQuad.2 ‹HasQuad K›)
    rwa [Loc.finrank_unramifiedQuadratic, ← AlgHom.card ℚ_[p] K (PadicAlgCl p), Nat.succ_le_iff, Fintype.one_lt_card_iff_nontrivial] at this
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 ne
  have T : Tendsto (fun k : ℕ => 1 + (p : K) ^ k * x) atTop (𝓝 1) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((Pow.norm_p p K).trans_lt (Pow.inv_p_lt p))).mul_const x).const_add 1
  have c (σ : Emb p K) := (σ.toLinearMap.continuous_of_finiteDimensional.tendsto' 1 1 (map_one σ)).comp T
  obtain ⟨k, h1, h2⟩ := ((Metric.tendsto_nhds.1 T 1 one_pos).and (Metric.tendsto_nhds.1 ((c σ).div (c τ) one_ne_zero) _ (Pow.inv_p_pos p))).exists
  rw [dist_eq_norm] at h1 h2
  obtain ⟨u, hu⟩ := Vec.CoefficientExtension₂.lift h1
  obtain ⟨v, hv⟩ := Vec.CoefficientExtension₂.lift (x := algebraMap ℚ_[p] K (Algebra.norm _ (u.1 : K))) (by
    rw [← map_one (algebraMap ℚ_[p] K), ← map_sub, norm_algebraMap']; exact norm_algebraNorm_sub_one_lt_of_mem_prin u.2)
  refine ⟨u.1 ^ Module.finrank ℚ_[p] K / v.1, div_mem (pow_mem u.2 _) v.2, mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 v.1.ne_zero) ?_, fun h => ?_⟩
  · rw [← map_mul, ← Units.val_mul, div_mul_cancel, hv, Algebra.norm_algebraMap, one_mul, Units.val_pow_eq_pow_val, map_pow]
  obtain ⟨n, n0, e⟩ := h.exists_pow_eq_one
  rw [div_pow, div_eq_one, ← pow_mul, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hv, ← map_pow] at e
  have := eq_of_div_eq_one (Pow.eq_one_of_pow p (x := σ u.1 / τ u.1) (mul_pos (Module.finrank_pos (R := ℚ_[p]) (M := K)) n0).ne'
    (by rw [div_one] at h2; rwa [hu]) (by rw [div_pow, div_eq_one_iff_eq (by simp), ← map_pow, ← map_pow, e, σ.commutes, τ.commutes]))
  simp [hu, hx, NeZero.ne p] at this

end ArtinSoluble.L.Blk.BlockVolumeForm
