import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.RegularFunctions
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.PowerSeriesCriterion
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Filter Topology IsLocalRing

namespace LocalLiftingRing.B
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {H : Subgroup G}

abbrev Mx (l n : ℕ) [Fact l.Prime] : Type := Matrix (Fin n) (Fin n) (Ql l)
def EntrywiseNormLe (c : ℝ) (X : Mx l n) : Prop := ∀ i j, ‖X i j‖ ≤ c

section
variable {c d : ℝ} {X Y : Mx l n}
lemma EntrywiseNormLe.mono (h : EntrywiseNormLe c X) (e : c ≤ d) : EntrywiseNormLe d X := fun i j => (h i j).trans e
lemma EntrywiseNormLe.add (h : EntrywiseNormLe c X) (h' : EntrywiseNormLe c Y) : EntrywiseNormLe c (X + Y) := fun i j => add_le (h i j) (h' i j)
lemma EntrywiseNormLe.sub (h : EntrywiseNormLe c X) (h' : EntrywiseNormLe c Y) : EntrywiseNormLe c (X - Y) := fun i j => sub_le (h i j) (h' i j)
lemma EntrywiseNormLe.symm (h : EntrywiseNormLe c (X - Y)) : EntrywiseNormLe c (Y - X) := fun i j => by
  simpa [norm_sub_rev] using h i j
lemma EntrywiseNormLe.tr {Z : Mx l n} (h : EntrywiseNormLe c (X - Y)) (h' : EntrywiseNormLe c (Y - Z)) : EntrywiseNormLe c (X - Z) := by
  simpa using h.add h'
lemma EntrywiseNormLe.mul (h : EntrywiseNormLe c X) (h' : EntrywiseNormLe d Y) : EntrywiseNormLe (c * d) (X * Y) := fun i j => by
  have c0 := (norm_nonneg _).trans (h i j)
  have d0 := (norm_nonneg _).trans (h' i j)
  rw [Matrix.mul_apply]
  exact norm_sum_le _ _ (by positivity) fun k _ => by
    rw [norm_mul]; exact mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) c0
lemma EntrywiseNormLe.mul_l (h : EntrywiseNormLe 1 X) (h' : EntrywiseNormLe d Y) : EntrywiseNormLe d (X * Y) := by simpa using h.mul h'
lemma EntrywiseNormLe.mul_r (h : EntrywiseNormLe c X) (h' : EntrywiseNormLe 1 Y) : EntrywiseNormLe c (X * Y) := by simpa using h.mul h'
lemma EntrywiseNormLe.smul (h : EntrywiseNormLe c X) {a : Ql l} (ha : ‖a‖ ≤ d) : EntrywiseNormLe (d * c) (a • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul ha (h _ _) (norm_nonneg _) ((norm_nonneg _).trans ha)
lemma EntrywiseNormLe.zero (h : 0 ≤ c) : EntrywiseNormLe c (0 : Mx l n) := fun i j => by simpa using h
lemma EntrywiseNormLe.one : EntrywiseNormLe 1 (1 : Mx l n) := fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply, h]
lemma EntrywiseNormLe.pow (h : EntrywiseNormLe 1 X) (m : ℕ) : EntrywiseNormLe 1 (X ^ m) := by
  induction m with
  | zero => simpa using EntrywiseNormLe.one
  | succ m ih => rw [pow_succ]; exact ih.mul_l h
lemma EntrywiseNormLe.le_mul_sub_mul {X' Y' : Mx l n} (h : EntrywiseNormLe c (X - X')) (h' : EntrywiseNormLe c (Y - Y')) (a : EntrywiseNormLe 1 X)
    (b : EntrywiseNormLe 1 Y') : EntrywiseNormLe c (X * Y - X' * Y') := by
  have := (a.mul_l h').add (h.mul_r b)
  rwa [mul_sub, sub_mul, sub_add_sub_cancel] at this
lemma EntrywiseNormLe.pow_sub (c0 : 0 ≤ c) (h : EntrywiseNormLe c (X - Y)) (a : EntrywiseNormLe 1 X) (b : EntrywiseNormLe 1 Y) (m : ℕ) :
    EntrywiseNormLe c (X ^ m - Y ^ m) := by
  induction m with
  | zero => simpa using EntrywiseNormLe.zero c0
  | succ m ih => rw [pow_succ, pow_succ]; exact ih.le_mul_sub_mul h (a.pow m) b
lemma EntrywiseNormLe.eq (h : ∀ ε > 0, EntrywiseNormLe ε (X - Y)) : X = Y := by
  ext i j
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε he => by
    simpa using h ε he i j))
lemma EntrywiseNormLe.geom (c0 : 0 ≤ c) (c1 : c ≤ 1) (h : EntrywiseNormLe c (X - 1)) (m : ℕ) :
    EntrywiseNormLe (c * c) (X ^ m - 1 - (m : Ql l) • (X - 1)) := by
  have a : EntrywiseNormLe 1 X := by simpa using (h.mono c1).add EntrywiseNormLe.one
  induction m with
  | zero => simpa using EntrywiseNormLe.zero (by positivity)
  | succ m ih =>
    have h1 := (h.pow_sub c0 a EntrywiseNormLe.one m).mul h
    convert ih.add h1 using 1
    simp only [pow_succ, one_pow, Nat.cast_succ, add_smul, one_smul, mul_sub, sub_mul, mul_one, one_mul]
    abel
lemma exists_lt (h : ∀ i j, ‖X i j‖ < 1) : ∃ c, 0 ≤ c ∧ c < 1 ∧ EntrywiseNormLe c X := by
  refine ⟨‖fun p : Fin n × Fin n => X p.1 p.2‖, norm_nonneg _,
    (pi_norm_lt_iff one_pos).2 fun p => h _ _, fun i j => ?_⟩
  exact norm_le_pi_norm (fun p : Fin n × Fin n => X p.1 p.2) (i, j)
end

lemma le_gen (ρ : Rep n (Ol l)) (g : G) : EntrywiseNormLe 1 (gen ρ g).val := fun i j => nle ((ρ g).val i j)
lemma red_iff {ρ ρ' : Rep n (Ol l)} {g g' : G} :
    red ρ g = red ρ' g' ↔ ∀ i j, ‖((gen ρ g).val - (gen ρ' g').val) i j‖ < 1 := by
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  refine Iff.trans ?_ (res_eq_zero (x := (ρ g).val i j - (ρ' g').val i j))
  rw [map_sub, sub_eq_zero]; rfl
lemma gen_ext {ρ ρ' : Rep n (Ol l)} {g g' : G} (h : (gen ρ g).val = (gen ρ' g').val) :
    ρ g = ρ' g' := gen_inj (Units.ext h)
lemma near' {σ : Rep n (Ol l)} (h : IsRep H σ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → EntrywiseNormLe ε ((gen σ g).val - 1) := by
  obtain ⟨U, a, b⟩ := IsRep.near h he
  obtain ⟨N, c, d⟩ := nhds_Gal a
  exact ⟨N, c, fun g x y i j => (b g (d y) x i j).le⟩

lemma mkRep (W : G → Mx l n) (hm : ∀ a ∈ H, ∀ b ∈ H, W (a * b) = W a * W b) (h1 : W 1 = 1)
    (hi : ∀ g ∈ H, EntrywiseNormLe 1 (W g)) : ∃ ρ : Rep n (Ol l), IsHom H ρ ∧ ∀ g ∈ H, (gen ρ g).val = W g := by
  classical
  let ρO : H →* Matrix (Fin n) (Fin n) (Ol l) :=
    { toFun := fun g => Matrix.of fun i j => ⟨W g i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (hi g g.2 i j)⟩
      map_one' := by
        ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h, h1]
      map_mul' := fun g h => by
        ext i j; simp [Matrix.mul_apply, hm _ g.2 _ h.2] }
  refine ⟨fun g => if h : g ∈ H then ρO.toHomUnits ⟨g, h⟩ else 1, fun g hg h hh => by
    simp only [dif_pos hg, dif_pos hh, dif_pos (mul_mem hg hh), ← map_mul]; rfl, fun g hg => ?_⟩
  ext i j; simp [gen, ρO, hg]

def HasAnalyticEntries (W : Ol l → Mx l n) : Prop := ∀ i j, IsUniformLimitOfPolynomials fun y => ((W y i j : Ql l) : ℂ_[l])

lemma build (W : Ol l → G → Mx l n) (ρ₀ : Rep n (Ol l))
    (hm : ∀ s, ∀ a ∈ H, ∀ b ∈ H, W s (a * b) = W s a * W s b) (h1 : ∀ s, W s 1 = 1)
    (hn : ∃ c < 1, ∀ s, ∀ g ∈ H, EntrywiseNormLe c (W s g - (gen ρ₀ g).val))
    (he : ∀ ε > 0, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → ∀ s, EntrywiseNormLe ε (W s g - 1))
    (ha : ∀ g ∈ H, HasAnalyticEntries fun s => W s g) : ∃ r : Ol l → Rep n (Ol l),
    (∀ s, ∀ g ∈ H, (gen (r s) g).val = W s g) ∧ Fam H (red ρ₀) r ∧
      ∀ g ∈ H, HasAnalyticEntries fun s => (gen (r s) g).val := by
  obtain ⟨c, c1, hc⟩ := hn
  choose r r1 r2 using fun s => mkRep (W s) (hm s) (h1 s) fun g hg => by
    simpa using ((hc s g hg).mono c1.le).add (le_gen ρ₀ g)
  refine ⟨r, r2, ⟨fun s => ⟨⟨r1 s, contOn_of (r1 s).gen fun ε e0 => ?_⟩, fun g hg =>
    red_iff.2 fun i j => ?_⟩, ⟨c, c1, fun s t g hg => ?_⟩, fun ε e0 => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨U, a, b⟩ := he (ε / 2) (by positivity)
    exact ⟨U, a, fun g x y i j => by rw [r2 s g y]; exact (b g x y s i j).trans_lt (by linarith)⟩
  · rw [r2 s g hg]; exact (hc s g hg i j).trans_lt c1
  · rw [r2 s g hg, r2 t g hg]; exact (hc s g hg).tr (hc t g hg).symm
  · obtain ⟨U, a, b⟩ := he ε e0
    exact ⟨U, a, fun g x y s => by rw [r2 s g y]; exact b g x y s⟩
  · simpa only [r2 _ g hg] using ha g hg

lemma conn_of (hc : T.Curve) (hH : Good l H) {S : Rep n (Ol l) → Prop} {ρ₁ ρ₂ : Rep n (Ol l)}
    {r : Ol l → Rep n (Ol l)} (F : Fam H (red ρ₁) r) (ha : ∀ g ∈ H, HasAnalyticEntries fun s => (gen (r s) g).val)
    (h0 : ∀ g ∈ H, ρ₁ g = r 0 g) (h1 : ∀ g ∈ H, ρ₂ g = r 1 g) (s : ∀ y, S (r y)) (s1 : S ρ₁)
    (s2 : S ρ₂) : Conn H S ρ₁ ρ₂ := by
  classical
  let r' : Ol l → Rep n (Ol l) := fun y => if y = 0 then ρ₁ else if y = 1 then ρ₂ else r y
  have e : ∀ y, ∀ g ∈ H, r' y g = r y g := fun y g hg => by
    simp only [r']; split_ifs with a b
    · rw [a, h0 g hg]
    · rw [b, h1 g hg]
    · rfl
  have e' : ∀ y, ∀ g ∈ H, gen (r' y) g = gen (r y) g := fun y g hg => by simp only [gen, e y g hg]
  have F' : Fam H (red ρ₁) r' := ⟨fun y => ⟨TensorProductLifting.IsRep.congr (F.mem y).1 (e y), fun g hg => by
      rw [← (F.mem y).2 g hg]; simp only [red, e y g hg]⟩,
    F.near.imp fun c h => ⟨h.1, fun x y g hg => by rw [e' x g hg, e' y g hg]; exact h.2 x y g hg⟩,
    fun ε he => (F.equi ε he).imp fun U h => ⟨h.1, fun g a b x => by
      rw [e' x g b]; exact h.2 g a b x⟩⟩
  refine ⟨Set.range r', ?_, ?_, (hc l n H _ r' hH F' fun g hg => ?_).2, ⟨0, by simp [r']⟩,
    ⟨1, by simp [r']⟩⟩
  · rintro _ ⟨y, rfl⟩; exact F'.mem y
  · rintro _ ⟨y, rfl⟩; simp only [r']; split_ifs; exacts [s1, s2, s y]
  · simp only [e' _ g hg]; exact ha g hg

lemma det_by {k : Fld} {P : Ideal Zb} (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {φ : G}
    (hφ : IsFrob k P φ) {a b : G → Mx l n} (ha : IsHom (loc k P) a) (hb : IsHom (loc k P) b)
    (ca : ContinuousOn a (loc k P)) (cb : ContinuousOn b (loc k P)) (e1 : a 1 = b 1) (eφ : a φ = b φ)
    (eI : ∀ σ ∈ Ine P ⊓ Gal k, a σ = b σ) : ∀ g ∈ loc k P, a g = b g := fun g hg => by
  have hf := frob_loc hk hP hφ
  have pw : ∀ m : ℕ, a (φ ^ m) = b (φ ^ m) := fun m => by
    induction m with
    | zero => simpa using e1
    | succ m ih => rw [pow_succ, ha _ (pow_mem hf m) _ hf, hb _ (pow_mem hf m) _ hf, ih, eφ]
  by_contra c
  have h1 := ((ca.sub cb) g hg).eventually_ne (sub_ne_zero.2 c)
  obtain ⟨U, hU, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h1
  have h3 : (fun u => g * u⁻¹) ⁻¹' U ∈ nhds (1 : G) :=
    ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hU)
  obtain ⟨N, fN, hN⟩ := nhds_Gal h3
  obtain ⟨m, σ, u, x, y, z, e⟩ := exists_eq_inertia_mul_pow_mul hk hP hφ N fN g hg
  have h4 : g * u⁻¹ = σ * φ ^ m := by rw [e]; group
  refine h2 ⟨hN z, mul_mem hg (inv_mem y)⟩ ?_
  show a (g * u⁻¹) - b (g * u⁻¹) = 0
  rw [h4, ha _ (mem_loc_of_mem_inertia x) _ (pow_mem hf m), hb _ (mem_loc_of_mem_inertia x) _ (pow_mem hf m), eI σ x, pw, sub_self]

def AnS (l n : ℕ) [Fact l.Prime] : Subalgebra (Ql l) (Ol l → Mx l n) where
  carrier := {W | HasAnalyticEntries W}
  add_mem' := fun {a b} ha hb i j => by
    simp only [Pi.add_apply, Matrix.add_apply, cC, map_add]; exact (AnalyticFunctionAlgebra l).add_mem (ha i j) (hb i j)
  mul_mem' := fun {a b} ha hb i j => by
    have := (AnalyticFunctionAlgebra l).sum_mem (t := Finset.univ) fun k _ => (AnalyticFunctionAlgebra l).mul_mem (ha i k) (hb k j)
    convert this using 1
    exact Iff.of_eq (congrArg IsUniformLimitOfPolynomials (by funext y; simp [Matrix.mul_apply, cC]))
  algebraMap_mem' c i j := (AnalyticFunctionAlgebra l).algebraMap_mem (algebraMap _ (Mx l n) c i j)
lemma HasAnalyticEntries.const (X : Mx l n) : HasAnalyticEntries fun _ => X := fun i j => (AnalyticFunctionAlgebra l).algebraMap_mem (X i j)
lemma an_coe_id : IsUniformLimitOfPolynomials fun y : Ol l => ((y : Ql l) : ℂ_[l]) := by simpa using IsUniformLimitOfPolynomials₂.poly (l := l) Polynomial.X
lemma HasAnalyticEntries.lin (X : Mx l n) : HasAnalyticEntries fun y => (y : Ql l) • X := fun i j => by
  simp only [Matrix.smul_apply, smul_eq_mul, cC, map_mul]
  exact (AnalyticFunctionAlgebra l).mul_mem an_coe_id (HasAnalyticEntries.const X i j)
lemma HasAnalyticEntries.lim {W : Ol l → Mx l n} (h : ∀ ε > 0, ∃ a, HasAnalyticEntries a ∧ ∀ y, EntrywiseNormLe ε (W y - a y)) : HasAnalyticEntries W :=
  fun i j => IsUniformLimitOfPolynomials₂.lim fun ε he => by
    obtain ⟨a, x, y⟩ := h ε he
    exact ⟨_, x i j, fun z => by rw [cC, cC, ← map_sub, nC]; exact y z i j⟩

end LocalLiftingRing.B
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting Filter Topology IsLocalRing

namespace LocalLiftingRing.B
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {k : Fld} {P : Ideal Zb}

lemma lim_ex (E : Cf l) (fE : FiniteDimensional ℚ_[l] E) (u : ℕ → Ql l) (hu : ∀ N, u N ∈ E) {c : ℝ}
    (c0 : 0 ≤ c) (c1 : c < 1) (h : ∀ N N', N ≤ N' → ‖u N' - u N‖ ≤ c ^ N) :
    ∃ L, ∀ N, ‖L - u N‖ ≤ c ^ N := by
  have : FiniteDimensional ℚ_[l] E.toSubmodule := fE
  have cs : CauchySeq u := cauchySeq_of_le_geometric c 1 c1 fun N => by
    rw [dist_comm, dist_eq_norm, one_mul]; exact h _ _ (Nat.le_succ N)
  obtain ⟨L, -, hL⟩ := cauchySeq_tendsto_of_isComplete E.toSubmodule.complete_of_finiteDimensional
    hu cs
  exact ⟨L, fun N => le_of_tendsto (hL.sub_const (u N)).norm
    (eventually_atTop.2 ⟨N, fun N' => h N N'⟩)⟩

lemma lim_pow (X : Mx l n) (d : ℕ → ℕ) {c : ℝ} (c0 : 0 ≤ c) (c1 : c < 1)
    (h : ∀ N N', N ≤ N' → EntrywiseNormLe (c ^ N) (X ^ d N' - X ^ d N)) : ∃ L, ∀ N, EntrywiseNormLe (c ^ N) (L - X ^ d N) := by
  let E : Cf l := IntermediateField.adjoin _ (Set.range fun p : Fin n × Fin n => X p.1 p.2)
  have fE : FiniteDimensional ℚ_[l] E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have hE : ∀ (m : ℕ) i j, (X ^ m) i j ∈ E := fun m => by
    induction m with
    | zero => intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact sum_mem fun a _ => mul_mem (ih _ _) (IntermediateField.subset_adjoin _ _ ⟨(a, j), rfl⟩)
  choose L hL using fun i j => lim_ex E fE (fun N => (X ^ d N) i j) (fun N => hE _ i j) c0 c1
    fun N N' a => h N N' a i j
  exact ⟨Matrix.of L, fun N i j => hL i j N⟩

lemma pow_cong {X : Mx l n} {t : ℝ} {D a b : ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (hX : EntrywiseNormLe 1 X)
    (h : EntrywiseNormLe t (X ^ D - 1)) (e : a ≡ b [MOD D]) : EntrywiseNormLe t (X ^ a - X ^ b) := by
  wlog hab : b ≤ a generalizing a b
  · exact (this e.symm (by omega)).symm
  obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' hab).1 e.symm
  have := (hX.pow b).mul_l (h.pow_sub t0 (hX.pow D) EntrywiseNormLe.one m)
  rwa [one_pow, mul_sub, mul_one, ← pow_mul, ← pow_add, ← hm, Nat.add_sub_cancel' hab] at this

lemma pow_l {X : Mx l n} {c : ℝ} (cl : ‖(l : Ql l)‖ ≤ c) (c1 : c ≤ 1) (h : EntrywiseNormLe c (X - 1)) (N : ℕ) :
    EntrywiseNormLe (c ^ (N + 1)) (X ^ l ^ N - 1) := by
  have c0 := (norm_nonneg _).trans cl
  induction N with
  | zero => simpa using h
  | succ N ih =>
    have h1 : c ^ (N + 1) ≤ c := pow_le_of_le_one c0 c1 (by omega)
    have := ((ih.geom (by positivity) (h1.trans c1) l).mono
      (mul_le_mul_of_nonneg_right h1 (by positivity))).add (ih.smul cl)
    rwa [sub_add_cancel, ← pow_mul, ← pow_succ, ← pow_succ'] at this

lemma eq_of_pow {c : ℝ} (c1 : c < 1) {X Y : Mx l n} (H : ∀ N, EntrywiseNormLe (c ^ N) (X - Y)) : X = Y :=
  EntrywiseNormLe.eq fun ε he => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he c1
    exact (H N).mono hN.le

lemma unrFam (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {φ : G} (hφ : IsFrob k P φ)
    (M : Ol l → Mx l n) (hM : ∀ s, EntrywiseNormLe 1 (M s)) {e : ℕ} (e0 : 0 < e) {c : ℝ} (cl : ‖(l : Ql l)‖ ≤ c)
    (c1 : c < 1) (h : ∀ s, EntrywiseNormLe c (M s ^ e - 1)) : ∃ W : Ol l → G → Mx l n,
    (∀ s, ∀ a ∈ loc k P, ∀ b ∈ loc k P, W s (a * b) = W s a * W s b) ∧ (∀ s, W s φ = M s) ∧
    (∀ s, ∀ σ ∈ Ine P ⊓ Gal k, W s σ = 1) ∧ ∀ ε > 0, ∃ (d : G → ℕ) (N : Fld),
      FiniteDimensional ℚ N ∧ (∀ g ∈ loc k P, ∀ s, EntrywiseNormLe ε (W s g - M s ^ d g)) ∧
      ∀ g ∈ loc k P, g ∈ Gal N → d g = 0 := by
  have c0 := (norm_nonneg _).trans cl
  have D0 : ∀ N, 0 < e * l ^ N := fun N => Nat.mul_pos e0 (pow_pos (Fact.out : l.Prime).pos N)
  choose ξ x1 x2 x3 x4 using fun N => (unr k P φ hk hP hφ).2 (e * l ^ N) (D0 N)
  choose F f1 f2 using x2
  have hf := frob_loc hk hP hφ
  obtain ⟨d, hd⟩ : ∃ d : ℕ → G → ℕ, ∀ N g, d N g = (ξ N g).toAdd.val := ⟨_, fun _ _ => rfl⟩
  have dm : ∀ N g (a : ℕ), (ξ N g).toAdd = a → d N g ≡ a [MOD e * l ^ N] := fun N g a ha => by
    have : NeZero (e * l ^ N) := ⟨(D0 N).ne'⟩
    rw [← ZMod.natCast_eq_natCast_iff, ← ha, hd, ZMod.natCast_zmod_val]
  have dv : ∀ N g, (ξ N g).toAdd = (d N g : ℕ) := fun N g => by
    have : NeZero (e * l ^ N) := ⟨(D0 N).ne'⟩
    rw [hd, ZMod.natCast_zmod_val]
  have cg : ∀ s N {a b}, a ≡ b [MOD e * l ^ N] → EntrywiseNormLe (c ^ N) (M s ^ a - M s ^ b) := fun s N a b hab =>
    pow_cong (by positivity) (pow_le_one₀ c0 c1.le) (hM s) (by
      rw [pow_mul]
      exact (pow_l cl c1.le (h s) N).mono (pow_le_pow_of_le_one c0 c1.le (by omega))) hab
  have ex : ∀ s g, ∃ L : Mx l n, g ∈ loc k P → ∀ N, EntrywiseNormLe (c ^ N) (L - M s ^ d N g) := fun s g => by
    by_cases hg : g ∈ loc k P
    swap
    · exact ⟨0, fun a => absurd a hg⟩
    obtain ⟨L, hL⟩ := lim_pow (M s) (fun N => d N g) c0 c1 fun N N' hN => cg s N (by
      obtain ⟨a, σ, u, h1, h2, h3, rfl⟩ := exists_eq_inertia_mul_pow_mul hk hP hφ _ (fd_sup (f1 N) (f1 N')) g hg
      have key : ∀ K, u ∈ Gal (F K) → d K (σ * φ ^ a * u) ≡ a [MOD e * l ^ K] := fun K hK =>
        dm K _ a (by
          rw [x1 K _ (mul_mem (mem_loc_of_mem_inertia h1) (pow_mem hf a)) _ h2, x1 K _ (mem_loc_of_mem_inertia h1) _ (pow_mem hf a),
            x4 K σ h1, f2 K u h2 hK, (x1 K).pow hf, x3]; simp)
      exact ((key N' (Gal_sup_le_right h3)).of_dvd (mul_dvd_mul_left _ (pow_dvd_pow _ hN))).trans
        (key N (Gal_sup_le_left h3)).symm)
    exact ⟨L, fun _ => hL⟩
  choose W hW using ex
  have eq : ∀ {X Y : Mx l n}, (∀ N, EntrywiseNormLe (c ^ N) (X - Y)) → X = Y := eq_of_pow c1
  have w1 : ∀ s, ∀ g ∈ loc k P, EntrywiseNormLe 1 (W s g) := fun s g hg => by
    have := hW s g hg 0
    rw [pow_zero] at this
    simpa only [sub_add_cancel] using this.add ((hM s).pow (d 0 g))
  refine ⟨W, fun s a ha b hb => eq fun N => ?_, fun s => eq fun N => ?_,
    fun s σ hσ => eq fun N => ?_, fun ε he => ?_⟩
  · refine ((hW s _ (mul_mem ha hb) N).tr (cg s N (dm N _ (d N a + d N b) ?_))).tr ?_
    · rw [x1 N a ha b hb, toAdd_mul, Nat.cast_add, dv N a, dv N b]
    · rw [pow_add]; exact ((hW s a ha N).le_mul_sub_mul (hW s b hb N) (w1 s a ha) ((hM s).pow _)).symm
  · simpa using (hW s _ hf N).tr (cg s N (dm N φ 1 (by simp [x3])))
  · simpa using (hW s _ (mem_loc_of_mem_inertia hσ) N).tr (cg s N (dm N σ 0 (by simp [x4 N σ hσ])))
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he c1
    exact ⟨d N, F N, f1 N, fun g hg s => (hW s g hg N).mono hN.le, fun g a b => by
      simp [hd, f2 N g a b]⟩

lemma unrCurve (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {ρ ρ' : Rep n (Ol l)}
    (h : IsRep (loc k P) ρ) (h' : IsRep (loc k P) ρ') (hr : ∀ g ∈ loc k P, red ρ' g = red ρ g)
    (u : Unram k P (gen ρ)) (u' : Unram k P (gen ρ')) : ∃ r : Ol l → Rep n (Ol l),
    Fam (loc k P) (red ρ) r ∧ (∀ g ∈ loc k P, HasAnalyticEntries fun s => (gen (r s) g).val) ∧
    (∀ g ∈ loc k P, ρ g = r 0 g) ∧ (∀ g ∈ loc k P, ρ' g = r 1 g) ∧ ∀ s, Unram k P (gen (r s)) := by
  have := nf k
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have hf := frob_loc hk hP hφ
  set A := (gen ρ φ).val with hA
  set B := (gen ρ' φ).val with hB
  obtain ⟨c₁, a0, a1, a2⟩ := exists_lt (X := B - A) (red_iff.1 (hr φ hf))
  obtain ⟨N, fN, hN⟩ := near' h (ε := ‖(l : Ql l)‖) (norm_pos_iff.2 p_ne)
  have : Finite (G ⧸ Gal N) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal N)
  have : (Gal N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨e, e0, -, he⟩ := (Gal N).exists_pow_mem_of_index_ne_zero
    Subgroup.FiniteIndex.index_ne_zero φ
  have a3 := hN _ (pow_mem hf e) he
  rw [h.1.gen.pow hf, Units.val_pow_eq_pow_val] at a3
  let M : Ol l → Mx l n := fun s => A + (s : Ql l) • (B - A)
  have m1 : ∀ s, EntrywiseNormLe c₁ (M s - A) := fun s => by simpa [M] using a2.smul (nle s)
  have m2 : ∀ s, EntrywiseNormLe 1 (M s) := fun s => by simpa [hA] using ((m1 s).mono a1.le).add (le_gen ρ φ)
  obtain ⟨W, w1, w2, w3, w4⟩ := unrFam hk hP hφ M m2 e0 (le_max_left _ c₁) (max_lt norm_p a1)
    fun s => (((m1 s).pow_sub a0 (m2 s) (le_gen ρ φ) e).mono (le_max_right _ _)).tr
      (a3.mono (le_max_left _ _))
  have w0 : ∀ s, W s 1 = 1 := fun s => w3 s 1 (one_mem _)
  have eqi : ∀ ε > 0, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ loc k P → ∀ s, EntrywiseNormLe ε (W s g - 1) :=
    fun ε he => by
      obtain ⟨d, K, x, y, z⟩ := w4 ε he
      exact ⟨_, Gal_nhds K x, fun g a b s => by simpa [z g b a] using y g b s⟩
  have an : ∀ g ∈ loc k P, HasAnalyticEntries fun s => W s g := fun g hg => HasAnalyticEntries.lim fun ε he => by
    obtain ⟨d, K, x, y, z⟩ := w4 ε he
    exact ⟨_, (AnS l n).pow_mem ((AnS l n).add_mem (HasAnalyticEntries.const A) (HasAnalyticEntries.lin (B - A))) (d g), y g hg⟩
  have nr : ∀ s, ∀ g ∈ loc k P, EntrywiseNormLe (max c₁ ‖(l : Ql l)‖) (W s g - W 0 g) := fun s g hg => by
    obtain ⟨d, K, x, y, z⟩ := w4 _ (norm_pos_iff.2 (p_ne (p := l)))
    exact (((y g hg s).mono (le_max_right _ _)).tr ((((m1 s).tr (m1 0).symm).pow_sub a0 (m2 s)
      (m2 0) _).mono (le_max_left _ _))).tr ((y g hg 0).mono (le_max_right _ _)).symm
  have key : ∀ s (τ : Rep n (Ol l)), IsRep (loc k P) τ → Unram k P (gen τ) → (gen τ φ).val = M s →
      ∀ g ∈ loc k P, (gen τ g).val = W s g := fun s τ t1 t2 t3 => by
    obtain ⟨d, K, x, y, z⟩ := w4 1 one_pos
    obtain ⟨r, r1, r2⟩ := mkRep (W s) (w1 s) (w0 s) fun g hg => by
      simpa using (y g hg s).add ((m2 s).pow (d g))
    refine det_by hk hP hφ (fun a ha b hb => by rw [t1.1.gen a ha b hb, Units.val_mul]) (w1 s) t1.2
      ((contOn_of r1.gen fun ε e0 => ?_).congr fun g hg => (r2 g hg).symm)
      (by rw [t1.1.gen.one, w0]; rfl) (by rw [t3, w2]) fun σ hσ => by rw [t2 σ hσ, w3 s σ hσ]; rfl
    obtain ⟨U, a, b⟩ := eqi (ε / 2) (by positivity)
    exact ⟨U, a, fun g x y i j => by rw [r2 g y]; exact (b g x y s i j).trans_lt (by linarith)⟩
  have k0 := key 0 ρ h u (by simp [M, hA])
  obtain ⟨r, r1, r2, r3⟩ := build W ρ w1 w0 ⟨_, max_lt a1 norm_p, fun s g hg => by
    rw [k0 g hg]; exact nr s g hg⟩ eqi an
  exact ⟨r, r2, r3, fun g hg => gen_ext (by rw [r1 0 g hg, k0 g hg]),
    fun g hg => gen_ext (by rw [r1 1 g hg, key 1 ρ' h' u' (by simp [M, hB]) g hg]),
    fun s σ hσ => Units.ext (by rw [r1 s σ (mem_loc_of_mem_inertia hσ), w3 s σ hσ]; rfl)⟩

end LocalLiftingRing.B
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting Filter Topology IsLocalRing

namespace LocalLiftingRing.B
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {k : Fld} {P : Ideal Zb} {H : Subgroup G}

lemma fam_congr {X : Type} {ρb : Rep n (kl l)} {r r' : X → Rep n (Ol l)} (F : Fam H ρb r)
    (e : ∀ y, ∀ g ∈ H, r' y g = r y g) : Fam H ρb r' := by
  have e' : ∀ y, ∀ g ∈ H, gen (r' y) g = gen (r y) g := fun y g hg => by simp only [gen, e y g hg]
  exact ⟨fun y => ⟨TensorProductLifting.IsRep.congr (F.mem y).1 (e y), fun g hg => by
      rw [← (F.mem y).2 g hg]; simp only [red, e y g hg]⟩,
    F.near.imp fun c h => ⟨h.1, fun x y g hg => by rw [e' x g hg, e' y g hg]; exact h.2 x y g hg⟩,
    fun ε he => (F.equi ε he).imp fun U h => ⟨h.1, fun g a b x => by
      rw [e' x g b]; exact h.2 g a b x⟩⟩

lemma gen_diagonalRep_val (a : Fin n → G → (Ol l)ˣ) (g : G) :
    (gen (dg a) g).val = Matrix.diagonal fun j => ((a j g : Ol l) : Ql l) := by
  ext i j; simp [gen, diagonalCharacters_val₂, Matrix.diagonal_apply]; split_ifs <;> simp
lemma le_diag {c : ℝ} (c0 : 0 ≤ c) {a b : Fin n → Ql l} (h : ∀ j, ‖a j - b j‖ ≤ c) :
    EntrywiseNormLe c (Matrix.diagonal a - Matrix.diagonal b) := fun i j => by
  by_cases e : i = j <;> simp [Matrix.diagonal_apply, e, h, c0]
lemma unit_norm (u : (Ol l)ˣ) : ‖((u : Ol l) : Ql l)‖ = 1 ∧
    (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = (((u : Ol l) : Ql l))⁻¹ := by
  have h : ((u : Ol l) : Ql l) * ((u⁻¹ : (Ol l)ˣ) : Ol l) = 1 := by
    exact_mod_cast congrArg Subtype.val u.mul_inv
  refine ⟨le_antisymm (nle _) ?_, eq_inv_of_mul_eq_one_right h⟩
  have := congrArg norm h
  rw [norm_mul, norm_one] at this
  exact this.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (nle _))

lemma exists_analytic_curve_unramified_character (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {μ : G → (Ol l)ˣ}
    (h : IsCh (loc k P) μ) (hI : ∀ g ∈ Ine P ⊓ Gal k, μ g = 1)
    (hr : ∀ g ∈ loc k P, ‖((μ g : Ol l) : Ql l) - 1‖ < 1) : ∃ w : Ol l → G → (Ol l)ˣ,
    (∀ s, IsHom (loc k P) (w s)) ∧
    (∃ c < 1, ∀ s, ∀ g ∈ loc k P, ‖((w s g : Ol l) : Ql l) - 1‖ ≤ c) ∧
    (∀ ε > 0, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ loc k P → ∀ s, ‖((w s g : Ol l) : Ql l) - 1‖ ≤ ε) ∧
    (∀ g ∈ loc k P, IsUniformLimitOfPolynomials fun s => (((w s g : Ol l) : Ql l) : ℂ_[l])) ∧
    (∀ g ∈ loc k P, w 0 g = 1) ∧ (∀ g ∈ loc k P, w 1 g = μ g) ∧
    ∀ s, ∀ g ∈ Ine P ⊓ Gal k, w s g = 1 := by
  obtain ⟨r, F, a, r0, r1, u⟩ := unrCurve hk hP (ρ := dg fun (_ : Fin 1) _ => 1)
    (ρ' := dg fun _ => μ) (isRep_diagonalCharacters_iff.2 fun _ => ⟨fun _ _ _ _ => by simp, continuousOn_const⟩)
    (isRep_diagonalCharacters_iff.2 fun _ => h)
    (fun g hg => red_iff.2 fun i j => by
      simpa [gen_diagonalRep_val, Subsingleton.elim i 0, Subsingleton.elim j 0] using hr g hg)
    (fun g _ => Units.ext (by simp [gen_diagonalRep_val])) fun g hg => Units.ext (by simp [gen_diagonalRep_val, hI g hg])
  have e : ∀ s g, (((Matrix.GeneralLinearGroup.det (r s g) : (Ol l)ˣ) : Ol l) : Ql l) =
      (gen (r s) g).val 0 0 := fun s g => by simp [gen]
  have e0 : ∀ g ∈ loc k P, (gen (r 0) g).val 0 0 = 1 := fun g hg => by simp [gen, ← r0 g hg, diagonalCharacters_val₂]
  refine ⟨fun s g => Matrix.GeneralLinearGroup.det (r s g), fun s x hx y hy => by
    simp only [(F.mem s).1.1 x hx y hy, map_mul], ?_, fun ε he => ?_, fun g hg => ?_,
    fun g hg => Units.ext (Subtype.ext (by rw [e, e0 g hg]; rfl)),
    fun g hg => Units.ext (Subtype.ext (by rw [e]; simp [gen, ← r1 g hg, diagonalCharacters_val₂])),
    fun s g hg => Units.ext (Subtype.ext (by rw [e, u s g hg]; simp))⟩
  · obtain ⟨c, c1, hc⟩ := F.near
    exact ⟨c, c1, fun s g hg => by rw [e, ← e0 g hg]; exact hc s 0 g hg 0 0⟩
  · obtain ⟨U, x, y⟩ := F.equi ε he
    exact ⟨U, x, fun g a b s => by rw [e]; simpa using y g a b s 0 0⟩
  · simp only [e]; exact a g hg 0 0

theorem _root_.LocalLiftingRing.connUnr (hc : T.Curve) : T.ConnUnr := by
  intro l n _ k P hk hP
  have hH := goodLoc l k P Fact.out hk hP
  refine ⟨fun ρ ρ' h h' hr u u' => ?_, fun a b ha hb hI hr => ?_⟩
  · obtain ⟨r, F, a, r0, r1, -⟩ := unrCurve hk hP h h' hr u u'
    exact conn_of hc hH F a r0 r1 (fun _ => trivial) trivial trivial
  have ha' := isRep_diagonalCharacters_iff.1 ha
  have hb' := isRep_diagonalCharacters_iff.1 hb
  have n0 : ∀ u : (Ol l)ˣ, ((u : Ol l) : Ql l) ≠ 0 := fun u =>
    norm_ne_zero_iff.1 (by simp [(unit_norm u).1])
  choose w w1 w2 w3 w4 w5 w6 w7 using fun j => exists_analytic_curve_unramified_character hk hP (μ := fun g => b j g * (a j g)⁻¹)
    ⟨fun x hx y hy => by
      simp only [(ha' j).1 x hx y hy, (hb' j).1 x hx y hy, mul_inv]; exact mul_mul_mul_comm _ _ _ _,
      by simp only [Units.val_mul, MulMemClass.coe_mul, (unit_norm _).2]
         exact (hb' j).2.mul ((ha' j).2.inv₀ fun g _ => n0 _)⟩
    (fun g hg => by simp [hI j g hg]) fun g hg => by
      have := red_iff.1 (hr g hg).symm j j
      simp only [gen_diagonalRep_val, Matrix.sub_apply, Matrix.diagonal_apply_eq] at this
      simp only [Units.val_mul, MulMemClass.coe_mul, (unit_norm _).2]
      rwa [← div_eq_mul_inv, div_sub_one (n0 _), norm_div, (unit_norm _).1, div_one]
  let c : Ol l → Fin n → G → (Ol l)ˣ := fun s j g => a j g * w j s g
  have hc' : ∀ s, IsHom (loc k P) (dg (c s)) := fun s => isHom_diagonalCharacters_iff.2 fun j x hx y hy => by
    simp only [c, (ha' j).1 x hx y hy, w1 j s x hx y hy]; exact mul_mul_mul_comm _ _ _ _
  have es : ∀ s g j, ‖((c s j g : Ol l) : Ql l) - (a j g : Ol l)‖ = ‖((w j s g : Ol l) : Ql l) - 1‖ :=
    fun s g j => by
      simp only [c, Units.val_mul, MulMemClass.coe_mul]
      rw [← mul_sub_one, norm_mul, (unit_norm _).1, one_mul]
  choose d d1 d2 using w2
  obtain ⟨r, r1, r2, r3⟩ := build (H := loc k P) (fun s g => (gen (dg (c s)) g).val) (dg a)
    (fun s x hx y hy => by rw [(hc' s).gen x hx y hy, Units.val_mul])
    (fun s => by rw [(hc' s).gen.one]; rfl)
    ⟨‖fun j => max (d j) 0‖, (pi_norm_lt_iff one_pos).2 fun j => by
      rw [Real.norm_of_nonneg (le_max_right _ _)]; exact max_lt (d1 j) one_pos, fun s g hg => by
      rw [gen_diagonalRep_val, gen_diagonalRep_val]
      refine le_diag (norm_nonneg _) fun j => (es s g j).trans_le ((d2 j s g hg).trans ?_)
      exact ((le_max_left _ 0).trans (le_abs_self _)).trans
        (norm_le_pi_norm (fun j => max (d j) 0) j)⟩
    (fun ε he => by
      choose U u1 u2 using fun j => w3 j ε he
      obtain ⟨V, v1, v2⟩ := IsRep.near ha he
      refine ⟨V ∩ ⋂ j, U j, inter_mem v1 (iInter_mem.2 u1), fun g x y s => EntrywiseNormLe.tr (Y := (gen (dg a) g).val) ?_
        fun i j => (v2 g x.1 y i j).le⟩
      rw [gen_diagonalRep_val, gen_diagonalRep_val]
      exact le_diag he.le fun j => (es s g j).trans_le (u2 j g (Set.mem_iInter.1 x.2 j) y s))
    fun g hg i j => by
      simp only [gen_diagonalRep_val, Matrix.diagonal_apply]
      split_ifs
      · simp only [c, Units.val_mul, MulMemClass.coe_mul, cC, map_mul]
        exact (AnalyticFunctionAlgebra l).mul_mem ((AnalyticFunctionAlgebra l).algebraMap_mem _) (w4 i g hg)
      · exact (AnalyticFunctionAlgebra l).zero_mem
  refine conn_of hc hH (r := fun s => dg (c s))
    (fam_congr r2 fun s g hg => gen_ext (r1 s g hg).symm)
    (fun g hg => by simpa only [r1 _ g hg] using r3 g hg)
    (fun g hg => diagonalCharacters_eq_iff.2 fun j => by simp [c, w5 j g hg])
    (fun g hg => diagonalCharacters_eq_iff.2 fun j => by simp [c, w6 j g hg])
    (fun s => ⟨c s, rfl, fun j g hg => by simp [c, w7 j s g hg]⟩) ⟨a, rfl, fun _ _ _ => rfl⟩
    ⟨b, rfl, fun j g hg => (hI j g hg).symm⟩

end LocalLiftingRing.B
end
section

open Polynomial

namespace LocalLiftingRing.B
variable {K : Type} [Field K] {n : ℕ}

def J (m : ℕ) (A : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j : Fin n, j.val < i.val + m → A i j = 0

section
variable {a b : ℕ} {A B : Matrix (Fin n) (Fin n) K}
lemma J.mono (h : J a A) (e : b ≤ a) : J b A := fun i j x => h i j (by omega)
lemma J.add (h : J a A) (h' : J a B) : J a (A + B) := fun i j x => by simp [h i j x, h' i j x]
lemma J.sub (h : J a A) (h' : J a B) : J a (A - B) := fun i j x => by simp [h i j x, h' i j x]
lemma J.smul (h : J a A) (c : K) : J a (c • A) := fun i j x => by simp [h i j x]
lemma J.mul (h : J a A) (h' : J b B) : J (a + b) (A * B) := fun i j x => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases c : k.val < i.val + a
  · simp [h i k c]
  · simp [h' k j (by omega)]
lemma J.zero : J a (0 : Matrix (Fin n) (Fin n) K) := fun _ _ _ => rfl
lemma J.diag (d : Fin n → K) : J 0 (Matrix.diagonal d) := fun i j x =>
  Matrix.diagonal_apply_ne _ (by rintro rfl; omega)
lemma J.one : J 0 (1 : Matrix (Fin n) (Fin n) K) := J.diag _
lemma J.sum {ι : Type} {s : Finset ι} {f : ι → Matrix (Fin n) (Fin n) K} (h : ∀ i ∈ s, J a (f i)) :
    J a (∑ i ∈ s, f i) := fun i j x => by
  rw [Matrix.sum_apply]; exact Finset.sum_eq_zero fun k hk => h k hk i j x
lemma J.pow (h : J a A) (m : ℕ) : J (a * m) (A ^ m) := by
  induction m with
  | zero => simpa using J.one
  | succ m ih => rw [pow_succ]; exact ih.mul h
lemma J.eq_zero (h : J n A) : A = 0 := by ext i j; exact h i j (by omega)
lemma J.nil (h : J 1 A) : A ^ n = 0 := J.eq_zero (by simpa using h.pow n)
lemma J.of_one (h : J 1 (A - 1)) : J 0 A := by simpa using (h.mono zero_le_one).add J.one
lemma J.succ (h : J a A) (e : ∀ i j : Fin n, j.val = i.val + a → A i j = 0) : J (a + 1) A :=
  fun i j x => if c : j.val = i.val + a then e i j c else h i j (by omega)
lemma J.mul_diag (h : J 0 A) (h' : J 0 B) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i _ (by simp)]
  intro k _ c
  rcases lt_or_gt_of_ne c with c | c
  · simp [h i k c]
  · simp [h' k i c]
lemma J.inv {g : GL (Fin n) K} (h : J 0 g.val) : J 0 g⁻¹.val := by
  have := g.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular (b := id) fun i j x => h i j x
lemma J.conj_diag {g : GL (Fin n) K} (h : J 0 g.val) (hA : J 0 A) (i : Fin n) :
    (g.val * A * g⁻¹.val) i i = A i i := by
  have := h.mul_diag h.inv i
  rw [Units.mul_inv, Matrix.one_apply_eq] at this
  rw [(h.mul hA).mul_diag h.inv, h.mul_diag hA, mul_right_comm, ← this, one_mul]
lemma J.unip_mul (h : J 1 (A - 1)) (h' : J 1 (B - 1)) : J 2 (A * B - 1 - (A - 1) - (B - 1)) := by
  convert h.mul h' using 1
  simp only [mul_sub, sub_mul, mul_one, one_mul]; abel

lemma J.pow_sub (h : J 1 (A - 1)) (h' : J 1 (B - 1)) (e : J a (A - B)) (q : ℕ) :
    J 1 (A ^ q - 1) ∧ J (a + 1) (A ^ q - B ^ q - (q : K) • (A - B)) := by
  induction q with
  | zero => simpa using ⟨J.zero, J.zero⟩
  | succ q ih =>
    have h1 : J a (A ^ q - B ^ q) := by simpa using (ih.2.mono (Nat.le_succ a)).add (e.smul q)
    constructor
    · convert (ih.1.mul h.of_one).add h using 1
      simp only [pow_succ, sub_mul, one_mul]; abel
    · convert (ih.2.add (add_comm 1 a ▸ ih.1.mul e)).add (h1.mul h') using 1
      simp only [pow_succ, Nat.cast_succ, add_smul, one_smul, mul_sub, sub_mul, mul_one, one_mul]
      abel
end

noncomputable def InversePowerDiagonal (n : ℕ) (x : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal fun i => (x ^ i.val)⁻¹

lemma unip_eq [CharZero K] {U V : Matrix (Fin n) (Fin n) K} {q : ℕ} (hq : 2 ≤ q) (h : J 1 (U - 1))
    (h' : J 1 (V - 1)) (e : J 2 (U - V)) (u : InversePowerDiagonal n (q : K) * U = U ^ q * InversePowerDiagonal n (q : K))
    (v : InversePowerDiagonal n (q : K) * V = V ^ q * InversePowerDiagonal n (q : K)) : U = V := by
  have q0 : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have : ∀ m, J (m + 2) (U - V) := fun m => by
    induction m with
    | zero => exact e
    | succ m ih =>
      refine ih.succ fun i j x => ?_
      have h1 := (h.pow_sub h' ih q).2 i j (by omega)
      have h2 := congrFun (congrFun (show InversePowerDiagonal n (q : K) * (U - V) = (U ^ q - V ^ q) * InversePowerDiagonal n (q : K) by
        rw [mul_sub, sub_mul, u, v]) i) j
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      simp only [InversePowerDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, h1, x, Matrix.smul_apply,
        smul_eq_mul] at h2
      by_contra c
      have h3 : (q : K) ^ (m + 1) = 1 := by
        field_simp at h2
        refine mul_left_cancel₀ (mul_ne_zero q0 (pow_ne_zero i.val q0)) ?_
        linear_combination h2
      have := Nat.one_lt_pow (n := m + 1) (by omega) hq
      exact this.ne' (by exact_mod_cast h3)
  exact sub_eq_zero.1 ((this n).mono (by omega)).eq_zero

lemma exists_eig {Φ : Matrix (Fin n) (Fin n) K} (h : J 0 Φ) (hd : Function.Injective fun i => Φ i i) :
    ∃ b : Matrix (Fin n) (Fin n) K, J 1 (b - 1) ∧ Φ * b = b * Matrix.diagonal fun i => Φ i i := by
  classical
  have ae : ∀ (s : Finset (Fin n)), J 0 (aeval Φ (∏ i ∈ s, (X - C (Φ i i)))) ∧
      ∀ j, aeval Φ (∏ i ∈ s, (X - C (Φ i i))) j j = ∏ i ∈ s, (Φ j j - Φ i i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using J.one
    | insert a s ha ih =>
      have h1 : J 0 (aeval Φ (X - C (Φ a a))) := by
        simpa [Algebra.algebraMap_eq_smul_one] using h.sub (J.one.smul _)
      simp only [Finset.prod_insert ha, map_mul]
      exact ⟨h1.mul ih.1, fun j => by
        rw [h1.mul_diag ih.1, ih.2]; simp [Algebra.algebraMap_eq_smul_one]⟩
  let E : Fin n → Matrix (Fin n) (Fin n) K := fun j =>
    aeval Φ (∏ i ∈ Finset.univ.erase j, (X - C (Φ i i)))
  have e0 : ∀ j, E j j j ≠ 0 := fun j => by
    simp only [E, (ae _).2]
    exact Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun c =>
      Finset.ne_of_mem_erase hi (hd c).symm
  have e1 : ∀ j, Φ * E j = Φ j j • E j := fun j => by
    have := Matrix.aeval_self_charpoly Φ
    rw [Matrix.charpoly_of_isUpperTriangular _ fun i j x => h i j x,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul] at this
    simpa [sub_mul, Algebra.algebraMap_eq_smul_one, sub_eq_zero] using this
  refine ⟨Matrix.of fun i j => E j i j / E j j j, J.succ (J.sub (fun i j x => ?_) J.one)
    fun i j x => ?_, ?_⟩
  · simp [E, (ae _).1 i j x]
  · obtain rfl : j = i := Fin.ext x
    simp [e0]
  · ext i j
    have := congrFun (congrFun (e1 j) i) j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_diagonal, Matrix.of_apply]
    simp only [Matrix.mul_apply, Matrix.of_apply, ← mul_div_assoc, ← Finset.sum_div, this]
    ring

def uinv (b : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := ∑ i ∈ Finset.range n, (1 - b) ^ i
lemma mul_uinv_and_uinv_mul_and_bound {b : Matrix (Fin n) (Fin n) K} (h : J 1 (b - 1)) :
    b * uinv b = 1 ∧ uinv b * b = 1 ∧ J 0 (uinv b) := by
  have h1 : J 1 (1 - b) := by simpa using h.smul (-1)
  refine ⟨?_, ?_, J.sum fun i _ => (h1.pow i).mono (by omega)⟩
  · simpa [h1.nil, uinv] using mul_neg_geom_sum (1 - b) n
  · simpa [h1.nil, uinv] using geom_sum_mul_neg (1 - b) n

def Sup (N : Matrix (Fin n) (Fin n) K) : Prop := ∀ i j : Fin n, j.val ≠ i.val + 1 → N i j = 0
lemma Sup.J {N : Matrix (Fin n) (Fin n) K} (h : Sup N) : J 1 N := fun i j x => h i j (by omega)
lemma Sup.dg {N : Matrix (Fin n) (Fin n) K} (h : Sup N) {x : K} (hx : x ≠ 0) :
    InversePowerDiagonal n x * N = x • N * InversePowerDiagonal n x := by
  ext i j
  simp only [InversePowerDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases c : j.val = i.val + 1
  · rw [c, pow_succ]; field_simp
  · simp [h i j c]
lemma inversePowerDiagonal_mul (x y : K) : InversePowerDiagonal n (x * y) = InversePowerDiagonal n x * InversePowerDiagonal n y := by
  simp [InversePowerDiagonal, Matrix.diagonal_mul_diagonal, mul_pow, mul_comm]
lemma Dg_one_eq_one : InversePowerDiagonal n (1 : K) = 1 := by simp [InversePowerDiagonal]

noncomputable def ex (N : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  ∑ i ∈ Finset.range (n + 2), (i.factorial : K)⁻¹ • N ^ i
variable [CharZero K] {N : Matrix (Fin n) (Fin n) K}
lemma ex_eq (h : J 1 N) : ex N = IsNilpotent.exp N := by
  rw [IsNilpotent.exp_eq_sum (k := n + 2) (by rw [pow_add, h.nil, zero_mul])]
  exact Finset.sum_congr rfl fun i _ => by rw [← Rat.cast_smul_eq_qsmul K]; simp
lemma ex_add (h : J 1 N) (a b : K) : ex ((a + b) • N) = ex (a • N) * ex (b • N) := by
  rw [ex_eq (h.smul _), ex_eq (h.smul _), ex_eq (h.smul _), add_smul, IsNilpotent.exp_add_of_commute
    (((Commute.refl N).smul_left a).smul_right b) ⟨n, (h.smul a).nil⟩ ⟨n, (h.smul b).nil⟩]
lemma ex_zero : ex (0 : Matrix (Fin n) (Fin n) K) = 1 := by rw [ex_eq J.zero, IsNilpotent.exp_zero]
lemma ex_pow (h : J 1 N) (q : ℕ) : ex ((q : K) • N) = ex N ^ q := by
  induction q with
  | zero => simp [ex_zero]
  | succ q ih => rw [Nat.cast_succ, ex_add h, ih, one_smul, pow_succ]
omit [CharZero K] in
lemma ex_two (h : J 1 N) : J 2 (ex N - 1 - N) := by
  rw [ex, Finset.sum_range_succ', Finset.sum_range_succ']
  simpa using J.sum fun i (_ : i ∈ Finset.range n) =>
    ((h.pow (i + 1 + 1)).mono (b := 2) (by omega)).smul ((i + 1 + 1).factorial : K)⁻¹
omit [CharZero K] in
lemma ex_one (h : J 1 N) : J 1 (ex N - 1) := by simpa using ((ex_two h).mono one_le_two).add h
omit [CharZero K] in
lemma ex_conj {M D : Matrix (Fin n) (Fin n) K} (h : D * N = M * D) : D * ex N = ex M * D := by
  simp only [ex, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun i _ => by rw [(SemiconjBy.pow_right h i).eq]

end LocalLiftingRing.B
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting GaloisComparison Filter Topology

namespace LocalLiftingRing.B
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {k : Fld} {P : Ideal Zb} {H : Subgroup G} {φ : G}

lemma eps_mul (a b : G) : eps l (a * b) = eps l a * eps l b := by
  have : (a * b).toRingEquiv = a.toRingEquiv * b.toRingEquiv := rfl
  simp [eps, this]
lemma eps_cont : Continuous (eps l) := by
  have h := Units.continuous_val.comp (cyclotomicCharacter.continuous l ℚ Qb)
  exact (continuous_algebraMap _ _).comp (continuous_subtype_val.comp h)
lemma cyclotomicChar_eq_one_of_mem_inertia (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) : eps l g = 1 := by
  simp [eps, TensorProductLifting.ST.cyclotomicCharacter_eq_one_of_mem_inertia₃ hP hl hg]
lemma cop_l (hl : (l : Zb) ∉ P) {p : ℕ} (hp : p.Prime) (h : (p : Zb) ∈ P) : l.Coprime p :=
  (Nat.coprime_primes Fact.out hp).2 (by rintro rfl; exact hl h)
lemma eps_frob (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hφ : IsFrob k P φ) : eps l φ = qq k P := by
  obtain ⟨p, hp, h⟩ := exists_prime_under P
  have : ((cyclotomicCharacter Qb l φ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) = qq k P := by
    refine (PadicInt.ext_of_toZModPow).1 fun m => ?_
    rw [cyclotomicCharacter.toZModPow, map_natCast]
    symm
    refine modularCyclotomicCharacter.unique _ _ _ fun t ht => ?_
    have hz : (t : Qb) ^ l ^ m = 1 := by simpa using congrArg Units.val ((mem_rootsOfUnity _ _).1 ht)
    rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hz]
    exact pow_fix hP hp h ((cop_l hl hp h).pow_left m) hz hφ.2
  simp [eps, this]
lemma norm_cop {p : ℕ} (h : l.Coprime p) (j : ℕ) : ‖((p ^ j : ℕ) : Ql l)‖ = 1 := by
  have : ((p : ℕ) : Ql l) = ((p : ℚ_[l]) : Ql l) := by simp
  rw [Nat.cast_pow, norm_pow, this, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff.2 h, one_pow]

lemma root_small {X : Mx l n} {ε : ℝ} {m : ℕ} (hm : ‖(m : Ql l)‖ = 1) (h : ∀ i j, ‖(X - 1) i j‖ < 1)
    (e0 : 0 ≤ ε) (h' : EntrywiseNormLe ε (X ^ m - 1)) : EntrywiseNormLe ε (X - 1) := by
  let t := ‖fun p : Fin n × Fin n => (X - 1) p.1 p.2‖
  have t0 : 0 ≤ t := norm_nonneg _
  have t1 : t < 1 := (pi_norm_lt_iff one_pos).2 fun p => h _ _
  have t2 : EntrywiseNormLe t (X - 1) := fun i j => norm_le_pi_norm (fun p : Fin n × Fin n => (X - 1) p.1 p.2) (i, j)
  have t3 := (h'.mono (le_max_left _ (t * t))).sub ((t2.geom t0 t1.le m).mono (le_max_right _ _))
  have t4 : t ≤ max ε (t * t) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
    simpa [hm] using t3 p.1 p.2
  refine t2.mono ?_
  rcases le_max_iff.1 t4 with a | a
  · exact a
  · nlinarith

lemma lt_of_red {ρ : Rep n (Ol l)} {g : G} (h : red ρ g = 1) (i j) : ‖((gen ρ g).val - 1) i j‖ < 1 := by
  simpa [gen] using (red_iff (ρ := ρ) (ρ' := 1) (g := g) (g' := g)).1 (by simpa [red] using h) i j

lemma tameRel (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hφ : IsFrob k P φ) {ρ : Rep n (Ol l)} (h : IsRep (loc k P) ρ) (hr : ∀ g ∈ loc k P, red ρ g = 1)
    {τ : G} (hτ : τ ∈ Ine P ⊓ Gal k) : gen ρ φ * gen ρ τ = gen ρ τ ^ qq k P * gen ρ φ := by
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  have hf := frob_loc hk hP hφ
  have ht := mem_loc_of_mem_inertia hτ
  have m1 := mul_mem (mul_mem hf ht) (inv_mem hf)
  have m2 := inv_mem (pow_mem ht (qq k P))
  have : (gen ρ (φ * τ * φ⁻¹ * (τ ^ qq k P)⁻¹)).val = 1 := EntrywiseNormLe.eq fun ε he => by
    obtain ⟨N, fN, hN⟩ := near' h he
    obtain ⟨j, hj⟩ := (tm p P N hp hP hpP fN).1 φ _ hf.1 hφ.2 τ hτ.1
    refine root_small (norm_cop (cop_l hl hp hpP) j) (lt_of_red (hr _ (mul_mem m1 m2))) he.le ?_
    have := hN _ (pow_mem (mul_mem m1 m2) _) hj
    rwa [h.1.gen.pow (mul_mem m1 m2), Units.val_pow_eq_pow_val] at this
  have g := h.1.gen
  rw [Units.val_eq_one, g _ m1 _ m2, g _ (mul_mem hf ht) _ (inv_mem hf), g _ hf _ ht, g.inv hf,
    g.inv (pow_mem ht _), g.pow ht, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  exact this

lemma small {t : G → Ql l} (h : ContinuousOn t H) {ε : ℝ} (he : 0 < ε) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ‖t g - t 1‖ ≤ ε := by
  obtain ⟨N, a, b⟩ := fld_of_nhds (h 1 H.one_mem (Metric.closedBall_mem_nhds _ he))
  exact ⟨N, a, fun g x y => mem_closedBall_iff_norm.1 (b g x y)⟩
lemma bdd_on (hH : IsClosed (H : Set G)) {t : G → Ql l} (h : ContinuousOn t H) :
    ∃ C, 0 < C ∧ ∀ g ∈ H, ‖t g‖ ≤ C := by
  obtain ⟨C, hC⟩ := hH.isCompact.exists_bound_of_continuousOn h
  exact ⟨max C 1, by positivity, fun g hg => (hC g hg).trans (le_max_left _ _)⟩

lemma add_prop (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) {s t : G → Ql l}
    (cs : ContinuousOn s (loc k P)) (ct : ContinuousOn t (loc k P))
    (hs : ∀ a ∈ Ine P ⊓ Gal k, ∀ b ∈ Ine P ⊓ Gal k, s (a * b) = s a + s b)
    (ht : ∀ a ∈ Ine P ⊓ Gal k, ∀ b ∈ Ine P ⊓ Gal k, t (a * b) = t a + t b) {σ τ : G}
    (hσ : σ ∈ Ine P ⊓ Gal k) (hτ : τ ∈ Ine P ⊓ Gal k) : s τ * t σ = s σ * t τ := by
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨C, C0, hC⟩ := bdd_on (closed_loc k P) cs
  obtain ⟨D, D0, hD⟩ := bdd_on (closed_loc k P) ct
  have key : ∀ {r : G → Ql l} {N : Fld} {ε : ℝ} {x y : G} {i j : ℕ},
      (∀ a ∈ Ine P ⊓ Gal k, ∀ b ∈ Ine P ⊓ Gal k, r (a * b) = r a + r b) →
      (∀ g ∈ loc k P, g ∈ Gal N → ‖r g - r 1‖ ≤ ε) → x ∈ Ine P ⊓ Gal k → y ∈ Ine P ⊓ Gal k →
      (x * (y ^ i)⁻¹) ^ p ^ j ∈ Gal N → ‖r x - i * r y‖ ≤ ε := fun {r N ε x y i j} a b c d e => by
    have hm : IsHom (Ine P ⊓ Gal k) fun g => Multiplicative.ofAdd (r g) := fun u hu v hv => by
      simp only [a u hu v hv, ofAdd_add]
    have m := mul_mem c (inv_mem (pow_mem d i))
    have h1 := congrArg Multiplicative.toAdd (hm.pow m (p ^ j))
    have h4 := (hm _ c _ (inv_mem (pow_mem d i))).trans (congrArg _ ((hm.inv (pow_mem d i)).trans
      (congrArg _ (hm.pow d i))))
    beta_reduce at h4
    rw [h4] at h1
    have h2 := b _ (mem_loc_of_mem_inertia (pow_mem m _)) e
    have h3 : r 1 = 0 := congrArg Multiplicative.toAdd hm.one
    simp only [toAdd_ofAdd, toAdd_pow, toAdd_mul, toAdd_inv, nsmul_eq_mul] at h1
    rwa [h3, sub_zero, h1, norm_mul, norm_cop (cop_l hl hp hpP), one_mul, ← sub_eq_add_neg] at h2
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε he => ?_))
  obtain ⟨N, fN, hN⟩ := small cs (ε := ε / D) (by positivity)
  obtain ⟨M, fM, hM⟩ := small ct (ε := ε / C) (by positivity)
  obtain ⟨y, hy, H⟩ := (tm p P _ hp hP hpP (fd_sup fN fM)).2 k
  obtain ⟨i, j, a⟩ := H τ hτ
  obtain ⟨i', j', b⟩ := H σ hσ
  have e1 : ∀ {x z : Ql l}, ‖x‖ ≤ ε / D → ‖z‖ ≤ D → ‖x * z‖ ≤ ε := fun x z => by
    rw [norm_mul, ← div_mul_cancel₀ ε D0.ne']; exact mul_le_mul x z (norm_nonneg _) (by positivity)
  have e2 : ∀ {x z : Ql l} (i : ℕ), ‖x‖ ≤ ε / C → ‖z‖ ≤ C → ‖i * (x * z)‖ ≤ ε := fun i x z => by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ?_
    rw [norm_mul, ← div_mul_cancel₀ ε C0.ne']; exact mul_le_mul x z (norm_nonneg _) (by positivity)
  have := sub_le (sub_le (add_le (e1 (key hs hN hτ hy (Gal_sup_le_left a)) (hD _ (mem_loc_of_mem_inertia hσ)))
    (e2 i (key ht hM hσ hy (Gal_sup_le_right b)) (hC _ (mem_loc_of_mem_inertia hy))))
    (e1 (key hs hN hσ hy (Gal_sup_le_left b)) (hD _ (mem_loc_of_mem_inertia hτ))))
    (e2 i' (key ht hM hτ hy (Gal_sup_le_right a)) (hC _ (mem_loc_of_mem_inertia hy)))
  rw [zero_add]
  refine le_of_eq_of_le (congrArg norm ?_) this
  ring

structure Kap (k : Fld) (P : Ideal Zb) (φ : G) (κ : G → Ql l) : Prop where
  cont : ContinuousOn κ (loc k P)
  coc : ∀ g ∈ loc k P, ∀ h ∈ loc k P, κ (g * h) = κ g + eps l g * κ h
  frob : κ φ = 0
  ne : ∃ σ ∈ Ine P ⊓ Gal k, κ σ ≠ 0

lemma exists_kap (hK : Kummer) (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hφ : IsFrob k P φ) : ∃ κ : G → Ql l, Kap k P φ κ := by
  obtain ⟨κ, c1, -, c3, σ, hσ, c4⟩ := hK l k P hk hP hl
  have q1 : eps l φ - 1 ≠ 0 := by
    rw [eps_frob hP hl hφ, sub_ne_zero]
    have := TensorProductLifting.ST.two_le_residueCard_of_isMaximal hk hP
    exact_mod_cast (by omega : qq k P ≠ 1)
  refine ⟨fun g => algebraMap _ _ (κ g) - algebraMap _ _ (κ φ) / (eps l φ - 1) * (eps l g - 1),
    ((continuous_algebraMap _ _).comp_continuousOn c1).sub
      (continuous_const.mul (eps_cont.sub continuous_const)).continuousOn, fun g hg h hh => ?_,
    by rw [div_mul_cancel₀ _ q1, sub_self], σ, hσ, by simpa [cyclotomicChar_eq_one_of_mem_inertia hP hl hσ.1] using c4⟩
  rw [c3 g hg h hh, map_add, map_mul, eps_mul]
  change _ + eps l g * _ - _ = _
  ring

noncomputable def expNilpotentModel (κ : G → Ql l) (N : Mx l n) (g : G) : Mx l n := ex (κ g • N) * InversePowerDiagonal n (eps l g)

lemma continuous_inversePowerDiagonal_cyclotomicChar : Continuous fun g => InversePowerDiagonal n (eps l g) :=
  Continuous.matrix_diagonal (continuous_pi fun i => (eps_cont.pow _).inv₀ fun g =>
    pow_ne_zero _ (eps_ne g))
variable {κ : G → Ql l} {N : Mx l n}
lemma isHom_mdl (h : Kap k P φ κ) (hN : Sup N) : IsHom (loc k P) (expNilpotentModel κ N) := fun a ha b hb => by
  have h1 : InversePowerDiagonal n (eps l a) * (κ b • N) = ((eps l a * κ b) • N) * InversePowerDiagonal n (eps l a) := by
    rw [mul_smul_comm, hN.dg (eps_ne a), smul_mul_assoc, smul_mul_assoc, smul_smul, mul_comm]
  simp only [expNilpotentModel]
  rw [h.coc a ha b hb, ex_add hN.J, eps_mul, inversePowerDiagonal_mul, mul_assoc, mul_assoc,
    ← mul_assoc (InversePowerDiagonal n _) (ex _), ex_conj h1, mul_assoc]
lemma eps_one : eps l 1 = 1 := by
  have := eps_mul (l := l) 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (eps_ne 1)).1 this.symm
lemma mdl_one_eq_one (h : Kap k P φ κ) : expNilpotentModel κ N 1 = 1 := by
  have := h.coc 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, eps_one, one_mul, left_eq_add] at this
  simp [expNilpotentModel, this, ex_zero, eps_one, Dg_one_eq_one]
lemma continuousOn_mdl (h : Kap k P φ κ) : ContinuousOn (expNilpotentModel κ N) (loc k P) :=
  ContinuousOn.mul (continuousOn_finset_sum _ fun i _ =>
    ((h.cont.fun_smul continuousOn_const).fun_pow i).fun_const_smul _) continuous_inversePowerDiagonal_cyclotomicChar.continuousOn

lemma classify (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hφ : IsFrob k P φ) (h : Kap k P φ κ) {u : G → Mx l n} (hu : IsHom (loc k P) u) (u1 : u 1 = 1)
    (cu : ContinuousOn u (loc k P)) (tri : ∀ g ∈ loc k P, J 0 (u g))
    (dia : ∀ g ∈ loc k P, ∀ i, u g i i = (eps l g ^ i.val)⁻¹)
    (rel : ∀ τ ∈ Ine P ⊓ Gal k, u φ * u τ = u τ ^ qq k P * u φ) :
    ∃ b N : Mx l n, J 1 (b - 1) ∧ Sup N ∧ ∀ g ∈ loc k P, u g = b * expNilpotentModel κ N g * uinv b := by
  have hf := frob_loc hk hP hφ
  have hq := TensorProductLifting.ST.two_le_residueCard_of_isMaximal hk hP
  have q0 : (qq k P : Ql l) ≠ 0 := by exact_mod_cast (by omega : qq k P ≠ 0)
  have eφ := eps_frob (l := l) hP hl hφ
  obtain ⟨b, b1, b2⟩ := exists_eig (tri φ hf) fun i j e => by
    simp only [dia φ hf, eφ, inv_inj] at e
    exact Fin.ext (Nat.pow_right_injective hq (by exact_mod_cast e))
  obtain ⟨i1, i2, i3⟩ := mul_uinv_and_uinv_mul_and_bound b1
  let w : G → Mx l n := fun g => uinv b * u g * b
  have wm : ∀ X Y : Mx l n, uinv b * (X * Y) * b = uinv b * X * b * (uinv b * Y * b) := fun X Y => by
    simp only [mul_assoc]; rw [← mul_assoc b, i1, one_mul]
  have hw : IsHom (loc k P) w := fun x hx y hy => by simp only [w, hu x hx y hy, wm]
  have cw : ContinuousOn w (loc k P) := (continuousOn_const.mul cu).mul continuousOn_const
  have wφ : w φ = InversePowerDiagonal n (qq k P : Ql l) := by
    simp only [w, mul_assoc, b2]
    rw [← mul_assoc, i2, one_mul]; simp only [dia φ hf, eφ, InversePowerDiagonal]
  have wI : ∀ τ ∈ Ine P ⊓ Gal k, J 1 (w τ - 1) := fun τ hτ => by
    have : J 1 (u τ - 1) := ((tri τ (mem_loc_of_mem_inertia hτ)).sub J.one).succ fun i j x => by
      obtain rfl : j = i := Fin.ext x
      simp [dia τ (mem_loc_of_mem_inertia hτ), cyclotomicChar_eq_one_of_mem_inertia hP hl hτ.1]
    simpa [w, mul_sub, sub_mul, i2] using (i3.mul this).mul b1.of_one
  have wr : ∀ τ ∈ Ine P ⊓ Gal k, w φ * w τ = w τ ^ qq k P * w φ := fun τ hτ => by
    have : ∀ m : ℕ, uinv b * u τ ^ m * b = w τ ^ m := fun m => by
      induction m with
      | zero => simp [i2]
      | succ m ih => rw [pow_succ, wm, ih, pow_succ]
    rw [← this, ← wm, ← wm, rel τ hτ]
  obtain ⟨σ, hσ, s0⟩ := h.ne
  let N : Mx l n := Matrix.of fun i j => if j.val = i.val + 1 then w σ i j / κ σ else 0
  have hN : Sup N := fun i j x => by simp [N, x]
  refine ⟨b, N, b1, hN, fun g hg => ?_⟩
  have := det_by hk hP hφ hw (isHom_mdl h hN) cw (continuousOn_mdl h) (by simp [w, u1, i2, mdl_one_eq_one h])
    (by simp [wφ, expNilpotentModel, h.frob, ex_zero, eφ]) (fun τ hτ => ?_) g hg
  · rw [← this]; simp only [w, ← mul_assoc, i1, one_mul]; rw [mul_assoc, i1, mul_one]
  have hJ := hN.J.smul (κ τ)
  simp only [expNilpotentModel, cyclotomicChar_eq_one_of_mem_inertia hP hl hτ.1, Dg_one_eq_one, mul_one]
  refine unip_eq hq (wI τ hτ) (ex_one hJ) ?_ (wφ ▸ wr τ hτ) ?_
  · have h2 : J 2 (w τ - 1 - κ τ • N) := ((wI τ hτ).sub hJ).succ fun i j x => by
      have ne : i ≠ j := by rintro rfl; omega
      have := add_prop hP hl (s := fun g => w g i j) (continuousOn_pi.1 (continuousOn_pi.1 cw i) j)
        h.cont (fun a ha b hb => by
          have := (wI a ha).unip_mul (wI b hb) i j (by omega)
          rw [← hw a (mem_loc_of_mem_inertia ha) b (mem_loc_of_mem_inertia hb)] at this
          simp only [Matrix.sub_apply, Matrix.one_apply_ne ne] at this
          linear_combination this)
        (fun a ha b hb => by rw [h.coc a (mem_loc_of_mem_inertia ha) b (mem_loc_of_mem_inertia hb), cyclotomicChar_eq_one_of_mem_inertia hP hl ha.1, one_mul])
        hσ hτ
      simp only [Matrix.sub_apply, Matrix.one_apply_ne ne, N, Matrix.smul_apply, Matrix.of_apply,
        if_pos x, smul_eq_mul]
      field_simp
      linear_combination this
    convert h2.sub (ex_two hJ) using 1
    abel
  · rw [← ex_pow hJ]
    exact ex_conj (by rw [mul_smul_comm, hN.dg q0, smul_comm, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, smul_comm])

end LocalLiftingRing.B
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Filter Topology IsLocalRing

namespace LocalLiftingRing.B
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {H : Subgroup G}

structure Pth (γ γ' : Ol l → Mx l n) : Prop where
  an : HasAnalyticEntries γ
  an' : HasAnalyticEntries γ'
  le : ∀ s, EntrywiseNormLe 1 (γ s)
  le' : ∀ s, EntrywiseNormLe 1 (γ' s)
  inv : ∀ s, γ s * γ' s = 1
lemma Pth.inv' {γ γ' : Ol l → Mx l n} (h : Pth γ γ') (s) : γ' s * γ s = 1 := mul_eq_one_comm.1 (h.inv s)
lemma Pth.const {a a' : Mx l n} (h : EntrywiseNormLe 1 a) (h' : EntrywiseNormLe 1 a') (e : a * a' = 1) :
    Pth (fun _ => a) fun _ => a' := ⟨HasAnalyticEntries.const a, HasAnalyticEntries.const a', fun _ => h, fun _ => h', fun _ => e⟩
lemma Pth.mul {a a' b b' : Ol l → Mx l n} (h : Pth a a') (h' : Pth b b') :
    Pth (fun s => a s * b s) fun s => b' s * a' s :=
  ⟨(AnS l n).mul_mem h.an h'.an, (AnS l n).mul_mem h'.an' h.an', fun s => (h.le s).mul_l (h'.le s),
    fun s => (h'.le' s).mul_l (h.le' s), fun s => by
      rw [mul_assoc, ← mul_assoc (b s), h'.inv, one_mul, h.inv]⟩

def Q (X : Mx l n) : Prop := ∃ (γ γ' : Ol l → Mx l n) (d : Fin n → Ql l), Pth γ γ' ∧ γ 0 = 1 ∧
  (∀ i, ‖d i‖ = 1) ∧ X = γ 1 * Matrix.diagonal d

lemma diag_unit {d : Fin n → Ql l} (h : ∀ i, ‖d i‖ = 1) : EntrywiseNormLe 1 (Matrix.diagonal d) ∧
    EntrywiseNormLe 1 (Matrix.diagonal fun i => (d i)⁻¹) ∧
    Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
  have : ∀ i, d i ≠ 0 := fun i => norm_ne_zero_iff.1 (by simp [h])
  refine ⟨fun i j => ?_, fun i j => ?_, by simp [Matrix.diagonal_mul_diagonal, this]⟩ <;>
    by_cases e : i = j <;> simp [Matrix.diagonal_apply, e, h]

lemma Q.mul {X Y : Mx l n} (h : Q X) (h' : Q Y) : Q (X * Y) := by
  obtain ⟨a, a', d, a1, a2, a3, rfl⟩ := h
  obtain ⟨b, b', e, b1, b2, b3, rfl⟩ := h'
  obtain ⟨x, y, z⟩ := diag_unit a3
  have z' := mul_eq_one_comm.1 z
  refine ⟨_, _, fun i => d i * e i, a1.mul (((Pth.const x y z).mul b1).mul (Pth.const y x z')),
    by simp [a2, b2, z], fun i => by simp [a3, b3], ?_⟩
  rw [← Matrix.diagonal_mul_diagonal]
  simp only [mul_assoc]
  rw [← mul_assoc (Matrix.diagonal fun i => (d i)⁻¹), z', one_mul]

lemma lift_int {X : Mx l n} (h : EntrywiseNormLe 1 X) : ∃ A : Matrix (Fin n) (Fin n) (Ol l),
    (algebraMap (Ol l) (Ql l)).mapMatrix A = X := ⟨Matrix.of fun i j => ⟨X i j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (h i j)⟩, rfl⟩
lemma le_map (A : Matrix (Fin n) (Fin n) (Ol l)) : EntrywiseNormLe 1 ((algebraMap (Ol l) (Ql l)).mapMatrix A) :=
  fun i j => nle (A i j)
lemma res_mat {A B : Matrix (Fin n) (Fin n) (Ol l)} :
    (residue (Ol l)).mapMatrix A = (residue (Ol l)).mapMatrix B ↔ ∀ i j,
      ‖((algebraMap (Ol l) (Ql l)).mapMatrix A - (algebraMap (Ol l) (Ql l)).mapMatrix B) i j‖ < 1 := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => Iff.trans ?_ (res_eq_zero (x := A i j - B i j))
  rw [map_sub, sub_eq_zero]; rfl

lemma Q.near {X : Mx l n} (h : ∀ i j, ‖(X - 1) i j‖ < 1) : Q X := by
  obtain ⟨c, c0, c1, hc⟩ := exists_lt h
  have hs : ∀ s : Ol l, EntrywiseNormLe c ((s : Ql l) • (1 - X)) := fun s => by simpa using hc.symm.smul (nle s)
  have ex : ∀ s : Ol l, ∃ Y : Mx l n, EntrywiseNormLe 1 Y ∧ (1 - (s : Ql l) • (1 - X)) * Y = 1 := fun s => by
    obtain ⟨A, hA⟩ := lift_int (EntrywiseNormLe.one.sub ((hs s).mono c1.le))
    have h1 : (residue (Ol l)).mapMatrix A = (residue (Ol l)).mapMatrix 1 := res_mat.2 fun i j => by
      rw [hA, map_one]; simpa using (hs s i j).trans_lt c1
    have h2 : IsUnit A.det := (isUnit_map_iff (residue (Ol l)) _).1 (by
      rw [RingHom.map_det, h1]; simp)
    exact ⟨_, le_map A⁻¹, by rw [← hA, ← map_mul, Matrix.mul_nonsing_inv _ h2, map_one]⟩
  choose Y y1 y2 using ex
  have an := HasAnalyticEntries.lin (1 - X)
  refine ⟨_, Y, 1, ⟨(AnS l n).sub_mem (AnS l n).one_mem an, HasAnalyticEntries.lim fun ε he => ?_,
    fun s => EntrywiseNormLe.one.sub ((hs s).mono c1.le), y1, y2⟩, by simp, by simp, by simp⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one he c1
  refine ⟨_, (AnS l n).sum_mem (t := Finset.range N) fun i _ => (AnS l n).pow_mem an i, fun s => ?_⟩
  have h1 := congrArg (· * Y s) (geom_sum_mul_neg ((s : Ql l) • (1 - X)) N)
  simp only [mul_assoc, y2, mul_one, sub_mul, one_mul] at h1
  have h2 : ∀ m : ℕ, EntrywiseNormLe (c ^ m) (((s : Ql l) • (1 - X)) ^ m) := fun m => by
    induction m with
    | zero => simpa using EntrywiseNormLe.one
    | succ m ih => rw [pow_succ, pow_succ]; exact ih.mul (hs s)
  simp only [Finset.sum_apply, Pi.pow_apply, h1, sub_sub_cancel]
  exact ((h2 N).mul_r (y1 s)).mono hN.le

lemma Q.all {X X' : Mx l n} (h : EntrywiseNormLe 1 X) (h' : EntrywiseNormLe 1 X') (e : X * X' = 1) : Q X := by
  obtain ⟨A, rfl⟩ := lift_int h
  obtain ⟨A', rfl⟩ := lift_int h'
  have e1 : A * A' = 1 := Matrix.map_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective
    (by rw [← map_mul, ← map_one (algebraMap (Ol l) (Ql l)).mapMatrix] at e; exact e)
  have d0 : ((residue (Ol l)).mapMatrix A).det ≠ 0 :=
    (Matrix.isUnit_det_of_right_inverse (B := (residue (Ol l)).mapMatrix A')
      (by rw [← map_mul, e1, map_one])).ne_zero
  obtain ⟨B, b1, b2⟩ := Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M => ∃ B : Matrix (Fin n) (Fin n) (Ol l), (residue (Ol l)).mapMatrix B = M ∧
      Q ((algebraMap (Ol l) (Ql l)).mapMatrix B)) _ d0
    (fun D hD => by
      choose d hd using fun i => residue_surjective (D i)
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
      refine ⟨Matrix.diagonal d, by simp [hd], _, _, fun i => d i, Pth.const EntrywiseNormLe.one EntrywiseNormLe.one (one_mul _),
        rfl, fun i => le_antisymm (nle _) (not_lt.1 fun c => hD i (by simp) ?_), by
          rw [one_mul]; exact Matrix.diagonal_map (map_zero _)⟩
      rw [← hd, res_eq_zero.2 c])
    (fun t => by
      obtain ⟨c, hc⟩ := residue_surjective t.c
      let E : Mx l n := Matrix.single t.i t.j (c : Ql l)
      have le : ∀ s : Ol l, EntrywiseNormLe 1 ((s : Ql l) • E) := fun s => by
        simpa using EntrywiseNormLe.smul (c := 1) (X := E) (fun i j => by
          simp only [E, Matrix.single_apply]; split_ifs <;> simp [nle]) (nle s)
      have ee : E * E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ t.hij.symm _
      refine ⟨Matrix.transvection t.i t.j c, ?_, _, _, 1,
        ⟨(AnS l n).add_mem (AnS l n).one_mem (HasAnalyticEntries.lin E), (AnS l n).sub_mem (AnS l n).one_mem (HasAnalyticEntries.lin E),
          fun s => EntrywiseNormLe.one.add (le s), fun s => EntrywiseNormLe.one.sub (le s), fun s => ?_⟩, by simp, by simp, ?_⟩
      · rw [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.transvection, map_add,
          map_one, ← hc]
        simp [Matrix.map_single]
      · simp [mul_sub, add_mul, ee]
      · rw [Matrix.transvection, map_add, map_one]
        simp [E, Matrix.map_single])
    fun M N _ _ ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ => ⟨a * b, by rw [map_mul, a1, b1], by
      rw [map_mul]; exact a2.mul b2⟩
  obtain ⟨c, c0, c1, hc⟩ := exists_lt (res_mat.1 b1.symm)
  obtain ⟨γ, γ', d, g1, -, g3, g4⟩ := id b2
  obtain ⟨x, y, z⟩ := diag_unit g3
  have p := g1.mul (Pth.const x y z)
  have := (Q.near (X := _ * (_ * γ' 1)) fun i j => by
    have := (hc.mul_r (p.le' 1) i j).trans_lt c1
    rwa [sub_mul, g4, p.inv 1] at this).mul b2
  rwa [g4, mul_assoc, p.inv' 1, mul_one] at this

def BoundedAnalyticFamilyAlgebra (l n : ℕ) [Fact l.Prime] (H : Subgroup G) : Subalgebra (Ql l) (Ol l × G → Mx l n) where
  carrier := {W | (∃ C, 0 < C ∧ ∀ s, ∀ g ∈ H, EntrywiseNormLe C (W (s, g))) ∧
    (∀ ε > 0, ∃ U ∈ nhds (1 : G), ∀ g ∈ U, g ∈ H → ∀ s, EntrywiseNormLe ε (W (s, g) - W (s, 1))) ∧
    ∀ g ∈ H, HasAnalyticEntries fun s => W (s, g)}
  add_mem' := fun {a b} ⟨⟨C, c0, hC⟩, a2, a3⟩ ⟨⟨D, d0, hD⟩, b2, b3⟩ =>
    ⟨⟨max C D, by positivity, fun s g hg => ((hC s g hg).mono (le_max_left _ _)).add
      ((hD s g hg).mono (le_max_right _ _))⟩, fun ε he => by
      obtain ⟨U, u1, u2⟩ := a2 ε he
      obtain ⟨V, v1, v2⟩ := b2 ε he
      refine ⟨_, inter_mem u1 v1, fun g x y s => ?_⟩
      simp only [Pi.add_apply, add_sub_add_comm]
      exact (u2 g x.1 y s).add (v2 g x.2 y s), fun g hg => (AnS l n).add_mem (a3 g hg) (b3 g hg)⟩
  mul_mem' := fun {a b} ⟨⟨C, c0, hC⟩, a2, a3⟩ ⟨⟨D, d0, hD⟩, b2, b3⟩ =>
    ⟨⟨C * D, by positivity, fun s g hg => (hC s g hg).mul (hD s g hg)⟩, fun ε he => by
      obtain ⟨U, u1, u2⟩ := a2 (ε / D) (by positivity)
      obtain ⟨V, v1, v2⟩ := b2 (ε / C) (by positivity)
      refine ⟨_, inter_mem u1 v1, fun g x y s => ?_⟩
      have h1 := (hC s g y).mul (v2 g x.2 y s)
      have h2 := (u2 g x.1 y s).mul (hD s 1 H.one_mem)
      rw [mul_div_cancel₀ _ c0.ne'] at h1
      rw [div_mul_cancel₀ _ d0.ne'] at h2
      simpa only [mul_sub, sub_mul, sub_add_sub_cancel, Pi.mul_apply] using h1.add h2,
      fun g hg => (AnS l n).mul_mem (a3 g hg) (b3 g hg)⟩
  algebraMap_mem' c := ⟨⟨‖c‖ + 1, by positivity, fun s g _ => by
      simpa [Algebra.algebraMap_eq_smul_one] using EntrywiseNormLe.one.smul (by linarith : ‖c‖ ≤ ‖c‖ + 1)⟩,
    fun ε he => ⟨_, univ_mem, fun g _ _ s => by simpa using EntrywiseNormLe.zero he.le⟩, fun _ _ => HasAnalyticEntries.const _⟩

lemma BoundedAnalyticFamilyAlgebra.mem_boundedAnalyticFamilyAlgebra_of_hasAnalyticEntries {a : Ol l → Mx l n} (h : HasAnalyticEntries a) : (fun p => a p.1) ∈ BoundedAnalyticFamilyAlgebra l n H := by
  choose C c0 hC using fun p : Fin n × Fin n => IsUniformLimitOfPolynomials₂.bdd (h p.1 p.2)
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  exact ⟨⟨max 1 D, by positivity, fun y _ _ i j => ((nC _).symm.trans_le (hC (i, j) y)).trans
    ((hD ⟨_, rfl⟩).trans (le_max_right _ _))⟩,
    fun ε he => ⟨_, univ_mem, fun g _ _ s => by simpa using EntrywiseNormLe.zero he.le⟩, fun _ _ => h⟩
lemma BoundedAnalyticFamilyAlgebra.of_cont (hH : IsClosed (H : Set G)) {u : G → Mx l n} (h : ContinuousOn u H) :
    (fun p => u p.2) ∈ BoundedAnalyticFamilyAlgebra l n H := by
  have h' : ∀ p : Fin n × Fin n, ContinuousOn (fun g => u g p.1 p.2) H :=
    fun p => continuousOn_pi.1 (continuousOn_pi.1 h p.1) p.2
  choose C hC using fun p => hH.isCompact.exists_bound_of_continuousOn (h' p)
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨⟨max 1 D, by positivity, fun _ g hg i j => (hC (i, j) g hg).trans
    ((hD ⟨_, rfl⟩).trans (le_max_right _ _))⟩, fun ε he => ?_, fun g _ => HasAnalyticEntries.const (u g)⟩
  choose U a b using fun p => mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (h' p 1 H.one_mem (Metric.closedBall_mem_nhds _ he))
  refine ⟨⋂ p, U p, iInter_mem.2 a, fun g x y _ i j => ?_⟩
  have := b (i, j) (Set.mem_inter (Set.mem_iInter.1 x _) y)
  rw [Set.mem_preimage, mem_closedBall_iff_norm] at this
  exact this

end LocalLiftingRing.B
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement TensorProductLifting GaloisComparison Filter Topology

namespace LocalLiftingRing.B
variable {l : ℕ} [Fact l.Prime] {n : ℕ} {k : Fld} {P : Ideal Zb} {H : Subgroup G}

noncomputable def sc (y : Ql l) (U : Mx l n) : Mx l n := Matrix.of fun i j => y ^ (j.val - i.val) * U i j
lemma sc_one (U : Mx l n) : sc 1 U = U := by ext i j; simp [sc]
lemma sc_id (y : Ql l) : sc y (1 : Mx l n) = 1 := by
  ext i j; by_cases h : i = j <;> simp [sc, Matrix.one_apply, h]
lemma sc_sub (y : Ql l) (U V : Mx l n) : sc y (U - V) = sc y U - sc y V := by
  ext i j; simp [sc, mul_sub]
lemma sc_J {y : Ql l} {U : Mx l n} (h : J 0 U) : J 0 (sc y U) := fun i j x => by simp [sc, h i j x]
lemma sc_mul (y : Ql l) {U V : Mx l n} (h : J 0 U) (h' : J 0 V) : sc y (U * V) = sc y U * sc y V := by
  ext i j
  simp only [sc, Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases a : m.val < i.val
  · simp [h i m a]
  by_cases b : j.val < m.val
  · simp [h' m j b]
  rw [show j.val - i.val = m.val - i.val + (j.val - m.val) by omega]; ring
lemma sc_le {c : ℝ} {U : Mx l n} (y : Ol l) (h : EntrywiseNormLe c U) : EntrywiseNormLe c (sc (y : Ql l) U) := fun i j => by
  simp only [sc, Matrix.of_apply, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (nle y))).trans (h i j)
lemma BoundedAnalyticFamilyAlgebra.sc {V : Ol l × G → Mx l n} (h : V ∈ BoundedAnalyticFamilyAlgebra l n H) {a : Ol l → Ol l}
    (ha : IsUniformLimitOfPolynomials fun s => ((a s : Ql l) : ℂ_[l])) : (fun p => sc (a p.1 : Ql l) (V p)) ∈ BoundedAnalyticFamilyAlgebra l n H := by
  obtain ⟨⟨C, c0, hC⟩, h2, h3⟩ := h
  refine ⟨⟨C, c0, fun s g hg => sc_le _ (hC s g hg)⟩, fun ε he => (h2 ε he).imp fun U u =>
    ⟨u.1, fun g x y s => by rw [← sc_sub]; exact sc_le _ (u.2 g x y s)⟩, fun g hg i j => ?_⟩
  simp only [B.sc, Matrix.of_apply, cC, map_mul, map_pow]
  exact (AnalyticFunctionAlgebra l).mul_mem ((AnalyticFunctionAlgebra l).pow_mem ha _) (h3 g hg i j)

lemma unif_lt (hH : IsClosed (H : Set G)) {ρ : Rep n (Ol l)} (h : IsRep H ρ)
    (hr : ∀ g ∈ H, red ρ g = 1) : ∃ c, 0 ≤ c ∧ c < 1 ∧ ∀ g ∈ H, EntrywiseNormLe c ((gen ρ g).val - 1) := by
  have h1 : ContinuousOn (fun g => (gen ρ g).val - 1) H := h.2.sub continuousOn_const
  choose g hg m using fun i j : Fin n => hH.isCompact.exists_isMaxOn ⟨1, H.one_mem⟩
    (continuousOn_pi.1 (continuousOn_pi.1 h1 i) j).norm
  obtain ⟨c, c0, c1, hc⟩ := exists_lt (X := Matrix.of fun i j => ((gen ρ (g i j)).val - 1) i j)
    fun i j => lt_of_red (hr _ (hg i j)) i j
  exact ⟨c, c0, c1, fun x hx i j => (isMaxOn_iff.1 (m i j) x hx).trans (hc i j)⟩

def Tri (H : Subgroup G) (u : G → Mx l n) : Prop :=
  ∀ g ∈ H, J 0 (u g) ∧ ∀ i, u g i i = (eps l g ^ i.val)⁻¹
def ZZ (l n : ℕ) [Fact l.Prime] (H : Subgroup G) : Set (Rep n (Ol l)) :=
  {σ | IsRep H σ ∧ (∀ g ∈ H, red σ g = 1) ∧ Flag H σ 1}

lemma mkCurve (hH : IsClosed (H : Set G)) {ρ : Rep n (Ol l)} (hρ : ρ ∈ ZZ l n H)
    {γ γ' : Ol l → Mx l n} (p : Pth γ γ') {V : Ol l × G → Mx l n} (hV : V ∈ BoundedAnalyticFamilyAlgebra l n H)
    (hm : ∀ s, IsHom H fun g => V (s, g)) (h1 : ∀ s, V (s, 1) = 1) (ht : ∀ s, Tri H fun g => V (s, g))
    {a : Ol l → Ol l} (ha : IsUniformLimitOfPolynomials fun s => ((a s : Ql l) : ℂ_[l])) {c : ℝ} (c1 : c < 1)
    (hc : ∀ s, ∀ g ∈ H, EntrywiseNormLe c (sc (a s : Ql l) (V (s, g)) - 1)) : ∃ r : Ol l → Rep n (Ol l),
    (∀ s, ∀ g ∈ H, (gen (r s) g).val = γ s * sc (a s : Ql l) (V (s, g)) * γ' s) ∧ Fam H (red ρ) r ∧
      (∀ g ∈ H, HasAnalyticEntries fun s => (gen (r s) g).val) ∧ ∀ s, r s ∈ ZZ l n H := by
  obtain ⟨d, -, d1, hd⟩ := unif_lt hH hρ.1 hρ.2.1
  have hW := (BoundedAnalyticFamilyAlgebra l n H).mul_mem ((BoundedAnalyticFamilyAlgebra l n H).mul_mem (BoundedAnalyticFamilyAlgebra.mem_boundedAnalyticFamilyAlgebra_of_hasAnalyticEntries p.an) (BoundedAnalyticFamilyAlgebra.sc hV ha)) (BoundedAnalyticFamilyAlgebra.mem_boundedAnalyticFamilyAlgebra_of_hasAnalyticEntries p.an')
  have w1 : ∀ s, γ s * sc (a s : Ql l) (V (s, 1)) * γ' s = 1 := fun s => by
    rw [h1, sc_id, mul_one, p.inv]
  obtain ⟨r, r1, r2, r3⟩ := build (H := H) (fun s g => γ s * sc (a s : Ql l) (V (s, g)) * γ' s) ρ
    (fun s x hx y hy => by
      rw [show V (s, x * y) = _ from hm s x hx y hy, sc_mul _ (ht s x hx).1 (ht s y hy).1]
      simp only [mul_assoc]; rw [← mul_assoc (γ' s), p.inv', one_mul]) w1
    ⟨_, max_lt c1 d1, fun s g hg => EntrywiseNormLe.tr (Y := 1) (by
      have := ((p.le s).mul_l (hc s g hg)).mul_r (p.le' s)
      rw [mul_sub, sub_mul, mul_one, p.inv] at this
      exact this.mono (le_max_left _ _)) ((hd g hg).symm.mono (le_max_right _ _))⟩
    (fun ε he => (hW.2.1 ε he).imp fun U u => ⟨u.1, fun g x y s => by
      rw [← w1 s]; exact u.2 g x y s⟩) hW.2.2
  refine ⟨r, r1, r2, r3, fun s => ⟨(r2.mem s).1, fun g hg => ((r2.mem s).2 g hg).trans (hρ.2.1 g hg),
    fun _ _ _ _ => by simp, ⟨γ' s, γ s, p.inv' s, p.inv s⟩, fun g hg => ?_⟩⟩
  have : γ' s * (gen (r s) g).val * γ s = sc (a s : Ql l) (V (s, g)) := by
    rw [r1 s g hg]; simp only [← mul_assoc, p.inv', one_mul]; rw [mul_assoc, p.inv', mul_one]
  simp only [Units.val_mul, Units.inv_mk, this]
  exact ⟨fun i j x => sc_J (ht s g hg).1 i j x, fun i => by simpa [sc] using (ht s g hg).2 i⟩

lemma std {σ : Rep n (Ol l)} (h : Flag H σ 1) : ∃ a a' : Mx l n, EntrywiseNormLe 1 a ∧ EntrywiseNormLe 1 a' ∧ a * a' = 1 ∧
    Tri H fun g => a' * (gen σ g).val * a := by
  obtain ⟨-, X, hX⟩ := h
  obtain ⟨g₀, hg⟩ := LiftingRingComputation.iwasawa (O := Ol l) X⁻¹
  refine ⟨(gen (fun _ => g₀) 1).val, (gen (fun _ => g₀⁻¹) 1).val, le_gen _ _, le_gen _ _,
    by rw [← Units.val_mul, gen, gen, ← map_mul, mul_inv_cancel, map_one, Units.val_one], fun g x => ?_⟩
  set β := (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) g₀)⁻¹ * X⁻¹ with hβ
  have b : J 0 β.val := fun i j x => hg i j x
  have u : J 0 (X * gen σ g * X⁻¹).val := fun i j y => (hX g x).1 y
  have e : (gen (fun _ => g₀⁻¹) 1).val * (gen σ g).val * (gen (fun _ => g₀) 1).val =
      β.val * (X * gen σ g * X⁻¹).val * β⁻¹.val := by
    simp only [← Units.val_mul, hβ, gen, map_inv]; congr 1; group
  simp only [e]
  exact ⟨(b.mul u).mul b.inv, fun i => by rw [b.conj_diag u, (hX g x).2]; simp⟩

lemma point (hc : T.Curve) (ra : T.RegAlg) (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal)
    (hl : (l : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ) {κ : G → Ql l} (hκ : Kap k P φ κ)
    {ρ σ : Rep n (Ol l)} (hρ : ρ ∈ ZZ l n (loc k P)) (hσ : σ ∈ ZZ l n (loc k P)) {a a' : Mx l n}
    (a1 : EntrywiseNormLe 1 a) (a2 : EntrywiseNormLe 1 a') (a3 : a * a' = 1)
    (t : Tri (loc k P) fun g => a' * (gen σ g).val * a) {f} (hf : Reg (loc k P) (red ρ) f)
    (f0 : f σ ≠ 0) : ∃ b N : Mx l n, J 1 (b - 1) ∧ Sup N ∧
      (∃ c < 1, ∀ g ∈ loc k P, ∀ i : Fin n, ‖(eps l g ^ i.val)⁻¹ - 1‖ ≤ c) ∧
      ∀ᶠ m : ℕ in atTop, ∀ τ : Rep n (Ol l), (∀ g ∈ loc k P, (gen τ g).val =
        a * sc (((l : Ol l) ^ m : Ol l) : Ql l) (b * expNilpotentModel κ N g * uinv b) * a') → f τ ≠ 0 := by
  have hH := goodLoc l k P Fact.out hk hP
  have a4 := mul_eq_one_comm.1 a3
  have wm : ∀ X Y : Mx l n, a' * (X * Y) * a = a' * X * a * (a' * Y * a) := fun X Y => by
    simp only [mul_assoc]; rw [← mul_assoc a, a3, one_mul]
  have hu : IsHom (loc k P) fun g => a' * (gen σ g).val * a := fun x hx y hy => by
    simp only [hσ.1.1.gen x hx y hy, Units.val_mul, wm]
  have u1 : a' * (gen σ 1).val * a = 1 := by rw [hσ.1.1.gen.one]; simpa using a4
  have cu : ContinuousOn (fun g => a' * (gen σ g).val * a) (loc k P) :=
    (continuousOn_const.mul hσ.1.2).mul continuousOn_const
  obtain ⟨b, N, b1, b2, b3⟩ := classify hk hP hl hφ hκ hu u1 cu (fun g x => (t g x).1)
    (fun g x => (t g x).2) fun τ hτ => by
      have : ∀ m : ℕ, a' * (gen σ τ).val ^ m * a = (a' * (gen σ τ).val * a) ^ m := fun m => by
        induction m with
        | zero => simp [a4]
        | succ m ih => rw [pow_succ, wm, ih, pow_succ]
      rw [← this, ← wm, ← wm, ← Units.val_mul, tameRel hk hP hl hφ hσ.1 hσ.2.1 hτ]; simp
  obtain ⟨c, -, c1, hc'⟩ := unif_lt hH.1 hσ.1 hσ.2.1
  have nr : ∀ g ∈ loc k P, EntrywiseNormLe c (a' * (gen σ g).val * a - 1) := fun g x => by
    simpa only [mul_sub, sub_mul, mul_one, a4] using (a2.mul_l (hc' g x)).mul_r a1
  obtain ⟨r, r1, r2, r3, -⟩ := mkCurve hH.1 hρ (Pth.const a1 a2 a3) (BoundedAnalyticFamilyAlgebra.of_cont hH.1 cu)
    (fun _ => hu) (fun _ => u1) (fun _ => t) (a := id) an_coe_id c1 fun s g x => by
      rw [← sc_id (id s : Ol l), ← sc_sub]; exact sc_le _ (nr g x)
  have ext := (ra l n _ (red ρ)).2.2.2.2 hH f hf
  refine ⟨b, N, b1, b2, ⟨c, c1, fun g x i => by simpa [(t g x).2 i] using nr g x i i⟩, ?_⟩
  refine ((hc l n _ _ r hH r2 r3).1 f 1 hf ?_).mono fun m hm τ hτ => ?_
  · rwa [ext _ (r2.mem 1) σ fun g x => gen_ext (by
      rw [r1 1 g x]; simp only [id, OneMemClass.coe_one, sc_one, ← mul_assoc, a3, one_mul]
      rw [mul_assoc, a3, mul_one])]
  · rwa [← ext _ (r2.mem _) τ fun g x => gen_ext (by rw [r1 _ g x, hτ g x, ← b3 g x]; rfl)]

lemma unip_diag {b : Mx l n} (h : J 1 (b - 1)) (i : Fin n) : b i i = 1 := by
  simpa [sub_eq_zero] using h i i (by omega)

theorem _root_.LocalLiftingRing.p72 (hK : Kummer) (hc : T.Curve) (ra : T.RegAlg) : T.LiftsConnectAwayFromEll := by
  intro l n _ k P ρ ρ' hk hP hl _ h h' hr hr' F F'
  have hρ : ρ ∈ ZZ l n (loc k P) := ⟨h, hr, F⟩
  have hH := goodLoc l k P Fact.out hk hP
  refine ⟨ZZ l n (loc k P), fun σ hσ => ⟨hσ.1, fun g x => (hσ.2.1 g x).trans (hr g x).symm⟩,
    fun _ _ => trivial, fun f₁ f₂ hf₁ hf₂ e => ?_, hρ, h', hr', F'⟩
  by_contra! c
  obtain ⟨⟨σ₁, s₁, n₁⟩, σ₂, s₂, n₂⟩ := c
  have := nf k
  obtain ⟨φ, hφ⟩ := exists_frob k P
  obtain ⟨κ, hκ⟩ := exists_kap hK hk hP hl hφ
  obtain ⟨a, a', a1, a2, a3, t₁⟩ := std s₁.2.2
  obtain ⟨d, d', d1, d2, d3, t₂⟩ := std s₂.2.2
  have a4 := mul_eq_one_comm.1 a3
  obtain ⟨γ, γ', δ, p, γ0, hδ, eδ⟩ := Q.all (a2.mul_l d1) (d2.mul_l a1) (by
    rw [mul_assoc, ← mul_assoc d, d3, one_mul, a4])
  have γ0' : γ' 0 = 1 := by simpa [γ0] using p.inv 0
  have p' := (Pth.const a1 a2 a3).mul p
  obtain ⟨-, -, z⟩ := diag_unit hδ
  have z' := mul_eq_one_comm.1 z
  have e1 : a * γ 1 = d * Matrix.diagonal fun i => (δ i)⁻¹ := by
    rw [← mul_one (γ 1), ← z, ← mul_assoc (γ 1), ← eδ]; simp only [← mul_assoc, a3, one_mul]
  have e2 : γ' 1 * a' = Matrix.diagonal δ * d' := by
    have := p'.inv' 1
    rw [e1] at this
    calc _ = γ' 1 * a' * (d * (Matrix.diagonal (fun i => (δ i)⁻¹) * Matrix.diagonal δ) * d') := by
          rw [z', mul_one, d3, mul_one]
      _ = _ := by rw [← mul_assoc d, mul_assoc (d * _), ← mul_assoc (γ' 1 * a'), this, one_mul]
  obtain ⟨b₁, N₁, j₁, u₁, ⟨c, c1, hc'⟩, v₁⟩ := point hc ra hk hP hl hφ hκ hρ s₁ a1 a2 a3 t₁ hf₁ n₁
  obtain ⟨b₂, N₂, j₂, u₂, -, v₂⟩ := point hc ra hk hP hl hφ hκ hρ s₂ (p'.le 1) (p'.le' 1) (p'.inv 1)
    (fun g x => by
      let D : GL (Fin n) (Ql l) := ⟨_, _, z, z'⟩
      have : γ' 1 * a' * (gen σ₂ g).val * (a * γ 1) = D.val * (d' * (gen σ₂ g).val * d) * D⁻¹.val := by
        rw [e1, e2]; simp only [mul_assoc]; rfl
      simp only [this]
      exact ⟨((J.diag _).mul (t₂ g x).1).mul (J.diag _), fun i =>
        (J.conj_diag (g := D) (J.diag _) (t₂ g x).1 i).trans ((t₂ g x).2 i)⟩) hf₂ n₂
  let b : Ol l → Mx l n := fun s => b₁ + (s : Ql l) • (b₂ - b₁)
  let N : Ol l → Mx l n := fun s => N₁ + (s : Ql l) • (N₂ - N₁)
  have hb : ∀ s, J 1 (b s - 1) := fun s => by
    have := j₁.add ((j₂.sub j₁).smul (s : Ql l))
    rwa [sub_sub_sub_cancel_right, sub_add_eq_add_sub] at this
  have hN : ∀ s, Sup (N s) := fun s i j x => by simp [N, u₁ i j x, u₂ i j x]
  have gb : (fun q : Ol l × G => b q.1) ∈ BoundedAnalyticFamilyAlgebra l n (loc k P) :=
    BoundedAnalyticFamilyAlgebra.mem_boundedAnalyticFamilyAlgebra_of_hasAnalyticEntries ((AnS l n).add_mem (HasAnalyticEntries.const _) (HasAnalyticEntries.lin _))
  have gN : (fun q : Ol l × G => κ q.2 • N q.1) ∈ BoundedAnalyticFamilyAlgebra l n (loc k P) := by
    have := (BoundedAnalyticFamilyAlgebra l n (loc k P)).mul_mem (BoundedAnalyticFamilyAlgebra.of_cont hH.1 (u := fun g => κ g • (1 : Mx l n))
      (hκ.cont.fun_smul continuousOn_const)) (BoundedAnalyticFamilyAlgebra.mem_boundedAnalyticFamilyAlgebra_of_hasAnalyticEntries (a := N)
      ((AnS l n).add_mem (HasAnalyticEntries.const _) (HasAnalyticEntries.lin _)))
    convert this using 1
    funext q; simp
  have hV : (fun q : Ol l × G => b q.1 * expNilpotentModel κ (N q.1) q.2 * uinv (b q.1)) ∈ BoundedAnalyticFamilyAlgebra l n (loc k P) := by
    have := (BoundedAnalyticFamilyAlgebra l n _).mul_mem ((BoundedAnalyticFamilyAlgebra l n _).mul_mem gb ((BoundedAnalyticFamilyAlgebra l n _).mul_mem ((BoundedAnalyticFamilyAlgebra l n _).sum_mem
      (t := Finset.range (n + 2)) fun i _ => (BoundedAnalyticFamilyAlgebra l n _).smul_mem ((BoundedAnalyticFamilyAlgebra l n _).pow_mem gN i)
        (i.factorial : Ql l)⁻¹) (BoundedAnalyticFamilyAlgebra.of_cont hH.1 continuous_inversePowerDiagonal_cyclotomicChar.continuousOn)))
      ((BoundedAnalyticFamilyAlgebra l n _).sum_mem (t := Finset.range n) fun i _ => (BoundedAnalyticFamilyAlgebra l n _).pow_mem
        ((BoundedAnalyticFamilyAlgebra l n _).sub_mem (BoundedAnalyticFamilyAlgebra l n _).one_mem gb) i)
    convert this using 1
    funext q; simp [expNilpotentModel, ex, uinv]
  have tV : ∀ s, Tri (loc k P) fun g => b s * expNilpotentModel κ (N s) g * uinv (b s) := fun s g _ => by
    obtain ⟨i1, -, i3⟩ := mul_uinv_and_uinv_mul_and_bound (hb s)
    have x1 := ex_one ((hN s).J.smul (κ g))
    have x2 : J 0 (expNilpotentModel κ (N s) g) := x1.of_one.mul (J.diag _)
    refine ⟨((hb s).of_one.mul x2).mul i3, fun i => ?_⟩
    have := (hb s).of_one.mul_diag i3 i
    rw [i1, unip_diag (hb s), Matrix.one_apply_eq, one_mul] at this
    simp only
    rw [((hb s).of_one.mul x2).mul_diag i3, (hb s).of_one.mul_diag x2, ← this, unip_diag (hb s), expNilpotentModel,
      InversePowerDiagonal, Matrix.mul_diagonal, unip_diag x1]; simp
  obtain ⟨C, C0, hC⟩ := hV.1
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p (p := l))).mul_const C
  rw [zero_mul] at t
  obtain ⟨m, ⟨m1, m2⟩, m3⟩ := ((v₁.and v₂).and (t.eventually (eventually_lt_nhds one_pos))).exists
  have ny : ‖(((l : Ol l) ^ m : Ol l) : Ql l)‖ * C < 1 := by simpa using m3
  generalize (l : Ol l) ^ m = y at *
  obtain ⟨r, r1, r2, r3, r4⟩ := mkCurve hH.1 hρ p' hV
    (fun s x hx z hz => by
      simp only [isHom_mdl hκ (hN s) x hx z hz, mul_assoc]
      rw [← mul_assoc (uinv _), (mul_uinv_and_uinv_mul_and_bound (hb s)).2.1, one_mul])
    (fun s => by simp [mdl_one_eq_one hκ, (mul_uinv_and_uinv_mul_and_bound (hb s)).1]) tV (a := fun _ => y)
    ((AnalyticFunctionAlgebra l).algebraMap_mem _) (max_lt c1 ny) fun s g x i j => by
      have p0 : 0 ≤ ‖(y : Ql l)‖ * C := by positivity
      rcases lt_trichotomy j i with e | rfl | e
      · simp [sc, (tV s g x).1 i j e, Matrix.one_apply_ne e.ne', p0]
      · simp only [sc, Matrix.sub_apply, Matrix.of_apply, Nat.sub_self, pow_zero, one_mul,
          Matrix.one_apply_eq]
        exact le_max_of_le_left ((congrArg (fun z => ‖z - 1‖) ((tV s g x).2 j)).trans_le (hc' g x j))
      · simp only [sc, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne e.ne, sub_zero,
          norm_mul, norm_pow]
        exact le_max_of_le_right (mul_le_mul (pow_le_of_le_one (norm_nonneg _) (nle y)
          (Nat.sub_ne_zero_of_lt e)) (hC s g x i j) (norm_nonneg _) (norm_nonneg _))
  rcases (hc l n _ _ r hH r2 r3).2 f₁ f₂ hf₁ hf₂ (by rintro _ ⟨s, rfl⟩; exact e _ (r4 s)) with z | z
  · exact m1 (r 0) (fun g x => by simp [r1 0 g x, b, N, γ0, γ0']) (z _ ⟨0, rfl⟩)
  · exact m2 (r 1) (fun g x => by simp [r1 1 g x, b, N]) (z _ ⟨1, rfl⟩)

end LocalLiftingRing.B
end
