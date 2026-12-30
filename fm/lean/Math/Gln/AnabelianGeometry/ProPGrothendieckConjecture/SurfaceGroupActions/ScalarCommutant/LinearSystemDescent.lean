import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.PowerSeriesEvaluation

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix
open scoped Classical
theorem exists_linear_system_solution_subring {A B J : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Fintype J] (hi : Function.Injective (algebraMap A B))
    {s : B} (hs : s ≠ 0) (S : Matrix J J B) : ∃ (s' : A) (S' : Matrix J J A), s' ≠ 0 ∧ ∀ (a : A) (P Q : Matrix J J A) m k,
      s * algebraMap A B a = (S * P.map (algebraMap A B) - Q.map (algebraMap A B) * S) m k → s' * a = (S' * P - Q * S') m k := by
  have h0 : LocalizedModule.mkLinearMap (nonZeroDivisors A) B s ≠ 0 := by
    intro h
    obtain ⟨⟨u, hu⟩, e⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) _).1 h
    rw [Submonoid.mk_smul, Algebra.smul_def, mul_eq_zero] at e
    exact e.elim (fun e => nonZeroDivisors.ne_zero hu (hi (by rw [e, map_zero]))) hs
  obtain ⟨f, hf⟩ := not_forall.1 (_root_.mt (Module.forall_dual_apply_eq_zero_iff (FractionRing A) _).1 h0)
  let φ : B →ₗ[A] FractionRing A := (f.restrictScalars A).comp (LocalizedModule.mkLinearMap (nonZeroDivisors A) B)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors A) (fun i : Option (J × J) => φ (i.elim s fun x => S x.1 x.2))
  choose u hu using hb
  let ψ : B →ₗ[A] FractionRing A := b.1 • φ
  have e0 : ψ s = algebraMap A _ (u none) := (hu none).symm
  have e1 : ∀ i j, ψ (S i j) = algebraMap A _ (u (some (i, j))) := fun i j => (hu (some (i, j))).symm
  have m1 : ∀ x a, ψ (algebraMap A B a * x) = algebraMap A _ a * ψ x := fun x a => by rw [← Algebra.smul_def, map_smul, Algebra.smul_def]
  have m2 : ∀ x a, ψ (x * algebraMap A B a) = ψ x * algebraMap A _ a := fun x a => by rw [mul_comm, m1, mul_comm]
  refine ⟨u none, .of fun i j => u (some (i, j)), fun h => ?_, fun a P Q m k h => IsFractionRing.injective A (FractionRing A) ?_⟩
  · rw [h, map_zero] at e0
    have : algebraMap A (FractionRing A) b.1 * φ s = 0 := by rw [← Algebra.smul_def]; exact e0
    exact (mul_eq_zero.1 this).elim (fun e => nonZeroDivisors.ne_zero b.2 (IsFractionRing.injective A (FractionRing A) (by rw [e, map_zero]))) hf
  · have := congrArg ψ h
    simpa only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul, Matrix.map_apply, m1, m2, e0, e1, of_apply] using this
theorem exists_dvd_X_pow_of_ne_zero {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] (s : J → PS p Unit) (h : ∀ l, s l ≠ 0) : ∃ r : ℕ, ∀ l, s l ∣ MvPowerSeries.X () ^ r := by
  obtain ⟨r, e⟩ := IsDiscreteValuationRing.associated_pow_irreducible (R := PowerSeries ℂ_[p]) (x := ∏ l, s l) (Finset.prod_ne_zero_iff.2 fun l _ => h l) PowerSeries.X_irreducible
  exact ⟨r, fun l => (Finset.dvd_prod_of_mem s (Finset.mem_univ l)).trans e.dvd⟩
section
open MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.M (s3O s3_X mk_cl cf)
variable {p : ℕ} [Fact p.Prime] {Y : Fr p}
theorem smul_mem_integral_series_of_norm_le {c : ℂ_[p]} (h : ‖c‖ ≤ 1) {f} (m : f ∈ s3O p Unit) : c • f ∈ s3O p Unit := fun I => by
  rw [map_smul, norm_smul]; exact mul_le_one₀ h (norm_nonneg _) (m I)
theorem exists_corner_cocycle_geometricDecay (rp : FamiliesFromGenerators₂) {a b : Y.Q →* PS p Unit} {m c : Y.Q → PS p Unit} (ca : ∀ I, Continuous fun y => a y I) (cb : ∀ I, Continuous fun y => b y I)
    (cm : ∀ I, Continuous fun y => m y I) (cc : ∀ I, Continuous fun y => c y I) (na : ∀ i, a (Y.z i) ∈ s3O p Unit) (nb : ∀ i, b (Y.z i) ∈ s3O p Unit) (nm : ∀ i, m (Y.z i) ∈ s3O p Unit)
    (a0 : ∀ i, ‖constantCoeff (a (Y.z i)) - 1‖ < 1) (b0 : ∀ i, ‖constantCoeff (b (Y.z i)) - 1‖ < 1) (lm : ∀ x y, m (x * y) = a x * m y + m x * b y) (lc : ∀ x y, c (x * y) = c x + b x * c y) :
    (∀ I, (HasGeometricDecay fun y => b y I) ∧ HasGeometricDecay fun y => c y I) ∧ ∃ d : Y.Q → PS p Unit, (∀ I, HasGeometricDecay fun y => d y I) ∧ (∀ i, d (Y.z i) = 0) ∧ ∀ x y, d (x * y) = d x + a x * d y + m x * c y := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have p1 : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
  generalize (p : ℂ_[p]) = π at p0 p1
  have m1 : m 1 = 0 := by simpa using lm 1 1
  obtain ⟨ρ, r⟩ : ∃ ρ : Y.Q →* Matrix (Fin 3) (Fin 3) (PS p Unit), ∀ y, ρ y = !![a y, π • m y, 0; 0, b y, 0; 0, 0, 1] :=
    ⟨⟨⟨fun y => !![a y, π • m y, 0; 0, b y, 0; 0, 0, 1], by simp [m1, one_fin_three]⟩, fun x y => by simp [lm]⟩, fun _ => rfl⟩
  have cr : ∀ k l I, Continuous fun y => ρ y k l I := fun k l I => by
    simp only [r]
    fin_cases k <;> fin_cases l
    exacts [ca I, (cm I).const_smul π, continuous_const, continuous_const, cb I, continuous_const, continuous_const, continuous_const, continuous_const]
  have f : IsIntegralFamily₂ ρ := by
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := rp.1 p Y Unit (Fin 3) (ρ ∘ Y.z) fun i k l I => ⟨(show ρ (Y.z i) k l ∈ s3O p Unit by
      rw [r]
      fin_cases k <;> fin_cases l
      exacts [na i, smul_mem_integral_series_of_norm_le p1.le (nm i), zero_mem _, zero_mem _, nb i, zero_mem _, zero_mem _, zero_mem _, one_mem _]) I, show ‖constantCoeff ((ρ (Y.z i) - 1) k l)‖ < 1 by
      have : ‖π‖ * ‖constantCoeff (m (Y.z i))‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) p1 (nm i 0)
      rw [r]
      fin_cases k <;> fin_cases l <;> simp [a0, b0, this]⟩
    refine (show s = ρ from MonoidHom.ext (mem_closed_submonoid_of_generators₂ Y.pro Y.fr (s.eqLocusM ρ) ?_ (congrFun s2))) ▸ s1
    show IsClosed {y | s y = ρ y}
    simp only [← Matrix.ext_iff, Set.ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun l => mk_cl (fun I => (s1 k l I).1) (cr k l)
  obtain ⟨h1, -, h2, -, h3, -⟩ := rp.2 p Y Unit (Fin 3) ρ f
  obtain ⟨D, ⟨D1, D2⟩, -⟩ := h3 fun i => !![0, 0, 0; 0, 0, c (Y.z i); 0, 0, 0]
  have e1 : ∀ x y, D (x * y) 1 2 = D x 1 2 + b x * D y 1 2 := fun x y => by simp [D1.2, r, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_three]
  have e2 : ∀ y, D y 1 2 = c y := mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{x | D x 1 2 = c x}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, e1, lc, s, t]⟩, show _ = _ by rw [show c 1 = 0 by simpa using lc 1 1]; simpa using e1 1 1⟩
    (mk_cl (D1.1 1 2) cc) fun i => show D (Y.z i) 1 2 = _ by rw [show D (Y.z i) = _ from congrFun D2 i]; rfl
  refine ⟨fun I => ⟨?_, by simpa only [e2, HasGeometricDecay] using h2 D D1 1 2 I⟩, fun y => π⁻¹ • D y 0 2, fun I => (evS Y).smul_mem π⁻¹ (h2 D D1 0 2 I), fun i => ?_, fun x y => ?_⟩
  · obtain ⟨δ, d, w⟩ := h1 (1 / 2) (by norm_num) (by norm_num)
    exact ⟨_, δ, d, by have := w 1 1 I; simp only [r] at this; exact this⟩
  · simp [show D (Y.z i) = _ from congrFun D2 i]
  · simp [D1.2, r, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_three, e2, p0, add_assoc]
theorem exists_corner_cocycle_two_characters (rp : FamiliesFromGenerators₂) {M : OnePunctureFrame Y} {o : Fin M.C.g} (L : CharacterLine M o) (ε ζ : rootsOfUnity p ℂ_[p]) (l k : M.J o) : (∀ I, (HasGeometricDecay fun y => L.ch ζ y I) ∧ HasGeometricDecay fun y => L.c ζ k y I) ∧
    ∃ d : Y.Q → PS p Unit, (∀ I, HasGeometricDecay fun y => d y I) ∧ (∀ i, d (M.z i) = 0) ∧ ∀ x y, d (x * y) = d x + L.ch (ε * ζ) x * d y + L.c ε l x 0 • (L.ch ζ x * L.c ζ k y) := by
  have v : ∀ ζ i, L.ch ζ (Y.z (M.e i)) = _ := fun ζ i => (L.val ζ i).1
  have v' : ∀ ζ k i, L.c ζ k (Y.z (M.e i)) = _ := fun ζ k i => (L.val ζ i).2 k
  have nb : ∀ ζ i, L.ch ζ (Y.z i) ∈ s3O p Unit := fun ζ => M.e.surjective.forall.2 fun i => by
    rw [v]
    split_ifs
    exacts [smul_mem_integral_series_of_norm_le (by simpa using (IsUltrametricDist.norm_add_le_max (ζ.1 - 1 : ℂ_[p]) 1).trans (max_le (norm_rootOfUnity_sub_one_lt_one ζ).le norm_one.le)) (add_mem (one_mem _) (s3_X _)), one_mem _]
  have nc : ∀ i, ‖constantCoeff (L.c ε l (Y.z i))‖ ≤ 1 := M.e.surjective.forall.2 fun i => by rw [v']; split_ifs <;> simp
  have b0 : ∀ ζ i, ‖constantCoeff (L.ch ζ (Y.z i)) - 1‖ < 1 := fun ζ => M.e.surjective.forall.2 fun i => by
    rw [v]; split_ifs <;> simp [norm_rootOfUnity_sub_one_lt_one]
  have e : ∀ x, L.ch (ε * ζ) x = constantCoeff (L.ch ε x) • L.ch ζ x := mem_closed_submonoid_of_generators₂ Y.pro Y.fr ⟨⟨{x | L.ch (ε * ζ) x = constantCoeff (L.ch ε x) • L.ch ζ x}, fun {x y} s t => by
    rw [Set.mem_ofPred_eq, map_mul, map_mul, map_mul, map_mul, s, t, smul_mul_smul_comm]⟩, by simp⟩
    (mk_cl (fun I => (L.con _ I).1) fun I => (L.con ε 0).1.mul (L.con ζ I).1) (M.e.surjective.forall.2 fun i => show _ = _ by simp only [v]; split_ifs <;> simp [mul_smul])
  obtain ⟨h, d, d1, d2, d3⟩ := exists_corner_cocycle_geometricDecay rp (m := fun x => constantCoeff (L.c ε l x) • L.ch ζ x) (fun I => (L.con (ε * ζ) I).1) (fun I => (L.con ζ I).1) (fun I => ((L.con ε 0).2 l).mul (L.con ζ I).1)
    (fun I => (L.con ζ I).2 k) (nb _) (nb _) (fun i => smul_mem_integral_series_of_norm_le (nc i) (nb _ i)) (b0 _) (b0 _) (fun x y => by simp only [L.cocycleIdentity₂, e, map_add, map_mul, smul_eq_C_mul]; ring) (L.cocycleIdentity₂ ζ k)
  exact ⟨h, d, d1, fun i => d2 _, fun x y => by rw [d3, smul_mul_assoc]; rfl⟩
end
theorem corner_word_eq_splitting_commutator (hR : FamiliesFromGenerators₂) (hT : CentreChange) {p : ℕ} [Fact p.Prime] {X : Fr p} {M : OnePunctureFrame X} {o : Fin M.C.g} (L : CharacterLine M o) (ε : rootsOfUnity p ℂ_[p]) (h : ∀ l : M.J o, l.1 ≠ .inr o → ∃ ζ, L.CocycleExtensionSplits₂ ε ζ fun x => L.c ε l x 0) :
    (∀ ζ I, (HasGeometricDecay fun y => L.ch ζ y I) ∧ ∀ k, HasGeometricDecay fun y => L.c ζ k y I) ∧ ∃ d : M.J o → M.J o → X.Q → PS p Unit, (∀ l k, (∀ I, HasGeometricDecay fun y => d l k y I) ∧ (∀ i, d l k (M.z i) = 0) ∧
      ∀ x y, d l k (x * y) = d l k x + L.ch 1 x * d l k y + L.c ε l x 0 • (L.ch ε⁻¹ x * L.c ε⁻¹ k y)) ∧ ∃ (r : ℕ) (S : M.J o → Matrix (M.J o) (M.J o) (PS p Unit)), ∀ l : M.J o, l.1 ≠ .inr o → ∀ w ∈ L.W, ∀ m k : M.J o, k.1 ≠ .inr o →
      MvPowerSeries.X () ^ r * ((L.ch ε⁻¹ (M.z (.inl o)) - 1) * SurfaceGroupOuterActions.M.cf (ev w) (d l k) (M.z m) - L.c ε l (M.z m) 0 • SurfaceGroupOuterActions.M.cf (ev w) (L.c ε⁻¹ k) (M.z (.inl o))) = (S l * L.A ε⁻¹ w - L.A 1 w * S l) m k := by
  choose d hd using fun l ζ k => (exists_corner_cocycle_two_characters hR L ε ζ l k).2
  have hc := fun l ζ k => And.intro (fun I => let ⟨_, _, _, a⟩ := (hd l ζ k).1 I; a.1) (hd l ζ k).2
  refine ⟨fun ζ I => ⟨((exists_corner_cocycle_two_characters hR L ε ζ ⟨.inr o, by simp⟩ ⟨.inr o, by simp⟩).1 I).1, fun k => ((exists_corner_cocycle_two_characters hR L ε ζ k k).1 I).2⟩, fun l => d l ε⁻¹, fun l k => by simpa only [mul_inv_cancel] using hd l ε⁻¹ k, ?_⟩
  obtain ⟨A, τ, t⟩ := hT p X M o L
  replace t := t _ fun _ => Iff.rfl
  have K : ∀ l : M.J o, ∃ (s : PS p Unit) (S : Matrix (M.J o) (M.J o) (PS p Unit)), s ≠ 0 ∧ (l.1 ≠ .inr o → ∀ w ∈ L.W, ∀ m k : M.J o, k.1 ≠ .inr o →
      s * ((L.ch ε⁻¹ (M.z (.inl o)) - 1) * SurfaceGroupOuterActions.M.cf (ev w) (d l ε⁻¹ k) (M.z m) - L.c ε l (M.z m) 0 • SurfaceGroupOuterActions.M.cf (ev w) (L.c ε⁻¹ k) (M.z (.inl o))) = (S * L.A ε⁻¹ w - L.A 1 w * S) m k) := fun l => by
    by_cases hl : l.1 = .inr o
    · exact ⟨1, 0, one_ne_zero, fun a => (a hl).elim⟩
    obtain ⟨ζ, z⟩ := h l hl
    obtain ⟨s, S, s0, e⟩ := z _ (hc l ζ)
    obtain ⟨s', S', s1, e'⟩ := exists_linear_system_solution_subring (A := A) Subtype.val_injective s0 S
    let T : A →ₐ[ℂ_[p]] PS p Unit := A.val.comp (τ (ε⁻¹ * ζ⁻¹))
    refine ⟨T s', S'.map T, fun a => s1 ((τ (ε⁻¹ * ζ⁻¹)).injective (by rw [map_zero]; exact Subtype.ext a)), fun _ w hw m k hk => ?_⟩
    obtain ⟨a1, a2⟩ := (t (M.z (.inl o)) w).1 ζ
    obtain ⟨b1, b2⟩ := (t (M.z m) w).2.2 ε k l (fun η => d l η k) (fun η => hc l η k) ζ
    choose c1 c2 using fun y k η => (t y w).2.1 k η
    have g1 : ε⁻¹ * ζ⁻¹ * ζ = ε⁻¹ := by simp
    have g2 : ε⁻¹ * ζ⁻¹ * (ε * ζ) = 1 := by rw [← mul_inv, inv_mul_cancel]
    have a3 : T ⟨_, a1⟩ = L.ch ε⁻¹ _ := (a2 _).trans (by rw [g1])
    have b3 : T ⟨_, b1⟩ = SurfaceGroupOuterActions.M.cf (ev w) (d l ε⁻¹ k) _ := (b2 _).trans (by rw [g1])
    have c3 : ∀ y k, T ⟨_, c1 y k ζ⟩ = SurfaceGroupOuterActions.M.cf (ev w) (L.c ε⁻¹ k) y := fun y k => (c2 _ _ _ _).trans (by rw [g1])
    have c4 : ∀ y k, T ⟨_, c1 y k (ε * ζ)⟩ = SurfaceGroupOuterActions.M.cf (ev w) (L.c 1 k) y := fun y k => (c2 _ _ _ _).trans (by rw [g2])
    have := congrArg T (e' ((⟨_, a1⟩ - 1) * ⟨_, b1⟩ - L.c ε l (M.z m) 0 • ⟨_, c1 (M.z (.inl o)) k ζ⟩) (.of fun i j => ⟨_, c1 (M.z i) j ζ⟩) (.of fun i j => ⟨_, c1 (M.z i) j (ε * ζ)⟩) m k (e w hw m k hk))
    simpa only [Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, map_mul, map_smul, map_one, Matrix.map_apply, of_apply, a3, b3, c3, c4, CharacterLine.A] using this
  choose s S s0 e using K
  obtain ⟨r, u⟩ := exists_dvd_X_pow_of_ne_zero s s0
  choose u hu using u
  exact ⟨r, fun l => u l • S l, fun l hl w hw m k hk => by
    rw [hu l, mul_comm (s l), mul_assoc, e l hl w hw m k hk, smul_mul_assoc, mul_smul_comm, ← smul_sub, Matrix.smul_apply, smul_eq_mul]⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
