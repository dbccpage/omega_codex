import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.Main
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.Merging₂
open HE DegreeCharacterDensity ArtinSchreierMonodromy SystemDescentConjugation GeometricEquivalenceCharacter SystemDescentIntertwiner SystemDescent
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime] [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem two (R R' : Sys C l S) (hR : R.Simple) (hR' : R'.Simple) (e : R.GeoEq R') :
    ∃ κ : PadicAlgCl l, ∀ n, 1 ≤ n → R.c ∣ n → R'.c ∣ n → ∀ z ∈ RationalChartPoints C S n, R.ev n z = (R'.ev n z).map (κ ^ n * ·) := by
  rw [geoEq_iff_character_eq h] at e
  have hd : R.d = R'.d := by simpa [chi] using congrFun e 1
  rw [simple_iff h] at hR hR'
  have ev := fun n z hz s hs g hg => ev_eq h R (n := n) (z := z) hz (s := s) hs g hg
  generalize R.ev = v at ev
  obtain ⟨c, d, hc, ρ, r1, r2, r3⟩ := R
  dsimp only at hd ev ⊢
  subst hd
  obtain ⟨P, hP⟩ := sn _ _ hR'.2 hR.2 (congrFun e)
  obtain ⟨F, hF⟩ := exF h
  have hL : 0 < c.lcm R'.c := Nat.lcm_pos hc R'.hc
  let r := ρ.comp (Subgroup.inclusion (gc_le (Nat.dvd_lcm_left c R'.c)))
  let r' := R'.ρ.comp (Subgroup.inclusion (gc_le (Nat.dvd_lcm_right c R'.c)))
  have q : ∀ x, x.1 ∈ N C → r x = P * r' x * P⁻¹ := fun x m => hP ⟨x, m⟩
  let φ : ConstantExtensionFixingSubgroup C (c.lcm R'.c) := ⟨F ^ c.lcm R'.c, (mem_constantExtensionGroup_iff_dvd h hL (hF.pow _)).2 (by simp)⟩
  obtain ⟨a, ha⟩ := schur_exists_scalar_pow_mul hR'.1 (pi h R') hR'.2 (r' φ⁻¹) (P⁻¹ * r φ⁻¹ * P) (fun w => by
    have q1 := q (φ⁻¹ * ⟨w, N_le h hL w.2⟩ * φ⁻¹⁻¹) (by rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]; exact nN.conj_mem _ w.2 _)
    rw [map_mul r, map_mul r, map_mul r', map_mul r', map_inv r φ⁻¹, map_inv r' φ⁻¹, q ⟨w, N_le h hL w.2⟩ w.2] at q1
    show _ * r' ⟨w, N_le h hL w.2⟩ * _ = _ * r' ⟨w, N_le h hL w.2⟩ * _
    calc _ = P⁻¹ * (P * (r' φ⁻¹ * r' ⟨w, N_le h hL w.2⟩ * (r' φ⁻¹)⁻¹) * P⁻¹) * P := by group
      _ = _ := by rw [← q1]; group) hL
  refine ⟨a, fun n hn d1 d2 z hz => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.lcm_dvd d1 d2
  obtain ⟨s, g, hs, hg⟩ := ex_g h hL hn (Dvd.intro _ rfl) hz
  rw [ev _ z hz s hs ⟨g, gc_le (Nat.dvd_lcm_left _ _) g.2⟩ hg, ev_eq h R' hz hs ⟨g, gc_le (Nat.dvd_lcm_right _ _) g.2⟩ hg, ← roots_smul _ (by simp)]
  have m : (φ ^ j * g⁻¹).1 ∈ N C := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]; exact HasDegreeOnConstants.geo (g := (F ^ c.lcm R'.c) ^ j) (by simpa using (hF.pow (c.lcm R'.c)).pow j) (hasDegreeOnConstants_of_frobenius h hg)
  have u : r g⁻¹ = P * (Z (a ^ (c.lcm R'.c * j)) * r' g⁻¹) * P⁻¹ := by
    rw [show g⁻¹ = φ⁻¹ ^ j * (φ ^ j * g⁻¹) by group, map_mul r, map_mul r', q _ m, map_pow r, map_pow r', pow_mul, map_pow Z _ j, ← mul_assoc (_ ^ j) (_ ^ j),
      ← (Z_comm _ _).mul_pow, ← ha, show P⁻¹ * r φ⁻¹ * P = P⁻¹ * r φ⁻¹ * P⁻¹⁻¹ by simp, conj_pow]
    simp only [mul_assoc, inv_inv, mul_inv_cancel_left]
  show (r g⁻¹).val.charpoly.roots = (_ • (r' g⁻¹).val).charpoly.roots
  rw [u, Units.val_mul, Units.val_mul P, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Z_mul, Units.val_pow_eq_pow_val]
theorem one (hl : l ≠ C.p) (M : ℕ) (R : Fin M → Sys C l S) (hR : ∀ i, (R i).Simple ∧ (R i).Pure) : ∃ (N' : ℕ) (T : Fin N' → Sys C l S) (o : Fin M → Fin N') (κ : Fin M → PadicAlgCl l), IsSimplePureDistinctList T ∧
    ∀ i, (T (o i)).c ∣ (R i).c ∧ (R i).GeoEq (T (o i)) ∧ ∀ n, 1 ≤ n → (R i).c ∣ n → ∀ z ∈ RationalChartPoints C S n, (R i).ev n z = ((T (o i)).ev n z).map (κ i ^ n * ·) := by
  obtain ⟨F, hF⟩ := exF h
  have ex : ∀ x : Set.range fun i => chi h (R i), ∃ T : Sys C l S, (∀ b, F ^ b ∈ FunctionStabilizerSubgroup x.1 → T.c ∣ b) ∧ T.Simple ∧ T.Pure ∧ x.1 = chi h T := by
    rintro ⟨_, i, rfl⟩
    obtain ⟨T, a, b, c, d, -⟩ := core h hl (R i) (hR i).1 hF
    exact ⟨T, a, b, c (hR i).2, d⟩
  choose T a b c d using ex
  obtain ⟨N', ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range fun i => chi h (R i))
  have g : ∀ i, (R i).GeoEq (T ⟨_, i, rfl⟩) := fun i => (geoEq_iff_character_eq h _ _).2 (d ⟨_, i, rfl⟩)
  choose κ hκ using fun i => two h _ _ (hR i).1 (b _) (g i)
  refine ⟨N', fun i => T (e.symm i), fun i => e ⟨_, i, rfl⟩, κ, ⟨fun i => ⟨b _, c _⟩, fun i j u => e.symm.injective (Subtype.ext ?_)⟩, fun i => ?_⟩
  · rw [d, d]; exact (geoEq_iff_character_eq h _ _).1 u
  · simp only [Equiv.symm_apply_apply]
    have := a ⟨_, i, rfl⟩ _ (st_c h (R i) hF)
    exact ⟨this, g i, fun n hn u => hκ i n hn u (this.trans u)⟩
end PadicSections.G.FunctionFieldLanglands.Merging₂
