import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.ExtendRepresentation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.GeometricSubgroup
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.SystemDescentIntertwiner
open HE DegreeCharacterDensity ArtinSchreierMonodromy SystemDescentConjugation GeometricEquivalenceCharacter
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
theorem pow_mem_roots_charpoly_pow {E : Type} [Field E] {d : ℕ} {M : Matrix (Fin d) (Fin d) E} {a : E} (h : a ∈ M.charpoly.roots) (k : ℕ) : a ^ k ∈ (M ^ k).charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, ← Matrix.mem_spectrum_iff_isRoot_charpoly] at h ⊢
  exact spectrum.pow_mem_pow M k h
theorem ent {F E : Type} [Field F] [Field E] [Algebra F E] {d : ℕ} {L : IntermediateField F E} {A B : Matrix (Fin d) (Fin d) E} (a : ∀ i j, A i j ∈ L) (b : ∀ i j, B i j ∈ L) (k : ℕ) :
    ∀ i j, (A * B ^ k) i j ∈ L := by
  induction k with
  | zero => simpa using a
  | succ k ih => intro i j; rw [pow_succ, ← mul_assoc, Matrix.mul_apply]; exact sum_mem fun _ _ => mul_mem (ih _ _) (b _ _)
theorem ct (R : Sys C l S) : Continuous fun g => (R.ρ g).val := continuous_matrix R.cont
theorem continuous_conjNormal_galois (σ : GK K) (c : ℕ) : Continuous fun x : ConstantExtensionFixingSubgroup C c => MulAut.conjNormal σ x :=
  continuous_induced_rng.2 (show Continuous fun x : ConstantExtensionFixingSubgroup C c => σ * x.1 * σ⁻¹ by fun_prop)
variable [Fact C.p.Prime] (h : IsAdmissibleCurveCoordinates C ka S)
include h
theorem inter (R : Sys C l S) (hR : R.Simple) {Φ : GK K} {b k : ℕ} (hΦ : HasDegreeOnConstants C Φ b) (e : R.c = b * k) (st : ∀ w, chi h R (MulAut.conjNormal Φ w) = chi h R w) :
    ∃ P : GL (Fin R.d) (PadicAlgCl l), (∀ x y : ConstantExtensionFixingSubgroup C R.c, y.1 = Φ * x * Φ⁻¹ → R.ρ y = P * R.ρ x * P⁻¹) ∧ ∀ (i : ℕ) (x : ConstantExtensionFixingSubgroup C R.c), x.1 = Φ ^ i → R.ρ x = P ^ i := by
  obtain ⟨hd, hs⟩ := (simple_iff h R).1 hR
  have hc := R.hc
  have hb : 0 < b := Nat.pos_of_mul_pos_right (lt_of_lt_of_eq hc e)
  have hk : 0 < k := Nat.pos_of_mul_pos_left (lt_of_lt_of_eq hc e)
  obtain ⟨Q, hQ⟩ := sn (pi h R) ((pi h R).comp (MulAut.conjNormal Φ).toMonoidHom) hs
    ((congrArg _ ((MulAut.conjNormal Φ).surjective.range_comp fun w => (pi h R w).val)).trans hs) st
  have q1 : ∀ x y : ConstantExtensionFixingSubgroup C R.c, x.1 ∈ N C → y.1 = Φ * x * Φ⁻¹ → R.ρ y = Q * R.ρ x * Q⁻¹ := fun x ⟨y, m⟩ a e => by subst e; exact hQ ⟨x, a⟩
  let φ : ConstantExtensionFixingSubgroup C R.c := ⟨Φ ^ k, (mem_constantExtensionGroup_iff_dvd h hc (hΦ.pow k)).2 e.dvd⟩
  obtain ⟨a, ha⟩ := schur_exists_scalar_pow_mul hd (pi h R) hs (Q ^ k) (R.ρ φ) (fun w => by
    refine (cj _ _ (N_le h hc) Φ R.ρ Q q1 k ⟨w, N_le h hc w.2⟩ (φ * ⟨w, N_le h hc w.2⟩ * φ⁻¹) w.2 (by simp only [φ, Subgroup.coe_mul, Subgroup.coe_inv])).symm.trans ?_
    rw [map_mul, map_mul, map_inv]; rfl) hk
  rw [map_pow, ← (Z_comm a Q).mul_pow] at ha
  have q2 : ∀ x y : ConstantExtensionFixingSubgroup C R.c, x.1 ∈ N C → y.1 = Φ * x * Φ⁻¹ → R.ρ y = (Z a * Q) * R.ρ x * (Z a * Q)⁻¹ := fun x y m e => by
    rw [q1 x y m e, mul_assoc (Z a), (Z_comm a _).eq, (Z_comm a _).eq]; group
  generalize Z a * Q = P at ha q2
  refine ⟨P, fun x y e' => ?_, fun i x e' => ?_⟩
  · rw [(Subtype.ext e' : y = MulAut.conjNormal Φ x)]
    refine Units.ext (congrFun (Continuous.ext_on (dense h hc) ((ct R).comp (continuous_conjNormal_galois Φ _)) (g := fun x => P.val * (R.ρ x).val * P⁻¹.val) (by have := ct R; fun_prop) ?_) x)
    rintro g ⟨j, z, s, -, -, -, u⟩
    have m : (g * (φ ^ j)⁻¹).1 ∈ N C := (hasDegreeOnConstants_of_frobenius h u).geo (g' := (Φ ^ k) ^ j) (by rw [e]; exact (hΦ.pow k).pow j)
    have v : MulAut.conjNormal Φ g = MulAut.conjNormal Φ (g * (φ ^ j)⁻¹) * φ ^ j := Subtype.ext (by
      show Φ * g * Φ⁻¹ = Φ * (g * ((Φ ^ k) ^ j)⁻¹) * Φ⁻¹ * (Φ ^ k) ^ j
      group)
    show (R.ρ (MulAut.conjNormal Φ g)).val = (P * R.ρ g * P⁻¹).val
    rw [v, map_mul R.ρ, q2 _ (MulAut.conjNormal Φ (g * (φ ^ j)⁻¹)) m rfl, map_mul R.ρ, map_inv R.ρ, map_pow R.ρ, ha]; congr 1; group
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left hb (e.symm.dvd.trans ((mem_constantExtensionGroup_iff_dvd h hc (hΦ.pow i)).1 (by rw [← e']; exact x.2)))
    rw [pow_mul, ← ha, ← map_pow]; congr 1; exact Subtype.ext (e'.trans (pow_mul _ _ _))
theorem down (hl : l ≠ C.p) (R : Sys C l S) (hR : R.Simple) {Φ : GK K} {b k : ℕ} (hΦ : HasDegreeOnConstants C Φ b) (e : R.c = b * k) (st : ∀ w, chi h R (MulAut.conjNormal Φ w) = chi h R w) :
    ∃ T : Sys C l S, T.c = b ∧ T.Simple ∧ (R.Pure → T.Pure) ∧ chi h R = chi h T ∧ ∀ n, 1 ≤ n → R.c ∣ n → ∀ z ∈ RationalChartPoints C S n, T.ev n z = R.ev n z := by
  obtain ⟨i1, i2, hf⟩ := chr h
  have hc := R.hc
  have hb : 0 < b := Nat.pos_of_mul_pos_right (e ▸ hc)
  obtain ⟨P, p1, p2⟩ := inter h R hR hΦ e st
  have p3 := dec h hb hc hΦ
  obtain ⟨τ, hτ⟩ := ext _ _ Φ R.ρ P p1 p2 p3
  have t0 : ∀ (g : ConstantExtensionFixingSubgroup C b) (x : ConstantExtensionFixingSubgroup C R.c), g.1 = x → τ g = R.ρ x := fun g x a => by simpa using hτ g x 0 (by simpa using a)
  have t1 : Continuous fun g => (τ g).val := by
    have a : ContinuousAt (fun g => (τ g).val) 1 := by
      refine ContinuousOn.continuousAt (s := Subtype.val ⁻¹' (ConstantExtensionFixingSubgroup C R.c : Set (GK K))) ?_ (((gc_open h hc).preimage continuous_subtype_val).mem_nhds (by simp))
      rw [continuousOn_iff_continuous_domRestrict]
      refine ((ct R).comp (f := fun g : ↥(Subtype.val ⁻¹' (ConstantExtensionFixingSubgroup C R.c : Set (GK K)) : Set (ConstantExtensionFixingSubgroup C b)) => (⟨g.1.1, g.2⟩ : ConstantExtensionFixingSubgroup C R.c)) (by fun_prop)).congr fun g => ?_
      exact congrArg Units.val (t0 _ _ rfl).symm
    refine continuous_iff_continuousAt.2 fun g => ?_
    have : ContinuousAt (fun y => (τ (y * g⁻¹)).val * (τ g).val) g := (a.comp_of_eq (f := fun y => y * g⁻¹) (by fun_prop) (by simp)).mul continuousAt_const
    simpa using this
  let T : Sys C l S := ⟨b, R.d, hb, τ, fun i j => t1.matrix_elem i j, by
    obtain ⟨E, _, hE⟩ := R.fin
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[l]) (S := Set.range fun u : _ × _ => P.val u.1 u.2) fun x _ => Algebra.IsIntegral.isIntegral x
    refine ⟨IntermediateField.adjoin _ (Set.range fun u : _ × _ => P.val u.1 u.2) ⊔ E, inferInstance, fun g => ?_⟩
    obtain ⟨x, i, a⟩ := p3 g
    rw [hτ g x i a, Units.val_mul, Units.val_pow_eq_pow_val]
    exact ent (fun i j => le_sup_right (b := E) (hE _ i j)) (fun i j => le_sup_left (b := E) (IntermediateField.subset_adjoin _ _ (Set.mem_range_self (i, j)))) i,
    fun s hs hb' g hg => (t0 g ⟨g, bar_gc h hc (inert_bar h hl hs hg)⟩ rfl).trans (R.unr s hs hb' _ hg)⟩
  have t2 : pi h T = pi h R := MonoidHom.ext fun w => t0 _ _ rfl
  refine ⟨T, rfl, (simple_iff h T).2 (by rw [t2]; exact (simple_iff h R).1 hR), fun hp io n z hz a ha => ?_, funext fun w => by rw [chi, chi, t2], fun n hn hd z hz => ?_⟩
  · rw [Sys.ev] at ha
    split_ifs at ha with u
    · obtain ⟨s, hs, hg⟩ := u.choose_spec
      have g2 := fr_pow hg hc
      rw [mul_assoc] at g2
      have z2 : z ∈ RationalChartPoints C S (n * R.c) := ⟨hz.1, fun i => fx_of_dvd (Dvd.intro _ rfl) (hz.2 i)⟩
      have := hp io _ z z2 (a ^ R.c) (by
        rw [ev_eq h R z2 hs ⟨_, (mem_constantExtensionGroup_iff_dvd h hc (hasDegreeOnConstants_of_frobenius h g2)).2 (Dvd.intro_left _ rfl)⟩ g2, ← t0 (u.choose⁻¹ ^ R.c) _ (by simp), map_pow, Units.val_pow_eq_pow_val]
        exact pow_mem_roots_charpoly_pow ha _)
      rw [map_pow, norm_pow] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).1 this
    · simp at ha
  · obtain ⟨s, g, hs, hg⟩ := ex_g h hc hn hd hz
    rw [ev_eq h R hz hs g hg, ev_eq h T hz hs ⟨g, gc_le (Dvd.intro _ e.symm) g.2⟩ hg]
    exact congrArg (fun x : GL _ _ => x.val.charpoly.roots) (t0 _ _ rfl)
end PadicSections.G.FunctionFieldLanglands.SystemDescentIntertwiner
