import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Evaluation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.ArtinSchreierForm
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Symbols.TransformationLaw
noncomputable section
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}
variable {t : AddChar (PInvertedNaturals p) (Fl p)} {ev : D.holIn (CoefficientIntegersInCp E) →+* TensorAinf p}

variable (E) in
theorem form_bound (y : TensorAinf p) : ∃ B, ∀ Φ, ∀ x ∈ Lat E, ‖form Φ (y * x)‖ ≤ B := by
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y a b =>
    obtain ⟨⟨A, a⟩, B, b⟩ := And.intro a b
    exact ⟨A + B, fun Φ x h => by rw [add_mul, map_add]; exact norm_add_le_of_le (a Φ x h) (b Φ x h)⟩
  | tmul c a =>
    refine ⟨‖c‖, fun Φ x => lat_ind (P := fun x => ‖form Φ (c ⊗ₜ a * x)‖ ≤ ‖c‖) (fun _ _ a b => ?_) fun d hd b => ?_⟩
    · rw [mul_add, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    rw [Algebra.TensorProduct.tmul_mul_tmul, form, LinearMap.liftBaseChange_tmul, smul_eq_mul]
    rw [mul_assoc, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) ((OE E).mul_mem hd ((OE E).algebraMap_mem _)).2

theorem exists_continuousLinearMap_pairing {μ : Pole p (Fin 1) → ℂ_[p]} {B} (h : ∀ a, ‖μ a‖ ≤ B) :
    ∃ Λ : M p (Fin 1) →L[ℂ_[p]] ℂ_[p], (∀ a, Λ (.single a) = μ a) ∧ ∀ α, M.pair μ α = Λ α := by
  obtain ⟨Λ, h1, -⟩ := M.exists_clm μ h
  exact ⟨Λ, h1, fun α => HasSum.tsum_eq (by simpa [h1, mul_comm] using Λ.hasSum (M.hasSum_single α))⟩

def kc (g : Γ p) (d : Ainf p) : TensorAinf p →ₗ[Qp p] ℂ_[p] := Algebra.linearMap _ _ ∘ₗ kap g d

theorem kc_eq_algebraMap_kap (d y) : kc g d y = algebraMap _ ℂ_[p] (kap g d y) := rfl

variable (E g) in
theorem exists_norm_kc_le (y : TensorAinf p) : ∃ B, ∀ d, ∀ x ∈ Lat E, ‖kc g d (y * x)‖ ≤ B :=
  (form_bound E y).imp fun _ h _ x m => (norm_algebraMap' _ _).trans_le (h _ x m)

theorem zero_of_div {x : ℂ_[p]} (B : ℝ) (h : ∀ n : ℕ, ∃ y : ℂ_[p], ‖y‖ ≤ B ∧ x = p ^ n • y) : x = 0 := by
  refine norm_le_zero_iff.1 (zero_mul B ▸ ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (PadicHodge.norm_p_lt (p := p))).mul_const B) fun n => ?_)
  obtain ⟨y, l, rfl⟩ := h n
  rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow]; gcongr

theorem exists_res {A B : Type} [Ring A] [NonAssocSemiring B] {R S : Subring A} {P : A → B → Prop} (le : R ≤ S) :
    (∃ m : S →+* B, ∀ f : S, P f.1 (m f)) → ∃ m : R →+* B, ∀ f : R, P f.1 (m f) := fun ⟨m, h⟩ => ⟨m.comp (Subring.inclusion le), fun f => h ⟨f, le f.2⟩⟩

theorem pair_alg {A B : Type} [CommRing A] [CommRing B] (ev : A →+* B) {b c P T : A} {y u d x : B} {n : ℕ} (h : b * p ^ n + c * P = T) (k : ev T = x)
    (e : y * ev P = u * d) (r : A) : x * (y * ev r) = d * (u * ev (r * c)) + p ^ n • (y * ev (r * b)) := by
  subst h k; simp; linear_combination ev r * ev c * e

theorem pair_alg' {F : Type} [Field F] {a a' b b' c x : F} {n : ℕ} (p0 : (p : F) ^ n ≠ 0) (h : a = b + p ^ n • c) (h1 : a = a') (h2 : b = b') :
    x - a' = p ^ n • ((x - b') / p ^ n - c) := by
  subst h1 h2 h; simp; field_simp; ring

set_option maxHeartbeats 300000 in
theorem IsEv.pair (h : IsEv t ev) (t0 : ∀ b, t b ≠ 0) {u y : TensorAinf p} (fix : ∀ f, kap g 1 (u * ev f) = 0) {P : D.holIn (CoefficientIntegersInCp E)} (hP : D.IsSys fun _ => P.1)
    {d : Ainf p} (hd : d.coeff 0 ≠ 0) (e : y * ev P = u * ofA d) (r : D.holIn (CoefficientIntegersInCp E)) :
    M.pair (fun a => kc g (tm (t (a.e 0))) u) (D.mul r (D.inv fun _ => P.1)) = kc g d (y * ev r) := by
  obtain ⟨B, hB⟩ := exists_norm_kc_le E g u
  obtain ⟨B', hB'⟩ := exists_norm_kc_le E g y
  obtain ⟨Λ, Λ1, Λ2⟩ := exists_continuousLinearMap_pairing fun a => mul_one u ▸ hB (tm (t (a.e 0))) 1 (one_mem _)
  obtain ⟨m, hm⟩ : ∃ m : D.holIn (CoefficientIntegersInCp E) →+* M p (Fin 1) →L[ℂ_[p]] M p (Fin 1), ∀ f α, m f α = D.mul f α :=
    exists_res (P := fun f (L : M p (Fin 1) →L[ℂ_[p]] M p (Fin 1)) => ∀ α, L α = D.mul f α) (fun f h => Ser.coe_int (R := CoefficientIntegersInCp E) ⟨f, h⟩) D.exists_mulHom
  have can (b d y) : kc g (tm (t b) * d) (ofA (tm (t b)) * y) = kc g d y := by rw [kc_eq_algebraMap_kap, kc_eq_algebraMap_kap, kap_cancel (by simpa using t0 b)]
  have pn {R : Type} [CommRing R] (n : ℕ) (f : R) : p ^ n * f = p ^ n • f := by simp
  have n1 (a : Pole p (Fin 1)) : ‖M.single a‖ ≤ 1 := M.norm_le_iff.2 fun b => by rw [M.single_apply]; split_ifs <;> simp
  have step (a : Pole p (Fin 1)) (f) : Λ (m f (.single a)) = kc g (tm (t (a.e 0))) (u * ev f) := by
    obtain ⟨δ, hδ⟩ : ∃ δ : D.holIn (CoefficientIntegersInCp E) →+ ℂ_[p], ∀ f, δ f = Λ (m f (.single a)) - kc g (tm (t (a.e 0))) (u * ev f) :=
      ⟨.mk' (fun f => Λ (m f (.single a)) - kc g (tm (t (a.e 0))) (u * ev f)) (by simp [mul_add, add_sub_add_comm]), fun _ => rfl⟩
    have high (b f) : δ (f * D.var _ 0 (b + a.e 0)) = 0 := by
      rw [Symb.var_add, ← mul_assoc]; generalize f * D.var _ 0 b = f
      have := can (a.e 0) 1 (u * ev f)
      rw [mul_one, mul_comm, mul_assoc] at this
      rw [hδ, m.map_mul, ev.map_mul, ContinuousLinearMap.mul_apply, (hm (D.var _ 0 _) _).trans (Symb.mul_pows a 0), h.T, this, kc_eq_algebraMap_kap, fix]; simp
    have mon (c b) : δ (Leg.con D c * D.var _ 0 b) = 0 := by
      obtain l | l := le_or_gt (a.e 0) b
      · obtain ⟨b, rfl⟩ := Ser.exponent_exists_add_of_le l
        rw [add_comm, high]
      obtain ⟨b', e⟩ := Ser.exponent_exists_add_of_le l.le
      have pos : 0 < b' := by simpa [e] using l
      have : m (D.var _ 0 b) (.single a) = .single ⟨fun _ => b', fun _ => pos⟩ := by
        have k : (Matrix.of fun _ _ x => D.T x 0 b).mulVec (D.pows fun _ => b') = D.pows a.e := by
          ext i x; simp [Matrix.mulVec, dotProduct, Disc.pows, Fin.fin_one_eq_zero i, e, AddChar.map_add_eq_mul]
        rw [← D.inv_pows ⟨fun _ => b', _⟩, Disc.inv_eq_mul_det (A := .of fun _ _ x => D.T x 0 b) (Symb.pows_mem _) (fun _ _ => Disc.T_mem 0 b)
          (by rw [k]; exact D.isSys_pows a), k, D.inv_pows, Matrix.det_unique]
        exact hm _ _
      rw [hδ, m.map_mul, ev.map_mul, ContinuousLinearMap.mul_apply, this, (hm (Leg.con D c) _).trans (Disc.mul_const (c.1 : ℂ_[p]) _), map_smul, Λ1, h.T, h.con,
        ← mul_assoc, mul_comm _ (ofA _), show tm (t (a.e 0)) = tm (t b) * tm (t b') by simp [e, AddChar.map_add_eq_mul, tm], can, mul_comm u,
        ← Algebra.smul_def, map_smul, Algebra.smul_def c.1]
      exact sub_self _
    rw [← sub_eq_zero, ← hδ]
    refine zero_of_div (‖Λ‖ + B) fun n => ?_
    obtain ⟨l, b, hl⟩ := Symb.exists_nat (a.e 0)
    obtain ⟨f', e⟩ := dense_ind (P := fun f => ∃ f', δ f = p ^ n • δ f') n l (fun _ _ ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by simp only [map_add, h, k, smul_add]⟩)
      (fun c b => ⟨0, by simp [mon]⟩) (fun f => ⟨f, by rw [pn, map_nsmul]⟩) (fun f => ⟨0, by rw [← Symb.var_nsmul, hl, mul_comm, high]; simp⟩) f
    refine ⟨_, ?_, e⟩
    rw [hδ, hm]
    exact norm_sub_le_of_le (Λ.unit_le_opNorm _ ((Symb.norm_mul_int (Ser.coe_int _) _).trans (n1 a))) (hB _ _ (h.mem _))
  rw [Λ2, ← sub_eq_zero]
  refine zero_of_div (‖Λ‖ + B') fun n => ?_
  obtain ⟨l, hl⟩ : D.var _ 0 1 ∈ (Ideal.span {(p : D.holIn (CoefficientIntegersInCp E)) ^ n, P}).radical :=
    Ideal.radical_le_radical_iff.2 (Ideal.span_le.2 (Set.insert_subset ⟨n, Ideal.subset_span (.inl rfl)⟩
      (Set.range_subset_iff.2 fun _ => Ideal.le_radical (Ideal.subset_span (.inr rfl))))) ((Disc.isSys_iff fun _ => P).1 hP (Ideal.subset_span (.inr ⟨0, rfl⟩)))
  obtain ⟨a, b, c, eq⟩ : ∃ (a : Pole p (Fin 1)) (b c : D.holIn (CoefficientIntegersInCp E)), b * (p : D.holIn (CoefficientIntegersInCp E)) ^ n + c * P = D.var (CoefficientIntegersInCp E) 0 (a.e 0) :=
    ⟨⟨fun _ => (l + 1) • 1, fun _ => nsmul_pos zero_lt_one l.succ_ne_zero⟩,
      Ideal.mem_span_pair.1 (by rw [Symb.var_nsmul, pow_succ]; exact Ideal.mul_mem_right _ _ hl)⟩
  have near := Symb.norm_mul_sub (Ser.coe_int r) (hP.norm_inv_sub (ε := ‖(p : ℂ_[p]) ^ n‖) (a := a) (A := .of fun _ _ => c.1)
    ⟨norm_nonneg _, fun _ _ => Ser.coe_int c, fun i x => by
      have : b.1 x * p ^ n + c.1 x * P.1 x = D.T x 0 (a.e 0) := congr(($eq).1 x)
      simpa [Matrix.mulVec, dotProduct, Disc.pows, Fin.fin_one_eq_zero i, ← this] using Symb.mul_le (y := p ^ n) (Symb.le_one (Ser.coe_int b) x) le_rfl⟩)
  rw [Matrix.det_unique, Matrix.of_apply, ← Symb.mul_mul (Ser.coe_int r) (Ser.coe_int c), ← Subring.coe_mul, ← hm (r * c)] at near
  have near := Λ.le_opNorm_of_le near
  have p0 := pow_ne_zero n (PadicHodge.p_ne_zero (p := p))
  rw [Λ.map_sub, step, ← div_le_iff₀ (norm_pos_iff.2 p0), ← norm_div] at near
  refine ⟨_, norm_sub_le_of_le near (hB' (d * tm (t (a.e 0))) _ (h.mem (r * b))), ?_⟩
  have key := congrArg (kc g (d * tm (t (a.e 0)))) (pair_alg ev eq (h.T _) e r)
  rw [LinearMap.map_add, map_nsmul] at key
  have k1 := can (a.e 0) d (y * ev r)
  rw [mul_comm _ d] at k1
  have k2 : kc g (d * tm (t (a.e 0))) (ofA d * (u * ev (r * c))) = kc g (tm (t (a.e 0))) (u * ev (r * c)) := by simp only [kc_eq_algebraMap_kap, kap_cancel hd]
  exact pair_alg' p0 key k1 k2

end ArtinSoluble.C.Rec.Leg
