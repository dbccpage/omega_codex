import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.TwistedConjugation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Matrix Polynomial
theorem c2_map {R S : Type} [CommRing R] [CommRing S] {r : ℕ} (g : R →+* S) (a : Matrix (Fin r) (Fin r) R) (f : R[X]) :
    (aeval a f).map g = aeval (a.map g) (f.map g) :=
  map_aeval_eq_aeval_map (ψ := g.mapMatrix) (RingHom.ext fun c => by
    ext i j; by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e]) f a
theorem c2_sep {Λ F : Type} [CommRing Λ] [IsDomain Λ] [Field F] [Algebra Λ F] [IsFractionRing Λ F] {r : ℕ} (a : Matrix (Fin r) (Fin r) Λ) (f : F[X])
    (s : f.Separable) (h : aeval (a.map (algebraMap Λ F)) f = 0) : ∃ d : Λ, d ≠ 0 ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (γ : Λ →+* R), γ d ≠ 0 →
      ∀ (x : Fin r → R) (t : R[X]), x ᵥ* (aeval (a.map γ) t * aeval (a.map γ) t) = 0 → x ᵥ* aeval (a.map γ) t = 0 := by
  classical
  obtain ⟨u, v, e⟩ := s
  have inj := IsFractionRing.injective Λ F
  have cl : ∀ g : F[X], ∃ b : Λ, b ≠ 0 ∧ ∃ g' : Λ[X], g'.map (algebraMap Λ F) = C (algebraMap Λ F b) * g := fun g => by
    obtain ⟨b, m, hb⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors Λ) g
    exact ⟨b, nonZeroDivisors.ne_zero m, _, hb.trans (by rw [← smul_eq_C_mul, algebraMap_smul])⟩
  obtain ⟨b, b0, f', hf⟩ := cl f
  obtain ⟨c, c0, u', hu⟩ := cl u
  obtain ⟨d, d0, v', hv⟩ := cl v
  have e' : C d * u' * f' + C c * v' * derivative f' = C (b * c * d) := map_injective _ inj (by
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, ← derivative_map, hf, hu, hv, derivative_mul, derivative_C, map_mul]
    linear_combination C (algebraMap Λ F b) * C (algebraMap Λ F c) * C (algebraMap Λ F d) * e)
  have h' : aeval a f' = 0 := Matrix.map_injective inj (by
    simp only [c2_map, hf, map_mul, h, mul_zero]; simp)
  refine ⟨_, mul_ne_zero (mul_ne_zero b0 c0) d0, fun R _ _ γ n x t k => ?_⟩
  let L := FractionRing R
  let i := algebraMap R L
  have ij : Function.Injective i := IsFractionRing.injective R L
  have n' : i (γ (b * c * d)) ≠ 0 := (map_ne_zero_iff _ ij).2 n
  let g := (f'.map γ).map i
  have sg : g.Separable := ⟨C (i (γ (b * c * d)))⁻¹ * ((C d * u').map γ).map i, C (i (γ (b * c * d)))⁻¹ * ((C c * v').map γ).map i, by
    rw [derivative_map, derivative_map, mul_assoc (C _), mul_assoc (C _⁻¹), ← mul_add, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, ← Polynomial.map_add, e', map_C, map_C, ← C_mul, inv_mul_cancel₀ n', C_1]⟩
  have hg : aeval ((a.map γ).map i) g = 0 := by rw [← c2_map, ← c2_map, h']; simp
  obtain ⟨q, hq⟩ := (sg.squarefree.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left g (t.map i ^ 2))).isRadical 2 _ (EuclideanDomain.gcd_dvd_right _ _)
  rw [EuclideanDomain.gcd_eq_gcd_ab] at hq
  have w := congrArg (aeval ((a.map γ).map i)) hq
  rw [map_mul, map_add, map_mul, hg, zero_mul, zero_add, map_mul, sq, map_mul, ← c2_map, ← Matrix.map_mul, mul_assoc] at w
  have z : ∀ M : Matrix (Fin r) (Fin r) R, (i ∘ x) ᵥ* M.map i = i ∘ (x ᵥ* M) := fun M => funext fun j => (RingHom.map_vecMul i M x j).symm
  refine ij.comp_left ?_
  dsimp only
  rw [← z, w, ← vecMul_vecMul, z, k]
  simp
theorem c2_red (ir : IR) {C : Type} [Field C] [CharZero C] {r : ℕ} {K : DichotomyData C r} (ok : K.Ok) (A : Subalgebra K.F (Matrix (Fin r) (Fin r) K.F))
    (sa : K.IsEventuallyStableMatrixSpace A.toSubmodule) (h : ∀ a ∈ A, ∀ b ∈ A, Commute a b) : IsReduced A := by
  let _ : CommRing A := { (inferInstance : Ring A) with mul_comm := fun a b => Subtype.ext (h _ a.2 _ b.2) }
  let M : Submodule K.F (Fin r → K.F) := ⨅ a : nilradical A, LinearMap.ker a.1.1.mulVecLin
  have m : ∀ v, v ∈ M ↔ ∀ a ∈ A, IsNilpotent a → a *ᵥ v = 0 := fun v => (Submodule.mem_iInf _).trans
    ⟨fun o a u ⟨n, k⟩ => o ⟨⟨a, u⟩, n, Subtype.ext k⟩, fun o ⟨a, n, k⟩ => o a a.2 ⟨n, congrArg Subtype.val k⟩⟩
  have sv : K.IsEventuallyStableSubspace M := sa.mono fun e o v u => (m _).2 fun a w n => by
    obtain ⟨a, w', rfl⟩ := exists_twistedConj_eq_of_mapsTo _ _ A o a w
    have := (m v).1 u a w' (by simpa using n.map (diC (K.σ e) (K.m e)).symm)
    rw [twistedConj_apply, mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec, show a.map (K.σ e) *ᵥ (K.σ e ∘ v) = 0 from
      funext fun j => (RingHom.map_mulVec (K.σ e).toRingHom a v j).symm.trans (by simp [this]), mulVec_zero]
  have top : M = ⊤ := (ir C r K ok M sv).elim (fun z => ?_) id
  · exact ⟨fun a ⟨n, k⟩ => Subtype.ext (ext_iff_mulVec.2 fun v => ((m v).1 (top ▸ trivial) a a.2 ⟨n, congrArg Subtype.val k⟩).trans (zero_mulVec v).symm)⟩
  have := isNoetherian_of_tower K.F (S := A) (M := A) inferInstance
  obtain ⟨n, k⟩ := IsNoetherianRing.isNilpotent_nilradical A
  have : ∀ n, ∀ v : Fin r → K.F, (∀ a ∈ nilradical A ^ n, a.1 *ᵥ v = 0) → v = 0 := fun n => by
    induction n with
    | zero => exact fun v o => by simpa using o 1 (by simp)
    | succ n ih =>
      refine fun v o => z.le ((Submodule.mem_iInf _).2 fun b => ih _ fun a u => ?_)
      exact (mulVec_mulVec ..).trans (o (a * b.1) (pow_succ (nilradical A) n ▸ Ideal.mul_mem_mul u b.2))
  exact top_unique fun v _ => this n v (fun a u => by rw [k] at u; rw [show a = 0 from u]; simp) ▸ M.zero_mem
open PowerSeries in
theorem c2_leaf {C : Type} [Field C] {r : ℕ} {K : DichotomyData C r} {A : Subalgebra K.F (Matrix (Fin r) (Fin r) K.F)}
    (sa : K.IsEventuallyStableMatrixSpace A.toSubmodule) (h : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {ζ γ P z} (L : K.IsLineWithRows ζ γ P z) {a : Matrix (Fin r) (Fin r) K.Λ} (m : a.map (algebraMap _ K.F) ∈ A)
    (tr : a.trace = 0) (s : ∀ (x : Fin r → C⟦X⟧) (t : C⟦X⟧[X]), x ᵥ* (aeval (a.map γ) t * aeval (a.map γ) t) = 0 → x ᵥ* aeval (a.map γ) t = 0)
    {j : Fin r} (n : ∀ i, K.y ζ (z i) j ≠ 0) : ∃ β : Fin r → C, ∑ i, β i = 0 ∧ ∀ i, K.y ζ (z i) ᵥ* a.map (K.ev ζ) = β i • K.y ζ (z i) := by
  set b := P * a.map γ * P.adjugate with hb
  have bP : ∀ a : Matrix (Fin r) (Fin r) C⟦X⟧, P * a * P.adjugate * P = P.det • (P * a) := fun a => by rw [mul_assoc, adjugate_mul, mul_smul_comm, mul_one]
  have cm : ∀ w ∈ Submodule.span C⟦X⟧ {b | ∃ a : Matrix _ _ K.Λ, a.map (algebraMap _ K.F) ∈ A.toSubmodule ∧ b = P * a.map γ * P.adjugate}, Commute w b := fun w u => by
    induction u using Submodule.span_induction with
    | mem _ u =>
      obtain ⟨w, u, rfl⟩ := u
      have e : w * a = a * w := Matrix.map_injective (IsFractionRing.injective _ K.F) (by simpa only [Matrix.map_mul] using (h _ u _ m).eq)
      have e' : w.map γ * a.map γ = a.map γ * w.map γ := by rw [← Matrix.map_mul, e, Matrix.map_mul]
      change _ * (_ * _ * _) = _ * (_ * _ * _)
      rw [← mul_assoc, ← mul_assoc, bP, ← mul_assoc, ← mul_assoc, bP, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_assoc P, e', ← mul_assoc P]
    | zero => simp
    | add _ _ _ _ a b => exact a.add_left b
    | smul _ _ _ a => exact a.smul_left _
  have row : ∀ i, ∃ β : C⟦X⟧, b i i = P.det * β ∧ P i ᵥ* a.map γ = β • P i := fun i => by
    have sq : ((b - b i i • 1) * (b - b i i • 1) : Matrix (Fin r) (Fin r) C⟦X⟧) i = 0 := _root_.funext fun l => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun k _ => by
      by_cases e : i = k
      · simp [e]
      by_cases o : b i k = 0
      · simp [e, o]
      obtain ⟨c, c0, hc⟩ := L.sa _ sa _ rfl b ⟨a, m, rfl⟩ i k e
      have := congrFun (congrFun (cm _ hc).eq i) l
      refine mul_eq_zero_of_right _ (mul_left_cancel₀ (mul_ne_zero c0 o) ?_)
      by_cases f : k = l
      · subst f
        simp only [single_mul_apply_same, mul_single_apply_same] at this
        simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul]
        linear_combination this
      · rw [single_mul_apply_same, mul_single_apply_of_ne _ _ _ _ _ (Ne.symm f)] at this
        simpa [f] using this
    let t : C⟦X⟧[X] := .C P.det * .X - .C (b i i)
    have ht : aeval (a.map γ) t = P.det • a.map γ - b i i • 1 := by simp [t, Algebra.smul_def]
    have e : (b - b i i • 1) * P = P * aeval (a.map γ) t := by
      rw [ht, sub_mul, bP, mul_sub]; simp
    have e1 := s (P i) t (by
      rw [show P i ᵥ* _ = (P * (aeval (a.map γ) t * aeval (a.map γ) t)) i from rfl, ← mul_assoc, ← e, mul_assoc, ← e, ← mul_assoc]
      exact (congrArg (· ᵥ* P) sq).trans (zero_vecMul _))
    rw [ht, vecMul_sub, vecMul_smul, vecMul_smul, vecMul_one, sub_eq_zero] at e1
    have u : IsUnit (P i j) := isUnit_iff_constantCoeff.2 (Ne.isUnit (by simpa [← L.at0.2] using n i))
    obtain ⟨β, hβ⟩ : P.det ∣ b i i := u.dvd_mul_right.1 ⟨_, (congrFun e1 j).symm⟩
    exact ⟨β, hβ, smul_right_injective _ L.det (by simp only [e1, hβ, mul_smul])⟩
  choose β h1 h2 using row
  have t : ∑ i, β i = 0 := mul_left_cancel₀ L.det (by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => h1 i, show ∑ i, b i i = b.trace from rfl, hb, trace_mul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul,
      trace_smul, show (a.map γ).trace = γ a.trace by simp [trace], tr]; simp)
  refine ⟨fun i => constantCoeff (β i), by rw [← map_sum, t, map_zero], fun i => _root_.funext fun k => ?_⟩
  simpa [vecMul, dotProduct, ← L.at0.1, ← L.at0.2] using congrArg PowerSeries.constantCoeff (congrFun (h2 i) k)
theorem c2_key (ir : IR) (c0 : C0) {C : Type} [Field C] [CharZero C] {r : ℕ} {K : DichotomyData C r} (ok : K.Ok) {A : Subalgebra K.F (Matrix (Fin r) (Fin r) K.F)}
    (sa : K.IsEventuallyStableMatrixSpace A.toSubmodule) (h : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {a : Matrix (Fin r) (Fin r) K.Λ} (m : a.map (algebraMap _ K.F) ∈ A) (tr : a.trace = 0) : a = 0 := by
  have := c2_red ir ok A sa h
  have inj := IsFractionRing.injective K.Λ K.F
  have : CharZero K.Λ := charZero_of_injective_ringHom (algebraMap C K.Λ).injective
  have : CharZero K.F := charZero_of_injective_ringHom inj
  · have i : IsIntegral K.F (⟨_, m⟩ : A) := .of_finite _ _
    obtain ⟨d, d0, s⟩ := c2_sep a (minpoly K.F (⟨_, m⟩ : A)) (PerfectField.separable_iff_squarefree.2 ((minpoly.isRadical _ _).squarefree (minpoly.ne_zero i)))
      ((aeval_algHom_apply A.val ⟨_, m⟩ _).trans (by simp))
    obtain ⟨δ, δ0, le⟩ := ok.le
    ext i k
    refine (mul_eq_zero.1 (congrFun (ok.van ((δ * d) • fun i => a i k) fun ζ z => ?_) i)).resolve_left (mul_ne_zero δ0 d0)
    rw [show K.ev ζ ∘ ((δ * d) • fun i => a i k) = (K.ev ζ δ * K.ev ζ d) • fun i => K.ev ζ (a i k) from _root_.funext fun i => by simp, dotProduct_smul, smul_eq_mul, mul_eq_zero,
      mul_eq_zero, or_iff_not_imp_left, not_or]
    rintro ⟨n1, n2⟩
    obtain ⟨y0, le⟩ := le ζ n1
    obtain ⟨w, y0⟩ := Function.ne_iff.1 y0
    obtain ⟨j, y0⟩ := Function.ne_iff.1 y0
    have ev : ∀ᶠ z in K.𝓩, K.y ζ z j ≠ 0 := not_frequently.1 fun o => y0 (by simpa using ok.zz ζ (.X j) (by simpa using o) w)
    have lf : ∀ S ∈ K.𝓩, ∃ (z : Fin r → K.Z) (β : Fin r → C), ∑ i, β i = 0 ∧ ∀ i, z i ∈ S ∧ K.y ζ (z i) j ≠ 0 ∧ K.y ζ (z i) ᵥ* a.map (K.ev ζ) = β i • K.y ζ (z i) := fun S o => by
      obtain ⟨γ, P, z, L, hz⟩ := le _ (inter_mem o ev)
      have s' := s (PowerSeries C) (γ : K.Λ →+* PowerSeries C) fun e => n2 (by rw [← L.at0.1, show γ d = 0 from e, map_zero])
      have n : ∀ i, K.y ζ (z i) j ≠ 0 := fun i => (hz i).2
      obtain ⟨β, b1, b2⟩ := c2_leaf sa h L m tr s' n
      exact ⟨z, β, b1, fun i => ⟨(hz i).1, n i, b2 i⟩⟩
    obtain ⟨c, hc⟩ := c0 C r K ok ζ (a.map (K.ev ζ)) fun o => let ⟨_, _, _, u⟩ := lf _ o; (u j).1 ⟨_, (u j).2.2⟩
    obtain ⟨x, β, b1, b2⟩ := lf _ univ_mem
    rw [Finset.sum_congr rfl fun i _ => show β i = c from mul_right_cancel₀ (b2 i).2.1 (congrFun ((b2 i).2.2.symm.trans (hc _)) j)] at b1
    have : c = 0 := by simpa [j.pos.ne'] using b1
    exact (congrFun (hc z) k).trans (by simp [this])
theorem c2_of (ir : IR) (c0 : C0) : C2 := by
  intro C _ _ r K ok A sa h
  have inj := IsFractionRing.injective K.Λ K.F
  have : CharZero K.Λ := charZero_of_injective_ringHom (algebraMap C K.Λ).injective
  have : CharZero K.F := charZero_of_injective_ringHom inj
  refine bot_unique fun a m => ?_
  let a' := a - algebraMap _ _ (a.trace / r)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors K.Λ) fun x : Fin r × Fin r => a' x.1 x.2
  choose v hv using hb
  have e : (Matrix.of fun i j => v (i, j)).map (algebraMap _ K.F) = algebraMap _ K.F b.1 • a' := Matrix.ext fun i j => (hv (i, j)).trans (Algebra.smul_def _ _)
  have t : a'.trace = 0 := by
    rcases r with _ | r
    · simp
    · simp only [a', trace_sub, Algebra.algebraMap_eq_smul_one, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.2 r.succ_ne_zero), sub_self]
  have z := c2_key ir c0 ok sa h (a := Matrix.of fun i j => v (i, j)) (by rw [e]; exact A.smul_mem (A.sub_mem m (A.algebraMap_mem _)) _) (inj (by
    rw [map_zero, AddMonoidHom.map_trace, e, trace_smul, t, smul_zero]))
  rw [z, Matrix.map_zero _ (map_zero _), eq_comm, smul_eq_zero] at e
  exact ⟨_, (sub_eq_zero.1 (e.resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2))).symm⟩
end ProPGrothendieck.HyperbolicCurves
