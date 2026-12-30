import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.DegreeOnePlace
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.Fibre
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.ClearingDenominators
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.ConstantsAndDenominators

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
theorem hat_le {q n g : ℕ} [Fact q.Prime] {κ A Λ : Type} [Fintype κ] [CommRing A] [CommRing Λ] {Y : Amb q n g κ} {X : Dat A n g κ} {H ρ π} {e : Λ ≃+* Y.X.L}
    (h : Y.Hat X H ρ π e) (G : X.Gen) (x) : ‖π x‖ ≤ 1 := by
  haveI := one h.ok
  have : ⊤ ≤ (ub Y.A).comap π := by
    rw [← G.2, (G.1 _).2, (G.1 _).1]
    refine Subring.closure_le.2 (Set.union_subset (Subring.closure_le.2 (Set.union_subset (fun x hx => ?_) ?_)) ?_)
    · exact show ‖π x‖ ≤ 1 from h.map.1 ⟨x, hx⟩ ▸ norm_base_le_one h.ok _
    · rintro _ ⟨i, -, j, rfl⟩; exact show ‖π _‖ ≤ 1 from h.map.2.1 i j ▸ nu h.ok i j
    · rintro _ ⟨i, -, j, rfl⟩; exact show ‖π _‖ ≤ 1 from h.map.2.2.1 i j ▸ (satG h.ok i).2.1 _ (pG h.ok (Set.mem_singleton i) j)
  exact this (Subring.mem_top x)
theorem map_symplectic_form_expressions {R R' : Type} [CommRing R] [CommRing R'] {g q : ℕ} (f : R →+* R') (T : Mx g R) :
    (Tᵀ * StandardAlternatingMatrix₂ R g * T).map f = (T.map f)ᵀ * StandardAlternatingMatrix₂ R' g * T.map f ∧ (q • StandardAlternatingMatrix₂ R g).map f = q • StandardAlternatingMatrix₂ R' g := by
  have : (StandardAlternatingMatrix₂ R g).map f = StandardAlternatingMatrix₂ R' g := by
    rw [← symplecticForm_map_intCast (S := R), ← symplecticForm_map_intCast (S := R')]; ext i j; simp
  exact ⟨by rw [Matrix.map_mul, Matrix.map_mul, this, Matrix.transpose_map], by rw [← this]; exact map_nsmul f.mapMatrix q _⟩
theorem symplectic_similitude_map_transfer {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g q : ℕ} (f : R →+* R') (hf : Function.Injective f) (f' : R →+* R'') {T : Mx g R}
    (h : (T.map f)ᵀ * StandardAlternatingMatrix₂ R' g * T.map f = q • StandardAlternatingMatrix₂ R' g) : (T.map f')ᵀ * StandardAlternatingMatrix₂ R'' g * T.map f' = q • StandardAlternatingMatrix₂ R'' g := by
  rw [← (map_symplectic_form_expressions (q := q) f T).1, ← (map_symplectic_form_expressions f T).2] at h
  rw [← (map_symplectic_form_expressions (q := q) f' T).1, Matrix.map_injective hf h, (map_symplectic_form_expressions f' T).2]

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ}
theorem val_eq {q} [Fact q.Prime] (j : ℂ →+* ℂ_[q]) (z x F) : Φ.val j z x F = ev (fun i => x i - j (Φ.y z i)) (MvPowerSeries.map j (Φ.ser z F)) :=
  tsum_congr fun d => by rw [MvPowerSeries.coeff_map]; rfl

theorem fibre (hDer : DerRow) (hSm : SiegelFamiliesDef5) (hTf : TfRow) (hEnd : EndRow) (hHat : HatRow) (hLift : LiftRow) (hEx : ExRow) (hMul : MulRow)
    (hS : Std Φ Z c) (h : Φ.Fam l) {z} (al : Alg Φ z) {K : IntermediateField ℚ ℂ} [fd : FiniteDimensional ℚ K] (hK : Φ.fld z ≤ K)
    (hF : ∀ (φ : Mx g ℤ) a, Φ.P z * φ.map (↑) = a * Φ.P z → Tup Φ z a K ∧ ∀ s t, dRm Φ z φ s t ∈ K) {M} (hM : M ≠ 0) :
    ∃ (O : Set ℂ) (A : _) (X : _) (C : ℕ), Model Φ {z} O Fin.elim0 A X ∧ (IntegersAwayFrom₂ K₀ M : Set ℂ) ⊆ O ∧ ∀ (q : ℕ) [Fact q.Prime] (j : ℂ →+* ℂ_[q]), C ≤ q →
      (∀ c ∈ K, j c ∈ Set.range (algebraMap ℚ_[q] ℂ_[q])) → Φ.Good j z → ∃ (ρ : X.L →+* ℤ_[q]) (Y : Amb q 0 g Φ.ι) (π : _) (e : _) (E : _) (T : Mx g ℤ_[q]),
        Y.Hat X 1 ρ π e ∧ (∀ x w, zc' q (ρ x) = j (fn X x w)) ∧ Amb.Fr E ∧ Amb.Has E (T.map fun x => (e x).1) ∧
        (T.map (zc' q))ᵀ * StandardAlternatingMatrix₂ _ g * T.map (zc' q) = q • StandardAlternatingMatrix₂ _ g ∧ ∀ ψ, Hom Φ z z ψ → Commute ((dRm Φ z ψ).map j) (T.map (zc' q)) := by
  have k0 : K₀ ≤ K := le_sup_left.trans hK
  obtain ⟨M₁, m1, s1⟩ := (hSm _ _ _ Φ Z c l hS h K k0 fd).2 z al.1 hK
  obtain ⟨M₂, m2, s2⟩ := (hTf _ _ _ Φ Z c l hS h K k0 fd).2 z al.1 hK
  have m0 := mul_ne_zero hM (mul_ne_zero m1 m2)
  obtain ⟨⟨A, X, m⟩, R⟩ := (hDer _ _ _ Φ Z c l hS h (IntegersAwayFrom₂ K (M * (M₁ * M₂)))).2.2 z al.1
  obtain ⟨s, fs, g1, g2⟩ := gens Φ z
  haveI := fs.fintype
  choose a ha using fun ψ : s => (g1 ψ ψ.2).1
  choose C hC using fun ψ : s => hEnd _ _ _ Φ Z c l hS h z K _ A X ψ (a ψ) al fd hK m0 m (g1 ψ ψ.2).2 (ha ψ) (hF _ _ (ha ψ)).1 (hF _ _ (ha ψ)).2
  refine ⟨_, A, X, ∑ ψ, C ψ + M * (M₁ * M₂) + 3, m, LevelRing.K.localisedIntegers_mono k0 m0 (dvd_mul_right _ _), fun q _ j hq hj gd => ?_⟩
  have nd : ¬q ∣ M * (M₁ * M₂) := fun e => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero m0) e; omega
  obtain ⟨x₀, hx⟩ := tot_onto hS h al.1
  let w₀ : Tot Φ {z} := ⟨(z, x₀), rfl, hx⟩
  let κ := (Pi.evalRingHom _ w₀).comp (fn X)
  have ct : ∀ x w, fn X x w = κ x := fun x w => L_ind m ((Pi.evalRingHom (fun _ => ℂ) w).eqLocus (Pi.evalRingHom _ w₀)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun i => congrArg (Φ.y · i) w.2.1) (congrArg Φ.a w.2.1) (congrArg (fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹) w.2.1) x
  have κK := val_mem m (fun c => mem_field_of_mem_localizedIntegers₂) w₀ hK
  obtain ⟨ρ, hρ⟩ := lift_hom _ padicIntToComplex_injective (j.comp κ) fun x => exists_padicIntToComplex_eq (hj _ (κK x)) (val_le m h (fun c => padic_norm_le_one_of_mem_localizedIntegers j nd) w₀ al.1 gd x)
  have fl := flat_padicInt_of_between_integers_and_field K j κ (fun a b e => fn_inj (funext fun w => by rw [ct, ct, e])) κK
    (fun x k => (ex_c m (LevelRing.K.localisedIntegers_mono le_rfl m0 (one_dvd _) k)).imp fun r e => congrFun e w₀) ρ hρ
  have ad := fun (P) (H : AllD P) => H q 0 g Φ.ι A ℤ_[q] X 1 ρ (by omega) m.gen (R A X m) (s1 _ m0 ((dvd_mul_right _ _).mul_left _) A X m)
    (s2 _ m0 ((dvd_mul_left _ _).mul_left _) A X m q Fact.out nd) (one_mem _) (by simp) fl
    (PadicInt.maximalIdeal_eq_span_p (p := q) ▸ inferInstance) inferInstance
  obtain ⟨Y, π, e, H, -⟩ := ad _ hHat Fin.elim0 (fun ν => ν.elim0) fun ν => ν.elim0
  obtain ⟨E, fe, -⟩ := ad _ hLift Y π e (RingHom.id _) H fun x => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]; simp
  obtain ⟨T', w, nr⟩ := hEx q 0 0 g _ Y Y H.ok H.ok E fe
  obtain ⟨T, rfl⟩ : ∃ T : Mx g ℤ_[q], (T.map fun x => (e x).1) = T' := ⟨of fun s t => e.symm ⟨_, nr.1.1 s t⟩, by ext; simp⟩
  have hs : Amb.Has E _ := ⟨fe.1, w, nr.1⟩
  have v : ∀ x w, zc' q (ρ x) = j (fn X x w) := fun x w => (hρ x).trans (congrArg j (ct x w).symm)
  exact ⟨ρ, Y, π, e, E, T, H, v, fe, hs, symplectic_similitude_map_transfer (Y.X.L.subtype.comp e.toRingHom) (Subtype.val_injective.comp e.injective) _
    (hMul q 0 0 g _ Y Y H.ok H.ok E _ fe hs), g2 j _ fun ψ k => hC ⟨ψ, k⟩ q j ρ Y π e E T
      (by have := Finset.single_le_sum (f := C) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨ψ, k⟩); omega) v H fe hs⟩

theorem point (hM : MovRow) (hU : UniRow) (hN : NatRow) (hH : HorRow) (hS : Std Φ Z c) (h : Φ.Fam l) {q} [Fact q.Prime] {j : ℂ →+* ℂ_[q]} {z} (hz : z ∈ Φ.T)
    (gd : Φ.Good j z) {O O' : Set ℂ} (hO : O ⊆ O') (nO : ∀ c ∈ O, ‖j c‖ ≤ 1) {A X} (m : Model Φ Φ.T O id A X) (R : X.Rules) {A' X'} (m' : Model Φ {z} O' Fin.elim0 A' X')
    {Y : Amb q n g Φ.ι} {Λ : Type} [CommRing Λ] {ρ : X.L →+* Λ} {π e} (H : Y.Hat X 1 ρ π e) (et : IsBuiltBySimpleRoots (yL H.ok.rules.1))
    (h2 : ∀ N : ℕ, (∀ x, ∃ x', (q : Λ) ^ N ∣ x - ρ x') ∧ ∀ x, (q : Λ) ^ N ∣ ρ x ↔ x ∈ PlaceLevelIdeal X j N)
    {F} (fr : Amb.Fr F) (hy : ∀ i ν, F i (Y.X.y ν) = Y.X.y ν ^ q) {T : Mx g Y.X.L} (hT : Amb.Has F (T.map Subtype.val))
    {ρ' : X'.L →+* ℤ_[q]} {Y' : Amb q 0 g Φ.ι} {π' e' E} {T₀ : Mx g ℤ_[q]} (H' : Y'.Hat X' 1 ρ' π' e') (hρ : ∀ x w, zc' q (ρ' x) = j (fn X' x w))
    (fe : Amb.Fr E) (hE : Amb.Has E (T₀.map fun x => (e' x).1)) {x} (hx : Φ.Near j z x) : ∃ ε : Y.X.L →+* ℂ_[q], (∀ a, ‖ε a‖ ≤ 1) ∧
      (∀ a (F : Fn n), (fn X a = fun w => F w.1.1) → ε (e (ρ a)) = Φ.val j z x F) ∧ (∀ a c, (fn X a = fun _ => c) → ε (e (ρ a)) = j c) ∧
      (∀ ν, ε (yL H.ok.rules.1 ν) = x ν) ∧ T.map ε * Jm Φ j z x = Jm Φ j z (x ^ q) * T₀.map (zc' q) := by
  haveI := one H'.ok
  obtain ⟨t, t1, t2, t3, t4, t5, t6⟩ := taylor hS h m R nO hz gd
  obtain ⟨r, r1, r2, r3, r4⟩ := restr hz hO m m'
  obtain ⟨x₀, hx₀⟩ := tot_onto hS h hz
  let w₀ : Tot Φ {z} := ⟨(z, x₀), rfl, hx₀⟩
  obtain ⟨v₀, hv⟩ := lift_hom _ (algebraMap ℚ_[q] ℂ_[q]).injective ((j.comp (Pi.evalRingHom _ (inc hz w₀))).comp (fn X)) fun x =>
    (r4 x).elim fun x' k => ⟨ρ' x', (hρ x' w₀).trans (congrArg j (k.2 w₀))⟩
  have nv : ∀ x, ‖v₀ x‖ = ‖j (fn X x (inc hz w₀))‖ := fun x => by rw [← norm_algebraMap' ℂ_[q], hv]; rfl
  obtain ⟨τ, τ1, τ2⟩ := ext_ring ρ q (fun N => (h2 N).1) qi0 qi1 t fun N x k =>
    norm_le_of_mem_levelIdeal t t1 (fun x c k => by rw [t4 x c k, norm_algebraMap']) (((h2 N).2 x).1 k)
  obtain ⟨v, v1, v2⟩ := ext_ring ρ q (fun N => (h2 N).1) qi0 qi1 v₀ fun N x k =>
    norm_le_of_mem_levelIdeal v₀ (fun x => (nv x).trans_le (val_le m h nO _ hz gd x)) (fun x c k => by rw [nv, k]) (((h2 N).2 x).1 k)
  have ea := padicInt_ringHom_ext_of_norm_le_one₃ (Y'.X.L.subtype.comp e'.toRingHom) ((algebraMap ℚ_[q] Y'.A).comp PadicInt.Coe.ringHom) (fun x => norm_base_le_one H'.ok _)
    fun x => (norm_algebraMap' Y'.A (x : ℚ_[q])).trans_le x.2
  obtain ⟨φ, p1, p2, p3⟩ := H.univ 0 Y' (π'.comp r) ((algebraMap ℚ_[q] Y'.A).comp v) (fun x => hat_le H' m'.gen _)
    (fun x => (norm_algebraMap' Y'.A _).trans_le (v2 x)) (fun x => by
      obtain ⟨x', a, b⟩ := r4 x
      rw [RingHom.comp_apply, a, H'.map.1, RingHom.comp_apply, v1]
      exact (ea _).trans (congrArg _ ((algebraMap ℚ_[q] ℂ_[q]).injective (((hρ x' w₀).trans (congrArg j (b w₀))).trans (hv x).symm)))) ⟨1, by simp⟩
  replace p2 : ∀ x, φ (π x) = π' (r x) := DFunLike.congr_fun p2
  let τ' := τ.comp e.symm.toRingHom
  let v' := v.comp e.symm.toRingHom
  have τe : ∀ a, τ' (e (ρ a)) = t a := fun a => (congrArg τ (e.symm_apply_apply _)).trans (τ1 a)
  have sp : Sp φ v' := ⟨p1, fun a b => by simp only [← H.map.2.1, ← H'.map.2.1, ← H.map.2.2.2.1, ← H'.map.2.2.2.1, p2, r1, r3, implies_true, and_self],
    fun a b => by simp only [← H.map.2.2.1, ← H'.map.2.2.1, ← H.map.2.2.2.1, ← H'.map.2.2.2.1, p2, r2, r3, implies_true, and_self],
    fun a => (congrArg (fun b : Y.X.L => φ b) (e.apply_symm_apply a).symm).trans (p3 _)⟩
  have z0 : ‖(0 : Fin n → ℂ_[q])‖ < 1 := by simp
  have t0 : ∀ a, MvPowerSeries.coeff 0 (τ' a).1 = algebraMap _ _ (v' a) := fun a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    refine (ev_zero _).symm.trans (hat_ind H (U := {a | pt τ' z0 a = algebraMap _ _ (v' a)}) (isClosed_eq
      (hom_cont H.ok nq.le _ fun a => (norm_boundedSeriesEval_le z0 _).trans (τ2 _)) ((continuous_algebraMap _ _).comp (hom_cont H.ok Padic.norm_p.le v' fun a => v2 _)))
      fun N => ((h2 N).1 a).elim fun a' k => ⟨ρ a', (ev_zero _).trans ?_, k⟩)
    rw [τe, t3 a' (inc hz w₀) rfl, show v' (e (ρ a')) = v₀ a' from (congrArg v (e.symm_apply_apply _)).trans (v1 a'), hv]; rfl
  obtain ⟨C, sl⟩ := gd.2.2.2
  have hw : ‖fun i => x i - j (Φ.y z i)‖ < 1 := (pi_norm_lt_iff one_pos).2 hx
  have ty : ∀ ν, τ' (yL H.ok.rules.1 ν) = algebraMap _ _ (j (Φ.y z ν)) + BoundedSeriesVariable ν := fun ν => by rw [← hat_y H R, τe, t5]
  have key := pnt hM hU hN H.ok H'.ok et sp fr hy fe hH hT (T₀ := T₀.map (↑)) (by convert hE using 1; ext a b; exact (ea _).symm) τ' (fun a => τ2 _) ty t0
    (of fun a b => ⟨TaylorSeriesMatrix Φ j z a b, 1, C, fun d => by rw [one_mul]; exact sl d a b⟩) (taylorMatrix_map_constantCoeff h j hz) (fun ν a b => (t6 ν a b).trans (by
      rw [Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
      exact Finset.sum_congr rfl fun s _ => by rw [← τe, hat_c H R]; rfl)) hw
  refine ⟨pt τ' hw, fun a => (norm_boundedSeriesEval_le hw _).trans (τ2 _), fun a F k => by rw [pt_apply, τe, evB_apply, t2 a F k, val_eq],
    fun a c k => by rw [pt_apply, τe, t4 a c k, AlgHom.commutes]; rfl, fun ν => by rw [pt_apply, ty, map_add, AlgHom.commutes, evB_X]; simp, ?_⟩
  have e2 : S.fr q (fun ν => j (Φ.y z ν)) (fun i => x i - j (Φ.y z i)) = fun i => (x ^ q) i - j (Φ.y z i) := funext fun i => by simp [S.fr]
  rw [e2] at key
  have e3 : ∀ x, Jm Φ j z x = (TaylorSeriesMatrix Φ j z).map (ev fun i => x i - j (Φ.y z i)) := fun x => Matrix.ext fun a b => val_eq j z x _
  rw [e3, e3]
  exact key

end MumfordTateTateForms.LG.LevelRing.S
