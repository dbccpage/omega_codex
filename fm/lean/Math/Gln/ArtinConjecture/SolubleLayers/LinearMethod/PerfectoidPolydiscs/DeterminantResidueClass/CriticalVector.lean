import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.PolarPartOnTube
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.DeterminantResidue
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  (F : Model 𝔈 K) (𝒱 : Weight N) (s : Bool)

theorem coPoly_eq (u v) {g : Matrix (Fin N) (Fin N) ℂ_[p]} (h : g.det ≠ 0) :
    (coPoly p 𝒱 u v).eval (fun i => g i.1 i.2) = 𝒱.ρ g⁻¹ u v * g.det ^ Finset.univ.sup 𝒱.hw := by
  obtain ⟨g, rfl⟩ := (Matrix.isUnit_iff_isUnit_det g).2 h.isUnit
  rw [eval_coPoly, Matrix.coe_units_inv]

theorem coPoly_smul (u v) (g : Matrix (Fin N) (Fin N) ℂ_[p]) {c : ℂ_[p]} (c0 : c ≠ 0) (k : ℕ) :
    (coPoly p 𝒱 u v).eval (fun i => g i.1 i.2) * (c • g).det ^ (N + k + Finset.univ.sup 𝒱.hw) =
    c ^ (N * N + (∑ i, 𝒱.hw i + N * k)) * (coPoly p 𝒱 u v).eval (fun i => (c • g) i.1 i.2) * g.det ^ (N + k + Finset.univ.sup 𝒱.hw) := by
  by_cases h : g.det = 0
  · simp [h, 𝒱.isLeast.1.choose.pos.ne']
  rw [coPoly_eq 𝒱 u v h, coPoly_eq 𝒱 u v (g := c • g) (by simp [h, c0]),
    Matrix.inv_eq_right_inv (A := c • g) (B := c⁻¹ • g⁻¹) (by simp [h, c0]), 𝒱.ρ_smul]
  simp only [Matrix.det_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, inv_pow]
  field_simp; ring

theorem eval_genericDet (g : Matrix (Fin N) (Fin N) ℂ_[p]) : (genericDet p N).eval (fun e => g e.1 e.2) = g.det := by
  rw [RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval]

theorem eval_poly (u v) (g : Matrix (Fin N) (Fin N) ℂ_[p]) : ((𝒱.poly u v).map (Int.castRingHom _)).eval (fun e => g e.1 e.2) = 𝒱.ρ g u v :=
  MvPolynomial.eval_map ..

def lAt (σ : Emb p K) (x : F.Idx N → 𝔈.X) : Matrix (Fin N) (Fin N) ℂ_[p] := (lY F N σ).map (Hol.ev _ x)

theorem coord_lAt (σ : Emb p K) (x : F.Idx N → 𝔈.X) : F.coord s σ x = 𝔈.per s (side σ) • lAt F σ x := by ext; simp [lAt, lY, Model.coord]
theorem ev_det (σ : Emb p K) (x) : Hol.ev _ x (lY F N σ).det = (lAt F σ x).det := AlgHom.map_det ..
theorem ev_aeval {J : Type} (z : J → Hol (MatrixDisc F N)) (P : MvPolynomial J ℂ_[p]) (x) :
    Hol.ev _ x (MvPolynomial.aeval z P) = P.eval fun j => Hol.ev _ x (z j) := MvPolynomial.comp_aeval_apply ..
theorem eval_matrixEntry (σ : Emb p K) (x i j) : Hol.ev _ x (lY F N σ i j) = lAt F σ x i j := rfl
theorem eval_smul_matrixEntry (c : ℂ_[p]) (σ : Emb p K) (x i j) : Hol.ev _ x (c • lY F N σ i j) = (c • lAt F σ x) i j := map_smul ..

theorem eval_smul_matrixCoord (t : ℂ_[p]) : (fun i x => Hol.ev _ x (t • zY N F s i)) =
    fun i => (t / 𝔈.per s s) • fun x => F.coord s (F.emb (s, i.1)) x i.2.1 i.2.2 := by
  ext; simp [coord_lAt, zY, eval_matrixEntry, ← mul_assoc, 𝔈.per_ne_zero]

theorem isZeros_smul_matrixCoord {t : ℂ_[p]} (t0 : t ≠ 0) : (MatrixDisc F N).IsZeros (fun i x => Hol.ev _ x (t • zY N F s i)) (F.pt s) := by
  rw [eval_smul_matrixCoord]
  simpa [Matrix.diagonal_apply] using LocalModelProperties.isZeros_lin (F.isZeros (N := N) s) (A := .diagonal fun _ => t / 𝔈.per s s) (by simp [t0, 𝔈.per_ne_zero])

variable {F s} {Φ : GL (Fin N) K → ℂ_[p]} {g : Pt p (Hol (MatrixDisc F N)) → ℂ_[p]} {t : ℂ_[p]}

theorem det_pt {a} (h : ext0 Φ a ≠ 0) (i) : (lAt F (F.emb (!s, i)) (F.pt s a)).det ≠ 0 := by
  have u : IsUnit a := not_imp_comm.1 (extend_apply' _ _ _) h
  have := ((Matrix.isUnit_iff_isUnit_det _).1 (u.map (embIn ℂ_[p] (F.emb (!s, i))).mapMatrix)).ne_zero
  rw [RingHom.mapMatrix_apply, ← (F.coord_pt s (F.emb (!s, i)) a).trans (if_neg (by simp)), coord_lAt, Matrix.det_smul] at this
  exact right_ne_zero_of_mul this

variable (F s Φ g t) in
def Fine : Prop := t ≠ 0 ∧ ∃ A, Thin (fun i => t • zY N F s i) (F.pt s) (ext0 Φ) g A ∧ ∀ x ∈ A, ∀ i, x (lY F N (F.emb (!s, i))).det ≠ 0

variable (F s) in
theorem exists_fine (hΦ : IsCc Φ) : ∃ g, IsTube (spec (MatrixDisc F N)) (zY N F s) (cpt (MatrixDisc F N) ∘ F.pt s) (ext0 Φ) g ∧
    ∀ᶠ t in Bornology.cobounded ℂ_[p], Fine F s Φ g t := by
  have mk (f : Hol (MatrixDisc F N)) : Hol.mk _ (Hol.ev _ · f) = f := Hol.ext (Hol.ev_mk (Hol.mem _ f))
  have Z := isZeros_smul_matrixCoord (N := N) F s one_ne_zero
  obtain ⟨g, hg⟩ := exists_isTube Z (LocalModelProperties.isCc_extendByZeroFromUnits hΦ).1 (LocalModelProperties.isCc_extendByZeroFromUnits hΦ).2
  replace Z := zeros_eq Z
  simp only [mk, one_smul] at hg Z
  have := (Tr.thin_const hg).and (Tr.thin_supp hg (fun x h k => Z.le ⟨h, k⟩)
    (isOpen_iInter_of_finite fun i => isOpen_ne_fun (Pt.continuous_val (lY F N (F.emb (!s, i))).det) (continuous_const (y := 0)))
    fun a h => Set.mem_iInter.2 fun i => norm_ne_zero_iff.2 ((ev_det F _ _).trans_ne (det_pt h i)))
  refine ⟨g, hg, ?_⟩
  filter_upwards [tendsto_norm_cobounded_atTop.inv_tendsto_atTop.eventually this, Bornology.eventually_ne_cobounded 0] with t ⟨c, A, le, hA, k⟩ t0
  refine ⟨t0, A, ⟨{ hg with const := by simpa [t0] using hg.const }, fun _ h => (le h).1, hA, fun x hx l => ?_⟩, fun x h => Set.mem_iInter.1 (le h).2⟩
  have l' (i) : x (zY N F s i) ≤ ‖t‖⁻¹ := by rw [← one_div, le_div_iff₀' (by simpa), ← Pt.smul]; exact l i
  exact ⟨c x hx l', k x hx l'⟩

theorem ev_chart (f : Fin F.a → MvPolynomial (Fin N × Fin N) ℂ_[p]) (x) :
    Hol.ev _ x (chart N F s t (blocks f)) = ∏ b, (f b).eval fun i => (t • lAt F (F.emb (s, b)) x) i.1 i.2 := by
  rw [chart, ev_aeval]; simp only [blocks, map_prod, MvPolynomial.eval_rename, zY, eval_smul_matrixEntry, comp_def]

variable {δ : ℝ} {κ : AlexanderSpanierDeRhamCochain p (MvPolynomial (F.Idx N) ℂ_[p])}

theorem det_ne {x : Pt p (Hol (MatrixDisc F N))} (h : ∀ i, x (lY F N (F.emb (!s, i))).det ≠ 0) (this : x (chart N F s t (blocks fun _ => genericDet p N)) ≠ 0) (σ) :
    x (lY F N σ).det ≠ 0 := by
  obtain ⟨⟨s', i⟩, rfl⟩ := F.emb.surjective σ
  obtain rfl | rfl := Bool.eq_or_eq_not s' s
  swap; exact h i
  rw [show chart N F s' t (blocks fun _ => genericDet p N) = ∏ b, t ^ N • (lY F N (F.emb (s', b))).det from Hol.ext fun x => by
    simp only [ev_chart, eval_genericDet, map_prod, map_smul, ev_det, Matrix.det_smul, Fintype.card_fin, smul_eq_mul], map_prod] at this
  exact right_ne_zero_of_mul ((x.smul _ _).symm.trans_ne (Finset.prod_ne_zero_iff.1 this i (by simp)))

theorem Fine.closed (h : Fine F s Φ g t) (hκ : IsClass (blocks fun _ : Fin F.a => genericDet p N) δ κ) :
    deRhamComplex.Closed (InvertibleLocus F N) (dimY F N) (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.map (chart N F s t) κ) := by
  obtain ⟨t0, A, h, hA⟩ := h
  have c := Tr.Coh.refl (A := {x | (∀ i, x (.X i) ≤ 1) ∧ δ ≤ x (blocks fun _ : Fin F.a => genericDet p N)}) hκ.cocycle fun x _ =>
    not_imp_comm.1 fun n => ⟨fun i => not_lt.1 (mt (hκ.out x i) n), not_lt.1 (mt (hκ.near x) n)⟩
  have th {x} (hx : x ∈ InvertibleLocus F N) (l : ∀ i, x.comap (chart N F s t) (.X i) ≤ 1) := h.thin x hx.1 (by simpa [chart] using l)
  refine (((c.map (f := chart N F s t) (Set.mapsTo_univ _ (InvertibleLocus F N))).step h.tube.finite fun x hx l => (th hx l.1).1).mono
    (A' := A ∩ {x | δ ≤ x (chart N F s t (blocks fun _ => genericDet p N))}) fun x hx l => ⟨(th hx l.1.1).2 l.2, l.1.2⟩).closed
    (fun x l => ⟨h.le l.1, fun σ => ?_⟩) (h.compact.inter_right (isClosed_le continuous_const (Pt.continuous_val _)))
  exact det_ne (hA x l.1) (hκ.pos.trans_le l.2).ne' σ

variable (F s) in
theorem prod_sides {A : Type} [CommMonoid A] (f : Emb p K → A) : ∏ σ, f σ = ∏ i, f (F.emb (s, i)) * f (F.emb (!s, i)) := by
  rw [← F.emb.prod_comp, Fintype.prod_prod_type_right]; cases s <;> simp [mul_comm]

variable (F) in
set_option maxHeartbeats 1000000 in
theorem exists_vec : ∃ δ κ, IsClass (blocks fun _ : Fin F.a => genericDet p N) δ κ ∧ ∀ s Φ g t, IsCc Φ → Fine F s Φ g t → ∀ (k : Emb p K → ℕ) u v,
    (∏ b, (𝒱.fact (k (F.emb (s, b)) + 1 - 𝒱.low) : ℂ_[p])) • vec F 𝒱 (fun σ => k σ + 1 - 𝒱.low) (AlexanderSpanierDeRhamCochain.step g * AlexanderSpanierDeRhamCochain.map (chart N F s t) κ) u v =
    (∏ σ, 𝔈.per s (side σ) ^ (N * N + (∑ i, 𝒱.hw i + N * k σ))) •
      F.pol s Φ (fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)) fun σ => (N + k σ : ℕ) := by
  have : Nonempty (Fin F.a) := ⟨(F.emb.symm K.val).2⟩
  obtain ⟨res, h1, cap⟩ := exists_residue p (Fin F.a) 𝒱
  obtain ⟨δ, κ, hκ, hres⟩ := h1.exists_class
  refine ⟨δ, κ, hκ, fun s Φ g t hΦ ⟨t0, A, h, hA⟩ k u v => ?_⟩
  obtain ⟨m, hm⟩ := Finite.exists_le fun b => N + k (F.emb (s, b)) + Finset.univ.sup 𝒱.hw
  choose l hl using fun b => exists_add_of_le (hm b)
  have ok := F.ok_ext0_num (s := s) hΦ (fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)) fun σ => (N + k σ : ℕ)
  have ok' : (MatrixDisc F N).IsRationalFractionData _ _ _ _ := ⟨isZeros_smul_matrixCoord F s t0, ok.smooth, ok.compact, ok.rat⟩
  have p0 := 𝔈.per_ne_zero s
  let f := blocks fun b => coPoly p 𝒱 (u (F.emb (s, b))) (v (F.emb (s, b))) * genericDet p N ^ l b
  let e (σ) := N * N + (∑ i, 𝒱.hw i + N * k σ)
  let a := ∏ b, t ^ e (F.emb (s, b)) * 𝔈.per s (!s) ^ e (F.emb (!s, b))
  let W := ∏ b, (𝔈.per s (!s) ^ N • (lY F N (F.emb (!s, b))).det) ^ (N + k (F.emb (!s, b)) + Finset.univ.sup 𝒱.hw)
  let U := ∏ b, MvPolynomial.aeval (fun i => 𝔈.per s (!s) • lY F N (F.emb (!s, b)) i.1 i.2) (coPoly p 𝒱 (u (F.emb (!s, b))) (v (F.emb (!s, b))))
  have eW (x) : Hol.ev _ x W = ∏ b, (𝔈.per s (!s) • lAt F (F.emb (!s, b)) x).det ^ (N + k (F.emb (!s, b)) + Finset.univ.sup 𝒱.hw) := by
    simp [W, ev_det]
  have cB := h.compact.inter_right (isClosed_le (continuous_const (y := δ)) (Pt.continuous_val (chart N F s t (blocks fun _ => genericDet p N))))
  have ev {A : Set (Pt p (Hol (MatrixDisc F N)))} (c : IsCompact A) (W) (h : ∀ x ∈ A, x W ≠ 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ A, ε < x W := by
    obtain ⟨d, d0, k⟩ := c.exists_forall_le' (Pt.continuous_val W).continuousOn fun x m => (x.nonneg W).lt_of_ne' (h x m)
    filter_upwards [Ioo_mem_nhdsGT d0] with ε l x m using l.2.trans_le (k x m)
  have f0 : ∏ b, (𝒱.fact (k (F.emb (s, b)) + 1 - 𝒱.low) : ℂ_[p]) ≠ 0 := by simp [Weight.fact, Finset.prod_eq_zero_iff, Nat.factorial_ne_zero]
  have eps {P : ℝ → M p (F.Idx N)} {α} (h : ∀ᶠ ε in 𝓝[>] 0, P ε = α) : Classical.epsilon (fun α => ∀ᶠ ε in 𝓝[>] 0, P ε = α) = α :=
    let ⟨_, a, b⟩ := (h.and (Classical.epsilon_spec (p := fun α => ∀ᶠ ε in 𝓝[>] 0, P ε = α) ⟨α, h⟩)).exists; b.symm.trans a
  refine (eq_inv_smul_iff₀ f0).1 (eps ?_)
  filter_upwards [self_mem_nhdsWithin, ev h.compact W fun x m => by simp [W, Finset.prod_eq_zero_iff, hA x m, p0],
    ev cB (denom F 𝒱 fun σ => k σ + 1 - 𝒱.low) fun x m => by simp [denom, Finset.prod_eq_zero_iff, det_ne (hA x m.1) (hκ.pos.trans_le m.2).ne']] with ε e0 hW hT
  obtain ⟨P, hP, eP⟩ := h.polar_eq (S := tensorMatrixCoeff F 𝒱 u v) (U := chart N F s t (a • f) * U)
    (q := (Hol.ev _ · (chart N F s t (a • f))) * F.num s (fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)) fun σ => (N + k σ : ℕ))
    ⟨ok'.zeros, ok.smooth, ok.compact, Hol.mem _ _, Hol.mem _ W, fun a m => by simp [eW, Finset.prod_eq_zero_iff, p0, det_pt m]⟩ e0 hW
    (fun x m n => hT x ⟨m, n⟩) hκ (hres m) (Hol.ext fun x => by
      have en (σ) : (k σ + 1 - 𝒱.low + high 𝒱).toNat = N + k σ + Finset.univ.sup 𝒱.hw := by unfold high Weight.shift; omega
      rw [← chart, map_smul]
      simp only [map_mul, map_smul (Hol.ev (MatrixDisc F N) x) a, map_pow, eW]
      simp only [f, a, e, U, ev_chart, tensorMatrixCoeff, denom, en, map_prod, map_mul, map_pow, ev_aeval, eval_smul_matrixEntry, eval_matrixEntry, ev_det, eval_genericDet, smul_eq_mul, prod_sides F s]
      simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ => ?_
      rw [hl b]
      linear_combination (t • lAt F (F.emb (s, b)) x).det ^ l b * congrArg₂ (· * ·)
        (coPoly_smul 𝒱 (u (F.emb (s, b))) (v (F.emb (s, b))) (lAt F (F.emb (s, b)) x) t0 (k (F.emb (s, b))))
        (coPoly_smul 𝒱 (u (F.emb (!s, b))) (v (F.emb (!s, b))) (lAt F (F.emb (!s, b)) x) (p0 (!s)) (k (F.emb (!s, b))))) fun x w0 => by
      rw [eW] at w0
      rw [Pi.mul_apply, map_mul, mul_assoc, eW, Model.num, ← Finset.prod_mul_distrib]
      refine congrArg _ (.trans (Finset.prod_congr rfl fun b hb => ?_) (map_prod ..).symm)
      have d0 := ne_zero_pow (by simp [𝒱.isLeast.1.choose.pos.ne']) (Finset.prod_ne_zero_iff.1 w0 b hb)
      simp only [ev_aeval, eval_smul_matrixEntry, eval_poly, coord_lAt, F.side_emb, coPoly_eq 𝒱 _ _ d0, zpow_neg, zpow_natCast]
      field_simp; ring
  obtain ⟨Q, hQ, eQ⟩ := dfrac_mul ok' hP (a • f)
  have ek (σ) : ((N + k σ : ℕ) - N : ℤ).toNat = k σ := by omega
  have eD : (∏ b, (𝒱.fact (k (F.emb (s, b)) + 1 - 𝒱.low) : ℂ_[p])) • Q =
      a • F.weightDetPolynomial s (fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)) fun σ => (N + k σ : ℕ) := by
    refine MvPolynomial.ext _ _ fun e => mul_left_cancel₀ (fact_ne e) ?_
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, mul_smul_comm, ← hQ e, mul_smul_comm]
    beta_reduce
    rw [smul_mul_assoc, map_smul, smul_comm]
    refine congrArg _ ((cap _ l m _ _ e hl).trans ?_)
    simp only [blocks, Model.weightDetPolynomial, MvPolynomial.rename_rename, ek]; rfl
  refine (eP.trans eQ).trans ((eq_inv_smul_iff₀ f0).2 ?_)
  rw [← map_smul, eD, map_smul, eval_smul_matrixCoord, Model.pol, Model.cls,
    ← dfrac_smul ok (div_ne_zero t0 (p0 s)) (c := ∏ b, (t / 𝔈.per s s) ^ (∑ i, 𝒱.hw i + N * k (F.emb (s, b)))) fun x => ?_, smul_smul]
  · refine congrArg₂ _ ?_ rfl
    rw [show (t / 𝔈.per s s) ^ Fintype.card (F.Idx N) = ∏ _ : Fin F.a, (t / 𝔈.per s s) ^ (N * N) by simp [← pow_mul'], prod_sides F s,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    have := p0 s
    simp only [e, F.side_emb, div_pow]; field_simp; ring
  · generalize t / 𝔈.per s s = c
    simp only [Model.weightDetPolynomial, map_prod, MvPolynomial.eval_rename, ek, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    obtain ⟨G, h1, h2⟩ : ∃ G : Matrix (Fin N) (Fin N) ℂ_[p], (x ∘ fun e : Fin N × Fin N => (b, e.2, e.1)) = (fun e => G e.1 e.2) ∧
      ((c • x) ∘ fun e : Fin N × Fin N => (b, e.2, e.1)) = fun e => (c • G) e.1 e.2 := ⟨.of fun i j => x (b, j, i), rfl, rfl⟩
    simp only [h1, h2, map_mul, map_pow, eval_poly, eval_genericDet]
    rw [𝒱.ρ_smul, Matrix.det_smul, Matrix.smul_apply, Fintype.card_fin, smul_eq_mul]; ring

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
