import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
open scoped TensorProduct Classical Matrix
open PadicHodge PadicHodge.W
noncomputable section
namespace LocalCoefficients.Gal
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {ν ν' r r' : Γ p → Qp p}
variable (p) in
abbrev TT : Type := Qp p ⊗[ℤ_[p]] Bcris p
abbrev sg (g : Γ p) : TT p →ₐ[Qp p] TT p := algClosureTensorMap (σB g)
abbrev fr (a : ℕ) : TT p →ₐ[Qp p] TT p := (algClosureTensorMap (φB (p := p))) ^ a
theorem fr_eq (a : ℕ) (x : TT p) : fr a x = (algClosureTensorMap φB)^[a] x := by rw [AlgHom.coe_pow]
def IsPotCrystallineWeilAction (H : Subgroup (Γ p)) (ν r : Γ p → Qp p) : Prop := ∃ (U : Subgroup (Γ p)) (w : (TT p)ˣ),
  IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧ (∀ g ∈ U, ν g • sg g w.val = w.val) ∧
  ∀ g ∈ H, ∀ a b, Deg g a b → ν g • fr b (sg g w.val) = r g • fr a w.val
theorem IsPotCrystallineWeilAction.congr (h : IsPotCrystallineWeilAction H ν r) (e : ∀ g ∈ H, ν' g = ν g) (e' : ∀ g ∈ H, ∀ a b, Deg g a b → r' g = r g) :
    IsPotCrystallineWeilAction H ν' r' := by
  obtain ⟨U, w, a, b, c, d⟩ := h
  exact ⟨U, w, a, b, fun g hg => e g (b hg) ▸ c g hg, fun g hg x y z => by rw [e g hg, e' g hg x y z, d g hg x y z]⟩
theorem IsPotCrystallineWeilAction.mul (h : IsPotCrystallineWeilAction H ν r) (h' : IsPotCrystallineWeilAction H ν' r') : IsPotCrystallineWeilAction H (fun g => ν g * ν' g) fun g => r g * r' g := by
  obtain ⟨U, w, a, b, c, d⟩ := h
  obtain ⟨U', w', a', b', c', d'⟩ := h'
  refine ⟨U ⊓ U', w * w', a.inter a', inf_le_left.trans b, fun g hg => ?_, fun g hg x y z => ?_⟩
  · rw [Units.val_mul, map_mul, mul_smul_mul_comm, c g hg.1, c' g hg.2]
  · simp only [Units.val_mul, map_mul, mul_smul_mul_comm, d g hg x y z, d' g hg x y z]
theorem inv_aux {T : Type} [CommRing T] [Algebra (Qp p) T] {a b : Qp p} {x y : Tˣ} (h : a • x.val = b • y.val)
    [Nontrivial T] (ha : a ≠ 0) : a⁻¹ • (x⁻¹).val = b⁻¹ • (y⁻¹).val := by
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_smul, smul_eq_zero_iff_right ha] at h
    exact x.ne_zero h
  have : (a⁻¹ • (x⁻¹).val) * (a • x.val) = (b⁻¹ • (y⁻¹).val) * (b • y.val) := by
    simp [smul_smul, ha, hb]
  rw [h] at this
  exact (y.isUnit.smul (Units.mk0 b hb)).mul_right_cancel this
theorem IsPotCrystallineWeilAction.inv (h : IsPotCrystallineWeilAction H ν r) (n : ∀ g ∈ H, ν g ≠ 0) : IsPotCrystallineWeilAction H (fun g => (ν g)⁻¹) fun g => (r g)⁻¹ := by
  obtain ⟨U, w, a, b, c, d⟩ := h
  cases subsingleton_or_nontrivial (TT p)
  · exact ⟨U, w, a, b, fun _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨U, w⁻¹, a, b, fun g hg => ?_, fun g hg x y z => ?_⟩
  · simpa using inv_aux (b := 1) (x := Units.map (sg g).toMonoidHom w) (y := w) (by simpa using c g hg) (n g (b hg))
  · exact inv_aux (x := Units.map ((fr y).comp (sg g)).toMonoidHom w) (y := Units.map (fr x).toMonoidHom w)
      (d g hg x y z) (n g hg)
theorem IsPotCrystallineWeilAction.one (o : IsOpen (H : Set (Γ p))) : IsPotCrystallineWeilAction H (fun _ => 1) fun _ => 1 :=
  ⟨H, 1, o, le_rfl, by simp, by simp⟩
theorem IsPotCrystallineWeilAction.pow (h : IsPotCrystallineWeilAction H ν r) (o : IsOpen (H : Set (Γ p))) (m : ℕ) : IsPotCrystallineWeilAction H (fun g => ν g ^ m) fun g => r g ^ m := by
  induction m with
  | zero => simpa using IsPotCrystallineWeilAction.one o
  | succ m ih => simpa [pow_succ] using ih.mul h
theorem IsPotCrystallineWeilAction.zpow (h : IsPotCrystallineWeilAction H ν r) (o : IsOpen (H : Set (Γ p))) (n : ∀ g ∈ H, ν g ≠ 0) (m : ℤ) :
    IsPotCrystallineWeilAction H (fun g => ν g ^ m) fun g => r g ^ m := by
  cases m with
  | ofNat m => simpa using h.pow o m
  | negSucc m => simpa using (h.pow o (m + 1)).inv fun g hg => pow_ne_zero _ (n g hg)
theorem IsPotCrystallineWeilAction.prod {I : Type} (s : Finset I) {ν r : I → Γ p → Qp p} (o : IsOpen (H : Set (Γ p)))
    (h : ∀ i ∈ s, IsPotCrystallineWeilAction H (ν i) (r i)) : IsPotCrystallineWeilAction H (fun g => ∏ i ∈ s, ν i g) fun g => ∏ i ∈ s, r i g := by
  induction s using Finset.induction_on with
  | empty => simpa using IsPotCrystallineWeilAction.one o
  | insert a s ha ih =>
    simpa [Finset.prod_insert ha] using (h a (by simp)).mul (ih fun i hi => h i (by simp [hi]))
theorem cmap_Bst_comm_tmap (f : Bst p →ₐ[ℤ_[p]] Bst p) (f' : Bcris p →ₐ[ℤ_[p]] Bcris p)
    (h : ∀ x, f (Polynomial.C x) = Polynomial.C (f' x)) (t : TT p) :
    algClosureTensorMap f (coeffTensorMap (Qp p) (IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)) t) =
      coeffTensorMap (Qp p) (IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p)) (algClosureTensorMap f' t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c x => exact congrArg (c ⊗ₜ ·) (h x)
theorem IsPotCrystallineWeilAction.isWD_of_character (h : IsPotCrystallineWeilAction H ν r) {ρ : LRep p 1} (hρ : IsRepL H ρ) (e : ∀ g ∈ H, (ρ g).val 0 0 = ν g)
    {R : Γ p → Matrix (Fin 1) (Fin 1) (Qp p)} (e' : ∀ g ∈ H, ∀ a b, Deg g a b → R g 0 0 = r g) : IsWeilDeligneRepOf H ρ R 0 := by
  obtain ⟨U, w, a, b, c, d⟩ := h
  let C : TT p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bst p := coeffTensorMap (Qp p) (IsScalarTower.toAlgHom ℤ_[p] (Bcris p) (Bst p))
  have s : ∀ g x, algClosureTensorMap (σS g) (C x) = C (sg g x) := fun g => cmap_Bst_comm_tmap _ _ (galois_bst_C g)
  have f : ∀ a x, (algClosureTensorMap φS)^[a] (C x) = C (fr a x) := fun a x => by
    rw [fr_eq]; exact ((Function.Semiconj.iterate_right (f := C) (fun x => (cmap_Bst_comm_tmap _ _ φS_C x).symm) a) x).symm
  have n : ∀ x, BstMonodromy.baseChange (Qp p) (C x) = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, add_zero]
    | tmul c x => simp [C, coeffTensorMap, BstMonodromy]
  have k : ∀ g ∈ H, act σS ρ g (Matrix.GeneralLinearGroup.scalar (Fin 1) (Units.map C.toMonoidHom w)).val 0 0 =
      C (ν g • sg g w.val) := fun g hg => by
    rw [Algebra.smul_def, map_mul, C.commutes, ← s]; simp [act, Matrix.mul_apply, e g hg]
  refine ⟨hρ, U, Matrix.GeneralLinearGroup.scalar _ (Units.map C.toMonoidHom w), a, b, fun g hg => ?_, ?_,
    fun g hg x y z => ?_⟩
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, k g (b hg), c g hg]; simp
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [n]
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.map_apply, k g hg, f, map_smul, d g hg x y z, Algebra.smul_def, map_mul, C.commutes, ← f]
    simp [Matrix.mul_apply, e' g hg x y z, mul_comm]
theorem galois_pow_eq_pow_of_deg {g : Γ p} {a b} (hg : Deg g a b) {x : Fl p} (hx : IsFrobeniusPeriodic x) : σF g x ^ p ^ b = x ^ p ^ a := by
  have pw : ∀ {x : Fl p} (m : ℕ), IsFrobeniusPeriodic x → IsFrobeniusPeriodic (x ^ m) := fun m ⟨n, hn, h⟩ => ⟨n, hn, by rw [← pow_mul, mul_comm, pow_mul, h]⟩
  refine IsFrobeniusPeriodic.eq (pw _ (hx.σ g)) (pw _ hx) ((tiltNorm_sub_lt_one_iff_untilt _ _).2 ?_)
  obtain ⟨c, hc⟩ := exists_padicAlgClosure_norm_sub_lt (x.untilt : ℂ_[p]) one_pos
  have h1 : ‖(x.untilt : ℂ_[p])‖ ≤ 1 := tiltNorm_le_one₃ _
  rw [map_pow, map_pow, untilt_σF]
  push_cast
  change ‖σC g (x.untilt : ℂ_[p]) ^ _ - _‖ < 1
  generalize (x.untilt : ℂ_[p]) = y at *
  have U := fun {a b : ℂ_[p]} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  have h2 : ‖(c : ℂ_[p])‖ ≤ 1 := by
    have := (IsUltrametricDist.norm_add_le_max y (-(y - c))).trans (max_le h1 (by rw [norm_neg]; exact hc.le))
    rwa [show y + -(y - c) = c by ring] at this
  have P : ∀ (u v : ℂ_[p]) (m : ℕ), ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → ‖u - v‖ < 1 → ‖u ^ m - v ^ m‖ < 1 := fun u v m a b c => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show u ^ (m + 1) - v ^ (m + 1) = u * (u ^ m - v ^ m) + (u - v) * v ^ m by ring]
      exact U (by rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right a (norm_nonneg _) ih)
        (by rw [norm_mul, norm_pow]
            exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) c (pow_le_one₀ (norm_nonneg _) b))
  have h3 := hg c (by rwa [PadicComplex.norm_extends] at h2)
  rw [← PadicComplex.norm_extends, PadicComplex.coe_eq, map_sub, map_pow, map_pow,
    ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← σC_coe] at h3
  have := U (U (P (σC g y) (σC g c) (p ^ b) (by rwa [norm_σC]) (by rwa [norm_σC]) (by rwa [← map_sub, norm_σC])) h3)
    (P c y (p ^ a) h2 h1 (by rwa [norm_sub_rev]))
  simpa using this
theorem frobenius_pow_coeff (a : ℕ) (x : Ainf p) (i) : ((φA ^ a) x).coeff i = x.coeff i ^ p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', AlgHom.mul_apply, pow_succ, pow_mul, ← ih]; rfl
def iT : Qp p ⊗[ℤ_[p]] Ainf p →ₐ[Qp p] TT p := coeffTensorMap (Qp p) (cB.comp aC)
theorem tmap_extB_iT {f} (h : Good f) (x) : algClosureTensorMap (extB h) (iT x) = iT (p := p) (algClosureTensorMap f x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => exact congrArg (a ⊗ₜ ·) ((extendBcris_acrisToBcris h _).trans (congrArg _ (eA_aC_eq_aC_map _ b)))
theorem fr_iT_apply (a : ℕ) (x) : fr a (iT x) = iT (p := p) (algClosureTensorMap (φA ^ a) x) := by
  induction a with
  | zero => exact congrArg iT (by
      rw [pow_zero, show algClosureTensorMap (p := p) (1 : Ainf p →ₐ[ℤ_[p]] Ainf p) = _ from Algebra.TensorProduct.map_id]; rfl)
  | succ a ih =>
    rw [fr, pow_succ', AlgHom.mul_apply, ih, φB, tmap_extB_iT, pow_succ']
    congr 1
    clear ih
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul a b => rfl
theorem IsPotCrystallineWeilAction.unr {U : Subgroup (Γ p)} (le : U ≤ H) {ρ : LRep p 1} (h : IsRepL U ρ) (e : ∀ g ∈ U, (ρ g).val 0 0 = ν g)
    (u : ∀ g ∈ U, Deg g 0 0 → ρ g = 1) : IsPotCrystallineWeilAction H ν ν := by
  obtain ⟨⟨W, hW⟩, -⟩ := V.adm_A h u
  let π := algClosureTensorMap (p := p) (piA p)
  have k : ∀ g a b, Deg g a b → ∀ x, fr b (sg g (iT (π x))) = fr a (iT (π x)) := fun g a b d x => by
    rw [sg, σB, tmap_extB_iT, fr_iT_apply, fr_iT_apply]
    congr 1
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul c y =>
      refine congrArg (c ⊗ₜ ·) (WittVector.ext fun i => ?_)
      exact (frobenius_pow_coeff _ _ _).trans ((galois_pow_eq_pow_of_deg d (O.Fb_pi0_apply _)).trans (frobenius_pow_coeff a (piA p y) i).symm)
  have c : ∀ g x, algClosureTensorMap (σA g) (π x) = π (algClosureTensorMap (σA g) x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y a b => simp only [map_add, a, b]
    | tmul c y => exact congrArg (c ⊗ₜ ·) (O.ainfProj_galois g y).symm
  refine ⟨U, Units.map (iT.comp π).toMonoidHom (Matrix.GeneralLinearGroup.det W), h.1, le, fun g hg => ?_,
    fun g _ a b d => congrArg _ (k g a b d _)⟩
  have := congrArg (fun M => iT (π (M 0 0))) (hW g hg)
  simp only [act, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, e g hg, map_mul, AlgHom.commutes] at this
  change ν g • sg g (iT (π W.val.det)) = iT (π W.val.det)
  rw [Matrix.det_fin_one, sg, σB, tmap_extB_iT, c, Algebra.smul_def, this]
theorem ex_G (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* TT p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    (∀ g z, G ((mσ _ g).B z) = sg g (G z)) ∧ ∀ z, G ((mφ p _).B z) = algClosureTensorMap φB (G z) := by
  obtain ⟨G, a1, a2, a3⟩ := ex_psi E
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  have a4 : ∀ z, G ((mφ p _).M z) = coeffTensorMap _ (eA good_φ) (G z) := M_ext E ht (fun _ => haus_dvd _) (G.comp (mφ p _).M)
    ((coeffTensorMap _ (eA good_φ)).toRingHom.comp G) (fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff, a1, a1]; simp [coeffTensorMap, mφ]) fun b => by
      rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_ainf, a2, a2]; simp [coeffTensorMap, mφ, eA_aC_eq_aC_map]
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ f (h : Good f) x, o (coeffTensorMap _ (eA h) x) = algClosureTensorMap (extB h) (o x) := fun f h x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_)), RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mφ p _).B)
      (k := (algClosureTensorMap φB).toRingHom.comp F) (RingHom.ext fun z => ?_))⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a4, h1]; rfl
theorem IsPotCrystallineWeilAction.eps (o : IsOpen (H : Set (Γ p))) (e : ∀ g ∈ H, ∀ a b, Deg g a b → r g * p ^ a = p ^ b) :
    IsPotCrystallineWeilAction H (fun g => (epsL g : Qp p)⁻¹) r := by
  obtain ⟨G, a1, ⟨u, hu⟩, a3, a4⟩ := ex_G (⊥ : PadicCoeffField p)
  have az : ∀ a, G (zB p _ a) = algebraMap (Qp p) _ (algebraMap _ _ a) := fun a => by
    simp only [zB, RingHom.comp_apply]; rw [← aR_alg, a1]; rfl
  have s : ∀ g, (epsL g : Qp p)⁻¹ • sg g u.val = u.val := fun g => by
    rw [hu, ← a3, σ_t, map_mul, az, ← Algebra.smul_def, ← cyclotomicCharacter_val_eq_algebraMap, inv_smul_smul₀ (epsL g).ne_zero]
  have f : ∀ a, fr a u.val = (p : Qp p) ^ a • u.val := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [fr, pow_succ', AlgHom.mul_apply, ih, map_smul, hu, ← a4, t_phi, map_mul, map_natCast, pow_succ, mul_smul,
        Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  exact ⟨H, u, o, le_rfl, fun g _ => s g, fun g hg a b d => by rw [← map_smul, s, f, f, smul_smul, e g hg a b d]⟩
end LocalCoefficients.Gal
