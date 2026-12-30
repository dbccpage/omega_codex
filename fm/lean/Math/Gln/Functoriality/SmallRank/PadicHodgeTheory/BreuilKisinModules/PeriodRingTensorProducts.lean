import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.ArtinianCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G

namespace BreuilKisin.ART
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A A' : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing A']
  [Algebra ℤ_[p] A'] {d d' n : ℕ} {e : Module.Basis (Fin d) ℤ_[p] A} {e' : Module.Basis (Fin d') ℤ_[p] A'}

theorem x_aB (x : A →ₐ[ℤ_[p]] A') (a) : (mx x).B (aB (p := p) A a) = aB A' (x a) := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mx]
theorem mx_B_iB (x : A →ₐ[ℤ_[p]] A') (a) : (mx x).B (iB (p := p) A a) = iB A' a := by
  simp [Mor.morphism_map_toBmax, Mor.morphism_map_ainf, mx]
theorem f_aB (a) : fB A (aB (p := p) A a) = aB A a := by simp [Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]
def periodRingTensor (F : T.FiniteFlatCoefficientCoordinates p A e) : TensorByCoordinates e (aB ℤ_[p]) (gB (p := p) ℤ_[p]) (BmaxPlusWithCoefficients p A) :=
  ⟨aB A, (mx (Algebra.ofId ℤ_[p] A)).B, gB A, fun s => (x_aB (Algebra.ofId ℤ_[p] A) s).symm, F.B,
    W.σ_a, fun g b => (coeffMap_galois_comm _ g b).symm, σB_mul⟩
def deRhamPlusTensor (hA : Coef p A) (F : T.FiniteFlatCoefficientCoordinates p A e) :
    TensorByCoordinates e ((fD p).comp (algebraMap ℤ_[p] _)) σDp (BdRPlusWithCoefficients p A) :=
  ⟨(coeffAinfToBdRPlus p A).comp (aR p A), jD p A, gD A, fun s => by
      simp only [RingHom.comp_apply, algClosureToBdRPlus_padicInt, jD_aD_eq_rD_iR, (coord A hA).alg], F.D,
    fun g a => by simp [gD_rD_eq_rD_galois, Mor.morphism_map_coeff, mσ], jσ, gD_mul_apply⟩
theorem mrB (F : T.FiniteFlatCoefficientCoordinates p A e) (F' : T.FiniteFlatCoefficientCoordinates p A' e') (x : A →ₐ[ℤ_[p]] A') :
    (periodRingTensor F).IsTensorOneMorphism (periodRingTensor F') x.toRingHom (mx x).B :=
  ⟨x_aB x, fun b => (mx_B_mx_B_eq_comp _ _ b).trans (by rw [Subsingleton.elim (x.comp _) (Algebra.ofId _ _)]; rfl)⟩
theorem mrD (hA : Coef p A) (hA' : Coef p A') (F : T.FiniteFlatCoefficientCoordinates p A e) (F' : T.FiniteFlatCoefficientCoordinates p A' e')
    (x : A →ₐ[ℤ_[p]] A') : (deRhamPlusTensor hA F).IsTensorOneMorphism (deRhamPlusTensor hA' F') x.toRingHom (xD x) :=
  ⟨fun a => (xD_rD_eq_rD_mx _ _).trans (congrArg _ ((mx x).morphism_map_coeff a)), xD_jD_eq_jD x⟩
theorem natB (m : ℕ) (h : m ≠ 0) : IsUnit (m : BmaxPlusWithCoefficients p A) := by
  simpa using isUnit_bmaxPlus_padicInt_of_ne_zero (A := A) (a := (m : ℤ_[p])) (Nat.cast_ne_zero.2 h)

theorem matrix_left_cancel_of_mul_eq_smul_one {T : Type} [CommRing T] {s : T} (hs : s ∈ nonZeroDivisors T)
    {P Q : Matrix (Fin n) (Fin n) T} (h : P * Q = s • 1) {X Y : Matrix (Fin n) (Fin d) T}
    (e : P * X = P * Y) : X = Y := by
  have := congrArg (Q * ·) e
  simp only [← Matrix.mul_assoc, mul_comm_of_smul hs h, Matrix.smul_mul, Matrix.one_mul] at this
  exact Matrix.ext fun i j => (mul_cancel_left_mem_nonZeroDivisors hs).1 (congrFun (congrFun this i) j)

theorem exists_eq_mul_of_invariant {K : PadicCoeffField p} (hA : Coef p A) (I : T.PeriodRingInvariants p A K) {ρ : Γ p → GL (Fin n) A} {c : ℕ}
    {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hP : Inv K.fixingSubgroup ρ P)
    (h : P * Q = tB p A ^ c • 1) {X : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)} (hX : Inv K.fixingSubgroup ρ X) :
    ∃ r : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A), (∀ i j, r i j ∈ K0 A K) ∧ X = P * r := by
  have ht := pow_mem (max A hA).t_nzd c
  have : ∀ i j, ∃ b ∈ K0 A K, (Q * X) i j = tB p A ^ c * b := fun i j => I.B c _ fun g hg => by
    have : (Q * X).map (gB A g) = W.zB p A (chi g) ^ c • (Q * X) := matrix_left_cancel_of_mul_eq_smul_one ht h (by
      conv_lhs => rw [← hP g hg]
      rw [Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc P, h, Matrix.mul_smul,
        ← Matrix.mul_assoc P, h, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← mul_pow, ← W.σ_t,
        ← map_pow]
      conv_rhs => rw [← hX g hg, ← Matrix.mul_smul]
      congr 1; ext i j; simp)
    exact congrFun (congrFun this i) j
  choose r h1 h2 using this
  refine ⟨.of r, h1, Matrix.ext fun i j => (mul_cancel_left_mem_nonZeroDivisors ht).1 ?_⟩
  have : P * (Q * X) = P * (tB p A ^ c • Matrix.of r) := congrArg _ (Matrix.ext h2)
  rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul] at this
  exact congrFun (congrFun this i) j

theorem algebraMap_padicInt_mem_Wk (K : PadicCoeffField p) (s : ℤ_[p]) : algebraMap _ (Ainf p) s ∈ WittResidueFieldSet K := fun i =>
  ⟨⟨1, one_pos, (pow_one p).symm ▸ congrArg (·.coeff i) (φA.commutes s)⟩,
    fun g _ => congrArg (·.coeff i) ((σA g).commutes s)⟩

theorem exists_invariant_linear_map_tB_pow_eq_one (K : PadicCoeffField p) (hK : FiniteDimensional ℚ_[p] K) (h : ℕ) : ∃ l : B0 p →+ B0 p,
    (∀ w ∈ WittResidueFieldSet K, ∀ b, l (iB _ w * b) = iB _ w * l b) ∧
    (∀ g ∈ K.fixingSubgroup, ∀ b, gB _ g (l b) = l b) ∧ l (tB p _ ^ h) = 1 := by
  obtain ⟨S, h1, h2, h3, -⟩ := wkR K hK
  let ι : FractionRing S →+* B0 p := IsLocalization.lift (M := nonZeroDivisors S)
    (g := (iB _).comp S.subtype) fun y => by
      obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero y.2) h3
      rw [hu, map_mul, map_pow, map_natCast]
      exact (u.isUnit.map _).mul (isUnit_p_bmaxPlusWithCoefficients.pow _)
  have hι : ∀ w : S, ι (algebraMap _ _ w) = iB _ w := fun w => IsLocalization.lift_eq _ w
  obtain ⟨l, l1, l2, l3, -⟩ := ex_fun ι ⊥ (x := tB p _ ^ h) (pow_ne_zero _ tBmax_ne_zero)
  refine ⟨l, fun w hw b => by simpa only [hι] using l1 (algebraMap S _ ⟨w, (Set.ext_iff.1 h1 w).2 hw⟩) b,
    fun g hg b => ?_, l3⟩
  obtain ⟨k, hk⟩ := l2 b
  rw [hk]
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors S) (j := (gB _ g).comp ι)
    (k := ι) (RingHom.ext fun w => ?_)) k
  have : σA g w.1 = w.1 := WittVector.ext fun i => ((Set.ext_iff.1 h1 w).1 w.2 i).2 g hg
  simp only [RingHom.comp_apply, hι, Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
  exact congrArg (fun a => rB p _ (iR p _ a)) this

theorem Inv.map {H : Subgroup (Γ p)} {ρ : Γ p → GL (Fin n) A} {P : Matrix (Fin n) (Fin d) (BmaxPlusWithCoefficients p A)}
    (h : Inv H ρ P) (x : A →ₐ[ℤ_[p]] A') : Inv H (psh x.toRingHom ρ) (P.map (mx x).B) := fun g hg => by
  conv_rhs => rw [← h g hg, Matrix.map_mul]
  congr 1
  · ext i j; exact (x_aB x _).symm
  · ext i j; exact (coeffMap_galois_comm x g _).symm

theorem exists_invariant_matrix_lift {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K) (hA' : Coef p A') (F' : T.FiniteFlatCoefficientCoordinates p A' e')
    (I : T.PeriodRingInvariants p A' K) (x : A →ₐ[ℤ_[p]] A') (o : A' →ₐ[ℤ_[p]] A) (xo : x.comp o = AlgHom.id _ _)
    {ρ : Γ p → GL (Fin n) A} {h c : ℕ} (h1 : TPowMemSpanInvariants K.fixingSubgroup ρ h)
    {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A')} (hP : Inv K.fixingSubgroup (psh x.toRingHom ρ) P)
    (hQ : P * Q = tB p A' ^ c • 1) :
    ∃ P' : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), Inv K.fixingSubgroup ρ P' ∧ P'.map (mx x).B = P := by
  obtain ⟨k, P₁, Q₁, a1, a2⟩ := h1
  obtain ⟨r, r1, r2⟩ := exists_eq_mul_of_invariant hA' I hP hQ (Inv.map a1 x)
  obtain ⟨l, l1, l2, l3⟩ := exists_invariant_linear_map_tB_pow_eq_one K hK h
  have hl : ∀ s b, l (aB ℤ_[p] s * b) = aB ℤ_[p] s * l b := fun s b => by
    have : aB ℤ_[p] s = iB ℤ_[p] (algebraMap _ (Ainf p) s) := congrArg (rB p _) ((coord _ coef_padicInt₂).alg s)
    rw [this]; exact l1 _ (algebraMap_padicInt_mem_Wk K s) b
  let Λ := (periodRingTensor F').ex l
  have lin : ∀ s ∈ K0 A' K, ∀ t, Λ (s * t) = s * Λ t := fun s ⟨c, hc⟩ t =>
    (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (by
      rw [← mul_assoc, ← (periodRingTensor F').ex_lin hl (by
        rintro s ⟨a, w, hw, e⟩
        exact ⟨a, iB _ w, e.trans (congrArg _ (mx_B_iB _ w).symm), l1 w hw⟩) hc t, mul_assoc, ← Nat.cast_pow,
        ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul])
  have Λ1 : Λ (tB p A' ^ h) = 1 := by
    have := (periodRingTensor F').ex_pure hl 1 (tB p _ ^ h)
    rw [l3, map_one, one_mul, one_mul, map_one, map_pow] at this
    rwa [← coeffMap_period_t (Algebra.ofId ℤ_[p] A')]
  have e1 : r * (Q₁.map (mx x).B * P) = tB p A' ^ h • 1 := matrix_left_cancel_of_mul_eq_smul_one (pow_mem (max A' hA').t_nzd c) hQ (by
    rw [← Matrix.mul_assoc, ← r2, ← Matrix.mul_assoc, ← Matrix.map_mul, a2, map_smul_one, map_pow, coeffMap_period_t]
    simp)
  have e2 : r * (Q₁.map (mx x).B * P).map Λ = 1 := Matrix.ext fun i j => by
    have := congrArg Λ (congrFun (congrFun e1 i) j)
    rw [Matrix.mul_apply, map_sum] at this
    simp only [lin _ (r1 _ _)] at this
    refine this.trans ?_
    by_cases e : i = j <;> simp [e, Λ1, Matrix.one_apply]
  refine ⟨P₁ * ((Q₁.map (mx x).B * P).map Λ).map (mx o).B, fun g hg => ?_, ?_⟩
  · rw [Matrix.map_mul, ← Matrix.mul_assoc, a1 g hg]
    congr 1; ext i j
    exact (coeffMap_galois_comm o g _).symm.trans (congrArg _ ((periodRingTensor F').ex_fix (l2 g hg) _))
  · rw [Matrix.map_mul, r2, Matrix.mul_assoc]
    conv_rhs => rw [← P.mul_one, ← e2]
    congr 2; ext i j
    exact (mx_B_mx_B_eq_comp _ _ _).trans (by rw [xo, coeffMap_id_apply])

theorem exists_invariant_linear_map_tD_pow_eq_one (K : PadicCoeffField p) (c : ℕ) : ∃ l : BdRPlus p →+ BdRPlus p,
    (∀ k ∈ K, ∀ b, l (fD p k * b) = fD p k * l b) ∧
    (∀ g ∈ K.fixingSubgroup, ∀ b, σDp g (l b) = l b) ∧ l (tD p ^ c) = 1 ∧
    ∀ b, l (xiBdRPlus p ^ (c + 1) * b) = 0 := by
  obtain ⟨l, l1, l2, l3, l4⟩ := ex_fun ((fD p).comp K.val.toRingHom) (Ideal.span {xiBdRPlus p ^ (c + 1)})
    (x := tD p ^ c) fun h => by
      rw [Ideal.mem_span_singleton, ← (associated_tBdRPlus_xi.pow_pow (n := c + 1)).dvd_iff_dvd_left, pow_succ] at h
      obtain ⟨v, hv⟩ := h
      rw [mul_assoc] at hv
      have := congrArg (thD p) (mul_left_cancel₀ (pow_ne_zero c tBdRPlus_ne_zero) ((mul_one _).trans hv))
      simp [th_t] at this
  refine ⟨l, fun k hk => l1 ⟨k, hk⟩, fun g hg b => ?_, l3,
    fun b => l4 _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))⟩
  obtain ⟨k, hk⟩ := l2 b
  rw [hk]
  exact (galois_algClosureToBdRPlus g _).trans (congrArg _ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ k.2))

theorem ex_N {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) : ∃ K : PadicCoeffField p,
    FiniteDimensional ℚ_[p] K ∧ K.fixingSubgroup ≤ U ∧ K.fixingSubgroup.Normal := by
  have := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨K, h1, h2⟩ := (trans p).fixed U.normalCore (Subgroup.isOpen_of_isClosed_of_finiteIndex _
    (U.normalCore_isClosed (U.isClosed_of_isOpen hU)))
  exact ⟨K, h1, h2 ▸ U.normalCore_le, h2 ▸ inferInstance⟩
end
end BreuilKisin.ART
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Matrix.GeneralLinearGroup

namespace BreuilKisin.ART
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {d d' n : ℕ}

theorem ex_r {K : PadicCoeffField p} (hA : Coef p A) (I : T.PeriodRingInvariants p A K) {H : Subgroup (Γ p)}
    (le : K.fixingSubgroup ≤ H) (nor : K.fixingSubgroup.Normal) {ρ : Γ p → GL (Fin n) A}
    (hρ : Hom H ρ) {c : ℕ} {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} (hP : Inv K.fixingSubgroup ρ P)
    (h : P * Q = tB p A ^ c • 1) : ∃ r : Γ p → GL (Fin n) (BmaxPlusWithCoefficients p A), Coc H (gB A) r ∧
      (∀ g ∈ H, (ρ g).val.map (aB A) * P.map (gB A g) = P * (r g).val) ∧
      ∀ g ∈ K.fixingSubgroup, r g = 1 := by
  classical
  have ht := pow_mem (max A hA).t_nzd c
  have m : ∀ g ∈ H, ∀ k ∈ H, (ρ (g * k)).val.map (aB A) * P.map (gB A (g * k)) =
      (ρ g).val.map (aB A) * ((ρ k).val.map (aB A) * P.map (gB A k)).map (gB A g) := fun g hg k hk => by
    rw [hρ g hg k hk, Units.val_mul, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
    congr 2
    · ext i j; exact (W.σ_a g _).symm
    · ext i j; exact σB_mul g k _
  have : ∀ g, ∃ r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A), g ∈ H →
      (ρ g).val.map (aB A) * P.map (gB A g) = P * r := fun g => by
    by_cases hg : g ∈ H
    · obtain ⟨r, -, hr⟩ := exists_eq_mul_of_invariant hA I hP h (X := (ρ g).val.map (aB A) * P.map (gB A g)) fun u hu => by
        have h' := nor.conj_mem' u hu g
        rw [← m u (le hu) g hg, show u * g = g * (g⁻¹ * u * g) by group, m g hg _ (le h'), hP _ h']
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose r hr using this
  have c1 : ∀ g ∈ H, ∀ k ∈ H, r (g * k) = r g * (r k).map (gB A g) := fun g hg k hk => matrix_left_cancel_of_mul_eq_smul_one ht h (by
    rw [← hr _ (mul_mem hg hk), m g hg k hk, hr k hk, Matrix.map_mul, ← Matrix.mul_assoc, hr g hg,
      Matrix.mul_assoc])
  have c2 : ∀ g ∈ K.fixingSubgroup, r g = 1 := fun g hg => matrix_left_cancel_of_mul_eq_smul_one ht h (by
    rw [← hr g (le hg), hP g hg, Matrix.mul_one])
  have c3 : ∀ g ∈ H, r g * (r g⁻¹).map (gB A g) = 1 := fun g hg => by
    rw [← c1 g hg _ (inv_mem hg), mul_inv_cancel, c2 1 (one_mem _)]
  refine ⟨fun g => if hg : g ∈ H then ⟨r g, _, c3 g hg, mul_eq_one_comm.1 (c3 g hg)⟩ else 1,
    fun g hg k hk => Units.ext ?_, fun g hg => ?_, fun g hg => Units.ext ?_⟩
  · simp only [dif_pos hg, dif_pos hk, dif_pos (mul_mem hg hk)]
    exact c1 g hg k hk
  · simp only [dif_pos hg, hr g hg]
  · simp only [dif_pos (le hg)]
    exact c2 g hg

theorem phi_r (hA : Coef p A) {c : ℕ} {P Q a r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    {ρ : Matrix (Fin n) (Fin n) A} {g : Γ p} (h : P * Q = tB p A ^ c • 1) (e : P.map (fB A) = P * a)
    (e' : ρ.map (aB A) * P.map (gB A g) = P * r) : r * a.map (gB A g) = a * r.map (fB A) :=
  matrix_left_cancel_of_mul_eq_smul_one (pow_mem (max A hA).t_nzd c) h (by
    rw [← Matrix.mul_assoc, ← e', Matrix.mul_assoc, ← Matrix.map_mul, ← e, ← Matrix.mul_assoc, ← e,
      ← Matrix.map_mul, ← e', Matrix.map_mul]
    congr 1
    · ext i j; exact (f_aB _).symm
    · ext i j; exact σB_φB g _)

theorem map_mul_map_eq_smul_one (hA : Coef p A) {c : ℕ} {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (h : P * Q = tB p A ^ c • 1) :
    (P.map (io hA) * Q.map (io hA) = io hA (tB p A) ^ c • 1) ∧
      ∃ Q', P.map (io hA) * Q' = xiD p A ^ c • (1 : Matrix (Fin n) (Fin n) _) := by
  have e : P.map (io hA) * Q.map (io hA) = io hA (tB p A) ^ c • 1 := by
    rw [← Matrix.map_mul, h, map_smul_one, map_pow, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨v, hv⟩ := associated_io_tB_xiD hA
  exact ⟨e, v.val ^ c • Q.map (io hA), by rw [Matrix.mul_smul, e, smul_smul, ← mul_pow, mul_comm, hv]⟩
theorem io_gB_eq_gD_io₂ (hA : Coef p A) (g : Γ p) (y) : io hA (gB A g y) = gD A g (io hA y) := by
  rw [coe_bmaxToDeRham_eq_iota]; exact (drs A hA).iota_σ g y
theorem xD_io {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (hA : Coef p A) (hA' : Coef p A')
    (x : A →ₐ[ℤ_[p]] A') (y) : xD x (io hA y) = io hA' ((mx x).B y) := by
  rw [coe_bmaxToDeRham_eq_iota, coe_bmaxToDeRham_eq_iota]; exact (nat.iota_x A A' x hA hA' y).symm
theorem map_io_mul_map_gD_eq (hA : Coef p A) {P r : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)} {ρ : Matrix (Fin n) (Fin n) A}
    {g : Γ p} (e : ρ.map (aB A) * P.map (gB A g) = r) :
    ρ.map ((io hA).comp (aB A)) * (P.map (io hA)).map (gD A g) = r.map (io hA) := by
  rw [← e, Matrix.map_mul]
  congr 1; ext i j; exact (io_gB_eq_gD_io₂ hA g _).symm
theorem jD_tD_eq_io_tB (hA : Coef p A) : jD p A (Z.tD p) = io hA (tB p A) :=
  ((xD_jD_eq_jD (Algebra.ofId ℤ_[p] A) _).symm.trans (congrArg (xD (Algebra.ofId ℤ_[p] A)) (jD_iota_eq_io _))).trans
    ((xD_io coef_padicInt₂ hA _ _).trans (congrArg (io hA) (coeffMap_period_t _)))

theorem exists_fixed_matrix_map_eq_one_mul_eq {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    (hE : ∀ g ∈ K.fixingSubgroup, ∀ (σ : Sg E) a, g (σ a) = σ a) (hA : Coef p A)
    {e : Module.Basis (Fin d) ℤ_[p] A} {e' : Module.Basis (Fin d') ℤ_[p] (OE E)} (F : T.FiniteFlatCoefficientCoordinates p A e)
    (F' : T.FiniteFlatCoefficientCoordinates p (OE E) e') (I : T.PeriodRingInvariants p A K) (y : A →ₐ[ℤ_[p]] OE E) (o : OE E →ₐ[ℤ_[p]] A)
    (yo : ∀ a, y (o a) = a) {ρ : Γ p → GL (Fin n) A} {c : ℕ} {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p A)}
    (hP : Inv K.fixingSubgroup ρ P) (h : P * Q = tB p A ^ c • 1) {lam : Sg E → Fin n → ℕ}
    (γ M : GL (Fin n) (BdRPlusWithCoefficients p (OE E))) (hγ : ∀ g ∈ K.fixingSubgroup, γ.val.map (gD _ g) = γ.val)
    (lat : (P.map (io hA)).map (xD y) * γ.val = M.val * Del lam (AlgHom.id _ _)) :
    ∃ X : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p A), (∀ g ∈ K.fixingSubgroup, X.map (gD A g) = X) ∧
      X.map (xD y) = 1 ∧ ∃ Y, P.map (io hA) * X = Y * ((P.map (io hA)).map (xD y)).map (xD o) := by
  have hO := integers_isCoefficientRing E
  obtain ⟨l, l1, l2, l3, l4⟩ := exists_invariant_linear_map_tD_pow_eq_one K c
  have hl : ∀ s b, l (((fD p).comp (algebraMap ℤ_[p] _)) s * b) =
      ((fD p).comp (algebraMap ℤ_[p] _)) s * l b := fun s => l1 _ (K.algebraMap_mem (s : ℚ_[p]))
  have lin : ∀ s, (∀ g ∈ K.fixingSubgroup, gD A g s = s) → ∀ t,
      (deRhamPlusTensor hA F).ex l (s * t) = s * (deRhamPlusTensor hA F).ex l t := fun s hs =>
    (deRhamPlusTensor hA F).ex_lin hl (by
      rintro s ⟨a, k, hk, e⟩
      exact ⟨a, fD p k, by rw [e, coe_algClosureToBdRPlus]; rfl, l1 k hk⟩) (I.D s hs)
  obtain ⟨q1, Q', q2⟩ := map_mul_map_eq_smul_one hA h
  have := liftγ (ξ := xiD p A) (t' := io hO (tB p _)) (c := c) (f := xD y) (s := xD o) (associated_io_tB_xiD hA).symm.dvd
    (by rw [← jD_tD_eq_io_tB, ← jD_tD_eq_io_tB, xD_jD_eq_jD]) (by
      obtain ⟨v, hv⟩ := associated_io_tB_xiD hO
      exact (mul_mem_nonZeroDivisors.1 (hv ▸ (drs _ hO).nzd)).1)
    ((deRhamPlusTensor hA F).ex l) ((deRhamPlusTensor hO F').ex l) ((mrD hA hO F F' y).ex hl) (by
      have := (deRhamPlusTensor hO F').ex_pure hl 1 (tD p ^ c)
      rw [l3, map_one, one_mul, one_mul, map_one, map_pow] at this
      rwa [← jD_tD_eq_io_tB])
    ((mrD hA hO F F' y).sec (mrD hO hA F' F o) yo) _ _ q1 γ M (fun σ => xD o (eS E σ))
    ((deRham_component_decomposition.idem E).1.map (xD o)) lam (by rw [lat, Matrix.map_mul, Dat.map_xD_Del_eq_Del_comp]; rfl)
    (fun σ => lin _ fun g hg => by rw [← xD_gD_comm, deRham_component_decomposition.fix E g σ (hE g hg σ)])
    (fun i j => lin _ fun g hg => by rw [← xD_gD_comm]; exact congrArg _ (congrFun (congrFun (hγ g hg) i) j))
    (by
      rw [← jD_xB_eq_xiD]
      refine fil (X := deRhamPlusTensor hA F) (N := K.fixingSubgroup) (c' := c)
        (mem_nonZeroDivisors_iff_left.2 eq_zero_of_xB_mul_eq_zero) l l4 (fun m P Q h1 h2 => ?_) _ Q' (q2.trans (by rw [← jD_xB_eq_xiD]; rfl))
        fun g hg => ⟨map ((io hA).comp (aB A)) (ρ g), map_io_mul_map_gD_eq hA (hP g hg)⟩
      obtain ⟨γ, M, lam, -, g1, g2⟩ := core (bdRPlusProperties_holds p) m c _ P Q K.fixingSubgroup_isOpen h1 h2
      refine ⟨map (fD p) γ, M, lam, fun i j => l1 _ ?_, by rw [← g2, ← coe_algClosureToBdRPlus]; rfl⟩
      rw [← InfiniteGalois.fixedField_fixingSubgroup K]
      exact fun g => congrFun (congrFun (g1 g.1 g.2) i) j)
  exact ⟨_, fun g hg => Matrix.ext fun i j => (deRhamPlusTensor hA F).ex_fix (l2 g hg) _, this⟩
end
end BreuilKisin.ART
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Matrix.GeneralLinearGroup

namespace BreuilKisin.ART
noncomputable section
variable {n : ℕ}
theorem stab {T : Type} [CommRing T] (σ : T →+* T) {P' P X Y R : Matrix (Fin n) (Fin n) T}
    (u R' : GL (Fin n) T) (h1 : R * P'.map σ = P' * u.val) (h2 : R'.val * P.map σ = P * u.val)
    (h : P' * X = Y * P) : P' * (u.val * X.map σ * u⁻¹.val) = (R * Y.map σ * R'⁻¹.val) * P := by
  have : P.map σ * u⁻¹.val = R'⁻¹.val * P := by
    rw [Units.mul_inv_eq_iff_eq_mul, Matrix.mul_assoc, ← h2, Units.inv_mul_cancel_left]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc R, ← Matrix.map_mul, h,
    Matrix.map_mul]
  simp only [Matrix.mul_assoc, this]
def IntertwiningMatrixSubmodule {T : Type} [CommRing T] (P' P : Matrix (Fin n) (Fin n) T) :
    Submodule T (Matrix (Fin n) (Fin n) T) where
  carrier := {X | ∃ Y, P' * X = Y * P}
  add_mem' := fun ⟨Y, h⟩ ⟨Y', h'⟩ => ⟨Y + Y', by rw [mul_add, add_mul, h, h']⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := fun c _ ⟨Y, h⟩ => ⟨c • Y, by rw [Matrix.mul_smul, Matrix.smul_mul, h]⟩
theorem eqv1 {T : Type} [CommRing T] (σ : T →+* T) {r r' : Matrix (Fin n) (Fin n) T}
    (a a' : GL (Fin n) T) (h : r * a.val.map σ = a.val * r') (h' : r * a'.val.map σ = a'.val * r') :
    r * (a'.val * a⁻¹.val - 1).map σ = (a'.val * a⁻¹.val - 1) * r := by
  have : r' * (map σ a)⁻¹.val = a⁻¹.val * r := by
    rw [Units.mul_inv_eq_iff_eq_mul, Matrix.mul_assoc]
    exact ((Units.inv_mul_eq_iff_eq_mul a).2 h).symm
  rw [← map_inv] at this
  rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, mul_sub,
    sub_mul, ← Matrix.mul_assoc, h', Matrix.mul_assoc, Matrix.mul_assoc, ← this, mul_one, one_mul]
  rfl
end
end BreuilKisin.ART

namespace BreuilKisin
open ART
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1600000 in
theorem art (fn : T.Fn p) (iv : T.PeriodRingInvariantsAll p) : T.ThickeningDeformationLifts p := by
  intro E _ n h H N₀ C _ _ o y ρ oH oN le th hom cts a1 ⟨P, Q, inv, PQ⟩
  obtain ⟨U₁, u1, u2⟩ := cts 1
  obtain ⟨U₂, u3, u4⟩ := exists_open_subgroup_fix_embeddings E
  obtain ⟨K, hK, k1, nor⟩ := ex_N (U := N₀ ⊓ (U₁ ⊓ U₂)) (oN.inter (u1.inter u3))
  have oK := K.fixingSubgroup_isOpen
  have leH : K.fixingSubgroup ≤ H := fun g hg => le (k1 hg).1
  have hE : ∀ g ∈ K.fixingSubgroup, ∀ (σ : Sg E) a, g (σ a) = σ a := fun g hg => u4 g (k1 hg).2.2
  have : Finite (H ⧸ K.fixingSubgroup.subgroupOf H) := by
    have := K.fixingSubgroup.quotient_finite_of_isOpen oK
    have : K.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    infer_instance
  have ffO : FF p (OE E) := ⟨inferInstance, inferInstance⟩
  have hO := integers_isCoefficientRing E
  have hC := (fn C th.ff).1
  have := th.ff.1
  have := th.ff.2
  let e := Module.finBasis ℤ_[p] C
  have F := (fn C th.ff).2 _ e
  have F' := (fn _ ffO).2 _ (Module.finBasis ℤ_[p] (OE E))
  have I := iv C K th.ff hK
  have I' := iv _ K ffO hK
  have yo : ∀ a, y (o a) = a := fun a => AlgHom.congr_fun th.sec a
  have fB' := mrB F F' y
  have sB := mrB F' F o
  have fD' := mrD hC hO F F' y
  have sD := mrD hO hC F' F o
  have b1 := fB'.sec sB yo
  have b2 := fun t => fB'.nil sB yo th.nil (t := t)
  have d1 := fD'.sec sD yo
  have d2 := fun t => fD'.nil sD yo th.nil (t := t)
  have ioy : ∀ b, xD y (io hC b) = io hO ((mx y).B b) := fun b => xD_io hC hO y b
  have ioo : ∀ b, xD o (io hO b) = io hC ((mx o).B b) := fun b => xD_io hO hC o b
  have tO := pow_mem (max _ hO).t_nzd h
  have hom' : Hom H (psh y.toRingHom ρ) := fun a ha b hb => by simp only [psh, hom a ha b hb, map_mul]
  have invK : Inv K.fixingSubgroup (psh y.toRingHom ρ) P := fun g hg => inv g (k1 hg).1
  obtain ⟨A0, a2, a3⟩ := I'.phi n h _ P Q invK PQ
  obtain ⟨r, r1, r2, r3⟩ := ex_r hO I' leH nor hom' invK PQ
  obtain ⟨q1, Q₀, q2⟩ := map_mul_map_eq_smul_one hO PQ
  obtain ⟨lam, γ, M, -, l2, l3⟩ := step_two (bdRPlusProperties_holds p) deRham_component_decomposition (core (bdRPlusProperties_holds p)) (drs _ hO) _ oK hE _ Q₀ h q2
    fun g hg => ⟨map ((io hO).comp (aB _)) (psh y.toRingHom ρ g), map_io_mul_map_gD_eq hO (invK g hg)⟩
  let δ : Dat lam (AlgHom.id ℤ_[p] (OE E)) := ⟨P, Q, h, PQ, A0, a2,
    fun i j => ⟨_, oK, (I'.fix _ (a3 i j).1).2.2⟩, γ, M, coe_bmaxToDeRham_eq_iota hO ▸ l3⟩
  have dv : ∀ g k, (∀ i j, (p : C) ^ k ∣ ((ρ g).val - 1) i j) →
      ∀ i j, (p : OE E) ^ k ∣ ((psh y.toRingHom ρ g).val - 1) i j := fun g k hk i j => by
    simpa [Matrix.one_apply, apply_ite y] using map_dvd y (hk i j)
  have gal : GalOn δ K.fixingSubgroup (psh y.toRingHom ρ) := ⟨oK,
    fun a ha b hb => hom' a (leH ha) b (leH hb),
    fun g hg i j => by simpa using dv g 1 (u2 g (k1 hg).2.1 (leH hg)) i j,
    fun k => (cts k).imp fun U hU => ⟨hU.1, fun g hg hg' => dv g k (hU.2 g hg (leH hg'))⟩, invK, l2, hE⟩
  let x : Pt E n H (psh y.toRingHom ρ) :=
    ⟨lam, δ, _, r, leH, fun g _ a ha => nor.conj_mem a ha g, gal, hom', r2⟩
  obtain ⟨P₁, p1, p2⟩ := exists_invariant_matrix_lift hK hO F' I' y o th.sec
    (h := h) (by obtain ⟨d, P, Q, h1, h2⟩ := a1; exact ⟨d, P, Q, fun g hg => h1 g (k1 hg).1, h2⟩) invK PQ
  obtain ⟨P', p3, p4, -⟩ := exists_average_map_eq_mem_submodule (N := K.fixingSubgroup) natB fB' sB yo (a := fun g => map (aB C) (ρ g))
    (fun g hg k hk => by
      simp only [hom g hg k hk, map_mul]
      congr 1; ext i j; exact (W.σ_a g _).symm) r1 P₁ (fun g _ hg => ⟨p1 g hg, r3 g hg⟩)
    fun g hg => by
      rw [p2, ← r2 g hg]
      congr 1; ext i j; exact x_aB y _
  rw [p2] at p4
  replace p3 : ∀ g ∈ H, (ρ g).val.map (aB C) * P'.map (gB C g) = P' * (r g).val.map (mx o).B := p3
  have inv' : Inv K.fixingSubgroup ρ P' := fun g hg => by
    rw [p3 g (leH hg), r3 g hg, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  obtain ⟨k, Q', PQ'⟩ := lift_inv b1 b2 P' Q _ (p4 ▸ PQ)
  rw [map_pow, coeffMap_period_t, ← pow_mul] at PQ'
  obtain ⟨A0', a4, a5⟩ := I.phi n _ _ P' Q' inv' PQ'
  have a6 : A0'.val.map (mx y).B = A0.val := matrix_left_cancel_of_mul_eq_smul_one tO PQ (by
    rw [← a2, ← p4, ← Matrix.map_mul, ← a4]
    ext i j; exact coeffMap_frobenius_comm y _)
  have pι : (P'.map (io hC)).map (xD y) = P.map (io hO) := by
    rw [← p4]; ext i j; exact ioy _
  obtain ⟨X₀, x1, x2, Y₀, x3⟩ := exists_fixed_matrix_map_eq_one_mul_eq hK hE hC F F' I y o yo inv' PQ' γ M l2 (pι ▸ l3)
  rw [pι] at x3
  have cD : Coc H (gD _) fun g => map (io hO) (r g) := fun g hg k hk => by
    simp only [r1 g hg k hk, map_mul]
    congr 1; ext i j; exact io_gB_eq_gD_io₂ hO g _
  have rD1 : ∀ g ∈ H, g ∈ K.fixingSubgroup → map (io hO) (r g) = 1 := fun g _ hg => by
    rw [r3 g hg, map_one]
  obtain ⟨X, x4, x5, x6⟩ := exists_average_map_eq_mem_submodule (N := K.fixingSubgroup)
    (fun m hm => by simpa using (natB m hm).map (io hO)) fD' sD yo (Coc.map (X := deRhamPlusTensor hC F) (X' := deRhamPlusTensor hO F') cD sD)
    cD X₀ (fun g hg hn => ⟨by rw [rD1 g hg hn, map_one, Units.val_one, one_mul]; exact x1 g hn,
      rD1 g hg hn⟩) fun g hg => by
      rw [x2, Matrix.map_one _ (map_zero _) (map_one _), mul_one, one_mul]
      ext i j; exact d1 _
  rw [x2] at x5
  obtain ⟨Y, hY⟩ := x6 (IntertwiningMatrixSubmodule (P'.map (io hC)) ((P.map (io hO)).map (xD o))) fun g hg =>
    ⟨_, stab (gD C g) (map (xD o) (map (io hO) (r g)))
      (map (xD o) (map ((io hO).comp (aB _)) (psh y.toRingHom ρ g)))
      ((map_io_mul_map_gD_eq hC (p3 g hg)).trans (by
        rw [Matrix.map_mul]; congr 1; ext i j; exact (ioo _).symm))
      (by
        have := congrArg (·.map (xD o)) (map_io_mul_map_gD_eq hO (r2 g hg))
        simp only [Matrix.map_mul] at this
        refine Eq.trans ?_ this
        congr 1; ext i j; exact (xD_gD_comm o g _).symm) x3⟩
  have y1 : Y.map (xD y) = 1 := right_cancel (pow_mem (drs _ hO).nzd h) q2 (by
    have := congrArg (·.map (xD y)) hY
    simp only [Matrix.map_mul, x5, pι, mul_one] at this
    rw [one_mul]
    refine Eq.trans ?_ this.symm
    congr 1; ext i j; exact (d1 _).symm)
  obtain ⟨X, rfl⟩ := lift_gl d1 d2 X 1 x5
  obtain ⟨Y, rfl⟩ := lift_gl d1 d2 Y 1 y1
  let δ' : Dat lam o := ⟨P', Q', _, PQ', A0', a4, fun i j => ⟨_, oK, (I.fix _ (a5 i j).1).2.2⟩,
    X * map (xD o) γ, Y * map (xD o) M, by
      have := congrArg (·.map (xD o)) l3
      simp only [Matrix.map_mul, Dat.map_xD_Del_eq_Del_comp] at this
      rw [← coe_bmaxToDeRham_eq_iota hC, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, hY, Matrix.mul_assoc,
        Matrix.mul_assoc]
      exact congrArg _ this⟩
  obtain ⟨w₁, w1, w2⟩ := dec (N := K.fixingSubgroup) natB fB' sB r1 (fun g _ => r3 g)
    (A0'.val * (map (mx o).B A0)⁻¹.val - 1) (by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_mul, a6,
        sub_eq_zero, ← map_inv, ← A0.mul_inv]
      congr 1; ext i j; exact b1 _)
    fun g hg => eqv1 _ _ _ (r' := ((r g).val.map (mx o).B).map (fB C)) (by
      have := congrArg (·.map (mx o).B) (phi_r hO PQ a2 (r2 g hg))
      simp only [Matrix.map_mul] at this
      refine Eq.trans ?_ (this.trans ?_) <;> congr 1 <;> ext i j
      exacts [(coeffMap_galois_comm o g _).symm, coeffMap_frobenius_comm o _]) (phi_r hC PQ' a4 (p3 g hg))
  obtain ⟨w₂, w3, w4⟩ := dec (N := K.fixingSubgroup) (fun m hm => by simpa using (natB m hm).map (io hO))
    fD' sD cD rD1 (X.val - 1) (by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), x5, sub_self])
    fun g hg => by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), mul_sub, sub_mul,
        mul_one, one_mul]
      exact congrArg (· - _) (x4 g hg)
  refine ⟨x, δ', _, 0, fun i => e i - o (y (e i)), w₁, w₂,
    A0'.val * (map (mx o).B A0)⁻¹.val - 1, X.val - 1, ⟨?_, ?_⟩, p4, p3,
    fun i => by simp [yo], fun i => ⟨fun g hg => ?_, fun g hg => ?_⟩,
    by rw [pow_zero, one_smul]; exact w2, by rw [pow_zero, one_smul]; exact w4⟩
  · rw [add_sub_cancel]; exact ((map (mx o).B A0).inv_mul_cancel_right _).symm
  · rw [add_sub_cancel]; rfl
  · have : (x.r g).val.map (mx (AlgHom.id ℤ_[p] (OE E))).B = (r g).val := Matrix.ext fun i j => coeffMap_id_apply _
    rw [this]; exact w1 i g hg
  · have : (rD' (x.r g)).map (xD (AlgHom.id ℤ_[p] (OE E))) = (map (io hO) (r g)).val :=
      Matrix.ext fun i j => (xD_id_apply _).trans (congrFun (coe_bmaxToDeRham_eq_iota hO).symm _)
    rw [this]; exact w3 i g hg
end BreuilKisin
end
