import Gln.ArtinConjecture.AllFields.PadicFamilies.RefinedPairs.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.SuccessiveApproximation
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.ResidueDegreeElements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DiagonalPoints.Existence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.CharacterLimits
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.WeilGroupDegrees

open PadicHodge Polynomial PhiModuleTheory.T
open scoped Topology
namespace ArtinAllFields.SL.Loc
variable {p n : ℕ} [Fact p.Prime] {F : Base p} {H : Subgroup (Γ p)} {γ : Γ p} {k : Qp p}

local notation "io" => algebraMap (Qp p) ℂ_[p]

namespace Ch
open Asymptotics Filter
open ClassFieldsTheory.LA (Nr ev_open ex_open)

def Der (f : Γ p → Qp p) (a θ : Qp p) : Prop := (fun g => f g - a - (ClassFieldsTheory.LA.ep g - 1) * θ) =o[𝓝 1] (ClassFieldsTheory.LA.ep · - 1)

variable {f f' : Γ p → Qp p} {a a' θ θ' : Qp p}

theorem Der.isBigO (h : Der f a θ) : (f · - a) =O[𝓝 1] (ClassFieldsTheory.LA.ep · - 1) :=
  ((IsLittleO.isBigO h).add (isBigO_const_mul_self θ _ _)).congr_left fun _ => by ring

theorem Der.tendsto (h : Der f a θ) : Tendsto f (𝓝 1) (𝓝 a) :=
  tendsto_sub_nhds_zero_iff.1 (h.isBigO.trans_tendsto (tendsto_sub_nhds_zero_iff.2 ((ClassFieldsTheory.LA.Ch_holds_ep (H := ⊤)).tend isOpen_univ)))

theorem Der.square (h : Der f a θ) (h' : Der f' a' θ') : (fun g => (f g - a) * (f' g - a')) =o[𝓝 1] (ClassFieldsTheory.LA.ep · - 1) :=
  (h.isBigO.mul_isLittleO ((isLittleO_one_iff (Qp p)).2 (tendsto_sub_nhds_zero_iff.2 h'.tendsto))).congr_right fun _ => mul_one _

theorem Der.mul (h : Der f a θ) (h' : Der f' a' θ') : Der (fun g => f g * f' g) (a * a') (a * θ' + θ * a') :=
  (((h.square h').add (IsLittleO.const_mul_left h a')).add (IsLittleO.const_mul_left h' a)).congr_left fun _ => by ring

protected theorem near (h : Tendsto f (𝓝 1) (𝓝 1)) : ∀ᶠ g in 𝓝 1, Nr (io (f g)) :=
  (ClassFieldsTheory.LA.tend_nr h ClassFieldsTheory.LA.p_pos).mono fun _ => (ClassFieldsTheory.LA.norm_padicComplexEmbedding_sub_one _).trans_lt

theorem Der.lg (h : Der f 1 θ) : (fun g => ClassFieldsTheory.LA.lg (io (f g)) - io ((ClassFieldsTheory.LA.ep g - 1) * θ)) =o[𝓝 1] (ClassFieldsTheory.LA.ep · - 1) := by
  have : (fun g => ClassFieldsTheory.LA.lg (io (f g)) - (io (f g) - 1)) =O[𝓝 1] fun g => (f g - 1) * (f g - 1) :=
    .of_bound ‖(p : ℂ_[p])‖⁻¹ ((Ch.near h.tendsto).mono fun g n => (ClassFieldsTheory.LA.isAttractingFixedPoint_one_add_pow_sub_one.sub n).trans_eq (by rw [ClassFieldsTheory.LA.norm_padicComplexEmbedding_sub_one, norm_mul]; ring))
  exact ((this.trans_isLittleO (h.square h)).add ((isBigO_of_le _ fun _ => (ClassFieldsTheory.LA.norm_padicComplexEmbedding _).le).trans_isLittleO h)).congr_left fun _ => by
    simp only [map_sub, map_one]; ring

theorem der_iff {V : Γ p → Matrix (Fin n) (Fin n) (Qp p)} {Θ : Matrix (Fin n) (Fin n) (Qp p)} :
    (∀ ε : ℝ, 0 < ε → ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ i j,
      ‖(V g - 1 - ((epsL g : Qp p) - 1) • Θ) i j‖ ≤ ε * ‖(epsL g : Qp p) - 1‖) ↔ ∀ i j, Der (V · i j) ((1 : Matrix _ _ _) i j) (Θ i j) :=
  ⟨fun h i j => IsLittleO.of_bound fun ε pos => (h ε pos).elim fun _ h => (ev_open h.1).mono fun g m => h.2 g m i j,
    fun h _ pos => ex_open (eventually_all.2 fun i => eventually_all.2 fun j => IsLittleO.def (h i j) pos)⟩

theorem rank_one {χ : LRep p 1} (hχ : IsSen χ γ (X - C k)) : ∃ (U : Subgroup (Γ p)) (m : ℂ_[p]) (v : Γ p → Qp p), IsOpen (U : Set (Γ p)) ∧
    m ≠ 0 ∧ (∀ g ∈ U, io (γ⁻¹ ((χ g).val 0 0)) * σC g m = m * io (v g)) ∧ (∀ g ∈ U, ∀ h ∈ U, h (v g) = v g) ∧ Der v 1 (-γ⁻¹ k) := by
  obtain ⟨Θ, ⟨U, M, V, o, eq, fix, ap⟩, e⟩ := hχ
  obtain rfl : k = -γ (Θ 0 0) := by simpa [Matrix.charpoly, neg_eq_iff_eq_neg] using congrArg (eval 0) e
  refine ⟨U, M.val 0 0, (V · 0 0), o, by simpa using M.det_ne_zero, fun g hg => ?_, fun g hg h hh => congrFun₂ (fix g hg h hh) 0 0,
    by simpa using der_iff.1 ap 0 0⟩
  have := congrFun₂ (eq g hg) 0 0
  rwa [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_one] at this

protected theorem exists_rep (o : IsOpen (H : Set (Γ p))) (A : Γ p → Matrix (Fin n) (Fin n) (Qp p)) (one : A 1 = 1)
    (mul : ∀ a ∈ H, ∀ b ∈ H, A (a * b) = A a * A b) (c : ContinuousOn A H) : ∃ ρ : LRep p n, IsRepL H ρ ∧ ∀ g ∈ H, (ρ g).val = A g := by
  have (g) (hg : g ∈ H) : IsUnit (A g) := .of_mul_eq_one (A g⁻¹) (by rw [← mul g hg _ (inv_mem hg), mul_inv_cancel, one])
  choose! ρ e using this
  exact ⟨ρ, ⟨o, fun a ha b hb => Units.ext (by rw [e _ (mul_mem ha hb), Units.val_mul, e a ha, e b hb, mul a ha b hb]), c.congr e⟩, e⟩

end Ch

theorem isSen_twist {ρ τ : LRep p n} {χ : LRep p 1} {P : (Qp p)[X]} (hH : IsOpen (H : Set (Γ p)))
    (e : ∀ g ∈ H, (τ g).val = (χ g).val 0 0 • (ρ g).val) (hχ : IsSen χ γ (X - C k)) (hρ : IsSen ρ γ P) :
    IsSen τ γ (P.comp (X - C k)) := by
  obtain ⟨U', m, v, o', m0, per, fix', der⟩ := Ch.rank_one hχ
  obtain ⟨Θ, ⟨U, M, V, o, eq, fix, ap⟩, rfl⟩ := hρ
  refine ⟨Θ + -γ⁻¹ k • 1, ⟨H ⊓ (U ⊓ U'), Units.mk0 m m0 • M, fun g => v g • V g, hH.inter (o.inter o'), fun g hg => ?_, fun g hg h hh => ?_,
    Ch.der_iff.2 fun i j => ?_⟩, ?_⟩
  · have eq : _ = _ * (V g).map (algebraMap (Qp p) ℂ_[p]) := eq g hg.2.1
    change _ * (m • M.val).map _ = (m • M.val) * (v g • V g).map io
    rw [e g hg.1, Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), smul_mul_smul_comm,
      smul_mul_smul_comm, eq, ← per g hg.2.2]
    rfl
  · rw [Matrix.map_smul' _ _ _ (map_mul _), fix g hg.2.1 h hh.2.1, fix' g hg.2.2 h hh.2.2]
  · simpa using der.mul (Ch.der_iff.1 ap i j)
  · rw [neg_add', Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, Matrix.charpoly_sub_scalar, Polynomial.map_comp]
    simp [sub_eq_add_neg]

theorem isSen_triangular {ρ : LRep p n} {χ : Fin n → LRep p 1} {k : Fin n → Qp p} (hρ : IsRepL H ρ)
    (tri : ∀ g ∈ H, (ρ g).val.BlockTriangular id) (e : ∀ g ∈ H, ∀ i, (ρ g).val i i = (χ i g).val 0 0)
    (hχ : ∀ i, IsSen (χ i) γ (X - C (k i))) : IsSen ρ γ (∏ i, (X - C (k i))) := by
  induction n with
  | zero =>
    obtain ⟨P, Θ, h, -⟩ := (lawSMain p).ex _ _ _ γ hρ
    exact ⟨Θ, h, by simp⟩
  | succ n ih =>
    have z (g) (hg : g ∈ H) (j : Fin n) : (ρ g).val (Fin.last n) j.castSucc = 0 := tri g hg (Fin.castSucc_lt_last j)
    obtain ⟨σ, rep, eσ⟩ := Ch.exists_rep hρ.1 (fun g => (ρ g).val.submatrix Fin.castSucc Fin.castSucc)
      (by rw [SenMatrixLift.rep_one hρ]; exact Matrix.submatrix_one _ (Fin.castSucc_injective _))
      (fun a ha b hb => by ext i j; simp [hρ.2.1 a ha b hb, Matrix.mul_apply, Fin.sum_univ_castSucc, z b hb])
      ((continuous_id.matrix_submatrix _ _).comp_continuousOn hρ.2.2)
    obtain ⟨P, h⟩ := (lawSMain p).ex _ _ _ γ hρ
    have := ih rep (fun g hg i j l => by rw [eσ g hg]; exact tri g hg l) (fun g hg i => by rw [eσ g hg]; exact e g hg _) fun i => hχ i.castSucc
    rwa [Fin.prod_univ_castSucc, ← (lawSMain p).blk n 1 H ρ _ _ γ _ _ _ hρ (fun g hg => ?_) h this (hχ (Fin.last n))]
    refine ⟨fun i _ => (ρ g).val i.castSucc (Fin.last n), (Equiv.symm_apply_eq _).1 ?_⟩
    rw [eσ g hg]
    ext (i | i) (j | j)
    · rfl
    · rw [j.eq_zero]; rfl
    · rw [i.eq_zero]; exact z g hg j
    · rw [i.eq_zero, j.eq_zero]; exact e g hg _

theorem cob_of_isSen {χ : LRep p 1} (rep : IsRepL H χ) (hχ : IsSen χ γ (X - C k)) :
    ClassFieldsTheory.LA.Cob fun g => ClassFieldsTheory.LA.lg ((γ⁻¹ ((χ g).val 0 0) : Qp p) : ℂ_[p]) +
      ((γ⁻¹ k : Qp p) : ℂ_[p]) * ClassFieldsTheory.LA.lg (((epsL g).val : Qp p) : ℂ_[p]) := by
  open ClassFieldsTheory.LA in
  obtain ⟨U, m, v, o, m0, per, fix, der⟩ := Ch.rank_one hχ
  obtain ⟨c, ch, ec⟩ : ∃ c, ClassFieldsTheory.LA.Ch H c ∧ ∀ g, γ⁻¹ ((χ g).val 0 0) = c g :=
    ⟨_, ClassFieldsTheory.LA.Ch.gal (φ := fun g => (χ g).val 0 0) ⟨by simp [SenMatrixLift.rep_one rep], fun a ha b hb => by simp [rep.2.1 a ha b hb, Matrix.mul_apply],
      (continuous_apply_apply 0 0).comp_continuousOn rep.2.2⟩ γ⁻¹, fun _ => rfl⟩
  simp only [ec] at per ⊢
  generalize γ⁻¹ k = θ at *
  obtain ⟨W, oW, hW⟩ := ex_open ((ev_open o).and <| (ev_open rep.1).and <| (ch.fix rep.1).and <| eventually_near_one_padicCyclotomicChar.and <|
    (Ch.near der.tendsto).and (Ch.near (ch.tend rep.1)))
  choose mU mH fc ne nv nc using hW
  replace per (g) (hg : g ∈ W) : σC g m = io (v g / c g) * m := by
    rw [map_div₀, div_mul_eq_mul_div, eq_div_iff (nc g hg).ne]; linear_combination per g (mU g hg)
  have mul (g) (hg : g ∈ W) (h) (hh : h ∈ W) : io (v (g * h)) = io (v g) * io (v h) := by
    have := per _ (mul_mem hg hh)
    rw [σC_mul, per h hh, map_mul, per g hg, show ∀ a, σC g (io a) = io (g a) from σC_coe g] at this
    simp only [map_div₀, fix h (mU h hh) g (mU g hg), fc g hg h (mH h hh), ch.mul g (mH g hg) h (mH h hh), map_mul] at this
    have a := (nc g hg).ne
    have b := (nc h hh).ne
    field_simp at this
    linear_combination -this
  have pw {f : Γ p → ℂ_[p]} (nr : ∀ g ∈ W, Nr (f g)) (mul : ∀ g ∈ W, ∀ h ∈ W, f (g * h) = f g * f h) {g} (hg : g ∈ W) (n : ℕ) (pos : 1 ≤ n) :
      lg (f (g ^ n)) = n * lg (f g) := by
    induction n, pos using Nat.le_induction with
    | base => simp
    | succ n _ ih => rw [pow_succ, mul _ (pow_mem hg _) _ hg, padicLog_mul₃ (nr _ (pow_mem hg _)) (nr _ hg), ih]; simp [add_mul]
  have small : (fun g => lg (io (v g)) + io θ * lg (io (ClassFieldsTheory.LA.ep g))) =o[𝓝 1] (ClassFieldsTheory.LA.ep · - 1) :=
    (der.lg.add ((Ch.Der.lg (f := ClassFieldsTheory.LA.ep) (θ := 1) (by simp [Ch.Der])).const_mul_left (io θ))).congr_left fun g => by
      simp only [map_mul, map_neg, map_one]; ring
  have zero (g) (hg : g ∈ W) : lg (io (v g)) + io θ * lg (io (ClassFieldsTheory.LA.ep g)) = 0 := by
    refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_)
    obtain ⟨V, oV, hV⟩ := ex_open (small.def pos)
    have := V.quotient_finite_of_isOpen oV
    obtain ⟨n, n0, -, mem⟩ := V.exists_pow_mem_of_index_ne_zero V.index_ne_zero_of_finite g
    have := hV _ mem
    rw [← norm_padicComplexEmbedding_sub_one, ← norm_padicLog₃ (ne _ (pow_mem hg n)), pw nv mul hg n n0, pw ne (fun g _ h _ => by rw [← map_mul]; exact congrArg _ (congrArg Units.val (cyclotomicCharacter_map_mul g h))) hg n n0, mul_left_comm, ← mul_add,
      norm_mul, norm_mul, mul_left_comm, mul_le_mul_iff_right₀ (by simpa using n0.ne'), norm_padicLog₃ (ne g hg)] at this
    exact this.trans (mul_le_of_le_one_right pos.le ((ne g hg).trans norm_p_lt).le)
  obtain ⟨y, hy⟩ := (Per.cob ⟨m, m0, (ev_open oW).mono per⟩).smul (-1)
  refine ⟨y, ?_⟩
  filter_upwards [hy, ev_open oW] with g e hg
  rw [← e, map_div₀, div_eq_mul_inv, padicLog_mul₃ (nv g hg) (nc g hg).inv, padicLog_inv (nc g hg), map_neg, map_one]
  change lg (io _) + io θ * lg (io (ClassFieldsTheory.LA.ep g)) = _
  linear_combination zero g hg

open scoped TensorProduct in
open PadicHodge PadicHodge.W in
theorem Ch.exists_toPlus (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    (∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) ∧ ∀ z, G z ∈ plus p := by
  obtain ⟨G, a1, a2, a3, -⟩ := PeriodModule.FrobeniusMatrixComparison.psi_phi (p := p) E
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* EichlerShimuraIwahori.BQ p, ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 (g x) : o (coeffTensorMap _ (eA (good_σ g)) x) = algClosureTensorMap (σB g) (o x) ∧ o x ∈ plus p := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      refine ⟨by simp [coeffTensorMap, algClosureTensorMap, ho, σB, extendBcris_acrisToBcris], ?_⟩
      rw [ho, TensorProduct.tmul_eq_smul_one_tmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    | add a b h h' => simp only [map_add, h.1, h'.1, add_mem h.2 h'.2, and_self]
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* EichlerShimuraIwahori.BQ p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T), IsLocalization.Away.lift_eq _ _⟩
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_)), fun z => ?_⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, (h1 _ _).1]; rfl
  · obtain ⟨n, y, e⟩ := IsLocalization.Away.surj (p : AmaxWithCoefficients p (OE E)) z
    have e := (congrArg F e).trans (hF y)
    simp only [map_mul, map_pow, map_natCast] at e
    rw [← (plus p).smul_mem_iff (pow_ne_zero n (NeZero.ne (p : Qp p))), Algebra.smul_def, map_pow, map_natCast, mul_comm, e]
    exact (h1 1 _).2

theorem exists_unit_plus {χ : LRep p 1} {a : Γ p → ℤ} (hχ : Crys H χ) (wt : ∀ γ, HasHT H χ γ {a γ}) (pos : ∀ γ, 0 ≤ a γ) :
    ∃ y ∈ plus p, IsUnit y ∧ ∀ g ∈ H, (χ g).val 0 0 • algClosureTensorMap (σB g) y = y := by
  obtain ⟨Y, hY⟩ := exists_lat hχ.1
  have comm (g) : Y * χ g * Y⁻¹ = χ g := mul_inv_eq_of_eq_mul (by ext i j; simp [Matrix.mul_apply, Fin.eq_zero, mul_comm])
  simp only [comm] at hY
  obtain ⟨E, r, -, fd, hr⟩ := (PadicHodge.trans p).fld 1 H χ hχ.1 hY ⊥ inferInstance
  have L := PadicHodge.local_admissibility_laws p
  obtain ⟨cr, -, -, ht, -⟩ := L.res 1 H H χ (toL r) 1 1 hχ.1.1 (by simp) (by simpa using hr)
  have wt' (γ) := ((ht (L.hodgeTateOfDeRham _ _ _ (L.cris_dR _ _ _ hχ))).2 γ _).1 (wt γ)
  have := H.quotient_finite_of_isOpen hχ.1.1
  obtain ⟨b, hb⟩ := Finite.exists_le fun τ : Γ p ⧸ H => (a τ.out).toNat
  obtain ⟨P, Q, inv, PQ⟩ := (BreuilKisin.int' p E 1 b H r fd (cr hχ).1).2 ⟨cr hχ, fun γ i ne => by
    obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul H γ
    rw [← L.dep _ _ _ γ g g.2, ← e, ← wt' _ i, Multiset.count_ne_zero, Multiset.mem_singleton] at ne
    exact ne ▸ ⟨pos _, Int.toNat_le.1 (hb _)⟩⟩
  obtain ⟨G, alg, t, gal, mem⟩ := Ch.exists_toPlus E
  refine ⟨G (P 0 0), mem _, isUnit_of_mul_isUnit_left (y := G (Q 0 0)) ?_, fun g hg => ?_⟩
  · convert t.pow b using 1
    simpa [Matrix.mul_apply] using congrArg (G <| · 0 0) PQ
  · rw [← hr g hg, Algebra.smul_def]
    change algebraMap _ _ ((r g).val 0 0).val * _ = _
    simpa [Matrix.mul_apply, alg, gal] using congrArg (G <| · 0 0) (inv g hg)

theorem Base.exists_base (hH : IsOpen (H : Set (Γ p))) : ∃ F : Base p, F.H = H := by
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree hH
  obtain ⟨g, hg, d⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex hH hf
  exact ⟨{ H, isOpen := hH, f, f_pos := hf.1.1, frob := ⟨g, hg⟩, deg_frob := d
           f_dvd := fun g hg m d => m.eq_zero_or_pos.elim (· ▸ dvd_zero _) fun pos => hf.2 _ (PeriodModule.UnitValueMap.residueDegree_of_frobenius hg pos d) }, rfl⟩

protected theorem Ch.base_residueDegree_spec (F : Base p) : PeriodModule.RDx F.H F.f := by
  obtain ⟨f, hf⟩ := PeriodModule.ResidueDegreeRestriction.exists_least_residueDegree F.isOpen
  obtain ⟨g, hg, d⟩ := SemistableCompatibility.FrobeniusElementResidueDegree.frob_ex F.isOpen hf
  exact ⟨PeriodModule.UnitValueMap.residueDegree_of_frobenius F.frob.2 F.f_pos F.deg_frob, fun f' h => (F.f_dvd g hg f d).trans (hf.2 f' h)⟩

theorem Base.dense_weil (F : Base p) : Dense {g : F.H | ∃ (i : F.H) (m : ℕ), Deg i.val 0 0 ∧ g = i * F.frob ^ m} := by
  refine fun g => mem_closure_iff.2 ?_
  rintro _ ⟨U, o, rfl⟩ hg
  obtain ⟨f, hf⟩ := PadicHodge.V.exists_Zf_inter_subset_of_isOpen F.isOpen (U := ⋃ (i : F.H) (_ : Deg i.val 0 0), (fun x => i.val * x * g) ⁻¹' U)
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => o.preimage (by fun_prop))
    fun x hx d => Set.mem_iUnion₂.2 ⟨⟨x, hx⟩⁻¹, SemistableCompatibility.WeilGroupFrobeniusDegree.deg_inv d, by simpa using hg⟩
  obtain ⟨s, hs⟩ := PeriodModule.FrobeniusDegreeDescent.genFrob F.isOpen (Ch.base_residueDegree_spec F) F.deg_frob f _ (inv_mem g.2)
  obtain ⟨i, d, m⟩ := Set.mem_iUnion₂.1 (hf _ (F.frob ^ s * g⁻¹).2 hs)
  exact ⟨i * F.frob ^ s, by simpa [mul_assoc] using m, i, s, d, rfl⟩

theorem Base.base_residueDegree_and_dvd (F : Base p) : EichlerShimuraIwahori.ResidueFieldDegreeDivides F.H F.f ∧ ∀ f, EichlerShimuraIwahori.ResidueFieldDegreeDivides F.H f → F.f ∣ f := Ch.base_residueDegree_spec F

theorem Base.exists_degree (F : Base p) : ∃ d : F.H → ℤ_[p], Continuous d ∧ (∀ g h, d (g * h) = d g + d h) ∧ d F.frob = 1 ∧
    ∀ g : F.H, Deg g.val 0 0 → d g = 0 := by
  open PeriodModule.UnramifiedAdditiveCharacter in
  let ν : Γ p →* Multiplicative ℤ_[p] := .mk' (fun g => .ofAdd (nu g)) nu_mul
  have c : Continuous (nu (p := p)) := continuous_of_continuousAt_one ν <| (Metric.tendsto_nhds (α := ℤ_[p]) (u := nu) (a := nu 1)).2 fun ε pos => by
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p pos
    obtain ⟨U, o, h⟩ := exists_open_subgroup_pow_dvd_nu (p := p) k
    filter_upwards [ClassFieldsTheory.LA.ev_open o] with g hg
    rw [nu_in SemistableCompatibility.WeilGroupFrobeniusDegree.deg_one, dist_zero_right]
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 (h g hg))).trans_lt hk
  replace c : Continuous fun g : F.H => nu g.val := c.comp continuous_subtype_val
  have fr := PeriodModule.UnramifiedPowerFrobenius.nu_frob F.deg_frob
  have emb : Topology.IsClosedEmbedding (· * -(F.f : ℤ_[p])) :=
    Continuous.isClosedEmbedding (by fun_prop) (mul_left_injective₀ (by simpa using F.f_pos.ne'))
  have (g : F.H) : ∃ d, d * -(F.f : ℤ_[p]) = nu g.val := by
    refine closure_minimal ?_ (emb.isClosed_range.preimage c) (F.dense_weil g)
    rintro _ ⟨i, m, d, rfl⟩
    exact ⟨m, by simp [nu_mul, nu_in d, PeriodModule.UnramifiedPowerFrobenius.nu_frob (PeriodModule.FrobeniusDegreeDescent.deg_frobenius_pow F.deg_frob m), mul_comm]⟩
  choose d e using this
  exact ⟨d, emb.continuous_iff.2 (c.congr fun g => (e g).symm), fun g h => emb.injective (by simp only [add_mul, e]; exact nu_mul _ _),
    emb.injective (by simp only [e, fr, one_mul]), fun g h => emb.injective (by simp only [e, nu_in h, zero_mul])⟩

theorem Ch.finite_roots {φ : Γ p} {d : ℕ} (pos : 0 < d) (deg : Deg φ 0 d) (ne : epsL φ ≠ 1) : {ζ : Qp p | IsOfFinOrder ζ ∧ φ ζ = ζ}.Finite := by
  have hp : p.Prime := Fact.out
  obtain ⟨b, hb⟩ : ∃ b, (cyclotomicCharacter (Qp p) p φ.toRingEquiv).val.toZModPow b ≠ PadicInt.toZModPow b 1 := by
    by_contra! h
    exact ne (by rw [epsL, Units.val_eq_one.1 (PadicInt.ext_of_toZModPow.1 h), map_one])
  have q := Nat.one_lt_pow pos.ne' hp.one_lt
  refine (nthRootsFinset (p ^ b * (p ^ d - 1)) (1 : Qp p)).finite_toSet.subset fun ζ ⟨fin, fix⟩ =>
    (mem_nthRootsFinset (Nat.mul_pos (pow_pos hp.pos _) (by omega)) _).2 ?_
  obtain ⟨a, m, cop, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd fin.orderOf_pos.ne' p hp.ne_one
  have le : a ≤ b := le_of_not_ge fun l => hb <| by
    obtain ⟨c, rfl⟩ := exists_add_of_le l
    have pr := (IsPrimitiveRoot.orderOf ζ).pow fin.orderOf_pos (a := p ^ c * m) (b := p ^ b) (by rw [e]; ring)
    have := cyclotomicCharacter.spec p φ.toRingEquiv _ pr.pow_eq_one
    rw [map_pow, show φ.toRingEquiv ζ = ζ from fix] at this
    have := fin.pow.pow_eq_pow_iff_modEq.1 ((pow_one _).trans this).symm
    rw [← pr.eq_orderOf, ← ZMod.natCast_eq_natCast_iff] at this
    simpa using this
  have one : (ζ ^ (p ^ b * (p ^ d - 1))) ^ m = 1 := by
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, e]
    exact mul_dvd_mul_right ((pow_dvd_pow _ le).mul_right _) _
  have near := deg (ζ ^ p ^ b) fin.pow.norm_eq_one.le
  rw [map_pow, fix, pow_zero, pow_one, ← pow_sub_one_mul (n := p ^ d) (by omega), ← sub_one_mul, norm_mul, fin.pow.norm_eq_one, mul_one, ← pow_mul] at near
  generalize ζ ^ (p ^ b * (p ^ d - 1)) = y at *
  have := ClassFieldsTheory.LA.binom ((ClassFieldsTheory.LA.norm_padicComplexEmbedding_sub_one y).trans_lt near) m
  rw [add_sub_cancel, ← map_pow, one, map_one, sub_self, zero_sub, norm_neg, norm_mul, ClassFieldsTheory.LA.norm_padicComplexEmbedding_sub_one, 
    ← map_natCast io, ClassFieldsTheory.LA.norm_padicComplexEmbedding, ← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 (hp.coprime_iff_not_dvd.2 cop)] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith))

open PeriodModule.UnramifiedPowerCharacter in
protected theorem Ch.exists_large (U : OpenSubgroup (Γ p)) (B : ℕ) : ∃ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) ∧ H.Normal ∧ H ≤ U ∧
    B * Nat.card {ζ : Qp p // IsOfFinOrder ζ ∧ ∀ g ∈ H, g ζ = ζ} ≤ H.index := by
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := U ∩ {g : Γ p | ‖ClassFieldsTheory.LA.ep g - 1‖ < ‖(p : Qp p)‖})
    (U.isOpen.inter (isOpen_lt (ClassFieldsTheory.LA.continuous_padicCyclotomicChar₂.sub continuous_const).norm continuous_const)) (by simp [ClassFieldsTheory.LA.ep, cyclotomicCharacter_map_one, NeZero.ne p])
  obtain ⟨φ, hφ, d, pos, deg, inf⟩ := PeriodModule.epsDegHolds p V.toSubgroup V.isOpen
  obtain ⟨σ, -, ine, inf'⟩ := PeriodModule.InertiaElementExistence.inert_ex (H := V.toSubgroup) V.isOpen
  have hc : ‖ClassFieldsTheory.LA.ep φ - 1‖ ≤ ‖(p : Qp p)‖ := le_of_lt (hV hφ).2
  obtain ⟨θ, e⟩ : ∃ θ : Γ p →* Qp p, ∀ g, θ g = ClassFieldsTheory.LA.ep g ^ d * unramifiedCharValue (ClassFieldsTheory.LA.ep φ) g :=
    ⟨⟨⟨fun g => ClassFieldsTheory.LA.ep g ^ d * unramifiedCharValue (ClassFieldsTheory.LA.ep φ) g, by simp [ClassFieldsTheory.LA.ep, cyclotomicCharacter_map_one, unramifiedCharValue_one hc]⟩, fun a b => by
      simp only [unramifiedCharValue_mul hc, ClassFieldsTheory.LA.ep, cyclotomicCharacter_map_mul, Units.val_mul]; ring⟩, fun _ => rfl⟩
  have tend : Filter.Tendsto (unramifiedCharValue (ClassFieldsTheory.LA.ep φ)) (𝓝 1) (𝓝 1) :=
    (Metric.nhds_basis_closedBall_pow (by simp [NeZero.ne p]) (PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃ (p := p))).tendsto_right_iff.2 fun k _ =>
      (exists_open_norm_unramifiedCharValue_sub_one_le hc k).elim fun _ h => (ClassFieldsTheory.LA.ev_open h.1).mono fun g m => mem_closedBall_iff_norm.2 (h.2 g m)
  replace tend : Filter.Tendsto θ (𝓝 1) (𝓝 1) := by simpa [← e] using (((ClassFieldsTheory.LA.Ch_holds_ep (H := ⊤)).tend isOpen_univ).pow d).mul tend
  obtain ⟨r, r0, r1, far⟩ := ((eventually_lt_nhds one_pos).and <|
    (Finset.Ioc 0 (B * Nat.card {ζ : Qp p | IsOfFinOrder ζ ∧ φ ζ = ζ})).eventually_all.2 fun n m =>
      eventually_lt_nhds (a := (0 : ℝ)) (b := ‖θ (σ ^ n) - 1‖) (norm_sub_pos_iff.2 <| by
        rw [map_pow, e, unramifiedCharValue_inertia hc ine, mul_one, ← pow_mul]
        exact fun h => inf' _ (Nat.mul_pos pos (Finset.mem_Ioc.1 m).1) (Units.ext h))).exists_gt
  let K : Subgroup (Γ p) := .ofDiv {g | ‖θ g - 1‖ < r} ⟨1, by simpa⟩ fun a ha b hb => by
    have n : ‖θ b‖ = 1 := by
      simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := θ b) (y := -1) (lt_max_of_lt_right (by simpa [← sub_eq_add_neg] using hb.trans r1))
    have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha ((norm_neg _).trans_lt hb))
    rwa [show θ a - 1 + -(θ b - 1) = (θ (a * b⁻¹) - 1) * θ b by rw [sub_mul, ← map_mul]; simp, norm_mul, n, mul_one] at this
  have : K.Normal := ⟨fun a (ha : _ < r) g => show _ < r by rwa [map_mul, mul_comm, ← map_mul, inv_mul_cancel_left]⟩
  have o : IsOpen ((V.toSubgroup ⊓ K : Subgroup _) : Set (Γ p)) := V.isOpen.inter (K.isOpen_of_mem_nhds (ClassFieldsTheory.LA.tend_nr tend r0))
  have := Subgroup.quotient_finite_of_isOpen _ o
  obtain ⟨n, n0, le, mem⟩ := (V.toSubgroup ⊓ K).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite σ
  refine ⟨_, o, inferInstance, fun g h => (hV h.1).1, le_trans (Nat.mul_le_mul_left B ?_)
    ((le_of_not_ge fun l => (far n (Finset.mem_Ioc.2 ⟨n0, l⟩)).asymm mem.2).trans le)⟩
  exact Nat.card_mono (s := {ζ : Qp p | IsOfFinOrder ζ ∧ ∀ g ∈ V.toSubgroup ⊓ K, g ζ = ζ}) (Ch.finite_roots pos deg (by simpa using inf 1 one_pos))
    fun ζ h => ⟨h.1, h.2 φ ⟨hφ, show ‖θ φ - 1‖ < r by simpa [e, unramifiedCharValue_frobenius hc deg]⟩⟩

instance large_neBot : (large p).NeBot := by
  rw [large, iInf_prod']
  refine Filter.iInf_neBot_of_directed' (fun a b => ⟨(a.1 ⊓ b.1, a.2 ⊔ b.2), ?_, ?_⟩) fun a => Filter.principal_neBot_iff.2 (Ch.exists_large a.1 a.2)
  · exact Filter.principal_mono.2 fun H ⟨o, n, l, c⟩ => ⟨o, n, fun _ h => (l h).1, (Nat.mul_le_mul_right _ le_sup_left).trans c⟩
  · exact Filter.principal_mono.2 fun H ⟨o, n, l, c⟩ => ⟨o, n, fun _ h => (l h).2, (Nat.mul_le_mul_right _ le_sup_right).trans c⟩

theorem exists_discAlgebra : ∃ 𝒜 : Subalgebra (Qp p) ({s : Qp p // ‖s‖ ≤ 1} → ℂ_[p]), IsDomain 𝒜 ∧
    (∀ f : {s : Qp p // ‖s‖ ≤ 1} → ℂ_[p], (∀ ε > 0, ∃ a ∈ 𝒜, ∀ x, ‖f x - a x‖ ≤ ε) → f ∈ 𝒜) ∧
    (fun s => ((s.val : Qp p) : ℂ_[p])) ∈ 𝒜 := by
  rw [show (fun s : Qp p => ‖s‖ ≤ 1) = fun s => ‖s‖ ≤ 1 ∧ ∀ z ∈ (∅ : Finset (Qp p)), 1 ≤ ‖s - z‖ by simp]
  have hι : ∀ a, ‖algebraMap (Qp p) ℂ_[p] a‖ = ‖a‖ := ClassFieldsTheory.LA.norm_padicComplexEmbedding
  refine ⟨chA ∅ one_pos hι, isDomain_cheeseAlgebra one_pos hι (Nat.cast_ne_zero.2 (NeZero.ne p)) PeriodModule.PrincipalUnitRoots.norm_p_lt_one₃ ⟨0, by simp⟩, mem_cheeseAlgebra_of_uniform_limit one_pos hι, ?_⟩
  have := rationalFunctionWithPoles_mem_cheeseAlgebra (Z := ∅) one_pos hι X 0
  simp only [rationalFunctionWithPoles, pow_zero, div_one, eval_X, Finset.prod_empty] at this
  exact this

end ArtinAllFields.SL.Loc
