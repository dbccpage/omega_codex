import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PluckerLinearForm
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.LocalMeasure
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Kron (IsDist IsTest)
open scoped Weak
open scoped ArtinSoluble.L.Vec.CoefficientExtension₂
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}

theorem exists_ring (t : Finset (PadicAlgCl p)) : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsLocalRing Λ) (_ : IsNoetherianRing Λ) (_ : IsAdicComplete (maximalIdeal Λ) Λ)
    (_ : PComplete p Λ) (_ : Algebra (Z2 p) Λ) (ι : Λ →+* ℂ_[p]), IsPoint ι ∧ Injective ι ∧ (∀ z, ι (algebraMap _ Λ z) = inc z) ∧
      ∀ x ∈ t, ‖x‖ ≤ 1 → algebraMap _ ℂ_[p] x ∈ ι.range := by
  obtain ⟨L, _, a, b⟩ : ∃ L : PField p, FiniteDimensional ℚ_[p] L ∧ Q2 p ≤ L ∧ ∀ x ∈ t, x ∈ L :=
    have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := (t : Set (PadicAlgCl p))) fun x _ => Algebra.IsIntegral.isIntegral x
    ⟨Q2 p ⊔ .adjoin _ t, inferInstance, le_sup_left, fun x h => le_sup_right (a := Q2 p) (IntermediateField.subset_adjoin _ _ h)⟩
  refine ⟨ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p L, inferInstance, inferInstance, inferInstance, CharacterCase.PluckerOverconvergence.complete _, ⟨ArtinSoluble.C.Rec.LF.isAdicComplete ?_⟩,
    (inc.codRestrict (ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p L) fun z => unramifiedQuadratic_integers_le a ⟨z, z.2, rfl⟩).toAlgebra, Subring.subtype _, CharacterCase.PluckerOverconvergence.isPoint _, Subtype.val_injective, fun _ => rfl,
    fun x h k => ⟨⟨_, subset_closure (Subring.subset_closure (.inl ⟨cEmb L.val, ⟨x, b x h⟩, rfl⟩)), (norm_algebraMap' ℂ_[p] x).trans_le k⟩, rfl⟩⟩
  rw [Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

def tr₀ (g : GL (Fin N) K) : GL (Fin N) K := ⟨g.valᵀ, g⁻¹.valᵀ, by rw [← transpose_mul, g.inv_mul, transpose_one], by rw [← transpose_mul, g.mul_inv, transpose_one]⟩

def tr : GL (Fin N) K ≃ₜ GL (Fin N) K :=
  have : Continuous (tr₀ (K := K) (N := N)) := Units.continuous_iff.2 ⟨Units.continuous_val.matrix_transpose, Units.continuous_coe_inv.matrix_transpose⟩
  ⟨⟨tr₀, tr₀, fun _ => rfl, fun _ => rfl⟩, this, this⟩

theorem tr_val (g : GL (Fin N) K) : (tr g).val = g.valᵀ := rfl
theorem tr_tr (g : GL (Fin N) K) : tr (tr g) = g := rfl
theorem tr_mul (g h : GL (Fin N) K) : tr (g * h) = tr h * tr g := Units.ext (transpose_mul g.val h.val)
theorem tr_det (g : GL (Fin N) K) : (tr g).det = g.det := Units.ext g.val.det_transpose
theorem tr_cpt : tr ⁻¹' cpt K N = cpt K N := Set.ext fun g => and_congr forall_comm (by rw [tr_det])
theorem tr_cen {𝔈 : Curve p} (F : Model 𝔈 K) (z) (g : GL (Fin N) K) : tr (cen N F z * g) = cen N F z * tr g := Units.ext <| by
  simp only [tr_val, Units.val_mul, Vec.GroupRingFactorisation.coe_cen, smul_mul_assoc, one_mul, transpose_smul]

theorem isSchwartz_comp_transpose {W : Type} [AddCommGroup W] {f : GL (Fin N) K → W} (h : IsSch (cpt K N) f) : IsSch (cpt K N) fun x => f (tr x) :=
  (h.precomp tr.isClosedEmbedding).mono tr_cpt.le

theorem pol_tr {𝔈 : Curve p} (F : Model 𝔈 K) (s) {Φ : GL (Fin N) K → ℂ_[p]} (h : IsCc Φ) (k α) :
    F.pol s (fun x => Φ (tr x)) (fun _ => 1) k α = F.pol s Φ (fun _ => 1) k (subPole (Prod.map id Prod.swap) α) := by
  let e : F.Idx N ≃ F.Idx N := .prodCongr (.refl _) (.prodComm _ _)
  let t : Matrix (Fin N) (Fin N) K ≃ₜ Matrix (Fin N) (Fin N) K :=
    ⟨⟨.transpose, .transpose, fun _ => rfl, fun _ => rfl⟩, continuous_id.matrix_transpose, continuous_id.matrix_transpose⟩
  have a : ext0 (fun x => Φ (tr x)) = ext0 Φ ∘ t := LocalModelProperties.extendByZeroFromUnits_eq (fun g => (LocalModelProperties.extendByZeroFromUnits_val Φ (tr g)).symm) fun x n => LocalModelProperties.extendByZeroFromUnits_of_not_isUnit Φ (mt (isUnit_transpose x).1 n)
  have b : F.num s (fun _ => 1) k = fun x => F.num s (fun _ => 1) k (x ∘ e) := funext fun x => by
    simp only [Model.num, map_one, show ∀ σ, F.coord s σ (x ∘ e) = (F.coord s σ x)ᵀ from fun _ => rfl, det_transpose]
  have c : F.weightDetPolynomial s (fun _ => 1) k = (F.weightDetPolynomial s (fun _ => 1) k).rename e := by
    simp only [Model.weightDetPolynomial, one_mul, map_prod, map_pow, AlgHom.map_det]
    refine Finset.prod_congr rfl fun i _ => congrArg (· ^ _) ((det_transpose _).symm.trans (congrArg det (Matrix.ext fun r c => ?_)))
    simp [e]
  conv_lhs => rw [Model.pol, a, b, c]
  exact (DFunLike.congr_fun (ArtinSoluble.C.Rec.FProd.dfrac_rename (D := 𝔈.disc (F.Idx N)) (E := 𝔈.disc (F.Idx N)) (e := e) (φ := (· ∘ e)) (v := F.pt s) (v' := F.pt s)
    (fun _ _ => rfl) t rfl (Model.ok_ext0_num h (fun _ => 1) k) (F.isZeros s) (fun _ => rfl) (F.weightDetPolynomial s (fun _ => 1) k)) α :)

theorem mem_of_central_eigenfunctions_mem {𝔈 : Curve p} (F : Model 𝔈 K) {M : Submodule ℂ_[p] (GL (Fin N) K → ℂ_[p])} {Φ} (h : IsSch (cpt K N) Φ)
    (neb : ∀ (Ψ : GL (Fin N) K → ℂ_[p]) (ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ) (n : ℕ), n ≠ 0 → IsOfFinOrder ϰ → IsSch (cpt K N) Ψ → (∀ z k, ϰ z * Ψ (cen N F z * k) = Ψ k) → (∀ k, Ψ k = 0 ∨ Ψ k ^ n = 1) → Ψ ∈ M) : Φ ∈ M := by
  have key (Ψ) (ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ) (h : IsSch (cpt K N) Ψ) (e : ∀ z k, (ϰ z).1 * Ψ (cen N F z * k) = Ψ k) : Ψ ∈ M := by
    obtain rfl | ne := eq_or_ne Ψ 0
    · exact zero_mem _
    obtain ⟨k, ne : Ψ k ≠ 0⟩ := ne_iff.1 ne
    have : IsLocallyConstant ϰ := (IsLocallyConstant.iff_eventually_eq _).2 fun z =>
      ((h.1.comp_continuous ((CoefficientExtension₂.continuous_cen F).mul_const k)).eventually_eq z).mono fun w (q : Ψ (cen N F w * k) = Ψ (cen N F z * k)) =>
        Units.ext (mul_right_cancel₀ (right_ne_zero_of_mul ((e z k).trans_ne ne)) (by rw [e z, ← q, e]))
    obtain ⟨n, pos, o⟩ := (Vec.isOfFinOrder_iff.2 this).exists_pow_eq_one
    replace o (z) : (ϰ z).1 ^ n = 1 := congrArg (fun χ : (Z2 p)ˣ →* ℂ_[p]ˣ => (χ z).1) o
    choose r hr using fun w : ℂ_[p] => IsAlgClosed.exists_pow_nat_eq w pos
    convert M.sum_mem (t := h.finite.toFinset.image (· ^ n)) fun w _ => M.smul_mem (r w) (neb _ ϰ n pos.ne' (Vec.isOfFinOrder_iff.2 this) (h.comp (fun v => if v ^ n = w then v / r w else 0) (by simp))
      (fun z k => by simp only [← e z k, mul_pow, o, one_mul, mul_ite, mul_zero, mul_div_assoc]) fun k => by
        split_ifs with q
        · exact (eq_or_ne (Ψ k) 0).imp (fun z => by simp [z]) fun z => by rw [div_pow, hr, ← q, div_self (pow_ne_zero _ z)]
        · exact .inl rfl) using 1
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (by simp), mul_div_cancel_of_imp' fun z => pow_eq_zero_iff pos.ne' |>.1 (by rw [← hr (Ψ x ^ n), z, zero_pow pos.ne'])]
  obtain ⟨I, _, ϰ, Ψ, a, b, e⟩ := CoefficientExtension₂.exists_sum_nebentypus_eigenfunctions ℂ_[p] _ (CoefficientExtension₂.continuous_cen F) h.1 h.2
  rw [← Set.indicator_eq_self.2 h.3, e, Finset.indicator_sum]
  exact sum_mem fun i _ => key _ (ϰ i) ⟨(Vec.GroupRingFactorisation.cc_ind (a i).1).1, (Vec.GroupRingFactorisation.cc_ind (a i).1).2, Set.support_indicator_subset⟩ fun z k => by
    simp only [Set.indicator_apply, Vec.GroupRingFactorisation.cen_mul_mem, mul_ite, mul_zero, ← b i z k, smul_eq_mul]

variable [NeZero N] {U : Set (GL (Fin N) K)} [Fact (7 ≤ p)] {𝔈 : Curve p} (F : Model 𝔈 K) (s : Bool) {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [Algebra (Z2 p) Λ] [IsAdicComplete (maximalIdeal Λ) Λ]

theorem tf_triv_eq_pol (χ) (Ψ : GL (Fin N) K → ℂ_[p]) : tf F (triv N) s χ (fun k => Ψ k • 1) = F.pol s (fun g => Ψ g / sm χ g.det) (fun _ => 1) (integerWeights χ) := by
  rw [tf, Fintype.sum_unique, Fintype.sum_unique, Model.tM]
  simp [shift_triv, poly_triv]

theorem meas_over (α) (U : Set (GL (Fin N) K)) : (meas F s S Λ α U).IsOver := ((spec N F s S Λ).null U).elim fun _ h => h.1.elim fun _ k => (k α).isOver

def germ (α : Pole p (F.Idx N)) (U : Set (GL (Fin N) K)) : Germ (CoefficientExtension₂.pos F (triv N) S s) ℂ_[p] := .ofFun fun y => E.val inc (meas F s S (Z2 p) α U) y.2

theorem dist_germ (α : Pole p (F.Idx N)) {O} : IsDist O (germ F s S α) := fun U W u w k => by
  rw [germ, (spec N F s S (Z2 p)).dist α U W u.univ w.univ k]
  exact Germ.coe_eq.2 (CoefficientExtension₂.to_pos (S.of_near (E.val_add isPoint_inc (meas_over F s S _ α U) (meas_over F s S _ α W))))

theorem integ_germ {ι : Λ →+* ℂ_[p]} (hι : IsPoint ι) (e : ∀ z, ι (algebraMap _ Λ z) = inc z) {f : GL (Fin N) K → Λ} (h : IsSch (cpt K N) f) (α) :
    (integ (germ F s S α) fun x => ι (f x) • (1 : Germ (CoefficientExtension₂.pos F (triv N) S s) ℂ_[p])) = .ofFun fun y => E.val ι ((vecs F N).a S Λ s ⟨f, mem_lat_triv.2 h⟩ α) y.2 := by
  have m := spec N F s S Λ
  rw [← m.eq, comp_def, integ_comp ((m.dist α).mono (Set.subset_univ _)) h _ (map_zero _), integ_comp (dist_germ F s S α) h (fun v => ι v • 1) (by simp)]
  simp only [smul_eq_mul, mul_comm _ (algebraMap Λ (E.𝔸 Λ) _), ← Algebra.smul_def]
  have key {Y : Type} (l : Filter Y) (t : Finset Λ) (a : Λ → Y → ℂ_[p]) : ∑ v ∈ t, Germ.ofFun (a v) * ι v • (1 : Germ l ℂ_[p]) = .ofFun (∑ v ∈ t, fun y => a v y * (ι v * 1)) := by
    refine .trans (Finset.sum_congr rfl fun v _ => ?_) (map_sum (Germ.coeRingHom l) _ t).symm
    rw [← Germ.coe_one, ← Germ.coe_smul, ← Germ.coe_mul]; rfl
  simp only [germ]
  rw [key]
  refine Germ.coe_eq.2 (CoefficientExtension₂.to_pos ?_)
  filter_upwards [S.of_near (CoefficientExtension₂.val_lin hι h.finite.toFinset id fun v => m.null (f ⁻¹' {v})),
    S.of_near (h.finite.toFinset.eventually_all.2 fun v _ => E.val_spec (C := ℂ_[p]) hι (algebraMap (Z2 p) Λ) (meas_over F s S _ α (f ⁻¹' {v})))] with y a b
  simp only [Finset.sum_apply, Pi.smul_apply, id] at a ⊢
  rw [a]
  refine Finset.sum_congr rfl fun v k => ?_
  rw [← map_meas F s S (Z2 p) S E.isHom_id (algebraMap _ Λ) (fun _ _ => rfl) (fun _ => rfl) fun _ _ => rfl, b v k, show ι.comp (algebraMap _ _) = inc from RingHom.ext e, mul_one, mul_comm]

theorem germ_tr (t : IsTest (cpt K N) U) (α) : germ F s S α (tr ⁻¹' U) = germ F s S (subPole (Prod.map id Prod.swap) α) U := by
  let o : Germ (CoefficientExtension₂.pos F (triv N) S s) ℂ_[p] := 1
  have sc {Ψ : GL (Fin N) K → ℂ_[p]} (h : IsSch (cpt K N) Ψ) : IsSch (cpt K N) fun x => Ψ x • o := h.comp (· • o) (zero_smul ..)
  have d (α) := dist_germ F s S α (O := cpt K N)
  let M : Submodule ℂ_[p] (GL (Fin N) K → ℂ_[p]) :=
    { carrier := {Ψ | IsSch (cpt K N) Ψ ∧ (integ (germ F s S α) fun x => Ψ (tr x) • o) = integ (germ F s S (subPole (Prod.map id Prod.swap) α)) fun x => Ψ x • o}
      zero_mem' := ⟨.zero, by simp [integ_zero (d _).empty]⟩
      add_mem' := fun a b => ⟨a.1.add b.1, by
        simp only [Pi.add_apply, add_smul]
        rw [integ_add (d _) (sc a.1) (sc b.1), integ_add (d _) (sc (isSchwartz_comp_transpose a.1)) (sc (isSchwartz_comp_transpose b.1)), a.2, b.2]⟩
      smul_mem' := fun c _ a => ⟨a.1.const_smul c, by
        have (v : ℂ_[p]) : (c • v) • o = (c • o) • v • o := Germ.coe_eq.2 (.of_forall fun _ => show c * v * 1 = c * 1 * (v * 1) by simp)
        simp only [Pi.smul_apply, this]
        rw [integ_smul (d _) (sc a.1), integ_smul (d _) (sc (isSchwartz_comp_transpose a.1)), a.2]⟩ }
  have q (α U) : germ F s S α U = integ (germ F s S α) fun x : GL (Fin N) K => (if x ∈ U then 1 else 0 : ℂ_[p]) • o := by
    simp only [ite_smul, one_smul, zero_smul]
    rw [integ_ite (d α).empty]; exact (mul_one _).symm
  rw [q, q _ U]
  refine (mem_of_central_eigenfunctions_mem F (M := M) (.ite t 1) fun Ψ ϰ n n0 fin h e r => ⟨h, ?_⟩).2
  have := NeZero.mk n0
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  obtain ⟨Λ, _, _, _, _, _, _, ι, hι, inj, z, mem⟩ := exists_ring {ζ}
  have iv (k) : ι (invFun ι (Ψ k)) = Ψ k := invFun_eq <| RingHom.mem_range.1 <| (r k).elim (fun e => e ▸ zero_mem _) fun e =>
    ((hζ.map_of_injective (algebraMap _ ℂ_[p]).injective).eq_pow_of_pow_eq_one e).elim fun i q => q.2 ▸ pow_mem (mem ζ (by simp) (hζ.isOfFinOrder n0).norm_eq_one.le) i
  have f := h.comp (invFun ι) (by simpa using leftInverse_invFun inj 0)
  have val {f : GL (Fin N) K → Λ} (h : IsSch (cpt K N) f) (e : ∀ z k, ϰ z * ι (f (cen N F z * k)) = ι (f k)) :=
    have c := h.comp (fun v => ι v • (1 : (triv N).End K ℂ_[p])) (by simp)
    ((vecs F N).isVectors S Λ).value s ⟨f, mem_lat_triv.2 h⟩ ℂ_[p] ι hι z ϰ Unit (fun _ => 1) (fun _ k => ι (f k) • 1) (fun _ => ⟨c.1, c.2⟩)
      (fun _ z k => by rw [smul_smul, e]) fun k => by simp [coef_triv]
  have a := integ_germ F s S Λ hι z f
  have b := integ_germ F s S Λ hι z (isSchwartz_comp_transpose f)
  simp only [iv] at a b
  rw [a, b]
  refine Germ.coe_eq.2 (eventually_inf_principal.2 ?_)
  filter_upwards [val f (by simpa only [iv]), val (isSchwartz_comp_transpose f) (by simp only [iv, tr_cen, e, implies_true]), S.of_far ((vecs F N).isScalars.ne_zero s ϰ fin)] with y a b ne o
  refine smul_right_injective _ (ne o) (((b o _).symm.trans ?_).trans (a o _))
  have := pol_tr F s (open LocalModelProperties Loc.Model in isCc_div ⟨h.1, h.2⟩ o.1) (integerWeights y.1.χ)
  simp only [tr_det] at this
  simp only [iv, tf_triv_eq_pol, dilate, this]; rfl

theorem meas_tr_cpt (t : IsTest (cpt K N) U) (α) : meas F s S Λ α (tr ⁻¹' U) = meas F s S Λ (subPole (Prod.map id Prod.swap) α) U := by
  obtain ⟨H, _, _, _, E₀, S₀, h⟩ := exists_isUniv K
  obtain ⟨φ, hφ, e⟩ := h.exists_hom S
  have m {U} (u : U ⊆ cpt K N) := map_meas F s S₀ (Z2 p) S hφ (algebraMap _ Λ) e (fun _ => rfl) fun g k => e _ (u k).2
  rw [← m t.3, ← m ((Set.preimage_mono t.3).trans tr_cpt.le)]
  have a := meas_over F s S₀ (Z2 p) α (tr ⁻¹' U)
  have b := meas_over F s S₀ (Z2 p) (subPole (Prod.map id Prod.swap) α) U
  refine congrArg _ (sub_eq_zero.1 (h.eq_zero (𝔈 := 𝔈) (fun _ => N) (a.sub b) ?_))
  filter_upwards [eventually_inf_principal.1 (Germ.coe_eq.1 (germ_tr F s S₀ t α)), S₀.of_near (E₀.val_sub isPoint_inc a b),
    S₀.of_far (P := fun x => IsAlg x.χ) (Vec.eventually_far.2 fun _ => ⟨0, fun _ _ h => h.isAlg⟩)] with y u v al w
  exact v.trans (sub_eq_zero.2 (u ⟨al, by simp [w, triv]⟩))

theorem meas_tr (t : IsTest .univ U) (α) : meas F s S Λ α (tr ⁻¹' U) = meas F s S Λ (subPole (Prod.map id Prod.swap) α) U := by
  have m := spec N F s S Λ
  refine eq_of_pre (m := fun U => meas F s S Λ α (tr ⁻¹' U)) RationalInterpolation.isClopen_cpt.2 RationalInterpolation.one_mem_cpt
    (fun _ _ a b k => m.dist α _ _ (test_homeo a tr) (test_homeo b tr) (k.preimage _)) (m.dist _) t fun g W _ w => ?_
  generalize (1 : GL (Fin N) K) = h
  let e : F.Idx N ≃ F.Idx N := .prodCongr (.refl _) (.prodComm _ _)
  have i : Involutive (subPole (p := p) e) := fun _ => rfl
  have q : F.mulMat (tr h).1 (tr g).1 = (F.mulMat g.1 h.1).submatrix e e := Matrix.ext fun a b => congrArg (F.repr · a.1) <|
    show h.1 b.2.1 a.2.1 * F.b b.1 * g.1 a.2.2 b.2.2 = g.1 a.2.2 b.2.2 * F.b b.1 * h.1 b.2.1 a.2.1 by ring
  have a := (i.toPerm _).hasSum_iff.2 (hasSum_meas F s S Λ g h W (subPole e α))
  have b := hasSum_meas F s S Λ (tr h) (tr g) (tr ⁻¹' W) α
  rw [← tr_mul, tr_det, show pre (tr h) (tr g) (tr ⁻¹' W) = tr ⁻¹' pre g h W by ext; simp [pre, tr_mul, tr_tr, mul_assoc]] at b
  refine (Units.mul_right_inj _).1 (b.unique (a.congr_fun fun β => ?_))
  rw [meas_tr_cpt F s S Λ w, q, Function.comp_apply, ← 𝔈.mat_submatrix (F.isUnit_mulMat g h) e, i.coe_toPerm, i, i]; rfl

end ArtinAllFields.EF.Op.LocalMeasure
