import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor.LubinTateTower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor.Division
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Div
open Tilt
open LocalCoefficients.Gal (al Fr sT)
open O (iT thS jS)
set_option linter.unusedSectionVars false

theorem isUnit_of_near {A : Type} [NormedCommRing A] [CompleteSpace A] {x : A} (h : ‖x - 1‖ < 1) : IsUnit x := by
  rw [← sub_sub_cancel 1 x]; exact isUnit_one_sub_of_norm_lt_one (by rwa [norm_sub_rev])

theorem exists_prod {A : Type} [NormedCommRing A] [CompleteSpace A] [IsUltrametricDist A] {u e : ℕ → A} (he : Tendsto e atTop (𝓝 0))
    (h : ∀ k, u (k + 1) = u k * (1 + e k)) : ∀ᶠ k in atTop, ∃ L, Tendsto u atTop (𝓝 L) ∧ Associated (u k) L := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at he
  filter_upwards [eventually_forall_ge_atTop.2 (he.eventually_le_const one_half_pos)] with N hN
  let P (n : ℕ) : A := Nat.rec 0 (fun n x => x + (e (n + N) + x * e (n + N))) n
  have step n : P (n + 1) = P n + (e (n + N) + P n * e (n + N)) := rfl
  have le {x : A} (h : ‖x‖ ≤ 1 / 2) y : ‖y + x * y‖ ≤ ‖y‖ := (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le le_rfl ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))))
  have key n : ‖P n‖ ≤ 1 / 2 ∧ u N * (1 + P n) = u (n + N) := by
    induction n with
    | zero => simp [P]
    | succ n ih => exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.1 ((le ih.1 _).trans (hN _ le_add_self))),
        by rw [add_right_comm n, h, ← ih.2, step]; ring⟩
  obtain ⟨L, t⟩ := cauchySeq_tendsto_of_complete (NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero (f := P)
    (squeeze_zero_norm (fun n => by rw [step, add_sub_cancel_left]; exact le (key n).1 _) (he.comp (tendsto_add_atTop_nat N))))
  exact ⟨_, (tendsto_add_atTop_iff_nat N).1 (((t.const_add 1).const_mul _).congr fun n => (key n).2),
    associated_mul_unit_right _ _ (isUnit_of_near (by simpa using (le_of_tendsto' t.norm fun n => (key n).1).trans_lt one_half_lt_one))⟩

open scoped TensorProduct in
theorem exists_tensor {Z A B C : Type} [CommRing Z] [CommRing A] [CommRing B] [CommRing C] [Algebra Z A] [Algebra Z B] (f : A →+* C) (g : B →+* C)
    (h : ∀ z : Z, g (algebraMap _ _ z) = f (algebraMap _ _ z)) : ∃ Ψ : A ⊗[Z] B →+* C, (∀ a, Ψ (a ⊗ₜ 1) = f a) ∧ ∀ b, Ψ (1 ⊗ₜ b) = g b :=
  let := (f.comp (algebraMap Z A)).toAlgebra
  ⟨(Algebra.TensorProduct.productMap (R := Z) ⟨f, fun _ => rfl⟩ ⟨g, h⟩).toRingHom, by simp, by simp⟩

variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {σ : Emb p K} {J : Ivl} {n : ℤ} {r : IntegersTensorAinf K}

def fz (n : ℤ) : Fl p →+* Fl p := (frobeniusEquiv (Fl p) p ^ n : RingAut _).toRingHom
def fA (n : ℤ) : Ainf p →ₐ[ℤ_[p]] Ainf p := ⟨WittVector.map (fz n), wittVector_map_padicInt _⟩

theorem fz_add (m n) (x : Fl p) : fz (m + n) x = fz m (fz n x) := by rw [fz, zpow_add]; rfl
theorem fz_σF (n g) (x : Fl p) : σF g (fz n x) = fz n (σF g x) :=
  RingEquiv.congr_fun (Commute.zpow_right (a := tiltGaloisAction g) (b := frobeniusEquiv (Fl p) p) (RingEquiv.ext fun x => map_pow (tiltGaloisAction g) x p) n) x
theorem ainfFrobenius_add (m n) (x : Ainf p) : fA (m + n) x = fA m (fA n x) := WittVector.ext fun _ => fz_add ..
theorem fA_teichmuller (n) (x : Fl p) : fA n (tm x) = tm (fz n x) := WittVector.map_teichmuller ..
theorem phi_pow_apply_eq_fA (n : ℕ) (x : Ainf p) : (φA ^ n) x = fA n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, AlgHom.mul_apply, ih, Nat.cast_succ, ainfFrobenius_add]; rfl

theorem tiltNorm_galois (g) (x : Fl p) : nF (σF g x) = nF x := by rw [nF, untilt_σF]; exact norm_σC _ _
theorem tiltNorm_frobenius_zpow (n : ℤ) (x : Fl p) : nF (fz n x) = nF x ^ (p : ℝ) ^ (n : ℝ) := by
  obtain ⟨w, rfl⟩ := deg_surjective (p := p) n
  rw [Real.rpow_intCast, ← norm_algebraMap_tilt x, ← norm_weil_smul, weil_smul_algebraMap_tilt, norm_algebraMap_tilt, tiltNorm_galois]; rfl

def cst : Qp p →+* Per p ℂ_[p] := (algebraMap ℂ_[p] _).comp (algebraMap _ _)

theorem norm_cst (a : Qp p) : ‖Per.res J (cst a)‖ = ‖a‖ := by rw [cst, RingHom.comp_apply, AlgHom.commutes, Ann.norm_algebraMap, norm_algebraMap']
theorem smul_cst (w : Weil p) (a : Qp p) : w • cst a = cst a := by rw [cst, RingHom.comp_apply, smul_algebraMap]
theorem inf_tm' (x : Fl p) : Per.inf ℂ_[p] (tm x) = Per.tch _ (algebraMap _ _ x) :=
  Per.res_injective (.pure 0) (by rw [Per.res_inf, inf_teichmuller, Per.period_res_teichmuller, Ann.wb_teichmuller])

theorem inf_fin {a : Ainf p} (h : a ∈ wittFin p) {u : Qp p} (hu : u ∈ Unr p) (e : (θ p a : ℂ_[p]) = u) : Per.inf ℂ_[p] a = cst u := by
  rw [theta_inj h (lifts ⟨u, hu⟩).frob (e.trans (lifts ⟨u, hu⟩).theta.symm)]
  exact Per.res_injective (.pure 0) (by rw [Per.res_inf, Ann.wb_inf_lift]; exact (AlgHom.commutes _ _).symm)

def ofO : OE K →+* K := (OE K).val.toRingHom.codRestrict K fun a => a.2.1

variable (σ n) in
theorem exists_Ψ : ∃ Ψ : IntegersTensorAinf K →+* Per p ℂ_[p], (∀ a, Ψ (al a) = cst (σ (ofO a))) ∧ ∀ b, Ψ (iT K b) = Per.inf _ (fA (-n) b) :=
  exists_tensor (cst.comp (σ.toRingHom.comp ofO)) ((Per.inf _).comp (fA (-n)).toRingHom) fun z : ℤ_[p] => by
    change Per.inf _ (fA _ _) = cst (σ (algebraMap ℚ_[p] K z))
    rw [AlgHom.commutes, σ.commutes]
    refine inf_fin (Subalgebra.algebraMap_mem _ z) (Subalgebra.algebraMap_mem (Algebra.adjoin ℤ_[p] (digits p)) z) ?_
    rw [← O.thetaEmbedding_ainfInclusion K.val, show iT K (algebraMap _ _ z) = al (algebraMap _ _ z) from AlgHom.commutes _ z, LocalCoefficients.Gal.thS_al]; rfl

variable (σ n) in
def Ψ : IntegersTensorAinf K →+* Per p ℂ_[p] := (exists_Ψ σ n).choose
theorem psi_scalar₂ (a) : Ψ σ n (al a) = cst (σ (ofO a)) := (exists_Ψ σ n).choose_spec.1 a
theorem psi_ofAinf (b) : Ψ σ n (iT K b) = Per.inf _ (fA (-n) b) := (exists_Ψ σ n).choose_spec.2 b
theorem psi_teichmuller (x) : Ψ σ n (iT K (tm x)) = Per.tch _ (algebraMap _ _ (fz (-n) x)) := by rw [psi_ofAinf, fA_teichmuller, inf_tm']

theorem Ψ_ext (F : IntegersTensorAinf K →+* Per p ℂ_[p]) (h : ∀ a, F (al a) = cst (σ (ofO a))) (k : ∀ b, F (iT K b) = Per.inf _ (fA (-n) b)) (r) : F r = Ψ σ n r :=
  RingHom.congr_fun (O.T_ext (fun a => (h a).trans (psi_scalar₂ a).symm) fun b => (k b).trans (psi_ofAinf b).symm) r

theorem Ψ_Fr (f : ℕ) (r) : Ψ σ n (Fr f r) = Ψ σ (n - f) r :=
  Ψ_ext ((Ψ σ n).comp (Fr f)) (fun a => by rw [RingHom.comp_apply, LocalCoefficients.Gal.coefficientFrobeniusPow_al, psi_scalar₂])
    (fun b => (psi_ofAinf ((φA ^ f) b)).trans (by rw [phi_pow_apply_eq_fA, ← ainfFrobenius_add, neg_sub, neg_add_eq_sub])) r

theorem galois_scalar (g) (a : OE K) : sT g (al a) = al a := O.cmap_algebraMap_TO _ _
theorem galois_ofAinf (g) (b) : sT g (iT K b) = iT K (σA g b) := rfl

theorem smul_Ψ (w : Weil p) (r) : w • Ψ σ n r = Ψ σ (n - deg w) (sT (gal w) r) := by
  refine RingHom.congr_fun (O.T_ext (f := (MulSemiringAction.toRingHom _ _ w).comp (Ψ σ n)) (g := (Ψ σ _).comp (sT (gal w))) (fun a => ?_) fun b => ?_) r <;>
    simp only [RingHom.comp_apply, MulSemiringAction.toRingHom_apply, LocalCoefficients.Gal.algebraMap_eq_al, galois_scalar, galois_ofAinf, psi_scalar₂, psi_ofAinf, smul_cst, Per.smul_inf]
  refine congrArg _ (WittVector.ext fun i => ?_)
  change σF (gal w) (fz (deg w) (fz (-n) (b.coeff i))) = fz _ (σF (gal w) (b.coeff i))
  rw [← fz_add, fz_σF, neg_sub, sub_eq_add_neg]

theorem ind {P : IntegersTensorAinf K → Prop} (mul : ∀ a b, P (al a * iT K b)) (add : ∀ x y, P x → P y → P (x + y)) (r) : P r :=
  TensorProduct.induction_on r (by simpa using mul 0 0) (fun a b => O.tmul_eq a b ▸ mul a b) add

theorem norm_Ψ (r) : ‖Per.res J (Ψ σ n r)‖ ≤ 1 := by
  induction r using ind with
  | add x y a b => rw [map_add, map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  | mul a b => grw [map_mul, map_mul, norm_mul_le, psi_scalar₂, norm_cst, psi_ofAinf, Per.res_inf, Ann.norm_inf_le, O.norm_embedding_eq₂, mul_one]; exact a.2.2

variable (σ) in
def RadiiOfType : Set ℤ := {n | ∃ g : Weil p, deg g = n ∧ ∀ x : K, gal g x = σ x}

theorem mem_radiiOfType {g : Weil p} (h : ∀ x : K, gal g x = σ x) : n ∈ RadiiOfType σ ↔ ∃ w : weil K, deg (g * w.1) = n :=
  ⟨fun ⟨v, e, k⟩ => ⟨⟨g⁻¹ * v, fun x => show gal (g⁻¹ * v) x = x by simp [k, ← h]⟩, by simpa using e⟩,
    fun ⟨w, e⟩ => ⟨_, e, fun x => (congrArg (gal g) (w.2 x)).trans (h x)⟩⟩

def rd : IntegersTensorAinf K →+* Fl p := (PadicHodge.red (jS K.val)).toRingHom
theorem rd_iT_eq_c0 (b) : rd (iT K b) = c0 b := O.reduction_ainfInclusion ..
theorem reduction_teichmuller₂ (x) : rd (iT K (tm x)) = x := O.reduction_ainfInclusion ..
theorem rd_al_eq_jS (a : OE K) : rd (al a) = jS K.val a := O.red_aT ..

theorem near (h : rd r = 0) : ∃ c < 1, ∀ J, ∀ n ∈ RadiiOfType σ, ‖Per.res J (Ψ σ n r)‖ ≤ c := by
  let N : Ideal (IntegersTensorAinf K) :=
    { carrier := {r | ∃ c < 1, ∀ J, ∀ n ∈ RadiiOfType σ, ‖Per.res J (Ψ σ n r)‖ ≤ c}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c, c1, a⟩ ⟨d, d1, b⟩ => ⟨_, max_lt c1 d1, fun J n h => by grw [map_add, map_add, IsUltrametricDist.norm_add_le_max, a J n h, b J n h]⟩
      smul_mem' := fun x _ ⟨c, c1, a⟩ => ⟨c, c1, fun J n h => by grw [smul_eq_mul, map_mul, map_mul, norm_mul_le, norm_Ψ x, one_mul, a J n h]⟩ }
  have key (a : OE K) : al a - iT K (tm (rd (al a))) ∈ N := by
    obtain ⟨t, ht, lt⟩ := exists_teich a.2.2
    obtain ⟨x, hx, e⟩ := exists_untilt_per ht
    rw [rd_al_eq_jS, O.jS_eq_pi0_of_norm_sub_untilt_lt_one K.val a x (by rw [← norm_algebraMap' ℂ_[p], map_sub] at lt; rwa [e]), O.residueProj_eq_self hx]
    refine ⟨_, lt, ?_⟩
    rintro J _ ⟨g, rfl, hg⟩
    have : σF (gal g) (fz (deg g) x) = x := tiltGaloisFrobeniusAction_per g hx
    rw [map_sub, psi_scalar₂, psi_ofAinf, fA_teichmuller, ← this, fz_σF, ← fz_add, neg_add_cancel, inf_fin (a := tm (fz 0 (σF (gal g) x))) (teichmuller_mem_wittFin (per_map (σF (gal g)) hx))
      (Algebra.subset_adjoin (R := ℤ_[p]) (s := digits p) (per_map (gal g) ht)), ← hg, ← map_sub, ← map_sub, norm_cst]
    · exact (spectralNorm_eq_of_equiv _ _).ge
    · rw [theta_teichmuller_eq_untilt₂, ← σC_coe, ← e]; exact congrArg Subtype.val (untilt_σF _ x)
  obtain ⟨b, e, m⟩ : ∃ b, c0 b = rd r ∧ r - iT K b ∈ N := by
    clear h
    induction r using ind with
    | mul a b => exact ⟨tm (rd (al a)) * b, by rw [map_mul, map_mul, coeffZero_teichmuller, rd_iT_eq_c0], by rw [map_mul, ← sub_mul]; exact N.mul_mem_right _ (key a)⟩
    | add x y a b =>
      obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := And.intro a b
      exact ⟨a + b, by rw [map_add, map_add, a1, b1], by rw [map_add, add_sub_add_comm]; exact N.add_mem a2 b2⟩
  suffices k : iT K p ∈ N from show r ∈ N from sub_add_cancel r (iT K b) ▸ N.add_mem m (N.mem_of_dvd (map_dvd (iT K) (Tilt.p_dvd_iff.2 (e.trans h))) k)
  refine ⟨‖(p : ℂ_[p])‖, Tilt.np.trans_lt prime_inv_lt_one, fun J n _ => ?_⟩
  simpa only [map_natCast] using Ann.norm_algebraMap_le (p := p) (J := J) (p : ℂ_[p])

theorem isUnit_Ψ (hn : n ∈ RadiiOfType σ) (h : IsUnit (rd r)) : IsUnit (Per.res J (Ψ σ n r)) := by
  obtain ⟨y, e⟩ := h.exists_right_inv
  obtain ⟨c, c1, k⟩ := near (σ := σ) (r := r * iT K (tm y) - 1) (by rw [map_sub, map_mul, reduction_teichmuller₂, e, map_one, sub_self])
  simp only [map_sub, map_mul, map_one] at k
  exact isUnit_of_mul_isUnit_left (isUnit_of_near ((k J n hn).trans_lt c1))

namespace Point
variable (X : Point K)

theorem norm_ϖ : ‖σ (ofO X.ϖ)‖ = ‖X.ϖ.1‖ := O.norm_embedding_eq₂ ..
theorem ϖ_ne : σ (ofO X.ϖ) ≠ 0 := by rw [← norm_ne_zero_iff, norm_ϖ, norm_ne_zero_iff]; exact X.unif.2.1
theorem f_pos : 0 < (X.f : ℤ) := X.deg_eq ▸ X.isFrob.1
theorem le_q : p ≤ p ^ X.f := Nat.le_self_pow (mod_cast X.f_pos.ne') _

variable (σ n) in
def factor : Factor p n where
  c := (σ (ofO X.ϖ))⁻¹
  y := algebraMap _ _ (fz (-n) (O.xS X.ϖ K.val))
  lt := by rw [norm_algebraMap_tilt, tiltNorm_frobenius_zpow, O.tiltNorm_uniformizerFlat]; exact Real.rpow_lt_one (norm_nonneg _) X.unif.2.2.1 (rad_pos _)
  eq := by
    rw [norm_algebraMap_tilt, tiltNorm_frobenius_zpow, O.tiltNorm_uniformizerFlat, ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_add Tilt.p_pos, norm_inv, norm_ϖ]
    simp [X.unif.2.1]

theorem assoc_xi (hn : n ∈ RadiiOfType σ) : Associated ((X.factor σ n).d ℂ_[p]) (Ψ σ n (O.xiEmbedding X.ϖ K.val)) := by
  have e : Ψ σ n (O.eps (jS K.val)) = 1 := Per.res_injective (.pure 0) <|
    (isUnit_Ψ hn (r := O.eps (jS K.val)) (by simp [rd, O.red_eps])).mul_left_cancel (by simp only [← map_mul, (O.eps_idem (jS K.val)).eq, mul_one])
  refine (associated_unit_mul_right _ _ ((X.ϖ_ne (σ := σ)).isUnit.map cst)).trans (.of_eq ?_)
  simp only [O.xiEmbedding, map_add, map_sub, map_mul, map_one, e, LocalCoefficients.Gal.algebraMap_eq_al, psi_scalar₂, psi_teichmuller, Factor.d, Factor.u, factor, zpow_one, Algebra.smul_def]
  change _ * (1 - cst _ * _) = _
  rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ X.ϖ_ne, map_one]; ring

theorem dvd_Ψ (hn : n ∈ RadiiOfType σ) (h : thS K.val r = 0) : (X.factor σ n).d ℂ_[p] ∣ Ψ σ n r :=
  (X.assoc_xi hn).dvd.trans (map_dvd _ ((O.thetaEmbedding_eq_zero_iff_dvd X.unif _ _).1 h))

theorem assoc_Ψ (hn : n ∈ RadiiOfType σ) (h : thS K.val r = 0) (k : nF (rd r) = ‖X.ϖ.1‖) :
    Associated (Per.res J ((X.factor σ n).d ℂ_[p])) (Per.res J (Ψ σ n r)) := by
  obtain ⟨c, rfl⟩ := (O.thetaEmbedding_eq_zero_iff_dvd X.unif _ _).1 h
  rw [map_mul, fl1.mul, show rd (O.xiEmbedding _ _) = _ from O.reduction_xiEmbedding X.unif _ _, if_pos rfl, fl1.neg, O.tiltNorm_uniformizerFlat,
    mul_eq_left₀ (norm_ne_zero_iff.2 X.unif.2.1)] at k
  rw [map_mul, map_mul]
  exact ((X.assoc_xi hn).map _).trans (associated_mul_unit_right _ _ (isUnit_Ψ hn ((integerTilt_isUnit_iff_tiltNorm_eq_one _).2 k)))

theorem tiltNorm_reduction_generator (p2 : p ≠ 2) : nF (rd X.Z) ^ (p ^ X.f - 1) = ‖X.ϖ.1‖ ∧ 0 < nF (rd X.Z) ∧ nF (rd X.Z) < 1 := by
  have q : 1 < p ^ X.f - 1 := by have := X.le_q; have := hp.1.two_le; omega
  have e : ‖thS K.val X.Z‖ ^ (p ^ X.f - 1) = ‖X.ϖ.1‖ := by
    rw [← norm_pow, ← map_pow, eq_neg_of_add_eq_zero_right ((map_add _ _ _).symm.trans X.theta), norm_neg, LocalCoefficients.Gal.thS_al]
    exact norm_algebraMap' ℂ_[p] X.ϖ.1
  have h0 : 0 < ‖thS K.val X.Z‖ := (norm_nonneg _).lt_of_ne' (ne_zero_pow (by omega) (e.trans_ne (norm_ne_zero_iff.2 X.unif.2.1)))
  have h1 := (pow_lt_one_iff_of_nonneg h0.le (by omega)).1 (e.trans_lt X.unif.2.2.1)
  suffices nF (rd X.Z) = ‖thS K.val X.Z‖ from this ▸ ⟨e, h0, h1⟩
  obtain ⟨c, hc⟩ := O.th_lift X.unif K.val X.Z
  have lt : ‖-(O.sO K.val X.ϖ * thS K.val c)‖ < ‖thS K.val X.Z‖ := by
    grw [norm_neg, norm_mul, O.norm_thetaEmbedding_le_one K.val c, O.norm_embedding_integer, mul_one, ← e]; exact pow_lt_self_of_lt_one₀ h0 h1 q
  rw [← max_eq_left lt.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne', hc, add_neg_cancel_right]; rfl

theorem mem_radiiOfType_iff_exists_sub (hn : n ∈ RadiiOfType σ) {m} : m ∈ RadiiOfType σ ↔ ∃ k : ℤ, n - k * X.f = m := by
  obtain ⟨g, rfl, h⟩ := hn
  rw [mem_radiiOfType h, ← X.deg_eq]
  exact ⟨fun ⟨w, e⟩ => (X.isFrob.2 w).elim fun k h => ⟨-k, by rw [← e, deg_mul, h]; ring⟩, fun ⟨k, e⟩ => ⟨X.Φ ^ (-k), by simp [← e]; ring⟩⟩

variable (σ n)
def z (k : ℤ) : Per p ℂ_[p] := Ψ σ (n - k * X.f) X.Z
def seq (k : ℕ) : Per p ℂ_[p] := cst (σ (ofO X.ϖ))⁻¹ ^ k * X.z σ n k
variable {σ n}

theorem z_succ (k) : X.z σ n (k + 1) = Ψ σ (n - k * X.f) (Fr X.f X.Z) := by rw [Ψ_Fr, z, add_one_mul, sub_sub]
theorem z_succ' (k) : X.z σ n (k + 1) = (cst (σ (ofO X.ϖ)) + X.z σ n k ^ (p ^ X.f - 1)) * X.z σ n k := by
  rw [z_succ, X.frob, map_mul, map_add, map_pow, psi_scalar₂, z]
theorem cst_inv : cst (σ (ofO X.ϖ)) * cst (σ (ofO X.ϖ))⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ X.ϖ_ne, map_one]

variable (σ) in
theorem z_near : ∃ c < 1, ∀ J, ∀ n ∈ RadiiOfType σ, ‖Per.res J (Ψ σ n X.Z) - Ann.tch _ J (algebraMap _ _ (fz (-n) (rd X.Z)))‖ ≤ c := by
  simpa only [map_sub, psi_teichmuller, Per.period_res_teichmuller] using near (σ := σ) (r := X.Z - iT K (tm (rd X.Z))) (by rw [map_sub, reduction_teichmuller₂, sub_self])

variable (p2 : p ≠ 2) (hn : n ∈ RadiiOfType σ)
include p2

variable (σ) in
theorem z_unit (J) : ∀ᶠ n in atTop, n ∈ RadiiOfType σ → IsUnit (Per.res J (Ψ σ n X.Z)) := by
  obtain ⟨c, c1, h⟩ := X.z_near σ
  let y (n : ℤ) : Cfl p := algebraMap _ _ (fz (-n) (rd X.Z))
  have t : Tendsto (fun n => ‖(y n)⁻¹‖) atTop (𝓝 1) := by
    simpa [y, tiltNorm_frobenius_zpow] using (tendsto_const_nhds.rpow ((tendsto_rpow_atBot_of_base_gt_one _ (one_lt_p (p := p))).comp
      (tendsto_neg_atTop_atBot.comp tendsto_intCast_atTop_atTop)) (.inl (X.tiltNorm_reduction_generator p2).2.1.ne')).inv₀ (by simp)
  have t' : Tendsto (fun n => gw J (y n)⁻¹ * c) atTop _ := ((t.rpow_const (.inl one_ne_zero)).max (t.rpow_const (.inl one_ne_zero))).mul_const c
  filter_upwards [t.eventually_ne one_ne_zero, t'.eventually_lt_const (u := 1) (by simpa)] with n y0 lt hn
  refine isUnit_of_mul_isUnit_right (x := Ann.tch _ J (y n)⁻¹) (isUnit_of_near (lt_of_le_of_lt ?_ lt))
  rw [← map_one (Ann.tch ℂ_[p] J), ← inv_mul_cancel₀ (a := y n) (by simpa using y0), map_mul, ← mul_sub]
  exact norm_mul_le_of_le (Ann.norm_teichmuller_le_gw _) (h J n hn)

include hn

theorem z_null (J) : Tendsto (fun k : ℕ => Per.res J (X.z σ n k)) atTop (𝓝 0) := by
  obtain ⟨c, c1, h⟩ := X.z_near σ
  have lt {a : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) s := Real.rpow_lt_one a0 a1 (rad_pos (p := p) s)
  have y1 : ‖algebraMap _ (Cfl p) (fz (-n) (rd X.Z))‖ < 1 := by rw [norm_algebraMap_tilt, tiltNorm_frobenius_zpow]; exact lt (norm_nonneg _) (X.tiltNorm_reduction_generator p2).2.2 _
  have z1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((h J n hn).trans_lt c1)
    ((Ann.norm_teichmuller_le_gw _).trans_lt (max_lt (lt (norm_nonneg _) y1 _) (lt (norm_nonneg _) y1 _))))
  rw [sub_add_cancel] at z1
  obtain ⟨ρ, r1, a, b⟩ : ∃ ρ < 1, ‖Per.res J (Ψ σ n X.Z)‖ ≤ ρ ∧ ‖X.ϖ.1‖ ≤ ρ := ⟨_, max_lt z1 X.unif.2.2.1, le_max_left .., le_max_right ..⟩
  have r0 := (norm_nonneg _).trans b
  have q : 0 < p ^ X.f - 1 := Nat.sub_pos_of_lt (hp.1.one_lt.trans_le X.le_q)
  refine squeeze_zero_norm (fun k => ?_) ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1))
  induction k with
  | zero => simpa [z] using a
  | succ k ih =>
    rw [Nat.cast_succ, z_succ', map_mul, pow_succ' ρ, map_add]
    refine norm_mul_le_of_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_cst, norm_ϖ]) ?_)) ih
    grw [map_pow, norm_pow_le' _ q, ih, ← pow_mul, pow_le_of_le_one r0 r1.le (by positivity)]

theorem exists_lim : ∃ l, Tendsto (X.seq σ n) atTop (𝓝 l) ∧ Splits (RadiiOfType σ) (X.factor σ) l := by
  have q : p ^ X.f - 1 ≠ 0 := Nat.sub_ne_zero_of_lt (hp.1.one_lt.trans_le X.le_q)
  have H J := exists_prod (u := fun k => Per.res J (X.seq σ n k)) (e := fun k => Per.res J (cst (σ (ofO X.ϖ))⁻¹ * X.z σ n k ^ (p ^ X.f - 1)))
    (by simpa only [map_mul, map_pow, zero_pow q, mul_zero] using ((X.z_null p2 hn J).pow (p ^ X.f - 1)).const_mul _) fun k => by
      rw [← map_one (Per.res J), ← map_add, ← map_mul, seq, seq, Nat.cast_succ, z_succ', ← X.cst_inv (σ := σ)]
      exact congrArg _ (by ring)
  choose _ L t _ using fun J => (H J).exists
  obtain ⟨l, hl⟩ := Per.exists_of_compatible L fun J J' le =>
    tendsto_nhds_unique ((((Ann.continuous_res le).tendsto _).comp (t J)).congr fun _ => Ann.res_res ..) (t J')
  simp only [← hl] at t
  refine ⟨l, tendsto_iff.2 t, fun J => ?_⟩
  have f0 := X.f_pos
  have ty k := (X.mem_radiiOfType_iff_exists_sub hn).2 ⟨k, rfl⟩
  have t1 : Tendsto (fun k : ℤ => n - k * X.f) atBot atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_mul_const' f0))
  have t2 : Tendsto (fun k : ℕ => n - k * X.f) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const' f0))
  obtain ⟨a, a0, au, aJ⟩ := ((eventually_le_atBot 0).and (t1.eventually ((X.z_unit σ p2 J).and (eventually_ge_atTop ⌊J.snd⌋)))).exists
  obtain ⟨b, ⟨L, tL, as⟩, bJ⟩ := ((H J).and (t2.eventually_lt_atBot ⌈J.fst⌉)).exists
  refine ⟨(Finset.Ico a b).image (n - · * X.f), fun m h => ?_, ?_⟩
  · have h1 := Int.ceil_le.2 h.1; have h2 := Int.le_floor.2 h.2
    rw [X.mem_radiiOfType_iff_exists_sub hn, Finset.mem_image]
    exact exists_congr fun k => and_iff_right_of_imp fun e => Finset.mem_Ico.2 ⟨by nlinarith, by nlinarith⟩
  rw [tendsto_nhds_unique tL (t J), seq, map_mul] at as
  rw [Finset.prod_image fun _ _ _ _ e => mul_right_cancel₀ f0.ne' (sub_right_injective e)]
  refine .trans ?_ ((associated_unit_mul_right _ _ (((X.ϖ_ne.isUnit.inv.map cst).pow b).map _)).trans as)
  have le : a ≤ b := by omega
  generalize (b : ℤ) = k at le
  induction k, le using Int.le_induction with
  | base => rw [Finset.Ico_self]; exact (associated_one_iff_isUnit.2 (au (ty a))).symm
  | succ k le ih =>
    rw [← Finset.insert_Ico_right_eq_Ico_add_one le, Finset.prod_insert (by simp), z_succ, X.frob, map_mul, map_mul]
    refine (X.assoc_Ψ (ty k) X.theta ?_).mul_mul ih
    rw [map_add, rd_al_eq_jS, O.J_small _ X.unif.2.2.1, zero_add, ← norm_algebraMap_tilt, map_pow, map_pow, norm_pow, norm_algebraMap_tilt, (X.tiltNorm_reduction_generator p2).1]

theorem smul_lim {l} (t : Tendsto (X.seq σ n) atTop (𝓝 l)) (w : weil K) : w.1 • l = cst (σ (recip w)) * l := by
  have key {w : Weil p} (j : ℕ) (d : deg w = j * X.f) {a r} (e : sT (gal w) (Fr X.f X.Z) = al a * Fr X.f X.Z + Fr X.f X.Z ^ 2 * r) :
      w • l = cst (σ (ofO X.ϖ)) ^ j * (cst (σ (ofO a)) + 0) * l := by
    have t := (tendsto_add_atTop_iff_nat 1).2 t
    have t0 : Tendsto (fun k : ℕ => X.z σ n (k + 1) * Ψ σ (n - k * X.f) r) atTop (𝓝 0) := tendsto_iff.2 fun J => by
      simp only [map_mul, map_zero]
      exact ((tendsto_add_atTop_iff_nat 1).2 (X.z_null p2 hn J)).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨1, fun _ => norm_Ψ _⟩)
    refine tendsto_nhds_unique (t.const_smul w) (((tendsto_add_atTop_iff_nat j).2 (((t0.const_add _).const_mul _).mul t)).congr fun k => ?_)
    simp only [seq, Nat.cast_add, Nat.cast_one, z_succ, smul_mul', smul_pow', smul_cst, smul_Ψ, e, d, sub_sub, ← add_mul, map_add, map_mul, map_pow, psi_scalar₂]
    refine .trans ?_ (one_mul _)
    rw [← one_pow (M := Per p ℂ_[p]) j, ← X.cst_inv (σ := σ)]; ring
  let S : Subgroup (weil K) :=
    { carrier := {w | w.1 • l = cst (σ (recip w)) * l}
      one_mem' := by simp
      mul_mem' (a : _ = _) (b : _ = _) := by simp [mul_smul, a, b, smul_cst]; ring
      inv_mem' {w} (a : _ = _) := inv_smul_eq_iff.2 (by rw [smul_mul', a, smul_cst, ← mul_assoc, ← map_mul]; simp) }
  have hI (w : weil K) (d : deg w.1 = 0) : w ∈ S :=
    let ⟨a, r, e, h, _⟩ := X.act w; (key 0 (by simpa) e).trans (by rw [h d, pow_zero, one_mul, add_zero]; rfl)
  have hΦ : X.Φ ∈ S :=
    let ⟨a, r, e, _, h⟩ := X.act X.Φ; (key 1 (by simp [X.deg_eq]) e).trans (by simp only [h rfl, X.recip_eq, map_one, add_zero, mul_one, pow_one]; rfl)
  obtain ⟨k, e⟩ := X.isFrob.2 w
  exact (S.mul_mem_cancel_right (S.zpow_mem hΦ (-k))).1 (hI _ (by simp [e]; ring))

end Point
end ArtinSoluble.L.Blk.Div
