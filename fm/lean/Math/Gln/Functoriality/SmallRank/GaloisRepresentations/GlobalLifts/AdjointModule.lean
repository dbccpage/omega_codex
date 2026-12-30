import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.ExtendingHomomorphisms
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Module
open PolarisedDeformation (integralCyclotomicChar Ad)
open TotallyRealModularity.KhareWintenbergerLifts

noncomputable section
namespace TotallyRealModularity.TraceZeroAdjoint
variable {k : Type} [Field k]

lemma trace_conj_GL2 (M : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) : (M.val * X * M⁻¹.val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
lemma tr_cn' (M : GL (Fin 2) k) (X : Matrix (Fin 2) (Fin 2) k) : (M⁻¹.val * X * M.val).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
lemma mem_ker_traceLinearMap {X : Matrix (Fin 2) (Fin 2) k} : X ∈ LinearMap.ker (Matrix.traceLinearMap (Fin 2) k k) ↔ X.trace = 0 := by
  rw [LinearMap.mem_ker, Matrix.traceLinearMap_apply]

def cn (M : GL (Fin 2) k) : M0 k ≃ₗ[k] M0 k where
  toFun X := ⟨M.val * X.1 * M⁻¹.val, mem_ker_traceLinearMap.2 ((trace_conj_GL2 M _).trans (mem_ker_traceLinearMap.1 X.2))⟩
  invFun X := ⟨M⁻¹.val * X.1 * M.val, mem_ker_traceLinearMap.2 ((tr_cn' M _).trans (mem_ker_traceLinearMap.1 X.2))⟩
  map_add' X Y := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' c X := Subtype.ext (by simp)
  left_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
  right_inv X := Subtype.ext (by simp [Matrix.mul_assoc])
lemma cn_coe_eq_conj (M : GL (Fin 2) k) (X : M0 k) : (cn M X).1 = M.val * X.1 * M⁻¹.val := rfl
lemma conjAction_mul₂ (M N : GL (Fin 2) k) : cn (M * N) = cn M * cn N := by
  ext1 X; apply Subtype.ext
  show (cn (M * N) X).1 = (cn M (cn N X)).1
  simp [cn_coe_eq_conj, Matrix.mul_assoc]
lemma conjAction_one₂ : cn (1 : GL (Fin 2) k) = 1 := by
  ext1 X; apply Subtype.ext
  show (cn 1 X).1 = X.1
  simp [cn_coe_eq_conj]

def TraceForm₂ (k : Type) [Field k] : M0 k →ₗ[k] M0 k →ₗ[k] k := LinearMap.mk₂ k (fun X Y => (X.1 * Y.1).trace)
  (fun X X' Y => by simp [Matrix.add_mul]) (fun c X Y => by simp)
  (fun X Y Y' => by simp [Matrix.mul_add]) (fun c X Y => by simp)
lemma traceForm_apply₃ (X Y : M0 k) : TraceForm₂ k X Y = (X.1 * Y.1).trace := rfl

lemma nd (h2 : (2 : k) ≠ 0) {X : M0 k} (h : ∀ Y : M0 k, TraceForm₂ k X Y = 0) : X = 0 := by
  apply Subtype.ext
  refine PolarisedDeformation.df3.eq_zero_of_forall_trace_mul_eq_zero fun Y => ?_
  have hY : (Y - (Y.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) k)).trace = 0 := by
    simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one]
    field_simp
    ring
  have := h ⟨_, mem_ker_traceLinearMap.2 hY⟩
  rw [traceForm_apply₃] at this
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    mem_ker_traceLinearMap.1 X.2, smul_zero, sub_zero] at this
  exact this

lemma m_tr {M : Matrix (Fin 2) (Fin 2) k} (h : M * M = 1) (hd : M.det = -1) : M.trace = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.trace_fin_two]
  have : (M 0 0 + M 1 1) ^ 2 = 0 := by grind
  exact pow_eq_zero_iff (two_ne_zero) |>.1 this

lemma rng_key {M X : Matrix (Fin 2) (Fin 2) k} (h : M * M = 1) (hd : M.det = -1) (hX : X.trace = 0) :
    X + M * X * M = (X * M).trace • M := by
  have ht := m_tr h hd
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  rw [Matrix.trace_fin_two] at ht hX
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> grind

lemma fr3 : finrank k (M0 k) = 3 := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.traceLinearMap (Fin 2) k k)
  have hs : LinearMap.range (Matrix.traceLinearMap (Fin 2) k k) = ⊤ := LinearMap.range_eq_top.2 fun x =>
    ⟨Matrix.single 0 0 x, by simp [Matrix.traceLinearMap_apply]⟩
  have h4 : finrank k (Matrix (Fin 2) (Fin 2) k) = 4 := by simp [Module.finrank_matrix]
  rw [hs, finrank_top, h4, finrank_self] at h
  show finrank k (LinearMap.ker _) = 3
  omega

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}

open Classical in
def residualRepFiniteField (hE : FiniteDimensional ℚ_[l] E) (ho : Over E (Gal F) ρb) : Rep 2 (PolarisedDeformation.df3.kF E hE) := fun g =>
  if hg : g ∈ Gal F then
    ⟨Matrix.of fun i j => ⟨(ρb g).val i j, ho.2.2 g hg i j⟩,
     Matrix.of fun i j => ⟨(ρb g⁻¹).val i j, ho.2.2 _ ((Gal F).inv_mem hg) i j⟩,
     PolarisedDeformation.df3.sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g).val * (ρb g⁻¹).val = 1
       rw [← Units.val_mul, ← ho.1 _ hg _ ((Gal F).inv_mem hg), mul_inv_cancel, ho.1.one]; rfl),
     PolarisedDeformation.df3.sub_ext (by
       rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
       show (ρb g⁻¹).val * (ρb g).val = 1
       rw [← Units.val_mul, ← ho.1 _ ((Gal F).inv_mem hg) _ hg, inv_mul_cancel, ho.1.one]; rfl)⟩
  else 1

theorem ad_ne (hE : FiniteDimensional ℚ_[l] E) (ho : Over E (Gal F) ρb) : Nonempty (Ad E F F ρb) := by
  classical
  let K := PolarisedDeformation.df3.kF E hE
  let ρ : Rep 2 K := residualRepFiniteField hE ho
  have hρ : ∀ g ∈ Gal F, push K.subtype ρ g = ρb g := fun g hg => by
    apply Units.ext
    simp only [push, ρ, residualRepFiniteField, dif_pos hg]
    rfl
  let e : G → K := fun g => ⟨rs E (integralCyclotomicChar E g), RingHom.mem_range.2 ⟨_, rfl⟩⟩
  have hne : ∀ g, e g ≠ 0 := fun g h => by
    have h0 : rs E (integralCyclotomicChar E g) = 0 := congrArg Subtype.val h
    have h1 : rs E (integralCyclotomicChar E g) * rs E (integralCyclotomicChar E g⁻¹) = 1 := by
      rw [← map_mul, ← PolarisedDeformation.df3.integralCyclotomicChar_mul, mul_inv_cancel, PolarisedDeformation.df3.integralCyclotomicChar_one, map_one]
    rw [h0, zero_mul] at h1; exact zero_ne_one h1
  let ad : G → Matrix (Fin 2) (Fin 2) K ≃ₗ[K] Matrix (Fin 2) (Fin 2) K := fun g => PolarisedDeformation.df3.conjugation₂ (ρ g)
  exact ⟨{
    k := K
    ι := K.subtype
    rng := by
      ext x; constructor
      · rintro ⟨y, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    ρ := ρ
    ρ_eq := hρ
    e := e
    e_eq := fun g => rfl
    ad := ad
    ad' := fun g => (ad g).trans (LinearEquiv.smulOfNeZero K _ (e g) (hne g))
    B := LinearMap.mk₂ K (fun X Y => (X * Y).trace)
      (fun X X' Y => by rw [Matrix.add_mul, Matrix.trace_add])
      (fun c X Y => by rw [Matrix.smul_mul, Matrix.trace_smul])
      (fun X Y Y' => by rw [Matrix.mul_add, Matrix.trace_add])
      (fun c X Y => by rw [Matrix.mul_smul, Matrix.trace_smul])
    B_eq := fun _ _ => rfl
    inn := fun g hg X => rfl
    out := fun s hs hsL => absurd hs hsL
    tw := fun g _ X => rfl }⟩

variable (D : Ad E F F ρb)
def aD : G → M0 D.k ≃ₗ[D.k] M0 D.k := fun g => cn (D.ρ g)
def aD' : G → M0 D.k ≃ₗ[D.k] M0 D.k := fun g => (aD D g).trans (LinearEquiv.smulOfNeZero D.k _ (D.e g) (PolarisedDeformation.df3.e_ne D g))
lemma aD'_apply (g : G) (X : M0 D.k) : aD' D g X = D.e g • aD D g X := rfl

variable (h : KhareWintenbergerLifts.ResidualDeformationData F T E ρb)
include h

lemma rho_hom : IsHom (Gal F) D.ρ := IsHom.of_push D.ι.injective h.ovr.1 D.ρ_eq
lemma two_ne : (2 : D.k) ≠ 0 := fun h2 => by
  obtain ⟨m, hm⟩ := ((Fact.out : l.Prime).eq_two_or_odd').resolve_left h.two
  have hl : (l : D.k) = 0 := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  have e := congrArg (Nat.cast : ℕ → D.k) hm
  rw [hl] at e
  push_cast at e
  rw [h2, zero_mul, zero_add] at e
  exact one_ne_zero e.symm
lemma e_det {g : G} (hg : g ∈ Gal F) : D.e g * (D.ρ g).val.det = 1 := D.ι.injective (by
  have := h.det g hg
  rw [← D.ρ_eq g hg] at this
  rw [map_mul, map_one, D.e_eq, RingHom.map_det]
  exact this)

theorem setup : PolarisedDeformation.GreenbergWilesCohomology.Setup l F D.k (M0 D.k) (M0 D.k) (aD D) (aD' D) (TraceForm₂ D.k) T where
  prime := Fact.out
  tr := h.tr
  fin := PolarisedDeformation.df4.fin_k h.fd
  char := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  fd := inferInstance
  fd' := inferInstance
  hom g hg x hx := by
    show cn (D.ρ (g * x)) = cn (D.ρ g) * cn (D.ρ x)
    rw [rho_hom D h g hg x hx, conjAction_mul₂]
  hom' g hg x hx := by
    have e1 : aD D (g * x) = aD D g * aD D x := by
      show cn (D.ρ (g * x)) = cn (D.ρ g) * cn (D.ρ x)
      rw [rho_hom D h g hg x hx, conjAction_mul₂]
    ext1 X
    show aD' D (g * x) X = aD' D g (aD' D x X)
    simp only [aD'_apply, map_smul, smul_smul, e1, PolarisedDeformation.df3.e_mul]
    rw [mul_comm (D.e x)]
    rfl
  sm := by
    obtain ⟨N, hN, hN1⟩ := h.ovr.2.1
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    show cn (D.ρ g) = 1
    rw [PolarisedDeformation.df4.ρ_one D hg (hN1 g hg hgN), conjAction_one₂]
  left m hm := nd (two_ne D h) hm
  right m' hm := nd (two_ne D h) fun Y => by
    rw [traceForm_apply₃, Matrix.trace_mul_comm, ← traceForm_apply₃]; exact hm Y
  tw g hg n hn m m' := by
    rw [aD'_apply, map_smul, PolarisedDeformation.df3.e_cyc D hn, smul_eq_mul]
    congr 1
    rw [traceForm_apply₃, traceForm_apply₃]
    show ((D.ρ g).val * m.1 * (D.ρ g)⁻¹.val * ((D.ρ g).val * m'.1 * (D.ρ g)⁻¹.val)).trace = _
    rw [show (D.ρ g).val * m.1 * (D.ρ g)⁻¹.val * ((D.ρ g).val * m'.1 * (D.ρ g)⁻¹.val) =
      (D.ρ g).val * (m.1 * m'.1) * (D.ρ g)⁻¹.val by simp [Matrix.mul_assoc], trace_conj_GL2]
  reps := h.reps
  ne := h.ne
  ell := h.ell
  unr P hP hO g hg := by
    show cn (D.ρ g) = 1
    rw [PolarisedDeformation.df4.ρ_one D hg.2 (h.unr P hP hO g hg), conjAction_one₂]

omit h in
lemma e_conj {c : G} (cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : D.e c = -1 := by
  have hl : (l : D.k) = 0 := D.ι.injective (by rw [map_natCast, map_zero, CharP.cast_eq_zero])
  have h1 : 1 ≤ l := (Fact.out : l.Prime).one_le
  rw [PolarisedDeformation.df3.e_cyc D (g := c) (n := l - 1) (fun z hz => ?_), Nat.cast_sub h1, hl, Nat.cast_one, zero_sub]
  obtain ⟨φ, hφ⟩ := cc
  apply φ.injective
  have hp : φ z ^ l = 1 := by rw [← map_pow, hz, map_one]
  have n1 : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hp (Fact.out : l.Prime).ne_zero
  rw [hφ, map_pow, ← Complex.inv_eq_conj n1]
  apply inv_eq_of_mul_eq_one_right
  rw [← pow_succ', Nat.sub_add_cancel h1, hp]

lemma rk_le {c : G} (hc : c ∈ Gal F) (cc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : PolarisedDeformation.GreenbergWilesCohomology.rk (aD D) c ≤ 1 := by
  have hsq : D.ρ c * D.ρ c = 1 := by
    rw [← rho_hom D h c hc c hc, PolarisedDeformation.df3.conj_sq cc]
    simpa using (rho_hom D h).one
  have hM : (D.ρ c).val * (D.ρ c).val = 1 := congrArg Units.val hsq
  have hd : (D.ρ c).val.det = -1 := by
    have := e_det D h hc
    rw [e_conj D cc] at this
    linear_combination -this
  have hinv : (D.ρ c)⁻¹ = D.ρ c := inv_eq_of_mul_eq_one_left hsq
  let m : M0 D.k := ⟨(D.ρ c).val, mem_ker_traceLinearMap.2 (m_tr hM hd)⟩
  have hle : LinearMap.range ((LinearMap.id : M0 D.k →ₗ[D.k] M0 D.k) + (aD D c : M0 D.k →ₗ[D.k] M0 D.k)) ≤
      Submodule.span D.k {m} := by
    rintro _ ⟨X, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨(X.1 * (D.ρ c).val).trace, Subtype.ext ?_⟩
    show (X.1 * (D.ρ c).val).trace • (D.ρ c).val = X.1 + (D.ρ c).val * X.1 * (D.ρ c)⁻¹.val
    rw [hinv]
    exact (rng_key hM hd (mem_ker_traceLinearMap.1 X.2)).symm
  exact (Submodule.finrank_mono hle).trans ((finrank_span_le_card ({m} : Set (M0 D.k))).trans (by simp))

lemma h0 : PolarisedDeformation.GreenbergWilesCohomology.H0 F (aD' D) ⊆ {0} := by
  intro m hm
  have hcomm : ∀ g ∈ Gal F ⊓ Gal (cyc l), (D.ρ g).val * m.1 = m.1 * (D.ρ g).val := fun g hg => by
    have e1 : D.e g = 1 := by
      simpa using PolarisedDeformation.df3.e_cyc D (g := g) (n := 1) (fun z hz => by
        rw [pow_one]; exact mem_Gal.1 hg.2 z (IntermediateField.subset_adjoin _ _ hz))
    have e2 := hm g hg.1
    rw [aD'_apply, e1, one_smul] at e2
    have e3 : (D.ρ g).val * m.1 * (D.ρ g)⁻¹.val = m.1 := congrArg Subtype.val e2
    conv_rhs => rw [← e3]
    rw [Matrix.mul_assoc _ _ (D.ρ g).val, Units.inv_mul, Matrix.mul_one]
  have hsp := PolarisedDeformation.df3.span_desc (by norm_num) D.ι (H := Gal F ⊓ Gal (cyc l)) (ρb := ρb) (fun g => (D.ρ g).val)
    (fun x hx y hy => h.ovr.1 x hx.1 y hy.1) h.irr (fun g hg => by rw [← D.ρ_eq g hg.1]; rfl)
  have hall : ∀ Y : Matrix (Fin 2) (Fin 2) D.k, Y * m.1 = m.1 * Y := fun Y => by
    have hY : Y ∈ Submodule.span D.k ((fun g => (D.ρ g).val) '' (Gal F ⊓ Gal (cyc l) : Subgroup G)) := hsp ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact hcomm g hg
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
    | smul a x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_of_commute_single (M := m.1) fun i j _ => hall _
  have ht := mem_ker_traceLinearMap.1 m.2
  rw [← hc] at ht
  simp at ht
  have hc0 : c = 0 := ht.resolve_left (two_ne D h)
  exact Subtype.ext (by rw [← hc, hc0]; simp)

end TotallyRealModularity.TraceZeroAdjoint
namespace TotallyRealModularity
theorem TraceZeroAdjoint.ad0 : KhareWintenbergerLifts.T.TraceZeroAdjointExists := fun _ _ E F T ρb h => by
  obtain ⟨D⟩ := TraceZeroAdjoint.ad_ne h.fd h.ovr
  exact ⟨D, TraceZeroAdjoint.aD D, TraceZeroAdjoint.aD' D, TraceZeroAdjoint.TraceForm₂ D.k, fun g _ X => rfl, TraceZeroAdjoint.setup D h, fun c hc cc => TraceZeroAdjoint.rk_le D h hc cc,
    TraceZeroAdjoint.h0 D h, TraceZeroAdjoint.fr3⟩
end TotallyRealModularity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A Module IsLocalRing TrivSqZeroExt PolarisedDeformation.df4
open PolarisedDeformation (integralCyclotomicChar Ad One Cls AreUniversalLocalLifts loI lam)
open TotallyRealModularity.KhareWintenbergerLifts

noncomputable section
namespace TotallyRealModularity.TraceZeroAdjoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {T : Finset (Ideal Zb)} {ρb : Rep 2 (kl l)}
  {D : Ad E F F ρb} [Finite D.k]

lemma ρ0_hom (h : ResidualDeformationData F T E ρb) : IsHom (Gal F) (ρ0 D) := fun x hx y hy => by
  simp only [ρ0, push]; rw [rho_hom D h x hx y hy, map_mul]
lemma residualRep_levelCoprimality (h : ResidualDeformationData F T E ρb) {H : Subgroup G} (hH : H ≤ Gal F) : Sm H (ρ0 D) :=
  smooth_of_smooth_pair h.ovr.2.1 h.ovr.2.1 fun g hg h1 _ => by
    simp only [ρ0, push]; rw [ρ_one D (hH hg) (h1 (hH hg)), map_one]
lemma ρ0_lift (h : ResidualDeformationData F T E ρb) {H : Subgroup G} (hH : H ≤ Gal F) :
    IsLift E H ρb (maximalIdeal (DualNumberObject D).R) (ρ0 D) :=
  lift_of D hH (fun x hx y hy => ρ0_hom h x (hH hx) y (hH hy)) (residualRep_levelCoprimality h hH) fun _ _ => gm_rho_gm_il D _

lemma snd_eq_zero_of_push_eq_trivial (h : ResidualDeformationData F T E ρb) {A : CompleteNoetherianLocalAlgebra E} {ρv : Rep 2 A.R} {H : Subgroup G} (hH : H ≤ Gal F)
    (hU : IsUniv E H ρb A ρv) (u : A.R →ₐ[OE E] (DualNumberObject D).R)
    (hu : ∀ g ∈ H, push (u : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g) (m : A.R) : snd (u m) = 0 := by
  have h0 : ∀ g ∈ H, push ((il D).comp (res D A) : A.R →+* (DualNumberObject D).R) ρv g = ρ0 D g := fun g hg => by
    rw [ρ0, push, push, ← lift_red D hH hU.1 hg]; rfl
  rw [(hU.2 (DualNumberObject D) (ρ0 D) (ρ0_lift h hH)).unique hu h0]; rfl

omit [Finite D.k] in
lemma dualNumber_snd_mul (p q : DualNumber D.k) : snd (p * q) = fst p * snd q + fst q * snd p := by
  rw [TrivSqZeroExt.snd_mul]; simp [mul_comm]

lemma agree {ι : Type} {Rv : ι → CompleteNoetherianLocalAlgebra E} {C : CompleteNoetherianLocalAlgebra E} (f : ∀ P, (Rv P).R →ₐ[OE E] C.R) {g : ℕ} (x : Fin g → C.R)
    (hm : maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C)
    (φ φ' : C.R →ₐ[OE E] (DualNumberObject D).R) (h1 : ∀ P m, snd (φ (f P m)) = 0) (h2 : ∀ P m, snd (φ' (f P m)) = 0)
    (hx : ∀ i, snd (φ (x i)) = snd (φ' (x i))) : φ = φ' := by
  have f1 : ∀ (u : C.R →ₐ[OE E] (DualNumberObject D).R) y, fst (u y) = res D C y := fun u y =>
    (res_dualNumberObject D _).symm.trans (res_map D u y)
  have sm : ∀ (u : C.R →ₐ[OE E] (DualNumberObject D).R) c y, snd (u (c * y)) = res D C c * snd (u y) + res D C y * snd (u c) :=
    fun u c y => by
      rw [map_mul, ← f1 u c, ← f1 u y]; exact dualNumber_snd_mul _ _
  let I : Ideal C.R :=
    { carrier := {y | res D C y = 0 ∧ snd (φ y) = snd (φ' y)}
      add_mem' := fun {a b} ha hb => ⟨by rw [map_add, ha.1, hb.1, add_zero], by
        rw [map_add, map_add]
        exact (snd_add _ _).trans ((congrArg₂ (· + ·) ha.2 hb.2).trans (snd_add _ _).symm)⟩
      zero_mem' := ⟨map_zero _, by rw [map_zero, map_zero]⟩
      smul_mem' := fun c y hy => ⟨by rw [smul_eq_mul, map_mul, hy.1, mul_zero], by
        rw [smul_eq_mul, sm, sm, hy.1, hy.2, zero_mul, zero_mul]⟩ }
  have hle : maximalIdeal C.R ≤ I := by
    conv_lhs => rw [hm]
    refine sup_le (sup_le (iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun m hm' =>
      ⟨(res_zero D).2 (map_max (f P) hm'), by rw [h1, h2]⟩) ((Ideal.span_le).2 ?_)) ((Ideal.span_le).2 ?_)
    · rintro _ ⟨i, rfl⟩
      refine ⟨(res_zero D).2 ?_, hx i⟩
      rw [hm]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩))
    · rintro _ ⟨o, ho, rfl⟩
      exact ⟨(res_zero D).2 (C.lam o ho), by rw [AlgHom.commutes, AlgHom.commutes]⟩
  refine AlgHom.ext fun y => TrivSqZeroExt.ext ((f1 φ y).trans (f1 φ' y).symm) ?_
  obtain ⟨o, ho⟩ := C.res y
  have e := (hle ho).2
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes] at e
  have e' := (snd_sub _ _).symm.trans (e.trans (snd_sub _ _))
  exact sub_left_injective e'

lemma dn_det {k : Type} [Field k] (x y u v : k) (h : x + y = 0) :
    (1 + inr x : DualNumber k) * (1 + inr y : DualNumber k) - (inr u : DualNumber k) * (inr v : DualNumber k) = 1 := by
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [fst_sub, fst_mul, fst_add, fst_one, fst_inr]; ring
  · simp only [snd_sub, snd_mul, snd_add, snd_one, snd_inr, fst_add, fst_one, fst_inr]
    simpa [add_comm] using h
def iD (D : Ad E F F ρb) [Finite D.k] (x : D.k) : (DualNumberObject D).R := (inr x : DualNumber D.k)
lemma I0_det {X : Matrix (Fin 2) (Fin 2) D.k} (hX : X.trace = 0) : (I0 D X).val.det = 1 := by
  have hk : ∀ i j, (I0 D X).val i j = (1 : Matrix (Fin 2) (Fin 2) (DualNumberObject D).R) i j + iD D (X i j) :=
    fun i j => rfl
  rw [Matrix.trace_fin_two] at hX
  rw [Matrix.det_fin_two, hk, hk, hk, hk]
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, zero_add]
  exact dn_det _ _ _ _ hX

open Classical in
def cb (z : (Gal F → M0 D.k) × (T → M0 D.k)) (g : G) : Matrix (Fin 2) (Fin 2) D.k :=
  if hg : g ∈ Gal F then (z.1 ⟨g, hg⟩).1 else 0
lemma cochain_apply_of_mem (z : (Gal F → M0 D.k) × (T → M0 D.k)) {g : G} (hg : g ∈ Gal F) : cb z g = (z.1 ⟨g, hg⟩).1 := dif_pos hg
def sg (z : (Gal F → M0 D.k) × (T → M0 D.k)) : Rep 2 (DualNumberObject D).R := fun g => I0 D (cb z g) * ρ0 D g
def gp (z : (Gal F → M0 D.k) × (T → M0 D.k)) (t : T → D.k) (P : T) : GL (Fin 2) (DualNumberObject D).R :=
  I0 D ((z.2 P).1 + t P • 1)

variable {a : G → M0 D.k ≃ₗ[D.k] M0 D.k} {z : (Gal F → M0 D.k) × (T → M0 D.k)}

lemma ad_a (hA : IsAd D a) {g : G} (hg : g ∈ Gal F) (X : M0 D.k) : D.ad g X.1 = (a g X).1 := by
  rw [D.inn g hg, hA g hg]

lemma globalLift_dualNumber_of_mem (h : ResidualDeformationData F T E ρb) (hA : IsAd D a) (hz : z ∈ PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0) :
    FixedDeterminantLift F T ρb (DualNumberObject D) (sg z) := by
  obtain ⟨⟨h1, N, fN, h2⟩, h3, h4, -⟩ := hz
  have hom : IsHom (Gal F) (sg (D := D) z) := fun x hx y hy => by
    have e : cb z (x * y) = cb z x + D.ad x (cb z y) := by
      rw [cochain_apply_of_mem z hx, cochain_apply_of_mem z hy, cochain_apply_of_mem z (mul_mem hx hy), ad_a hA hx]
      exact congrArg Subtype.val (h1 ⟨x, hx⟩ ⟨y, hy⟩)
    simp only [sg]
    rw [e, I0_add, ρ0_hom h x hx y hy, mul_assoc, mul_assoc, ← mul_assoc (ρ0 D x), ρ0_conj D hx, mul_assoc]
  refine ⟨lift_of D le_rfl hom ?_ fun g hg => ?_, fun g hg => ?_, fun P hP ho g hg => ?_⟩
  · refine smooth_of_smooth_pair (f := fun g => I0 D (cb z g)) (H := Gal F)
      ⟨N, fN, fun g hg h' => ?_⟩ (residualRep_levelCoprimality (D := D) h le_rfl) fun g hg e1 e2 => ?_
    · beta_reduce; rw [cochain_apply_of_mem z hg, h2 ⟨g, hg⟩ h']; exact I0_zero D
    · simp only [sg]; rw [e1 hg, e2 hg, mul_one]
  · simp only [sg]
    rw [map_mul, (one_iff D).1 (I0_one D _), one_mul]
    exact gm_rho_gm_il D _
  · simp only [sg]
    rw [Units.val_mul, Matrix.det_mul, I0_det ?_, one_mul]
    · have e := congrArg (il D) (e_det D h hg)
      rw [map_mul, map_one] at e
      have e1 : algebraMap (OE E) (DualNumberObject D).R (integralCyclotomicChar E g) = il D (D.e g) := by
        rw [PolarisedDeformation.df4.e_eq D g, AlgHom.commutes]
      have e2 : (ρ0 D g).val.det = il D (D.ρ g).val.det :=
        ((il D : D.k →+* (DualNumberObject D).R).map_det (D.ρ g).val).symm
      rw [e1, e2]; exact e
    · rw [cochain_apply_of_mem z hg]; exact mem_ker_traceLinearMap.1 (z.1 ⟨g, hg⟩).2
  · simp only [sg]
    have hc : cb z g = 0 := by
      rw [cochain_apply_of_mem z hg.2, h4 P hP ho (fun _ h => absurd h (Finset.notMem_empty _)) _ hg.1]; rfl
    rw [hc, I0_zero, one_mul, ρ0, push, ρ_one D hg.2 (h.unr P hP ho g hg), map_one]

lemma cj_gp_sg_eq_of_mem_loc (hA : IsAd D a) (hz : z ∈ PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0) (t : T → D.k) (P : T) {g : G}
    (hg : g ∈ loc F P.1) : cj (gp z t P) (sg z) g = ρ0 D g := by
  refine (loc_iff hg.2 (X := cb z g) rfl).2 ?_
  have e := hz.2.1 P ⟨g, hg.2⟩ hg.1
  rw [cochain_apply_of_mem z hg.2, e, map_add, LinearEquiv.map_smul, ad_one hg.2, ad_a hA hg.2]
  simp

theorem cnt_aux (h : ResidualDeformationData F T E ρb) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {C : CompleteNoetherianLocalAlgebra E} {r : Rep 2 C.R}
    {γ : T → GL (Fin 2) C.R} {f : ∀ P, (Rv P).R →ₐ[OE E] C.R} {g : ℕ} {x : Fin g → C.R}
    (hA : IsAd D a) (hL : AreUniversalLocalLifts F ρb Rv ρv) (hF : IsFr F T ρb C r γ) (hC : Cls F ρv r γ f)
    (hm : maximalIdeal C.R = loI f (fun _ => maximalIdeal _) ⊔ Ideal.span (Set.range x) ⊔ lam C) :
    finrank D.k (Submodule.span D.k (PolarisedDeformation.GreenbergWilesCohomology.FramedCocycles F a T ∅ fun _ => 0)) + T.card ≤ g := by
  rw [PolarisedDeformation.df4.span_Zc_eq_framedCocycleSubspace]
  set W := PolarisedDeformation.df4.FramedCocycleSubspace F a T ∅ (fun _ => 0) with hW
  have ex : ∀ p : W × (T → D.k), ∃ φ : C.R →ₐ[OE E] (DualNumberObject D).R,
      (∀ s ∈ Gal F, push (φ : C.R →+* (DualNumberObject D).R) r s = sg p.1.1 s) ∧
      ∀ P, Matrix.GeneralLinearGroup.map (φ : C.R →+* (DualNumberObject D).R) (γ P) = gp p.1.1 p.2 P :=
    fun p => (hF.2.2 (DualNumberObject D) _ _ (globalLift_dualNumber_of_mem h hA p.1.2) (fun P => I0_one D _)).exists
  choose u u1 u2 using ex
  have hloc : ∀ p P m, snd (u p (f P m)) = 0 := fun p P m => by
    refine snd_eq_zero_of_push_eq_trivial h inf_le_right (hL P) ((u p).comp (f P)) (fun s hs => ?_) m
    rw [push_cls hC (u p) P s hs, ← cj_gp_sg_eq_of_mem_loc hA p.1.2 p.2 P hs]
    simp only [cj]
    rw [u1 p s hs.2, u2 p P]
  let Ψ : W × (T → D.k) → (Fin g → D.k) := fun p i => snd (u p (x i))
  have hinj : Function.Injective Ψ := fun p p' e => by
    have hu : u p = u p' := agree f x hm _ _ (hloc p) (hloc p') fun i => congrFun e i
    have c1 : ∀ s (hs : s ∈ Gal F), cb p.1.1 s = cb p'.1.1 s := fun s hs => by
      have e1 := (u1 p s hs).symm.trans (hu ▸ u1 p' s hs)
      exact I0_inj D (mul_right_cancel e1)
    have c2 : ∀ P, (p.1.1.2 P).1 + p.2 P • (1 : Matrix (Fin 2) (Fin 2) D.k) = (p'.1.1.2 P).1 + p'.2 P • 1 :=
      fun P => I0_inj D ((u2 p P).symm.trans (hu ▸ u2 p' P))
    have ht : ∀ P, p.2 P = p'.2 P := fun P => by
      have e1 := congrArg Matrix.trace (c2 P)
      simp only [Matrix.trace_add, Matrix.trace_smul, mem_ker_traceLinearMap.1 (p.1.1.2 P).2, mem_ker_traceLinearMap.1 (p'.1.1.2 P).2, zero_add,
        Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at e1
      exact mul_right_cancel₀ (by simpa using two_ne D h) e1
    refine Prod.ext (Subtype.ext (Prod.ext (funext fun s => Subtype.ext ?_) (funext fun P => Subtype.ext ?_)))
      (funext ht)
    · have := c1 s.1 s.2
      rwa [cochain_apply_of_mem _ s.2, cochain_apply_of_mem _ s.2] at this
    · have := c2 P
      rwa [ht P, add_left_inj] at this
  have : Finite (W × (T → D.k)) := Finite.of_injective Ψ hinj
  have : Finite W := Finite.of_injective (fun w : W => (w, (0 : T → D.k))) fun _ _ e => congrArg Prod.fst e
  have : Module.Finite D.k W := Module.Finite.of_finite
  have hc := Nat.card_le_card_of_injective Ψ hinj
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Module.natCard_eq_pow_finrank (K := D.k), ← pow_add] at hc
  simpa using (Nat.pow_le_pow_iff_right Finite.one_lt_card).1 hc

end TotallyRealModularity.TraceZeroAdjoint
end
end
section
namespace TotallyRealModularity
theorem ad0 : KhareWintenbergerLifts.T.TraceZeroAdjointExists := TraceZeroAdjoint.ad0
theorem cnt : KhareWintenbergerLifts.T.Cnt := fun _ _ _ _ _ _ h D _ _ _ _ _ _ _ _ _ hA hL hF hC hm =>
  have := PolarisedDeformation.df4.fin_k (D := D) h.fd
  TraceZeroAdjoint.cnt_aux h hA hL hF hC hm
end TotallyRealModularity
end
