import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BoundaryCoordinates
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BlochKatoComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GeneratorExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.DeterminantMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Plucker
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GaloisDataExistence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalGenerator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open L.Loc Filter
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p} {F : Loc.Model 𝔈 K}
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {E : Edge p 𝒢} {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p}

theorem onUnits_gal (A : C.Rec.Ab K 𝒢) : onUnits A.gal = A.art := ContinuousMonoidHom.ext fun u =>
  let X := ClassFieldTheory₃.model K
  let Y : C.Rec.Model K := ⟨X.x, _, X.e, X.emb, X.eq⟩
  (A.art_eq_gal_of_mem_R Y (Y.mem_R.2 (X.artin_eq_iff.1 (mk_art_eq_artin K u).symm))).symm

namespace CharacterBoundary

theorem norm_of_near {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 :=
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  Pow.norm_of_sub_one h

theorem norm_mul_sub {a b : ℂ_[p]} (h : ‖a‖ = 1) (lt : ‖b - 1‖ < ‖a - 1‖) : ‖a * b - 1‖ = ‖a - 1‖ := by
  rw [← one_mul ‖b - 1‖, ← h, ← norm_mul] at lt
  rw [← max_eq_right lt.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, mul_sub_one, sub_add_sub_cancel]

theorem level_congr {χ η : Kˣ →ₜ* ℂ_[p]ˣ} {n} (lv : Blk.Level n η) (N : ‖Blk.tOf χ‖ = ‖Blk.tOf η‖) : Blk.Level n χ :=
  ⟨⟨(norm_ne_zero_iff.1 (N.trans_ne (norm_ne_zero_iff.2 lv.1.unit.ne_zero))).isUnit, N.trans_lt lv.1.lt, norm_mul _⟩, by rw [N]; exact lv.2⟩

variable (K) in
def unr : Blk.Unr p →+* C.Rec.CompletedUnramifiedIntegers p K := (algebraMap (PadicAlgCl p) ℂ_[p]).restrict _ _ fun x (h : x ∈ Algebra.adjoin ℤ_[p] _) => by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨n, h0, e⟩ := h
    refine ⟨subset_closure (Subring.subset_closure (.inr ⟨n, h0, by rw [← map_pow, e]⟩)), (norm_algebraMap' ℂ_[p] x).trans_le (not_lt.1 fun h => ?_)⟩
    exact (lt_self_pow₀ h (Nat.one_lt_pow h0.ne' (Fact.out : p.Prime).one_lt)).ne (by rw [← norm_pow, e])
  | algebraMap r =>
    exact ⟨subset_closure (Subring.subset_closure (.inl ⟨cEmb K.val, algebraMap ℚ_[p] K r, rfl⟩)),
      (norm_algebraMap' ℂ_[p] _).trans_le ((norm_algebraMap' (PadicAlgCl p) (r : ℚ_[p])).trans_le r.2)⟩
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ _ _ a b => rw [map_mul]; exact mul_mem a b

variable (K) in
theorem pt : IsPoint (C.Rec.CompletedUnramifiedIntegers p K).subtype := isPoint_of_norm (fun a => a.2.2) fun a m => lt_of_le_of_ne a.2.2 fun (e : ‖a.1‖ = 1) =>
  m (.of_mul_eq_one ⟨a.1⁻¹, C.Rec.inv_mem_Wf a.2.1, show ‖_‖ ≤ 1 by simp [e]⟩ (Subtype.ext (mul_inv_cancel₀ (norm_ne_zero_iff.1 (e ▸ one_ne_zero)))))

theorem val_eq {χ : C.Rec.Char p 𝒢} {η : Chars 𝒢 ℂ_[p]} (h : ∀ g, (η g : ℂ_[p]) = χ.toC g) : χ.val = (pt K).evHom η :=
  RingHom.ext fun x => (PluckerOverconvergence.ev_eq _ h x).symm

theorem exists_det₀ (A : C.Rec.Ab K 𝒢) (hs : IsList K s) {d} (h : C.Gal.IsLocDet (Iwasawa (C.Rec.CompletedUnramifiedIntegers p K) 𝒢) (locUniv (C.Rec.CompletedUnramifiedIntegers p K) A.gal) d) :
    ∃ (d₀ : _) (u : (Iwasawa (C.Rec.CompletedUnramifiedIntegers p K) 𝒢)ˣ), IsDet₀ (a := a) A d₀ ∧ ∀ (χ : C.Rec.Char p 𝒢) (η : Chars 𝒢 ℂ_[p]), (∀ g, (η g : ℂ_[p]) = χ.toC g) →
      ∀ g, (at₀ χ (d₀ g) : ℂ_[p]) = (pt K).evHom η u * (pt K).evHom η (d g) := by
  have : CompactSpace K.fixingSubgroup := isCompact_iff_compactSpace.1 K.fixingSubgroup_isClosed.isCompact
  have := PluckerOverconvergence.complete (C.Rec.CompletedUnramifiedIntegers p K)
  have : CA.IsCNL (C.Rec.CompletedUnramifiedIntegers p K) := {}
  have : CA.IsCNL ℤ_[p] := {}
  obtain ⟨Q⟩ := CocycleWedge.nonempty_universalCharacterModule (A := A) (k := Unit ⊕ Option (Fin a ⊕ Fin a)) (by simp [PluckerOverconvergence.rank hs]; omega)
  obtain ⟨d₀, h₀⟩ : ∃ d, IsDet₀ (a := a) A d := ⟨_, Unit, inferInstance, inferInstance, _, _, Q.presents fun _ => rfl, fun _ => rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℤ_[p] →+* C.Rec.CompletedUnramifiedIntegers p K, ∀ a, (f a).1 = algebraMap (PadicAlgCl p) _ (algebraMap _ _ a) :=
    ⟨(unr K).comp ((algebraMap _ _).codRestrict (Blk.Unr p) fun a => Subalgebra.algebraMap_mem _ a), fun _ => rfl⟩
  have : IsLocalHom f := ⟨fun a u => PadicInt.isUnit_iff.2 (le_antisymm a.2 ((C.Rec.IwasawaFamilies.isUnit_iff.1 u).trans_eq
    (by rw [hf, norm_algebraMap']; exact norm_algebraMap' (PadicAlgCl p) (a : ℚ_[p]))))⟩
  have h₁ := locDet_extend h₀ (Iwasawa.mapCoeff 𝒢 f)
  rw [show (univ₀ A).map (Iwasawa.mapCoeff 𝒢 f) = locUniv _ A.gal from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [univ₀, locUniv]] at h₁
  obtain ⟨u, e⟩ := h.unique h₁
  refine ⟨d₀, u, h₀, fun χ η k g => (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective ?_⟩
  rw [← map_mul ((pt K).evHom η), ← congrFun e g]
  have P : IsPoint ((algebraMap ℂ_[p] (Ultra ℂ_[p])).comp (((pt K).evHom η).comp (Iwasawa.mapCoeff 𝒢 f))) := by
    obtain ⟨M, r, a, b, h⟩ := ((pt K).isPoint_evHom η).comp (Iwasawa.mapCoeff 𝒢 f)
    exact ⟨M, r, a, b, fun n x m => (norm_algebraMap' _ _).trans_le (h n x m)⟩
  refine DFunLike.congr_fun ((DetMap.isPoint_alg (at₀ χ)).ext P (fun a => ?_) fun g => ?_) (d₀ g) <;> refine congrArg (algebraMap ℂ_[p] (Ultra ℂ_[p])) ?_
  · simp [ev_algebraMap (p := p), hf]
  · simp [ev_of (p := p), k, C.Rec.Char.toC]

theorem hasWts {A : C.Rec.Ab K 𝒢} {y χ k} (h : IsGalPt A y χ k) (alg : IsAlg y.1.χ) : C.Rec.HasIntegerWeights (χ.on A.art) k := by
  have bij : Function.Bijective (cEmb (p := p) (K := K)) := ⟨fun σ τ h => AlgHom.ext fun x => (algebraMap _ ℂ_[p]).injective (AlgHom.congr_fun h x),
    .of_comp (g := resEmb K) (C.Rec.emb_surjective K)⟩
  have := alg.smooth.eventually_eq 1
  rw [Units.isEmbedding_val₀.nhds_eq_comap, eventually_comap] at this
  filter_upwards [this, eventually_ne_nhds one_ne_zero] with x e x0
  have e : y.1.χ (.mk0 x x0) = algHom (integerWeights y.1.χ) (.mk0 x x0) := div_eq_one.1 ((e _ rfl).trans (map_one _))
  refine (h.on (.mk0 x x0)).symm.trans ?_
  rw [e, algHom_apply]
  exact Fintype.prod_bijective _ bij _ _ fun σ => by rw [h.wts]; rfl

theorem norm_e_le (z z' : Roots p ℂ_[p]) (x : ℚ_[p]) : ‖(z.e (.ofAdd x) : ℂ_[p]) - 1‖ ≤ ‖(z'.e (.ofAdd x) : ℂ_[p]) - 1‖ := by
  have fin := Vec.FarTwistSite.fin_e z' x
  have := NeZero.of_pos fin.orderOf_pos
  obtain ⟨i, -, e⟩ := (IsPrimitiveRoot.orderOf (z'.e (.ofAdd x) : ℂ_[p])).eq_pow_of_pow_eq_one (ξ := (z.e (.ofAdd x) : ℂ_[p]))
    (by rw [z.pow_eq_one_iff, ← z'.pow_eq_one_iff]; exact pow_orderOf_eq_one _)
  rw [← e, ← geom_sum_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => by simp [fin.norm_eq_one])

variable (𝔈) in
theorem level (hp : p ≠ 2) {S : Vec.Site K E} (h : S.IsUniv) (loc : Blk.IsLocal E S.π) : ∀ᶠ y in S.far 𝔈 ℂ_[p], Blk.Level y.1.n y.1.χ := by
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  refine h.eventually_far.2 (Vec.eventually_far.2 fun j => ?_)
  have p0 := Pow.inv_p_pos p
  have p1 := pow_lt_one₀ p0.le (Pow.inv_p_lt p) j.succ_ne_zero
  obtain ⟨k, hk⟩ := Vec.CoefficientExtension₂.exists_pow p K (pow_pos p0 (j + 1))
  obtain ⟨r, -, r1, hr⟩ := Pow.exists_of_pow p ℂ_[p] k p1
  obtain ⟨z₀⟩ : Nonempty (Roots p ℂ_[p]) := inferInstance
  let u : Kˣ := .mk0 (p + 1) (Nat.cast_add_one_ne_zero p)
  have hu : ‖(u : K) - 1‖ < 1 := by rw [Units.val_mk0, add_sub_cancel_right, LocalModelProperties.norm_p K]; exact Pow.inv_p_lt p
  have T (χ : Kˣ →ₜ* ℂ_[p]ˣ) : Blk.tOf χ = (χ u : ℂ_[p]) - 1 := rfl
  have cp (χ : Chars 𝒢 ℂ_[p]) u : χ.comp S.π u = χ (S.π u) := rfl
  clear_value u
  have lv : E.Far fun n δ => Blk.Level n ((E.θ z₀ n * δ).comp S.π) :=
    (loc.level (R := ℂ_[p]) hp z₀ 1 (by simp [Blk.tOf]) 0).mono fun n δ _ h => (h ((E.θ z₀ n * δ).comp S.π) fun _ _ => by rw [cp]; exact (mul_one _).symm).2
  obtain ⟨m, hm⟩ := E.exists_pow_le (C := ℂ_[p]) (S.mem u (Pow.norm_of_sub_one hu)) fun e => by
    obtain ⟨n, -, l⟩ := (lv.frequently 1).exists
    rw [mul_one] at l
    exact l.1.unit.ne_zero (by rw [T, cp, E.θ_eq_one z₀ n e]; simp)
  obtain ⟨r', lt, r1⟩ := exists_between r1
  refine (eventually_atTop.1 ((lv.at 1).and ((E.tendsto_θ z₀).eventually (hm.and (E.eventually_le_pow ℂ_[p] r1 m))))).imp fun n H x hn hx δ l => ?_
  obtain ⟨lv, a, b⟩ := H _ hn
  replace lv := lv hx.even
  rw [mul_one] at lv
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 x.η
  obtain ⟨δ, rfl⟩ := mul_left_surjective (E.θ z x.n) δ
  have sm : ‖(δ (S.π u) : ℂ_[p]) - 1‖ ≤ r := hr _ (by
    replace hu : ‖((u ^ p ^ k : Kˣ) : K) - 1‖ ≤ _ := hk _ hu
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
    generalize u ^ p ^ k = v at hu
    have v1 := Pow.norm_of_sub_one (hu.trans_lt p1)
    have e : (E.θ z x.n (S.π v) : ℂ_[p]) * δ (S.π v) = x.χ v := l v v1
    rw [E.θ_apply, hz, h.ℓ_π v v1, ← mul_div_assoc, ← hx.sm_eq v hu,
      show x.χ v = sm x.χ v * algHom (integerWeights x.χ) v from (inv_mul_cancel_right _ _).symm, Units.val_mul, Units.mul_right_inj] at e
    exact e ▸ Vec.FarTwistSite.algHom_near (by positivity) p1 _ hu)
  have e : ‖(E.θ z x.n (S.π u) : ℂ_[p]) - 1‖ = ‖(E.θ z₀ x.n (S.π u) : ℂ_[p]) - 1‖ := by
    rw [E.θ_apply, E.θ_apply]; exact (norm_e_le z z₀ _).antisymm (norm_e_le z₀ z _)
  have N := norm_mul_sub (a := E.θ z x.n (S.π u)) (by rw [E.θ_apply]; exact (Vec.FarTwistSite.fin_e z _).norm_eq_one) (((sm.trans_lt lt).trans_le (b.trans a)).trans_eq e.symm)
  exact level_congr lv (by rw [T, T, cp, ← e, ← N, show (E.θ z x.n (S.π u) : ℂ_[p]) * δ (S.π u) = x.χ u from l u (norm_of_near hu)])

theorem algebraic {χ : Kˣ →ₜ* ℂ_[p]ˣ} (h : IsAlg χ) {u : Kˣ} (hu : ‖(u : K)‖ = 1) : ∃ x, (χ u : ℂ_[p]) = algebraMap (PadicAlgCl p) _ x := by
  obtain ⟨n, h0, e⟩ := (Vec.FarTwistSite.isOfFinOrder_smoothPart h hu).exists_pow_eq_one
  have i : IsIntegral (PadicAlgCl p) (sm χ u : ℂ_[p]) := .of_pow h0 (e ▸ isIntegral_one)
  obtain ⟨x, hx⟩ := minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible i))
  refine ⟨x * ∏ σ : Emb p K, σ u ^ integerWeights χ σ, ?_⟩
  rw [map_mul, hx, ← div_mul_cancel (χ u) (algHom (integerWeights χ) u), Units.val_mul, algHom_apply, map_prod]
  simp only [map_zpow₀]; rfl

theorem wt_eq {χ η : Kˣ →ₜ* ℂ_[p]ˣ} (e : ∀ u : Kˣ, ‖(u : K)‖ = 1 → η u = χ u) (σ : Emb p K) : wt η σ = wt χ σ :=
  wt_congr (((Units.continuous_val.tendsto (1 : Kˣ)).eventually (eventually_norm_sub_lt (1 : K) one_pos)).mono fun u h => e u (norm_of_near h)) σ

theorem isFar {j} {x : Vec.Pt K} (h : Vec.IsFar 𝔈 j x) {η : Kˣ →ₜ* ℂ_[p]ˣ} (e : ∀ u : Kˣ, ‖(u : K)‖ = 1 → η u = x.χ u) : Vec.IsFar 𝔈 j ⟨x.n, x.η, η⟩ := by
  obtain ⟨a, w⟩ := isAlg_of_wt fun σ => (wt_eq e σ).trans (h.isAlg σ)
  refine ⟨h.even, a, fun u k => .trans ?_ (h.sm_eq u k), fun u k => by simpa only [e u k] using h.pro u k⟩
  change (η u / algHom (integerWeights η) u).1 = _
  rw [w, e u (norm_of_near (k.trans_lt (pow_lt_one₀ (Pow.inv_p_pos p).le (Pow.inv_p_lt p) j.succ_ne_zero)))]; rfl

theorem far_pull {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E' : Edge p G} {S : Vec.Site K E} {S' : Vec.Site K E'} {φ}
    (k : E.IsHom E' φ) (e : ∀ u : Kˣ, ‖(u : K)‖ = 1 → φ (S.π u) = S'.π u) {P : Vec.Pt K × Chars 𝒢 ℂ_[p] → Prop} (h : ∀ᶠ y in S.far 𝔈 ℂ_[p], P y) :
    ∀ᶠ y in S'.far 𝔈 ℂ_[p], ∀ η : Kˣ →ₜ* ℂ_[p]ˣ, (∀ u : Kˣ, ‖(u : K)‖ = 1 → η u = y.1.χ u) → P (⟨y.1.n, y.1.η, η⟩, y.2.comp φ) := by
  obtain ⟨A, hA, B, hB, H⟩ := eventually_prod_iff.1 (eventually_inf_principal.1 h)
  have a : ∀ᶠ x in Vec.far 𝔈 K, ∀ η : Kˣ →ₜ* ℂ_[p]ˣ, (∀ u : Kˣ, ‖(u : K)‖ = 1 → η u = x.χ u) → A ⟨x.n, x.η, η⟩ :=
    Vec.eventually_far.2 fun j => (Vec.eventually_far.1 hA j).imp fun n h x le f η e => h _ le (isFar f e)
  filter_upwards [S'.of_far a, S'.of_near ((k.tendsto (C := ℂ_[p])).eventually hB), S'.ev_lifts] with y a b l η hη
  exact H (a η hη) b fun u h => (congrArg (fun g => (y.2 g : ℂ_[p])) (e u h)).trans ((l u h).trans (by rw [← hη u h]))

theorem isLocal (S : Vec.Site K E) (e : ℤˣ) (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → (E.ℓ (S.π u)).toAdd = (e : ℤ) * Vec.logNorm (u : K)) : Blk.IsLocal E S.π :=
  ⟨e, fun u k => ⟨S.mem u (norm_of_near k), (h u (norm_of_near k)).trans (zsmul_eq_mul ..).symm⟩⟩

theorem posOn_iff {t χ} : F.PosOn t .one χ ↔ IsAlg χ ∧ ∀ σ, side σ = t → 1 ≤ integerWeights χ σ := by
  refine ⟨fun h => ⟨h.1, fun σ e => ?_⟩, fun h => ⟨h.1, fun i => (h.2 _ (F.side_emb t i)).trans (zero_add _).ge⟩⟩
  obtain ⟨⟨b, i⟩, rfl⟩ := F.emb.surjective σ
  rw [F.side_emb] at e
  exact e ▸ (h.2 i).trans (zero_add _).le

theorem exists_tau (F : Type) [NormedField F] [NormedAlgebra ℂ_[p] F] {π : K.fixingSubgroup →ₜ* 𝒢} (h : Blk.IsLocal E (onUnits π)) :
    ∃ g, ∀ᶠ χ in E.near ℂ_[p], Halves.tau F π χ g ≠ 0 :=
  ⟨_, (h.near (C := ℂ_[p]) (R := ℂ_[p]) 1 0).mono fun χ k => sub_ne_zero.2 ((map_ne_one_iff _ (algebraMap ℂ_[p] F).injective).2
    (sub_ne_zero.1 (k (onUnits (χ.comp π)) fun _ _ => (mul_one _).symm).unit.ne_zero))⟩

theorem val_comp {Λ : Type} (F : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [NormedField F] [NormedAlgebra ℂ_[p] F]
    {ι : Λ →+* ℂ_[p]} (h : IsPoint ι) (x : E.𝔸 Λ) (χ : Chars 𝒢 ℂ_[p]) : E.val ((algebraMap ℂ_[p] F).comp ι) x χ = algebraMap _ F (E.val ι x χ) := by
  unfold Edge.val Bdry.val
  split_ifs
  · rw [(algebraMap_isometry ℂ_[p] F).isClosedEmbedding.map_tsum]
    refine tsum_congr fun k => ?_
    rw [smul_eq_mul, map_mul, Algebra.smul_def]
    exact congrArg _ (h.map_ev (Algebra.ofId ℂ_[p] F) (continuous_algebraMap _ _) _ χ).symm
  · simp

end CharacterBoundary

end ArtinSoluble.L.CharacterCase
