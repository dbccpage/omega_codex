import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.ParallelWeightTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Boundary
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.BalancedPairs.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {𝒯 : Torus K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p K → ℤ}

theorem ratio_unique {Fr : Blk.Frame K} {D : Blk.Bd Fr} {δ : Kˣ →ₜ* Cˣ} (nr : Blk.Near D.c δ) {x x' : C}
    (a : CharacterCase.Ratio D t δ x) (a' : CharacterCase.Ratio D t δ x') : x = x' := by
  obtain ⟨M, rfl, h⟩ := a
  obtain ⟨M', rfl, h'⟩ := a'
  obtain ⟨b, e⟩ := D.basis nr
  rw [show M = M' from Matrix.ext fun σ => Fintype.linearIndependent_iffₛ.1
    ((e ▸ b.linearIndependent).comp _ Subtype.val_injective) _ _ ((h σ).symm.trans (h' σ))]

set_option maxHeartbeats 800000 in
theorem pair_univ {M : Loc.Model 𝔈 K} {Fr : Blk.Frame K} {D : Blk.Bd Fr} {κ : Emb p K → ℂ_[p]ˣ} {V : Vec.Vectors M .one}
    {b : Bool → 𝒯.E.𝔸 (CompletedUnramifiedIntegers p K)} (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) (hκ : CharacterCase.Scales Fr 𝔈.toRoots κ) (h : CharacterCase.IsPair D κ V 𝒯.S b) :
    ∃ (G₁ : Type) (_ : CommGroup G₁) (_ : TopologicalSpace G₁) (_ : IsFiniteZpModule p G₁) (E₁ : Edge p G₁) (S₁ : Vec.Site K E₁) (φ : G₁ →ₜ* 𝒯.G)
      (hφ : E₁.IsHom 𝒯.E φ) (b₁ : Bool → E₁.𝔸 (CompletedUnramifiedIntegers p K)), S₁.IsUniv ∧ (∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S₁.π z) = 𝒯.S.π z) ∧
      CharacterCase.IsPair D κ V S₁ b₁ ∧ ∀ t, b t = Edge.map hφ (.id _) (b₁ t) := by
  obtain ⟨G₁, i₁, i₂, i₃, E₁, S₁, h₁⟩ := Vec.exists_isUniv K
  obtain ⟨b₁, hb⟩ := CharacterCase.exists_pair (E := E₁) (Fact.out : 7 ≤ p) mu D hκ V S₁
  obtain ⟨φ, hφ, e⟩ := h₁.exists_hom 𝒯.S
  refine ⟨G₁, i₁, i₂, i₃, E₁, S₁, φ, hφ, b₁, h₁, e, hb, fun t => ?_⟩
  have hι : IsPoint (CompletedUnramifiedIntegers p K).subtype := CharacterCase.CharacterBoundary.pt K
  have ov : (Edge.map hφ (.id _) (b₁ t)).IsOver := Edge.isOver_map (.id _) hφ (hb.isOver t)
  have vm := E₁.val_map (C := ℂ_[p]) hι hφ (.id (CompletedUnramifiedIntegers p K)) (hb.isOver t)
  have same : ∀ᶠ y in 𝒯.S.far 𝔈 ℂ_[p], M.PosOn t .one y.1.χ → 𝒯.E.val (CompletedUnramifiedIntegers p K).subtype (b t - Edge.map hφ (.id _) (b₁ t)) y.2 = 0 := by
    filter_upwards [h.value t, CharacterCase.CharacterBoundary.far_pull (S' := 𝒯.S) hφ e (hb.value t), 𝒯.S.of_near vm, 𝒯.S.of_near (𝒯.E.val_sub hι (h.isOver t) ov),
      𝒯.S.of_far (V.isScalars.ne_zero t 1 .one), 𝒯.S.of_far (Multivectors.BalancedPairs.far_near 𝔈 K D.c)] with y a a' hm hs ne nr pos
    obtain ⟨x, r, a⟩ := a pos
    obtain ⟨x', r', a'⟩ := a' y.1.χ (fun _ _ => rfl) pos
    obtain ⟨A, rfl, hA⟩ := r
    obtain ⟨A', rfl, hA'⟩ := r'
    obtain ⟨β, eβ⟩ := D.basis nr
    obtain rfl : A = A' := Matrix.ext fun σ => Fintype.linearIndependent_iffₛ.1
      ((eβ ▸ β.linearIndependent).comp _ Subtype.val_injective) _ _ ((hA σ).symm.trans (hA' σ))
    rw [hs, hm, RingHom.comp_id, sub_eq_zero]
    have ne' := mul_ne_zero (ne pos) (pow_ne_zero (y.1.n / 2) (y.1.χ Blk.primeUnit₂).ne_zero)
    rw [a] at ne'
    exact mul_right_cancel₀ (right_ne_zero_of_mul (left_ne_zero_of_mul ne')) (mul_right_cancel₀ (right_ne_zero_of_mul ne') (a.symm.trans a'))
  obtain ⟨B, hB⟩ := (isCompact_range (continuous_toAdd.comp (map_continuous 𝒯.E.ℓ)).norm).bddAbove
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).norm.mul_const B).eventually_lt_const
    (u := (p : ℝ)⁻¹) (by simp [(Fact.out : p.Prime).pos])).exists
  let y (g : 𝒯.G) : ℂ_[p] := algebraMap ℚ_[p] _ ((p : ℚ_[p]) ^ k * (𝒯.E.ℓ g).toAdd)
  have hy g : ‖y g‖ < (p : ℝ)⁻¹ :=
    ((norm_algebraMap' ℂ_[p] _).trans_le ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hB ⟨g, rfl⟩) (norm_nonneg _)))).trans_lt hk
  choose x hx hlog _ using fun g => HasLog.exists_exp (hy g)
  have hx' g : ‖x g - 1‖ < (p : ℝ)⁻¹ := (hx g).trans_lt (hy g)
  have hl g : HasLog p (x g) := HasLog.of_lt p ((hx' g).trans (Pow.inv_p_lt p))
  have one : x 1 = 1 := sub_eq_zero.1 (norm_eq_zero.1 ((hx 1).trans (by simp [y])))
  have mul g g' : x (g * g') = x g * x g' := HasLog.eq_of_algebraLog_eq (hx' _) ((Pow.mul_sub_one_le ((max_lt (hx' g) (hx' g')).trans (Pow.inv_p_lt p)).le
    (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt (hx' g) (hx' g'))) (by rw [(hl g).algebraLog_mul (hl g'), hlog, hlog, hlog]; simp [y, mul_add])
  let δ' : 𝒯.G →* ℂ_[p] := ⟨⟨x, one⟩, mul⟩
  have ct : Continuous x := continuous_of_continuousAt_one δ' (show ContinuousAt x 1 from by
    refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
    simp only [one, hx]
    exact ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp (continuous_const.mul (continuous_toAdd.comp (map_continuous 𝒯.E.ℓ)))).norm.tendsto' 1 0 (by simp))
  let δ : Chars 𝒯.G ℂ_[p] := Chars.ofHom δ' ct
  obtain ⟨z⟩ : Nonempty (Roots p ℂ_[p]) := inferInstance
  obtain ⟨η, hη⟩ := Vec.exists_unit_roots 𝔈 z
  refine sub_eq_zero.1 (𝒯.E.eq_zero hι z Subtype.val_injective ((h.isOver t).sub ov) δ fun ξ fin => ?_)
  have far := (𝒯.S.far_of 1 (fun u hu => by rw [Units.val_one, PadicInt.coe_one, one_mul]; exact 𝒯.ℓ_unit hu) same).at (δ * ξ)
  refine (Nat.frequently_even.and_eventually far).mono fun n ⟨ev, far⟩ => ?_
  let χ : Kˣ →ₜ* ℂ_[p]ˣ := (𝒯.E.θ z n * (δ * ξ)).comp 𝒯.S.π
  obtain ⟨W, hW⟩ := Chars.exists_level fin
  have wt (σ : Emb p K) : ArtinSoluble.L.wt χ σ = ((((p : ℤ) ^ k) : ℤ) : ℂ_[p]) := by
    refine wt_of_log_norm (p := p) χ ?_ σ
    filter_upwards [LocalCharacterWeights.eventually_norm p K, ((map_continuous 𝒯.S.π).tendsto' 1 1 (map_one _)).eventually (𝒯.E.θ_eventually z n),
      ((map_continuous 𝒯.S.π).tendsto' 1 1 (map_one _)).eventually W.mem_nhds_one] with u hu hθ hξ
    have : χ u = δ (𝒯.S.π u) := by show 𝒯.E.θ z n (𝒯.S.π u) * (δ (𝒯.S.π u) * ξ (𝒯.S.π u)) = _; rw [hθ, hW _ hξ, one_mul, mul_one]
    rw [this]
    show algebraLog (x (𝒯.S.π u)) = _
    rw [hlog]
    show algebraMap ℚ_[p] ℂ_[p] _ = _
    rw [𝒯.ℓ_unit hu, Algebra.smul_def, map_mul, mul_comm]
    simp [Vec.logNorm]
  obtain ⟨alg, w⟩ := Loc.isAlg_of_wt wt
  exact far ev z η hη χ alg (fun _ _ => rfl) (CharacterCase.CharacterBoundary.posOn_iff.2 ⟨alg, fun σ _ => by rw [w]; exact one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)⟩)

theorem val_map_near {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) {A : Type} [CommRing A] [IsLocalRing A] (ι : A →+* ℂ_[p])
    (hι : IsPoint ι) (a : E.𝔸 A) (o : a.IsOver) :
    ∀ᶠ χ in E.near ℂ_[p], ∀ χ' : Chars G C, (∀ g, (χ' g : C) = algebraMap ℂ_[p] C (χ g)) →
      E.val ((algebraMap ℂ_[p] C).comp ι) a χ' = algebraMap ℂ_[p] C (E.val ι a χ) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  refine Eventually.of_forall fun χ χ' hχ => ?_
  have ht : E.t χ' = algebraMap ℂ_[p] C (E.t χ) := by simp [Edge.t, hχ]
  have hev (x : Iwasawa A G) : ArtinSoluble.L.ev ((algebraMap ℂ_[p] C).comp ι) x χ' = algebraMap ℂ_[p] C (ArtinSoluble.L.ev ι x χ) :=
    (ArtinSoluble.L.ev_congr (p := p) (C' := ℂ_[p]) _ x (χ' := χ) fun g => by simp [hχ]).trans
      (hι.map_ev (p := p) (Algebra.ofId ℂ_[p] C) (continuous_algebraMap _ _) x χ).symm
  unfold Edge.val Bdry.val
  rw [dif_pos o, dif_pos o, (algebraMap_isometry ℂ_[p] C).isClosedEmbedding.map_tsum]
  refine tsum_congr fun k => ?_
  rw [ht]
  dsimp only
  rw [hev, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀, map_pow]

theorem near_mul {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (E : Edge p G) (χ₀ : Chars G C) :
    Tendsto (χ₀ * ·) (E.near C) (E.near C) := by
  let _ := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  obtain ⟨r, -, r1, hr⟩ := Chars.exists_ball (p := p) χ₀
  refine fun s hs => mem_map.2 ?_
  filter_upwards [E.eventually_mul_ball hs r1] with χ h
  show χ₀ * χ ∈ s
  rw [mul_comm]
  exact h χ₀ (Chars.ball_anti (Set.subset_univ _) hr)

set_option maxHeartbeats 1000000 in
theorem pair_value {M : Loc.Model 𝔈 K} {Fr : Blk.Frame K} {D : Blk.Bd Fr} {κ : Emb p K → ℂ_[p]ˣ} {V : Vec.Vectors M .one}
    {b : Bool → 𝒯.E.𝔸 (CompletedUnramifiedIntegers p K)} (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) (hκ : CharacterCase.Scales Fr 𝔈.toRoots κ) (h : CharacterCase.IsPair D κ V 𝒯.S b)
    (χ₀ : Chars 𝒯.G C) {k : ℤ} (wt : ∀ z : Kˣ, ‖(z : K)‖ = 1 → (χ₀ (𝒯.S.π z) : C) = algebraMap ℂ_[p] C ((Loc.algHom (fun _ => k) z : ℂ_[p]ˣ) : ℂ_[p]))
    (pos : ∀ σ ∈ cmType K t, 1 ≤ m σ + k) :
    ∀ᶠ y in 𝒯.far 𝔈 t C m, ∃ x : C, CharacterCase.Ratio D t ((χ₀ * y.2).comp 𝒯.S.π) x ∧
      algebraMap ℂ_[p] C (V.u t 1 y.1.n (Loc.algHom (fun _ => k) * y.1.χ)) * ((χ₀ * y.2) (𝒯.S.π primeUnit₂) : C) ^ (y.1.n / 2) =
        𝒯.E.val ((algebraMap ℂ_[p] C).comp (CompletedUnramifiedIntegers p K).subtype) (b t) (χ₀ * y.2) *
          algebraMap ℂ_[p] C (∏ σ : cmType K t, ((m σ + k - 1).toNat.factorial : ℂ_[p]) * (κ σ.1 : ℂ_[p]) ^ (m σ + k)) * x := by
  classical
  obtain ⟨G₁, _, _, _, E₁, S₁, φ, hφ, b₁, hU, hφπ, h₁, hb⟩ := pair_univ mu hκ h
  let _ : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  have p2 : p ≠ 2 := by have := (Fact.out : 7 ≤ p); omega
  let CP : CompleteFieldOverPadicComplex p := ⟨ℂ_[p]⟩
  have hσ := (Vec.GroupRingFactorisation.exists_sec (𝔈 := 𝔈) hU).choose_spec.1
  have nf : ∀ a : ℂ_[p], ‖algebraMap ℂ_[p] C a‖ = ‖a‖ := fun a => norm_algebraMap' C a
  have lin : Blk.IsLin p (algebraMap ℂ_[p] C) := fun a => (IsScalarTower.algebraMap_apply (PadicAlgCl p) ℂ_[p] C a).symm
  have cont : Continuous (algebraMap ℂ_[p] C) := continuous_algebraMap ℂ_[p] C
  have ι₀pt : IsPoint (CompletedUnramifiedIntegers p K).subtype := CharacterCase.PluckerOverconvergence.isPoint (CompletedUnramifiedIntegers p K)
  have ιpt : IsPoint ((algebraMap ℂ_[p] C).comp (CompletedUnramifiedIntegers p K).subtype) := by
    obtain ⟨M', ρ, h0, h1, hk⟩ := ι₀pt
    exact ⟨M', ρ, h0, h1, fun k a ha => by rw [RingHom.comp_apply, nf]; exact hk k a ha⟩
  have hle : 𝒯.far 𝔈 t C m ≤ Vec.far 𝔈 K ×ˢ 𝒯.E.near C := by
    unfold Torus.far Vec.Site.far; exact inf_le_left.trans (inf_le_left.trans inf_le_left)
  have prin : ∀ᶠ y in 𝒯.far 𝔈 t C m, y.1.η = 1 ∧ y.2 ∈ 𝒯.hyp t C m ∧
      ∀ u, (y.2 (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (y.1.χ u) := by
    unfold Torus.far; exact mem_inf_of_right (mem_principal_self _)
  have KEY : ∀ y : Vec.Pt K × Chars 𝒯.G C, (∀ u, (y.2 (𝒯.S.π u) : C) = algebraMap ℂ_[p] C (y.1.χ u)) → ∀ u : Kˣ, ‖(u : K)‖ = 1 →
      ((χ₀ * y.2) (𝒯.S.π u) : C) = algebraMap ℂ_[p] C ((Loc.algHom (fun _ => k) * y.1.χ : Kˣ →ₜ* ℂ_[p]ˣ) u) := fun y cl u hu => by
    rw [ContinuousMonoidHom.mul_apply, Units.val_mul, wt u hu, cl u, ContinuousMonoidHom.mul_apply, Units.val_mul, map_mul]
  have T : Tendsto (fun y : Vec.Pt K × Chars 𝒯.G C => y.1) (𝒯.far 𝔈 t C m)
      (Vec.far 𝔈 K ⊓ 𝓟 {x | ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖((Loc.algHom (fun _ => k) * x.χ : Kˣ →ₜ* ℂ_[p]ˣ) u : ℂ_[p]) - 1‖ < 1}) := by
    refine tendsto_inf.2 ⟨tendsto_fst.mono_left hle, tendsto_principal.2 (prin.mono fun y hy u hu => ?_)⟩
    have := Chars.norm_sub_one_lt (χ₀ * y.2) (𝒯.S.π u)
    rwa [KEY y hy.2.2 u hu, ← map_one (algebraMap ℂ_[p] C), ← map_sub, nf] at this
  have near₁ := Blk.IsLocal.near (R := ℂ_[p]) (C := ℂ_[p]) (isLocal_univ hU) 1 D.c
  have lifts : ∀ᶠ y in S₁.far 𝔈 ℂ_[p], S₁.Lifts y.2 y.1.χ := mem_inf_of_right (mem_principal_self _)
  have EV := ((h₁.value t).and (CharacterCase.CharacterBoundary.level 𝔈 p2 hU (isLocal_univ hU))).and
    (lifts.and
      (((CharacterCase.PluckerOverconvergence.far_snd S₁).eventually near₁).and
        ((CharacterCase.PluckerOverconvergence.far_snd S₁).eventually (val_map_near (C := C) E₁ (CompletedUnramifiedIntegers p K).subtype ι₀pt (b₁ t) (h₁.isOver t)))))
  have evx : ∀ᶠ x in Vec.far 𝔈 K, Even x.n ∧ Loc.IsAlg x.χ := Vec.eventually_far.2 fun _ => ⟨0, fun _ _ hx => ⟨hx.even, hx.isAlg⟩⟩
  have EVx := (Vec.GroupRingFactorisation.down hU EV).and evx
  have EVy := ((tendsto_tw 𝔈 k).comp T).eventually EVx
  have vmap := ((near_mul 𝒯.E χ₀).comp (tendsto_snd.mono_left hle)).eventually
    (Edge.val_map E₁ ιpt hφ (RingHom.id _) (h₁.isOver t))
  filter_upwards [EVy, prin, vmap] with y H1 H2 vmap
  obtain ⟨⟨⟨v, lv⟩, lf, nr, vm⟩, ev, alg⟩ := H1
  obtain ⟨-, hyp, cl⟩ := H2
  dsimp only [Function.comp] at v lv lf nr vm ev alg vmap
  have wtχ : ∀ σ ∈ cmType K t, ArtinSoluble.L.wt (⇑(Loc.algHom (fun _ => k) * y.1.χ : Kˣ →ₜ* ℂ_[p]ˣ)) σ = ((m σ + k : ℤ) : ℂ_[p]) := fun σ hσ' => by
    have sp : Blk.Spec (algebraMap ℂ_[p] C) y.1.χ (y.2.comp 𝒯.S.π) := ⟨lin.isHom cont, fun u => (cl u).symm⟩
    have e1 := sp.wt_eq lin σ
    rw [hyp σ hσ', ← map_intCast (algebraMap ℂ_[p] C)] at e1
    have e2 := (algebraMap ℂ_[p] C).injective e1
    rw [wt_mul, ← e2, (Loc.isAlg_algHom (K := K) fun _ => k).1 σ, (Loc.isAlg_algHom (K := K) fun _ => k).2]
    push_cast; ring
  have wts' : ∀ σ ∈ cmType K t, Loc.integerWeights (Loc.algHom (fun _ => k) * y.1.χ) σ = m σ + k := fun σ hσ' => Loc.integerWeights_eq_of_wt_eq (wtχ σ hσ')
  have posOn : M.PosOn t .one (Loc.algHom (fun _ => k) * y.1.χ) := ⟨alg, fun i => by
    have hi : M.emb (t, i) ∈ cmType K t := Finset.mem_filter.2 ⟨Finset.mem_univ _, M.side_emb t i⟩
    have l0 : (Loc.Weight.one).low = 0 := rfl
    rw [wts' _ hi, l0, zero_add]; exact pos _ hi⟩
  have posB : ∀ σ ∈ cmType K t, Blk.Pos (Loc.algHom (fun _ => k) * y.1.χ) σ := fun σ hσ' =>
    ⟨(m σ + k).toNat, by have := pos σ hσ'; omega, by
      rw [wtχ σ hσ', ← Int.cast_natCast, Int.toNat_of_nonneg (by have := pos σ hσ'; omega)]⟩
  have levχ : Blk.Level (2 * (y.1.n / 2)) (Loc.algHom (fun _ => k) * y.1.χ) := by
    rw [Nat.two_mul_div_two_of_even ev]; exact lv
  have nearχ : Blk.Near D.c (Loc.algHom (fun _ => k) * y.1.χ) := nr _ fun u hu => by
    rw [lf u (Pow.norm_of_sub_one hu)]; simp
  obtain ⟨μ, hμ⟩ := D.exp_eq (R := ℂ_[p]) nearχ levχ posB
  obtain ⟨A₁, dA₁, eA₁⟩ := hμ (S := ℂ_[p]) (f := RingHom.id ℂ_[p]) (Loc.algHom (fun _ => k) * y.1.χ) continuous_id
    (fun _ => rfl) (fun _ _ => rfl)
  obtain ⟨A₂, dA₂, eA₂⟩ := hμ (S := C) (f := algebraMap ℂ_[p] C) ((χ₀ * y.2).comp 𝒯.S.π) cont lin
    (fun u hu => (KEY y cl u hu).symm)
  obtain ⟨z, rz, ez⟩ := v posOn
  have zμ : z = (μ : ℂ_[p]) * ((Loc.algHom (fun _ => k) * y.1.χ : Kˣ →ₜ* ℂ_[p]ˣ) primeUnit₂ : ℂ_[p]) ^ (y.1.n / 2) :=
    ratio_unique (C := CP) nearχ rz ⟨A₁, dA₁, eA₁⟩
  have hcomp : ∀ g, (((χ₀ * y.2).comp φ) g : C) =
      algebraMap ℂ_[p] C (((Loc.algHom (fun _ => k) * y.1.χ : Kˣ →ₜ* ℂ_[p]ˣ).comp (Vec.GroupRingFactorisation.exists_sec (𝔈 := 𝔈) hU).choose) g) := fun g => by
    obtain ⟨h1, h2⟩ := hσ g
    have e : φ g = 𝒯.S.π ((Vec.GroupRingFactorisation.exists_sec (𝔈 := 𝔈) hU).choose g) := by rw [← hφπ _ h1, h2]
    show ((χ₀ * y.2) (φ g) : C) = _
    rw [e, KEY y cl _ h1]; rfl
  have valC : 𝒯.E.val ((algebraMap ℂ_[p] C).comp (CompletedUnramifiedIntegers p K).subtype) (b t) (χ₀ * y.2) =
      algebraMap ℂ_[p] C (E₁.val (CompletedUnramifiedIntegers p K).subtype (b₁ t)
        ((Loc.algHom (fun _ => k) * y.1.χ : Kˣ →ₜ* ℂ_[p]ˣ).comp (Vec.GroupRingFactorisation.exists_sec (𝔈 := 𝔈) hU).choose)) := by
    rw [hb t, vmap, RingHom.comp_id]; exact vm _ hcomp
  have hprod : ∏ σ : cmType K t, ((Loc.integerWeights (Loc.algHom (fun _ => k) * y.1.χ) σ - 1).toNat.factorial : ℂ_[p]) *
        (κ σ : ℂ_[p]) ^ Loc.integerWeights (Loc.algHom (fun _ => k) * y.1.χ) σ =
      ∏ σ : cmType K t, ((m σ + k - 1).toNat.factorial : ℂ_[p]) * (κ σ.1 : ℂ_[p]) ^ (m σ + k) :=
    Finset.prod_congr rfl fun σ _ => by rw [wts' σ σ.2]
  have hc : ((Loc.algHom (fun _ => k) * y.1.χ : Kˣ →ₜ* ℂ_[p]ˣ) primeUnit₂ : ℂ_[p]) ^ (y.1.n / 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hu : V.u t 1 y.1.n (Loc.algHom (fun _ => k) * y.1.χ) =
      E₁.val (CompletedUnramifiedIntegers p K).subtype (b₁ t) ((Loc.algHom (fun _ => k) * y.1.χ : Kˣ →ₜ* ℂ_[p]ˣ).comp (Vec.GroupRingFactorisation.exists_sec (𝔈 := 𝔈) hU).choose) *
        (∏ σ : cmType K t, ((m σ + k - 1).toNat.factorial : ℂ_[p]) * (κ σ.1 : ℂ_[p]) ^ (m σ + k)) * (μ : ℂ_[p]) :=
    mul_right_cancel₀ hc (by rw [ez, zμ, hprod]; ring)
  refine ⟨algebraMap ℂ_[p] C μ * ((χ₀ * y.2) (𝒯.S.π primeUnit₂) : C) ^ (y.1.n / 2), ⟨A₂, dA₂, eA₂⟩, ?_⟩
  rw [hu, valC]
  simp only [map_mul]
  ring

end ArtinAllFieldsProofs.RankOneLaplace
