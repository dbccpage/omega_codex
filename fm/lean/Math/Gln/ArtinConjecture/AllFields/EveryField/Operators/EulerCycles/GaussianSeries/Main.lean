import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.Fraction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CubeLemmas
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Filter Topology Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Weight IsCc ext0 algHom)
open ArtinSoluble.L.Op (Quad Idx AllEmbeddings complexTwistedRep)
attribute [-simp] coe_units_inv
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} (𝔰 : Stage Q K F)
  [NeZero N] {S : Set (Pl K)} {𝒱 : Weight N} (w : AllEmbeddings 𝒦 → ℤ) {Y : Set (Mat K N N)}
open Kron (IsTest)
open ArtinSoluble.L.Op (Good subs)
open ArtinSoluble.Z.K (map_cob cob_sub cob_cob)

theorem det_congr {T : Set (Pl K)} {y y' : Mat K N N} (h : idem T • y = idem T • y') {v} (m : v ∈ T) : ev v y.det = ev v y'.det := by
  simpa only [det_smul, _root_.map_mul, _root_.map_pow, ArtinSoluble.Z.K.Ad.ev_idem, m, if_true, one_pow, one_mul] using congrArg (fun y => ev v (det y)) h

theorem smul_pt (l ξ : SquareMatrix₁₃ N K) : idem (wild (p * 𝔰.j) K)ᶜ • 𝔰.pt l ξ = idem (wild (p * 𝔰.j) K)ᶜ • l.map (algebraMap K (Af K)) := by
  have z {T} (h : T ⊆ wild (p * 𝔰.j) K) : idem (wild (p * 𝔰.j) K)ᶜ * idem T = 0 := by rw [mul_comm, ← MayerVietoris₅.idem_mul h, mul_assoc, idem_mul_compl, mul_zero]
  have u := Set.union_subset_iff.1 (MayerVietoris₅.wild_mul (p := p) (j := 𝔰.j) (K := K)).ge
  simp only [Stage.pt, smul_add, smul_smul, z u.1, z u.2, zero_smul, zero_add, MayerVietoris₅.idem_mul le_rfl]

theorem fourier_congr {Y'} {l : SquareMatrix₁₃ N K} (h : ∀ ξ, 𝔰.pt l ξ ∈ Y ↔ 𝔰.pt l ξ ∈ (Y' : Set _)) : 𝔰.fourier Y l = 𝔰.fourier Y' l := by simp only [Stage.fourier, h]

theorem fourier_null {l : SquareMatrix₁₃ N K} (h : ∀ ξ, 𝔰.pt l ξ ∉ Y) : 𝔰.fourier Y l = 0 :=
  (fourier_congr 𝔰 (Y' := ∅) (by simpa)).trans (congrFun (𝔰.fourier_zero (by simp)) l)

theorem vertex_act (γ) (v : MatrixSiteVertex k K N) : Tm.vx (𝔰.basis N) (𝔰.ρ N) (MatrixSiteVertex.act γ v) = 𝔰.ρ N γ • Tm.vx (𝔰.basis N) (𝔰.ρ N) v := by
  refine ArtinSoluble.L.Op.FramedVertex.ext (_root_.map_mul ..) ((Submodule.map_comp ..).symm.trans (.trans ?_ (Submodule.map_comp ..)))
  exact congrArg (Submodule.map · v.2) (LinearMap.ext fun l => (𝔰.ρ_eq N γ l).symm)

theorem cob_lin {V M : Type} [AddCommGroup M] [Module ℂ_[p] M] (b : List V → M →ₗ[ℂ_[p]] ℂ_[p]) (t h) : cob b t h = cob (b · h) t := map_cob (LinearMap.applyₗ h) b t

variable (S 𝒱) in
def IsSum (G : Set (Mat K N N) → WildTestFunctions 𝒦 𝒱 → ℂ_[p]) : Prop := ∀ (E : Ent 𝒦 𝒱) (ℓ : ℂ_[p] →+ ℂ), (∀ c x, ℓ (Q.ι c * x) = c * ℓ x) →
  ∃ ω : SquareMatrix₁₃ N K → Witt p → ℂ, (∀ l, ω l 0 = 0) ∧ ∀ Y, IsTest (invOn N S) Y → HasSum (fun l => ω l (𝔰.fourier Y l)) (ℓ (G Y (E.wl Q.ι)))

variable {𝔰 w} (hS : 𝔰.IsModulus S)
include hS

theorem isSeries {G : (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} {G'} (su : IsSum 𝔰 S 𝒱 G') (eq : ∀ Y, IsTest (invOn N S) Y → ∀ W : WildTestFunctions 𝒦 𝒱, G (fn 𝔰 w Y W) = G' Y W) :
    IsSeries S (wild (p * 𝔰.j) K) (alg 𝔰 S 𝒱 w) Q.ι G := by
  intro ℓ hℓ h m
  revert ℓ; revert h
  refine ent_ind hS (fun Y t E ℓ hℓ => ?_) (fun _ _ => ⟨0, by simp⟩) (fun f g a b ℓ hℓ => ?_) fun c f a ℓ hℓ => ?_
  rotate_left
  · obtain ⟨⟨ω, a⟩, ω', b⟩ := And.intro (a ℓ hℓ) (b ℓ hℓ)
    exact ⟨ω + ω', fun φ o => by simpa only [Pi.add_apply, mul_add, _root_.map_add] using (a φ o).add (b φ o)⟩
  · simpa using a (ℓ.comp (.mulLeft c)) fun d x => (congrArg ℓ (mul_left_comm _ _ _)).trans (hℓ _ _)
  obtain ⟨ω, ω0, hω⟩ := su E ℓ hℓ
  generalize E.wl Q.ι = W at hω
  refine ⟨fun l => ω l.val (𝔰.fourier Y l.val), fun φ o => ?_⟩
  have := isCompact_iff_compactSpace.1 t.1
  have lc : IsLocallyConstant fun y : Y => φ y := (IsLocallyConstant.iff_eventually_eq _).2 fun y => continuousAt_subtype_val.eventually (o.smooth y (t.3 y.2))
  have tc (c) : IsTest (invOn N S) {y ∈ Y | φ y = c} := by
    rw [show {y ∈ Y | φ y = c} = Subtype.val '' {y : Y | φ y = c} by ext; simp [and_comm]]
    exact ⟨(lc.isClosed_fiber c).isCompact.image continuous_subtype_val, t.2.isOpenMap_subtype_val _ (lc.isOpen_fiber c), (Subtype.coe_image_subset _ _).trans t.3⟩
  obtain ⟨C, hC⟩ : ∃ C : Finset ℂ, ∀ y ∈ Y, φ y ∈ C := ⟨lc.range_finite.toFinset, fun y m => lc.range_finite.mem_toFinset.2 ⟨⟨y, m⟩, rfl⟩⟩
  have e : Q.ι ∘ φ * fn 𝔰 w Y W = ∑ c ∈ C, Q.ι c • fn 𝔰 w {y ∈ Y | φ y = c} W := funext fun y => by
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, fn_apply]
    by_cases m : sl (wild p K) y ∈ Y; swap
    · simp [m]
    simp only [Set.mem_sep_iff, m, true_and, if_true, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, hC _ m, mul_eq_mul_right_iff]
    refine or_iff_not_imp_right.2 fun n => congrArg Q.ι (o.off y (fun u hu z => ?_) _ (t.3 m) (smul_sl (by simp [MayerVietoris₅.wild_mul])).symm)
    by_cases wi : u ∈ wild p K; swap
    · exact t.3 m u hu ((det_congr (smul_sl le_rfl) wi).trans z)
    obtain ⟨v, rfl⟩ := (mem_wild_iff_exists_place 𝔰).1 wi
    refine n (Finset.prod_eq_zero (Finset.mem_univ v) (extendByZero_of_not_isUnit₅ _ ?_))
    rw [isUnit_iff_isUnit_det, ArtinSoluble.L.Op.ThetaComparison.det_map', 𝔰.X.π_eq, isUnit_iff_ne_zero, not_not, map_eq_zero]; exact z
  simp only [e, map_sum, _root_.map_smul, smul_eq_mul, hℓ, eq _ (tc _)]
  refine (hasSum_sum fun c _ => ((Units.val_injective.hasSum_iff fun l n => ?_).2 (hω _ (tc c))).mul_left c).congr_fun fun l => ?_
  · obtain ⟨v, a, b⟩ := Set.exists_of_ssubset hS.2
    have z : l.det = 0 := not_not.1 fun h => n ((isUnit_iff_isUnit_det l).2 (Ne.isUnit h))
    rw [fourier_null 𝔰 fun ξ m => t.3 m.1 v a (by rw [det_congr (smul_pt 𝔰 l ξ) b, ArtinSoluble.L.Op.ThetaComparison.det_map', z, _root_.map_zero, _root_.map_zero]), ω0]
  have key {ξ} (m : 𝔰.pt l.val ξ ∈ Y) : φ (𝔰.pt l.val ξ) = φ (rat l).val := o.off _ (t.3 m) _ (fun v _ => ((rat l).det.isUnit.map (ev v)).ne_zero) (smul_pt 𝔰 _ ξ)
  simp only [Function.comp_apply]
  rw [Finset.sum_eq_single (φ (rat l).val), fourier_congr 𝔰 (Y := {y ∈ Y | φ y = φ (rat l).val}) (Y' := Y) fun ξ => and_iff_left_of_imp key]
  · intro c _ n; rw [fourier_null 𝔰 fun ξ m => n (m.2.symm.trans (key m.1)), ω0, mul_zero]
  · intro n; rw [fourier_null 𝔰 (Y := {y ∈ Y | φ y = φ (rat l).val}) (l := l.val) fun ξ m => n (m.2 ▸ hC _ m.1), ω0, mul_zero]

theorem goodOn (h : IsTest (invOn N S) Y) {v : (GeneralLinearOver K N × GeneralLinearOver K N) × CoordSubspace K N} (ne : v.2 ≠ ⊤) : hom k v.2 = ⊥ ∨ GoodOn p 𝔰.j (hom k v.2) Y := by
  refine (eq_or_ne v.2 ⊥).imp (fun e => (congrArg _ e).trans hom_bot) fun n y hy => ?_
  have key (U) (d : IsDegenerateHomSimplex [homSiteVertex k v, (1, U)]) (a : Has p 𝔰.j (hom k v.2 ⊔ U) y) (b : Kills 𝔰.j (hom k v.2 ⊓ U) y) : False := by
    refine (d.disjoint (T := ∅) 𝔰.prime).ne_of_mem ((test_dom hS h).3 hy) ⟨?_, ?_, fun V _ => subset_closure ⟨0, by simp [parab], by simp⟩⟩ rfl
    · simp only [List.mem_pair, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]; exact a
    · simp only [List.mem_pair, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]; exact b
  exact ⟨fun a => key ⊥ (isDegenerateHomSimplex_iff.2 ⟨v.2, .inl ⟨ne, by simp [homSiteVertex]⟩⟩) (by rwa [sup_bot_eq]) (by rw [inf_bot_eq]; exact MayerVietoris₅.kills_bot),
    fun a => key ⊤ (isDegenerateHomSimplex_iff.2 ⟨v.2, .inr ⟨n, by simp [homSiteVertex]⟩⟩) (by rw [sup_top_eq]; exact MayerVietoris₅.near_univ) (by rwa [inf_top_eq])⟩

theorem good (h : IsTest (invOn N S) Y) {t : List ((GeneralLinearOver K N × GeneralLinearOver K N) × CoordSubspace K N)} (i : MayerVietoris₅.Inc t) (ne : ∀ v ∈ t, ¬ v.2 = ⊤) :
    Good 𝔰.cut (subs Prod.snd (t.map (homSiteVertex k))) (𝔰.fourier Y) := by
  refine Good.mono (𝒰 := subs (fun v => hom k v.2) t) ?_ le_rfl (Set.forall_mem_image.2 (List.forall_mem_map.2 fun v m => ⟨v, m, rfl⟩))
  refine 𝔰.good_fourier (test_dom hS h) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ -
    exact List.Pairwise.forall_of_forall_of_flip (R := fun a b => hom k a.2 ≤ hom k b.2 ∨ hom k b.2 ≤ hom k a.2) (fun _ _ => .inl le_rfl)
      (List.Pairwise.imp (fun h => .inl (gc.monotone_u h)) i) (List.Pairwise.imp (fun h => .inr (gc.monotone_u h)) i) ha hb
  rintro _ ⟨v, m, rfl⟩
  exact goodOn hS h (ne v m)

omit hS in
theorem exists_least {t : List ((GeneralLinearOver K N × GeneralLinearOver K N) × CoordSubspace K N)} (i : MayerVietoris₅.Inc t) : ∃ V ≠ ⊥, ∀ v ∈ t, v.2 = ⊥ ∨ V ≤ v.2 := by
  induction i with
  | nil => exact ⟨⊤, top_ne_bot, by simp⟩
  | @cons a t h _ ih =>
    simp only [List.forall_mem_cons]
    by_cases z : a.2 = ⊥
    exacts [ih.imp fun V k => ⟨k.1, .inl z, k.2⟩, ⟨a.2, z, .inr le_rfl, fun v m => .inr (h v m)⟩]

theorem exists_isSum_curveCocycle_sub_cob (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) : ∃ b : List ((GeneralLinearOver K N × GeneralLinearOver K N) × CoordSubspace K N) → (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    (∀ t, MayerVietoris₅.lo t ≠ ⊥ → ∀ h ∈ alg 𝔰 S 𝒱 w, b t h = 0) ∧ (∀ γ t, ∀ h ∈ alg 𝔰 S 𝒱 w, b (List.map (γ • ·) t) h = b t (h ∘ move .univ γ)) ∧
    ∀ t, MayerVietoris₅.Inc t → (∀ v ∈ t, ¬ v.2 = ⊤) → IsSum 𝔰 S 𝒱 fun Y W => Tm.val (vec 𝔰 w W) (𝔰.curveCocycle (t.map (homSiteVertex k)) (𝔰.fourier Y)) - cob b t (fn 𝔰 w Y W) := by
  have := Tm.nonempty_idx F N 𝔰.X
  obtain ⟨d, d', m, Sy, sy⟩ := exists_symbol lop
  obtain ⟨fr, hf⟩ := exists_fr w Sy hS
  obtain ⟨H, form, hH⟩ := exists_forms (Idx F N) (Q.emb 𝔰.s)
  obtain ⟨β, co, β0, cmp⟩ := (Tm.isK N 𝔰).exists_cob (I := (GeneralLinearOver K N × GeneralLinearOver K N) × CoordSubspace K N) 𝔰.eis (𝔰.ρ N) (fun γ i e => mul_eq_right.1 (congrArg Prod.fst e))
    (v := fun i => Tm.vx (𝔰.basis N) (𝔰.ρ N) (homSiteVertex k i)) (fun γ i => by rw [toMV_smul_eq_act, vertex_act]) (fun i => form _)
    (fun γ i z w => by rw [toMV_smul_eq_act, vertex_act, hH]) d d'
  generalize Q.per _ _ _ = per at cmp
  have this (t) : ∃ L : ((Idx F N → ℂ) × (Idx F N → ℂ) → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ α, L (Q.ι ∘ uncurry α) = per * β t α :=
    (exists_extend Q.ι (per • (β t).comp (LinearEquiv.curry ℂ ℂ _ _).toLinearMap)).imp fun _ h α => h _
  choose L hL using this
  have sp : ∀ h ∈ alg 𝔰 S 𝒱 w, fr h ∈ Submodule.span ℂ_[p] (.range fun α => Q.ι ∘ uncurry α) := by
    refine ent_ind hS (fun Y t E => ?_) (by simp) (fun _ _ => by rw [fr.map_add]; exact add_mem) fun c _ => by rw [fr.map_smul]; exact Submodule.smul_mem _ c
    obtain ⟨x, -, h, -⟩ := hf.entry hS sy lop E
    obtain ⟨n, ψ, r, -, e⟩ := ArtinSoluble.L.Op.ZetaOperatorConstruction.exists_rep (Tm.good_map_vertex_basis (good hS t .nil (by simp)) (𝔰.basis N) (𝔰.ρ N))
    rw [h Y t n ψ r e]
    exact Submodule.sum_smul_mem _ _ fun i _ => Submodule.subset_span ⟨_, rfl⟩
  have zero {t} (e : β t = 0) (h) (m : h ∈ alg 𝔰 S 𝒱 w) : L t (fr h) = 0 :=
    LinearMap.eqOn_span (g := 0) (by rintro _ ⟨α, rfl⟩; simp [hL, e]) (sp h m)
  refine ⟨fun t => L t ∘ₗ fr, fun t n => zero (β0 t (.inl ?_)), fun γ t h m => ?_, fun t i ne E ℓ hℓ => ?_⟩
  · refine ne_bot_of_le_ne_bot ((Submodule.map_ne_bot_iff (e := (𝔰.basis N).equivFun) (p := hom k (MayerVietoris₅.lo t))).2 fun e => n (bot_unique (hom_le (e.le.trans bot_le)))) ?_
    exact le_sInf (Set.forall_mem_image.2 fun v m => Submodule.map_mono (gc.monotone_u (MayerVietoris₅.mem_Icc m).1))
  · let π := Q.ι (rc 𝔰 γ).val.det • LinearMap.funLeft ℂ_[p] ℂ_[p] fun x : (Idx F N → ℂ) × (Idx F N → ℂ) => ((rc 𝔰 γ)⁻¹.val *ᵥ x.1, x.2 ᵥ* (rc 𝔰 γ).val)
    have : fr h = π (fr (h ∘ move .univ γ)) := funext fun x => .trans (by simp) (hf.eqv hS sy γ _ _ h m)
    rw [LinearMap.comp_apply, this]
    refine LinearMap.eqOn_span (f := L _ ∘ₗ π) (g := L t) ?_ (sp _ (translate_mem 𝔰 m _ _))
    rintro _ ⟨α, rfl⟩
    rw [hL, ← co.smul γ, ← hL, LinearMap.comp_apply]
    exact congrArg _ (funext fun x => (Q.ι.map_mul _ _).symm)
  by_cases len : t.length = Fintype.card (Idx F N); swap
  · refine ⟨0, fun _ => rfl, fun Y hY => ?_⟩
    have mem : fn 𝔰 w Y (E.wl Q.ι) ∈ alg 𝔰 S 𝒱 w := by rw [alg_eq 𝔰 (isLev hS)]; exact Submodule.subset_span ⟨Y, hY, _, (E.wl Q.ι).cc, rfl⟩
    simp only [cob_lin, LinearMap.comp_apply]
    rw [𝔰.curveCocycle_zero (good hS hY i ne) (.inl (by rwa [List.length_map, ← 𝔰.card_idx N])), MayerVietoris₅.cob_null fun s _ e => zero (β0 s (.inr (e ▸ len))) _ mem]; simp
  obtain ⟨u, rfl⟩ : ∃ u : Idx F N → _, ArtinSoluble.L.Op.tup u = t := ⟨fun j => t.get ((Fintype.equivFin _ j).cast len.symm),
    List.ext_getElem (List.length_ofFn.trans len.symm) (by simp only [ArtinSoluble.L.Op.tup, List.getElem_ofFn, Equiv.apply_symm_apply]; intros; rfl)⟩
  have mu (j) : u j ∈ ArtinSoluble.L.Op.tup u := List.mem_ofFn.2 ⟨Fintype.equivFin _ j, by rw [Equiv.symm_apply_apply]⟩
  obtain ⟨V, V0, hV⟩ := exists_least i
  obtain ⟨x, x1, x2, x3⟩ := hf.entry hS sy lop E
  obtain ⟨f, hf, x3⟩ := x3 V V0
  obtain ⟨ω, hω⟩ := hasSum_gauss Q.rank (ArtinSoluble.L.Op.Ker.not_real Q 𝔰.s) (fun j => form (Tm.vx (𝔰.basis N) (𝔰.ρ N) (homSiteVertex k (u j)))) (U₀ := homSubspaceCoords 𝔰 V)
    (fun j => (hV _ (mu j)).imp (fun e => by simp [Tm.vx, homSiteVertex, e, hom_bot]) fun e => Submodule.map_mono (gc.monotone_u e)) hf x.hR sy.lt
  refine ⟨fun l c => ℓ (c * per) * (x.Ψ (Q.e ∘ (𝔰.basis N).equivFun l) * ω ((𝔰.basis N).equivFun l)), by simp, fun Y hY => ?_⟩
  have g := good hS hY i ne
  obtain ⟨n, ψ, r, gψ, e⟩ := ArtinSoluble.L.Op.ZetaOperatorConstruction.exists_rep (Tm.good_map_vertex_basis g (𝔰.basis N) (𝔰.ρ N))
  have g' (a) : Good 𝔰.cut (.range fun j => (Tm.vx (𝔰.basis N) (𝔰.ρ N) (homSiteVertex k (u j))).U) (ψ a) :=
    (gψ a).mono le_rfl (Set.range_subset_iff.2 fun j => ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (mu j)), rfl⟩)
  have tp : ((ArtinSoluble.L.Op.tup u).map (homSiteVertex k)).map (Tm.vx (𝔰.basis N) (𝔰.ρ N)) = ArtinSoluble.L.Op.tup ((fun i => Tm.vx (𝔰.basis N) (𝔰.ρ N) (homSiteVertex k i)) ∘ u) := by
    simp only [ArtinSoluble.L.Op.tup, List.map_ofFn]; rfl
  have sum := (𝔰.basis N).equivFun.toEquiv.hasSum_iff.2
    (hasSum_sum (s := .univ) fun a _ => (hω _ (ArtinSoluble.L.Op.Ker.thetaAdmissible_mul_component Q (g' a).thetaAdmissible_of_good x.cc)).mul_right (ℓ (r a * per)))
  refine (congrArg₂ (HasSum · ·) (funext fun l => ?_) ?_).mpr sum
  · have e3 := congrFun e ((𝔰.basis N).equivFun l)
    rw [Function.comp_apply, LinearEquiv.symm_apply_apply] at e3
    simp only [e3, AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, map_sum, Function.comp_apply, LinearEquiv.coe_toEquiv]
    refine Finset.sum_congr rfl fun a _ => ?_
    push_cast
    rw [← _root_.map_intCast Q.ι, mul_assoc (Q.ι _), hℓ]; ring
  · simp only [cob_lin, LinearMap.comp_apply]
    rw [← cob_lin L, Tm.curveCocycle_eq 𝔰 g, e, Tm.val_ex (Tm.isK N 𝔰).1 (Tm.isUnit_matrixInBasis_coordVector F 𝔰.X _) gψ, x2 Y hY n ψ r e, map_sum, ← Finset.sum_sub_distrib, map_sum, tp,
      show Tm.mx (Tm.cv F 𝔰.X) (𝔰.basis N) = 𝔰.chart N from rfl, x1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hℓ, ← x3, _root_.map_smul, cob_lin]
    simp only [hL, ArtinSoluble.L.Op.Ker.Data.vec, cmp u _ (g' a) _ x.cc _ _ x.hP x.hR, ArtinSoluble.L.Op.Ker.Data.fr, ← smul_eq_mul per, ArtinSoluble.Z.K.cob_smul]
    simp only [smul_eq_mul, comp_def]
    exact congrArg ℓ (by ring)

theorem main (lop : IsCriticalRigidDominant 𝒱 w 𝔰.s) : ∃ G β : List (MatrixSiteVertex k K N) → (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    IsCo S (alg 𝔰 S 𝒱 w) (fun _ => G) ∧ IsCo S (alg 𝔰 S 𝒱 w) (fun _ => β) ∧ (∀ r, ∀ h ∈ alg 𝔰 S 𝒱 w, cob (G · h) r = 0) ∧
      ∀ r, IsSeries S (wild (p * 𝔰.j) K) (alg 𝔰 S 𝒱 w) Q.ι (G r) ∧ IsVal 𝔰 S 𝒱 w r (G r + cob β r) := by
  obtain ⟨T, hT, co, cl⟩ := exists_val hS lop
  obtain ⟨b, b1, b2, b3⟩ := exists_isSum_curveCocycle_sub_cob hS lop
  have mv (γ) : ∀ h ∈ alg 𝔰 S 𝒱 w, LinearMap.funLeft ℂ_[p] ℂ_[p] (move .univ γ) h ∈ alg 𝔰 S 𝒱 w := fun h m => translate_mem 𝔰 m _ _
  have val (r) (T' : (Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (e : ∀ h ∈ alg 𝔰 S 𝒱 w, T' h = T r h) : IsVal 𝔰 S 𝒱 w r T' := fun Y t Φ cc => by
    rw [e _ (by rw [alg_eq 𝔰 (isLev hS)]; exact Submodule.subset_span ⟨Y, t, Φ, cc, rfl⟩)]
    have := hasSum_val (vec 𝔰 w ⟨Φ, cc⟩) (𝔰.J N r Y)
    rwa [← hT r Y t] at this
  have ser (s) (i : MayerVietoris₅.Inc s) : IsSeries S (wild (p * 𝔰.j) K) (alg 𝔰 S 𝒱 w) Q.ι ⇑(T (s.map (homSiteVertex k)) - cob (susp (·.2 = ⊤) b) s) := by
    have J (Y) (t : IsTest (invOn N S) Y) := (𝔰.isJ N).eq (s.map (homSiteVertex k)) Y (test_dom hS t) (List.Pairwise.map _ (fun _ _ h => gc.monotone_u h) i)
      (List.forall_mem_map.2 fun v _ => or_left_comm.1 ((eq_or_ne v.2 ⊤).imp hom_eq_top.2 (goodOn hS t)))
    simp only [Stage.flag, Tm.susp_map, show ∀ v : (GeneralLinearOver K N × GeneralLinearOver K N) × CoordSubspace K N, (homSiteVertex k v).2 = ⊤ ↔ v.2 = ⊤ from fun _ => hom_eq_top] at J
    have i' : s.Pairwise fun x y => x.2 = ⊤ → y.2 = ⊤ := i.imp fun h e => eq_top_mono h e
    rw [Tm.cob_susp i']
    unfold susp at J ⊢
    split_ifs at J ⊢ with c
    · exact isSeries hS (b3 _ (i.sublist (List.dropLast_sublist _)) c.1) fun Y t W => by rw [LinearMap.sub_apply, hT _ Y t, J Y t]
    · exact isSeries hS (G' := 0) (fun _ _ _ => ⟨0, by simp⟩) fun Y t W => by simp [hT _ Y t, J Y t]
  generalize alg 𝔰 S 𝒱 w = 𝒮 at *
  let A : AddSubgroup ((Mat K N N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) := .ofSub {G | IsSeries S (wild (p * 𝔰.j) K) 𝒮 Q.ι G} ⟨_, ser [] .nil⟩ fun G a G' b ℓ hℓ h m => by
    obtain ⟨⟨ω, a⟩, ω', b⟩ := And.intro (a ℓ hℓ h m) (b ℓ hℓ h m)
    exact ⟨ω - ω', fun φ o => by simpa [← sub_eq_add_neg, mul_sub] using (a φ o).sub (b φ o)⟩
  let ρ (γ) : Module.Dual ℂ_[p] 𝒮 →+ Module.Dual ℂ_[p] 𝒮 := (LinearMap.restrict _ (mv γ)).dualMap.toAddMonoidHom
  have T1 (r) (d : IsDegenerateHomSimplex r) : 𝒮.dualRestrict (T r) = 0 := LinearMap.ext fun h => co.dead 1 r d h h.2
  have T2 (γ r) : 𝒮.dualRestrict (T (List.map (MatrixSiteVertex.act γ) r)) = ρ γ (𝒮.dualRestrict (T r)) := LinearMap.ext fun h => co.inv 1 γ r h h.2
  have T3 (r) : cob (fun r => 𝒮.dualRestrict (T r)) r = 0 := (map_cob ..).symm.trans (LinearMap.ext fun h => cl r h h.2)
  obtain ⟨β, β1, β2, β3⟩ := of_inc ρ (A.map 𝒮.dualRestrict.toAddMonoidHom) _ T1 T2 T3 (fun s => 𝒮.dualRestrict (susp (·.2 = ⊤) b s))
    (by
      rintro s (h | h) <;> rw [Tm.map_susp]
      · exact Tm.susp_none fun v m => ne_top_of_le_ne_top h (MayerVietoris₅.mem_Icc m).2
      · exact Tm.susp_zero fun _ => LinearMap.ext fun f => b1 _ (ne_bot_of_le_ne_bot h (MayerVietoris₅.lo_anti (List.dropLast_subset _))) f f.2)
    (fun γ s => by
      simp only [Tm.susp_map, Tm.map_susp]
      exact congrArg₂ (susp · · s) (funext fun v => propext (map_eq_top_iff (MayerVietoris₅.iso γ) (a := v.2))) (funext fun t => LinearMap.ext fun f => b2 γ t f f.2))
    fun s i => by rw [← map_cob, ← _root_.map_sub]; exact ⟨_, ser s i, rfl⟩
  obtain ⟨β, rfl⟩ : ∃ β' : List (MatrixSiteVertex k K N) → _, (fun r => 𝒮.dualRestrict (β' r)) = β := Subspace.dualRestrict_surjective.comp_left β
  choose G se e using fun r => AddSubgroup.mem_map.1 (β3 r)
  simp only [LinearMap.toAddMonoidHom_coe] at e β2
  have mk (B : List (MatrixSiteVertex k K N) → _) (a : ∀ r, IsDegenerateHomSimplex r → 𝒮.dualRestrict (B r) = 0) (b : ∀ γ r, 𝒮.dualRestrict (B (List.map (MatrixSiteVertex.act γ) r)) = ρ γ (𝒮.dualRestrict (B r))) :
      IsCo S 𝒮 fun _ => B := ⟨fun _ r d h m => LinearMap.congr_fun (a r d) ⟨h, m⟩, fun _ _ _ _ _ _ => rfl, fun _ γ r h m => LinearMap.congr_fun (b γ r) ⟨h, m⟩⟩
  refine ⟨G, β, mk G (fun r d => ?_) fun γ r => ?_, mk β β1 β2, fun r h m => ?_, fun r => ⟨se r, val r _ fun h m => ?_⟩⟩
  · rw [e, T1 r d, MayerVietoris₅.cob_null fun t u _ => β1 t (dead_of_subset d u), sub_zero]
  · simp only [e, T2, ArtinSoluble.Z.K.cob_map, β2, _root_.map_sub, map_cob (ρ γ)]
  · have : 𝒮.dualRestrict (cob G r) = 0 := by simp only [map_cob 𝒮.dualRestrict, e]; rw [cob_sub, T3, cob_cob, sub_zero]
    exact (cob_lin ..).symm.trans (LinearMap.congr_fun this ⟨h, m⟩)
  · have : 𝒮.dualRestrict (G r + cob β r) = 𝒮.dualRestrict (T r) := by rw [_root_.map_add, e, map_cob, sub_add_cancel]
    exact LinearMap.congr_fun this ⟨h, m⟩

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
