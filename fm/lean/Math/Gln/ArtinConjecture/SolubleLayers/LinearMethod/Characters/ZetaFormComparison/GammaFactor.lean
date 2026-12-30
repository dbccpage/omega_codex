import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.ZetaFormComparison.PluckerDependence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.EpsilonFactor
noncomputable section
namespace ArtinSoluble.L.CharacterCase.ZetaFormComparison
open C C.Mix C.Zeta.Flip Filter Function
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {χ : Z.Twist K}

theorem toZ_loc (g s) : B.toZ.loc (toAbsoluteGalois p g) s = toAbsoluteGalois p (B.dec g s) := by simpa [B.dec_apply, B.dec₀_eq] using B.toZ.loc_mul_left 1 (toAbsoluteGalois p g) s

theorem fld (hK : Ground B K) (v s) : s ∈ (P.F v).fixingSubgroup ↔ B.toZ.loc (toAbsoluteGalois p (P.g v)) s ∈ fixedGrp K := by rw [toZ_loc, Join.mem_fixed hK.fixed, P.fld]

theorem ev_loc (hK : Ground B K) {k S χ'} (h : IsAlgSeq B.toZ T χ k S χ') (v) :
    ∀ᶠ m in NatHyperfilter, ∀ s : P.G v, χ' m (B.toZ.loc (toAbsoluteGalois p (P.g v)) s) = ((χ (P.loc v s) : Qp p) : ℂ_[p]) := by
  refine (Join.ev_loc h (toAbsoluteGalois p (P.g v))).mono fun m e s => (e ⟨s, (fld hK v s).1 s.2⟩).trans (congrArg (fun x : (Qp p)ˣ => (x.1 : ℂ_[p])) ?_)
  let a : K.toSubgroup := ⟨(ofAbsGaloisRat p (toAbsoluteGalois p (P.g v)))⁻¹ * P.g v, hK.fixed _ (by simp)⟩
  refine (congrArg χ (Subtype.ext ?_)).trans (show χ (a * P.loc v s * a⁻¹) = _ by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])
  simpa [a, B.dec_apply, B.dec₀_eq, mul_assoc] using B.toZ.dec_mul_left 1 (toAbsoluteGalois p (P.g v)) s

theorem exists_unit {F : PField p} [FiniteDimensional ℚ_[p] F] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (hW : Big F W) (hT : IsLevel K T)
    (φ : 𝒢 →ₜ* Cl K.toSubgroup T) {δ : Iwasawa (Rec.CompletedUnramifiedIntegers p F) 𝒢} (u : IsUnit δ) : ∃ θ, IsUnit θ ∧ ∀ χ (ψ : Rec.Char p (Cl K.toSubgroup T)), IsPt T χ →
      (∀ g, ψ (toCl _ T g) = χ g) → Mix.ev T W χ θ = algebraMap ℂ_[p] _ (Rec.Char.val (ψ.comp φ) δ) := by
  have := System.zpFinite hT
  have : ∀ δ : Iwasawa (Rec.CompletedUnramifiedIntegers p F) 𝒢, ∃ θ, ∀ χ (ψ : Rec.Char p (Cl K.toSubgroup T)), IsPt T χ →
      (∀ g, ψ (toCl _ T g) = χ g) → Mix.ev T W χ θ = algebraMap ℂ_[p] _ (Rec.Char.val (ψ.comp φ) δ) := fun δ => by
    obtain ⟨θ, e⟩ := Proj.comp_mem_iwasawaFunctions (W := W) (R := Rec.CompletedUnramifiedIntegers p F) (fun c m => (hW fun _ => ⟨c, m⟩).imp fun b l => l.unique (.const c)) φ (ω := 1)
      (fun g => by simp [Rec.Char.toC]) (f := fun χ => χ.val δ) ⟨δ, rfl⟩
    refine ⟨θ, fun χ ψ pt q => ?_⟩
    rw [← pt.eq_ev hT (Proj.ev W ψ) fun g => (Proj.ev_of ..).trans (congrArg (Mix.emb ·.1) (q g))]
    exact (congrFun e ψ).trans (by rw [one_mul])
  choose θ e using this
  obtain ⟨ε, q⟩ := u.exists_right_inv
  have pt : IsPt T (1 : Z.Twist K) := ⟨fun _ _ _ _ => rfl, by simp⟩
  refine ⟨θ δ, isUnit_of_mul_isUnit_left (y := θ ε) (by_contra fun n => (pt.norm_lt hT n).ne ?_), e δ⟩
  rw [map_mul, e _ _ 1 pt fun _ => rfl, e _ _ 1 pt fun _ => rfl, ← map_mul, ← map_mul, q, map_one, map_one, norm_one]

theorem prod_fac {F : PField p} [FiniteDimensional ℚ_[p] F] {a} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} (hs : IsList F s) {l : Rec.Emb p F → ℤ} (h : ∀ b i, 1 ≤ l (Rec.emb F (s b i)) ↔ b = t) :
    ∏ τ, ((l τ - 1).toNat.factorial : ℂ_[p]) / (-l τ).toNat.factorial =
      (∏ i, ((l (Rec.emb F (s t i)) - 1).toNat.factorial : ℂ_[p])) / ∏ i, ((-l (Rec.emb F (s (!t) i))).toNat.factorial : ℂ_[p]) := by
  have bij : Bijective fun x : Bool × Fin a => Rec.emb F (s x.1 x.2) :=
    ⟨fun x y e => hs.bij.1 (AlgHom.ext fun c => (algebraMap (Qp p) ℂ_[p]).injective (DFunLike.congr_fun e c)),
      (Rec.emb_surjective F).forall.2 fun σ => (hs.bij.2 (σ.toAlgHom.comp F.val)).imp fun x => congrArg (AlgHom.comp _)⟩
  have x : ∀ i, (-l (Rec.emb F (s t i))).toNat = 0 := fun i => by have := (h t i).2 rfl; omega
  have y : ∀ i, (l (Rec.emb F (s (!t) i)) - 1).toNat = 0 := fun i => by have := (h (!t) i).not.2 (by simp); omega
  have two : ∀ f : Bool → ℂ_[p], ∏ b, f b = f t * f (!t) := fun f => by cases t <;> simp [mul_comm]
  rw [← bij.prod_comp, Fintype.prod_prod_type, two]
  simp only [x, y, Nat.factorial_zero, Nat.cast_one, div_eq_mul_inv, inv_one, mul_one, one_mul, Finset.prod_inv_distrib]

variable (P t) in
def Step (v : P.V) (k : GQ → ℤ) (r u : ℂ_[p]) (S : Set QPlace) (χ : GQ → ℂ_[p]) : Prop :=
  ∀ I, Z.IsFinitePlaceSet (fixedGrp K) I → I ⊆ S → B.toZ.inducedPlace (toAbsoluteGalois p (P.g v)) ∉ I →
    r * (halfSystemType B t).val (fixedGrp K) S I χ = u * (∏ i, ((k (P.emb t ⟨v, i⟩) - 1).toNat.factorial : ℂ_[p])) /
      (∏ i, ((-k (P.emb (!t) ⟨v, i⟩)).toNat.factorial : ℂ_[p])) * (halfSystemType B t).val (fixedGrp K) S (I ∪ Z.primeOf (fixedGrp K) (B.toZ.inducedPlace (toAbsoluteGalois p (P.g v)))) χ

variable (z t)

theorem exists_step (hK : Ground B K) {v : P.V} {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Rec.Ab (P.F v) 𝒢) (U : Rec.Unif p (P.F v))
    {C : ℂ_[p]} (hC : ‖C‖ * Rec.rootDisc p (P.F v) = 1) : ∃ y u, IsWtUnit u ∧ ∀ {T χ k S χ'} {ψ : Rec.Char p 𝒢}, IsLevel K.toSubgroup T → (halfSystemType B t).Crit k →
    IsAlgSeq (K := K) B.toZ T χ k S χ' → (∀ g, ψ (A.gal g) = χ (P.loc v g)) → (k 1 + k Qb.conj = 0 → ¬ IsMonomial (P.F v).fixingSubgroup (mu P χ v)) →
    ∃ l, Rec.HasIntegerWeights (ψ.on A.art) l ∧ (∀ b i, l (Rec.emb _ (P.s v b i)) = k (P.emb b ⟨v, i⟩)) ∧ (∀ b i, 1 ≤ l (Rec.emb _ (P.s v b i)) ↔ b = t) ∧
      (∃ y ≠ 0, Rec.smooth (ψ.on A.art) l y ≠ 1) ∧
      ∀ᶠ m in NatHyperfilter, Step P t v k (ψ.toC y * ((-1) ^ (∑ i, l (Rec.emb _ (P.s v (!t) i))) * C * Rec.gammaStar z U (ψ.on A.art) l)) (u k) (S m) (χ' m) := by
  obtain ⟨C', a, hC', a1, γ⟩ := (good B t).val_gamma A (fld hK v) z U
  have a0 : a ≠ 0 := by rintro rfl; simp at a1
  have C0 : C' ≠ 0 := by rintro rfl; simp at hC'
  have n1 : ∀ l, ‖Rec.algChar (p := p) l a‖ = 1 := fun l => by
    rw [Rec.algChar, norm_prod]; exact Finset.prod_eq_one fun τ _ => by rw [norm_zpow, Rec.norm_emb, a1, one_zpow]
  have onE : ∀ (ψ : Rec.Char p 𝒢) {a} (h : a ≠ 0), ψ.on A.art a = ψ.toC (A.art (.mk0 a h)) := fun ψ a h => by simp [Rec.Char.on, h]
  choose σ hσ using Rec.emb_surjective (P.F v)
  obtain ⟨w, hw⟩ : ∃ w : (GQ → ℤ) → Rec.Emb p (P.F v) → ℤ, ∀ k τ, w k τ = k (toAbsoluteGalois p (P.g v) * B.toZ.loc (toAbsoluteGalois p (P.g v)) (σ τ)) := ⟨_, fun _ _ => rfl⟩
  refine ⟨A.art (.mk0 a a0), fun k => (-1) ^ (∑ i, w k (Rec.emb _ (P.s v (!t) i))) * (C / C') * Rec.algChar (w k) a, ⟨fun k => ?_, fun k l => ?_⟩, ?_⟩
  · rw [norm_mul, norm_mul, n1, norm_div, (eq_inv_of_mul_eq_one_left hC).trans (eq_inv_of_mul_eq_one_left hC').symm]; simp [C0]
  · simp only [Rec.algChar, hw, Pi.add_apply, Pi.zero_apply, Finset.sum_add_distrib, zpow_add₀ (neg_ne_zero.2 (one_ne_zero' ℂ_[p])),
      fun τ : Rec.Emb p (P.F v) => zpow_add₀ ((map_ne_zero τ).2 a0), Finset.prod_mul_distrib, Finset.sum_const_zero, zpow_zero, Finset.prod_const_one]
    ring
  intro T χ k S χ' ψ hT cr sq e mono
  have lc : ∀ᶠ m in NatHyperfilter, ∀ s : P.G v, ψ.toC (A.gal s) = χ' m (B.toZ.loc (toAbsoluteGalois p (P.g v)) s) := (ev_loc hK sq v).mono fun m h s => by rw [h, ← e]; rfl
  obtain ⟨m, x, y⟩ := (lc.and sq.alg).exists
  obtain ⟨l, wt, el, ne⟩ := y.2.hasWts A (fld hK v) z U x
  have wl : w k = l := funext fun τ => by rw [hw, ← el, hσ]
  have ek : ∀ b i, l (Rec.emb _ (P.s v b i)) = k (P.emb b ⟨v, i⟩) := fun b i => by simp [el, toZ_loc, B.dec_apply, mul_assoc, Places.emb]
  have pos : ∀ b i, 1 ≤ l (Rec.emb _ (P.s v b i)) ↔ b = t := fun b i => by rw [ek]; exact ((cr _).trans mem_half).trans (by rw [TypesAndFrames.side_s P hK])
  have nt : ∃ y ≠ 0, Rec.smooth (ψ.on A.art) l y ≠ 1 := by
    refine by_contra fun n => n (ne fun q => mono q ⟨P.F v, inferInstance, l, rfl, fun U x hx => ?_⟩).1
    push Not at n
    rw [← eq_of_div_eq_one (n _ U.ne), onE _ U.ne, ← A.symbol U x hx, mu_eq, ← e]; rfl
  refine ⟨l, wt, ek, pos, nt, ?_⟩
  filter_upwards [Join.ev_isLev hK.fixed hT sq.level, sq.alg, lc] with m hS al lc I hI le n
  rw [γ _ I _ k ψ l hS hI le n al.1 al.2 cr lc wt nt, Rec.gammaStar, prod_fac (P.list v) pos, Rec.smooth, onE _ a0]
  simp only [wl, ek]
  have : Rec.algChar l a ≠ 0 := norm_ne_zero_iff.1 (by simp [n1])
  field_simp

theorem exists_local (hK : Ground B K) {v : P.V} (hW : Big (P.F v) W) : ∃ u, IsWtUnit u ∧ ∀ T, IsLevel K.toSubgroup T →
    ∀ d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T)), P.IsDets d → ∃ δ, IsUnit δ ∧ ∀ {χ k S χ' c}, IsPt T χ → (halfSystemType B t).Crit k → IsAlgSeq B.toZ T χ k S χ' →
    P.IsCharacterMultivector z t χ k (fun v => Mix.ev T W χ ∘ d v) c → (k 1 + k Qb.conj = 0 → ¬ IsMonomial (P.F v).fixingSubgroup (mu P χ v)) →
    ¬ Set.EqOn (mu P χ v) PadicHodge.epsL (P.F v).fixingSubgroup ∧ ∃ r, (∀ᶠ m in NatHyperfilter, Step P t v k r (u k) (S m) (χ' m)) ∧
      ∀ h : Fin (P.a v) → PadicAbsoluteGaloisGroup₂ p → Qp p, (∀ j, h j ∈ ArtinSoluble.P.Z1 (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (mu P χ v))) →
        Mix.ev T W χ δ * algebraMap ℂ_[p] _ (Matrix.of fun i j => expStar z (mu P χ v) (P.s v (!t) i) (h j)).det =
          algebraMap ℂ_[p] _ r * (Matrix.of fun i j => Gal.val (c v i) fun g => Mix.emb (h j g)).det := by
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := Rec.exists_ab _ B.odd (CriticalPoints.exists_root P hK v)
  have U : Rec.Unif p (P.F v) := Classical.arbitrary _
  obtain ⟨d₀, h₀⟩ := exists_isDet₀ A (CriticalPoints.finrank P v)
  obtain ⟨C, hC, δ, uδ, ε⟩ := exists_epsilon A B.seven_le (P.list v) h₀ z U t
  obtain ⟨y, u, hu, step⟩ := exists_step z t hK A U hC
  refine ⟨u, hu, fun T hT d hd => ?_⟩
  have := System.zpFinite hT
  obtain ⟨w, ew⟩ := DetMap.ev_dets hT hd A h₀
  obtain ⟨φ, hφ⟩ := A.gal_univ _ ((toCl _ T).comp (P.loc v))
  obtain ⟨θ, uθ, eθ⟩ := exists_unit hW hT φ (((Group.isUnit y).map (Iwasawa.of _)).mul uδ)
  refine ⟨w⁻¹ * θ, w⁻¹.isUnit.mul uθ, @fun χ k S χ' c pt cr sq hc mono => ?_⟩
  obtain ⟨ψ, e, eθ⟩ : ∃ ψ : Rec.Char p 𝒢, (∀ g, ψ (A.gal g) = χ (P.loc v g)) ∧ Mix.ev T W χ θ = algebraMap ℂ_[p] _ (ψ.toC y * ψ.val δ) := by
    obtain ⟨ψ, e⟩ := PointsOnArcs.descend pt
    exact ⟨ψ.comp φ, fun g => (congrArg ψ (DFunLike.congr_fun hφ g)).trans (e _), by rw [eθ χ ψ pt e, RingHom.map_mul, Rec.Char.val_of]⟩
  have reg := CriticalPoints.reg hK ⟨pt, cr, _, _, sq⟩ A e
  have eμ : ∀ g : P.G v, mu P χ v g = ψ (A.gal g) := fun g => by rw [mu_eq, e]
  obtain ⟨l, wt, ek, pos, nt, st⟩ := step hT cr sq e mono
  refine ⟨fun q => reg.2 (DFunLike.ext _ _ (A.gal_surj.forall.2 fun g => by rw [← eμ, A.eps_gal, q g.2])), _, st, fun h m => ?_⟩
  have gal : A.toGal ψ = fun s => (mu P χ v s).1 := funext fun s => by
    unfold Rec.Ab.toGal; split_ifs with m
    · rw [← eμ]
    · simp [mu, Lines.inK, (P.fld v s).not.1 m]
  obtain ⟨E, hE, dag⟩ := hc v
  replace hE : ∀ i, Rec.IsExp (P.F v) z (A.toGal ψ) (P.s v t i) (l (Rec.emb _ (P.s v t i))) (E i) := fun i => by rw [gal, ek]; exact hE i
  have cE := fun i => (hE i).isCocycle
  have ch : ∀ j, Rec.IsCocycle (P.F v) (A.toGal ψ) fun g => (h j g : ℂ_[p]) := fun j => ⟨fun a x b y => by
    rw [gal, show h j (a * b) = h j a + mu P χ v a * h j b from (m j).1 a x b y]; simp only [PadicComplex.coe_eq, map_add, map_mul],
    (continuous_algebraMap (Qp p) ℂ_[p]).comp_continuousOn ((m j).2 .id)⟩
  obtain ⟨x, hx, -⟩ := existsUnique_wedge h₀ (CriticalPoints.finrank P v) reg cE ch
  have key := (isDagger_iff h₀ (CriticalPoints.finrank P v) (algebraMap ℂ_[p] (𝕌 p)) (Mix.ev T W χ w) reg cE (c := c v)).1
  rw [show (fun g => algebraMap ℂ_[p] (𝕌 p) (ψ.toC (A.gal g))) = fun s => (Mix.up χ (P.loc v s) : 𝕌 p) from funext fun g => congrArg (Mix.emb ·.1) (e g)] at key
  have em : ∀ x : Qp p, algebraMap ℂ_[p] (𝕌 p) x = Mix.emb x := fun x => congrArg _ (PadicComplex.coe_eq ..)
  simp only [em, ← ew χ ψ pt e] at key
  replace key := (key dag).2 (fun j g => (h j g : ℂ_[p])) x ch hx
  simp only [em] at key
  apply mul_left_cancel₀ (w.isUnit.map (Mix.ev T W χ)).ne_zero
  rw [mul_left_comm _ (algebraMap ℂ_[p] (𝕌 p) _), key, ← mul_assoc, ← map_mul, w.mul_inv_cancel_left, eθ, ← map_mul, ← map_mul, mul_assoc,
    ε ψ _ l E h x eμ wt (fun i => by have := (pos (!t) i).not.2 (by simp); omega) nt hE m hx, ← mul_assoc]

end ArtinSoluble.L.CharacterCase.ZetaFormComparison
