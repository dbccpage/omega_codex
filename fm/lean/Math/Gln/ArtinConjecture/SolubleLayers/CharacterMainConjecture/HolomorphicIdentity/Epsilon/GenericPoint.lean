import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.BoundedHolomorphicRing
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SpreadingIdentities
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.HolomorphicIdentity.Epsilon.HodgeStarRatio
noncomputable section
namespace ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
open Iwasawa System
open Filter Lines
open PadicHodge (Qp Γ epsL)
open scoped SpreadingBranches

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {T : Set (Place p)} {f : ℕ} [NeZero f]
  {W 𝔽 : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] [Field 𝔽]
  {fr : Frame t K} {i : Fin fr.n} {χ χ₀ : Z.Twist K}

theorem near {G : Type} [CommGroup G] [TopologicalSpace G] {σ : Type} {ν : G →ₜ* (Qp p)ˣ} (h : ∀ g, ‖(ν g).1 - 1‖ < 1) (ξ : P.Chars p σ) (g) :
    ‖(ν.coprod ξ g).1 - 1‖ < 1 := PointsOnArcs.near_mul le_rfl (h _) (SpreadingBranches.near ξ _)

theorem ev_mem_boundedFunctions (hT : IsLevel K T) (x) : (ev T W · x) ∈ boundedHolomorphicSubalgebra₂ K T := fun χ pt σ _ γ u => by
  classical
  have := zpFinite hT
  obtain ⟨δ, hδ⟩ := exists_coords u
  obtain ⟨ν, hν⟩ := PointsOnArcs.descend pt
  obtain ⟨E, E1, E2⟩ : ∃ E : Iwasawa W (Cl K.toSubgroup T × Multiplicative (σ → ℤ_[p])) ≃+* MvPowerSeries σ (Iwasawa W (Cl K.toSubgroup T)),
      (∀ c, E (push W (.inl _ _) c) = algebraMap _ _ c) ∧ ∀ i, E (of W (1, .ofAdd (Pi.single i 1))) = 1 + .X i :=
    ⟨(prodEquiv W _ _).toRingEquiv.trans (coords (Iwasawa W (Cl K.toSubgroup T)) (.refl _)).toRingEquiv, by simp [prodEquiv_push_inl],
      fun i => by simp; exact coords_of_basis (p := p) (.refl _) i⟩
  refine ⟨fun m => ev T W χ ((E (push W (.prod (.id _) δ) x)).coeff m), ⟨1, fun _ => pt.norm_le hT _⟩, fun ξ => ((P.Disc.ev_eq ..).trans ?_).symm⟩
  obtain ⟨F, (hF : ∀ g, F (of W g) = emb (ν g.1 * ξ g.2).1), le, -⟩ := PointsOnArcs.exists_pt W _ (near (ν := ν) ((toCl_surjective _ _).forall.2 fun x => hν x ▸ pt.pro x) ξ)
  let _ := (ev T W χ).toRingHom.toAlgebra
  let f : MvPowerSeries σ (Iwasawa W (Cl K.toSubgroup T)) →ₐ[Iwasawa W (Cl K.toSubgroup T)] 𝕌 p := ⟨F.toRingHom.comp E.symm.toRingHom, fun c =>
    (congrArg F (E.symm_apply_eq.2 (E1 c).symm)).trans (DFunLike.congr_fun (pt.eq_ev hT (F.comp (push W (.inl _ _))) fun g => by simp [hF, up, hν]) c)⟩
  have hf (x) : f (E x) = F x := congrArg F (E.symm_apply_apply x)
  have X (i) : f (.X i) = algebraMap _ _ (P.coord ξ i) := by rw [← sub_eq_of_eq_add' (E2 i), map_sub, hf, hF, P.coord]; simp; congr!
  refine Eq.trans (tsum_congr fun m => ?_) ((SpreadingBranches.hasSum_any f (fun _ => le _) (by simp [X, P.Disc.coord_lt]) _).tsum_eq.trans ((hf _).trans
    (DFunLike.congr_fun ((isPt_tw hT pt u ξ).eq_ev hT (F.comp (push W (.prod (.id _) δ))) fun g => by simp [hF, up, hν, hδ]) x)))
  rw [MvPowerSeries.monomial_eq', map_mul]
  exact congrArg₂ _ (f.commutes _).symm (by simp [X, P.Disc.mon])

theorem ev_coeff (hT : IsLevel K T) (pt : IsPt T χ) (c) : ev T W χ (mapCoeff _ (algebraMap ℤ_[p] W) c) = ev T ℤ_[p] χ c :=
  DFunLike.congr_fun (pt.eq_ev hT ⟨(ev T W χ).toRingHom.comp (mapCoeff _ (algebraMap ℤ_[p] W)),
    fun r => .trans (by simp) (Coef.zp (W := W) r)⟩ fun g => .trans (by simp) (pt.ev_of (W := W) hT g)) c

theorem eps_decAt (x g) : Z.ofZp p (ArtinSoluble.eps p (decAt B x g)) = emb (epsL g).1 := by
  rw [decAt, map_mul, map_mul, map_inv, inv_mul_cancel_comm, B.eps_dec]; rfl

theorem two (hT : IsLevel K T) (D : Pres T fr i) {g} (hg : g ∈ fr.H i) : ∃ w, ∀ χ, IsPt T χ → ev T ℤ_[p] χ (w ⬝ᵥ D.r) = emb ((fr.loc χ i g).1 - (epsL g).1) :=
  (Ideal.mem_span_range_iff_exists_fun.1 (D.span.ge (Ideal.subset_span ⟨⟨g, hg⟩, rfl⟩))).imp fun c e χ pt => by
    rw [dotProduct, e, map_sub, map_sub, pt.ev_of hT, AlgHom.commutes, ← eps_decAt (B := B) (fr.base i)]; rfl

variable (fr i χ) in
structure Ok : Prop where
  wt : ∀ s ∉ fr.typ i, ∃ j : ℕ, P.wt (fr.loc χ i) s = -j
  ne : ¬ Set.EqOn (fr.loc χ i) epsL (fr.H i)
  gen : ¬ Exceptional (fr.H i) (epsL / fr.loc χ i) (Subtype.val : ↥(fr.typ i)ᶜ → _)

theorem ok_of_isOfFinOrder (h : IsOfFinOrder χ) : Ok fr i χ :=
  ⟨fun s _ => ⟨0, by simp [Loc.wt_fin h]⟩, fun e => by simpa [Loc.wt_fin h] using P.wt_congr (s := 1) (Loc.isOpen_H fr i) e,
    fun e => not_bePeriod B.odd (Loc.isOpen_H fr i) (Loc.isChar fr χ i) (funext (Loc.wt_fin h i)) e.1⟩

open Spread in
theorem exists_generic (sp : CanSpread t K f) {𝒞 : Z.Coeffs B} (ins : Inside W 𝒞) (wide : Wide t K T) (D : Pres T fr i) (z : P.Roots p)
    (β : Type) [Finite β] [Nonempty β] (pt : IsPt T χ₀) (ok : Ok fr i χ₀) : ∃ (𝔽 : Type) (_ : Field 𝔽) (tw : _ →+* 𝔽) (x : β → _), ∀ Φ,
      letI V χ := ∀ v : β → _, (∀ b, ∀ h ∈ Loc.Z1 fr χ i, (∀ s ∉ fr.typ i, expStar z (fr.loc χ i) s h = 0) → v b ⬝ᵥ (fun n => emb (h (D.x n))) = 0) →
        evalAtVectors (ev T W χ).toRingHom v Φ = 0
      ((∀ χ, OnBranch T χ₀ χ → Ok fr i χ → P.wt (fr.loc χ i) = P.wt (fr.loc χ₀ i) → V χ) → evalAtVectors tw x Φ = 0) ∧
      (evalAtVectors tw x Φ = 0 → ∀ χ, OnBranch T χ₀ χ → Ok fr i χ → V χ) := by
  obtain ⟨A, hA⟩ := SpreadingBranches.Chart.exists_of_pt wide.level pt
  obtain ⟨ℓ, hℓ⟩ := A.exists_log B
  obtain ⟨y, S, hy, eH, et, ec, _, wt⟩ := SpreadingBranches.exists_slot (fr := fr) sp A 1 i fun s m => hℓ _ s ((Loc.H_eq fr i).le m)
  rw [Units.val_one] at hy ec
  let S' : Slot f ℓ y := { S with
    m := _, x := fun n => ⟨D.x n, eH.ge (D.x n).2⟩, r := D.r, u := D.u, u_x := D.u_x
    two := fun g m => (two A.level D (eH.le m)).imp fun w e ξ => emb.injective (by rw [hy, e _ (A.isPt ..), ← ec])
    iff := fun ξ h => by simpa only [eH, ← ec] using D.iff _ (A.isPt ..) _ (hy ξ) h }
  obtain ⟨Y, hY, tw⟩ := A.exists_tw ins ℓ
  obtain ⟨𝔽, _, tw, x, H⟩ := SpreadingBranches.of_slots (fun _ : β => S') sp.AuxiliaryProposition₂ sp.seven 𝒞 Y (fun ξ => (ev T W (A.pt 1 ξ)).toRingHom) hY tw
    (fun X x => (A.exists_series x).elim fun c e => by
      convert Spread.ev_mem_hol (X := X) (a := fun m => ev T W (A.pt 1 1) (c m)) ⟨1, fun _ => (A.isPt _ _).norm_le A.level _⟩
      exact ((P.Disc.ev_eq ..).trans (e _)).symm)
    fun j c => ⟨_, fun ξ => (hy ξ c).trans (ev_coeff (W := W) A.level (A.isPt ..) c).symm⟩
  have iff {ξ} : Ok fr i (A.pt 1 ξ) ↔ S.BranchWeightCondition true ξ ∧ S.Reg true ξ := by
    rw [Slot.BranchWeightCondition, Slot.Reg, eH, et, ec]
    exact ⟨fun h => ⟨fun s => ⟨fun _ => h.1 s, by simp⟩, h.2, fun _ => h.3, by simp⟩, fun h => ⟨fun s => (h.1 s).1 rfl, h.2.1, h.2.2.1 rfl⟩⟩
  have mem {ξ} (w : S.BranchWeightCondition true ξ) (v : Fin ((fr.H i).index + 2) → 𝕌 p) : v ∈ ann (𝕌 p) (S'.vals true ξ) ↔
      ∀ h ∈ Loc.Z1 fr (A.pt 1 ξ) i, (∀ s ∉ fr.typ i, expStar z (fr.loc (A.pt 1 ξ) i) s h = 0) → v ⬝ᵥ (fun n => emb (h (D.x n))) = 0 :=
    Set.forall_mem_image.trans (forall_congr' fun h => (imp_congr_left ((S.mem_true z w).trans (by rw [Slot.Z, eH, et, ec]))).trans and_imp)
  refine ⟨𝔽, inferInstance, tw, x, fun Φ => ⟨fun V => ?_, fun G χ br ok v hv => ?_⟩⟩
  · obtain ⟨χ, e⟩ := (hA χ₀).1 ⟨pt, fun _ _ => rfl⟩
    have w := (iff.1 (e ▸ ok)).1
    refine (H (fun _ => true) χ (fun _ => w) Φ).1 fun ξ o reg v hv => ?_
    exact V _ ((hA _).2 ⟨_, rfl⟩) (iff.2 ⟨S.branchWeightCondition_mul w o, reg Classical.ofNonempty⟩)
      (by rw [← e, ← ec, ← ec, Slot.ch, along_mul, wt_finite S.ext.1 (S.isChar_ch χ) S.isHom o]) v fun b => (mem (S.branchWeightCondition_mul w o) _).1 (hv b)
  obtain ⟨ξ, rfl⟩ := (hA χ).1 br
  obtain ⟨w, reg⟩ := iff.1 ok
  obtain ⟨s, hs⟩ := S.ne
  obtain ⟨τ, o⟩ := Slot.exists_over f s
  refine (H (fun _ => true) ξ (fun _ => w) Φ).2 G ?_ (fun _ => reg) v fun b => (mem w _).2 (hv b)
  refine A.irred sp.P92 wide (fun _ : Unit => fr.base i) f (by simp) (fun _ => (congrArg (P.IsExt f) (Loc.H_eq fr i)).mp (SpreadingBranches.isExt sp i)) (fun _ => τ)
    fun χ m ψ e j u k => Eq.trans ?_ (m j u k)
  show P.wt (S.ch ψ) u = P.wt (S.ch χ) u
  rw [wt, wt, e () u fun c => k.2 rfl (S.same _ _ _ o c hs)]

theorem mem_val {Λ : Type} [CommRing Λ] {V : ValuationSubring 𝔽} {f : Λ →+* V} {tw d r} {n : ℕ} (e : V.subtype.comp f = tw)
    (h : tw.IsIntegralElem (tw d ^ n * r)) (u : IsUnit (f d)) : r ∈ V := by
  subst e
  obtain ⟨μ, m, h⟩ := h
  obtain ⟨v, hv⟩ := (u.pow n).exists_left_inv
  obtain ⟨a, (e : a.1 = (f d ^ n).1 * r)⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := 𝔽)).1 ⟨_, m.map f, (Polynomial.eval₂_map ..).trans h⟩
  have := mul_mem v.2 a.2
  rwa [e, ← mul_assoc, ← MulMemClass.coe_mul, hv, OneMemClass.coe_one, one_mul] at this

variable {H : Subgroup (Γ p)} (hH : H = fr.H i)
include hH

theorem exists_hom_eq_decAt : ∃ κ : H →ₜ* K.toSubgroup, ∀ s, (κ s).1 = decAt B (fr.base i) s ∧ inK _ (decAt B (fr.base i) s) = κ s := by
  subst hH
  exact ⟨⟨(Subgroup.inclusion inf_le_right).comp (Loc.toLoc fr i), (Loc.toLoc_cont fr i).subtype_val.subtype_mk _⟩, fun s => ⟨rfl, dif_pos (Loc.toLoc fr i s).2.2⟩⟩

theorem exists_dir (wide : Wide t K T) (l : H →ₜ* Multiplicative ℤ_[p]) :
    ∃ L : Cl K.toSubgroup T →ₜ* Multiplicative ℤ_[p], ∀ s : H, L (toCl _ T (inK _ (decAt B (fr.base i) s))) = 1 ↔ l s = 1 := by
  obtain ⟨κ, hκ⟩ := exists_hom_eq_decAt hH
  have loc := (D.isLoc_dec B 1).smul (fr.base i)⁻¹
  have e : Loc.dec fr i = (D.conjLoc (fr.base i)⁻¹ (B.dec 1)).toMonoidHom := MonoidHom.ext fun s => by simp [Loc.dec, decAt]
  rw [Loc.H_eq, e] at hH
  subst hH
  obtain ⟨Q, sub, onto⟩ := wide.onto
  obtain ⟨F, F1, -, F3⟩ := onto (fun _ : Unit => (fr.base i)⁻¹ • B.place 1) (fun i => Place.smul_mem_pPlaces.2 (B.place_mem 1)) (by simp) fun _ =>
    ((Aux.mulHom (PadicInt.Coe.ringHom (p := p)).toAddMonoidHom continuous_subtype_val).comp l).comp ⟨(loc.equiv K).symm.toMonoidHom, (loc.equiv K).symm.continuous⟩
  obtain ⟨d, d0, L, hL⟩ := C.Lev.IsHom.scale (K := K) (S := T) (h := fun x => (F x).toAdd) ⟨by simp, F.continuous,
    fun w n => F3 w fun k => n (k.elim (wide.level.pPlaces_subset ·) (sub ·))⟩
  refine ⟨L, fun s => ?_⟩
  have : (F (κ s)).toAdd = ((l s).toAdd : ℤ_[p]) := by
    rw [show κ s = ⟨_, Subgroup.mem_comap.1 s.2⟩ from Subtype.ext ((hκ s).1.trans (DFunLike.congr_fun e s.1))]
    exact (F1 () _ (loc.mem_D s)).trans (congrArg (fun s => (((l s).toAdd : ℤ_[p]) : ℚ_[p])) ((loc.equiv K).symm_apply_apply s) :)
  simpa [d0, (hκ s).2] using congrArg (· = 0) ((hL (κ s)).symm.trans this)

variable (W) in
theorem exists_charts (mu : ∀ g ∈ K, (p : ℤ_[p]) ∣ eps p g - 1) (wide : Wide t K T) (free : ∃ g h : H, Indep p g h) :
    ∃ d : H × H → Iwasawa W (Cl K.toSubgroup T), (∀ χ, IsPt T χ → ∀ c, ev T W χ (d c) = emb (((fr.loc χ i c.1).1 - 1) * ((fr.loc χ i c.2).1 - (epsL c.2.1).1))) ∧
      ∀ {𝔽 : Type} [Field 𝔽] (tw : _ →+* 𝔽) {χ₀}, IsPt T χ₀ → (∀ x, tw x = 0 → ∀ χ, OnBranch T χ₀ χ → Ok fr i χ → ev T W χ x = 0) → Hartogs tw d := by
  have hT := wide.level
  have := zpFinite hT
  obtain ⟨κ, hκ⟩ := exists_hom_eq_decAt hH
  refine ⟨fun c => (of W (toCl _ T (κ c.1)) - 1) * (of W (toCl _ T (κ c.2)) - algebraMap W _ (algebraMap ℤ_[p] W (eps p (κ c.2)))), fun χ pt c => ?_,
    fun {𝔽} _ tw χ₀ pt z n r int => ?_⟩
  · simp only [map_mul, map_sub, map_one, pt.ev_of hT, AlgHom.commutes, Coef.zp, hκ, eps_decAt, Frame.loc]; rfl
  obtain ⟨g, h, ind⟩ : ∃ g h : H, Indep p (toCl _ T (κ g)) (toCl _ T (κ h)) := by
    obtain ⟨g, h, l, m, k⟩ := free
    choose L hL using exists_dir hH wide
    exact ⟨g, h, L l, L m, by simpa only [← (hκ _).2, ne_eq, hL] using k⟩
  obtain ⟨G, _, _, _, j, _, _, hj, -, inj⟩ := exists_lambda W hT
  obtain ⟨A, hA⟩ := SpreadingBranches.Chart.exists_of_pt hT pt
  obtain ⟨μ, m, e⟩ := Wt0.integral_of_valuations (x := r * 1) (y := 1) _ hj tw ((injective_iff_map_eq_zero _).2 fun x e => inj _ x (A.isPt 1 1) fun ψ br o =>
      z _ e ψ ⟨br.1, fun g k => (br.2 g k).trans (((hA _).2 ⟨1, rfl⟩).2 g k)⟩ (ok_of_isOfFinOrder (by simpa using o.mul (A.pt_fin 1 .one)))) fun V f e np => by
    have two (e : _ ≃+* _) : ∃ g, IsUnit (f (e (1 - of W (toCl _ T (κ g))))) := (np _ _ ((ind.regPair W).map e)).elim (⟨g, ·⟩) (⟨h, ·⟩)
    obtain ⟨d, hd⟩ := exists_dagger W mu hT
    obtain ⟨a, (ha : IsUnit (f (1 - _)))⟩ := two (.refl _)
    obtain ⟨b, (hb : IsUnit (f (d _)))⟩ := two d.toRingEquiv
    refine ⟨r, mem_val e (int (a, b)) (isUnit_of_dvd_unit ?_ (ha.mul hb)), rfl⟩
    rw [← map_mul, map_sub d, map_one, hd]
    exact map_dvd f ⟨-of W (toCl _ T (κ b))⁻¹, by
      linear_combination (of W (toCl _ T (κ a)) - 1) * map_mul_eq_one (of W) (mul_inv_cancel (toCl _ T (κ b)))⟩
  exact ⟨μ, m, by rwa [Wt0.hm_eq, one_pow, one_mul] at e⟩

end ArtinSoluble.C.Mix.HolomorphicIdentity.EpsilonRatio
