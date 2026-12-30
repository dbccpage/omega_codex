import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.ArtinFormalism.LocalBlocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
noncomputable section
open scoped Matrix
namespace ArtinSoluble.L.Crys.ArtinFormalism₂
open Blk
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  {S' : Site p C A ν} {X : Geo S} {X' : Geo S'} (E : X.Step X') (F : S.Frames) (F' : S'.Frames) (χ : S.X) {u : S.ι} {u' : S'.ι} {s : Weil p}

def tw (k : ℕ) (u : S.ι) : S.H u →ₜ* Cˣ := χ.comp (S.π u) * E.ω.comp (X.dec u) ^ k

theorem tw_apply (k g) : tw E χ k u g = χ (S.π u g) * E.ω (X.dec u g) ^ k :=
  congrArg (χ (S.π u g) * ·) (map_pow (⟨⟨(· g), rfl⟩, fun _ _ => rfl⟩ : (S.H u →ₜ* Cˣ) →* Cˣ) _ k)

theorem tw_zero : tw E χ 0 = fun u => χ.comp (S.π u) := funext fun _ => by rw [tw, pow_zero, mul_one]

theorem tw_pow (k g) : tw E χ k u g ^ p = χ (S.π u g) ^ p := by rw [tw_apply, mul_pow, pow_right_comm, E.pow, one_pow, mul_one]

theorem tw_inj {g} (h : E.ω (X.dec u g) ≠ 1) {k l : Fin p} (e : tw E χ k u g = tw E χ l u g) : k = l := by
  rw [tw_apply, tw_apply, mul_right_inj, pow_eq_pow_iff_modEq, orderOf_eq_prime (E.pow _) h] at e
  exact Fin.ext (e.eq_of_lt_of_lt k.2 l.2)

variable (X X' u u' s) in
structure Under where
  a : X.K.toSubgroup
  vert : ν → ν
  j : S.K u →ₐ[ℚ_[p]] S'.K u'
  hj : ∀ x : S.K u, gal s x = j x
  c : S'.H u' → S.H u
  hc : ∀ g, (c g).1 = (gal s)⁻¹ * g * gal s
  place : a.1 • X.place u = X'.place u'
  dec : ∀ g, (X'.dec u' g).1 = (a * X.dec u (c g) * a⁻¹).1
  ψ : ∀ i g, S'.ψ (u', i) g = S.ψ (u, vert i) (c g)
  gap : ∀ i σ, S'.gap (u', i) σ = S.gap (u, vert i) (σ.comp j)
  ρ : ∀ i, ∀ k ≠ vert i, X.ι₀ (X.ρ a i k) = 0

namespace Under
variable (U : Under X X' u u' s)

theorem weilToGalois_conj (w) : weilToGalois ⟨_, conj_mem U.hj w⟩ = U.c (weilToGalois w) := Subtype.ext (U.hc (weilToGalois w)).symm

theorem π_eq (g) : E.φ (S'.π u' g) = S.π u (U.c g) := by
  rw [← X'.tor_dec, E.φ_tor, show (⟨_, _⟩ : X.K.toSubgroup) = _ from Subtype.ext (U.dec g), map_mul, map_mul, map_inv, mul_inv_cancel_comm, X.tor_dec]

theorem tw_eq (k g) : tw E χ k u (U.c g) = χ (E.φ (S'.π u' g)) := by
  have := (E.ker _).2 (U.dec g ▸ (X'.dec u' g).2)
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at this
  rw [tw_apply, this, one_pow, mul_one, U.π_eq]

open Classical in
theorem prod_eq {M : Type} [CommMonoid M] (f : Emb p (S'.K u') → M) (k : Emb p (S.K u) → ℕ) :
    ∏ σ, (∏ τ : Emb p (S'.K u') with τ.comp U.j = σ, f τ) ^ k σ = ∏ τ, f τ ^ k (τ.comp U.j) := by
  rw [← Finset.prod_fiberwise .univ fun τ : Emb p (S'.K u') => τ.comp U.j]
  exact Finset.prod_congr rfl fun σ _ => (Finset.prod_pow ..).symm.trans (Finset.prod_congr rfl fun τ h => by rw [(Finset.mem_filter.1 h).2])

theorem δ_eq (i w) : (S.δ (u, U.vert i) (recip ⟨_, conj_mem U.hj w⟩) : A) = S'.δ (u', i) (recip w) := by
  rw [CrystallineBlocks.δ_apply (u, _), CrystallineBlocks.δ_apply (u', i), onUnits_recip, onUnits_recip, U.weilToGalois_conj, U.ψ]
  simp only [Pull.emb_recip U.hj, U.gap]
  rw [U.prod_eq]

theorem conj (i k) : Conj s (ofChar (hi (u, U.vert i) (tw E χ k u))) (ofChar (hi (u', i) ((χ.comp E.φ).comp (S'.π u')))) :=
  ⟨conj_mem U.hj, fun w => by ext; rw [ofChar_apply, ofChar_apply, twist_recip₂, twist_recip₂, U.δ_eq, U.weilToGalois_conj, U.tw_eq]; rfl⟩

theorem conj_lo (i k) : Conj s (ofChar (lo (u, U.vert i) (tw E χ k u))) (ofChar (lo (u', i) ((χ.comp E.φ).comp (S'.π u')))) :=
  ⟨conj_mem U.hj, fun w => by ext; rw [ofChar_apply, ofChar_apply, twist_recip₂, twist_recip₂, onUnits_recip, onUnits_recip, U.weilToGalois_conj, U.tw_eq, U.ψ]; rfl⟩

theorem exists_shift (i) : ∃ c : Aˣ, ∀ k x,
    (F'.F u').shift (shift (u', i) _) (c.1 • (U.conj E χ i k).pull x) = (U.conj_lo E χ i k).pull ((F.F u).shift (shift (u, U.vert i) _) x) := by
  choose c ne e using (F.F u).exists_smul_l (F'.F u') S.odd U.hj
  have un : IsUnit (∏ σ, cp p A (c σ) ^ S.gap (u, U.vert i) σ) := IsUnit.prod_univ_iff.2 fun σ => ((ne σ).isUnit.map _).pow _
  have key : s • ∏ σ, (F.F u).ell A σ ^ S.gap (u, U.vert i) σ = un.unit.1 • ∏ τ, (F'.F u').ell A τ ^ S'.gap (u', i) τ := by
    simp only [U.gap]
    rw [← U.prod_eq, IsUnit.unit_spec, ← Finset.prod_smul, Finset.smul_prod']
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [smul_pow', ← smul_pow]
    congr 1
    simpa [Frame.ell] using congrArg (Per.map (isHom_scalarMap p A)) (e σ)
  refine ⟨un.unit, fun k x => ?_⟩
  obtain ⟨z, hz, rfl⟩ := x.exists_cls
  have m := (U.conj E χ i k).mem hz
  rw [LinearMap.map_smul, Frame.shift, Frame.shift, Conj.pull_cls _ hz, IsPeriod.mul_cls _ hz, IsPeriod.mul_cls _ m,
    Conj.pull_cls _ (((F.F u).isPeriod (shift (u, U.vert i) _)).mem hz), ← cls_smul _ (((F'.F u').isPeriod (shift (u', i) _)).mem m)]
  congr 1; funext w _
  simp only [Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_unique, smul_mul', key, smul_mul_assoc]

theorem exists_down (h : E.Fine χ) (i) : ∃ c : Aˣ, ∀ k x, ∃ t, ∀ g, down F' (u', i) _ (c.1 • (U.conj E χ i k).pull x) g =
    down F (u, U.vert i) _ x (U.c g) + ((χ (E.φ (S'.π u' g)) : C) • (S'.ψ (u', i) g : A) * t - t) :=
  (U.exists_shift E F F' χ i).imp fun c e k x => by
    replace e := e k x
    rw [PowAgreesWithGeneralTwist.shift_eq F' (b := (u', i)) ⟨_, h.gen', fun _ => rfl⟩, PowAgreesWithGeneralTwist.shift_eq F (b := (u, _)) ⟨_, h.gen, tw_pow E χ k⟩] at e
    have m := down_mem F x
    have m' := down_mem F' (b := (u', i)) (c.1 • (U.conj E χ i k).pull x)
    generalize down F' (u', i) _ (c.1 • (U.conj E χ i k).pull x) = z' at *
    generalize down F (u, U.vert i) _ x = z at *
    obtain ⟨r, a, -, b⟩ := (isGal (u, U.vert i) (tw E χ k u)).mat
    obtain ⟨r', a', v, b'⟩ := (isGal (u', i) ((χ.comp E.φ).comp (S'.π u'))).mat
    have ct : Continuous U.c := continuous_induced_rng.2 (by simp only [Function.comp_def, U.hc]; fun_prop)
    have n : (fun g _ => z (U.c g)) ∈ cocycles r' := ⟨continuous_pi fun _ => m.1.comp ct, fun g h => funext fun _ => by
      simp only [v, show U.c (g * h) = U.c g * U.c h from Subtype.ext (by simp [U.hc, mul_assoc]), m.2.2, U.tw_eq, U.ψ]; rfl⟩
    have e' := ofGal_add a' (sub_mem (b' m') n) n
    rw [sub_add_cancel, e, ofGal, Conj.pull_cls _ (gal_mem a (b m))] at e'
    obtain ⟨t, ht⟩ := (ofGal_eq_zero a' (sub_mem (b' m') n)).1 (add_eq_right.1 (e'.symm.trans (congrArg (cls _) (by
      funext w _; simp only [Pi.smul_apply, smul_algebraMap, U.weilToGalois_conj]))))
    exact ⟨t (), fun g => eq_add_of_sub_eq' (congrFun (v g t ▸ ht g) ())⟩

include U in
theorem degree : S'.a u' = Nat.card (E.ω.comp (X.dec u)).toMonoidHom.range * S.a u := by
  let f := (MulAut.conj U.a.1).toMonoidHom.comp (X.K.toSubgroup.subtype.comp (X.dec u).toMonoidHom)
  have r : f.range = X.K.toSubgroup ⊓ (X'.place u').D := Subgroup.ext fun g => by
    obtain ⟨g, rfl⟩ := (MulAut.conj U.a.1).surjective g
    rw [Subgroup.mem_inf, ← U.place, Place.mem_D_smul, ← MulAut.conj_symm_apply, MulEquiv.symm_apply_apply, MulAut.conj_apply,
      mul_mem_cancel_right (X.K.toSubgroup.inv_mem U.a.2), mul_mem_cancel_left U.a.2]
    refine ⟨fun ⟨x, e⟩ => ?_, fun h => ((X.dec_range u ⟨g, h.1⟩).1 h.2).imp fun x e => congrArg (U.a.1 * ·.1 * U.a.1⁻¹) e⟩
    obtain rfl : (X.dec u x).1 = g := (MulAut.conj U.a.1).injective e
    exact ⟨(X.dec u x).2, (X.dec_range _ _).2 ⟨x, rfl⟩⟩
  have k : X'.K.toSubgroup.comap f = (E.ω.comp (X.dec u)).toMonoidHom.ker := Subgroup.ext fun g =>
    (E.ker (U.a * X.dec u g * U.a⁻¹)).symm.trans (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; rfl)
  have e := Subgroup.relIndex_inf_mul_relIndex X'.K.toSubgroup X.K (X'.place u').D
  rw [inf_of_le_left E.le, ← r, ← Subgroup.index_comap, k, Subgroup.index_ker] at e
  change _ * (X'.place u').locDeg X.K = (X'.place u').locDeg X'.K at e
  have sm : (U.a.1 • X.place u).locDeg X.K = (X.place u).locDeg X.K := by
    refine .trans (congrArg₂ Subgroup.relIndex ?_ ?_) (Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj U.a.1).toMonoidHom) _ _ (MulEquiv.injective _)) <;>
      ext g <;> rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
    · rw [mul_mem_cancel_right U.a.2, mul_mem_cancel_left (X.K.toSubgroup.inv_mem U.a.2)]
    · exact Place.mem_D_smul
  rw [X'.degree, ← U.place, sm, X.degree] at e
  linarith

include U in
theorem exists_chars : ∃ (d : ℕ) (k : Fin d → Fin p), S'.a u' = d * S.a u ∧ (∀ l : Fin p, ∃ m, tw E χ (k m) u = tw E χ l u) ∧
    Function.Injective fun m => tw E χ (k m) u := by
  by_cases! h : ∀ g, E.ω (X.dec u g) = 1
  · refine ⟨1, 0, ?_, fun l => ⟨0, by ext; simp [tw_apply, h]⟩, Function.injective_of_subsingleton _⟩
    rw [U.degree E, Subgroup.card_eq_one.2 (MonoidHom.range_eq_bot_iff.2 (MonoidHom.ext h))]
  obtain ⟨g, h⟩ := h
  refine ⟨p, id, ?_, fun l => ⟨l, rfl⟩, fun k l e => tw_inj E χ h (DFunLike.congr_fun e g)⟩
  have o := orderOf_eq_prime (E.pow _) h
  have : (E.ω.comp (X.dec u)).toMonoidHom.range = .zpowers (E.ω (X.dec u g)) := le_antisymm (by
    rw [(IsPrimitiveRoot.iff_orderOf.2 o).zpowers_eq]; rintro _ ⟨x, rfl⟩; exact E.pow _) (Subgroup.zpowers_le.2 ⟨g, rfl⟩)
  rw [U.degree E, this, Nat.card_zpowers, o]

theorem exists_slots : ∃ (k : Fin (S'.a u') → Fin p) (l : Fin (S'.a u') → Fin (S.a u)),
    (∀ (k₀ : Fin p) l₀, ∃ m, tw E χ (k m) u = tw E χ k₀ u ∧ l m = l₀) ∧
    ∀ i (Y : ∀ k : ℕ, Fin (S.a u) → H (hi (u, U.vert i) (tw E χ k u))), (∀ k, LinearIndependent A (Y k)) →
      LinearIndependent A fun m => (U.conj E χ i (k m)).pull (Y _ (l m)) := by
  obtain ⟨d, k, deg, all, inj⟩ := U.exists_chars E χ
  have e : Fin (S'.a u') ≃ Σ _ : Fin d, Fin (S.a u) := Fintype.equivOfCardEq (by simp [deg])
  refine ⟨fun m => k (e m).1, fun m => (e m).2, fun k₀ l => (all k₀).elim fun m h => ⟨e.symm ⟨m, l⟩, by simpa⟩, fun i Y h => ?_⟩
  have b := sum_pull_bijective (fun m => U.conj E χ i (k m)) (fun m n ne =>
    (DFunLike.ne_iff.1 (onUnits_injective.ne (inj.ne ne))).imp fun x ne => by
      rw [twist_apply, twist_apply, ← mul_sub, ← map_sub]
      exact (Units.isUnit _).mul ((sub_ne_zero.2 (Units.val_injective.ne ne)).isUnit.map _)) (by
        rw [S.degree, S'.degree, deg, Fintype.card_fin]; ring)
  have := ((Pi.linearIndependent_single (fun m => Y (k m)) fun _ => h _).map' (LinearMap.lsum A _ ℕ fun m => (U.conj E χ i (k m)).pull)
    (LinearMap.ker_eq_bot_of_injective fun x y e => b.1 (by simpa using e))).comp e e.injective
  simpa only [Function.comp_def, LinearMap.lsum_piSingle] using this

end Under

variable {dn : S'.ι → S.ι} {s : S'.ι → Weil p} (U : ∀ u', Under X X' (dn u') u' (s u'))

theorem tw_dec (X : Geo S) (g : S.H u) (t i) : (X.tw X.ι₀ χ (X.dec u g) *ᵥ t) i = χ (S.π u g) * S.ψ₀ (u, i) g * t i := by
  have : X.ρ.map X.ι₀ (X.dec u g) = .diagonal fun i => S.ψ₀ (u, i) g := Matrix.ext (X.ρ_dec u g)
  rw [Geo.tw, this, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec_diagonal, X.tor_dec, mul_assoc]; rfl

theorem res_of {k : ℕ} {y : S.V C} {y' : S'.V C} (coc : ∀ b g h, y b (g * h) = y b g + tw E χ k b.1 g * S.ψ₀ b g * y b h)
    (h : ∀ u' i, ∃ t, ∀ g, y' (u', i) g = y (dn u', (U u').vert i) ((U u').c g) + (χ (E.φ (S'.π u' g)) * S'.ψ₀ (u', i) g * t - t)) :
    E.Res X.ι₀ χ k y fun b => ((E.ω (U b.1).a : C) ^ k * X.tw X.ι₀ χ (U b.1).a b.2 ((U b.1).vert b.2)) • y' b := fun u u' a ha => by
  choose t h using h u'
  obtain ⟨d, rfl⟩ := mul_left_surjective (U u').a a
  rw [← (U u').place, Subgroup.coe_mul, mul_smul, smul_left_cancel_iff] at ha
  obtain rfl : u = dn u' := X.reps.inj _ _ d d.2 ha
  obtain ⟨d, rfl⟩ := (X.dec_range _ d).1 ha
  dsimp only
  generalize U u' = U at *
  refine ⟨fun i => (E.ω U.a : C) ^ k * X.tw X.ι₀ χ U.a i (U.vert i) * (t i - y (_, U.vert i) d), fun g g' e => funext fun i => ?_⟩
  have cm : U.c g' * d = d * g := X.dec_injective _ <| (MulAut.conj U.a).injective <| by
    rw [map_mul, map_mul, MulAut.conj_apply, Subtype.ext ((U.dec g').symm.trans e)]; simp [mul_assoc]
  have up : X.tw X.ι₀ χ (U.a * X.dec _ d * X.dec _ g * (U.a * X.dec _ d)⁻¹) = X'.tw X'.ι₀ (χ.comp E.φ) (X'.dec u' g') := by
    rw [← show (⟨_, E.le (X'.dec u' g').2⟩ : X.K.toSubgroup) = _ from Subtype.ext e, Geo.tw, ← E.φ_tor]
    exact congrArg (fun M : Matrix ν ν A => (χ (E.φ (X'.tor (X'.dec u' g'))) : C) • M.map (IsJet.r (C := C))) (E.ρ_eq _).symm
  have mul : X.tw X.ι₀ χ (U.a * X.dec _ d) = X.tw X.ι₀ χ U.a * X.tw X.ι₀ χ (X.dec _ d) := by
    simp only [Geo.tw, map_mul, Units.val_mul, smul_mul_smul_comm]
  have mono (t : ν → C) : (X.tw X.ι₀ χ U.a *ᵥ t) i = X.tw X.ι₀ χ U.a i (U.vert i) * t (U.vert i) :=
    Fintype.sum_eq_single _ fun k ne => mul_eq_zero_of_left (mul_eq_zero_of_right _ (U.ρ i k ne)) _
  have c := congrArg (y (_, U.vert i)) cm
  rw [coc (_, _), coc (_, _), U.tw_eq, tw_apply, Site.ψ₀, ← U.ψ] at c
  rw [up, mul, ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, mono, tw_dec, tw_dec, h]
  simp only [map_mul, Site.ψ₀, smul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, ContinuousMonoidHom.coe_comp, Function.comp_apply] at c ⊢
  linear_combination (E.ω U.a : C) ^ k * X.tw X.ι₀ χ U.a i (U.vert i) * c

theorem isSplit_of (h : E.Fine χ) (dv : dn S'.v = S.v) (sv : s S'.v = 1) (vv : ∀ i, (U S'.v).vert i = i) (Y : All S) (good : Y.Good)
    (k : ∀ u', Fin (S'.a u') → Fin p) (l : ∀ u', Fin (S'.a u') → Fin (S.a (dn u')))
    (all : ∀ u' (k₀ : Fin p) l₀, ∃ m, tw E χ (k u' m) (dn u') = tw E χ k₀ (dn u') ∧ l u' m = l₀) {x' : S'.Pos A}
    (key : ∀ u' i m, ∃ t, ∀ g, x' ⟨(u', i), m⟩ g = Y.pos F (tw E χ (k u' m)) ⟨(dn u', (U u').vert i), l u' m⟩ ((U u').c g) +
      ((χ (E.φ (S'.π u' g)) : C) • (S'.ψ (u', i) g : A) * t - t))
    (mem' : ∀ m, x' m ∈ S'.Z m.1 (χ.comp E.φ)) (ind' : LinearIndependent C (S'.vec₀ x')) : E.IsSplit χ (fun k => Y.pos F (tw E χ k)) x' := by
  have ok (k u) : PowAgreesWithGeneralTwist u (tw E χ k u) := ⟨_, h.gen, tw_pow E χ k⟩
  have mem (k : ℕ) (m) : Y.pos F (tw E χ k) m ∈ coc (S.base m.1.1) fun g => (tw E χ k m.1.1 g : C) • (S.ψ m.1 g : A) := down_mem F _
  refine ⟨fun k m => by simpa [tw_apply] using mem k m, mem', fun k => indep_vec.2 fun b => by
      dsimp only [All.pos]; exact (ok k b.1).indep F (good b.1 _ (ok k b.1).off), ind',
    fun i m => ⟨k _ m, ?_⟩, fun k₀ m => ?_⟩
  · obtain ⟨t, e⟩ := key _ i m
    have hc := (U S'.v).hc
    rw [vv] at e
    generalize (U S'.v).c = c at e hc
    generalize l S'.v m = l at e
    generalize dn S'.v = v at dv c l e hc
    subst dv
    simp only [sv, map_one, inv_one, one_mul, mul_one] at hc
    have b := e (S'.base _)
    rw [(mem' _).2.1, show c _ = S.base _ ^ p from Subtype.ext ((hc _).trans E.base_v), cocycle_pow_eq_zero (mem _ ⟨(S.v, i), l⟩), zero_add, ← sub_one_mul] at b
    refine ⟨l, fun g g' eq => ?_⟩
    rw [e, (CrystallineBlocks.isUnit_den h.gen'.1 (S'.v, i)).mul_right_eq_zero.1 b.symm, Subtype.ext ((hc _).trans eq.symm)]; simp
  · have cases (b) : S.vec₀ (Y.pos F (tw E χ k₀)) m b = 0 ∨ ∃ l, S.vec₀ (Y.pos F (tw E χ k₀)) m b = red C (Y.pos F (tw E χ k₀) ⟨b, l⟩) := by
      obtain rfl | ne := eq_or_ne b m.1
      exacts [.inr ⟨m.2, Pi.single_eq_same ..⟩, .inl (Pi.single_eq_of_ne ne _)]
    generalize S.vec₀ (Y.pos F (tw E χ k₀)) m = y at *
    have ex (u' i) : ∃ z, (Pi.single (u', i) z : S'.V C) ∈ Submodule.span C (.range (S'.vec₀ x')) ∧
        ∃ t, ∀ g, z g = y (dn u', (U u').vert i) ((U u').c g) + (χ (E.φ (S'.π u' g)) * S'.ψ₀ (u', i) g * t - t) := by
      obtain e | ⟨l₀, e⟩ := cases (dn u', (U u').vert i)
      · exact ⟨0, by simp, 0, by simp [e]⟩
      obtain ⟨m, ek, rfl⟩ := all u' k₀ l₀
      obtain ⟨t, ht⟩ := key u' i m
      refine ⟨red C (x' ⟨(u', i), m⟩), Submodule.subset_span ⟨⟨(u', i), m⟩, rfl⟩, IsJet.r (C := C) t, fun g => ?_⟩
      rw [e, red_apply, ht, map_add, map_sub, map_mul, map_smul]
      dsimp only [All.pos]; rw [ek]; rfl
    choose z sp hz using ex
    refine ⟨_, ?_, res_of E χ U (y' := fun b => z b.1 b.2) (fun b g h => ?_) hz⟩
    · refine Set.mem_of_eq_of_mem (Finset.univ_sum_single _).symm (Submodule.sum_mem _ fun b _ => ?_)
      rw [Pi.single_smul]; exact Submodule.smul_mem _ _ (sp b.1 b.2)
    · obtain e | ⟨l, e⟩ := cases b
      · simp [e]
      · simp [e, (mem k₀ ⟨b, l⟩).2.2, Site.ψ₀, mul_assoc]

theorem exists_split (h : E.Fine χ) (dv : dn S'.v = S.v) (sv : s S'.v = 1) (vv : ∀ i, (U S'.v).vert i = i) :
    ∃ f : All S → ∀ l : S'.Slot, H (hi l.1 ((χ.comp E.φ).comp (S'.π _))),
      (∀ l : S'.Slot, ∃ (c : A) (k : Fin p) (j : Fin (S.a (dn l.1.1))) (i : ν)
        (h : Conj (s l.1.1) (ofChar (hi (dn l.1.1, i) (tw E χ k _))) (ofChar (hi l.1 ((χ.comp E.φ).comp (S'.π _))))), ∀ Y, f Y l = c • h.pull (Y _ _ j)) ∧
      ∀ Y : All S, Y.Good → E.IsSplit χ (fun k => Y.pos F (tw E χ k)) fun l => down F' l.1 _ (f Y l) := by
  choose k l all ind using fun u' => (U u').exists_slots E χ
  choose c hc using fun u' => (U u').exists_down E F F' χ h
  have ok (k u) : PowAgreesWithGeneralTwist u (tw E χ k u) := ⟨_, h.gen, tw_pow E χ k⟩
  let f (Y : All S) (m : S'.Slot) := (c m.1.1 m.1.2).1 • ((U m.1.1).conj E χ m.1.2 (k _ m.2)).pull (Y _ _ (l _ m.2))
  refine ⟨f, fun m => ⟨c m.1.1 m.1.2, k _ m.2, l _ m.2, _, (U m.1.1).conj E χ m.1.2 _, fun _ => rfl⟩, fun Y good => ?_⟩
  refine isSplit_of E F χ U h dv sv vv Y good k l all (fun u' i m => ?_) (fun m => down_mem F' (b := m.1) (f Y m)) (indep_vec.2 fun ⟨u', i⟩ => ?_)
  · exact hc u' i (k u' m) (Y _ _ (l u' m))
  have := (ind u' i (fun _ => Y _ _) fun k => good _ _ (PowAgreesWithGeneralTwist.off (b := (dn u', (U u').vert i)) (ok k _))).units_smul fun _ => c u' i
  have := PowAgreesWithGeneralTwist.indep F' (b := (u', i)) (μ := (χ.comp E.φ).comp (S'.π u')) ⟨_, h.gen', fun _ => rfl⟩ this
  simpa only [Pi.smul_apply', Units.smul_def, f] using this

end ArtinSoluble.L.Crys.ArtinFormalism₂
