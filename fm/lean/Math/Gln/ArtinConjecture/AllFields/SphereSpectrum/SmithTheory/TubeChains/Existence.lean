import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubularNeighbourhoodDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.InducedSpace.Sections
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.InducedSpace.FixedLocus
noncomputable section
namespace ArtinAllFields.SphereSpectrum.SmithTheory.TubeChains
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc Topology Function Space InducedSpace₂
variable {p N : ℕ} {K L G Q Q₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Group G]
  [MulSemiringAction G K] [MulSemiringAction G L] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ τ : G}
  {θ₀ : Torus N K →* Equiv.Perm Q₀} {θ : Torus N L →* Equiv.Perm Q} {m : Q₀ → Q} {n ν : Equiv.Perm Q} {B : BuildingTube N K G} {a b : GA L N} {q r : Q}

theorem lc_mem {A : Type} [TopologicalSpace A] {V : Set A} (o : IsClopen V) : IsLocallyConstant (· ∈ V) :=
  (IsLocallyConstant.iff_exists_open _).2 fun x => (em (x ∈ V)).elim (fun h => ⟨V, o.2, h, fun _ k => propext (iff_of_true k h)⟩)
    fun h => ⟨Vᶜ, o.compl.2, h, fun _ k => propext (iff_of_false k h)⟩

theorem eventually_forall {A B D : Type} [TopologicalSpace A] [TopologicalSpace B] {f : A → B → D} (h : IsLocallyConstant fun z : A × B => f z.1 z.2)
    {C : Set B} (c : IsCompact C) (a : A) : ∀ᶠ b in 𝓝 a, ∀ k ∈ C, f b k = f a k := c.eventually_forall_of_forall_eventually fun k _ =>
  ((h.eventually_eq (a, k)).and ((h.comp_continuous ((continuous_const (y := a)).prodMk continuous_snd)).eventually_eq (a, k))).mono
    fun _ e => e.1.trans e.2.symm

theorem glMap_inj {K L : Type} [Field K] [Field L] (i : K →+* L) : Injective (Matrix.GeneralLinearGroup.map (n := Fin N) i) :=
  Units.map_injective (Matrix.map_injective i.injective)

variable (Y S θ) in
def pt (a : GA L N) (q : Q) : Space Y S θ := mk Y S θ (part S a) q

theorem pt_of_mk (e : mk Y S θ a q = mk Y S θ b r) : pt Y S θ a q = pt Y S θ b r :=
  congr_mk (pt Y S θ) (fun a q b t k => by simp only [pt, map_mul, part_part, Set.inter_self, mk_flag k]) (by simp [pt, part_part]) e

theorem pt_move (o : IsOver Y S θ Y S θ (gal L τ) ν) (g) (e : pt Y S θ a q = pt Y S θ b r) :
    pt Y S θ (g * adelicGeneralLinearMap (gal L τ) a) (ν q) = pt Y S θ (g * adelicGeneralLinearMap (gal L τ) b) (ν r) := by
  simpa only [pt, map_of o, adelicGeneralLinearMap_part, o.lev, map_mul] using congrArg (Space.map Y S θ (part S g) (gal L τ) ν) e

theorem bounded {k} (good : B.IsGood X T k) (h : BrauerQuotient.IsLayer X T Y S i σ) (x y) :
    ∃ C, IsCompact C ∧ ∀ γ, B.act γ x = y → part S (Y.emb (generalLinearEmbeddingMap i γ)) ∈ C := by
  by_cases e : ∃ δ, B.act δ x = y
  swap
  · exact ⟨∅, isCompact_empty, fun γ k => e ⟨γ, k⟩⟩
  obtain ⟨δ, rfl⟩ := e
  obtain ⟨C, c, hC⟩ := good.bounded x
  refine ⟨_, c.image ((isClosedEmbedding_adelicGeneralLinearMap i).continuous.const_mul (part S (Y.emb (generalLinearEmbeddingMap i δ)))), fun γ e => ⟨_, hC (δ⁻¹ * γ) (by simp [e]), ?_⟩⟩
  simp only [adelicGeneralLinearMap_part, h.places, adelicGeneralLinearMap_emb h.side, ← map_mul, mul_inv_cancel_left]

variable (θ n) in
def syms (up : IsGalLev G Y S) : Subgroup (G × Equiv.Perm Q) :=
  have h₁ (t : Torus N L) : ideleMap (gal L (1 : G)) ∘ t = t := by rw [gal_one, ideleMap, finiteAdeleEmbeddingMap_id]; rfl
  have h₂ (σ τ : G) (t : Torus N L) : ideleMap (gal L σ) ∘ ideleMap (gal L τ) ∘ t = ideleMap (gal L (σ * τ)) ∘ t := by
    simp only [gal_mul, ideleMap, finiteAdeleEmbeddingMap_comp]; rfl
  { carrier := {g | IsOver Y S θ Y S θ (gal L g.1) g.2 ∧ Commute n g.2}
    one_mem' := ⟨⟨up.side _, up.stable _, fun t q => by rw [Prod.fst_one, h₁]; rfl⟩, .one_right _⟩
    mul_mem' x y := ⟨⟨up.side _, up.stable _, fun t q => by
      rw [Prod.snd_mul, Equiv.Perm.mul_apply, y.1.eqv, x.1.eqv, h₂]; rfl⟩, x.2.mul_right y.2⟩
    inv_mem' {g} x := ⟨⟨up.side _, up.stable _, fun t q => g.2.injective (by
      rw [x.1.eqv, h₂, Prod.fst_inv, mul_inv_cancel, h₁]; simp)⟩, x.2.inv_right⟩ }

variable [Fact p.Prime] (h : IsFix X T Y S i σ θ₀ θ m n) (neat : IsNeatAction p S θ)
include h neat

theorem separate {C : Set (GA L N)} (cpt : IsCompact C) : ∃ V : Space Y S θ → Prop, IsLocallyConstant V ∧
    (∀ a q, pt Y S θ (adelicGeneralLinearMap (gal L σ) a) (n q) = pt Y S θ a q → V (pt Y S θ a q)) ∧ ∀ γ a q, part S (Y.emb γ) ∈ C → γ ^ p = 1 →
      pt Y S θ (Y.emb γ * adelicGeneralLinearMap (gal L σ) a) (n q) = pt Y S θ a q → V (pt Y S θ a q) → γ = 1 := by
  have := h.finite
  have := separated Y h.smooth
  obtain ⟨s, c, hs, hc, e⟩ := exists_sec Y h.smooth
  obtain ⟨F, cF, hF⟩ : ∃ F : Space Y S θ → Space Y S θ, Continuous F ∧ ∀ a q, F (pt Y S θ a q) = pt Y S θ (adelicGeneralLinearMap (gal L σ) a) (n q) :=
    ⟨_, continuous_map h.gal 1, fun a q => by simp only [pt, map_of h.gal, one_mul, adelicGeneralLinearMap_part, h.gal.lev]⟩
  let A : Set (GA L N × Space Y S θ) := C ×ˢ (lat ⁻¹' {((1 : GA L N) : Lat p N S)}) ∩
    {z | z.1 ^ p = 1 ∧ mk Y S θ (z.1 * s (F z.2)) (c (F z.2)) = z.2 ∧ ∀ v ∈ S, (∑ j ∈ .range p, (evG v z.1).val ^ j).det = 0}
  have cA : IsCompact A := by
    refine (cpt.prod (proper_lat isCompact_singleton)).inter_right ((isClosed_eq (continuous_fst.pow p) continuous_const).and
      ((isClosed_eq (continuous_mk₂ (continuous_fst.mul (hs.comp cF.snd')) (hc.comp_continuous cF.snd')) continuous_snd).and ?_))
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun v _ => isClosed_eq
      (continuous_finset_sum _ fun j _ => (Units.continuous_val.comp (continuous_evalGL v).fst').pow j).matrix_det continuous_const
  obtain ⟨W, o, le, ne⟩ : ∃ W, IsClopen W ∧ Prod.snd '' A ⊆ W ∧ W ⊆ {y | F y ≠ y} := by
    refine (cA.image continuous_snd).induction_on (p := fun A => ∃ W, IsClopen W ∧ A ⊆ W ∧ W ⊆ {y | F y ≠ y})
      ⟨∅, isClopen_empty, by simp⟩ (fun _ _ l ⟨W, a, b, c⟩ => ⟨W, a, l.trans b, c⟩)
      (fun _ _ ⟨_, a, b, c⟩ ⟨_, a', b', c'⟩ => ⟨_, a.union a', Set.union_subset_union b b', Set.union_subset c c'⟩) ?_
    rintro _ ⟨z, ⟨-, pw, fx, dt⟩, rfl⟩
    have : z.2 ∈ {y | F y ≠ y} := fun k => by
      rw [k] at fx
      obtain ⟨v, hv, one⟩ := exists_evG_eq_one_of_neat neat pw (fx.trans (e _).symm)
      have : CharZero (v.adicCompletion L) := charZero_of_injective_algebraMap (algebraMap L _).injective
      have := dt v hv
      simp [one, ← Matrix.diagonal_natCast, NeZero.ne p] at this
    obtain ⟨W, o : IsClopen W, mem, le⟩ := loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open this (isOpen_ne_fun cF continuous_id)
    exact ⟨W, mem_nhdsWithin_of_mem_nhds (o.2.mem_nhds mem), W, o, le_rfl, le⟩
  refine ⟨(· ∈ Wᶜ), lc_mem o.compl, fun a q k w => ne w ((hF a q).trans k), fun γ a q mem pw fx w => by_contra fun n1 =>
    w (le ⟨(part S (Y.emb γ), pt Y S θ a q), ⟨⟨mem, ?_⟩, by simp only [← map_pow, pw, map_one], ?_, fun v hv => by_contra fun u => n1 ?_⟩, rfl⟩)⟩
  · exact (lat_of _ _).trans (by simpa only [one_mul] using lat_left (p := p) (S := S) 1 a)
  · exact (mk_left ((e _).trans (hF a q)) _).trans (by rw [← fx, pt, map_mul])
  simp only [evalGL_part, if_pos hv] at u
  refine eq_one_of_evG_emb_eq_one (X := Y) v ?_
  rw [← Units.val_eq_one, ← sub_eq_zero, ← ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit u)).mul_right_eq_zero, geom_sum_mul,
    ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, pw]
  simp only [map_one, Units.val_one, sub_self]

theorem exists_tube (eqv : ∀ (τ : G) a, i (τ • a) = τ • i a) (cen : ∀ τ, Commute σ τ) {k} (good : B.IsGood X T k) :
    ∃ U, B.IsTube Y S i σ U n θ ∧ ∀ (τ : G) (ν : Equiv.Perm Q), IsOver Y S θ Y S θ (gal L τ) ν → Commute n ν →
      ∀ x a q, U (B.gal τ x) (adelicGeneralLinearMap (gal L τ) a) (ν q) ↔ U x a q := by
  have := h.finite
  have : Finite G := Nat.finite_of_card_ne_zero h.layer.up.odd.pos.ne'
  have triv (a : K) : σ • a = a := i.injective ((eqv σ a).trans ((h.layer.fixed.range _).1 ⟨a, rfl⟩ ⟨σ, Subgroup.mem_zpowers σ⟩))
  have E (τ : G) (γ : GeneralLinearOver K N) : adelicGeneralLinearMap (gal L τ) (Y.emb (generalLinearEmbeddingMap i γ)) = Y.emb (generalLinearEmbeddingMap i (generalLinearEmbeddingMap (gal K τ) γ)) :=
    (adelicGeneralLinearMap_emb (h.layer.up.side τ) _).trans (congrArg _ (Units.ext (Matrix.ext fun _ _ => (eqv τ _).symm)))
  have Eσ (τ : G) (γ : GeneralLinearOver K N) (a) :
      adelicGeneralLinearMap (gal L σ) (Y.emb (generalLinearEmbeddingMap i γ) * adelicGeneralLinearMap (gal L τ) a) = Y.emb (generalLinearEmbeddingMap i γ) * adelicGeneralLinearMap (gal L τ) (adelicGeneralLinearMap (gal L σ) a) := by
    rw [map_mul, E, show generalLinearEmbeddingMap (gal K σ) γ = γ from Units.ext (Matrix.ext fun _ _ => triv _), ← adelicGeneralLinearMap_comp, ← gal_mul, (cen τ).eq, gal_mul, adelicGeneralLinearMap_comp]
  obtain ⟨rep, r₁, r₂⟩ : ∃ rep : B.P → B.P, (∀ x, ∃ g ∈ syms θ n h.layer.up, ∃ γ, B.act γ (B.gal g.1 x) = rep x) ∧
      ∀ g ∈ syms θ n h.layer.up, ∀ γ x, rep x = rep (B.act γ (B.gal g.1 x)) := by
    let s : Setoid B.P := ⟨fun x y => ∃ g ∈ syms θ n h.layer.up, ∃ γ, B.act γ (B.gal g.1 x) = y, fun x => ⟨1, one_mem _, 1, by simp⟩,
      by rintro x _ ⟨g, hg, γ, rfl⟩; exact ⟨_, inv_mem hg, _, (B.comm _ γ⁻¹ _).symm.trans (by simp)⟩,
      by rintro x _ _ ⟨g, hg, γ, rfl⟩ ⟨g', hg', δ, rfl⟩; exact ⟨_, mul_mem hg' hg, δ * generalLinearEmbeddingMap (gal K g'.1) γ, by simp [B.comm]⟩⟩
    exact ⟨fun x => (Quotient.mk s x).out, fun x => s.symm (Quotient.mk_out x), fun g hg γ x => congrArg _ (Quotient.sound ⟨g, hg, γ, rfl⟩)⟩
  choose C cpt hC using bounded good h.layer
  choose V lc fx fr using fun x => separate h neat (cpt x x)
  let U (x : B.P) (a : GA L N) (q : Q) : Prop := ∀ g ∈ syms θ n h.layer.up, ∀ γ, B.act γ (B.gal g.1 x) = rep x →
    V (rep x) (pt Y S θ (Y.emb (generalLinearEmbeddingMap i γ) * adelicGeneralLinearMap (gal L g.1) a) (g.2 q))
  have mv {x a q} (u : U x a q) {g} (hg : g ∈ syms θ n h.layer.up) (γ) :
      U (B.act γ (B.gal g.1 x)) (Y.emb (generalLinearEmbeddingMap i γ) * adelicGeneralLinearMap (gal L g.1) a) (g.2 q) := fun g' hg' δ e => by
    rw [← r₂ g hg] at e ⊢
    simpa only [map_mul, E, Prod.fst_mul, Prod.snd_mul, gal_mul, adelicGeneralLinearMap_comp, mul_assoc, Equiv.Perm.mul_apply] using
      u _ (mul_mem hg' hg) (δ * generalLinearEmbeddingMap (gal K g'.1) γ) (by simpa [B.comm] using e)
  have mv₁ {x a q} (u : U x a q) (γ) : U (B.act γ x) (Y.emb (generalLinearEmbeddingMap i γ) * a) q := by simpa using mv u (one_mem _) γ
  have mv₂ {x a q} (u : U x a q) {g} (hg : g ∈ syms θ n h.layer.up) : U (B.gal g.1 x) (adelicGeneralLinearMap (gal L g.1) a) (g.2 q) := by simpa using mv u hg 1
  have sym (g) (hg : g ∈ syms θ n h.layer.up) (x a q) : U (B.gal g.1 x) (adelicGeneralLinearMap (gal L g.1) a) (g.2 q) ↔ U x a q :=
    ⟨fun u => by have := mv₂ u (inv_mem hg); rw [← adelicGeneralLinearMap_comp, ← gal_mul] at this; simpa using this, (mv₂ · hg)⟩
  have cm {g} (hg : g ∈ syms θ n h.layer.up) (q) : n (g.2 q) = g.2 (n q) := Equiv.congr_fun hg.2.eq q
  refine ⟨U, ⟨fun x => ?_, fun γ x a q => ⟨fun u => by simpa using mv₁ u γ⁻¹, (mv₁ · γ)⟩, B.triv σ triv,
    by simpa [B.triv σ triv] using sym (σ, n) ⟨h.gal, .refl n⟩, fun x a q e g hg γ _ => fx _ _ _ ?_, fun γ x a q st pw u e => ?_⟩,
    fun τ ν o c => sym (τ, ν) ⟨o, c⟩⟩
  · have sat (a q) : U x (Quot.out (mk Y S θ a q)).2 (Quot.out (mk Y S θ a q)).1 ↔ U x a q :=
      forall₄_congr fun g hg γ _ => by rw [pt_move hg.1 _ (pt_of_mk (mk_out (mk Y S θ a q)))]
    suffices IsLocallyConstant fun y : Space Y S θ => U x (Quot.out y).2 (Quot.out y).1 from
      ⟨_, this.isClopen_fiber True, fun a q => by simpa using sat a q⟩
    refine lc_of fun q => (IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_
    have H (g : G × Equiv.Perm Q) : ∀ᶠ b in 𝓝 a, ∀ k ∈ C (B.gal g.1 x) (rep x), V (rep x) (mk Y S θ (k * part S (adelicGeneralLinearMap (gal L g.1) b)) (g.2 q)) =
        V (rep x) (mk Y S θ (k * part S (adelicGeneralLinearMap (gal L g.1) a)) (g.2 q)) :=
      eventually_forall (f := fun b k => V (rep x) (mk Y S θ (k * part S (adelicGeneralLinearMap (gal L g.1) b)) (g.2 q))) ((lc _).comp_continuous ((InducedSpace₂.continuous_mk _).comp
        (continuous_snd.mul ((continuous_part S).comp (isClosedEmbedding_adelicGeneralLinearMap _).continuous.fst')))) (cpt _ _) a
    filter_upwards [Filter.eventually_all.2 H] with b H
    rw [sat, sat]
    exact propext (forall₄_congr fun g _ γ e => by simp only [pt, map_mul, H g _ (hC _ _ γ e)])
  · rw [Eσ, cm hg]; exact pt_move hg.1 _ (pt_of_mk e)
  · obtain ⟨g, hg, δ, hδ⟩ := r₁ x
    have := fr _ (generalLinearEmbeddingMap i (δ * generalLinearEmbeddingMap (gal K g.1) γ * δ⁻¹)) _ _ (hC _ _ _ (by simp [← hδ, ← B.comm, st]))
      (by rw [← map_pow, conj_pow, ← map_pow, pw]; simp) (by
        rw [Eσ, cm hg, ← pt_move hg.1 _ (pt_of_mk e)]
        simp only [map_mul, map_inv, E, mul_assoc, inv_mul_cancel_left]) (u g hg δ hδ)
    rwa [map_eq_one_iff _ (glMap_inj i), conj_eq_one_iff, map_eq_one_iff _ (glMap_inj _)] at this

end ArtinAllFields.SphereSpectrum.SmithTheory.TubeChains
