import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.Boundedness.Chains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubularNeighbourhood
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.LatticeStabiliserDimension
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.SphereSpectrum.SmithTheory.Bd
open Ch ArtinAllFields.Cx Function
variable {p N b : ℕ} [hp : Fact p.Prime] {K L R G Q Γ₀ Γ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [Group Γ₀]
  [Group Γ] [MulSemiringAction G L] {X : Side p K} {T : Set (Pl K)} {Y : Side p L} {S : Set (Pl L)} {i : K →+* L} {σ : G}
  {θ : Torus N L →* Equiv.Perm Q} {n : Equiv.Perm Q} {χ : Torus N L →* Rˣ}

variable (N Y S b) in
def HasDim : Prop := ∀ (Γ : Type) [Group Γ] (φ : GeneralLinearOver L N →* GeneralLinearOver L N) (E : Ext p Γ φ) (x : Lat p N S) (H : Subgroup Γ),
  (∀ γ, E.ι γ ∈ H → Y.emb γ • x = x) → HasHomologicalDimensionLE H b

theorem countable_rationalGeneralLinear : Countable (GeneralLinearOver L N) :=
  have : Countable L := Finsupp.Countable.of_moduleFinite (R := ℚ)
  Injective.countable (β := Fin N → Fin N → L) (f := fun γ : GeneralLinearOver L N => γ.val) fun _ _ e => Units.ext e

theorem exists_hasDim (N s D : ℕ) : ∃ b, ∀ {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L] (Y : Side p L) {S : Set (Pl L)}, IsLev p S → S.ncard ≤ s → deg L ≤ D →
    HasDim N b Y S := (exists_hDim N s D 0).imp fun b h p _ L _ _ Y S lev u v Γ _ φ E x H k => by
  have := countable_rationalGeneralLinear (L := L) (N := N)
  have := E.countable
  refine h p L Unit Γ Y S lev u v ⟨1, fun _ _ _ => rfl⟩ (E.ι.comp (.fst _ _)) (E.inj.comp Prod.fst_injective) ?_ x H fun z => k z.1
  exact Subgroup.finiteIndex_of_le (E.ker.ge.trans fun _ ⟨γ, e⟩ => ⟨(γ, 1), e⟩)

variable (Y S σ θ n χ b) in
structure IsAut : Prop where
  lev : IsLev p S
  finite : Finite Q
  smooth : Smooth S θ
  order : σ ^ p = 1
  pow : n ^ p = 1
  isOver : IsOver Y S θ Y S θ (gal L σ) n
  inv : ∀ t, χ (part S ∘ ideleMap (gal L σ) ∘ t) = χ (part S ∘ t)
  char : (p : R) = 0
  dim : HasDim N b Y S

theorem ideleMap_id' : ⇑(ideleMap (.id L)) = id := by simp [ideleMap]

theorem isOver_id : IsOver Y S θ Y S θ (.id L) id := ⟨by ext; simp, by ext; simp, by simp [ideleMap_id']⟩

omit hp [NumberField L] in
theorem iterate_gal {A : Type} (F : (L →+* L) → A → A) (one : ∀ a, F (.id L) a = a) (mul : ∀ i j a, F (RingHom.comp j i) a = F j (F i a)) (o : σ ^ p = 1) (a) :
    (F (gal L σ))^[p] a = a := by
  suffices ∀ k, (F (gal L σ))^[k] a = F (gal L (σ ^ k)) a by rw [this, o, gal_one, one]
  intro k
  induction k with
  | zero => rw [pow_zero, gal_one, one]; rfl
  | succ k ih => rw [iterate_succ_apply', pow_succ', gal_mul, mul, ih]

variable (Y S σ θ n χ b) in
structure Acts {φ : Γ₀ →* Γ₀} (E : Ext p Γ φ) (e : Γ₀ → GeneralLinearOver L N) [MulAction Γ (GA L N)] [MulAction Γ Q] [MulAction Γ (Space Y S θ)] : Prop where
  sec : IsSec Γ (Space.mk Y S θ) (inducedCoefficientModule Y S θ χ)
  ι : ∀ γ a q, E.ι γ • Space.mk Y S θ a q = .mk Y S θ (Y.emb (e γ) * a) q
  g : ∀ a q, E.g • Space.mk Y S θ a q = .mk Y S θ (adelicGeneralLinearMap (gal L σ) a) (n q)
  mv_ι : ∀ γ (f : GA L N → Q → R), mv (E.ι γ) f = fun a => f ((Y.emb (e γ))⁻¹ * a)
  mv_g : ∀ f : GA L N → Q → R, mv E.g f = galFn σ (· ∘ n.symm) f
  tile : ∀ (I : Type) [MulAction Γ I], (∀ γ (v : I), E.ι γ • v = v → γ = 1) → ∃ P : Set (Set (Space Y S θ)), Tile I E.δ P b

namespace IsAut
variable (h : IsAut b Y S σ θ n χ)
include h

theorem exists_ext : ∃ (Γ : Type) (_ : Group Γ), Nonempty (Ext p Γ (generalLinearEmbeddingMap (N := N) (gal L σ))) :=
  Bd.exists_ext _ (iterate_gal (fun i => generalLinearEmbeddingMap i) (fun _ => rfl) (fun _ _ _ => rfl) h.order)

theorem acts {φ : Γ₀ →* Γ₀} (E : Ext p Γ φ) (e : Γ₀ →* GeneralLinearOver L N) (inj : Injective e) (cm : ∀ γ, generalLinearEmbeddingMap (gal L σ) (e γ) = e (φ γ)) :
    ∃ (_ : MulAction Γ (GA L N)) (_ : MulAction Γ Q) (_ : MulAction Γ (Space Y S θ)), Acts b Y S σ θ n χ E e := by
  have := h.finite
  obtain ⟨A, a₁, a₂⟩ := E.action (fun γ a => Y.emb (e γ) * a) (adelicGeneralLinearMap (gal L σ)) (by simp) (by simp [mul_assoc])
    (iterate_gal (fun i => adelicGeneralLinearMap i) adelicGeneralLinearMap_id (fun i j => adelicGeneralLinearMap_comp i j) h.order) fun γ a => by rw [map_mul, adelicGeneralLinearMap_emb h.isOver.side, cm]
  obtain ⟨B, b₁, b₂⟩ := E.action (fun _ q => q) n (by simp) (by simp) (Equiv.congr_fun h.pow) (by simp)
  choose F hF cont lat using E.ind (fun γ => ∃ F : Space Y S θ → Space Y S θ, (∀ a q, F (.mk Y S θ a q) = .mk Y S θ (γ • a) (γ • q)) ∧ Continuous F ∧
      ∀ y z, (F y).lat = (F z).lat ↔ y.lat = z.lat)
    (fun γ => ⟨_, fun a q => by rw [isOver_id.map_mk, a₁, b₁, adelicGeneralLinearMap_id]; rfl, isOver_id.continuous (Y.emb (e γ)), isOver_id.lat_eq _⟩)
    ⟨_, fun a q => by rw [h.isOver.map_mk, a₂, b₂, one_mul], h.isOver.continuous 1, h.isOver.lat_eq _⟩
    fun _ _ ⟨F, a, b, c⟩ ⟨F', a', b', c'⟩ => ⟨_, by simp [a, a', mul_smul], b.comp b', fun _ _ => (c ..).trans (c' ..)⟩
  obtain ⟨C, rfl⟩ : ∃ _ : MulAction Γ (Space Y S θ), (fun γ z => γ • z) = F := by
    refine ⟨{ smul := F, one_smul := fun z => show F _ z = z from ?_, mul_smul := fun _ _ z => show F _ z = F _ (F _ z) from ?_ }, rfl⟩ <;>
      obtain ⟨a, q, rfl⟩ := z.mk_surjective <;> simp only [hF, one_smul, mul_smul]
  beta_reduce at hF cont lat
  refine ⟨A, B, C, ⟨hF, fun γ => ?_, fun u f => locallyConstant_mul_mem_inducedCoefficientModule h.lev h.smooth (LocallyConstant.charFn R u).2,
    fun f m => ⟨_, (isCompact_supp h.lev h.smooth m).1, fun a q k => ⟨a, q, rfl, k⟩⟩⟩, fun _ _ _ => by rw [hF, a₁, b₁], fun _ _ => by rw [hF, a₂, b₂],
    fun γ f => ?_, fun f => ?_, fun I _ free => ⟨Set.range fun z : Space Y S θ => {y | y.lat = z.lat}, ?_⟩⟩
  · refine E.ind (fun γ => ∀ f ∈ inducedCoefficientModule Y S θ χ, (fun a q => f (γ • a) (γ • q)) ∈ inducedCoefficientModule Y S θ χ) (fun γ f m => ?_) (fun f m => ?_)
      (fun _ _ u v f m => by simpa only [mul_smul] using v _ (u f m)) γ⁻¹
    · convert isOver_id.pullFn_mem (χ₀ := χ) (by simp [ideleMap_id']) (Y.emb (e γ)) m using 1
      ext; simp [a₁, b₁]
    · convert h.isOver.pullFn_mem h.inv 1 m using 1
      ext; simp [a₂, b₂]
  · ext; rw [mv_apply, ← map_inv, a₁, b₁, map_inv, map_inv]
  · ext a q
    refine congrArg₂ f (inv_smul_eq_iff.2 ?_) (inv_smul_eq_iff.2 (by simp [b₂]))
    rw [a₂, ← adelicGeneralLinearMap_comp, ← gal_mul, mul_inv_cancel, gal_one, adelicGeneralLinearMap_id]
  have := countable_rationalGeneralLinear (L := L) (N := N)
  have := inj.countable
  refine ⟨E.countable, ⟨cont⟩, Space.totallySeparated Y h.lev h.smooth, fun γ v k f => ?_, Set.forall_mem_range.2 fun _ => Space.isCompact_lat Y h.lev h.smooth _,
    Set.forall_mem_range.2 fun _ => Space.isLocallyConstant_lat.isClopen_fiber _, fun z => ⟨_, ⟨⟨z, rfl⟩, rfl⟩, ?_⟩,
    fun γ => Set.forall_mem_range.2 fun z => ⟨γ • z, ?_⟩, Set.forall_mem_range.2 fun z => ?_⟩
  · obtain ⟨γ, rfl⟩ := E.ker.ge k
    rw [free γ v f, map_one]
  · rintro _ ⟨⟨y, rfl⟩, k : _ = _⟩; simp only [k]
  · exact Set.ext ((MulAction.surjective γ).forall.2 fun y => by rw [Set.smul_mem_smul_set_iff]; exact lat ..)
  obtain ⟨Γ', _, ⟨E'⟩⟩ := h.exists_ext
  obtain ⟨j, j₁, j₂⟩ := E.lift (E'.ι.comp e) E'.g E'.pow (by simp [E'.conj, cm])
  have δ := E.ind (fun γ => E'.δ (j γ) = E.δ γ) (by simp [j₁]) (by simp [j₂, E.gen, E'.gen]) (by simp +contextual)
  have pre {γ a} (k : j γ = E'.ι a) : ∃ c, E.ι c = γ ∧ e c = a := by
    obtain ⟨c, rfl⟩ := E.ker.ge (show E.δ γ = 1 by simp [← δ, k])
    exact ⟨c, rfl, E'.inj ((j₁ c).symm.trans k)⟩
  have ji : Injective j := (injective_iff_map_eq_one j).2 fun γ k => by
    obtain ⟨c, rfl, k'⟩ := pre (k.trans E'.ι.map_one.symm)
    rw [(map_eq_one_iff e inj).1 k', map_one]
  refine (h.dim Γ' _ E' z.lat _ ?_).of_injective (Subgroup.equivMapOfInjective _ j ji).toMonoidHom (MulEquiv.injective _)
  rintro _ ⟨γ, m, k⟩
  obtain ⟨c, rfl, rfl⟩ := pre k
  have : (E.ι c • z).lat = z.lat := (MulAction.mem_stabilizer_iff.1 m).le ⟨z, rfl, rfl⟩
  obtain ⟨a, q, rfl⟩ := z.mk_surjective
  rw [hF, a₁] at this
  simp only [Space.lat_mk] at this ⊢
  exact this

theorem bdd_sys (r : ℕ) (neat : ∀ (Γ : Type) [Group Γ] (E : Ext p Γ (generalLinearEmbeddingMap (N := N) (gal L σ))) γ a q, (E.ι γ * E.g) ^ p = 1 →
      Space.mk Y S θ (Y.emb γ * adelicGeneralLinearMap (gal L σ) a) (n q) = .mk Y S θ a q → ∃ x, γ * generalLinearEmbeddingMap (gal L σ) x = x) (nt : IsNeatAction p S θ) :
    Bdd (galoisChainAction σ n (Y.sys (inducedCoefficientModule Y S θ χ) .univ)) (b + 3 + r) := by
  obtain ⟨Γ, _, ⟨E⟩⟩ := h.exists_ext
  obtain ⟨_, _, _, k⟩ := h.acts E (.id _) injective_id fun _ => rfl
  obtain ⟨_, v₁, v₂⟩ := E.action (fun γ (v : SubspaceFlagVertex L N) => γ • v) (vertexEmbeddingMap (gal L σ)) (one_smul _) mul_smul (iterate_gal vertexEmbeddingMap vertexEmbeddingMap_id vertexEmbeddingMap_comp h.order) (vertexEmbeddingMap_smul _)
  have v : (Y.sys (inducedCoefficientModule Y S θ χ) .univ).Valid := Y.valid_sys
  obtain ⟨P, t⟩ := k.tile (SubspaceFlagVertex L N) fun γ x e => v.free γ x ((v₁ ..).symm.trans e)
  refine k.sec.bdd h.char E t (t.thin_univ (fun γ o z f => ?_) r) v v₁ k.mv_ι (fun _ _ _ => by simp) (fun s f m => funext fun a => m a fun _ _ => .inr (.inr trivial)) v₂ k.mv_g
  obtain ⟨a, q, rfl⟩ := z.mk_surjective
  obtain rfl | ⟨γ, j, o', m, rfl⟩ := E.order_p (MulAction.stabilizer Γ (Space.mk Y S θ a q)) (fun γ o m => nt.eq_one o ((k.ι ..).symm.trans m)) o f
  · exact ⟨default, one_smul ..⟩
  rw [MulAction.mem_stabilizer_iff, mul_smul, k.g, k.ι] at m
  obtain ⟨x, e⟩ := neat Γ E γ a q o' m
  refine ⟨.plain x, (MulAction.stabilizer Γ _).zpow_mem ?_ j⟩
  rw [MulAction.mem_stabilizer_iff, mul_smul, v₁, v₂]
  exact Vx.ext e (show _ '' (_ '' ∅) = ∅ by simp)

theorem bdd_tube [MulSemiringAction G K] {B : BuildingTube N K G} {U r} (fix : ∀ a, σ • i a = i a) (triv : ∀ a : K, σ • a = a) (good : B.IsGood X T r)
    (tb : B.IsTube Y S i σ U n θ) (nt : IsNeatAction p S θ) : Bdd (B.galTube Y i σ U (inducedCoefficientModule Y S θ χ) n) (b + 3 + r) := by
  obtain ⟨Γ, _, ⟨E⟩⟩ := Bd.exists_ext (p := p) (.id (GeneralLinearOver K N)) fun _ => iterate_fixed rfl _
  have inj : Injective (generalLinearEmbeddingMap (N := N) i) := Units.map_injective (Matrix.map_injective i.injective)
  obtain ⟨_, _, _, k⟩ := h.acts E (generalLinearEmbeddingMap i) inj fun γ => by ext; exact fix _
  have v : (B.tube Y i U (inducedCoefficientModule Y S θ χ)).Valid := tb.valid
  obtain ⟨_, v₁, v₂⟩ := E.action B.actVx id v.act_one v.act_mul (by simp) (by simp)
  obtain ⟨_, x₁, x₂⟩ := E.action (fun γ => B.act γ) id (by simp) (by simp) (by simp) (by simp)
  obtain ⟨P, t⟩ := k.tile B.V fun γ x e => v.free γ x ((v₁ ..).symm.trans e)
  obtain ⟨c, mono, inv⟩ := good.rank
  choose V cl mem using tb.clopen
  have eqv := E.ind (fun γ => ∀ x z, γ • z ∈ V (γ • x) ↔ z ∈ V x)
    (fun γ x z => by obtain ⟨a, q, rfl⟩ := z.mk_surjective; rw [k.ι, x₁, mem, mem, tb.act])
    (fun x z => by obtain ⟨a, q, rfl⟩ := z.mk_surjective; rw [k.g, x₂, mem, mem, tb.gal]; rfl) (by simp +contextual [mul_smul])
  obtain ⟨𝒰, th, hU⟩ := t.thin_cover Vx.fl c (fun v x a y b e => by_contra fun ne => (v.chain a b ne).elim
      (fun l => (mono (l.lt_of_ne ne)).ne e) fun l => (mono (l.lt_of_ne' ne)).ne' e)
    (E.ind _ (by simp [x₁, inv]) (by simp [x₂]) (by simp +contextual [mul_smul]))
    (E.ind _ (fun γ v => by simp only [v₁, ← Set.image_smul, x₁]; rfl) (fun v => by simp only [v₂, ← Set.image_smul, x₂, id, Set.image_id']) (by simp +contextual [mul_smul]))
    cl (fun γ x => Set.ext ((MulAction.surjective γ).forall.2 fun z => by rw [eqv, Set.smul_mem_smul_set_iff])) fun γ x o fx z m fz w => by
      obtain ⟨a, q, rfl⟩ := z.mk_surjective
      obtain rfl | ⟨γ, j, o, ⟨fx : _ • x = x, fz : _ • Space.mk Y S θ a q = _⟩, e⟩ := E.order_p (MulAction.stabilizer Γ x ⊓ MulAction.stabilizer Γ (Space.mk Y S θ a q))
        (fun γ o m => (map_eq_one_iff _ inj).1 (nt.eq_one (by rw [← map_pow, o, map_one]) ((k.ι ..).symm.trans m.2))) o ⟨fx, fz⟩
      · exact one_smul ..
      rw [mul_smul, x₁, x₂] at fx
      rw [mul_smul, k.g, k.ι] at fz
      rw [Commute.mul_pow (a := E.ι γ) (E.conj γ).symm, E.pow, mul_one, ← map_pow, map_eq_one_iff _ E.inj] at o
      rw [← e, tb.free γ x a q fx o ((mem ..).1 m) fz, map_one, one_mul]
      exact (MulAction.stabilizer Γ w).zpow_mem (v₂ w) j
  refine k.sec.bdd h.char E t th v v₁ k.mv_ι (fun s ne f => ?_) (fun _ _ m => m) (fun w => (v₂ w).trans ?_) k.mv_g
  · simp only [B.mem_sub, hU s ne, mem, Shares]
  · exact Vx.ext (by ext; exact (triv _).symm) (by simp [BuildingTube.galoisActVertex, tb.triv])

end IsAut

theorem hilbert (E : Ext p Γ (generalLinearEmbeddingMap (N := N) (gal L σ))) (o : orderOf σ = p) (fx : IsFixed i (Subgroup.zpowers σ)) {γ} (h : (E.ι γ * E.g) ^ p = 1) :
    ∃ x, γ * generalLinearEmbeddingMap (gal L σ) x = x := by
  let s : Subgroup.zpowers σ := ⟨σ, Subgroup.mem_zpowers σ⟩
  have os : orderOf s = p := by simpa [s]
  have gen : ∀ x, x ∈ Subgroup.zpowers s := fun ⟨_, k, e⟩ => ⟨k, Subtype.ext e⟩
  have hom {c : Γ} (h : c ^ p = 1) : ∃ f : _ →* Γ, f s = c :=
    ⟨_, monoidHomOfForallMemZpowers_apply_gen gen (os ▸ orderOf_dvd_of_pow_eq_one h)⟩
  obtain ⟨u, hu⟩ := hom h
  obtain ⟨w, hw⟩ := hom E.pow
  have pow (x) : ∃ k : ℕ, s ^ k = x := (orderOf_pos_iff.1 (os ▸ hp.1.pos)).mem_powers_iff_mem_zpowers.2 (gen x)
  choose c hc using fun x => E.exists_mul (γ := u x) (c := w x) (by obtain ⟨k, rfl⟩ := pow x; simp [hu, hw])
  have conj (x a) : E.ι (generalLinearEmbeddingMap (gal L x) a) * w x = w x * E.ι a := by
    obtain ⟨k, rfl⟩ := pow x
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', w.map_mul, hw, mul_assoc, ← ih, ← mul_assoc E.g, E.conj, gal_mul, mul_assoc]; rfl
  obtain ⟨x, e⟩ := fx.hilbert90 c fun x y => E.inj (mul_right_cancel (b := w (x * y)) (by
    rw [hc, map_mul, ← hc, ← hc, mul_assoc, ← mul_assoc (w x), ← conj]; simp only [map_mul, mul_assoc]))
  refine ⟨x⁻¹, ?_⟩
  have : c s = γ := E.inj (by simpa [hu, hw] using hc s)
  rw [map_inv, show generalLinearEmbeddingMap (gal L σ) x = _ from e s, this]; group

end ArtinAllFields.SphereSpectrum.SmithTheory.Bd
