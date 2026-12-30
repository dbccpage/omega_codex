import Gln.ArtinConjecture.AllFields.SphereSpectrum.ChainDiagram
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.TubularNeighbourhood
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.WreathProduct
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open CategoryTheory Ch ArtinAllFields.Cx Multiplicative
variable {p N n c₀ k : ℕ} [Fact p.Prime] {K : ℕ → Type} [∀ k, Field (K k)] [∀ k, NumberField (K k)] {X : ∀ k, Side p (K k)} {S : ∀ k, Set (Pl (K k))}
  {E D Q Y B C R : Type} [Preorder C] [CommGroup D] [CommGroup Q] [CommRing R] {ι : ∀ k, E → K k} {g : MulAut Q} {τ : ∀ k, Torus (K k) N →* D × Q}
  {la : ∀ k, (Af (K k))ˣ → Y} (T : Stage n X S ι g c₀ τ la) (h : k < n) (U : Levels C g) (V : LatMap p B g n)

namespace SmithTheory
variable (p k) in
abbrev incl (c : C) : Pts p U k c →* Pts p U (k + 1) c := Subgroup.inclusion (pts_mono k.le_succ)

abbrev midPerm (c : C) : GammaSpaceModel.Mid B (GammaSpaceModel.step p k) →* Equiv.Perm (Pts p U (k + 1) c) := ((V.lower h).perm U c).comp (GammaSpaceModel.Mid.up B _)

theorem midPerm_incl (c w q) : midPerm h U V c w (incl p k U c q) = incl p k U c ((V.lower h.le).perm U c (GammaSpaceModel.Mid.down B _ w) q) := by
  obtain ⟨t, σ⟩ := w
  obtain ⟨j, rfl⟩ := Cyc.exists_nat σ
  refine Subtype.ext (congrArg₂ (fun a b => (V.ν a : Q ⧸ U.U c)⁻¹ * b) (GammaSpaceModel.Lat.incl_incl (GammaSpaceModel.step p k) (pow_dvd_pow p h) t) ?_)
  show ((ofAdd j : Cyc p (k + 1)) • incl p k U c q).1 = ((ofAdd (ZMod.castHom (GammaSpaceModel.step p k) _ j) : Cyc p k) • q).1
  rw [map_natCast (ZMod.castHom _ _), Pts.coe_smul, Pts.coe_smul]; rfl

theorem midPerm_c (c q) : (midPerm h U V c (GammaSpaceModel.Mid.c B _) q).1 = U.act c (p ^ k) q := by
  rw [← Pts.coe_smul]
  exact congrArg _ (show ((V.lower h).pts U c 1)⁻¹ * _ = _ by rw [map_one, inv_one, one_mul]; rfl)

omit [Fact p.Prime] in
theorem mid_commute (w) : Commute (GammaSpaceModel.Mid.c B (GammaSpaceModel.step p k)) w := by
  have : GammaSpaceModel.cycMap (GammaSpaceModel.step p k) (ofAdd (p ^ k : ℕ)) = 1 := (map_natCast (ZMod.castHom (GammaSpaceModel.step p k) (ZMod (p ^ k))) _).trans (ZMod.natCast_self _)
  exact SemidirectProduct.ext (show 1 * GammaSpaceModel.Lat.rot _ _ (GammaSpaceModel.cycMap (GammaSpaceModel.step p k) (ofAdd (p ^ k : ℕ))) w.left = w.left * 1 by rw [this]; simp) (mul_comm _ _)

end SmithTheory

namespace Stage

theorem smooth_θ (l : k ≤ n) (sm : SmithTheory.Smooth (S k) (τ k)) (c) : SmithTheory.Smooth (S k) (T.θ l U c) :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun t => (IsLocallyConstant.eventually_eq sm t).mono fun _ e =>
    Equiv.ext fun q => Subtype.ext (congrArg (fun x : D × Q => (x.2 : Q ⧸ U.U c)⁻¹ * q.1) e)

def _root_.ArtinAllFields.SphereSpectrum.IsNeatQuotient (p n : ℕ) (S : ∀ k, Set (Pl (K k))) (τ : ∀ k, Torus (K k) N →* D × Q) (H : Subgroup Q) : Prop :=
  ∀ k ≤ n, ∃ v ∈ S k, ∀ t, t ^ p = 1 → (τ k t).2 ∈ H → ∀ i, part {v} (t i) = 1

theorem neat_theta_of_neatAt (l : k ≤ n) {c} (deep : IsNeatQuotient p n S τ (U.U c)) : SmithTheory.IsNeatAction p (S k) (T.θ l U c) := fun t q o e => by
  obtain ⟨v, m, neat⟩ := deep k l
  rw [θ_apply, mul_eq_right, inv_eq_one] at e
  refine ⟨v, m, fun i => ?_⟩
  have := neat (part (S k) ∘ t) (funext fun i => by simp [← map_pow, show t i ^ p = 1 from congrFun o i])
    ((QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val e)) i
  simpa [part, val_mix, ArtinSoluble.Z.K.Ad.ev_idem, m] using congrArg (fun x => ev v x.val) this

theorem isOver_perm (l : k ≤ n) (V : LatMap p B g k) (c w) : letI := T.act
    SmithTheory.IsOver (X k) (S k) (T.θ l U c) (X k) (S k) (T.θ l U c) (gal (K k) (SemidirectProduct.right w)) (V.perm U c w) :=
  letI := T.act; ⟨(T.galLev k l).side _, (T.galLev k l).stable _, T.perm_θ l U V c w⟩

theorem τ_part (t) : τ (k + 1) (part (S (k + 1)) ∘ ideleMap (T.emb k h) ∘ t) = τ k (part (S k) ∘ t) := by
  let _ := T.act
  rw [← T.τ_emb k h]
  simp only [Function.comp_def, ideleMap_part, (T.layer k h).places]

variable (k) in
abbrev actDown : MulSemiringAction (Cyc p (k + 1)) (K k) := letI := T.act; .compHom _ (GammaSpaceModel.cycMap (GammaSpaceModel.step p k))

theorem actDown_nat (j : ℕ) (x : K k) : (letI := T.actDown k; (ofAdd j : Cyc p (k + 1)) • x) = letI := T.act; (ofAdd j : Cyc p k) • x :=
  letI := T.act; congrArg (fun a => (ofAdd a : Cyc p k) • x) (map_natCast (ZMod.castHom (GammaSpaceModel.step p k) (ZMod (p ^ k))) j)

theorem actDown_gen (x : K k) : letI := T.actDown k; (ofAdd (p ^ k : ℕ) : Cyc p (k + 1)) • x = x := by
  let _ := T.act
  rw [T.actDown_nat, ZMod.natCast_self]; exact one_smul _ x

variable (sm : SmithTheory.Smooth (S (k + 1)) (τ (k + 1)))
include sm

theorem isRes (χ : D →* Rˣ) : letI := T.act; SmithTheory.IsRes (S k) (S (k + 1)) (T.emb k h) (ofAdd (p ^ k : ℕ) : Cyc p (k + 1))
    (χ.comp ((MonoidHom.fst _ _).comp (τ k))) (χ.comp ((MonoidHom.fst _ _).comp (τ (k + 1)))) := by
  let _ := T.act
  refine ⟨IsLocallyConstant.comp sm fun x => χ x.1, fun t => congrArg χ ?_, fun t => congrArg (fun x => χ x.1) (T.τ_part h t)⟩
  have := congrArg Prod.fst (T.τ_gal _ h (p ^ k) (part (S (k + 1)) ∘ t))
  simp only [Function.comp_def, ideleMap_part, (T.galLev _ h).stable] at this
  exact this

variable [Finite Q]

theorem isFix (c) : letI := T.act; SmithTheory.IsFix (X k) (S k) (X (k + 1)) (S (k + 1)) (T.emb k h) (ofAdd (p ^ k : ℕ) : Cyc p (k + 1)) (T.θ h.le U c) (T.θ h U c)
    (SmithTheory.incl p k U c) (SmithTheory.midPerm h U V c (GammaSpaceModel.Mid.c B _)) := by
  let _ := T.act
  refine ⟨T.layer k h, inferInstance, T.smooth_θ U h sm c, ⟨(T.layer k h).side, (T.layer k h).places,
    fun t q => Subtype.ext (congrArg (fun x : D × Q => (x.2 : Q ⧸ U.U c)⁻¹ * q.1) (T.τ_part h t).symm)⟩,
    T.isOver_perm U h _ c (GammaSpaceModel.Mid.up B _ (GammaSpaceModel.Mid.c B (GammaSpaceModel.step p k))), ?_, Subgroup.inclusion_injective _, fun q => ?_⟩
  · rw [← map_pow, orderOf_dvd_iff_pow_eq_one.1 (GammaSpaceModel.Mid.orderOf_c p k).dvd, map_one]
  · rw [Subtype.ext_iff, SmithTheory.midPerm_c]
    exact ⟨fun ⟨x, e⟩ => e ▸ x.2, fun e => ⟨⟨q, e⟩, rfl⟩⟩

theorem exists_tubes (deep : IsNeatQuotient p n S τ (⨆ c, U.U c)) : letI := T.act; letI := T.actDown k
    ∀ {P : SmithTheory.BuildingTube N (K k) (Cyc p (k + 1))} {r}, P.IsGood (X k) (S k) r → ∃ W : ∀ c, P.P → GA (K (k + 1)) N → Pts p U (k + 1) c → Prop,
      (∀ c, P.IsTube (X (k + 1)) (S (k + 1)) (T.emb k h) (ofAdd (p ^ k : ℕ) : Cyc p (k + 1)) (W c) (SmithTheory.midPerm h U V c (GammaSpaceModel.Mid.c B _)) (T.θ h U c)) ∧
      ∀ c c' (l : c ≤ c') (w : GammaSpaceModel.Mid B (GammaSpaceModel.step p k)) x a q,
        W c x (adelicGeneralLinearMap (gal (K (k + 1)) w.right⁻¹) a) (Pts.proj l ((SmithTheory.midPerm h U V c' w).symm q)) → W c' (P.gal w.right x) a q := by
  let _ := T.act; let _ := T.actDown k
  intro P r good
  let U' : Levels (WithBot C) g := ⟨WithBot.recBotCoe (⨆ c, U.U c) U.U, by
    rintro (_ | a) (_ | b) l
    exacts [le_rfl, le_iSup U.U b, (WithBot.not_coe_le_bot a l).elim, U.anti (WithBot.coe_le_coe.1 l)], by
    rintro (_ | c)
    exacts [show ⨆ c, U.U c ≤ (⨆ c, U.U c).comap g.toMonoidHom from iSup_le fun c x m => le_iSup U.U c (U.stable c x m), U.stable c]⟩
  obtain ⟨W, tb, inv⟩ := (T.isFix h U' V sm ⊥).exists_tube (T.neat_theta_of_neatAt U' h deep)
    (fun σ a => by obtain ⟨j, rfl⟩ := Cyc.exists_nat σ; rw [← T.emb_gal, ← T.actDown_nat]) (.all _) good
  let π (c : C) : Pts p U (k + 1) c → Pts p U' (k + 1) ⊥ := Pts.proj (U := U') (c' := (c : WithBot C)) bot_le
  have pp (c w q) : π c (SmithTheory.midPerm h U V c w q) = SmithTheory.midPerm h U' V ⊥ w (π c q) := (V.lower h).proj_perm (U := U') (c' := (c : WithBot C)) bot_le _ q
  refine ⟨fun c x a q => W x a (π c q), fun c => tb.comap (π c) (by rintro t ⟨⟨q⟩, _⟩; rfl) (pp c _), fun c c' l w x a q m => ?_⟩
  have := (inv w.right (SmithTheory.midPerm h U' V ⊥ w) (T.isOver_perm U' h _ ⊥ (GammaSpaceModel.Mid.up B _ w)) ((SmithTheory.mid_commute w).map _) _ _ _).2 m
  rwa [← adelicGeneralLinearMap_comp, ← gal_mul, mul_inv_cancel, gal_one, adelicGeneralLinearMap_id, show ∀ q, π c (Pts.proj l q) = π c' q by rintro ⟨⟨q⟩, _⟩; rfl, ← pp,
    Equiv.apply_symm_apply] at this

omit sm in
theorem _root_.ArtinAllFields.SphereSpectrum.IsNeatQuotient.at {U : C → Subgroup Q} (h : IsNeatQuotient p n S τ (⨆ c, U c)) (c) : IsNeatQuotient p n S τ (U c) :=
  fun k l => (h k l).imp fun _ a => ⟨a.1, fun t o m => a.2 t o (le_iSup U c m)⟩

end ArtinAllFields.SphereSpectrum.Stage
