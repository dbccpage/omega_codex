import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.ThetaFunctionsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.TowerLaws.KidaCongruence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.TwistByCharacter
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.CentralTwist
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TowerIdentities
noncomputable section
namespace ArtinSoluble.L.SliceTheory.Inst
open IsLocalRing KuriharaNumbers Fix
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L₁ : LimitField p} [B.Over L.toSubgroup] {Λ O U σ : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ]
  [CommRing O] [CommGroup U] [Fintype U] [Fintype σ] (x : BoundaryTwist B L Λ O)

theorem mul_eq_val (hU : IsPGroup p U) (π : Cl L.toSubgroup x.T.S →* U) (α : U →* O) {η : 𝔾 p → O} (e : ∀ g ∈ L, α (π (cl L x.T.S g)) = η g) :
    (x.mul η).f = (Grp.val x.f α).comp (Grp.tw hU π (Edge.isHom_id _)) := by
  obtain ⟨k, hk⟩ := hU.exists_card_eq
  have h : (Fam.edge B L x.T.S).IsHom (Fam.edge B L x.T.S) (.id _ ^ p ^ k) := by
    constructor <;> intro d m <;> rw [ContinuousMonoidHom.pow_apply]
    exacts [pow_mem m _, by rw [map_pow]; exact pow_eq_one_iff_left (NeZero.ne _)]
  refine BoundaryTwist.IsMul.eq ⟨fun g m => ?_, k, h, fun a => ?_⟩
  · simp [BoundaryTwist.ch, BoundaryTwist.iwasawaTwist, Grp.tw_algebraMap, e g m]
  · rw [RingHom.comp_apply, Grp.tw_map hU 1 (Edge.isHom_id _) _ π h h fun g => ⟨rfl, by rw [ContinuousMonoidHom.pow_apply, map_pow, ← hk, pow_card_eq_one']; rfl⟩,
      tw_one]
    simp

theorem mul_twist (ξ : Cl L.toSubgroup x.T.S →* Λˣ) (hξ) {η : 𝔾 p → O} (f : x.T.IsFin η) :
    (BoundaryTwist.mul ⟨x.T, x.f.comp (Edge.twist _ ξ hξ)⟩ η).f = (x.mul η).f.comp (Edge.twist _ ξ hξ) := by
  obtain ⟨ch, k, h, pow⟩ := BoundaryTwist.isMul f
  have c := RingHom.congr_fun (BoundaryTwist.coef_mul f)
  refine BoundaryTwist.IsMul.eq ⟨fun g m => ?_, k, h, fun a => ?_⟩
  · simp only [BoundaryTwist.ch, BoundaryTwist.iwasawaTwist, BoundaryTwist.coef, RingHom.comp_apply, Edge.twist_algebraMap, Iwasawa.twist_of, map_mul] at ch c ⊢
    rw [ch g m, c, mul_assoc]
  · simp only [RingHom.comp_apply, ← Fam.CentralTwist.map_twist h (η := ξ.comp (ContinuousMonoidHom.id _ ^ p ^ k).toMonoidHom) (fun _ => hξ _) hξ fun _ => rfl]
    exact pow _

theorem prod_eq_norm [IsDomain O] (hU : IsPGroup p U) (π : Cl L.toSubgroup x.T.S →* U) {α : σ → U →* O} (q : U ≃ σ) (inj : α.Injective) {η : σ → 𝔾 p → O}
    (e : ∀ s, ∀ g ∈ L, α s (π (cl L x.T.S g)) = η s g) (a : Rg B Λ x.T) :
    ∏ s, (x.mul (η s)).f a = x.f (Algebra.norm (Rg B Λ x.T) (Grp.tw hU π (Fam.edge B L x.T.S).isHom_id a)) := by
  rw [Grp.norm_eq x.f (inj.comp q.injective)]
  exact (Fintype.prod_equiv q _ _ fun i => (RingHom.congr_fun (mul_eq_val x hU π (α (q i)) (e _)) a).symm).symm

variable {η : σ → 𝔾 p → O} (d : Dual L L₁ η) {T : KuriharaLevel L} (u : UnramOutside L L₁ T.S)
include d u

theorem isFin (s) : T.IsFin (η s) := by
  obtain ⟨k, e⟩ := d.degree
  let f : L.toSubgroup →* O := ⟨⟨fun g => η s g, d.triv s 1 (one_mem _)⟩, fun a b => d.mul s a a.2 b b.2⟩
  obtain ⟨n, hn⟩ := Subgroup.index_dvd_of_le (H := L₁.toSubgroup.subgroupOf L) (K := f.ker) fun g => d.triv s g
  refine KuriharaLevel.isFin_of (d.mul s) (k := k) (fun g m => ?_) L₁ (fun g _ => d.triv s g) fun w n g a b => d.triv s g (u w n ⟨a, b⟩)
  rw [← e, d.card.trans hn, pow_mul, show η s g = f ⟨g, m⟩ from rfl, ← map_pow, f.ker.pow_index_mem _, one_pow]

theorem exists_group [IsDomain O] : ∃ (U : Type) (_ : CommGroup U) (_ : Fintype U) (_ : TopologicalSpace U) (_ : DiscreteTopology U) (_ : IsPGroup p U)
    (π : Cl L.toSubgroup T.S →ₜ* U), Function.Surjective π ∧ (∀ g, π (toCl _ _ g) = 1 ↔ g.1 ∈ L₁) ∧
      ∃ (α : σ → U →* O) (_ : U ≃ σ), α.Injective ∧ ∀ s, ∀ g ∈ L, α s (π (cl L T.S g)) = η s g := by
  choose ν _ _ e using isFin d u
  let N := Z.clSub L L₁ T.S
  let _ := Fintype.ofFinite (_ ⧸ N.toSubgroup)
  let α (s) : _ ⧸ N.toSubgroup →* O := QuotientGroup.lift _ (ν s) <| by rintro _ ⟨g, hg, rfl⟩; simpa using (e s g g.2).trans (d.triv s g hg)
  have inj : α.Injective := fun i k q => d.inj i k fun g m => (e i g m).symm.trans (.trans (DFunLike.congr_fun q (cl L T.S g : _ ⧸ N.toSubgroup)) (e k g m))
  have ix := N.toSubgroup.index_comap_of_surjective (f := (toCl _ T.S).toMonoidHom) (toCl_surjective _ _)
  have hN : N.toSubgroup.comap (toCl _ T.S).toMonoidHom = L₁.toSubgroup.subgroupOf L :=
    Eq.symm <| (Subgroup.le_comap_map _ _).eq_of_not_lt fun lt => (Subgroup.index_strictAnti lt).not_ge <|
      (d.card.ge.trans ((Z.card_le_of_injective inj).trans Fintype.card_eq_nat_card.le)).trans ix.ge
  have c := d.card.trans (hN ▸ ix :)
  have hU : IsPGroup p (_ ⧸ N.toSubgroup) := .of_card (c.symm.trans d.degree.choose_spec)
  have q := (Fintype.equivOfCardEq (β := _ ⧸ N.toSubgroup) (c.trans Nat.card_eq_fintype_card)).symm
  exact ⟨_ ⧸ N.toSubgroup, inferInstance, inferInstance, inferInstance, inferInstance, hU, ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩,
    QuotientGroup.mk_surjective, fun g => (QuotientGroup.eq_one_iff _).trans (SetLike.ext_iff.1 hN g), α, q, inj, e⟩

end ArtinSoluble.L.SliceTheory.Inst
