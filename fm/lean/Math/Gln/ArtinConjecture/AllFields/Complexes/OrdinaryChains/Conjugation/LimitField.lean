import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Conjugation.Coefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.StageFunctoriality
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GlobalReciprocity.ArtinSymbol
noncomputable section
open scoped Classical
namespace ArtinAllFields.Cx.StageConjugation
open ArtinSoluble Filter Function StageFunctoriality Lc
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {g : 𝔾 p}

theorem unif_gal {K G : Type} [Field K] [NumberField K] [Group G] [MulSemiringAction G K] (σ : G) {S : Set (Pl K)} {v} (hv : v ∉ S) :
    ∃ u a, u ∈ GlobalReciprocity.SU S ∧ ideleMap (gal K σ) (unif (below (gal K σ) v)) = unif v * princ a * part Sᶜ u := by
  refine ⟨(unif v)⁻¹ * ideleMap (gal K σ) (unif (below (gal K σ) v)), 1, fun w _ => ?_, ?_⟩
  · rw [Units.val_mul, map_mul, map_units_inv, inv_mul_eq_one₀ (EpsilonCharacter.val_ne _ _)]
    exact .trans (by simp only [valuation_unif, (below_bijective σ).1.eq_iff]) (val_gal σ w _).symm
  · simp only [unif, map_mul, map_inv, map_one, mul_one, ideleMap_part, part_part, show Sᶜ ∩ {v} = {v} by simpa, mul_inv_cancel_left,
      show below (gal K σ) ⁻¹' {below (gal K σ) v} = {v} from Set.ext fun _ => (below_bijective σ).1.eq_iff]

variable (h : ∀ a, g * a * g⁻¹ ∈ F.G ↔ a ∈ F.G) (hS : ∀ w : Place p, g • w ∈ S ↔ w ∈ S) {G : ℕ → Type} [∀ m, Group (G m)] [∀ m, MulSemiringAction (G m) (F.StageField m)]

variable (S) in
structure Stages (σ : ∀ m, G m) : Prop where
  keeps : ∀ m, Keeps (F.side m) (S.st m) (σ m)
  recH : ∀ x, (S.localArtinSymbol fun m => ideleMap (gal (F.StageField m) (σ m)) (x m)) = S.levelConjugationHom S g (fun a => (h a).2) (S.localArtinSymbol x)
  prime : ∀ w : Place p, ∀ᶠ m in NatHyperfilter, below (gal (F.StageField m) (σ m)) ((F.prime (g • w)).st m) = (F.prime w).st m

variable {h} in
theorem Stages.recCl {σ : ∀ m, G m} (k : Stages S h σ) (x : F.IdeleSequence) :
    (S.recCl fun m => ideleMap (gal (F.StageField m) (σ m)) (x m)) = Cl.conj g (fun a => (h a).2) (fun w => (hS w).1) (S.recCl x) := by
  let c : S.LevelClassGroup →ₜ* S.LevelClassGroup := Cl.conj g (fun a => (h a).2) fun w => (hS w).1
  let f : F.IdeleSequence →* F.IdeleSequence := .piMap fun m => ideleMap (gal (F.StageField m) (σ m))
  have r := GlobalReciprocity.isRecCl S
  refine DFunLike.congr_fun (GlobalReciprocity.hom_ext S (r := S.recCl.comp f) (r' := c.toMonoidHom.comp S.recCl) (fun u => ?_) (fun x u => ?_) fun w n => ?_) x <;>
    simp only [MonoidHom.comp_apply, show ⇑f = fun x m => ideleMap (gal (F.StageField m) (σ m)) (x m) from rfl]
  · simp only [FieldEmbedding.ideleMap_princ, r.princ, map_one]
  · rw [r.unram x u, r.unram (fun m => ideleMap _ (x m)) (u.mono fun m a v n => (val_gal (σ m) v _).trans (a _ (mt ((k.keeps m).mem_S v).1 n))), k.recH]
    exact S.art_conjH_eq_conj_art S _ hS _
  obtain ⟨φ, fr⟩ := Place.exists_isFrob F.K w
  have n' := mt (hS w).1 n
  rw [r.frob w n ⟨φ, fr.1⟩ fr]
  refine .trans ?_ (r.frob _ n' ⟨_, (h φ).2 fr.1⟩ (fr.conj h))
  rw [GlobalReciprocity.recCl_eq]
  refine GlobalReciprocity.rc_congr S ?_
  filter_upwards [k.prime w, S.mem_st (F.prime (g • w))] with m a b
  rw [← a]; exact unif_gal _ (by rwa [b, S.prime_mem_primes])

include hS in
theorem exists_stages (hg : g ∈ E.E) {E₀ : Type} [Field E₀] [NumberField E₀] [∀ m, Algebra E₀ (F.StageField m)] (ι : E₀ →+* Qb) (fix : ∀ g ∈ E.E, ∀ a, toAbsoluteGalois p g (ι a) = ι a)
    (hι : ∀ m a, F.toAlgebraicClosure m (algebraMap E₀ _ a) = ι a) : ∃ σ : ∀ m, F.StageField m ≃ₐ[E₀] F.StageField m, Stages S h σ := by
  obtain ⟨s, k, hk, e⟩ : ∃ s, ∃ k ∈ F.G, ofSeq p s = k * g := (F.K.exists_ofSeq g).imp fun s m => ⟨_, (h _).2 m, by group⟩
  have cj a : ofSeq p s * a * (ofSeq p s)⁻¹ = k * (g * a * g⁻¹) * k⁻¹ := by rw [e]; group
  have h' a : ofSeq p s * a * (ofSeq p s)⁻¹ ∈ F.G ↔ a ∈ F.G := by rw [cj, mul_mem_cancel_right (inv_mem hk), mul_mem_cancel_left hk, h]
  have pr (w : Place p) : F.prime (ofSeq p s • w) = F.prime (g • w) := F.prime_eq_iff.2 ⟨k, hk, by rw [e, mul_smul]⟩
  have I : Into S S s := ⟨fun a m => (h' _).1 (by simpa only [mul_assoc, mul_inv_cancel, mul_inv_cancel_left, mul_one]), fun w => by
    rw [← S.prime_mem_primes, pr, S.prime_mem_primes, hS]⟩
  have hE : ofSeq p s ∈ E.E := e ▸ E.E.toSubgroup.mul_mem (F.le hk) hg
  have ex m : ∃ σ : F.StageField m ≃ₐ[E₀] F.StageField m, Keeps (F.side m) (S.st m) σ ∧
      ((∃ σ : F.StageField m ≃ₐ[E₀] F.StageField m, Keeps (F.side m) (S.st m) σ ∧ Lifts (s m) (gal (F.StageField m) σ)) → Lifts (s m) (gal (F.StageField m) σ)) := by
    by_contra n
    exact n ⟨1, ⟨by ext; simp, by ext; simp⟩, fun ⟨σ, a, b⟩ => (n ⟨σ, a, fun _ => b⟩).elim⟩
  choose σ ke li using ex
  replace li : ∀ᶠ m in NatHyperfilter, Lifts (s m) (gal (F.StageField m) (σ m)) := by
    filter_upwards [I.lifts, (isSt_lev S).below (isSt_lev S) I.lev, (isSt_side F).below (s := s) (isSt_side F) fun _ => (E.isPrimeSet_P le_rfl).stable.smul_mem_iff hE,
      eventually_all.2 fun j => (ofSeq_fix s _).1 (fix _ hE (Module.finBasis ℚ E₀ j))] with m ⟨i, l⟩ a b c
    obtain ⟨τ, rfl⟩ := StageFunctoriality.exists_aut i
    refine li m ⟨.ofRingEquiv (f := τ) fun x => (F.toAlgebraicClosure m).injective ((l _).trans ?_), ⟨b _ l, a _ l⟩, l⟩
    rw [hι]
    exact LinearMap.congr_fun ((Module.finBasis ℚ E₀).ext (f₁ := ((s m : Qb →+* Qb).comp ι).toAddMonoidHom.toRatLinearMap) (f₂ := ι.toAddMonoidHom.toRatLinearMap) c) x
  refine ⟨σ, ke, fun x => ?_, fun w => ?_⟩
  · rw [← conj_localArtinSymbol_of_carries S S (fun a => (h' a).2) I.lev (f := fun m => ideleMap (gal (F.StageField m) (σ m))) (li.mono fun m l => l.up ▸ l.carries)]
    exact S.eq_of_loc _ _ (fun w hw a ha => by rw [S.levelConjugationHom_loc S _ hw ha.2, S.levelConjugationHom_loc S _ hw ha.2, cj, e, mul_smul, S.loc_smul hk]) _
  obtain ⟨a, ha, q⟩ := F.prime_eq_iff.1 (prime_seq (F.prime w))
  filter_upwards [li, (Fld.prime_ofSeq (F.prime (g • w)) fun m => s m • (F.prime w).seq m).1 (by
    rw [← Place.ofSeq_smul, pr, ← q]; exact F.prime_eq_iff.2 ⟨_, (h a).2 ha, by simp only [mul_smul, inv_smul_smul]⟩)] with m l u
  rw [← u]; exact l.below _

end ArtinAllFields.Cx.StageConjugation
