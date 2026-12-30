import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Positions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.GenericTwist.CharacterLists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.PlacesOfLimitFields
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
open Blk (Weil weil gal recip H Conj ofChar)
variable {p N : ℕ} [Fact p.Prime] {B : Base p} {K L L₁ : LimitField p} {C I : Type} [NormedField C] [Fintype I] {a : 𝔾 p}

set_option maxHeartbeats 60000
namespace Tr

theorem locDeg_conj {L L₁ : Subgroup (𝔾 p)} (h : ∀ g, a * g * a⁻¹ ∈ L ↔ g ∈ L₁) (w : Place p) : (a • w).locDeg L = w.locDeg L₁ := by
  have e : L.comap (MulAut.conj a).toMonoidHom = L₁ := Subgroup.ext h
  rw [Place.locDeg, Place.locDeg, ← e, Subgroup.relIndex_comap]
  congr 1; ext g
  rw [Subgroup.mem_map_equiv, Place.mem_D_smul]; rfl

variable (L L₁ a) in
structure Extends (χ : I → 𝔾 p → Cˣ) (χ₁ : 𝔾 p → Cˣ) : Prop where
  mem : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup
  res : ∀ k, ∀ g ∈ L₁.toSubgroup, χ k (a * g * a⁻¹) = χ₁ g
  all : ∀ w : Place p, ∃ (Q : Type) (_ : Fintype Q) (o : Q → I), (∀ q r, SameAt L.toSubgroup (a • w) (χ (o q)) (χ (o r)) → q = r) ∧
    Fintype.card Q * (a • w).locDeg L = w.locDeg L₁

theorem extends_conj {χ χ₁ : 𝔾 p → Cˣ} (h : ∀ g, a * g * a⁻¹ ∈ L.toSubgroup ↔ g ∈ L₁.toSubgroup) (e : ∀ g ∈ L₁.toSubgroup, χ (a * g * a⁻¹) = χ₁ g) :
    Extends L L₁ a (fun _ : Unit => χ) χ₁ :=
  ⟨fun g => (h g).2, fun _ => e, fun w => ⟨Unit, inferInstance, id, fun _ _ _ => rfl, (one_mul _).trans (locDeg_conj h w)⟩⟩

theorem extends_lists {η : I → 𝔾 p → Cˣ} (l : Lists L₁.toSubgroup L η) (χ : 𝔾 p → Cˣ) : Extends L L₁ 1 (fun k => χ * η k) χ := by
  refine ⟨fun g m => by simpa using l.le m, fun k g m => by simp [(l.char k).triv g m], fun w => ?_⟩
  obtain ⟨Q, _, _, _, o, _, _, h, -⟩ := Gen.split l (M := L₁.toSubgroup ⊔ L.toSubgroup ⊓ w.D) le_sup_left (sup_le l.le inf_le_left)
  have inj (q r) (e : ∀ g ∈ L.toSubgroup ⊓ w.D, η (o q) g = η (o r) g) : q = r := h.inj q r fun g m => by
    have : L₁.toSubgroup ⊔ L.toSubgroup ⊓ w.D ≤ ((Gen.hom (l.char (o q)).1).eqLocus (Gen.hom (l.char (o r)).1)).map (Subgroup.subtype _) :=
      sup_le (fun g m => ⟨⟨g, l.le m⟩, ((l.char _).2 g m).trans ((l.char _).2 g m).symm, rfl⟩) fun g m => ⟨⟨g, m.1⟩, e g m, rfl⟩
    obtain ⟨g, k, rfl⟩ := this m
    exact k
  have e : Fintype.card Q = L₁.toSubgroup.relIndex (L.toSubgroup ⊓ w.D) :=
    (Nat.card_eq_fintype_card.symm.trans_le (Gen.card_le (fun q => Gen.charOf_mono (l.char (o q)) le_rfl inf_le_left) inj).2).antisymm
      (h.card ▸ Subgroup.relIndex_le_of_le_right le_sup_right (Gen.rel_ne _ _))
  rw [one_smul]
  exact ⟨Q, ‹_›, o, fun q r s => inj q r fun g m => mul_left_cancel (s g m.1 (Place.mem_D.1 m.2)),
    by rw [e, Place.locDeg, Subgroup.relIndex_inf_mul_relIndex, inf_eq_left.2 l.le]; rfl⟩

theorem link_place {v : B.PrimesAboveP L} {w : B.PrimesAboveP L₁} {s} (h : Multivectors.Link a v w s) : a • B.place w.emb ∈ orb L.toSubgroup (B.place v.emb) := by
  obtain ⟨l, m, e⟩ := h
  exact ⟨l⁻¹, inv_mem m, by rw [e, B.place_mul, B.place_mul, smul_inv_smul, B.place_eq_iff.2 ⟨_, rfl⟩]⟩

theorem exists_row [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] (h₀ : a ∈ B.E₀) (b : Multivectors.Slot N fun w : B.PrimesAboveP L₁ => w.K) :
    ∃ (v : B.PrimesAboveP L) (j s : _), Multivectors.Link a v b.1 s ∧ rep _ b.2.2 * s = rep v.K j ∧ a • row b ∈ orb L.toSubgroup (row ⟨v, b.2.1, j⟩) := by
  have m (r : Row p N) (h : r.g ∈ B.E₀) : (a • r).g ∈ B.E₀ := mul_mem h (inv_mem h₀)
  obtain ⟨⟨v, i, j⟩, l, hl, r⟩ := (mem_E₀_iff (B := B) L (a • row b)).1 (m _ ((mem_E₀_iff L₁ (row b)).2 ⟨b, 1, one_mem _, one_smul _ _⟩))
  have z := r
  rw [row, row, Row.smul_def, Row.smul_def, Row.mk.injEq] at z
  dsimp only at z
  obtain ⟨z, rfl⟩ := z
  obtain ⟨s, hs⟩ := mul_left_surjective (rep _ b.2.2) (rep v.K j)
  refine ⟨v, j, s, ⟨_, inv_mem hl, ?_⟩, hs, l, hl, r⟩
  rw [eq_mul_inv_iff_mul_eq] at z
  simpa [← hs, mul_assoc] using z.symm

end Tr

variable {c : Cocycle N B K C}

theorem Cocycle.IsBlk.link {χ χ₁ : 𝔾 p → Cˣ} {δ : BlockCharacters N B L C} {δ₁ : BlockCharacters N B L₁ C} (h : c.IsBlk χ δ) (h₁ : c.IsBlk χ₁ δ₁) (ha : a ∈ K)
    (mem : ∀ g ∈ L₁.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup) (res : ∀ g ∈ L₁.toSubgroup, χ (a * g * a⁻¹) = χ₁ g) {v w s} (k : Multivectors.Link a v w s) (i) :
    Conj s (ofChar (δ v i)) (ofChar (δ₁ w i)) := by
  obtain ⟨l, hl, e⟩ := k
  have d (t : Weil p) : B.dec v.emb (gal (s⁻¹ * t * s)) = l * (a * B.dec w.emb (gal t) * a⁻¹) * l⁻¹ := by
    simp [B.dec_apply, e, mul_assoc]
  have m (t : weil w.K) : B.dec w.emb (gal t.1) ∈ L₁.toSubgroup := (B.fixingSubgroup_fld L₁ _).le t.2
  have m' (t : weil w.K) : B.dec v.emb (gal (s⁻¹ * t * s)) ∈ L.toSubgroup := d t ▸ mul_mem (mul_mem hl (mem _ (m t))) (inv_mem hl)
  refine ⟨fun t => (B.fixingSubgroup_fld L _).ge (m' t), fun t => Matrix.ext fun _ _ => congrArg Units.val ?_⟩
  refine (h.eq v i _).trans (.trans (congrArg₂ _ ?_ ?_) (h₁.eq w i t).symm)
  · have k := c.inv s v.emb i _ (h.le (m' t))
    change c.c (s⁻¹ * t * s) _ _ = _
    generalize t.1 = u at k ⊢
    rw [B.dec_apply, mul_assoc v.emb⁻¹, mul_inv_cancel_left] at k
    have z := c.mul s (s⁻¹ * u * s) v.emb i
    rw [k, show s * (s⁻¹ * u * s) = u * s by group, c.mul u, mul_comm] at z
    rw [e, c.inv _ _ _ _ ha, c.inv _ _ _ _ (h.le hl), mul_left_cancel z]
  · exact (congrArg χ (d t)).trans ((h.isChar.conj hl (mem _ (m t))).trans (res _ (m t)))

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

theorem Tr.sameAt {χ χ' : 𝔾 p → Cˣ} {δ δ' : BlockCharacters N B L C} (h : c.IsBlk χ δ) (h' : c.IsBlk χ' δ') {v i} (e : δ v i = δ' v i) :
    SameAt L.toSubgroup (B.place v.emb) χ χ' := fun l m s => by
  obtain ⟨u, rfl⟩ := B.mem_D.1 (Place.mem_D.2 s)
  exact congrFun ((Blk.denseRange_weilToGalois (K := v.K)).equalizer (h.fits v i).cont.restrict (h'.fits v i).cont.restrict
    (funext fun t => mul_left_cancel ((h.eq v i t).symm.trans (e ▸ h'.eq v i t)))) ⟨u, (B.fixingSubgroup_fld L _).ge m⟩

namespace Space
variable (E : Space c)

theorem pos_mk (δ : BlockCharacters N B L C) (x v i j) : E.pos δ x ⟨v, i, j⟩ = E.proj v.emb i (δ v i) (E.σ (gal (rep v.K j))⁻¹ (x (row ⟨v, i, j⟩))) := E.pos_apply ..

theorem proj_inc_of_ne {g i F δ δ' χ χ'} (f : c.Fits g i (F := F) δ χ) (f' : c.Fits g i δ' χ') (ne : δ ≠ δ') (x) : E.proj g i δ (E.inc g i δ' x) = 0 := by
  have := f.fin
  refine by_contra fun n => ne (ContinuousMonoidHom.ext (Blk.recip_surjective.forall.2 fun t => ?_))
  have a := E.proj_σ f (gal t.1) t.2 (E.inc g i δ' x)
  have b := congrArg (E.proj g i δ) (E.inc_mem f' x (gal t.1) t.2)
  rw [map_smul] at b
  rw [f.eq, f'.eq, Units.ext (smul_left_injective C (right_ne_zero_of_smul (a.trans_ne n)) (a.trans b.symm))]

theorem proj_eq_sum {g g' i F F' δ' χ' s} {δ : I → _} {χ : I → _} (f : ∀ k, c.Fits g i (F := F) (δ k) (χ k)) (f' : c.Fits g' i (F := F') δ' χ')
    (h : ∀ k, Conj s (ofChar (δ k)) (ofChar δ')) (m : g'⁻¹ * (B.dec₀ (gal s) * g) ∈ K) (inj : δ.Injective)
    (card : Fintype.card I * Module.finrank ℚ_[p] F = Module.finrank ℚ_[p] F') [FiniteDimensional ℚ_[p] F] (u) :
    E.proj g' i δ' (E.σ (gal s) u) = (c.c s g i : C) • ∑ k, (h k).pull (E.proj g i (δ k) u) := by
  have := f'.fin
  obtain ⟨y, e⟩ := (Blk.sum_pull_bijective h (fun k l n => (DFunLike.ne_iff.1 (inj.ne n)).imp fun _ n =>
    (sub_ne_zero.2 (Units.val_injective.ne n)).isUnit) card).2 ((c.c s g i : C)⁻¹ • E.proj g' i δ' (E.σ (gal s) u))
  rw [eq_inv_smul_iff₀ (Units.ne_zero _)] at e
  suffices ∀ k, E.proj g i (δ k) u = y k by simp only [this]; exact e.symm
  intro k
  have := E.proj_eq_zero (f k) f' (h k) m (u - ∑ k, E.inc g i _ (y k)) (by
    simp only [map_sub, map_sum, ← e, fun k => E.inc_pull (f k) f' (h k) m, map_smul, E.proj_inc f', Finset.smul_sum, sub_self])
  rwa [map_sub, map_sum, sub_eq_zero, Fintype.sum_eq_single k fun l n => E.proj_inc_of_ne (f k) (f l) (inj.ne n.symm) _, E.proj_inc (f k)] at this

variable {χ : I → 𝔾 p → Cˣ} {χ₁ : 𝔾 p → Cˣ} {δ : I → BlockCharacters N B L C} {δ₁ : BlockCharacters N B L₁ C} (h : ∀ k, c.IsBlk (χ k) (δ k)) (h₁ : c.IsBlk χ₁ δ₁)
  (ha : a ∈ K) (e : Tr.Extends L L₁ a χ χ₁)
include h h₁ ha e

theorem exists_allPos (inj : ∀ w, (δ₁ w).Injective) (x) : ∃ y : Multivectors.AllPos C fun v : B.PrimesAboveP L => v.K, ∀ k, y.at (δ k) = E.pos (δ k) x := by
  classical
  refine ⟨fun v d j => ∑ i with ∃ k, δ k v i = d, E.proj v.emb i d (E.σ (gal (rep _ j))⁻¹ (x (row ⟨v, i, j⟩))), fun k => funext fun ⟨v, i, j⟩ => ?_⟩
  refine Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ _, k, rfl⟩) fun i' m n => (n ?_).elim
  obtain ⟨k', q : δ k' v i' = δ k v i⟩ := (Finset.mem_filter.1 m).2
  obtain ⟨w, s, l⟩ : ∃ (w : B.PrimesAboveP L₁) (s : _), Multivectors.Link a v w s := by
    refine ⟨B.pr L₁ (v.emb * a), ?_⟩
    obtain ⟨d, g, m, z⟩ := B.pr_eq_iff_exists_mul.1 (B.pr L₁ (v.emb * a)).prime_of_embedding_eq.symm
    convert Multivectors.exists_link L a (B.pr L₁ (v.emb * a))
    exact v.prime_of_embedding_eq.symm.trans (B.pr_eq_iff_exists_mul.2 ⟨d, _, e.mem g m, by rw [z]; simp only [mul_assoc]⟩)
  have b (k i) := (h k).link h₁ ha e.mem (e.res k) l i
  refine inj w (ContinuousMonoidHom.ext (Blk.recip_surjective.forall.2 fun t => Units.ext ?_))
  rw [← Blk.ofChar_apply _ t () (), ← Blk.ofChar_apply _ t () (), ← (b k i).eq, ← (b k' i').eq, Blk.ofChar_apply, Blk.ofChar_apply]
  exact congrArg Units.val (DFunLike.congr_fun q _)

theorem proj_link (le : L ≤ K) {v : B.PrimesAboveP L} {w : B.PrimesAboveP L₁} {s} (lk : Multivectors.Link a v w s) (i) :
    ∃ (Q : Type) (_ : Fintype Q) (o : Q → I) (k : ∀ q, Conj s (ofChar (δ (o q) v i)) (ofChar (δ₁ w i))),
      ∀ u, E.proj w.emb i (δ₁ w i) (E.σ (gal s) u) = (c.c s v.emb i : C) • ∑ q, (k q).pull (E.proj v.emb i _ u) := by
  obtain ⟨Q, _, o, inj, card⟩ := e.all (B.place w.emb)
  refine ⟨Q, ‹_›, o, fun q => (h _).link h₁ ha e.mem (e.res _) lk i, E.proj_eq_sum (fun q => (h (o q)).fits v i) (h₁.fits w i) _ ?_
    (fun q r k => inj q r ((Tr.sameAt (h _) (h _) k).of_mem (h _).isChar (h _).isChar (Tr.link_place lk))) ?_⟩
  · obtain ⟨l, hl, z⟩ := lk
    rw [z]; simpa [mul_assoc] using mul_mem (inv_mem ha) (inv_mem (le hl))
  · obtain ⟨g, m, k⟩ := Tr.link_place lk
    rw [B.finrank_fld, B.finrank_fld, ← card, ← k, Tr.locDeg_conj (Place.Aux.conj_iff m)]

theorem exists_isSum [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] (le : L ≤ K) (h₀ : a ∈ B.E₀) : ∃ f : _ → Multivectors.Position δ₁, Multivectors.IsSum a δ f ∧
    ∀ x (y : Multivectors.AllPos C fun v : B.PrimesAboveP L => v.K), Inv L.toSubgroup x → (∀ k, y.at (δ k) = E.pos (δ k) x) → f y = E.pos δ₁ (tr a⁻¹ x) := by
  choose v j s lk hs l hl r using Tr.exists_row (N := N) (L := L) (L₁ := L₁) h₀
  choose Q _ o k z using fun b => E.proj_link h h₁ ha e le (lk b) b.2.1
  refine ⟨fun y b => ((c.c (s b) (v b).emb b.2.1 : C) • ∑ q, fun y : Multivectors.AllPos C fun v : B.PrimesAboveP L => v.K => (k b q).pull (y (v b) _ (j b))) y,
    fun b => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => Submodule.subset_span ⟨_, _, _, _, _, _, lk b, rfl⟩), fun x y i k => funext fun b => ?_⟩
  have k (n v i j) : y v (δ n v i) j = _ := (congrFun (k n) ⟨v, i, j⟩).trans (E.pos_mk ..)
  simp only [Pi.smul_apply, Finset.sum_apply, k]
  rw [← z, pos_apply, tr, inv_inv, ← r, i _ (hl b), ← Module.End.mul_apply, ← map_mul, ← hs, map_mul gal, mul_inv_rev, mul_inv_cancel_left]

end Space
end ArtinSoluble.L.Purity₂.Mod
