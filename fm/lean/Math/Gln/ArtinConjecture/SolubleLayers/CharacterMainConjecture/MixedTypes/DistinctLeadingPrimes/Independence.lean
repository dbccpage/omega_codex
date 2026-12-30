import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Places
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WeightZeroHomomorphisms
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.WeightsSpan
noncomputable section
namespace ArtinSoluble.C.Mix.DistinctLeadingPrimes
open Iwasawa System Expansion Lines MatRep
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T U : Set (Place p)} {w z : Place p}
  {W ι : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {χ : K.toSubgroup →* (𝕌 p)ˣ}
open ArtinSoluble.C.Lev (decHom decHom_apply decHom_cont)

variable (W) in
theorem exists_cores {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (χ : G →* (𝕌 p)ˣ)
    (lc : IsLocallyConstant χ) : ∃ (A : Type) (_ : Fintype A) (r : A → G) (o : A), (∀ a, χ (r a) = 1 ↔ a = o) ∧
      ∀ l : G → ℤ_[p], ContinuousOn l χ.ker → (∀ a ∈ χ.ker, ∀ b ∈ χ.ker, l (a * b) = l a + l b) → ∃ h : G → 𝕌 p, IsCont W h ∧
        (∀ a b, h (a * b) = h a + χ a * h b) ∧ ∀ g ∈ χ.ker, h g = ∑ a, χ (r a) * Z.ofZp p (l ((r a)⁻¹ * g * r a)) := by
  have : Fintype χ.range := lc.range_finite.fintype
  choose r hr using fun a : χ.range => MonoidHom.mem_range.1 a.2
  let u := fun a g => (r a)⁻¹ * g * r ((χ.rangeRestrict g)⁻¹ * a)
  have m : ∀ a g, u a g ∈ χ.ker := fun a g => by simp [u, hr]
  refine ⟨_, this, r, 1, fun a => by simp [hr], fun l cont mul => ⟨fun g => ∑ a, χ (r a) * Z.ofZp p (l (u a g)),
    .sum _ fun a _ => .mul (.const _) ?_, fun x y => ?_, fun g hg => by simp [u, show χ.rangeRestrict g = 1 from Subtype.ext hg]⟩⟩
  · have : Continuous (u a) := (continuous_const.mul continuous_id).mul
      ((IsLocallyConstant.desc χ.rangeRestrict Subtype.val lc Subtype.val_injective).comp fun b => r (b⁻¹ * a)).continuous
    exact ((IsCont.padic (PComplete.mem_maximalIdeal p W) (algebraMap _ W) (cont.comp_continuous this (m a))).map
      (Algebra.linearMap W (𝕌 p))).congr fun _ => Coef.zp _
  have e : ∀ a, l (u a (x * y)) = l (u a x) + l (u ((χ.rangeRestrict x)⁻¹ * a) y) := fun a => by
    rw [← mul _ (m ..) _ (m ..)]; simp [u, mul_assoc]
  simp only [e, map_add, mul_add, Finset.sum_add_distrib, Finset.mul_sum, add_right_inj]
  exact Fintype.sum_equiv (.mulLeft (χ.rangeRestrict x)⁻¹) _ _ fun a => by simp [hr, mul_assoc]

theorem decHom_inj (b) : Function.Injective (decHom B b) := fun _ _ e =>
  B.dec_injective 1 (by simpa only [decHom_apply, mul_left_inj, mul_right_inj] using e)

theorem exists_section (B : Z.Base p) (K : LimitField p) (b : 𝔾 p) (hw : w = b⁻¹ • B.place 1) :
    ∃ σ : ↥(w.D ⊓ K.toSubgroup) →* Γ p, Continuous σ ∧ ∀ g, decHom B b (σ g) = g := by
  have : ∀ g : ↥(w.D ⊓ K.toSubgroup), ∃ s, decHom B b s = g := by
    subst hw; exact fun g => (B.exists_dec 1 (Place.mem_D_smul.1 g.2.1)).imp fun s e => by rw [decHom_apply, e]; group
  choose σ e using this
  exact ⟨.mk' σ fun x y => decHom_inj (B := B) b (by simp only [map_mul, e]; rfl),
    ((decHom_cont (B := B) b).isClosedEmbedding (decHom_inj b)).continuous_iff.2 (continuous_subtype_val.congr fun g => (e g).symm), e⟩

theorem exists_dual (h : IsCh T χ) {c} (hc : fr.IsSen χ c) (i) :
    ∃ k ∈ (ofChar χ).localOneCocycles W (fr.place i), ∀ j, fr.base j = fr.base i → (Gal.evalChainOnCocycle (c j) k = 0 ↔ j ≠ i) := by
  classical
  obtain ⟨σ, cσ, eσ⟩ := exists_section (w := fr.place i) B K _ rfl
  let H := (χ.ker.map K.toSubgroup.subtype).comap (decHom B (fr.base i))
  have o : IsOpen (H : Set (Γ p)) := (K.isOpen.isOpenMap_subtype_val _ (h.isLocallyConstant {1})).preimage (decHom_cont _)
  let ψ := χ.comp (Subgroup.inclusion (inf_le_right (a := (fr.place i).D)))
  have mH : ∀ g, σ g ∈ H ↔ ψ g = 1 := fun g => by
    rw [Subgroup.mem_comap, eσ]; exact Subgroup.mem_map_iff_mem (x := (⟨g, g.2.2⟩ : K.toSubgroup)) K.toSubgroup.subtype_injective
  obtain ⟨l, d, hl, wt⟩ := P.exists_sum_weightHom_eq o (fun s => if (fr.s i)⁻¹ * s ∈ H then 1 else 0) fun s g hg => by
    simp only [← mul_assoc, mul_mem_cancel_right hg]
  have : CompactSpace ↥((fr.place i).D ⊓ K.toSubgroup) := isCompact_iff_compactSpace.1 ((fr.place i).isClosed_D.inter K.isClosed).isCompact
  obtain ⟨A, _, r, a₀, hr, cor⟩ := exists_cores W ψ (h.isLocallyConstant.comp_continuous (continuous_inclusion Set.inter_subset_right))
  choose k ck mk ek using fun n => cor (l n ∘ σ) ((hl n).2.comp cσ.continuousOn fun g => (mH g).2) fun a ha b hb => by
    simpa using (hl n).1 _ ((mH a).2 ha) _ ((mH b).2 hb)
  refine ⟨fun g _ => ∑ n, emb (d n) * k n g, ⟨fun a b => ?_, .pi fun _ => .sum _ fun n _ => .mul (.const _) (ck n), by simp⟩, fun j ej => ?_⟩
  · ext
    change _ = _ + (ofChar ψ a).mulVec _ _
    simp [mk, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm, Matrix.mulVec, dotProduct]
  have cj : ∀ a, ∀ s ∈ H, (σ a)⁻¹ * s * σ a ∈ H := by
    rintro a s ⟨x, (hx : χ x = 1), e⟩
    exact ⟨(⟨a, a.2.2⟩ : K.toSubgroup)⁻¹ * x * ⟨a, a.2.2⟩, by simp [hx], by simp only [map_mul, map_inv, eσ, e]; rfl⟩
  let f := fun n s => algebraMap ℚ_[p] (Qp p) (l n s)
  choose F hF using fun n a => (decHom_inj (B := B) (fr.base i)).surjective_comp_right fun s => f n ((σ a)⁻¹ * s * σ a)
  dsimp only at hF
  have val : ∀ n a, emb (P.wtHom (f n) (fr.s j * σ a)) = Gal.val (c j) (emb ∘ F n a) := fun n a => by
    have := hc.wt j (F n a)
    rw [ej, show decAt B (fr.base i) = decHom B (fr.base i) from (funext (decHom_apply _)).symm, hF, P.wtHom_conj,
      ← Subgroup.coe_comap, Subgroup.closure_eq] at this
    refine (this (P.IsHom.isHom_algebraMap_comp ⟨fun x hx y hy => ?_, continuous_subtype_val.comp_continuousOn
      ((hl n).2.comp (f := fun s => (σ a)⁻¹ * s * σ a) (by fun_prop) (cj a))⟩)).symm
    simpa [mul_assoc] using congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) ((hl n).1 _ (cj a x hx) _ (cj a y hy))
  have : Gal.evalChainOnCocycle (c j) (fun g _ => ∑ n, emb (d n) * k n g) = ∑ a, ψ (r a) * emb (∑ n, d n * P.wtHom (f n) (fr.s j * σ (r a))) := by
    simp only [map_sum, map_mul, val, Gal.evalChainOnCocycle, Gal.val_eq, Finset.mul_sum, Finset.sum_comm (t := (c j).support)]
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨hD, x, hx, rfl⟩ := hc.mem j g hg
    rw [Frame.place, ej] at hD
    obtain ⟨y, hy, e⟩ : ∃ y ∈ ψ.ker, K.toSubgroup.subtype x = y.1 := ⟨⟨x, hD, x.2⟩, hx, rfl⟩
    rw [e, inK_of_mem y.2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ek n y hy, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (emb ∘ F n (r a)) y.1 = Z.ofZp p ((l n ∘ σ) ((r a)⁻¹ * y * r a)) by
      simp only [Function.comp, map_mul, map_inv]; rw [← eσ]; exact congrArg emb (congrFun (hF n (r a)) (σ y))]
    ring
  rw [this]; simp only [f, wt]
  obtain rfl | ne := eq_or_ne j i
  · simp [mH, hr]
  refine iff_of_true (Fintype.sum_eq_zero _ fun a => ?_) ne
  rw [if_neg, map_zero, mul_zero]
  intro m
  obtain ⟨e, he⟩ := fr.bij
  have := Subgroup.map_subtype_le _ (Subgroup.mem_comap.1 m)
  rw [← mul_assoc, map_mul, eσ, K.toSubgroup.mul_mem_cancel_right (r a).2.2, decHom_apply] at this
  exact ne.symm (e.injective (Subtype.ext (by rw [he, he, ej, QuotientGroup.eq]; simpa [mul_assoc] using this)))

theorem indep (ht : t.Good) (hK : t.Over K) (h : IsCh T χ) {c} (hc : fr.IsSen χ c) (le : above p t.conn ⊆ S) : Gal.Indep W (ofChar χ) S c := by
  refine ⟨fr.place, fun i => le ?_, fun i j m => by simp only [Frame.place, fr.same i j m],
    fun i => ⟨fun g hg => ⟨(hc.mem i g hg).1, Subgroup.map_subtype_le _ (hc.mem i g hg).2⟩, (Gal.val_eq ..).trans (Finset.sum_eq_zero fun g hg => ?_)⟩,
    fun i => (exists_dual (W := W) h hc i).imp fun k a => ⟨a.1, fun j e => a.2 j (fr.same i j
      (show fr.place j ∈ (fr.place i).prime K from e ▸ Place.mem_prime_self ..))⟩⟩
  · obtain ⟨e, he⟩ := fr.bij
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K.toSubgroup (B.dec 1 (fr.s i) * fr.base i)
    have := stable_conn ht hK k k.2 _ (base_mem_above.2 (e i).2.2)
    rwa [he, hk, mul_inv_rev, mul_smul, smul_inv_smul, mul_inv_rev, mul_smul, Place.mem_D.1 (inv_mem (B.dec_mem_D 1 _))] at this
  · obtain ⟨-, x, (hx : χ x = 1), rfl⟩ := hc.mem i g hg
    simp [cobd, lin_apply, inK_of_mem x.2, hx, Matrix.mulVec, dotProduct]

end ArtinSoluble.C.Mix.DistinctLeadingPrimes
