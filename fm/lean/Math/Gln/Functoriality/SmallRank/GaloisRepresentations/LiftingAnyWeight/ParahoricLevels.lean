import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.WeightArithmetic
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SupportTransport
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.Assembly

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes)

noncomputable section
namespace AutomorphyLifting.X
namespace HarrisStepWeightArithmetic
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem

lemma rel_eq {A H J : Subgroup G} (le : H ≤ J) (d : ∀ g ∈ J, ∃ h ∈ H, h⁻¹ * g ∈ A) :
    A.relIndex J = A.relIndex H := by
  let f : (H ⧸ A.subgroupOf H) → (J ⧸ A.subgroupOf J) :=
    Quotient.map' (Subgroup.inclusion le) (by
      intro x y hxy
      rw [QuotientGroup.leftRel_apply] at *
      simpa [Subgroup.mem_subgroupOf] using hxy)
  have bij : Function.Bijective f := by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on with | _ x => ?_
      induction y using QuotientGroup.induction_on with | _ y => ?_
      intro e
      have e' : ((Subgroup.inclusion le x : J) : J ⧸ A.subgroupOf J) = (Subgroup.inclusion le y : J) := e
      rw [QuotientGroup.eq] at e' ⊢
      simpa [Subgroup.mem_subgroupOf] using e'
    · intro y
      induction y using QuotientGroup.induction_on with | _ y => ?_
      obtain ⟨h, hh, hA⟩ := d y y.2
      refine ⟨((⟨h, hh⟩ : H) : H ⧸ A.subgroupOf H), ?_⟩
      change ((Subgroup.inclusion le ⟨h, hh⟩ : J) : J ⧸ A.subgroupOf J) = y
      rw [QuotientGroup.eq]
      simpa [Subgroup.mem_subgroupOf] using hA
  rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index, Subgroup.index]
  exact (Nat.card_congr (Equiv.ofBijective f bij)).symm

lemma sz_card {n : ℕ} (β : SymplecticTransfer.Blocks n) (i : Fin β.r) : AutomorphicTensorProduct.sz β i = Fintype.card (β.B i) := by
  rw [Fintype.card_subtype]
  simp only [AutomorphicTensorProduct.sz, Fin.val_inj]

lemma blocks_ex {n s : ℕ} (d : Fin s → ℕ) (pos : ∀ j, 0 < d j) (sum : ∑ j, d j = n) :
    ∃ β : SymplecticTransfer.Blocks n, ∃ hr : β.r = s, ∀ j : Fin s, AutomorphicTensorProduct.sz β j = d j := by
  obtain ⟨⟨r, blk, mo, su⟩, a, e, c, m⟩ := AutomorphicComparison.exists_blocks (n := n) (Finset.univ.val : Multiset (Fin s)) d
    (fun i => -(i : ℝ)) (fun i _ => pos i) sum
  simp only at a e c m
  rw [AutomorphicComparison.sum_sing] at e
  have nd : (Finset.univ.val.map a).Nodup := e ▸ Finset.univ.nodup
  have inj : Function.Injective a := fun x y h =>
    Multiset.inj_on_of_nodup_map nd x (Finset.mem_univ x) y (Finset.mem_univ y) h
  have sj : Function.Surjective a := fun y => by
    have : y ∈ Finset.univ.val.map a := e ▸ Finset.mem_univ y
    obtain ⟨x, -, h⟩ := Multiset.mem_map.1 this
    exact ⟨x, h⟩
  have hr : r = s := by simpa using Fintype.card_congr (Equiv.ofBijective a ⟨inj, sj⟩)
  subst hr
  have sm : StrictMono a := by
    refine Monotone.strictMono_of_injective (fun x y h => ?_) inj
    have := m h
    simp only [neg_le_neg_iff] at this
    exact_mod_cast this
  have ai : a = id := (StrictMono.range_inj sm strictMono_id).1 (by simp [sj.range_eq])
  refine ⟨⟨r, blk, mo, su⟩, rfl, fun j => ?_⟩
  rw [sz_card ⟨r, blk, mo, su⟩ j, c j, ai]
  rfl

lemma parahoricFixed_perm (hG : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] {n : ℕ} (hn : 0 < n) {π : Cusp K (Fin n)} {P : Ideal Zb}
    {s s' : ℕ} {b : Fin s → ℕ} (e : Fin s' ≃ Fin s) (h : HasParahoricFixedVector π P b) : HasParahoricFixedVector π P fun j => b (e j) := by
  obtain ⟨hP, ⟨r, blk, mo, su⟩, hr, hsz, f⟩ := h
  simp only at hr
  subst hr
  set β : SymplecticTransfer.Blocks n := ⟨r, blk, mo, su⟩ with hβ
  have sc : ∀ i : Fin r, b i = Fintype.card (β.B i) := fun i => (hsz i).symm.trans (sz_card β i)
  obtain ⟨β', hr', hs'⟩ := blocks_ex (n := n) (fun j => b (e j))
    (fun j => by
      rw [sc]
      obtain ⟨x, hx⟩ := su (e j)
      exact Fintype.card_pos_iff.2 ⟨⟨x, hx⟩⟩)
    (by
      rw [Equiv.sum_comp e b, Finset.sum_congr rfl fun i _ => sc i]
      exact AutomorphicComparison.sum_card β)
  obtain ⟨gv, wv, -⟩ := hG K n π (pt K P hP).v hn
  obtain ⟨q, l, sg⟩ := AutomorphicTensorProduct.exists_segments_of_generic hn gv wv
  have fI : Fixes _ (AutomorphicRepresentationsGL.Iw (pt K P hP).v n) := kb.fixes_mono (kb.iwahori_le_parahoric₃ _ β) f
  obtain ⟨M, hM1, hM2⟩ := (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n q _ l β hn gv sg fI).1 f
  let p : Fin β'.r ≃ Fin r := (finCongr hr').trans e
  refine ⟨hP, β', hr', fun j => ?_, (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n q _ l β' hn gv sg fI).2
    ⟨fun j => (M j).map p.symm.toEmbedding, fun j => (Finset.card_map _).trans (hM1 j), fun i => ?_⟩⟩
  · exact hs' j
  · have e1 : AutomorphicTensorProduct.sz β' i = AutomorphicTensorProduct.sz β (p i) := by
      have := hs' (finCongr hr' i)
      rw [show ((finCongr hr' i : Fin s') : ℕ) = i from rfl] at this
      rw [this]
      exact (hsz _).symm
    rw [e1, ← hM2 (p i)]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv, Equiv.symm_symm]

end HarrisStepWeightArithmetic
end AutomorphyLifting.X
