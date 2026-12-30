import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.PolydiscFlat
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.NumberedRoots.Numbering
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.NumberedSplittingAlgebra
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function Fr NumberedRoots
open Pat (OO ultraLimitHom StageIndex₂)
open Sh (Tame Datum)
variable {p n N : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {W A B σ ι : Type} [CommRing W] [CommRing A] [CommRing B]
  [IsScal p W] {𝔣 : RankInduction₂.Frame W n S} (ν : NumberedSplittingAlgebra 𝔣)

variable (S) in
def torusElementOf : TCo F n → Fin (n + 1) × S.H
  | .par .w => (0, 1) | .par (.δ v g i) => (i, S.loc v.1.place g.1) | .a v i => (i, S.loc v.1.place (frob v.1)) | .η v i => (i, S.loc v.1.place (tau v.1))

theorem var_cases {k} (h : k ≠ 𝔣.w) : (∃ v g i, 𝔣.var k = .par (.δ v g i)) ∨ (∃ x, ka 𝔣 x = k) ∨ ∃ x, ke 𝔣 x = k := by
  rcases e : 𝔣.var k with (_ | _) | ⟨v, i⟩ | ⟨v, i⟩
  · exact (h (var_inj 𝔣 (e.trans 𝔣.var_w.symm))).elim
  · exact .inl ⟨_, _, _, rfl⟩
  · refine .inr (.inr ⟨(⟨⟨v, by_contra fun m => ?_⟩, v.2⟩, i), var_inj 𝔣 (by rw [var_etaIndex, e])⟩)
    have : (.X k : 𝔣.Λ) = 0 := inc_rel 𝔣 (by
      simp only [inc_X, e, map_zero, sub_zero, rel₀, Ser.cut, Ideal.mem_iInf]
      intro B _ _ _ f _ h; exact congrFun (h.2 v m) i)
    simpa using congr(MvPowerSeries.coeff (.single k 1) $this)
  · exact .inr (.inl ((mem_range_ka_or_var_ne 𝔣 k).resolve_right fun o => o _ _ e))

variable (𝔣) in
theorem gens (dp : S.IsDeep) (i) (K : Subgroup S.H) (c : IsClosed (K : Set S.H)) (t : ∀ a, IsOfFinOrder a → a ∈ K)
    (h : ∀ k a, k ≠ 𝔣.w → torusElementOf S (𝔣.var k) = (i, a) → a ∈ K) : ∀ a, a ∈ K := by
  replace h {k c a} (e : 𝔣.var k = c) (ne : c ≠ .par .w) (q : torusElementOf S c = (i, a)) := h k a (fun w => ne (by rw [← e, w, 𝔣.var_w])) (e ▸ q)
  refine mem_of_gens dp K c (wild_gens 𝔣 i K c t fun _ _ _ e => h e nofun rfl) fun v s => ?_
  cases s; exacts [h (var_aIndex 𝔣 (v, i)) nofun rfl, h (var_etaIndex 𝔣 (v, i)) nofun rfl]

theorem coords : ∃ s : MvPowerSeries (Fin 𝔣.r) (OO W) →+* OO ν.Λ, IsLocalHom s ∧ (∀ b, ∃ a, b - s a ∈ maximalIdeal _) ∧
    (∀ c, s (.C (ultraLimitHom W c)) = ν.oo (ultraLimitHom _ fun i => .C (c i))) ∧ s (.X 𝔣.w) = ν.oo (Fr.const _ (.X 𝔣.w)) ∧
    (∀ k ≠ 𝔣.w, 1 + s (.X k) = Fr.const _ (ν.y.δ (torusElementOf S (𝔣.var k)).1 (torusElementOf S (𝔣.var k)).2).1) ∧
    ∀ {B : Type} [CommRing B] {u : OO ν.Λ →+* B}, PEtale p u → IsUnit (u (Fr.const _ ν.y.disc)) → PEtale p (u.comp s) := by
  obtain ⟨e₀, e, c₀, x₀, φ, h⟩ := ν.exists_discs
  have := local_equiv e
  have m (k) : e (.X k) ∈ maximalIdeal _ := map_nonunit e.toRingHom _ (X_mem k)
  have no {k} (o : ∀ v i, 𝔣.var k ≠ .η v i) : ¬ ∃ x, ke 𝔣 x = k := by rintro ⟨x, rfl⟩; exact o _ _ (var_etaIndex ..)
  obtain ⟨s, l, c, x, -⟩ := ps_ex (e.toRingHom.comp MvPowerSeries.C) (NumberedRoots.tr (ke 𝔣) (ka 𝔣) fun k => e (.X k)) fun k => by
    simp only [NumberedRoots.tr, extend, Matrix.mulVec, dotProduct]; split_ifs; exacts [Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_left _ _ (m _), m k]
  have off (k) (o : ∀ v i, 𝔣.var k ≠ .η v i) : s (.X k) = e (.X k) := (x k).trans (extend_apply' _ _ _ (no o))
  have old (k) (o) : e (.X k) = ν.oo (Fr.const _ (.X k)) := (h.off k o).trans (congrArg ν.oo (x₀ k))
  refine ⟨s, l, e.surjective.forall.2 fun f => (ps_dec f).elim fun a k => ⟨.C a, ?_⟩, fun w => (c _).trans ((h.c _).trans (congrArg ν.oo (c₀ w))),
    by rw [off, old] <;> simp [𝔣.var_w], fun k ne => ?_, fun {B} _ u et un => ?_⟩
  · rw [c]; simpa only [map_sub] using! map_nonunit e.toRingHom _ (k _ X_mem)
  · obtain ⟨v, g, i, q⟩ | ⟨⟨v, i⟩, rfl⟩ | ⟨⟨v, i⟩, rfl⟩ := var_cases ne
    · rw [off k (by simp [q]), old k (by simp [q]), q, torusElementOf, ν.δ_wild (wildProjection_loc v _), var_δ 𝔣 q, oo_const_eq_const_algebraMap]; simp
    · rw [off _ (by simp), φ, var_aIndex]; rfl
    · rw [var_etaIndex]
      refine .trans ?_ (congrArg (Fr.const _) (ν.nb.τ v i)).symm
      rw [map_add, map_poly, x, NumberedRoots.tr, (ke_injective 𝔣).extend_apply]
      simp [Matrix.mulVec, dotProduct, ← φ, η_eq, y_η, fun j => old (ke 𝔣 (v, j)) (by simp), oo_const_eq_const_algebraMap, mul_comm]
  have := isFFinite (OO W)
  have i := PEtale.mvPowerSeries p (OO W) (Fin 𝔣.r)
  refine .of_comp (etale_tr (ke_injective 𝔣) (m := ka 𝔣) (fun _ => no (by simp)) ((et.comp (.of_bijective (f := e.toRingHom) e.bijective)).comp i)
    (by simp [c]) (by simp [x, NumberedRoots.map_tr]) fun v i j ne => isUnit_of_dvd_unit ?_ un) i
  have : (ν.y.δ i v.φ).1 - ν.y.δ j v.φ ∣ ν.y.disc := by
    refine .trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
    exact Finset.dvd_prod_of_mem (fun i : _ × _ => (ν.y.δ i.1 v.φ).1 - ν.y.δ i.2 v.φ) (a := (i, j)) (by simpa)
  simpa [← φ] using map_dvd (u.comp (Fr.const _)) this

theorem regular : IsRegularLocalRing (OO ν.Λ) ∧ FFinite p (OO ν.Λ) := by
  obtain ⟨-, e, -⟩ := ν.exists_discs
  have := isFFinite (OO W)
  exact ⟨.of_ringEquiv e, .of_surjective e.toRingHom e.surjective⟩

open Iwasawa in
theorem flat (dp : S.IsDeep) {O : Type} [CommRing O] [IsCoef p O] (δ : ArtinAllFields.Pt O (S.Tor (n + 1)) (OO ν.Λ)) (hδ : ∀ i a, δ (of O (S.emb i a)) = Fr.const _ (ν.y.δ i a).1) :
    ∃ tf : tors O _ ≤ RingHom.ker δ, ∀ {B : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [FFinite p B] {u : OO ν.Λ →+* B}, PEtale p u → (p : B) ∈ maximalIdeal B →
      IsUnit (u (Fr.const _ ν.y.disc)) → (u.comp (Ideal.Quotient.lift _ δ tf)).Flat := by
  obtain ⟨s, l, res, -, -, x, et⟩ := ν.coords
  have hp := p_of (MvPowerSeries.C (σ := Fin 𝔣.r) (R := OO W))
  have hq := p_of (s.comp MvPowerSeries.C)
  have small {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] {a} (m : a - 1 ∈ maximalIdeal A) : f a - 1 ∈ maximalIdeal B := by
    simpa only [map_sub, map_one] using map_nonunit f _ m
  choose χ sm w g using fun i => exists_chr dp hp ((𝔣.y.map (MvPowerSeries.map (Fr.const W))).δ i) (fun a => small (MvPowerSeries.map (Fr.const W)) (𝔣.small.δ i a))
    (fun v b => .X (bif b then ke 𝔣 (v, i) else ka 𝔣 (v, i))) fun _ _ => X_mem _
  have t (i a) (o : IsOfFinOrder a) : χ i a = 1 := by simpa [torsion_wildProjection_of_isOfFinOrder dp o, Datum.map, 𝔣.tors i a o] using w i a
  have X (k) (ne : k ≠ 𝔣.w) : (χ (torusElementOf S (𝔣.var k)).1 (torusElementOf S (𝔣.var k)).2).1 = 1 + .X k := by
    obtain ⟨v, a, i, q⟩ | ⟨⟨v, i⟩, rfl⟩ | ⟨⟨v, i⟩, rfl⟩ := var_cases ne
    · simpa [q, torusElementOf, wildProjection_loc, Datum.map, var_δ 𝔣 q] using congrArg Units.val (w i (S.loc v.1.place a.1))
    · rw [var_aIndex]; exact g i v false
    · rw [var_etaIndex]; exact g i v true
  have same (i a) : s (χ i a) = Fr.const _ (ν.y.δ i a).1 := congrArg Units.val <| gens 𝔣 dp i (((Units.map s.toMonoidHom).comp (χ i)).eqLocus ((ν.y.map (Fr.const _)).δ i))
    (closed_eq hq (fun a => small s (sm i a)) fun a => small (Fr.const _) (ν.small.δ i a)) (fun a o => show _ = _ by simp [t i a o, Datum.map, ν.δ_tors dp i o])
    (fun k a ne e => Units.ext (by have := x k ne; rwa [← s.map_one, ← map_add, ← X k ne, e] at this)) a
  let ψ : S.Tor (n + 1) →* MvPowerSeries (Fin 𝔣.r) (OO W) := ⟨⟨fun a => ∏ i, (χ i (a i)).1, by simp⟩, by simp [Finset.prod_mul_distrib]⟩
  have ψe (i a) : ψ (S.emb i a) = χ i a := by
    change ∏ j, (χ j (Pi.mulSingle (M := fun _ => S.H) i a j)).1 = _
    rw [Fintype.prod_eq_single i fun j ne => by simp [ne], Pi.mulSingle_eq_same]
  obtain ⟨δ₀, e, rfl⟩ := pt_factor s hq res δ ψ (MonoidHom.pi_ext fun i a => (hδ i a).trans ((congrArg s (ψe i a)).trans (same i a)).symm)
  have tf : tors O _ ≤ RingHom.ker δ₀ := augIdeal_le.2 fun a o => by
    rw [RingHom.sub_mem_ker_iff, e, map_one]
    exact Finset.prod_eq_one (s := .univ) (f := fun i => (χ i (a i)).1) fun i _ => congrArg Units.val (t i _ (IsOfFinOrder.apply o i))
  have := isFFinite (OO W)
  refine ⟨fun a m => (congrArg s (tf m)).trans s.map_zero, fun h m un => ?_⟩
  convert! (flat_std δ₀ tf 𝔣.w (fun k => S.emb (torusElementOf S (𝔣.var k)).1 (torusElementOf S (𝔣.var k)).2) (fun k ne => by rw [e, ψe, X k ne]) fun K c t h a => ?_).comp
    ((et h un).flat (maximalIdeal_le_jacobson _ m)) using 1
  · exact Ideal.Quotient.ringHom_ext rfl
  exact Subgroup.pi_mem_of_mulSingle_mem _ fun i => gens 𝔣 dp i (K.comap (S.emb i).toMonoidHom) (c.preimage (S.emb i).continuous)
    (fun a o => t _ ((S.emb i).toMonoidHom.isOfFinOrder o)) (fun k a ne e => by simpa only [e] using! h k ne) _

end ArtinAllFields.EF.RankInduction₂.Purity₃.NumberedSplittingAlgebra
