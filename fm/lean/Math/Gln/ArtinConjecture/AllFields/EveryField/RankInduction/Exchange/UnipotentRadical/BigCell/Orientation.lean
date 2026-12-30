import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.HalvesExchangeDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.Block
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.BlockTriangular
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
open Topology Filter Function Sh _root_.ArtinAllFields.Cx Lc
open Par
open Face (levi rad)
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] (X : Side p K) [CommRing R] [Algebra ℤ_[p] R] {v : Pl K}

theorem part_one {x y : (Af K)ˣ} (e : evU v x = evU v y) : part {v} x = part {v} y := idele_ext fun w => by rcases eq_or_ne w v with rfl | n <;> simp [*]

theorem eps_eq_prod (s : Finset (Pl K)) (x) : eps p (s : Set (Pl K)) R x = ∏ v ∈ s, eps p {v} R x := by
  simp only [eps, MonoidHom.comp_apply, show part (s : Set (Pl K)) x = ∏ v ∈ s, part {v} x from idele_ext (by simp), map_prod]

theorem wt_one (δ : Fin N → (Af K)ˣ →* Rˣ) (t) : (X.wt {v} δ t)⁻¹ = ∏ i, δ i (part {v} (t i)) * eps p .univ R (part {v} (t i)) ^ if v ∈ X.P then i.1 else i.rev.1 := by
  simp only [Side.wt, MonoidHom.finsetProd_apply, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : v ∈ X.P <;> simp [eps, part_part, h]

variable {n : ℕ}
theorem val_flip (i : Fin (n + n)) : i.1 < n ∧ (finAddFlip i).1 = n + i ∨ n + (finAddFlip i).1 = i := by
  induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat]

variable {X} in
theorem rel_swap {B B' : Blk (n + n) M K} {δ δ' : _ → (Af K)ˣ →* Rˣ} (h : Halves p B B') (sw : IsSwap p B B' δ δ') {q l g r w} {m : GA K n × GA K n}
    (rel : (q, g, r) ∈ parRel X (wild p K) δ' B') (hq : ∀ v ∈ B.V, evG v q = evG v (Face.rad true w * Face.levi m))
    (hl : ∀ v ∈ B.V, evG v l = evG v (Face.levi m.swap)) (off : ∀ v ∉ B.V, evG v l = evG v q) :
    (l, g, eps p B.V R (m.2.det ^ n / m.1.det ^ n) * r) ∈ parRel X (wild p K) δ B := by
  have fin := (finite_wild p K).subset h.le
  have fin' : B'.V.Finite := h.same ▸ fin
  have le := h.le
  have o (v) : B.o v + M ≤ n ∧ B'.o v = n + B.o v := by have := h.fst v; have := h.snd v; omega
  have has (v) (i : Fin (n + n)) : B'.Has v (finAddFlip i) ↔ B.Has v i := and_congr (by rw [h.same]) (by have := o v; have := val_flip i; omega)
  obtain ⟨t, tr, rfl⟩ := (mem_rel fin').1 rel
  have ent {v} (k : v ∈ B.V) (a : GA K (n + n)) (i j) : ev v ((part (wild p K) a).val (finSumFinEquiv i) (finSumFinEquiv j)) = Face.bl (evG v a) i j :=
    congrArg (Face.bl · i j) ((evalGL_part _ v a).trans (if_pos (le k)))
  have L {v} (k : v ∈ B.V) : ∀ i j, ev v ((part (wild p K) l).val i j) =
      if i.1 < n ↔ j.1 < n then ev v ((part (wild p K) q).val (finAddFlip i) (finAddFlip j)) else 0 := finSumFinEquiv.surjective.forall₂.2 fun i j => by
    simp only [finAddFlip, Equiv.trans_apply, Equiv.symm_apply_apply, ent k, hq v k, hl v k]
    cases i <;> cases j <;> simp [Matrix.fromBlocks_multiply]
  have m₁ {v} (k : v ∈ B.V) (i j) (l : j ≤ i) : (evG v m.1).val i j = if i = j then nv X v (t (i.castAdd n)) else 0 := by
    simpa [Matrix.fromBlocks_multiply, ev_nat, hq v k] using (ent k q (.inl i) (.inl j)).symm.trans (tr.tri v (i.castAdd n) (j.castAdd n) l fun x => by
      have := o v; have : _ ≤ i.1 := x.1.2.1; omega)
  obtain ⟨u, hu⟩ : ∃ u : _ → (Af K)ˣ, ∀ v i, evU v (u i) = evU v (t (if v ∈ B.V then finAddFlip i else i)) :=
    ⟨fun i => mix B.V (t (finAddFlip i), t i), fun v i => by by_cases k : v ∈ B.V <;> simp [k]⟩
  refine (mem_rel fin).2 ⟨u, ⟨h.same ▸ tr.at_, fun v k i j => ?_, fun v i k => ?_, fun v i j lt x => ?_⟩, (Units.val_mul ..).symm.trans (congrArg _ ?_)⟩
  · have e (i) : (B.idx v i).1 < n ∧ finAddFlip (B.idx v i) = B'.idx v i := by
      have := o v; have x := val_flip (B.idx v i); simp only [Fin.ext_iff, Blk.idx] at x ⊢; omega
    simp only [L k, e, if_true, tr.block v (h.same ▸ k)]
  · rw [← val_evalUnits, hu, if_pos k.1]; exact tr.one v _ ((has v i).2 k)
  · rw [ev_nat, localValue_eq_iff.2 (hu v i)]
    by_cases k : v ∈ B.V
    · have := val_flip i; have := val_flip j
      rw [L k, if_pos k]
      by_cases c : i.1 < n ↔ j.1 < n
      · rw [if_pos c, tr.tri v _ _ (by omega) (by rwa [has, has]), ev_nat]; simp
      · rw [if_neg c, if_neg (by omega)]
    · rw [if_neg k, ← ev_nat, ← tr.tri v i j lt fun x => k (h.same ▸ x.1.1)]
      exact congrArg (·.val i j) (by simp [off v k] : evG v (part (wild p K) l) = evG v (part (wild p K) q))
  have aw : X.wt (wild p K \ B.V) δ u = X.wt (wild p K \ B.V) δ' t := by
    have k (i) : part (wild p K \ B.V) (u i) = part (wild p K \ B.V) (t i) := idele_ext fun v => by by_cases k : v ∈ B.V <;> simp [hu, k]
    simp [Side.wt, k, sw.away]
  rw [wt_split X le, wt_split X le, aw, mul_inv, mul_inv, mul_right_comm, ← mul_assoc, mul_right_comm (X.wt B.V δ u)⁻¹, mul_left_inj, nu_eq X fin, nu_eq X fin']
  obtain ⟨s, e⟩ := fin.exists_finset_coe
  simp only [h.same, ← e, wt_prod, eps_eq_prod, Finset.finite_toSet_toFinset, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v k => ?_
  replace k : v ∈ B.V := e.le k
  have ep (x) : eps p {v} R x = eps p .univ R (part {v} x) := by simp [eps]
  have d (a : GA K n) : part {v} a.det = part {v} (if v ∈ X.P then (X.cls a)⁻¹ else X.cls a) := part_one (by by_cases x : v ∈ X.P <;> simp [x])
  have d₁ : part {v} (X.cls m.1) = part {v} (∏ i, t (.castAdd n i)) := part_one <| Units.ext <| by
    have := Matrix.det_of_upperTriangular (M := (evG v m.1).val) fun i j (l : j < i) => (m₁ k i j l.le).trans (if_neg l.ne')
    by_cases x : v ∈ X.P <;> simp [x, this, m₁ k, nv]
  have d₂ : part {v} (X.cls (Face.rad true w * Face.levi m)) = part {v} (X.cls (part (wild p K) q)) := part_one (by rw [evalUnits_cls, ← hq v k]; simp [le k])
  rw [Face.InductionInStages₄.blk_cls tr, map_mul, Face.cls_rad, one_mul, Face.cls_levi, Fin.prod_univ_add, mul_left_comm, map_mul, map_mul, d₁, mul_right_inj] at d₂
  have rv (i : Fin n) : (i.castAdd n).rev.1 = n + (i.natAdd n).rev.1 := by simp only [Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]; omega
  have here (i : Fin n) (a) : δ' (i.castAdd n) (part {v} a) = δ (i.natAdd n) (part {v} a) :=
    (sw.here v k ⟨i, by omega⟩ a).trans (congrArg (δ · _) (Fin.ext (by simp only [half₂, Fin.val_natAdd]; omega)))
  have back (i : Fin n) : δ' (i.natAdd n) (part {v} (t (i.natAdd n))) = δ (i.castAdd n) (part {v} (t (i.natAdd n))) := by
    by_cases x : B.Has v i
    · have : evU v (t (finAddFlip (i.castAdd n))) = 1 := Units.ext (tr.one v _ ((has v _).2 x))
      rw [finAddFlip_apply_castAdd, ← map_one (evU v)] at this
      simp only [part_one this, map_one]
    · exact .trans (congrArg (δ' · _) (Fin.ext (by simp only [half₂, Fin.val_natAdd]; omega))) (sw.back v k ⟨i, by omega⟩ x _)
  simp only [wt_one, ep, map_div, map_pow, d, Fin.prod_univ_add, part_one (hu v _), if_pos k, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd, here, back,
    rv, Fin.val_natAdd, Fin.val_castAdd, (o v).2, show n + n - M - B.o v = n + (n + n - M - (n + B.o v)) by have := o v; omega]
  apply Additive.ofMul.injective
  by_cases x : v ∈ X.P <;> simp only [x, if_true, if_false, pow_add, Finset.prod_mul_distrib, Finset.prod_pow, map_inv, map_prod, map_mul, d₁, d₂,
    ofMul_mul, ofMul_div, ofMul_inv, ofMul_pow] <;> module

variable {T : Set (Pl K)} (fin : T.Finite) (nil : IsNilpotent (p : R)) {δ : Fin N → (Af K)ˣ →* Rˣ} (sm : ∀ i, IsLocallyConstant (δ i ∘ part T)) {B : Blk N M K} (le : B.V ⊆ T)
  {δ₀ : Fin M → (Af K)ˣ →* Rˣ}
include fin

include le in
theorem ps_gen {w : ps X B.V δ₀} (z : ∀ b ∈ parRel X T δ B, (b.2.2 • (ps X B.V δ₀).ρ b.2.1 w).1 1 = 0) : w = 0 := Subtype.ext <| funext fun g => by
  obtain ⟨ι, -, h⟩ := exists_levi X (fin.subset le)
  have := z _ ((mem_rel (fin.subset le)).2 ⟨_, tri_on (h g⁻¹).2 le, rfl⟩)
  generalize _ * nu R X B _ = c at this
  simpa [((mem_ps (fin.subset le)).1 w.2).off] using this

include nil sm
theorem exists_one : ∃ f : ps X T δ, f.1 1 = 1 := by
  obtain ⟨C, s⟩ := exists_sec X fin (B := noBlk N K) (Set.empty_subset _)
  obtain ⟨e, h⟩ := s.equiv R δ nil sm _ isSm_trivial_rep
  obtain ⟨c, -, m⟩ := s.meets 1
  exact ⟨(ps X T δ).ρ c⁻¹ ⟨_, ps_eq.ge (e.symm (.const _ (1 : R))).2⟩, by simpa using (h (e.symm (.const _ (1 : R))) ⟨_, m⟩).symm⟩

include le in
theorem exists_ps (sm₀ : ∀ i, IsLocallyConstant (δ₀ i ∘ part B.V)) : ∃ δ₁ : Fin N → (Af K)ˣ →* Rˣ, (∃ f : ps X T δ₁, f.1 1 = 1) ∧
    ∃ e : CategoryTheory.Iso ((ind (parRel X T δ B)).obj (ps X B.V δ₀)) (ps X T δ₁), ∀ f a, (e.hom.hom f).1 a = (f.1 a).1 1 := by
  let η (v) (i : Fin N) := if h : B.Has v i then δ₀ ⟨i - B.o v, by have := h.2; omega⟩ / δ i else 1
  let δ₁ (i) := δ i * ∏ v ∈ fin.toFinset, (η v i).comp (part {v})
  have s (i) : IsLocallyConstant (δ₁ i ∘ part T) := (sm i).mul <| by
    refine (Finset.prod_induction _ (fun χ : (Af K)ˣ →* Rˣ => IsLocallyConstant χ) (fun _ _ a b => a.mul b) .one fun v _ => ?_).comp_continuous (continuous_part T)
    unfold η; split_ifs with h
    · rw [MonoidHom.coe_comp, comp_def]
      simpa [comp_def, part_part, h.1, le h.1] using ((sm₀ _).div (sm i)).comp_continuous (continuous_part {v})
    · exact .one
  have : parRel X T δ B = parRel X T δ₁ B := Set.ext fun b => exists_congr fun t => and_congr_right fun h => by
    have k (v i) : η v i (part {v} (part T (t i))) = 1 := by
      unfold η; split_ifs with x; swap; rfl
      rw [part_one (y := 1) (by simp [show evU v (t i) = 1 from Units.ext (h.one v i x)]), map_one, map_one]
    rw [show X.wt T δ₁ t = X.wt T δ t by simp [Side.wt, δ₁, k]]
  rw [this]
  refine ⟨δ₁, exists_one X fin nil s, Sh.par_ps X fin nil s le fun v m i a => ?_⟩
  rw [MonoidHom.mul_apply, MonoidHom.finsetProd_apply, Finset.prod_eq_single_of_mem v (fin.mem_toFinset.2 (le m)) fun w _ n => by simp [part_part, n]]
  simp only [η, dif_pos (has_idx m i)]; simp [Blk.idx, part_part]

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
