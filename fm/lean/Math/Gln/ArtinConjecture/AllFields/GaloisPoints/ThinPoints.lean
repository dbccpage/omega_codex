import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularWordDensity
import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TriangularWordDensity.Main
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.ChevalleyCount.Basic
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R]

theorem words_dense [IsCNL R] [ResFin p R] [IsDomain R] {V : Type} [Fintype V] (side : V → Bool) {r : ℕ}
    (hr : (n + 1) * (n + 2) ≤ r) (M : V → Fin (r + 1) → Mat n R) (ht : ∀ v a, M v a ∈ tri n R (side v))
    (h1 : ∀ v a i l, (M v a - 1) i l ∈ maximalIdeal R) (y : Point R) (hy : (p : R) ∈ y.ker)
    (hd : ∀ z : Point R, (p : R) ∈ z.ker → (∀ v a, (M v a).map z.f = 1) →
      2 * z.dim + Fintype.card V * (r + 1) * ((n + 1) * (n + 2)) ≤ 2 * y.dim) {f : R}
    (hf : ∀ w : V → List (Fin r), f ∈ Ideal.span {x | ∃ v i l, (M v 0 - ((w v).map fun a => M v a.succ).prod) i l = x}) :
    f = 0 := TriangularWordDensity.dense side hr M ht h1 y hy hd hf

def IsWitnesses (H : F.Prime → Finset F.G) (w : F.Prime → F.G) : Prop :=
  ∀ v, Wild v → w v ∈ Subgroup.closure (H v : Set F.G) ∧ F.σ (w v) ≠ 0
def GPt.thinIdeal (P : GPt F n R) (w : F.Prime → F.G) : Ideal R := ⨆ (v) (_ : Wild v), P.trivialityIdeal (w v)

theorem exists_thin {A} (h : F.IsBase (n + 1) A) : ∃ H : F.Prime → Finset F.G,
    (∀ v, (H v).card ≤ (n + 1) * (n + 2) + 1 ∧ ∀ g ∈ H v, g ∈ Dec v) ∧ ∀ b S, Clean n b S → ∀ c,
    let I := face p (upt n b S).t c
    (∀ f, (∀ w, IsWitnesses H w → f ∈ I ⊔ (upt n b S).thinIdeal w) → f ∈ I) ∧
    ∀ j : ℕ, ∃ (m : ℕ) (W : Finset (F.Prime → F.G)), (∀ w ∈ W, IsWitnesses H w) ∧
      (W.inf fun w => I ⊔ (upt n b S).thinIdeal w ⊔ maximalIdeal _ ^ m) ≤ I ⊔ maximalIdeal _ ^ j := by
  classical
  have hN : (n + 1) * (n + 2) ≤ 100 * (n + 1) ^ 4 := by
    have a : n + 1 ≤ (n + 1) ^ 4 := Nat.le_self_pow (by norm_num) _
    have c : (n + 1) * (n + 2) ≤ 2 * (n + 1) ^ 2 := by nlinarith
    have e : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)
    omega
  have hd : ∀ v : F.Prime, Wild v → (n + 1) * (n + 2) ≤ v.place.locDeg F.G := fun v w => hN.trans (h.deg_ge _ w)
  let B : ∀ v : F.Prime, Wild v → LocBasis v := fun v w => (nonempty_locBasis h.f1 w).some
  let g : F.Prime → Fin ((n + 1) * (n + 2) + 1) → F.G := fun v a =>
    if w : Wild v then ((B v w).g (Fin.castLE (Nat.succ_le_succ (hd v w)) a) : F.G) else 1
  have gw : ∀ v (w : Wild v) a, g v a = ((B v w).g (Fin.castLE (Nat.succ_le_succ (hd v w)) a) : F.G) :=
    fun v w a => dif_pos w
  have gD : ∀ v a, g v a ∈ Dec v := fun v a => by
    by_cases w : Wild v
    · rw [gw v w]; exact SetLike.coe_mem _
    · simp only [g, dif_neg w]; exact one_mem _
  let H : F.Prime → Finset F.G := fun v => Finset.univ.image (g v)
  refine ⟨H, fun v => ⟨Finset.card_image_le.trans (Finset.card_fin _).le, fun x hx => ?_⟩, fun b S hc c => ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
    exact gD v a
  intro I
  have hprime : I.IsPrime := hc.isPrime c
  have : IsCNL (Y n b S ⧸ I) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : ResFin p (Y n b S ⧸ I) := ArtinAllFieldsProofs.YThin2.resFin_quotient I
  have hlocal := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have one : ∀ f, (∀ w, IsWitnesses H w → f ∈ I ⊔ (upt n b S).thinIdeal w) → f ∈ I := by
    intro f hf
    let M : ↥(wildLev F).primes → Fin ((n + 1) * (n + 2) + 1) → Mat n (Y n b S ⧸ I) :=
      fun v a => ((upt n b S).loc v.1 (g v.1 a)).y.map (Ideal.Quotient.mk I)
    have := hc.isPrime (insert none c)
    let z0 : Point (Y n b S) := .ofPrime (face p (upt n b S).t (insert none c))
    have hz0 : z0.ker = face p (upt n b S).t (insert none c) := Point.ker_ofPrime _
    have hIz : I ≤ z0.ker := hz0 ▸ Ideal.span_mono (Set.image_mono (by simp))
    let y : Point (Y n b S ⧸ I) := ⟨Ideal.Quotient.lift I z0.f hIz⟩
    have yd : y.dim = z0.dim :=
      (Point.dim_comap Ideal.Quotient.mk_surjective y).symm.trans (Point.dim_congr (Ideal.ext fun a => by rfl))
    have hy : (p : Y n b S ⧸ I) ∈ y.ker := by
      have a : (p : Y n b S) ∈ z0.ker := hz0 ▸ Ideal.subset_span ⟨none, by simp, rfl⟩
      rw [← map_natCast (Ideal.Quotient.mk I) p]
      exact a
    refine Ideal.Quotient.eq_zero_iff_mem.1 (words_dense (fun v : ↥(wildLev F).primes => up v.1) le_rfl M
      (fun v a => mem_tri.2 fun i l o => ?_) (fun v a i l => ?_) y hy (fun z hz hM => ?_) fun ws => ?_)
    · simp [M, mem_tri.1 ((isLocPt_universalPoint n b S).tri v.1 (mem_wildLev.1 v.2) _ (gD v.1 a)) i l o]
    · have e : (M v a - 1) i l = Ideal.Quotient.mk I ((((upt n b S).loc v.1 (g v.1 a)).y - 1) i l) := by
        by_cases e : i = l <;> simp [M, e]
      rw [e]
      exact map_nonunit _ _ (ArtinAllFieldsProofs.YThin2.loc_sub_one_mem v.1 (g v.1 a) i l)
    · have e := ArtinAllFieldsProofs.YThin2.count h hc c B hd (z.comap (Ideal.Quotient.mk I))
        (fun a ha => by
          show z.f (Ideal.Quotient.mk I a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero])
        (by
          show z.f (Ideal.Quotient.mk I (p : Y n b S)) = 0
          rw [map_natCast]
          exact hz)
        (fun v w a i l => by
          have e := hM ⟨v, mem_wildLev.2 w⟩ a
          simp only [M, Matrix.map_map] at e
          rw [← gw v w]
          exact (ArtinAllFieldsProofs.YThin2.map_eq_one_iff (z.f.comp (Ideal.Quotient.mk I)) _).1 e i l) z0 hz0
      rw [Point.dim_comap Ideal.Quotient.mk_surjective] at e
      rw [yd, Fintype.card_coe]
      exact e
    · let word : F.Prime → List F.G := fun v =>
        if m : v ∈ (wildLev F).primes then (ws ⟨v, m⟩).map fun a => g v a.succ else []
      let w : F.Prime → F.G := fun v => g v 0 * (word v).prod⁻¹
      have hw : ∀ v (m : Wild v), word v = (ws ⟨v, mem_wildLev.2 m⟩).map fun a => g v a.succ :=
        fun v m => dif_pos (mem_wildLev.2 m)
      have wit : IsWitnesses H w := by
        refine fun v m => ⟨?_, ?_⟩
        · refine mul_mem (Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
            (inv_mem (list_prod_mem fun x hx => ?_))
          rw [hw v m] at hx
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          exact Subgroup.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · have e : F.ε (word v).prod = 1 := by
            rw [hw v m, map_list_prod]
            refine List.prod_eq_one fun x hx => ?_
            simp only [List.map_map, List.mem_map] at hx
            obtain ⟨a, -, rfl⟩ := hx
            show F.ε (g v a.succ) = 1
            rw [gw v m]
            exact (B v m).eps _ fun e => by simpa using congrArg Fin.val e
          rw [show F.σ (w v) = F.σ (g v 0) from ArtinAllFieldsProofs.YThin2.sigma_eq (by simp [w, e]), gw v m]
          simpa using (B v m).witness
      refine (sup_le ?_ ?_ : I ⊔ (upt n b S).thinIdeal w ≤ (Ideal.span _).comap (Ideal.Quotient.mk I)) (hf w wit)
      · intro a ha
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
        exact zero_mem _
      · refine iSup₂_le fun v m => ArtinAllFieldsProofs.YThin2.dies_mul_inv_le (v := v) fun i l => Ideal.subset_span ⟨⟨v, mem_wildLev.2 m⟩, i, l, ?_⟩
        rw [hw v m, ArtinAllFieldsProofs.YThin2.loc_list_prod (isLocPt_universalPoint n b S).toIsFlagged m _ fun x hx => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
          exact gD v _]
        have e := map_list_prod (Ideal.Quotient.mk I).mapMatrix
          ((ws ⟨v, mem_wildLev.2 m⟩).map fun a => ((upt n b S).loc v (g v a.succ)).y)
        simp only [RingHom.mapMatrix_apply, List.map_map, Function.comp_def] at e ⊢
        simp only [M, Matrix.sub_apply, map_sub, ← e, Matrix.map_apply]
  refine ⟨one, fun j => ?_⟩
  obtain ⟨⟨W, m⟩, hWm⟩ := ArtinAllFieldsProofs.YThin2.chevalley_quot I hprime.ne_top
    (fun q : Finset {w // IsWitnesses H w} × ℕ =>
      q.1.inf fun w => I ⊔ (upt n b S).thinIdeal w.1 ⊔ maximalIdeal _ ^ q.2)
    (fun q q' => ⟨(q.1 ∪ q'.1, max q.2 q'.2),
      (Finset.inf_mono Finset.subset_union_left).trans
        (Finset.inf_mono_fun fun _ _ => sup_le_sup_left (Ideal.pow_le_pow_right (le_max_left _ _)) _),
      (Finset.inf_mono Finset.subset_union_right).trans
        (Finset.inf_mono_fun fun _ _ => sup_le_sup_left (Ideal.pow_le_pow_right (le_max_right _ _)) _)⟩)
    (fun f hf => one f fun w hw => mem_of_mem_sup_pow fun k => by
      have e := hf ({⟨w, hw⟩}, k)
      simp only [Finset.inf_singleton] at e
      rwa [sup_eq_right.2 (le_sup_left.trans le_sup_left)] at e) j
  refine ⟨m, W.map (Function.Embedding.subtype _), fun w hw => ?_, ?_⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hw
    exact a.2
  · rw [Finset.inf_map]
    exact hWm

end ArtinAllFields.Gal
