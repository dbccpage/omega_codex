import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceLevel.SliceInvariance
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceLevelBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St

section psi
variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N r : ℕ}

theorem valued_mul_le_valued_natCast (w : RamanujanSelberg.Pl k) (Lz Lv D : ℕ) (x y : w.adicCompletion k)
    (hx : Valued.v x ≤ Valued.v (((Lz * Lv * D : ℕ) : ℕ) : w.adicCompletion k)) (hy : Valued.v ((Lz : w.adicCompletion k) * y) ≤ 1) :
    Valued.v (x * y) ≤ Valued.v ((D : ℕ) : w.adicCompletion k) := by
  rw [Valuation.map_mul]
  calc Valued.v x * Valued.v y ≤ Valued.v (((Lz * Lv * D : ℕ) : ℕ) : w.adicCompletion k) * Valued.v y := mul_le_mul_left hx _
    _ = Valued.v ((Lv : ℕ) : w.adicCompletion k) * Valued.v ((D : ℕ) : w.adicCompletion k) *
        Valued.v ((Lz : w.adicCompletion k) * y) := by
      rw [Nat.cast_mul, Nat.cast_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul]; ac_rfl
    _ ≤ 1 * Valued.v ((D : ℕ) : w.adicCompletion k) * 1 :=
      mul_le_mul' (mul_le_mul_left (nat_le_one w Lv) _) hy
    _ = _ := by rw [one_mul, mul_one]

theorem psi_one (hr : 2 * r ≤ N) (h1 : 1 ≤ r) (Lz Lv D : ℕ) (p : RamanujanSelberg.G k r)
    (hp1 : ∀ a b, (p.val a b).1 = if a = b then 1 else 0)
    (hpL : ∀ v, cpt v p ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v p).val - 1) i j) ≤
      Valued.v (((Lz * Lv * D : ℕ) : ℕ) : v.adicCompletion k))
    (b : (QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k))
    (hz : ∀ (m : Fin r) (v : RamanujanSelberg.Pl k), Valued.v ((Lz : v.adicCompletion k) * (b.2 (zq hr h1 m)).2 v) ≤ 1)
    (ψ : AddChar (RamanujanSelberg.Ad k) Circle)
    (hD : ∀ y : RamanujanSelberg.Ad k, y.1 = 0 → (∀ v : RamanujanSelberg.Pl k, Valued.v (y.2 v) ≤ Valued.v ((D : ℕ) : v.adicCompletion k)) → ψ y = 1) :
    ψ (yv hr h1 p⁻¹ b) = 1 := by
  let fstH : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k :=
    { toFun := fun a => a.1, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hinv := inv_fst p hp1
  apply hD
  · change fstH (yv hr h1 p⁻¹ b) = 0
    unfold yv
    rw [map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_mul, Matrix.sub_apply, map_sub]
    have e1 : fstH ((p⁻¹).val ⟨r - 1, by omega⟩ m) = if (⟨r - 1, by omega⟩ : Fin r) = m then 1 else 0 := hinv _ _
    have e2 : fstH ((1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) ⟨r - 1, by omega⟩ m) =
        if (⟨r - 1, by omega⟩ : Fin r) = m then 1 else 0 := by
      rw [one_apply]; split_ifs <;> simp
    rw [e1, e2, sub_self, zero_mul]
  · intro v
    change Valued.v (adeleEvalAtPlace v (yv hr h1 p⁻¹ b)) ≤ _
    unfold yv
    rw [map_sum]
    refine Valuation.map_sum_le _ fun m _ => ?_
    rw [map_mul]
    have e3 : adeleEvalAtPlace v (((p⁻¹).val - 1) ⟨r - 1, by omega⟩ m) = ((cpt v p⁻¹).val - 1) ⟨r - 1, by omega⟩ m := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, cpt_entry, one_apply, one_apply]
      split_ifs <;> simp
    rw [e3]
    exact valued_mul_le_valued_natCast v Lz Lv D _ _ ((inv_lev _ p hpL v).2 _ _) (hz m v)

end psi

section lev
variable {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k}

theorem lev_slice {k' L K : Fld} [NumberField K] [NumberField L] {hS : ArtinGalois.FieldTowers.Setting k k' L K}
    {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : ArtinGalois.FieldTowers.Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (hcc : ∀ a, g.c (g.c a) = a) (hc0 : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0)
    (r : ℕ) (h1 : 1 ≤ r) (hrn : r ≤ n)
    (hHaar : ∀ p : RamanujanSelberg.G k r, (∀ a b, (p.val a b).1 = if a = b then 1 else 0) → (∀ v, cpt v p ∈ RamanujanSelberg.KO v r) →
      ∀ F : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k) → ℂ,
        ∫ b, F (sig g (2 * n + 1) r (by omega) p b) ∂(muH g (2 * n + 1) r) = ∫ b, F b ∂(muH g (2 * n + 1) r))
    (D : ℕ) (hD : ∀ y : RamanujanSelberg.Ad k, y.1 = 0 → (∀ v : RamanujanSelberg.Pl k, Valued.v (y.2 v) ≤ Valued.v ((D : ℕ) : v.adicCompletion k)) →
      (g.Z (2 * n + 1)).ψ y = 1)
    (i : ArtinGalois.PW.Fam Tw) (M : ℝ) (t : ValuationSlice k) (Lv Lz : ℕ)
    (hlev : ∀ (s : RamanujanSelberg.G k (2 * n + 1)) (u : RamanujanSelberg.G k r), g.InAdelicSymmetricSpace s → (∀ i j, (u.val i j).1 = if i = j then 1 else 0) →
      (∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (Lv : v.adicCompletion k)) →
      S.Φf i 0 (g.act s (emb _ r u)) = S.Φf i 0 s)
    (hz : ∀ (a : RamanujanSelberg.G k r) (b : (QL.InertMiddleCoordinates (2 * n + 1) r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex (2 * n + 1) r → RamanujanSelberg.Ad k)),
        (∀ v, avF a v = RamanujanSelberg.q v.1 ^ (-t v)) →
        S.Φ i 0 (g.act (GlobalChoices.un ((blockSwapMatrix (2 * n + 1) r).map (algebraMap k _))) (emb _ r a * uB g _ r b)) ≠ 0 →
        ∀ q : QL.OffBlockIndex (2 * n + 1) r, q.1.1.val < r → q.1.2.val = r → ∀ v : RamanujanSelberg.Pl k,
          Valued.v ((Lz : v.adicCompletion k) * (b.2 q).2 v) ≤ 1) :
    Lev (Lz * Lv * D) ((g.Z r).P (slice g _ r (S.Φ i 0) M t)) := by
  have hr : 2 * r ≤ 2 * n + 1 := by omega
  apply lev_P
  intro p hp1 hpL x
  have hKO : ∀ w, cpt w p ∈ RamanujanSelberg.KO w r := fun w => (hpL w).1
  have hpL' : ∀ v, cpt v p ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v p).val - 1) i j) ≤
      Valued.v (((Lz * Lv * D : ℕ) : ℕ) : v.adicCompletion k) := hpL
  apply slice_mul g _ _ M t x p hKO hp1
  intro hc
  refine H_inv hr h1 _ ab x p (ab_mul x p hKO hp1)
    (hHaar p⁻¹ (inv_fst p hp1) (fun w => (inv_lev _ p hpL' w).1)) (fun b => ?_) (fun b hb => ?_)
  · refine Phi_inv S hc0 i (by omega) p hp1 (fun s hs => hlev s p hs hp1 (fun v => ⟨hKO v, fun a c => ?_⟩)) _
      (act_mem_symmetricSpace_of_involutive hcc (blockSwapMatrix_mem_symmetricSpace hr) _)
    refine ((hpL v).2 a c).trans ?_
    rw [Nat.cast_mul, Nat.cast_mul, Valuation.map_mul, Valuation.map_mul]
    calc Valued.v (Lz : v.adicCompletion k) * Valued.v (Lv : v.adicCompletion k) * Valued.v (D : v.adicCompletion k)
        ≤ 1 * Valued.v (Lv : v.adicCompletion k) * 1 :=
          mul_le_mul' (mul_le_mul_left (nat_le_one v Lz) _) (nat_le_one v D)
      _ = _ := by rw [one_mul, mul_one]
  · exact psi_one hr h1 Lz Lv D p hp1 hpL' b
      (fun m v => hz x b hc hb (zq hr h1 m) (by simp [zq]) (by simp [zq]) v) _ hD

end lev

end ArtinGaloisProofs.SliceLevelBound
