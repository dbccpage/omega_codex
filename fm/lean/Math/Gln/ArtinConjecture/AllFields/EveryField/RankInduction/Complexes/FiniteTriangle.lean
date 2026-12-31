import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.ComplexDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.PrincipalSeriesTriangle
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Ordinary
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.InductionComplexes
open CategoryTheory IsLocalRing Gal CochainComplex
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [CommRing R] {D : Setting p} {n b : ℕ} {S : D.K.Lev}

theorem two_lt (D : Setting p) : 2 < p := (Fact.out : p.Prime).two_le.lt_of_ne' D.K.odd

variable (W) in
theorem isScal_ultra : IsScal p (ArtinSoluble.UltraRing W) :=
  have : CharZero (ArtinSoluble.UltraRing W) := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective W _)
  { p_mem := by rw [ArtinSoluble.UltraRing.maximalIdeal_eq, ← map_natCast (algebraMap W _)]; exact Ideal.mem_map_of_mem _ IsScal.p_mem }

theorem frame_datum_valid_of_isDeep (𝔣 : Frame W n S) (dp : S.IsDeep) : 𝔣.y.st.Ok :=
  𝔣.small.ok dp fun h => IsScal.p_mem (O := W) (by simpa using h.map MvPowerSeries.constantCoeff)

theorem frame_ae (𝔣 : Frame W n S) (g : 𝕋 (OO W) D.K n →+* R) : Sh.FactorsThroughGerm (g.comp 𝔣.x) :=
  (Sh.factorsThroughGerm_of_isLim (A := ArtinSoluble.UltraRing (ArtinSoluble.UltraRing 𝔣.Λ)) (Sh.isLim_lim 𝔣.Λ)).comp (g.comp 𝔣.ι)

theorem x_const (𝔣 : Frame W n S) (z) : 𝔣.x (algebraMap 𝔣.Λ _ z) = 𝔣.ι (ultraLimitHom _ fun _ => z) := congrArg 𝔣.ι (Sh.lim_red 𝔣.Λ fun _ => z)

theorem w_zero (𝔣 : Frame W n S) {g : 𝕋 (OO W) D.K n →+* R} (w : g (uT _ _ n).w = 0) :
    g.comp 𝔣.x (algebraMap 𝔣.Λ _ (.X 𝔣.w)) = g.comp 𝔣.x (algebraMap 𝔣.Λ _ 0) := by
  refine .trans ?_ (w.trans ((g.comp 𝔣.x).comp (algebraMap 𝔣.Λ _)).map_zero.symm)
  rw [RingHom.comp_apply, x_const, Frame.ι_X, Frame.var_w]; rfl

theorem datum_valid_map {N} {R R' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, CommRing (R' j)] {y : Sh.Datum N (Sh.StageRingProduct R) S} (ok : y.Ok) (st : ∀ j, Sh.IsSt p (R' j))
    (φ : ∀ i : StageIndex₂, R i.1 →+* R' i.1) : (y.map (Sh.sqMap φ)).Ok := by
  refine ⟨ok.deep, st, fun i => ?_⟩
  obtain ⟨_, _, -⟩ := ok.ring i.1
  have := (st i.1).isLocal
  have l {a} (h : ¬ IsUnit a) : ¬ IsUnit (φ i a) := (((Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal (R := R i.1)).2 h).map _).not_isUnit
  exact ⟨fun k h => by have := l ((ok.small i).δ k h); rwa [map_sub, map_one] at this, fun v k => l ((ok.small i).η v k)⟩

variable [Algebra ℤ_[p] W] (𝔱 : ComplexChoices W D) (dp : S.IsDeep) (hb : b + D.N ≤ n + 1)

theorem roots_dvd : ∃ c : ℕ, ∀ i u a, 𝔱.roots n b S i u a ∣ p ^ c := by
  obtain ⟨c, h⟩ := Finite.exists_le fun a : 𝔱.V.ι × Fin D.N => (𝔱.V.idx a.1).1.1.place.resDeg D.K.G * (𝔱.V.𝒱.hw a.2 + a.2.rev)
  exact ⟨c, fun i u a => Units.mul_right_dvd.2 (by rw [𝔱.V.q_eq, Nat.cast_pow, ← pow_mul]; exact pow_dvd_pow _ (h (u, a)))⟩

abbrev block : Sh.Blk (n + 1) D.N 𝔱.𝔫.K := ⟨𝔱.V.set, fun _ => b, fun _ => hb⟩

theorem onBlock_eq (π) : 𝔱.onBlock n b S π = (𝔱.𝔫.blkWild (𝔱.fr n S).y.st (block 𝔱 hb)).obj π := dif_pos hb

include hb

theorem sh_val (k : Fin D.N) : (sh b k : Fin (n + 1)).val = b + k := Nat.mod_eq_of_lt ((Nat.add_lt_add_left k.2 b).trans_le hb)

theorem weights [IsScal p (OO W)] (𝔣 : Frame W n S) {g : 𝕋 (OO W) D.K n →+* R} (k : rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ RingHom.ker g) (u) (a : Fin D.N)
    (γ : Dec (𝔱.V.idx u).1.1) (m : γ.1.1 ∈ (𝔱.V.idx u).1.1.place.I) : g.comp 𝔣.x (algebraMap 𝔣.Λ _ (𝔣.y.δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place γ.1))) =
      g.comp 𝔣.x (algebraMap 𝔣.Λ _ (algebraMap ℤ_[p] _ (D.K.ε γ.1 ^ (cond (𝔱.V.s u) 1 (-1) * D.h a)).val)) := by
  have c (z) : g.comp 𝔣.x (algebraMap 𝔣.Λ _ z) = g (𝔣.ι (ultraLimitHom _ fun _ => z)) := congrArg (g.comp 𝔣.ι) (Sh.lim_red 𝔣.Λ fun _ => z)
  rw [c, c, (RingHom.sub_mem_ker_iff g).1 (k (Ideal.mem_sup_left (𝔣.δ _ γ _))), ← RingHom.sub_mem_ker_iff]
  refine k (Ideal.mem_sup_right (Ideal.subset_span ⟨_, γ, sh b a, cond (𝔱.V.s u) 1 (-1) * D.h a, ?_, m, congrArg _ ?_⟩))
  · rw [sh_val hb]
    refine (if_pos ⟨(𝔱.V.idx u).2, by omega, by omega⟩).trans (congrArg some ?_)
    rw [← 𝔱.V.s_eq, show D.h a = D.κ * (D.b - a.val) from rfl, Bool.cond_eq_ite]; push_cast; ring
  · rw [epow, ← padicIntHom_unique (f := (ultraLimitHom W).comp (algebraMap ℤ_[p] (StageIndex₂ → W)))]
    generalize Units.val (α := ℤ_[p]) _ = z
    rw [MvPowerSeries.algebraMap_apply]; exact 𝔣.scalar fun _ => algebraMap _ _ z

include dp

theorem fin_crit : ∃ c, 𝔱.𝔫.IsFin (𝔱.fr n S).y.st (p ^ c) (𝔱.crit n b S) := by
  have nil (j) := ((frame_datum_valid_of_isDeep (𝔱.fr n S) dp).ring j).nil
  obtain ⟨c, h⟩ := roots_dvd (n := n) (b := b) (S := S) 𝔱
  rw [ComplexChoices.crit, onBlock_eq 𝔱 hb]
  exact (𝔱.V.isSlope_crit 𝔱.V.𝒱 𝔱.V.k 0 nil _ _ _ (two_lt D) (by have := D.two_le; change 2 ≤ 2 * D.b + 1; omega) fun i u a => h i u (a - 1)).imp fun c =>
    .blk (block 𝔱 hb) _ c 𝔱.V.set_le ((𝔱.V.isTest_crit _ _ _ nil _ _ _ (two_lt D)).isTower _)

omit hb in
theorem tower_comp (j : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* Sh.TruncatedStageRing (𝔱.fr n S).Λ i.1) (x : ∀ i : StageIndex₂, _) :
    Sh.IsTower 𝔱.V.set fun i => mappingCone (𝔱.V.toCrit 0 (x i) 𝔱.V.𝒱 𝔱.V.k (j i)) :=
  have nil (j) := ((frame_datum_valid_of_isDeep (𝔱.fr n S) dp).ring j).nil
  isTower_cone ((𝔱.V.isTest_alg _ _ _ nil j x).isTower _) ((𝔱.V.isTest_crit _ _ _ nil j 0 x (two_lt D)).isTower _) _

theorem fin_comp : ∃ c, 𝔱.𝔫.IsFin (𝔱.fr n S).y.st (p ^ c) (𝔱.comp n b S) := by
  have nil (j) := ((frame_datum_valid_of_isDeep (𝔱.fr n S) dp).ring j).nil
  obtain ⟨c, h⟩ := roots_dvd (n := n) (b := b) (S := S) 𝔱
  rw [ComplexChoices.comp, onBlock_eq 𝔱 hb]
  exact (isSlope_comp 𝔱.V.toPlaces 𝔱.V.𝒱 𝔱.V.k 0 nil _ _ (two_lt D) (by have := D.two_le; change 2 ≤ 2 * D.b + 1; omega) fun i u a => h i u (a - 1)).imp fun c =>
    .blk (block 𝔱 hb) _ c 𝔱.V.set_le (tower_comp 𝔱 dp _ _)

theorem tri_gen {A A' : ℕ → Type} [∀ j, CommRing (A j)] [∀ j, CommRing (A' j)] [∀ j, Algebra ℤ_[p] (A j)] [st : ∀ j, Sh.IsSt p (A' j)]
    {y : Sh.Datum (n + 1) (Sh.StageRingProduct A) S} (ok : y.Ok) (un : IsUnit (p : R)) (φ : ∀ j, A j →+* A' j) {x} {x' : Sh.StageRingProduct A' →+* R} (ae : Sh.FactorsThroughGerm x')
    (e : x = x'.comp (Sh.sqMap (R := A) fun i => φ i.1)) (j : ∀ (i : StageIndex₂) u, An.NormalClosureIntegers (𝔱.V.𝒦 u) →+* A i.1) (w : Sh.StageRingProduct A) (w0 : ∀ i, φ i.1 (w i) = 0)
    (wt : ∀ (i : StageIndex₂) u (a : Fin D.N) (γ : Dec (𝔱.V.idx u).1.1), γ.1.1 ∈ (𝔱.V.idx u).1.1.place.I →
      φ i.1 ((y.at_ i).δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place γ.1)) = φ i.1 (algebraMap ℤ_[p] _ (D.K.ε γ.1 ^ (cond (𝔱.V.s u) 1 (-1) * D.h a)).val))
    (r : ∀ i : StageIndex₂, 𝔱.V.ι → Fin D.N → A i.1) (hr : ∀ i u a, r i u a = 𝔱.V.ordRoots 𝔱.V.𝒱 (fun u a =>
      ((y.at_ i).δ (sh b a) (S.loc (𝔱.V.idx u).1.1.place (frob (𝔱.V.idx u).1.1)) ^ cond (𝔱.V.s u) (1 : ℤ) (-1))⁻¹ *
        Units.map (algebraMap ℤ_[p] _).toMonoidHom (D.K.ε (frob (𝔱.V.idx u).1.1) ^ D.h a)) u (a - 1)) {C C'}
    (fin : ∃ c, 𝔱.𝔫.IsFin y (p ^ c) C) (fin' : ∃ c, 𝔱.𝔫.IsFin y (p ^ c) C')
    (hC : C = (𝔱.𝔫.blkWild y (block 𝔱 hb)).obj fun i => 𝔱.V.test (𝔱.V.crit 𝔱.V.𝒱 𝔱.V.k (j i) (w i)) 0 (r i))
    (hC' : C' = (𝔱.𝔫.blkWild y (block 𝔱 hb)).obj fun i => mappingCone (𝔱.V.toCrit 0 (r i) 𝔱.V.𝒱 𝔱.V.k (j i))) :
    Tri (ops x y id (𝔱.𝔫.ordWild y)) (ops x y id C) (ops x y id C') := by
  have nil (j) := (ok.ring j).nil
  obtain ⟨_, al⟩ : ∃ _ : ∀ j, Algebra ℤ_[p] (A' j), ∀ j z, φ j (algebraMap ℤ_[p] _ z) = algebraMap ℤ_[p] _ z :=
    ⟨fun j => ((φ j).comp (algebraMap ℤ_[p] _)).toAlgebra, fun _ _ => rfl⟩
  have ok' := datum_valid_map ok st fun i => φ i.1
  obtain ⟨c, hc⟩ := 𝔱.V.ordinary_perm 𝔱.V.𝒱 𝔱.V.k 𝔱.𝔫.X 𝔱.V.gap
  refine (tri_blk (𝔱.𝔫.push S (R := A) (R' := A') fun i => φ i.1) ok' un ae (block 𝔱 hb) 𝔱.V.set_le (sh b) (fun _ a => Fin.ext (sh_val hb a))
    (fun i => 𝔱.V.toCrit 0 (fun u a => φ i.1 (r i u a)) 𝔱.V.𝒱 𝔱.V.k fun u => (φ i.1).comp (j i u))
    ((𝔱.V.isTest_alg _ _ _ (fun j => (st j).nil) _ _).isTower _) c fun i => ?_).congr
    (eqv_change ok un ae e ⟨0, .ord⟩ (𝔱.𝔫.nonempty_baseChange_ordWild _ ok)) (eqv_change ok un ae e fin fun i => ?_) (eqv_change ok un ae e fin' fun i => ?_)
  · let δ (a : Fin D.N) := (y.at_ i).δ (sh b a)
    let ε := Units.map (algebraMap ℤ_[p] (A i.1)).toMonoidHom
    let ψ := Units.map (φ i.1).toMonoidHom
    let z (u a) := ψ ((δ a (S.loc (𝔱.V.idx u).1.1.place (frob (𝔱.V.idx u).1.1)) ^ cond (𝔱.V.s u) (1 : ℤ) (-1))⁻¹ * ε (D.K.ε (frob (𝔱.V.idx u).1.1) ^ D.h a))
    have hε (t : ℤ_[p]ˣ) : algebraMap ℤ_[p] (A' i.1) t = ψ (ε t) := (al ..).symm
    have hr : (fun u a => φ i.1 (r i u a)) = fun u => 𝔱.V.ordRoots 𝔱.V.𝒱 z⁻¹⁻¹ u ∘ Equiv.subRight (1 : Fin D.N) :=
      funext₂ fun u a => by rw [hr, An.Places.ordRoots, map_mul, map_pow, map_natCast, inv_inv]; rfl
    rw [hr]
    refine hc _ (st _).nil _ _ _ (𝔱.V.isOrd dp _ (fun a => ψ.comp (δ a)) (fun a => (ok'.small i).δ _) z⁻¹ (fun u a γ => ?_) i.2) _
    simp only [hε, ← Units.val_mul, Units.val_eq_one, Units.val_inj, MonoidHom.comp_apply]
    refine ⟨fun m => ?_, fun f => by simp [f, z, mul_comm, -Bool.cond_eq_ite]⟩
    rw [show ψ (δ a _) = ψ (ε _) from Units.ext (wt i u a γ m)]
    cases 𝔱.V.s u <;> simp
  · obtain ⟨B⟩ := 𝔱.V.nonempty_baseChange_critical_test 𝔱.V.𝒱 𝔱.V.k 0 (r i) (j i) (two_lt D) (nil _) (φ i.1) (w i)
    rw [w0] at B
    rw [hC]
    exact 𝔱.𝔫.nonempty_baseChange_blkWild (B := block 𝔱 hb) (fun i => φ i.1) ok 𝔱.V.set_le ((𝔱.V.isTest_crit _ _ _ nil j w r (two_lt D)).isTower _) i B
  · obtain ⟨_, _, h⟩ := 𝔱.V.exists_baseChange_comm_toCrit 𝔱.V.𝒱 𝔱.V.k 0 (r i) (j i) (two_lt D) (nil _) (φ i.1)
    obtain ⟨B, -⟩ := An.KosBC.cone h
    rw [hC']
    exact 𝔱.𝔫.nonempty_baseChange_blkWild (B := block 𝔱 hb) (fun i => φ i.1) ok 𝔱.V.set_le
      (isTower_cone ((𝔱.V.isTest_alg _ _ _ nil j r).isTower _) ((𝔱.V.isTest_crit _ _ _ nil j (fun _ => 0) r (two_lt D)).isTower _) _) i B

end ArtinAllFields.EF.RankInduction₂.InductionComplexes
