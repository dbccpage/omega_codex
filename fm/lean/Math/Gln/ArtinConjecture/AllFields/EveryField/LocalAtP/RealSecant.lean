import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Secant
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.GenericArcClosure
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {S T : D.K.Lev}
open scoped TensorProduct
variable {E : Scal O} {R : ArtinLocalAlgebra E.κ} {V : ℕ → Ideal (𝔹 O D)} {m k b : ℕ}

open RealPair
variable (B : Bases O A) (hV : RankInduction₂.IsLocal V (genericBlockIdeal O D))
include hV

theorem HasArc.sat_eq (s : IsSeg D 0 n b) : ∀ᶠ S in far A, ∀ m, HasArc V m → ∀ b' ∈ [b, n + 1 + b],
    sat (parallelPartIdeal V S m _ b') (B.Z 0 n b S) = sat (parallelPartIdeal V S m _ b') (B.P 0 _ b' S) := by
  filter_upwards [onto_Z B s, eventually_all.2 fun i => onto_P B (seg_leg s i), eventually_all.2 fun i => RealPair.exists_generic B hV (seg_leg s i)] with S Z P ex m h
  refine leg_iff.2 fun i => ?_
  obtain rfl | pos := m.eq_zero_or_pos
  · have := pow_mem_parallelPartIdeal (m := 0) (S := S) hV (P i).le
    rw [pow_zero] at this
    rw [(Ideal.eq_top_iff_one _).2 (le_sat (Z i).prime this), (Ideal.eq_top_iff_one _).2 (le_sat (P i).prime this)]
  obtain ⟨E, R, x, e, le, len⟩ := ex i m h pos
  rw [(Z i).ker hV e le len, (P i).ker hV e le len]

theorem agree_succ (s : IsSeg D 0 n b) : ∀ᶠ S in far A, ∀ (ρ : Ratio O D) (m k), 0 < k → k < m → HasArc V m → ρ.Sound V S m b B n →
    (∀ b' ∈ [b, n + 1 + b], ρ.AgreeOn b' (sat (parallelPartIdeal V S k (n + n + 1) b') (B.P 0 _ b' S))) →
    ρ.AgreeOn b (sat (parallelPartIdeal V S (k + 1) n b) (B.P 0 n b S)) := by
  filter_upwards [onto_Z B s, onto_P B s, locus_Z B s, B.fine s, B.sub_Z s, HasArc.sat_eq B hV s, RealPair.exists_above B s, RealPair.sat_one B hV s, eventually_parallelPartIdeal_le B hV (seg_leg s 0)]
    with S oZ oP Z ⟨u, hu, f⟩ sub eq above one inP ρ m k pos lt arc so ih
  have pr := Z.min.1.1
  have := RealPair.noeth Z
  obtain ⟨E, z, l, ker, fin, sp⟩ := exists_scal (p := p) (𝔭 := B.Z 0 n b S) Z.p_mem.1
    ((Summands₂.mon_poly (((uT O D.K n).map ((subSolutionHom O D (n + n + 1) 0 n).comp (plainDataHom O D n))).a ρ.q)).monic)
  replace f := f _ pr le_rfl hu
  rw [← ker] at f sub eq oZ pr
  replace sub : RingHom.ker (z.comp (subSolutionHom O D _ 0 n)) = _ := sub
  obtain ⟨R, y, pt, a, le⟩ := arc_at (b := b) hV (hasArc_mono hV arc lt) k.succ_pos l (oZ 0).blk
  obtain ⟨Y, h⟩ := exists_Y l (.of l std_zero_F f.ge) (b := b) (oZ 0).le pt a f.avoids (le_sup_right.trans le)
  let C := halfArc l f ⟨a.gen, a.len⟩ h
  have W (v g) : C.W v g = Summands₂.sm 0 n (Y v g) := Matrix.ext fun _ _ => add_eq_right.2 (zero_smul E.κ _)
  have o : C.Over b V y := ⟨pos, s.le, hV.toIsRibbon, le_sup_left.trans le,
    uB_map_eq_of_eq_yb (X := fun v g => Summands₂.sm b _ (C.W v g)) (b := b) (oZ 0).le pt a fun v m g => by rw [W, ← (h v m).2.blk]; ext; simp only [Matrix.submatrix_apply, Summands₂.sh_sh s.le, zero_add],
    fun v m g i j _ _ => by
      have e := Summands₂.sh_val (show 0 + n ≤ n + n + 1 by omega)
      have := e i; have := e j
      rw [W]; exact (h v m).2.low g (sh 0 i) (sh 0 j) (by omega) (by omega)⟩
  obtain ⟨x, px, c, w, H⟩ := o.succ l f rfl lt
  refine ⟨E, R, x, ?_, (oP.ker hV (by rwa [px]) c (by rw [w]; exact a.len)).symm, ?_⟩ <;> rw [px]
  · exact loc_comp l _
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Summands₂.map_poly] at sp
  refine ⟨sp, fun α root => ?_⟩
  obtain ⟨tie, cl⟩ := so.tie z α l fin ker root
  have ag (i) : ρ.Agree V S k (RealPair.leg n b i) z α := fun x pt c => leg_iff.1 cl i k lt.le (leg_iff.1 ih i) x pt
    ((leg_iff.1 (eq k (hasArc_mono hV arc lt.le)) i).ge.trans (RealPair.sat_le_ker pr (by rw [pt]) c))
  refine H ρ α tie ag fun x₁ pt₁ c₁ => ?_
  obtain ⟨x, pt, c, rfl⟩ := above E z l ker _ x₁ pt₁ ((one (hasArc_mono hV arc (by omega))).ge.trans (RealPair.sat_le_ker oP.prime (by rw [pt₁, sub]) c₁))
  have t : x.sol.t ⟨n, by omega⟩ = 0 := c ((C.tied.t ⟨n, by omega⟩).2 rfl)
  have c {j} (le : j ≤ m) (pos : 0 < j) : parallelPartIdeal V S j _ b ≤ x.ker := ((inP j (hasArc_mono hV arc le) pos).trans (oZ 0).ge).trans c
  rw [← tie.face x pt (le_sup_left.trans (c lt.le pos)) t, ← ag 0 x pt (c lt.le pos), ← comp_toK_comp_subSolutionHom]
  exact (tie.face₁ (x.comp (toK O D Empty _)) (by rw [Tay.comp_pt, pt]) (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans (c le_rfl (by omega))) :) (by rw [sol_comp_toK]; exact t)).symm

theorem agree (s : IsSeg D 0 n b) (h : HasArc V m) (pos : 0 < m) : ∀ᶠ S in far A, ∀ ρ : Ratio O D,
    (∀ n' b', IsSeg D 0 n' b' → n' < 2 ^ m * (n + 1) → ρ.Sound V S m b' B n') → ρ.AgreeOn b (sat (parallelPartIdeal V S m n b) (B.P 0 n b S)) := by
  suffices ∀ k, 1 ≤ k → k ≤ m → ∀ᶠ S in far A, ∀ ρ : Ratio O D, (∀ n' b', IsSeg D 0 n' b' → n' < 2 ^ k * (n + 1) → ρ.Sound V S m b' B n') →
    ρ.AgreeOn b (sat (parallelPartIdeal V S k n b) (B.P 0 n b S)) from this m pos le_rfl
  intro k one le
  induction k, one using Nat.le_induction generalizing n b with
  | base => exact (RealPair.sat_one B hV s).mono fun S e ρ so => by rw [e (hasArc_mono hV h le)]; exact (so n b s (by omega)).main
  | succ k one ih =>
    filter_upwards [agree_succ B hV s, eventually_all.2 fun i => ih (seg_leg s i) (by omega)] with S step ih ρ so
    exact step ρ m k one le h (so n b s (Nat.le_mul_of_pos_left _ (by positivity))) (leg_iff.2 fun i => ih i ρ fun n' b' s l => so n' b' s (l.trans_eq (by ring)))

theorem Fine.good {z : PlainUniversalRingEmpty O D (2 * D.b + 2 * D.b + 1) →ₐ[O] E.Λ} [IsLocalHom z] (f : Fine S (2 * D.b) 0 (RingHom.ker z)) (pos : 0 < k) {y y₀ : Tay E (𝔹 O D) R}
    (a : IsArc (k + 1) y) (a₀ : IsArc (k + 1) y₀) (pt : y₀.pt = z.comp (blockP O D _ 0)) (mem : V (k + 1) ≤ y.ker) (par : parallelBlockIdeal O D ≤ y₀.ker)
    (w : y.f (uB O D).w = y₀.f (uB O D).w) (dvd : ∀ r, y.f (uB O D).w ^ k ∣ y.f r - y₀.f r) {X : Set (WildPrime D.K)}
    (off : ∀ v : DistinguishedWildPrimes D, v.1 ∉ X → ((uB O D).map y.f).c v = ((uB O D).map y₀.f).c v) :
    ∃ x : Tay E (PlainUniversalRingEmpty O D (2 * D.b)) R, x.pt = z.comp (subSolutionHom O D _ 0 _) ∧ plainSolutionIdeal O 0 D.F S ≤ x.ker ∧ x.comp (blockP O D _ 0) = y₀ ∧
      ∀ (ρ : Ratio O D) (α) (ℓ : ρ.W E →ₗ[E.κ] E.κ), ρ.RootInFirstSummand V S (k + 1) 0 z α → ρ.Agree V S k 0 z α → ρ.Agree V S k D.N z α →
        ρ.Agree V S 1 0 x.pt α →
        (∀ {R} (x' : Tay E _ R), x'.pt = x.pt.comp (toK O D Empty _) → onC V S (k + 1) _ 0 ≤ x'.ker → x'.sol.δ = x'.const.δ →
          ℓ.lTensor R (ρ.G 0 x' α) = 0) →
        (∀ {R} (x₁ x₂ : Tay E _ R), Twin S X (z.comp (toK O D Empty _)) x₁ x₂ → ℓ.lTensor R (ρ.G 0 x₁ α - ρ.G 0 x₂ α) = 0) →
        ℓ.lTensor R (ρ.Γ x α) = 0 := by
  have l : IsLocalHom z := ‹_›
  have fl := IsFlaggedDatum.of l std_zero_F f.ge
  have le : 0 + 2 * D.b ≤ 2 * D.b + 2 * D.b + 1 := by omega
  have J : IsJetRing k (y.f (uB O D).w) := ⟨a.gen, a.len⟩
  have pt' : y.pt = z.comp (blockP O D _ 0) := .trans (AlgHom.ext fun r => FaithfulSMul.algebraMap_injective E.Λ E.κ (by
    have := map_dvd R.r (dvd r)
    rwa [map_pow, J.r_w, zero_pow pos.ne', zero_dvd_iff, map_sub, sub_eq_zero, y.res, y₀.res] at this)) pt
  obtain ⟨Y, h⟩ := exists_Y l fl le pt a₀ f.avoids par
  choose! o ho zero coc cont using fun v (m : v ∈ DistinguishedWildPrimes D) => exists_cocycle_of_arcs_congr J pos (hom_yb_of_mem l fl le pt a₀ m) (hom_yb_of_mem l fl le pt' a m) fun g i j => by
    by_cases u : up v.1 <;> simp only [nb, dif_pos m, RealPair.tw, u, if_true, if_false, Bool.false_eq_true]
    exacts [dvd ((uB O D).c ⟨v, m⟩ g i j), dvd ((uB O D).c ⟨v, m⟩ g j i)]
  let C : RealPair.Arc k D.F (locAt z) := { halfArc l f J h with o, cont, coc v m g g' := by rw [coc v m, yb_map_eq_sm_nrm_map fl le pt m, yb_map_eq_sm_nrm_map fl le pt m]; rfl }
  have all (x : Mat (2 * D.b) R) : Summands₂.sm 0 _ x = x := by ext; simp [sh]
  have ov : C.Over 0 V y := ⟨pos, f.seg.le, hV.toIsRibbon, mem, uB_map_eq_of_eq_yb (X := fun v g => Summands₂.sm 0 _ (C.W v g)) le pt' a fun v m g =>
    (all _).trans (Matrix.ext fun i j => (congrArg₂ (· + ·) (ho v m g i j) (congrFun₂ ((h v m).2.blk g) i j)).trans (sub_add_cancel _ _)), fun _ _ _ i _ _ _ => by omega⟩
  obtain ⟨x, s, e, H⟩ := ov.good (X := X) l f fun v m n => zero v m (funext fun g => by simp only [nb, dif_pos m, off ⟨v, m⟩ n])
  exact ⟨x, s.pt, s.le, block_eq f.seg.le (s.pt ▸ loc_comp l _) (by rw [uB_map_eq_of_eq_yb le pt a₀ fun v m g => (all _).trans ((h v m).2.blk g), ← w]; exact e.symm),
    fun ρ α ℓ tie a₁ a₂ => H ρ α ℓ tie (Fin.forall_fin_two.2 ⟨a₁, a₂⟩)⟩

end ArtinAllFields.EF.LocalAtP
