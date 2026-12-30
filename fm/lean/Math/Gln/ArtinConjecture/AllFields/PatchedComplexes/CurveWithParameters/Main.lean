import Gln.ArtinConjecture.AllFields.PatchedComplexes.CurveWithParameters.DimensionCount
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CurveWithParameters.Count
import Gln.ArtinConjecture.AllFields.PatchedComplexes.CurveWithParameters.RankStep
namespace ArtinAllFields.CyclicPatchedModules.Cv
open ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing Fld.Lev EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {n : ℕ} {O : Type} [CommRing O] [IsCoef p O]
  {Pa : Patched E O} {Th : Theory E O} {j : Fin (n + 1)} {σ : Spot Th S j} {𝔤 : Ideal σ.Λ} {c : S.LevelClassGroup →ₜ* S.H}

theorem exists_eqns {R : Type} [CommRing R] (f : σ.B →+* R) {s : ℕ} {b : Fin s → S.H} (hb : Sheet.IsUBasis S b) (x y : Fin (n + 1) → R) :
    ∃ K, Gen K ((n - j) * (s + 2)) ∧ ∀ J : Ideal R, (tors O _).map σ.δ ≤ J.comap f → (K ≤ J ↔ σ.subsequentParameterIdeal ≤ J.comap f ∧ ∀ i > j, x i ∈ J ∧ y i ∈ J) := by
  refine ⟨_, gen_range (fun k : Set.Ioi j × (Fin s ⊕ Fin 2) => k.2.elim (fun l => f (σ.u k.1.1.succ (b l))) ![x k.1, y k.1]) (by simp), fun J t => ?_⟩
  have I (i) := congrArg (· ≤ J.comap f) (hb.map_globalCharacterIdeal_sup_torsion σ.δ i)
  simp only [Ideal.map_sup, sup_le_iff, t, true_and, and_true] at I
  simp only [Spot.subsequentParameterIdeal, Ideal.map_iSup, iSup_le_iff]
  rw [Fin.forall_fin_succ (n := n + 1)]
  simp only [I, Ideal.span_le, Set.range_subset_iff, Prod.forall, Sum.forall, Subtype.forall, Fin.forall_fin_two, forall_and, gt_iff_lt, Fin.not_lt_zero,
    IsEmpty.forall_iff, true_and, Fin.succ_lt_succ_iff]
  rfl

theorem low_le {J : Ideal σ.B} : lowIdeal Th j σ.δ ≤ J ↔ Th.sheet (σ.δ.pull (head S (j + 1) _)) ≤ J ∧ (tors O _).map σ.δ ≤ J ∧ σ.I ≤ J ∧ σ.subsequentParameterIdeal ≤ J := by
  simp only [lowIdeal, Spot.subsequentParameterIdeal, Spot.I, Ideal.map_iSup, Ideal.map_sup, sup_le_iff, iSup_le_iff, ge_iff_le, le_iff_eq_or_lt (a := j.succ), or_imp, forall_and, forall_eq']

theorem ker_le {J : Ideal σ.B} : RingHom.ker σ.π ≤ J ↔ lowIdeal Th j σ.δ ≤ J ∧
    ∀ i > j, Sheet.rat σ.δ i.castSucc i.succ S.zeta ∈ J ∧ Sheet.rat σ.δ i.castSucc i.succ S.zeta' ∈ J := by
  simp only [σ.ker, sup_le_iff, iSup_le_iff, Ideal.map_le_iff_le_comap, Sh.pair_le]; rfl

theorem exists_over (a : At Pa σ 𝔤 c) (𝔭 : Ideal σ.B) [𝔭.IsPrime] (le : 𝔭 ≤ 𝔤.comap σ.π) : ∃ P : Ideal a.R, P.IsPrime ∧ 𝔭 = P.comap a.f := by
  have := a.stalk.flat
  algebraize [a.f]
  obtain ⟨P, -, pr, o⟩ := (maximalIdeal a.R).exists_ideal_le_liesOver_of_le (p := 𝔭) (q := (maximalIdeal a.R).under σ.B) (le.trans a.centre.ge)
  exact ⟨P, pr, o.1⟩

theorem count (H : IsReal Pa Th) (a : At Pa σ 𝔤 c) (e) {s : ℕ} {b : Fin s → S.H} (hb : Sheet.IsUBasis S b) :
    ∃ k : ℕ, k ≤ (RingHom.ker σ.π).height ∧ ht (a.T e (j + 2)) + (n - j) * (s + 2) ≤ k + 1 := by
  obtain ⟨k, eq, hk⟩ := CollisionCodimension.ker_height σ H.partI hb
  obtain ⟨r, b', _, hb', -⟩ := (H.imports.at' σ.large.toFull (S.Tor 2)).framed (.id _) ⟨.id _, fun _ => rfl⟩ e
  have le := CollisionCodimension.basis_le (H.partI.hypU σ.large) hb hb'
  have cy : IsCyc S _ (a.T e (j + 2)) := (good_first H a e).isCyc H.imports (stalk a)
  have h := cy.height r b' hb'
  rw [height_eq cy.ne] at h; norm_cast at h
  refine ⟨k, hk, ?_⟩
  have := Nat.mul_le_mul_left (j + 2) le
  zify [j.is_le] at eq h this ⊢; linarith

set_option maxHeartbeats 1000000 in
theorem curve (H : IsReal Pa Th) (e : σ.Seed) (M : e.GoodMoves) : e.CurveMoves := by
  classical
  intro v s sp wild μ L hμ hL h y r hy co 𝔳 h𝔳 L𝔳 hq 𝔤 good le off
  replace hL : L = S.endLValue (v.1.place ∉ E.P) (specialPointMeasure σ) := by simp only [hL, hμ, endLValue, decide_eq_true_eq, ite_not]
  obtain ⟨le, le'⟩ := sup_le_iff.1 le
  obtain ⟨c, hc, av⟩ := exists_section sp
  obtain ⟨a⟩ := exists_at_good H hc good
  have sm := a.smooth_good H e good le
  have := isCohenMacaulay_ring a
  obtain ⟨pr, p𝔳⟩ : 𝔳.IsPrime ∧ (p : σ.Λ) ∉ 𝔳 := by
    rw [show 𝔳 = .span (Sum.elim y ![(p : σ.Λ), r] '' (.range .inl ∪ {.inr 1})) by rw [Set.image_union, ← Set.range_comp, Set.image_singleton, Ideal.span_union]; exact h𝔳]
    exact ⟨Box.frame_prime co.isFrame _, Box.frame_notMem co.isFrame (i := .inr 0) (by simp)⟩
  obtain ⟨P, prP, hP⟩ := exists_over a _ (Ideal.comap_mono le')
  have pP : (p : a.R) ∉ P := by rwa [← map_natCast a.f, ← Ideal.mem_comap, ← hP, Ideal.mem_comap, map_natCast]
  obtain ⟨lP, zP⟩ := ker_le.1 ((Ideal.ker_le_comap σ.π).trans hP.le)
  obtain ⟨shP, toP, IP, laP⟩ := low_le.1 lP
  obtain ⟨en, t, γ, γ', he, cm, ann, ann', tγ, tI, It, cut⟩ := rung H a off (v.1.place ∉ E.P)
  rw [← hL] at cut
  have at' {J} (l : a.T en (j + 2) ≤ J) (m : t ∈ J) := sup_le l ((Ideal.span_singleton_le_iff_mem _).2 m)
  obtain ⟨min, pX, toX⟩ := X_min H a sm en
  obtain ⟨_, b, hb⟩ := Sheet.exists_uBasis (H.partI.hypU σ.large)
  obtain ⟨k, hk, num⟩ := count H a en hb
  obtain ⟨x, x', hx⟩ := exists_X_le_iff_X_le_and_mem a sm
  obtain ⟨K, gK, hK⟩ := exists_eqns a.f hb (fun i => a.f (Sheet.rat σ.δ i.castSucc i.succ S.zeta)) fun i => a.f (Sheet.rat σ.δ i.castSucc i.succ S.zeta')
  obtain ⟨K', gK', hK'⟩ := exists_eqns a.f hb x x'
  have top {J} (l : a.X (j + 2) ≤ J) (m : K' ≤ J) : a.X (n + 2) ≤ J ∧ σ.subsequentParameterIdeal ≤ J.comap a.f :=
    have ⟨u, w⟩ := (hK' J fun _ m => l (toX m)).1 m; ⟨(hx J u).2 ⟨l, w⟩, u⟩
  have ker {J} (tr : (tors O _).map σ.δ ≤ Ideal.comap a.f J) (l : a.T en (j + 2) ⊔ .span {t} ≤ J) (m : K ≤ J) : ∃ J' : Ideal σ.Λ, J.comap a.f = J'.comap σ.π :=
    have ⟨u, w⟩ := (hK J tr).1 m
    have ⟨sh, i, _⟩ := (cut J tr).1.1 l
    ⟨_, ((Ideal.comap_map_of_surjective _ σ.onto _).trans (sup_eq_left.2 (ker_le.2 ⟨low_le.2 ⟨sh, tr, i, u⟩, w⟩))).symm⟩
  obtain ⟨β⟩ := CollisionCodimension.exists_bases σ.large.toFull hc av wild
  have Ile {J : Ideal a.R} (l : σ.coll v j.castSucc ≤ J.comap a.f) : ideal (a.f ∘ CollisionCodimension.eqs σ s β) ≤ J := Box.ideal_le.2 fun _ => l (WildCollision.sub_mem_coll sp _)
  have coll {Q} (l : Q ≤ P) (pr : Q.IsPrime) (m : ideal (a.f ∘ CollisionCodimension.eqs σ s β) ≤ Q) : σ.coll v j.castSucc ≤ Q.comap a.f :=
    le_sup_left.trans ((CollisionCodimension.ideal_equations_sup_torsion β sp).ge.trans (sup_le (Box.ideal_le.2 fun i => Box.ideal_le.1 m i) (tors_under a.f prP pP toP pr l)))
  have Pm := Ideal.comap_mono (f := a.f) (le_maximalIdeal prP.1)
  have reg := sm.eis_regular
  have ne : a.X (n + 2) ⊔ a.𝔧 ≠ ⊤ := Ideal.Quotient.nontrivial_iff.1 inferInstance
  obtain ⟨q, pow⟩ := σ.eis.pow
  rw [σ.p_eq] at pow
  have cP := (Ideal.le_comap_of_map_le (hy.ge.trans (le_sup_left.trans h𝔳.ge))).trans hP.le
  obtain ⟨ρ, hρ, curveCondition⟩ := bruhat H a av sp wild off (cP.trans Pm) (by simp [he]) cm ann ann'
  refine (exists_curve (G := a.T en (j + 2) ⊔ ((tors O _).map σ.δ).map a.f ⊔ .span {γ}) cm ann' reg (gen_range (a.f ∘ CollisionCodimension.eqs σ s β) (Fintype.card_fin _)) gK gK'
    ((cut P toP).1.2 ⟨shP, IP, hP.le L𝔳⟩) (Ile cP) ((hK P toP).2 ⟨laP, zP⟩)
    (PComplete.mem_maximalIdeal p _) ((hK' _ (toP.trans Pm)).2 ⟨laP.trans Pm, ((hx _ (laP.trans Pm)).1 (le_sup_left.trans (le_maximalIdeal ne))).2⟩) min
    (fun m => sm.off j le_rfl ((Ideal.map_map σ.δ a.f).ge.trans (Ideal.map_le_of_le_comap fun _ i => at' min.1.2 m (It i))))
    ?cusp ?sl ?big ?link ?meet ?low fun Q l pr u i ht => curveCondition Q pr (fun m => pP (l m)) u (coll l pr i)
      ((Nat.cast_le.2 (CollisionCodimension.deg_le β σ.f1 wild)).trans ht)).elim ?_
  case cusp =>
    intro Q pr np nt l
    have l := sup_le l (Ideal.map_le_of_le_comap (np.elim (tors_under a.f prP pP toP pr) (tors_under a.f min.1.1 pX toX pr)))
    exact sup_le l ((Ideal.span_singleton_le_iff_mem _).2 ((pr.mem_or_mem (l tγ)).resolve_left nt))
  case sl =>
    intro J l mt mK mp
    rw [sup_le_iff, sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem] at l
    have u := at' l.1.1 mt
    obtain ⟨J', eq⟩ := ker l.1.2 u mK
    have L' := (cut J l.1.2).2 u l.2
    have L₁ := ((cut J l.1.2).1.1 u).2.2
    rw [hL, endValue_eq_aug_add_integral, Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ _ L')] at L₁
    have : σ.eis.J ≤ J' := by
      rw [ConeAux.J_le, σ.L_eq, σ.L'_eq, σ.p_eq, ← map_natCast σ.π]
      exact ⟨eq.le (by rwa [Ideal.mem_comap, map_natCast]), eq.le L₁, eq.le L'⟩
    refine sm.eis.trans_le (Ideal.map_le_of_le_comap fun x m => ?_)
    obtain ⟨d, nd, m⟩ := σ.onto.exists.1 ((e.site H.partI (.inr good) le).generic (σ.π x) (by rw [σ.p_eq]; exact Ideal.mem_span_singleton.1 m))
    rw [← map_mul] at m
    exact cancel a nd (eq.ge (this m))
  case big =>
    obtain ⟨Q, m⟩ := Ideal.nonempty_minimalPrimes ne
    have := m.1.1
    have := (le_ht a.stalk.flat (CollisionCodimension.generic_height σ H.partI e hk) (Ideal.le_comap_of_map_le (sm.eis.ge.trans m.1.2))).trans_eq
      (show ht Q = ht (a.X (n + 2) ⊔ a.𝔧) from congrArg ENat.toNat (LocalRingTheory.height_min (ArtinAllFields.RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _) m))
    omega
  case link =>
    intro J l mt m
    obtain ⟨u, w⟩ := top l m
    exact (hK J fun _ m => l (toX m)).2 ⟨w, (ker_le.1 ((transfer H a sm M good le u w).2 fun _ i => at' (min.1.2.trans l) mt (It i))).2⟩
  case meet => exact fun J l m => Ile (coll_le hc av sp (fun _ i => l (It i)) (by rw [Ideal.comap_comap, ← hρ]; exact fun _ i => m (Ideal.mem_map_of_mem ρ (It i))))
  case low =>
    intro Q l pr u i m
    have tr := tors_under a.f prP pP toP pr l
    obtain ⟨J', eq⟩ := ker tr u m
    have yJ := hy.trans_le (Ideal.map_le_of_le_comap ((coll l pr i).trans eq.le))
    have rJ : r ∈ J' := by
      have := sup_le yJ ((Ideal.span_singleton_le_iff_mem _).2 (eq.le ((cut Q tr).1.1 u).2.2)) (hq r (h𝔳.ge (Ideal.mem_sup_right (Ideal.mem_span_singleton_self r))))
      obtain ⟨r', hr⟩ := σ.onto r
      rw [← hr, ← map_natCast σ.π, ← map_mul, ← Ideal.mem_comap, ← eq, Ideal.mem_comap, map_mul, map_natCast, pow, Nat.cast_pow] at this
      exact hr ▸ eq.le ((pr.mem_or_mem this).resolve_left fun m => pP (l (pr.mem_of_pow_mem _ m)))
    have := le_ht a.stalk.flat (CollisionCodimension.comap_height σ (g := .id _) (y := _ ∘ _) (co.comp (Function.injective_id.sumMap (Function.injective_of_subsingleton fun _ : Unit => 1)))
      (Box.ideal_le.2 (Sum.rec (Box.ideal_le.1 yJ) fun _ => rJ)) hk) eq.ge
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at this
    have := CollisionCodimension.card_le β sp hy fun i => co.2.1 (.inl i); omega
  rintro C ⟨l, pr, XC, KC, sC, tC⟩
  obtain ⟨u, w⟩ := top XC KC
  refine ⟨C.comap a.f, pr.comap _, (transfer H a sm M good le u w).1, fun m => tC (Ideal.map_le_of_le_comap m tI), (Ideal.comap_mono l).trans hP.ge, ?_⟩
  have tr := (WildCollision.s_tors sp).trans (Ideal.comap_mono (tors_under a.f prP pP toP pr l))
  rw [Ideal.comap_comap, ← hρ] at tr
  obtain ⟨sh, i, mL⟩ := (cut (C.comap ρ) tr).1.1 (Ideal.le_comap_of_map_le sC)
  have w := (subsequentRankIdeal_le_comap sp).trans (Ideal.comap_mono w)
  rw [Ideal.comap_comap, ← hρ] at w ⊢
  exact sup_le (low_le.2 ⟨sh, tr, i, w⟩) ((Ideal.span_singleton_le_iff_mem _).2 mL)

end ArtinAllFields.CyclicPatchedModules.Cv
