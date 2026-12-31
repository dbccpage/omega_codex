import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem cofinalLevelsDetermine_holds : CofinalLevelsDetermine := by
  intro p _ k Q _ _ _ _ _ _ _ _ _ hp hk F E _ _ _ _ _ _ _ _ j π κ sp ex P 𝓘 hP ⟨Ω, _, _, _, M, D, h', mc⟩ kp sj on
  obtain ⟨-, k₀, _, _, _, T₀, h0, ty, rfl⟩ := exists_tower_placeStabilizers_eq (k := PadicAlgCl p) (κ := PadicAlgCl p) (R := fun _ _ => False) curveTower_F0 hp hP ⟨.id _⟩
    ⟨Ω, _, _, inferInstance, M, D, Algebra.ofId _ _, h', mc, fun _ _ _ _ o => o.elim⟩
  have G := gu_of_rk curveTower_RK p k Q hp hk k₀ T₀ h0 (lv_of_f0 curveTower_F0 p k₀ Q hp h0 P T₀ ty)
  obtain ⟨C, -, -, c3⟩ := exists_antitone_characteristic_openNormal_basis (tg_top_and_center_trivial_of_ty ty).1
  choose f f1 f2 using on
  obtain ⟨l, l1, l2⟩ : ∃ l : ℕ → ProPLevel p (⋃₀ PlaceStabilizers k₀ T₀.af), (∀ n, ∃ U, l n = f U) ∧ ∀ n, l (n + 1) = f ((l n).O.toOpenSubgroup ⊓ (C n).toOpenSubgroup) :=
    ⟨fun n => n.rec (f ⊤) fun n l => f (l.O.toOpenSubgroup ⊓ (C n).toOpenSubgroup), fun n => n.casesOn ⟨_, rfl⟩ fun _ => ⟨_, rfl⟩, fun _ => rfl⟩
  have l3 : ∀ n, (l (n + 1)).O.toOpenSubgroup ≤ (l n).O.toOpenSubgroup ⊓ (C n).toOpenSubgroup := fun n => (congrArg (·.O.toOpenSubgroup) (l2 n)).trans_le (f1 _)
  have ko : ∀ n, TowerLevels₃.IsStableUnderAction κ (l n).O := fun n => let ⟨U, e⟩ := l1 n; e ▸ (f2 U).1
  have an : ∀ m n, m ≤ n → (l n).O ≤ (l m).O := antitone_nat_of_succ_le (f := fun n => (l n).O) fun n x hx => (l3 n hx).1
  have cf : ∀ U : OpenSubgroup Q, ∃ n, (l n).O.toSubgroup ≤ U := fun U => let ⟨n, a⟩ := c3 U; ⟨n + 1, fun x hx => a (l3 n hx).2⟩
  choose T hT using fun n => show ∃ T : BranchedGaloisCover k (l n).Y.Q, (l n).ActsOnLevelTowerNearOne π κ T from let ⟨U, e⟩ := l1 n; e ▸ (f2 U).2
  obtain ⟨Φ, θ, h⟩ := xt_of_hm hm_holds p k Q hp hk F E j π κ sp ex _ l T kp fun n => ⟨ko n, an _ _ n.le_succ, hT n⟩
  obtain ⟨L, _, _, Ψ, i, i1, i2⟩ := curveTower_LM k E _ Φ θ fun n => (h n).2.2
  have fi : ∀ n z e, Ψ e (i n z) = i n z ↔ Φ n e z = z := fun n z e => by rw [← (i1 n z).2]; exact (i n).injective.eq_iff
  have sl : IsSmoothSemilinearAction₂ π Ψ := ⟨fun e c => by rw [← (i 0).commutes, ← (i1 0 _).2, (h 0).1.1, (i 0).commutes], fun y => by obtain ⟨n, z, rfl⟩ := i2 y; simp only [fi]; exact (h n).1.2 z⟩
  have li : ProfiniteSurfaceGroupLocal.Lin k (Ψ.comp j) := ⟨fun d c => by rw [← (i 0).commutes]; exact (fi 0 _ _).2 ((h 0).2.1.2.1 d c), fun z => (sl.2 z).preimage ex.1⟩
  have ij : Function.Injective (Ψ.comp j) := (injective_iff_map_eq_one _).2 fun d hd => by
    by_contra n
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := d)) (Ne.symm n)
    obtain ⟨m, hm⟩ := cf U.toOpenSubgroup
    obtain ⟨u, rfl, -⟩ := (G (l m)).1 d (induces_conj_id_of_acts_trivially (h m).2.1 (RingEquiv.ext fun z => (fi m z _).1 (RingEquiv.congr_fun hd _)))
    exact hU (hm u.2) rfl
  have dn : ∀ n m z, (∀ d ∈ (l n).O, Φ m (j d) z = z) → ∃ w, i n w = i m z := fun n m => by
    rcases le_total m n with a | a
    · rintro z -
      induction n, a using Nat.le_induction with
      | base => exact ⟨z, rfl⟩
      | succ n a ih => exact ih.elim fun w hw => ⟨θ n w, (i1 n w).1.trans hw⟩
    · induction m, a using Nat.le_induction with
      | base => exact fun z _ => ⟨z, rfl⟩
      | succ m a ih =>
        intro z hz
        obtain ⟨w, hw⟩ := surjective_of_gn_of_two_le (fixedFieldRestriction₂ (h m).2.1.2.1 (θ m) (fun d => (h m).2.2 (j d)) (l m).O.toSubgroup) ((G _).2.2 _ _ _ _ (h m).2.1 le_rfl (G _).2.1)
          ((G _).2.2 _ _ _ _ (h (m + 1)).2.1 (an _ _ m.le_succ) (G _).2.1) (l m).Y.sf.1 ⟨z, subset_adjoin _ _ fun d hd => hz d (an _ _ a hd)⟩
        obtain rfl : θ m w = z := congrArg Subtype.val hw
        rw [(i1 m _).1]
        exact ih w fun d hd => (θ m).injective (((h m).2.2 _ _).trans (hz d hd))
  have gn : ∀ (U : OpenSubgroup Q) n, IsFunctionFieldOfGenus k₀ (fx k₀ T₀.af U) n → IsFunctionFieldOfGenus k (fx k (Ψ.comp j) U) n := fun U g a => by
    obtain ⟨n, b⟩ := cf U
    refine (gn_iff_of_surjective (fixedFieldRestriction₂ (h n).2.1.2.1 (i n) (fun d z => (i1 n z).2 (j d)) U) fun y => ?_).1 ((G _).2.2 _ _ _ _ (h n).2.1 b a)
    obtain ⟨m, z, e⟩ := i2 y
    have f := (mem_fx_iff li.1).1 y.2
    obtain ⟨w, hw⟩ := dn n m z fun d hd => (fi m z _).1 (e ▸ f d (b hd))
    exact ⟨⟨w, subset_adjoin _ _ fun d hd => (fi n w _).1 (by rw [hw, e]; exact f d hd)⟩, Subtype.ext (hw.trans e)⟩
  obtain ⟨r1, r2⟩ := curveTower_CM fx_holds₂ gs_holds₂ p k Q hp hk k₀ L T₀ _ li ij gn
  rw [← r2]
  refine curveTower_FN curveTower_F0 p k Q hp hk F E j π κ sp ex sj P ⟨L, _, li, ij, T₀.curveCondition.imp (gn ⊤), T₀.ram.elim fun S a => (r1 S a).imp fun _ b => b.2⟩ Ψ ?_ sl rfl
  rcases ty with ⟨g, a, b, s, f⟩ | ⟨r, s, n, S, a, b, c, d⟩
  · obtain ⟨S, c, d⟩ := r1 ∅ fun O x n m => absurd (f.2 O x m) n
    obtain rfl := Finset.card_eq_zero.1 c
    exact .inl ⟨g, a, b, s, gn ⊤ g f.1, fun O x m => by_contra fun n => by simpa using d O x n m⟩
  · obtain ⟨S', e, f⟩ := r1 S d
    exact .inr ⟨r, s, n, S', gn ⊤ n a, Finset.card_pos.1 (e ▸ b.card_pos), e ▸ c, f⟩
end ProPGrothendieck.IR
