import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.BlockInclusion

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gd
variable {b : Base} {R G R' G' : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] [∀ j, CommRing (R' j)] [∀ j, Group (G' j)] {ι κ ν : ExponentialSizeIndexSets b}
namespace UltrafilterModuleSystem
variable {S : UltrafilterModuleSystem b R G} {x : S.X (ι.mul ν)} {y : (∀ j, ν.ι j) → S.X ι}
theorem IsDirectSumOfPieces.op (h : S.Laws) {θ : ∀ j, ν.ι j → Matrix (κ.ι j) (ι.ι j) (R j)} (p : S.IsDirectSumOfPieces x y) (k : S.AsymptoticMatrixCondition (blockDiagonalFamily θ)) :
    S.IsDirectSumOfPieces (S.op (blockDiagonalFamily θ) x) fun q => S.op (fun j => θ j (q j)) (y q) := by
  have i : ∀ j, Function.Injective fun q => (equivFin (ν.ι j) q : ℕ) := fun j => Fin.val_injective.comp (Equiv.injective _)
  obtain ⟨y', p'⟩ := (exists_pieces_iff_graded (S.op (blockDiagonalFamily θ) x) _ i).2 ((h.gr_op (ι := ι.mul ν) (κ := κ.mul ν) (fun j a => equivFin (ν.ι j) a.2)
    (fun j a => equivFin (ν.ι j) a.2) 1 1 _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) k
    (.of_forall fun j => ⟨fun a c => by by_cases e : a.2 = c.2 <;> simp [blockDiagonal_apply, e], fun _ _ _ => rfl⟩) x).trans
    (congrArg _ ((exists_pieces_iff_graded x _ i).1 ⟨_, p⟩)))
  refine p'.congr ?_
  obtain ⟨z, a, rfl, d⟩ := p
  obtain ⟨z', a', e, d'⟩ := p'
  rw [S.op_eq k] at e
  have f : ∀ c, (S.opV _ k).f (S.pl fun j q => (z j q).step c) = S.pl fun j q => S.mp (θ j q) ((z j q).step c) := fun c =>
    (S.op_cls _ _ _).trans (congrArg _ (funext fun j => S.ext' (by simp only [S.e_mp, S.e_pi', map_blockDiagonal_pi])))
  filter_upwards [d, d', (S.asymptoticCondition_blockDiagonal_iff θ).1 k, most_rat fun c' c l => (productClass_le_iff.1 ((f c).ge.trans (((S.opV _ k).f.monotone (cls_le_lim _ a c)).trans
    ((e.ge c).trans (lim_le_cls _ a' l))))).and (productClass_le_iff.1 (((cls_le_lim _ a' c).trans ((e.le c).trans
      ((S.opV _ k).f.monotone (lim_le_cls _ a l)))).trans (f c').le))] with q d d' k t
  rw [← d.2, ← d'.2, S.op_eq k]
  exact le_antisymm (le_of_rat (fun _ _ => lim_le_cls _ d'.1) fun c' c l => (t c' c l).2.trans ((S.op_cls _ k _).ge.trans
    ((S.opV _ k).f.monotone (cls_le_lim _ d.1 _)))) (le_of_rat (fun _ _ l => (S.opV _ k).f.monotone (lim_le_cls _ d.1 l))
      fun c' c l => (S.op_cls _ k _).le.trans ((t c' c l).1.trans (cls_le_lim _ d'.1 _)))
theorem IsDirectSumOfPieces.into (𝒱 : ∀ j, ν.ι j → Set (G j × Matrix (κ.ι j) (ι.ι j) (R j))) {x' : S.X (κ.mul ν)} {y'} (p : S.IsDirectSumOfPieces x y) (p' : S.IsDirectSumOfPieces x' y') :
    S.Into (fun j => {p | ∃ q θ, (p.1, θ) ∈ 𝒱 j q ∧ p.2 = θ ⊗ₖ single q q 1}) x x' ↔ ∀ᶠ q in most ν, S.Into (fun j => 𝒱 j (q j)) (y q) (y' q) := by
  obtain ⟨z, a, rfl, d⟩ := p
  obtain ⟨z', a', rfl, d'⟩ := p'
  let hl : ∀ j, ν.ι j → S.T ι j → S.T κ j := fun j q u => ⨆ p ∈ 𝒱 j q, S.mp p.2 ((S.rnV ι j p.1).f u)
  have hh : ∀ j q u Y, S.e (hl j q u) ≤ Y ↔ ∀ p ∈ 𝒱 j q, (rnR (S.a j) p.1 (S.e u)).map p.2 ≤ Y := fun j q u Y => by
    simp only [hl, OrderIso.map_iSup, iSup_le_iff, S.e_mp, S.e_rn]
  have m : ∀ j q (θ : Matrix (κ.ι j) (ι.ι j) (R j)), θ ⊗ₖ single q q (1 : R j) = inB (R j) (κ.ι j) q * (θ * sel (R j) (fun a : ι.ι j => (a, (q : ν.ι j))) : Matrix _ _ _) := fun j q θ => by
    ext ⟨a, c⟩ ⟨a', c'⟩
    by_cases e : c = q <;> by_cases e' : c' = q <;> simp [mul_apply, inB, sel, single_apply, e, e', @eq_comm _ q]
  constructor
  · intro h
    have : ∀ c' c : ℚ, (c' : ℝ) < c → ∀ᶠ q in most ν, ∃ u, (S.U ι).cls (fun j => (z j (q j)).step c) ≤ (S.U ι).cls u ∧
        (S.U κ).cls (S.hull (fun j => 𝒱 j (q j)) u) ≤ (S.U κ).cls fun j => (z' j (q j)).step c' := fun c' c l => by
      obtain ⟨c₁, l₁, l₂⟩ := exists_between l
      obtain ⟨u, h₁, h₂⟩ := h c₁ c l₂
      let w : ∀ j, ν.ι j → S.T ι j := fun j q => S.mp (sel _ fun a => (a, q)) (u j)
      have hw : ∀ j q, S.e (w j q) = (S.e (u j)).map (sel _ fun a => (a, q)) := fun j q => S.e_mp (ι := ι.mul ν) _ _
      refine ((productClass_le_iff.1 (((cls_le_lim _ a c).trans h₁).trans (S.cls_le (.of_forall fun j => ?_) : _ ≤ S.pl w))).and (productClass_le_iff.1
        (le_trans (S.cls_le (.of_forall fun j => ?_) : S.pl (fun j q => hl j q (w j q)) ≤ _) (h₂.trans (lim_le_cls _ a' l₁))))).mono
        fun q k => ⟨_, k⟩
      · rw [S.e_pi']; exact le_pi.2 fun q => (hw j q).ge
      · rw [S.e_pi']
        refine pi_le.2 fun q => Sub.map_le_iff.2 ((hh _ _ _ _).2 fun p k => Sub.map_le_iff.1 ?_)
        rw [hw, rnR, Hom.app_map, Sub.map_map, Sub.map_map, Matrix.mul_assoc, ← m]
        refine S.le_hull (ι := ι.mul ν) (κ := κ.mul ν) _ u ?_
        exact ⟨q, _, k, rfl⟩
    filter_upwards [d, d', most_rat this] with q d d' t c' c l
    obtain ⟨_, _, l₁, l₂, l₃⟩ := rat_two l
    obtain ⟨u, h₁, h₂⟩ := t _ _ l₂
    rw [← d.2, ← d'.2]
    exact ⟨u, (lim_le_cls _ d.1 l₃).trans h₁, (h₂.trans (cls_le_lim _ d'.1 _)).trans (Fil.anti _ l₁.le)⟩
  · intro h c' c l
    obtain ⟨c₂, c₁, l₁, l₂, l₃⟩ := rat_two l
    let φ := fun j q u => ValLat.rel ((z j q).step c₁) u + ValLat.rel (hl j q u) ((z' j q).step c')
    have n : ∀ j q u, 0 ≤ φ j q u := fun _ _ _ => add_nonneg (ValLat.rel_nonneg _ _) (ValLat.rel_nonneg _ _)
    have : ∀ (j : ℕ) q, ∃ u, ∀ u', φ j q u ≤ φ j q u' + 1 / ((j : ℝ) + 1) := fun j q =>
      let ⟨u, k⟩ := exists_lt_of_ciInf_lt (f := φ j q) (lt_add_of_pos_right _ (Nat.one_div_pos_of_nat (n := j)))
      ⟨u, fun u' => k.le.trans (add_le_add_left (ciInf_le ⟨0, Set.forall_mem_range.2 (n j q)⟩ u') _)⟩
    choose u hu using this
    have t : ∀ᶠ q in most ν, Tendsto (fun j => φ j (q j) (u j (q j))) b.U (𝓝 0) := by
      filter_upwards [d, d', h] with q d d' h
      obtain ⟨w, h₁, h₂⟩ := h c₂ c₁ l₂
      rw [← d.2] at h₁
      rw [← d'.2] at h₂
      refine squeeze_zero (fun _ => n _ _ _) (fun j => hu j _ (w j)) ?_
      have := (((S.U ι).cls_le_cls.1 ((cls_le_lim _ d.1 _).trans h₁)).add ((S.U κ).cls_le_cls.1 (h₂.trans (lim_le_cls _ d'.1 l₁)))).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left b.le)
      rw [add_zero, add_zero] at this
      exact this
    have t₁ := (productClass_le_iff (u := fun j q => (z j q).step c₁) (u' := u)).2 (t.mono fun q t => (S.U ι).cls_le_cls.2
      (squeeze_zero (fun _ => ValLat.rel_nonneg _ _) (fun j => le_add_of_nonneg_right (ValLat.rel_nonneg _ _)) t))
    have t₂ := (productClass_le_iff (u := fun j q => hl j q (u j q)) (u' := fun j q => (z' j q).step c')).2 (t.mono fun q t => (S.U κ).cls_le_cls.2
      (squeeze_zero (fun _ => ValLat.rel_nonneg _ _) (fun j => le_add_of_nonneg_left (ValLat.rel_nonneg _ _)) t))
    refine ⟨_, (lim_le_cls _ a l₃).trans t₁, le_trans (S.cls_le (.of_forall fun j => ?_)) (t₂.trans (cls_le_lim _ a' c'))⟩
    refine S.hull_le.2 ?_
    rintro ⟨g, _⟩ ⟨q, θ, k, rfl⟩
    beta_reduce
    rw [m, ← Sub.map_map, ← Sub.map_map, S.e_pi', S.e_pi', rnR, Hom.app_pi]
    exact (Sub.map_mono _ ((Sub.map_mono _ (le_pi.1 le_rfl q)).trans ((hh j q (u j q) _).1 le_rfl (g, θ) k))).trans
      ((pi_le (S := fun q => S.e (hl j q (u j q)))).1 le_rfl q)
theorem directSumLaws_of_laws (h : S.Laws) : S.DirectSumLaws where
  pick _ := most_pick
  thin _ B := (most_thin B).1
  ex := exists_pieces_iff_graded
  congr x y y' p := ⟨fun p' => by
    obtain ⟨f, -, ⟨a, -, c⟩, -⟩ := p.two p'
    filter_upwards [c, most_zero (f := fun j q => f j q ^ 2) (fun _ _ => sq_nonneg _) (by simpa [ExponentialSizeIndexSets.Lil] using a)] with q c t
    exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (c.pow 2) t)), p.congr⟩
  dist x x' y y' p p' := let ⟨f, _, ⟨a, u, c⟩, _⟩ := p.two p'; ⟨f, a, fun B k => by simpa using u B k, c⟩
  le x x' y y' c p p' := by
    obtain ⟨f, g, ⟨a, u, t⟩, a', u', t'⟩ := p.two p'
    have t₂ := t.mono fun _ k => k.pow 2
    refine ⟨fun k => (abs_le_of_sq_le_sq' (u.mean_le a t₂ (k.mono fun _ k => pow_le_pow_left₀ dist_nonneg k 2))
      (dist_nonneg.trans k.exists.choose_spec)).2, fun k => ?_, u'.mean_le a' t', u'.le_mean a' t'⟩
    rcases le_total c 0 with l | l
    · exact l.trans dist_nonneg
    · exact (abs_le_of_sq_le_sq' (u.le_mean a t₂ (k.mono fun _ k => pow_le_pow_left₀ l k 2)) dist_nonneg).2
  box {ι ν} := by
    rintro _ _ y y' c ⟨z, a, rfl, d⟩ ⟨z', a', rfl, d'⟩
    have e : (S.ps fun j q => z j q ⊞₂ z' j q) = fun j => S.ps z j ⊞₂ S.ps z' j := funext fun j =>
      (congrArg _ (FamT.box_toFil (z j) (z' j))).trans ((LengthPreservingMonotoneMap.iso S.pi_inf).2.2 _ _)
    have e' : (S.ps fun j q => c • z j q) = fun j => c • S.ps z j := funext fun j =>
      (congrArg (S.piV ι ν j).fil (toFil_smul c (z j))).trans (LengthPreservingMonotoneMap.smul _ _ _)
    have k := (S.U _).lim_box a a'
    have k' := (S.U _).lim_smul a (t := fun _ => c) tendsto_const_nhds
    rw [← e] at k
    rw [← e'] at k'
    exact ⟨⟨_, k.1, k.2, (d.and d').mono fun q t => ((S.U ι).lim_box t.1.1 t.2.1).imp_right fun e => e.trans (congrArg₂ (· ⊞₂ ·) t.1.2 t.2.2)⟩,
      _, k'.1, k'.2, d.mono fun q t => ((S.U ι).lim_smul t.1 (t := fun _ => c) tendsto_const_nhds).imp_right fun e => e.trans (congrArg (c • ·) t.2)⟩
  cp {ι ν} ρ x := by
    obtain ⟨w, a, rfl⟩ := lim_surj (S.U ι) b.le x
    have m := ultraproductMap_lim (S.U ι) (S.U _) (fun j => S.cpV ι ν j (ρ j)) a
    rw [show (fun j => (S.cpV ι ν j (ρ j)).fil (w j)) = S.ps fun j q => (S.rnV ι j (ρ j q)).fil (w j) from
      funext fun j => Fil.ext (funext fun _ => S.cp_eq _ _)] at m
    exact ⟨_, m.1, m.2.symm, .of_forall fun q => (ultraproductMap_lim (S.U ι) (S.U ι) (fun j => S.rnV ι j (ρ j (q j))) a).imp_right Eq.symm⟩
  op θ x y := IsDirectSumOfPieces.op h
  gr {ι ν} d ρ x y f p := p.map (fun j q => S.grV ι j (fun a => d j (a, q)) fun a => ρ j (a, q))
    (um (S.U _) (S.U _) fun j => S.grV (ι.mul ν) j (d j) (ρ j)) fun u => (ultraproductMap_class _ _ _ _).trans (congrArg (S.U _).cls (funext fun j => S.ext' (by
      rw [S.e_gr _ _ _ (f j), S.e_pi', S.e_pi', gradedTranslateSubmodule_pi (f j)]
      exact congrArg Sub.pi (funext fun q => (S.e_gr _ _ _ fun _ _ => f j (_, q) (_, q)).symm))))
  swap {ι ν μ} ρ x y p := by
    have k : S.AsymptoticMatrixCondition (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν) fun _ => mx _ fun a => ((a.1.1, a.2), a.1.2) :=
      AsymptoticMatrixCondition.equiv (ι := (ι.mul ν).mul μ) (κ := (ι.mul μ).mul ν) fun _ =>
        ⟨fun a => ((a.1.1, a.2), a.1.2), fun a => ((a.1.1, a.2), a.1.2), fun _ => rfl, fun _ => rfl⟩
    rw [S.op_eq k]
    refine p.map (fun j _ => S.cpV ι μ j (ρ j)) ((S.opV _ k).comp (um (S.U _) (S.U _) fun j => S.cpV (ι.mul ν) μ j (ρ j))) fun u => ?_
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _) = _
    rw [ultraproductMap_class, S.opc k]
    refine congrArg _ (funext fun j => S.ext' (Sub.ext fun v => ?_))
    rw [S.e_mp, show (mx (R j) fun a : (ι.ι j × ν.ι j) × μ.ι j => ((a.1.1, a.2), a.1.2)) = sel _ fun a => ((a.1.1, a.2), a.1.2) from by
      ext a c; simp only [mx, sel, of_apply]; congr 1; exact propext ⟨fun e => e ▸ rfl, fun e => e ▸ rfl⟩]
    simp only [S.copies_apply_eq_pi, S.e_pi', Hom.app_pi, Sub.mem_map_selection_iff, Sub.mem_pi]
    exact ⟨fun ⟨_, a, e⟩ q m => e ▸ a m q, fun a => ⟨fun p => v ((p.1.1, p.2), p.1.2), fun m q => a q m, rfl⟩⟩
  sub {ι ν ν'} e C := by
    rintro _ y l ⟨z, a, rfl, d⟩
    have u : Fil.UniformlySquareIntegrable b.U (S.ps fun j q => z j (e j q)) := uniformIntegrable_blocks_iff.2 (uniformIntegrable_iff_sum_dist_clip_sq_le.2 fun ε p => by
      have c : 0 < |C| + 1 := by positivity
      refine (uniformIntegrable_iff_sum_dist_clip_sq_le.1 (uniformIntegrable_blocks_iff.1 a) (ε / √(|C| + 1)) (by positivity)).imp fun A k => (k.and l).mono fun j k => ?_
      rw [← Finset.sum_map Finset.univ (e j) fun q => dist (z j q) ((z j q).clip A) ^ 2]
      refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans k.1).trans ?_
      rw [div_pow, Real.sq_sqrt c.le, div_mul_eq_mul_div, div_le_iff₀ c, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [k.2, le_abs_self C, ν'.pos j]) (sq_nonneg _))
    refine ⟨_, ⟨_, u, rfl, (most_emb e C l).eventually d⟩, fun c' c l => ⟨_, lim_le_cls _ a l, le_trans (S.cls_le (.of_forall fun j =>
      S.hull_le.2 ?_)) (cls_le_lim _ u c')⟩⟩
    rintro ⟨_, _⟩ ⟨rfl, rfl⟩
    rw [show (mx (R j) fun a : ι.ι j × ν'.ι j => (a.1, e j a.2))ᵀ = sel _ fun a => (a.1, e j a.2) from by
      ext a c; simp only [mx, sel, of_apply, transpose_apply], rnR, (S.a j).one, LengthPreservingMonotoneMap.fil_step, LengthPreservingMonotoneMap.fil_step, S.e_pi, S.e_pi]
    intro v k
    obtain ⟨w, k', rfl⟩ := Sub.mem_map_selection_iff.1 k
    exact Sub.mem_pi.2 fun q => Sub.mem_pi.1 k' (e j q)
  into 𝒱 _ _ _ _ := IsDirectSumOfPieces.into 𝒱
end UltrafilterModuleSystem
theorem piecesStatement_of_moduleSystemLaws (h : ModuleSystemLawsStatement) : DirectSumPiecesStatement := fun b R G _ _ S => UltrafilterModuleSystem.directSumLaws_of_laws (h b R G S)

end JetModuleSystems
