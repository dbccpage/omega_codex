import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Part08

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix Function Multiplicative ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : OpenSubgroup Y.Q} {h : ℕ}
theorem exists_level_quotient_index_eq {e : U.toSubgroup →* Multiplicative (PadicIntLattice₂ p h)} (c : Continuous e) (s : Surjective e) (n : ℕ) : ∃ (O : OpenSubgroup Y.Q) (r : U.toSubgroup →* Multiplicative (Fin h → ZMod (p ^ n))), O ≤ U ∧ Surjective r ∧
    (∀ y, (y.1 ∈ O ↔ r y = 1) ∧ (r y = 1 ↔ ∀ i, (p : ℤ_[p]) ^ n ∣ (e y).toAdd i)) ∧ r.ker.index = (p ^ n) ^ h ∧ O.toSubgroup.index = (p ^ n) ^ h * U.toSubgroup.index := by
  let r₀ := ((PadicInt.toZModPow (p := p) n).toAddMonoidHom.compLeft (Fin h)).toMultiplicative
  let r := r₀.comp e
  have a : ∀ y, r y = 1 ↔ ∀ i, (e y).toAdd i ∈ Ideal.span {(p : ℤ_[p]) ^ n} := fun y => by rw [← PadicInt.ker_toZModPow]; exact funext_iff
  have b : Surjective r := fun v => let ⟨w, o⟩ := (ZMod.ringHom_surjective (PadicInt.toZModPow n)).comp_left v.toAdd; let ⟨y, q⟩ := s (ofAdd w); ⟨y, (congrArg r₀ q).trans o⟩
  have i : r.ker.index = (p ^ n) ^ h := by rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 b, Subgroup.card_top, Nat.card_congr toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  refine ⟨⟨r.ker.map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ ?_⟩, r, Subgroup.map_subtype_le _, b, fun y => ⟨Subgroup.mem_map_iff_mem Subtype.val_injective, by simp only [a, Ideal.mem_span_singleton]⟩, i, (Subgroup.index_map_subtype _).trans (by rw [i])⟩
  rw [show (r.ker : Set U.toSubgroup) = ⋂ i, (fun y => (e y).toAdd i) ⁻¹' Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) from Set.ext fun y => (a y).trans (by simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow])]
  exact isOpen_iInter_of_finite fun i => (IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (NeZero.ne _))).preimage ((continuous_apply i).comp (continuous_toAdd.comp c))
theorem sf_comp_continuousMulEquiv {V W : Type} [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] (φ : V ≃ₜ* W) {a b : Fin h → V} (s : IsProPSurfaceGroup p a b) : IsProPSurfaceGroup p (φ ∘ a) (φ ∘ b) :=
  ⟨s.1, by simpa [rel, map_list_prod, comp_def] using congrArg φ s.2.1, fun P _ _ q α β r => let ⟨t, ⟨u, v⟩, w⟩ := s.2.2 P q α β r
    ⟨t.comp φ.symm.toMulEquiv.toMonoidHom, ⟨u.comp_continuous φ.symm.continuous, v.imp (funext fun _ => congrArg t (φ.symm_apply_apply _)).trans (funext fun _ => congrArg t (φ.symm_apply_apply _)).trans⟩, fun t' o => MonoidHom.ext fun y => (congrArg t' (φ.apply_symm_apply y)).symm.trans (DFunLike.congr_fun (w (t'.comp φ.toMulEquiv.toMonoidHom) ⟨o.1.comp_continuous φ.continuous, o.2⟩) _)⟩⟩
theorem weightsGiveSimpleParts_of_lemmas (ge : GeneralLatticeQuotient) (ta : TA) (fu : M.LayerFrames) (ls : M.SimpleAtGeneralPoints) (fl : NonsimplePoints) (pn : PlaneOfSimplePoints) (la : LA) (rk : SurfaceRankStatement) (nd : DiscFormAuxiliaryStatement) (sd : StableLatticesLarge) (np : NP) : WeightsGiveSimpleParts := by
  intro p hp Y E _ _ _ α ca cj kw O₀ k
  have sy : ∀ U : OpenSubgroup Y.Q, ∃ (g : ℕ) (x : Fin g ⊕ Fin g → U.toSubgroup), IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr) := fun U => let ⟨h, _, _, z, _, s⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y _).1 U.isOpen; ⟨h, z, s⟩
  obtain ⟨g₀, x₀, s₀⟩ := sy O₀
  obtain ⟨h₀, τ₀, c₀, t₀, -, -, e₀⟩ := (ta p Y _ _ _ O₀.isOpen s₀).2.2.2 _ subset_rfl
  obtain ⟨U, -, l₀, -, -, -, i₀⟩ := exists_level_quotient_index_eq c₀ t₀ (k + 7)
  obtain ⟨g, x, s⟩ := sy U
  have eg := (ta p Y _ _ _ U.isOpen s).2.1
  have g7 : k + 7 ≤ g - 1 := ((Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_self_pow (show h₀ ≠ 0 by have := s₀.1; have := e₀ rfl; omega) _)).trans (Nat.le_of_dvd (by have := s.1; omega) ⟨_, by rw [eg, i₀, mul_assoc]⟩)
  obtain ⟨e, S, c, pl, si⟩ := pn p Y _ g x U.isOpen s E α ca cj kw (by omega)
  obtain ⟨⟨b, la⟩, ⟨b', rk⟩, ⟨_, nd⟩, _, sd⟩ := And.intro (la p Y _ g x U.isOpen s e S c pl) (And.intro (rk p Y _ g x U.isOpen s e S c pl) (And.intro (nd p Y _ g x U.isOpen s e S c pl) (sd p Y _ g x U.isOpen s e S c pl)))
  obtain ⟨n, en⟩ : ∃ n, n = b + b' + b := ⟨_, rfl⟩
  obtain ⟨O, r, le, sr, m, -, i⟩ := exists_level_quotient_index_eq pl.1 pl.2.1 n
  obtain ⟨_, r', -, -, m', i', -⟩ := exists_level_quotient_index_eq pl.1 pl.2.1 (n - b)
  obtain ⟨g', x', s'⟩ := sy O
  obtain ⟨-, eg', bj, ex⟩ := ta p Y _ _ _ O.isOpen s'
  let ι : O.toSubgroup →* U.toSubgroup := Subgroup.inclusion le
  obtain ⟨h, τ, ct, st, kt, -⟩ := ex {l | ∃ ψ : _ →* ℂ_[p], O.toSubgroup.subgroupOf _ ≤ ψ.ker ∧ Gd S c ψ ∧ ∃ d ∈ ContinuousTwistedCocycles ψ, l = d ∘ ι} (by
    rintro _ ⟨ψ, a, -, d, o, rfl⟩
    exact mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.comp (continuous_inclusion le), fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2, show ψ (ι u) = 1 from a u.2]⟩)
  have lo : Lo e S c n τ := ⟨le, fun y => (m y).1.trans (m y).2, ct, st, fun y z o => (Subtype.ext o : z = ι y) ▸ (kt y).trans ⟨fun t ψ a b d q => t _ ⟨ψ, a, b, d, q, rfl⟩, by rintro t _ ⟨ψ, a, b, d, q, rfl⟩; exact t ψ a b d q⟩⟩
  have mv : ∀ j : U.toSubgroup →* U.toSubgroup, Continuous j → (∀ y, (j y * y⁻¹).1 ∈ O) → ∀ y z : O.toSubgroup, (j (ι y)).1 = z → τ y = 1 → τ z = 1 := fun j a b y z u v => (lo.2.2.2.2 z _ u).2 fun ψ f q d o =>
    (lo.2.2.2.2 y (ι y) rfl).1 v ψ f q (d ∘ j) (mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 o).1.comp a, fun u v => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2, show ψ (j u) = ψ u by rw [← inv_mul_cancel_right (j u) u, map_mul, f (b u), one_mul]]⟩)
  obtain ⟨G, dc, hG⟩ := exists_subgroup_mem_of_conj_stable ca cj kw fu ct st ((eventually_mul_inv_mem_openSubgroup ca O).mono fun a b y z u => let ⟨j, d, f⟩ := exists_continuous_restrict_openSubgroup ca (U := U) fun y m => by simpa using mul_mem (le (b y)) m
    mv j d (fun y => by simpa [f] using b y) y z ((f _).trans u.symm))
  choose ε hε using fun u => cj ⟨u, rfl⟩
  have cv : ∀ (v : U.toSubgroup) (y : O.toSubgroup), ∃ z : O.toSubgroup, z = v.1 * y * v.1⁻¹ ∧ (τ y = 1 → τ z = 1) := fun v y => ⟨⟨_, (m (v * ι y * v⁻¹)).1.2 (by simpa using (m (ι y)).1.1 y.2)⟩, rfl,
    mv (MulAut.conj v).toMonoidHom (IsTopologicalGroup.continuous_conj v) (fun y => (m _).1.2 (by simp)) _ _ rfl⟩
  let γ := fun u : U.toSubgroup => (⟨ε u, hG _ u (hε u) (by rintro _ (rfl | rfl); exacts [cv u, cv u⁻¹])⟩ : G.toSubgroup)
  replace rk : 2 * g' ≤ h + b' * p ^ n := rk n _ g' h x' τ lo s'
  have n1 : b' * p ^ n < (p ^ (n - b)) ^ 2 := by
    rw [← pow_mul, show (n - b) * 2 = b' + n by omega, pow_add]; exact mul_lt_mul_of_pos_right (Nat.lt_pow_self hp.out.one_lt) (pow_pos hp.out.pos n)
  have n2 : (k + 7) * (b' * p ^ n + 1) ≤ g' - 1 := by
    rw [eg', i, mul_assoc, mul_comm (_ ^ 2)]; exact Nat.mul_le_mul (eg ▸ g7) (n1.trans_le (Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.out.pos (n.sub_le b)) 2))
  generalize b' * p ^ n = v at rk n1 n2
  replace n2 : k + 7 + 7 * v ≤ g' - 1 := by nlinarith
  have gw := simple_on_open_subgroups_of_no_stable_module ca cj kw fu ls dc eg' (by omega) (by nlinarith [show 13 * (g' - 1) ≤ 7 * (h - 2) by omega]) fun W X φ f q o => by
    subst f
    have t : ∀ y, X.τ y = τ (φ y) := fun y => (o y).1
    have a : ∀ u y, (φ (X.α (γ u) y) : Y.Q) = u * φ y * u.1⁻¹ := fun u y => ((o y).2 _).trans (by rw [hε]; rfl)
    have ex : ∀ {k k' : MulAut X.U.Q}, (∀ y, (φ (k y) : Y.Q) = φ (k' y)) → k = k' := fun o => MulEquiv.ext fun y => φ.injective (Subtype.ext (o y))
    refine np p _ W X _ (r'.ker.map r) (γ ∘ surjInv sr) (by omega) (by rw [Subgroup.index_map_eq _ sr fun y u => (m' y).2.2 fun i => (pow_dvd_pow _ (n.sub_le b)).trans ((m y).2.1 u i), i']; omega) (fun l u w => ?_)
      (fun u w => ⟨φ.symm ⟨_, (m ((surjInv sr u * surjInv sr w)⁻¹ * surjInv sr (u * w))).1.2 (by simp [surjInv_eq])⟩, ex fun y => by simp [a, mul_assoc]⟩) fun u w => ?_
    · refine φ.symm.surjective.injective_comp_right (nd n _ _ _ (φ ∘ X.x) τ lo (X.ok.2.2.2.2.2.1 ▸ sf_comp_continuousMulEquiv φ X.U.sf) (l ∘ φ.symm) ⟨mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 u.1).1.comp φ.symm.continuous, by simp [(mem_Zc_iff_continuous_cocycle.1 u.1).2]⟩, fun y z => u.2 _ (by simpa [t])⟩ fun j z => ?_)
      simpa [comp_def] using w (j ∘ φ) ⟨mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 z.1).1.comp φ.continuous, by simp [(mem_Zc_iff_continuous_cocycle.1 z.1).2]⟩, fun y f => z.2 _ (t y ▸ f)⟩
    obtain ⟨ξ, a1, a2⟩ := la n _ g' _ x' τ lo s' (surjInv sr u) fun z => w ⟨_, (m' _).2.2 z, surjInv_eq sr u⟩
    refine ⟨ξ, n, φ.symm ⟨_, (lo.2.1 (surjInv sr u ^ p ^ n)).2 (by simp)⟩, ex fun y => by rw [← map_pow, (o y).2]; simp [γ, hε]; rw [← map_pow]; rfl, (toAdd.surjective.comp X.ok.2.2.1).forall.2 fun y => ?_, by simpa [t] using a2 _ rfl⟩
    rw [Function.comp_apply, Function.comp_apply, ← (X.ok.2.2.2.1 y).2, t, t, a1 _ _ (a _ y)]
  obtain ⟨S', d, T, t, f⟩ := fl p Y E α ca cj kw G O h τ (by omega) dc
  refine ⟨O, le.trans l₀, fun y y' => ?_⟩
  obtain ⟨L, fi, o⟩ := ge p h k T (τ y).toAdd (τ y').toAdd (by omega) fun B u => le_trans (by omega) (sd n _ g' h x' τ lo s' E α ca cj (fun ψ q => si ψ ((IsLocallyConstant.iff_eventually_eq _).2 fun y =>
    ((continuous_subtype_val.comp (continuous_id.mul continuous_const (g := fun _ => y⁻¹))).continuousAt.eventually_mem (O.isOpen.mem_nhds (by simp))).mono fun z w => by rw [← inv_mul_cancel_right z y, map_mul, q.1 w, one_mul])
      (fun y w => q.1 ((lo.2.1 y).2 (by simp [show e y = 1 from w]))) q.2) B (by rintro rfl; exact (t _ u).2.2 gw) (t B u).2.1)
  obtain ⟨S, c, q⟩ := exists_gd_imp_of_ker_le st (fun ψ c => (bj ψ c).1.injOn) fi f
  exact ⟨L.toAddMonoidHom.toMultiplicative.comp τ, S, c, continuous_ofAdd.comp (L.continuous_on_pi.comp (continuous_toAdd.comp ct)), fi.1.comp st, o.1, o.2, fun ψ a b u w => q ψ a b ⟨u, w⟩⟩
end ProPGrothendieck.MonodromyTensorLemmas.P
