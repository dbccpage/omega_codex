import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.Limits
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.ContourIntegrals.Runge
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
open C.Rec Loc IteratedIntegrals
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Model 𝔈 K} {Λ : Legs F} {J : Type} [LinearOrder J] [Fintype J]
open SheetPushforward (thin tubeFn)
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ_[p] H] [IsUltrametricDist H] (G : Gauge Λ J H) {s : ℝ} {Φ : Node Λ J → ℂ_[p]}
attribute [local irreducible] Pt.nullForms Pt.analyticForms Pt.smallForms AlexanderSpanierCochain₃.loc

theorem per_ne (σ τ) : Λ.per σ τ ≠ 0 := by
  unfold Legs.per; split_ifs with h
  · exact mul_ne_zero (by simp [Λ.c_ne, (Fact.out : p.Prime).ne_zero]) (Finset.prod_ne_zero_iff.2 fun _ h => norm_pos_iff.1 (SheetPushforward.norm_l_pos (Finset.ne_of_mem_erase h).symm))
  · exact inv_ne_zero (norm_pos_iff.1 (SheetPushforward.norm_l_pos h))
theorem germ_sub {R : Type} [CommRing R] [Algebra ℂ_[p] R] {x : Pt p R} {α β : AlexanderSpanierDeRhamCochain p R} {q : ℂ_[p]} (e : Wall.germ x α = q • Wall.germ x β) (f E) (P : ℂ_[p]) :
    Wall.germ x (AlexanderSpanierDeRhamCochain.fn f * β - P • (AlexanderSpanierDeRhamCochain.fn E * α)) = Wall.germ x (AlexanderSpanierDeRhamCochain.fn (f - q • P • E) * β) := by
  simp only [map_sub, map_mul, map_smul, e, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
theorem tendsto_half : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable (Λ) in
theorem germ_gamma (σ) {ϑ : Kˣ →ₜ* ℂ_[p]ˣ} (hϑ : IsLocallyConstant ϑ) : ∀ᶠ R in 𝓝[>] 0, ∀ r ≤ R, ∀ z ∈ spec _,
    AlexanderSpanierDeRhamCochain.gamma Λ σ (unitFn ϑ) r - (thin Λ σ (.Iic r)).indicator (tubeFn Λ σ (unitFn ϑ)) z • AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.ind (tubes Λ r)) ∈ deRhamComplex.null z := by
  filter_upwards [eventually_thin Λ, nhdsWithin_le_nhds (SheetPushforward.tubeFn_out Λ σ hϑ), nhdsWithin_le_nhds (SheetPushforward.thin_shrink Λ σ
    (P := fun z => ∀ᶠ y in 𝓝 z, tubeFn Λ σ (unitFn ϑ) y = tubeFn Λ σ (unitFn ϑ) z) fun k _ =>
      (SheetPushforward.tubeFn_near Λ σ hϑ k).eventually_nhds.mono fun _ h => h.mono fun _ e => e.trans h.self_of_nhds.symm)] with R T out inn r l z hz
  rw [← Wall.germ_eq, SheetPushforward.gamma_eq, map_mul, map_smul]
  by_cases m : z ∈ thin Λ σ (.Iic r)
  · rw [Set.indicator_of_mem m, Wall.germ_const (inn z (SheetPushforward.thin_mono (Set.Iic_subset_Iic.2 l) m)), smul_one_mul,
      Wall.germ_D (Wall.germ_ind (B := {y | y (lE Λ σ) ≤ r}) (T.inside l m)), AlexanderSpanierDeRhamCochain.radialCocycle]
  rw [Set.indicator_of_notMem m, zero_smul]
  by_cases e : z (lE Λ σ) = r
  · rw [Wall.germ_const (out z hz (e.trans_le l) fun k => m (SheetPushforward.thin_of k e.le)), zero_smul, zero_mul]
  · rw [Wall.germ_eq_zero.2 (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne e), mul_zero]

variable (Λ) in
def radial₀ (ϑ : J → Kˣ →ₜ* ℂ_[p]ˣ) (σ : J → Emb p K) (w : Emb p K → ℤ) (o : J ↪ ℕ) (t : ℝ) : AlexanderSpanierDeRhamCochain p (Hol (LegDisc Λ J)) :=
  AlexanderSpanierDeRhamCochain.fn (∏ j, CylinderFunction.rename (legAt Λ j) (eigen Λ (σ j) w (t ^ (o j + 1) / 2))) * AlexanderSpanierDeRhamCochain.loops Λ ϑ σ o t

theorem val_eigen {x : Sp Λ J} (σ : J → Emb p K) (w : Emb p K → ℤ) {r : J → ℝ} (r0 : ∀ j, 0 < r j) (h : ∀ j τ, r j < leg x j (lE Λ τ)) :
    PerfectoidKunneth.Val x ((∏ j, ∏ τ, Λ.per (σ j) τ ^ (w τ).toNat) • ∏ j, CylinderFunction.rename (legAt Λ j) (eigen Λ (σ j) w (r j))) (x.ev (lw Λ J fun τ => (w τ).toNat))⁻¹ := by
  simp only [eigen, lw, map_prod, map_pow, map_smul, ← Finset.prod_smul, ← smul_pow, smul_inv_smul₀ (per_ne _ _), ← Finset.prod_inv_distrib, ← inv_pow]
  exact val_prod _ fun j => val_prod _ fun τ => val_pow _ (PerfectoidKunneth.Val.inv (a := legAt Λ j (lE Λ τ)) (r0 j) (h j τ))

theorem isInt_root (h : IsInt s Φ) {ω ω' : Node Λ J} (par : ω'.par = ω.par) (y : ω'.y = ω.y) (u : ∀ j, ω'.u j = ω.u j ∨ ω.par j = none ∧ ‖ω'.u j‖ = ‖ω.u j‖) : Φ ω' = Φ ω := by
  have b : IsBox {pt ω} := ⟨isCompact_singleton, Set.singleton_subset_iff.2 (pt_mem ω), by rintro _ rfl j σ; rw [l_pt]; exact norm_ne_zero_iff.2 (ω.ne j σ)⟩
  refine eq_of_forall_dist_le fun ε ε0 => ?_
  obtain ⟨r, m, l⟩ := (b.near.and (Ioo_mem_nhdsGT ε0)).exists
  replace m := (eventually_comap.1 (m _ rfl)).self_of_nhds ω rfl
  obtain ⟨f, hf, n⟩ := h r l.1
  have e : f ω' = f ω := LinearMap.eqOn_span (f := LinearMap.proj (R := ℂ_[p]) (φ := fun _ => ℂ_[p]) ω') (g := .proj ω) (by
    rintro _ ⟨Ψ, f, n, c, rfl⟩
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases u j with e | ⟨e, k⟩
    · rw [par, y, e]
    · rw [par, y, e, (c j).root _ _ k]) hf
  simpa [e, dist_eq_norm] using (Ser.add_le' (n ω' fun j => y ▸ m j) ((norm_sub_rev _ _).trans_le (n ω m))).trans l.2.le

variable {ϑ : J → Kˣ →ₜ* ℂ_[p]ˣ} (hϑ : ∀ j, IsLocallyConstant (ϑ j))
include hϑ
theorem loops_deg (σ o t) : AlexanderSpanierDeRhamCochain.loops Λ ϑ σ o t ∈ deRhamComplex.deg (Fintype.card J) := by
  rw [AlexanderSpanierDeRhamCochain.loops, AlexanderSpanierDeRhamCochain.prod, Fintype.card, ← Finset.length_toList]
  induction (Finset.univ (α := J)).toList with
  | nil => exact (Wall.one_cocycle (Z := ∅)).1.deg
  | cons j L ih =>
    rw [List.map_cons, List.prod_cons, SheetPushforward.gamma_eq, show ((j :: L).length : ℤ) = 0 + 1 + L.length by simp [add_comm]]
    exact AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_map (AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_step (SheetPushforward.isTube Λ _ (hϑ j)).finite) (AlexanderSpanierDeRhamCochain.cocycle_rim (Z := ∅) _ _).deg)) ih

theorem Gauge.exists_radial {σ g} (hg : Runge ϑ σ g) (w : Emb p K → ℤ) (o : J ↪ ℕ) : ∃ R : H,
    Tendsto (fun n => G.int (g n) (lw Λ J fun τ => (w τ).toNat) fun j => uc K (ins o j)) atTop (𝓝 ((∏ j, ∏ τ, Λ.per (σ j) τ ^ (w τ).toNat) • R)) ∧
    ∀ᶠ t in 𝓝[>] 0, (fun _ => radial₀ Λ ϑ σ w o t) ∈ G.fin ∧ (G.cl fun _ => radial₀ Λ ϑ σ w o t) = R := by
  set P := ∏ j, ∏ τ, Λ.per (σ j) τ ^ (w τ).toNat
  set d := lw Λ J fun τ => (w τ).toNat
  have hd : Den d := limit_integral_aux_condition _
  have P0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (per_ne _ _)
  suffices h : ∀ᶠ t in 𝓝[>] 0, (fun _ => radial₀ Λ ϑ σ w o t) ∈ G.fin ∧ Tendsto (fun n => G.int (g n) d fun j => uc K (ins o j)) atTop (𝓝 (P • G.cl fun _ => radial₀ Λ ϑ σ w o t)) by
    obtain ⟨t, -, l⟩ := h.exists
    exact ⟨_, l, h.mono fun _ k => ⟨k.1, P0.isUnit.smul_left_cancel.1 (tendsto_nhds_unique k.2 l)⟩⟩
  filter_upwards [hg, eventually_thin Λ, Ioo_mem_nhdsGT one_pos, eventually_all.2 fun j => germ_gamma Λ (σ j) (hϑ j), nhdsWithin_le_nhds
    (eventually_all.2 fun σ => eventually_all.2 fun τ => eventually_all.2 fun ne : τ ≠ σ => eventually_lt_nhds (SheetPushforward.norm_l_pos (Λ := Λ) ne))] with t hg T ht gm per
  have l (j) : t ^ (o j + 1) ≤ t := pow_le_of_le_one ht.1.le ht.2.le (Nat.succ_ne_zero _)
  let ρ (j) : Sp Λ J → ℂ_[p] := {x | leg x j ∈ tubes Λ (t ^ (o j + 1))}.indicator 1
  have f : Flag True _ ρ := T.flag ht o
  obtain ⟨c, c0, wt⟩ := G.exists_wt f.isBox (1 ^ Fintype.card J)
  obtain ⟨m, m0, lo⟩ := f.isBox.low hd
  have key (n : ℕ) := G.le_beta (B := 2⁻¹ ^ n / m) (φ := (fun ε => AlexanderSpanierDeRhamCochain.fn (fr (g n) d ε) * beta ρ) - P • fun _ => radial₀ Λ ϑ σ w o t) f zero_le_one
    (fun _ _ => (norm_indicator_le_norm_self _ _).trans norm_one.le) c0 wt (by positivity)
    (fun _ => sub_mem (deg_fn_mul _ (beta_deg fun j => (f j).fin)) (AlexanderSpanierDeRhamCochain.deg_smul (deg_fn_mul _ (loops_deg hϑ σ o t)) P)) <| by
    filter_upwards [val_fr f.compact (f.isBox.den hd)] with ε v x hx
    let q := ∏ j, (thin Λ (σ j) (.Iic (t ^ (o j + 1)))).indicator (tubeFn Λ (σ j) (unitFn (ϑ j))) (leg x j)
    have e : Wall.germ x (AlexanderSpanierDeRhamCochain.loops Λ ϑ σ o t) = q • Wall.germ x (beta ρ) := germ_prod fun j => by
      have := AlexanderSpanierDeRhamCochain.null_map (gm j _ (l j) _ (leg_mem hx j))
      rwa [map_sub, map_smul, ← AlexanderSpanierDeRhamCochain.D_map, AlexanderSpanierDeRhamCochain.map_ind, ← Wall.germ_eq, map_smul] at this
    refine ⟨fr (g n) d ε - q • P • ∏ j, CylinderFunction.rename (legAt Λ j) (eigen Λ (σ j) w (t ^ (o j + 1) / 2)), germ_sub e _ _ P, fun k => ?_⟩
    choose τ hτ using fun j => T.of_sing (l j) hx (k.2 j)
    have th (j) : leg x j ∈ thin Λ (τ j) (.Iic (t ^ (o j + 1))) := SheetPushforward.thin_mono (by simp) (hτ j)
    have le := div_le_div₀ (by positivity) (hg τ x (fun j => SheetPushforward.thin_mono (Set.Iic_subset_Iic.2 (l j)) (th j)) n) m0 (lo x k).le
    rw [← x.norm_ev, ← x.norm_ev, ← norm_div, map_sub, sub_div, AlgHom.commutes] at le
    refine ⟨_, (v x k _).sub ?_, le⟩
    split_ifs with eq
    · subst eq
      rw [show q = tf ϑ τ x from Finset.prod_congr rfl fun j _ => Set.indicator_of_mem (th j) _, div_eq_mul_inv, ← Algebra.smul_def]
      refine val_smul _ (val_eigen τ w (fun j => half_pos (pow_pos ht.1 _)) fun j τ' => (half_lt_self (pow_pos ht.1 _)).trans_le ?_)
      rcases ne_or_eq τ' (τ j) with ne | rfl
      exacts [(l j).trans ((per _ _ ne).le.trans ((hτ j).2.1 _ ne).ge), Eq.ge (hτ j).2.2]
    · obtain ⟨j, ne⟩ := Function.ne_iff.1 eq
      rw [show q = 0 from Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem (fun k => ne (T.eq (l j) (th j) k)) _), zero_smul, map_zero, zero_div]
      exact .zero
  refine ⟨(G.fin.smul_mem_iff P0).1 ((G.fin.sub_mem_iff_right ?_).1 (key 0).1), tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (g := fun n => c * (2⁻¹ ^ n / m)) (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using (tendsto_half.div_const m).const_mul c))⟩
  · obtain ⟨N, N1, up⟩ := (f.compact.bddAbove_image (Pt.continuous_val (g 0)).continuousOn).exists_ge 1
    refine (G.le_beta (B := N / m) f zero_le_one (fun _ _ => (norm_indicator_le_norm_self _ _).trans norm_one.le) c0 wt (by positivity)
      (fun _ => deg_fn_mul _ (beta_deg fun j => (f j).fin)) ((val_fr f.compact (f.isBox.den hd)).mono fun ε v x _ => ⟨_, rfl, fun k => ⟨_, v x k _, ?_⟩⟩)).1
    rw [norm_div, x.norm_ev, x.norm_ev]; exact div_le_div₀ (by positivity) (up _ ⟨x, k, rfl⟩) m0 (lo x k).le
  · rw [G.int_flag one_half_pos (fun j => (on_unitCircle ⟨one_half_pos, one_half_lt_one⟩ _).1) f hd, G.pair_eq, ← G.cl.map_smul, ← G.cl.map_sub]; exact (key n).2

theorem uniform (h : IsInt s Φ) (par σ) (a : ℂ_[p]) (N : ℕ) (O : ∀ γ : J → Kˣ, (∀ j, ‖(γ j : K)‖ = 1) →
    (fun ω => Φ ω - a * ∏ j, (ϑ j (γ j) : ℂ_[p])⁻¹) =O[near Λ par σ γ] fun ω => ‖fun j => Λ.l (σ j) (ω.y j)‖ ^ (N + 1)) :
    ∀ᶠ r in 𝓝[>] 0, ∀ ω : Node Λ J, ω.par = par → (∀ j, ‖ω.u j‖ = 1) → (∀ j, leg (pt ω) j ∈ thin Λ (σ j) (.Iic r)) → ‖Φ ω - a * tf ϑ σ (pt ω)‖ ≤ r ^ N := by
  rcases isEmpty_or_nonempty (Node Λ J) with _ | _
  · exact .of_forall fun _ => isEmptyElim
  refine mem_iff_ultrafilter.2 fun U le => by_contra fun n => ?_
  replace n := Ultrafilter.eventually_not.2 n
  simp only [not_forall, exists_prop, not_le] at n
  obtain ⟨ω, n⟩ := n.choice
  simp only [eventually_and, eventually_all, pt, tf, leg_cpt] at n
  obtain ⟨hp, hu, ht, bad⟩ := n
  have r0 : Tendsto id (U : Filter ℝ) (𝓝 0) := le.trans nhdsWithin_le_nhds
  have lim (j) : ∃ γ : Kˣ, ‖(γ : K)‖ = 1 ∧ Tendsto (fun r => cpt Λ.B1.D ((ω r).y j)) U (𝓝 (cpt _ ((γ : K) • Λ.t (σ j)))) := by
    obtain ⟨z, m, (t : Tendsto _ _ _)⟩ := (SheetPushforward.isCompact_thin Λ (σ j) isClosed_univ).ultrafilter_le_nhds' (U.map fun r => cpt Λ.B1.D ((ω r).y j))
      ((ht j).mono fun _ m => SheetPushforward.thin_of m (Set.mem_univ _))
    obtain ⟨k, rfl⟩ := SheetPushforward.exists_cpt (σ := σ j) (SheetPushforward.thin_spec m) ((z.nonneg _).antisymm'
      (le_of_tendsto_of_tendsto (((Pt.continuous_val _).tendsto z).comp t) r0 ((ht j).mono fun _ m => m.2.2)))
    exact ⟨(SheetPushforward.isUnit_of (SheetPushforward.unit_of_cpt m)).unit, SheetPushforward.unit_of_cpt m, t⟩
  choose γ γ1 lim using lim
  have ev (j) {f} (hf : f ∈ Λ.B1.D.hol) : Tendsto (fun r => f ((ω r).y j)) U (𝓝 (f ((γ j : K) • Λ.t (σ j)))) := tendsto_iff_norm_sub_tendsto_zero.2 <| by
    simpa [Function.comp_def, cpt, Hol.ev_mk hf] using ((Pt.continuous_val (Hol.mk Λ.B1.D f - algebraMap ℂ_[p] _ (f ((γ j : K) • Λ.t (σ j))))).tendsto _).comp (lim j)
  let ω' (r) : Node Λ J := ⟨(ω r).par, fun j => if (ω r).par j = none then γ j else (ω r).u j, (ω r).y, (ω r).ne, (ω r).lt, fun j i e => by
    simpa only [e, reduceCtorEq, if_false] using (ω r).eq j i e⟩
  have t : Tendsto ω' U (near Λ par σ γ) := by
    refine tendsto_inf.2 ⟨tendsto_principal.2 hp, tendsto_iInf.2 fun j => tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩⟩
    swap
    · rw [← Λ.B1.rad_zero, ← sub_self ((γ j : K) • Λ.t (σ j))]
      exact (tendsto_pi_nhds.2 fun i => ev j (PerfectoidCovers.mor_sub Disc.isMor_id (PerfectoidCovers.mor_const ((γ j : K) • Λ.t (σ j))) i 1)).norm
    rcases e : par j with _ | i
    · exact tendsto_const_nhds.congr' (hp.mono fun r k => by simp [ω', k, e])
    obtain ⟨v, v1, (t : Tendsto _ _ _)⟩ := (isCompact_sphere (0 : K) 1).ultrafilter_le_nhds' (U.map fun r => (ω r).u j) ((hu j).mono fun _ => mem_sphere_zero_iff_norm.2)
    have E (τ) : cEmb τ (γ j : K) * Λ.l τ (Λ.t (σ j)) = cEmb τ (v * γ i) * Λ.l τ (Λ.t (σ i)) := by
      rw [map_mul, mul_assoc, ← SheetPushforward.l_smul, ← SheetPushforward.l_smul]
      have m : Λ.l τ ∈ Λ.B1.D.hol := by simpa using Hol.mem _ (lE Λ τ)
      refine tendsto_nhds_unique_of_eventuallyEq (ev j m) ((((cEmb τ).toLinearMap.continuous_of_finiteDimensional.tendsto v).comp t).mul (ev i m)) ?_
      filter_upwards [hp, hu j] with r k u
      rw [(ω r).eq j i (k ▸ e) (SheetPushforward.isUnit_of u).ne_zero, SheetPushforward.l_smul]; rfl
    have z {σ τ} : Λ.l τ (Λ.t σ) = 0 ↔ τ = σ := by rw [← endValue_eq_zero_iff (Λ := Λ), l_cpt, norm_eq_zero]
    have eq : σ i = σ j := z.1 ((mul_eq_zero.1 ((E _).trans (by rw [z.2 rfl, mul_zero]))).resolve_left ((map_ne_zero _).2 (γ j).ne_zero))
    obtain ⟨τ, ne⟩ := SheetPushforward.exists_other F (σ j)
    rw [eq] at E
    rw [Units.val_div_eq_div_val, Option.elim, (cEmb τ).injective (mul_right_cancel₀ (mt z.1 ne) (E τ)), mul_div_cancel_right₀ _ (γ i).ne_zero]
    exact t.congr' (hp.mono fun r k => by simp [ω', k, e])
  have b : (fun r => ‖fun j => Λ.l (σ j) ((ω r).y j)‖) =O[U] id := .of_bound' <| (eventually_all.2 ht).mono fun r m =>
    (norm_norm _).trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => (l_cpt _ _).ge.trans (le_trans (m j).2.2 (le_abs_self r)))
  obtain ⟨r, l, bad, (pos : 0 < r), e⟩ := (((((O γ γ1).comp_tendsto t).trans (b.pow _)).trans_isLittleO
    ((Asymptotics.isLittleO_pow_pow N.lt_succ_self).comp_tendsto r0)).eventuallyLE.and (bad.and (Eventually.and (le self_mem_nhdsWithin)
      (eventually_all.2 fun j => (hu j).and ((lim j).eventually (SheetPushforward.tubeFn_near Λ _ (hϑ j) _)))))).exists
  have u (j) : ext0 (unitFn (ϑ j)) (γ j).1 = (ϑ j (γ j) : ℂ_[p])⁻¹ :=
    Eq.trans (b := unitFn (ϑ j) (γ j)) (by simp [ext0, Units.val_injective.extend_apply]) (if_pos (γ1 j))
  have q : Φ (ω' r) = Φ (ω r) := isInt_root h rfl rfl fun j => (em ((ω r).par j = none)).symm.imp (fun k => if_neg k)
    fun k => ⟨k, (congrArg norm (if_pos k)).trans ((γ1 j).trans (e j).1.symm)⟩
  exact bad.not_ge (by simpa only [(e _).2, u, Function.comp_apply, q, id, norm_pow, Real.norm_of_nonneg pos.le] using l)

open Classical in
theorem Gauge.tendsto_residue {g : (J → Emb p K) → ℕ → _} (hg : ∀ σ, Runge ϑ σ (g σ)) {s'} (h : IsInt s' Φ) (hs : s ∈ Set.Ioo 0 1) {w v}
    (hv : (fun ω => Φ ω / Hol.ev _ ω.y (lw Λ J w), v) ∈ G.has s {u | ‖u‖ = 1}) (a : (J → Option J) → (J → Emb p K) → ℂ_[p])
    (O : ∀ par σ (γ : J → Kˣ), (∀ j, ‖(γ j : K)‖ = 1) → (fun ω => Φ ω - a par σ * ∏ j, (ϑ j (γ j) : ℂ_[p])⁻¹) =O[near Λ par σ γ]
      fun ω => ‖fun j => Λ.l (σ j) (ω.y j)‖ ^ ((2 * Fintype.card J + 1) * ((∑ τ, w τ) * Fintype.card J) + 1 + 1)) :
    Tendsto (fun n => ∑ σ, ∑ par with ∀ j i, par j = some i → i < j, a par σ • G.int (g σ n) (lw Λ J w) fun j => uc K (Pi.single (par j) 1)) atTop (𝓝 v) := by
  obtain ⟨c, c0, wt⟩ := G.exists_wt' (isCompact_tame (fun j => isClosed_leg (r := 1) (j := j)) fun _ => tame_tubes) (fun x m => (mem_legged m.1).2 fun j => by
    obtain ⟨σ, t⟩ := (mem_tubes (leg_mem m.1 j)).1 (m.2 j)
    obtain ⟨τ, ne⟩ := SheetPushforward.exists_other F σ
    exact size_pos (leg_mem m.1 j) ((t.2.1 τ ne).trans_ne (SheetPushforward.norm_l_pos ne).ne')) 1
  refine Metric.tendsto_nhds.2 fun ε ε0 => (eventually_const (f := 𝓝[>] (0 : ℝ))).1 ?_
  have sq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 0) (𝓝[>] 0) := ((continuous_pow 2).tendsto' 0 0 (by simp)).inf (tendsto_principal_principal.2 fun r (h : 0 < r) => pow_pos h 2)
  filter_upwards [sq.eventually (carries_thin Λ J hs), eventually_thin Λ, Ioo_mem_nhdsGT one_pos, eventually_all.2 hg,
    eventually_all.2 fun par => eventually_all.2 fun σ => uniform hϑ h par σ _ _ (O par σ),
    nhdsWithin_le_nhds ((Continuous.tendsto' (f := fun r : ℝ => c * (2 * r)) (by fun_prop) 0 0 (by simp)).eventually_lt_const ε0)] with r ⟨C, car, D⟩ T ⟨r0, r1⟩ hg un lt
  set M := (2 * Fintype.card J + 1) * ((∑ τ, w τ) * Fintype.card J)
  filter_upwards [eventually_all.2 fun par => eventually_all.2 fun σ => (tendsto_half.const_mul ‖a par σ‖).eventually_le_const ((mul_zero _).trans_lt (pow_pos r0 (M + 1)))] with n hn
  have r2 : r ^ 2 < r := pow_lt_self_of_lt_one₀ r0 r1 one_lt_two
  have le := G.has_le hs.1 car c0 (fun x m => wt x ⟨car.le m, fun j => (mem_tubes (leg_mem (car.le m) j)).2 ((D x m j).1.imp fun _ k =>
    SheetPushforward.thin_mono (Set.Iic_subset_Iic.2 (r2.trans r1).le) k)⟩) r0 (Submodule.sub_mem _ hv (G.pres_has (Submodule.sum_mem _ (t := .univ) fun σ _ =>
      Submodule.sum_mem _ (t := {par : J → Option J | ∀ j i, par j = some i → i < j}) fun par _ =>
        Submodule.smul_mem _ (a par σ) (G.mem_pres (g σ n) (limit_integral_aux_condition w) fun j => on_unitCircle hs (Pi.single (par j) 1)))))
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] at le
  rw [dist_eq_norm']
  refine (le fun x m => ?_).trans_lt lt
  choose τ hτ using fun j => (D x m j).1
  have nr (j) : ∀ᶠ y in 𝓝 x, (leg y j ∈ tb Λ (τ j) ∧ leg y j (lE Λ (τ j)) ≤ r) ∧ ∀ τ, r ^ (2 * Fintype.card J + 1) ≤ leg y j (lE Λ τ) :=
    ((near_leg (T.near _ _ (SheetPushforward.thin_mono (Set.Iic_subset_Iic.2 r2.le) (hτ j)))).and (((continuous_leg j _).tendsto x).eventually_le_const (lt_of_le_of_lt (hτ j).2.2 r2))).and <|
      eventually_all.2 fun τ => ((continuous_leg j _).tendsto x).eventually_const_le (lt_of_lt_of_le (by
        rw [← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ r0 r1 (by have := rk_lt j; omega)) ((D x m j).2 τ))
  filter_upwards [(eventually_all.2 nr).comap pt] with ω k (u : ∀ j, ‖ω.u j‖ = 1)
  have th (j) := (mem_thin (leg_mem (pt_mem ω) j) (I := .Iic r)).2 (k j).1
  have e (par : J → Option J) : ∏ j, uc K (Pi.single (par j) 1) (ω.par j) (ω.u j) = if ω.par = par then 1 else 0 := by
    simp only [unitCircle_apply, u, if_true, Pi.single_apply, Fintype.prod_boole, funext_iff]
  simp only [value, e, ite_mul, one_mul, zero_mul, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and, if_pos ω.lt]
  simp only [← mul_div_assoc, ← Finset.sum_div, ← sub_div, norm_div]
  refine (div_le_div₀ (pow_pos r0 (M + 1)).le ?_ (pow_pos r0 M) ((pow_mul _ _ _).trans_le (pow_le_lw (by positivity) (fun j => (k j).2) w))).trans_eq
    (by rw [pow_succ, mul_div_cancel_left₀ _ (pow_pos r0 M).ne'])
  have b := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (pow_pos r0 _).le fun σ _ =>
    (norm_mul_le_of_le (a₂ := Hol.ev _ ω.y (g σ n - _)) (le_refl ‖a ω.par σ‖) (hg σ τ _ th n)).trans (hn _ _)
  simp only [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at b
  simpa only [sub_add_sub_cancel] using Ser.add_le' (un _ τ ω rfl u th) ((norm_sub_rev _ _).trans_le b)
end ArtinSoluble.L.BerkovichSpaces.ContourIntegrals
