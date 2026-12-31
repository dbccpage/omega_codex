import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.OneVariableEstimates
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.JacquetModules
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.MultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Statement02
section
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.Ja
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer.LB
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
variable {x : Pt} {n d j : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {s t : ℝ}
  {σ : Rp (GLv (Fin d) x.v)} {τ τ' : Rp (GLv ι x.v)}
def Tw (σ : Rp (GLv (Fin d) x.v)) (τ : Rp (GLv ι x.v)) (s : ℝ) : Prop := τ.Good ∧ ∃ (e : ι ≃ Fin d) (T : τ.Y ≃ₗ[ℂ] σ.Y),
  ∀ g y, T (τ.π g y) = (‖g.val.det‖ : ℂ) ^ (s : ℂ) • σ.π (rx e g) (T y)
theorem tw_tw (g : σ.Good) (e : ι ≃ Fin d) (s : ℝ) : Tw σ ((reidx e σ).tw s) s :=
  ⟨good_tw (good_reidx e g) _, e, .refl _ _, fun _ _ => rfl⟩
theorem Tw.rx (h : Tw σ τ s) (f : ι' ≃ ι) : Tw σ (reidx f τ) s := by
  obtain ⟨g, e, T, h⟩ := h
  exact ⟨good_reidx f g, f.trans e, T, fun a y => (h (Lc.rx f a) y).trans (by rw [det_reindexGL₂]; rfl)⟩
theorem Tw.card (h : Tw σ τ s) : Fintype.card ι = d := let ⟨_, e, _⟩ := h; (Fintype.card_congr e).trans (Fintype.card_fin d)
theorem Tw.iso (h : Tw σ τ s) (h' : Tw σ τ' s) : AutomorphicRepresentationsGL.IsIsomorphicRep τ τ' := by
  obtain ⟨-, e, T, h⟩ := h
  obtain ⟨-, e', T', h'⟩ := h'
  obtain ⟨V, hV⟩ : ∃ V : σ.Y ≃ₗ[ℂ] σ.Y, ∀ g y, V (σ.π (Lc.rx e g) y) = σ.π (Lc.rx e' g) (V y) := by
    obtain ⟨U, hU⟩ := WhittakerTypeLFactors.reindex_iso_reindex e'.symm e.symm (reidx e σ)
    refine ⟨U, fun g y => ?_⟩
    have := hU (Lc.rx e' g) y
    simp only [reidx_pi, rx_rx_symm] at this
    rwa [show Lc.rx e'.symm (Lc.rx e' g) = g from rx_rx_symm e'.symm g] at this
  refine ⟨T.trans (V.trans T'.symm), fun g y => T'.injective ?_⟩
  simp [h, h', hV]
theorem Tw.cusp (c : SC σ) (h : Tw σ τ s) : (glD x.v _).Cusp τ.π := fun μ _ k => eq_top_iff.2 fun y _ => by
  obtain ⟨-, e, T, h⟩ := h
  have := (cusp_fin c.2.2 (μ ∘ e.symm) trivial fun z => k fun a b _ => by simpa using z (e a) (e b) trivial).ge
    (Submodule.mem_top (x := T y))
  rw [← T.symm_apply_apply y]
  refine coinvariantsKer_le₂ (S := Submodule.comap T.symm.toLinearMap (cv τ.π (unipotentRadicalGL μ _))) (fun u hu ξ => ?_) this
  have m : Lc.rx e.symm u ∈ unipotentRadicalGL μ (AdelicSymplecticBasics.Fv _ x.v) := by
    have := (reindexGL_mem_radGL_iff (μ := μ) (g := u) e.symm).2 hu; exact this
  obtain ⟨ξ, rfl⟩ := T.surjective ξ
  have := h (Lc.rx e.symm u) ξ
  rw [rx_rx_symm, (mem_unipotentRadicalGL.1 m).det, norm_one, Complex.ofReal_one, Complex.one_cpow, one_smul] at this
  rw [Submodule.mem_comap, ← this, ← map_sub]
  simpa using action_sub_mem_coinvariantsKer (π := τ.π) m ξ
theorem Tw.ce (c : HasCentralExponent σ (d * t)) (h : Tw σ τ s) : HasCentralExponent τ (Fintype.card ι * (t + s)) := fun m => by
  have k := h.card
  obtain ⟨-, e, T, h⟩ := h
  obtain ⟨ω, a, b⟩ := c m
  refine ⟨(‖(tG x.v fun _ : ι => m).val.det‖ : ℂ) ^ (s : ℂ) * ω, LinearMap.ext fun y => T.injective ?_, ?_⟩
  · rw [h, show Lc.rx e (tG x.v fun _ => m) = _ from rx_tG_comp e fun _ => m, a]; simp [mul_smul]
  · rw [norm_mul, norm_norm_det_torus_cpow, b, ← Real.rpow_add (residueCard_pos₃ _), k]; congr 1; simp [k]; ring
def IsDescendingProductSub (σ : Rp (GLv (Fin d) x.v)) (ρ : Rp (GLv (Fin n) x.v)) (s : ℝ) : Prop := ρ.Good ∧ ∃ (γ : Blocks n)
  (τ : ∀ k, Rp (GLv (γ.B k) x.v)), (∀ k, Tw σ (τ k) (s + (γ.rho k).re / d)) ∧ Emb (ParabolicInducedSpace γ τ 0) ρ
theorem irr_le {H X X' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    {P : Submodule ℂ (H → X)} {P' : Submodule ℂ (H → X')} : EmbedsEquivariantly₂ P P' → P ≠ ⊥ → IrrFn P' → IrrFn P := by
  rintro ⟨S, a, b, c⟩ p0 i
  refine ⟨p0, fun I l r => or_iff_not_imp_left.2 fun i0 => l.antisymm fun f hf => ?_⟩
  have := (i.2 (I.map S) (by rintro _ ⟨f, p, rfl⟩; exact a f (l p)) (by rintro g _ ⟨f, p, rfl⟩; exact ⟨_, r g f p, c g f⟩)).resolve_left
    fun e => i0 (eq_bot_iff.2 fun f p => b f (l p) (e.le ⟨f, p, rfl⟩))
  obtain ⟨g, p, e⟩ := this.ge (a f hf)
  rwa [← sub_eq_zero.1 (b _ (sub_mem (l p) hf) (by rw [map_sub, e, sub_self]))]
theorem emb_le {H X X' : Type} [Group H] [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    {P : Submodule ℂ (H → X)} {P' : Submodule ℂ (H → X')} {ρ : Rp H} : Emb P ρ → EmbedsEquivariantly₂ P P' → Emb P' ρ :=
  fun ⟨T, a, b, c⟩ ⟨S, p, q, r⟩ => ⟨S ∘ₗ T, (injective_iff_map_eq_zero _).2 fun y e => a ((q _ (b y) e).trans (map_zero T).symm),
    fun y => p _ (b y), fun g y => by simp [c, r]⟩
variable (c : SC σ) (ce : HasCentralExponent σ (d * t))
include c ce
theorem desc {γ : Blocks n} {τ : ∀ k, Rp (GLv (γ.B k) x.v)} (h : ∀ k, Tw σ (τ k) (s + (γ.rho k).re / d)) : Desc τ d (t + s) :=
  ⟨c.1, fun k => (h k).card, fun k => ⟨(h k).1, (h k).cusp c⟩, fun k => by rw [add_assoc]; exact (h k).ce ce⟩
theorem IsDescendingProductSub.iso {ρ ρ' : Rp (GLv (Fin n) x.v)} : IsDescendingProductSub σ ρ s → IsDescendingProductSub σ ρ' s → AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  rintro ⟨g, γ, τ, h, E⟩ ⟨g', γ', τ', h', E'⟩
  obtain rfl := Un.eq (fun k => (h k).card) (fun k => (h' k).card) c.1
  obtain ⟨T, i, e⟩ := emb_X E
  obtain ⟨T', i', e'⟩ := emb_X (emb_le E' (ind_iso fun k => (h' k).iso (h k)))
  obtain ⟨_, ⟨⟨y, rfl⟩, y', p⟩, z⟩ := (Submodule.ne_bot_iff _).1 ((desc c ce h).inter (A := LinearMap.range T) (B := LinearMap.range T')
    (by rintro g _ ⟨y, rfl⟩; exact ⟨_, e g y trivial⟩) (by rintro g _ ⟨y, rfl⟩; exact ⟨_, e' g y trivial⟩)
    (fun z => let ⟨y, hy⟩ := @exists_ne _ g.2.1 0; hy (i ((z.le ⟨y, rfl⟩).trans (map_zero T).symm)))
    fun z => let ⟨y, hy⟩ := @exists_ne _ g'.2.1 0; hy (i' ((z.le ⟨y, rfl⟩).trans (map_zero T').symm)))
  refine BernsteinZelevinskyTheory.iso_of_embeddings_of_no_retraction g g' e e' i i' fun R hR => z ?_
  have := hR y (-y')
  rw [map_neg, p, add_neg_cancel, map_zero] at this
  rw [← this, map_zero]
theorem ex0 (hn : n = d * (0 + 1)) (s : ℝ) : ∃ ρ : Rp (GLv (Fin n) x.v), IsDescendingProductSub σ ρ s ∧ HasExponentFormula ρ d (t + s) ∧ Tw σ ρ s := by
  obtain rfl : n = d := by omega
  have h := tw_tw c.2.1 (.refl _) s
  obtain ⟨β, f, r, T, a, b⟩ := BernsteinZelevinskyTheory.one_blk c.1 h.1
  refine ⟨_, ⟨h.1, β, _, fun k => ?_, (BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).2 ⟨T, a, b.1⟩⟩,
    hc_cusp c.1 (h.cusp c) h.1 (by simpa using h.ce ce) _, h⟩
  rw [Un.rho fun k => (h.rx (f k)).card, show (β.r : ℝ) = 1 by simp [r], show (k : ℕ) = 0 by omega]
  simpa using h.rx (f k)
theorem mk (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (H : ∀ n, n = d * (j + 1) → ∀ s, ∃ ρ : Rp (GLv (Fin n) x.v), IsDescendingProductSub σ ρ s ∧ HasExponentFormula ρ d (t + s))
    (hn : n = d * (j + 2)) : ∃ (β γ : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v))
    (τ : ∀ i, Rp (GLv (γ.B i) x.v)), (∀ i, (π i).Good) ∧ EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace γ τ 0) ∧
      (∀ k, Tw σ (τ k) (s + (γ.rho k).re / d)) ∧
      ∀ ρ : Rp (GLv (Fin n) x.v), ρ.Good → Emb (ParabolicInducedSpace β π 0) ρ → ∀ (κ y : Fin n → ℤ) z, (∀ a b, κ a = κ b → y a = y b) →
        HasInvariantEigenfunctional ρ.π (unipotentRadicalGL κ _) (tG x.v y) z → ∃ a0, (ε = 1 → ‖z‖ = qv x.v ^ (-(GG d (t + s) κ y - HigherBlockSum κ a0 y))) ∧
          (ε = -1 → ‖z‖ = qv x.v ^ (-(GG d (t + s) κ y - Lo κ a0 y))) := by
  have d0 := c.1
  have d1 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  obtain ⟨β, b, e, cd, m⟩ := AutomorphicComparison.exists_blocks (n := n) ({(0, s + ε * (j + 1) / 2), (j, s - ε / 2)} : Multiset (ℕ × ℝ))
    (fun a => d * (a.1 + 1)) Prod.snd (fun _ _ => by positivity) (by simp [hn]; ring)
  have mem : ∀ a, a ∈ ∑ i, ({b i} : Multiset (ℕ × ℝ)) → ∃ i, a = b i := fun a h => by
    simpa [Multiset.mem_sum] using h
  obtain ⟨i1, h1⟩ := mem (0, s + ε * (j + 1) / 2) (e ▸ Multiset.mem_cons_self _ _)
  obtain ⟨i0, h0⟩ := mem (j, s - ε / 2) (e ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
  have s1 : (b i1).2 = s + ε * (j + 1) / 2 := by rw [← h1]
  have s0 : (b i0).2 = s - ε / 2 := by rw [← h0]
  have o1 : ε = 1 → i1 < i0 := fun k => not_le.1 fun l => by have := m l; simp only [s0, s1, k] at this; linarith
  have o2 : ε = -1 → i0 < i1 := fun k => not_le.1 fun l => by have := m l; simp only [s0, s1, k] at this; linarith
  have ne : i0 ≠ i1 := hε.elim (fun k => (o1 k).ne') fun k => (o2 k).ne
  have r2 : β.r = 2 := by simpa [Multiset.card_sum] using (congrArg Multiset.card e).symm
  have two : ∀ i, i = i0 ∨ i = i1 := fun i => by
    have := i.2; have := i0.2; have := i1.2; simp only [Fin.ext_iff, ne_eq] at *; omega
  have c1 := cd i1; have c0 := cd i0
  rw [← h1] at c1; rw [← h0] at c0
  have rh : ∀ i, (β.rho i).re = d * ((b i).2 - s) := fun i => by
    rcases hε with k | k
    · have := rho_two (o1 k) fun i => (two i).symm
      rcases two i with rfl | rfl <;> simp only [this, s0, s1, c0, c1, k] <;> push_cast <;> ring
    · have := rho_two (o2 k) two
      rcases two i with rfl | rfl <;> simp only [this, s0, s1, c0, c1, k] <;> push_cast <;> ring
  let o := fun i => monoEquivOfFin (β.B i) rfl
  have : ∀ i, ∃ ρ : Rp (GLv (Fin (Fintype.card (β.B i))) x.v), IsDescendingProductSub σ ρ (b i).2 ∧ HasExponentFormula ρ d (t + (b i).2) ∧
      (i = i1 → Tw σ ρ (b i).2) := fun i => by
    rcases two i with rfl | rfl
    · exact (H _ c0 _).imp fun _ h => ⟨h.1, h.2, fun e => absurd e ne⟩
    · exact (ex0 c ce c1 _).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩
  choose ρ a1 a2 a3 using this
  choose β' υ hυ E using fun i => (a1 i).2
  let π := fun i => reidx (o i).toEquiv.symm (ρ i)
  have gπ : ∀ i, (π i).Good := fun i => good_reidx _ (a1 i).1
  obtain ⟨γ, u, f, hr, L⟩ := stage' gπ o β' υ fun i => (WhittakerTypeLFactors.reindex_reindex_symm₂ (o i).toEquiv (ρ i)).symm ▸ E i
  have t1 := (a3 i1 rfl).rx (o i1).toEquiv.symm
  refine ⟨β, γ, π, _, gπ, L, fun k => ?_, fun ρ' g E κ y z hx q => ?_⟩
  · convert (hυ _ _).rx (f k) using 1
    rw [hr, Complex.add_re, rh]; field_simp; ring
  · refine (half (ε := ε) (c := t + s) gπ ne two (t1.cusp c) (by simpa using c1) d0 ?_
      (HasExponentFormula.hasExponentFormula_of_reindex (o i0).toEquiv ?_) g E hx q).imp fun a0 h => ⟨fun k => h.1 (o1 k) k, fun k => h.2 (o2 k) k⟩
    · convert t1.ce ce using 1
      rw [c1, hn, s1]; push_cast; ring
    · rw [WhittakerTypeLFactors.reindex_reindex_symm₂, add_sub_assoc, ← s0]; exact a2 i0
theorem exists_descendingProduct_submodule (R : R1) (j : ℕ) : ∀ n, n = d * (j + 1) → ∀ s, ∃ ρ : Rp (GLv (Fin n) x.v), IsDescendingProductSub σ ρ s ∧ HasExponentFormula ρ d (t + s) := by
  have d0 := c.1
  have d1 : (0 : ℝ) < d := Nat.cast_pos.2 d0
  induction j with
  | zero => exact fun n hn s => (ex0 c ce hn s).imp fun _ h => ⟨h.1, h.2.1⟩
  | succ j ih =>
  intro n hn s
  obtain ⟨β1, γ, π1, τ, g1, L1, h1, k1⟩ := mk (s := s) c ce 1 (.inl rfl) ih hn
  obtain ⟨β2, γ2, π2, τ2, g2, L2, h2, k2⟩ := mk (s := s) c ce (-1) (.inr rfl) ih hn
  have u : Un γ d := fun k => (h1 k).card
  obtain rfl := u.eq (γ := γ2) (fun k => (h2 k).card) d0
  have D := desc c ce h1
  obtain ⟨ρ0, g0, E1, E2, E⟩ := D.irr (Ld.ind_adm fun k => (h1 k).1) g1 g2 L1
    (ExponentOrderRelation.trans L2 (ind_iso fun k => (h2 k).iso (h1 k)))
  have rr : γ.r = j + 2 := Nat.eq_of_mul_eq_mul_right d0 (u.mul.trans (hn.trans (mul_comm _ _)))
  refine ⟨ρ0, ⟨g0, γ, τ, h1, E⟩, D.step (by omega) emb_cusp (fun r2 ir => ?_) g0 E fun κ y z hx q =>
    ⟨(k1 _ g0 E1 κ y z hx q).imp fun _ h => h.1 rfl, (k2 _ g0 E2 κ y z hx q).imp fun _ h => h.2 rfl⟩⟩
  have ts := tw_tw c.2.1 (.refl _) s
  choose e he using fun k => (h1 k).2
  have tk : ∀ k, Tw σ ((reidx (e k) ((reidx (.refl _) σ).tw s)).tw (rhoB γ.r k)) (s + (γ.rho k).re / d) := fun k =>
    ⟨good_tw (good_reidx _ ts.1) _, e k, .refl _ _, fun g y => by
      show (_ : ℂ) • (‖(Lc.rx (e k) g).val.det‖ : ℂ) ^ (s : ℂ) • σ.π (Lc.rx (e k) g) y = _ • σ.π (Lc.rx (e k) g) y
      rw [smul_smul, det_reindexGL₂, ← Complex.cpow_add _ _ (norm_det_ne_zero _), u.rho, mul_div_cancel_right₀ _ d1.ne']
      congr 2; simp [rhoB]; ring⟩
  exact R x d _ ⟨d0, ts.1, fun a ⟨b, hb⟩ y => (ts.cusp c (fun i => if i ≤ a then 1 else 0) trivial fun e => by
    simpa [hb.not_ge] using e a b trivial).ge Submodule.mem_top⟩ n γ e r2
    (irr_le (ind_iso fun k => (tk k).iso (h1 k)) (ind_ne fun k => (tk k).1) ir)
omit c ce
theorem exponent_dual_neg {ρ ρ' : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (g' : ρ'.Good) (d : IsDual ρ ρ') {μ y} :
    WhittakerTypeLFactors.IsRealExponent ρ μ y → WhittakerTypeLFactors.IsRealExponent ρ' (-μ) y := by
  rintro ⟨z, q, e⟩
  obtain ⟨B, b0, hB⟩ := d
  set D := glD x.v (Fin n)
  have z0 : z ≠ 0 := norm_pos_iff.1 (e ▸ Real.rpow_pos_of_pos (residueCard_pos₃ _) _)
  rw [← gl_t] at q
  obtain ⟨m, m0, ev⟩ := HasInvariantEigenfunctional.eig D g.1 g.2 trivial q
  obtain ⟨u, hu⟩ := ev.exists_hasEigenvector
  have := fd_adm (D.irr_adm g'.1 g'.2) (D.J_open m)
  have tr : ∀ g a b, B (ρ.π g a) b = B a (ρ'.π g⁻¹ b) := fun g a b => by rw [← hB g a, pi_inv']
  have l1 : ∀ a, ∀ b ∈ fx ρ'.π (D.J m), B (ej g.1 (D.J_cpt m) a) b = B a b := fun a b hb =>
    Red.dual_apply_ej_of_fixed g.1 (D.J_cpt m) (l := B.flip b) (fun j hj => LinearMap.ext fun a => (tr _ _ _).trans (by
      rw [inv_inv, hb j hj]; rfl)) a
  have l2 : ∀ a ∈ fx ρ.π (D.J m), ∀ b, B a (ej g'.1 (D.J_cpt m) b) = B a b := fun a ha b =>
    Red.dual_apply_ej_of_fixed g'.1 (D.J_cpt m) (l := B a) (fun j hj => LinearMap.ext fun b => by
      show B a (ρ'.π j⁻¹ b) = _
      rw [← tr, ha j hj]) b
  refine ⟨z, gl_t (v := x.v) (-μ) ▸ Ex.qe D g'.1 g'.2 trivial trivial (fun a b r => r.2)
    (ex_of_eig D g'.1 m0 trivial z0 (Module.End.hasEigenvalue_iff.2 fun k => hu.2 ?_)), by rwa [WhittakerTypeLFactors.S_neg]⟩
  rw [Module.End.eigenspace_def, LinearMap.ker_eq_bot, LinearMap.injective_iff_surjective] at k
  have : B u.1 = 0 := LinearMap.ext fun b => by
    obtain ⟨w, hw⟩ := k ⟨_, ej_mem_fx g'.1 (D.J_cpt m) b⟩
    have a := congrArg (fun u : fx ρ.π (D.J m) => B u.1 w.1) hu.apply_eq_smul
    have a' := congrArg (fun w : fx ρ'.π (D.J m) => B u.1 w.1) hw
    simp only [JD.Uop_val, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul,
      map_sub, map_smul, l2 _ u.2, l1 _ _ w.2, tr] at a a'
    rw [LinearMap.zero_apply, ← a', gl_t, tG_map_neg, ← gl_t, a, sub_self]
  refine Subtype.ext ((g.2.2 (LinearMap.ker B) fun h a ha => LinearMap.ext fun b => ?_).resolve_right
    (fun e => b0 (LinearMap.ker_eq_top.1 e)) |>.le this)
  rw [tr, show B a = 0 from ha]; rfl
theorem quo_dual {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} (g1 : ∀ i, (π i).Good) (g' : ∀ i, (π' i).Good)
    (d : ∀ i, IsDual (π i) (π' i)) {Δ : Rp (GLv (Fin n) x.v)} (g : Δ.Good) (q : Quo (ParabolicInducedSpace β π 0) Δ) :
    ∃ ρ : Rp (GLv (Fin n) x.v), ρ.Good ∧ IsDual Δ ρ ∧ Emb (ParabolicInducedSpace β π' 0) ρ := by
  obtain ⟨B, inv, nd, nd'⟩ := BernsteinZelevinskyTheory.ind_pair g1 g' d
  obtain ⟨T, t1, t2⟩ := q
  let T' := T ∘ₗ (ParabolicInducedSpace β π 0).subtype
  have sj : Function.Surjective T' := fun y => let ⟨f, a, b⟩ := t1.ge (Submodule.mem_top (x := y)); ⟨⟨f, a⟩, b⟩
  have eq : ∀ a f, T' (BernsteinZelevinskyTheory.BlockInducedRepresentation π a f) = Δ.π a (T' f) := fun a f => t2 a f.1 f.2
  have hI : Jac.Inv (BernsteinZelevinskyTheory.BlockInducedRepresentation π) (LinearMap.ker T') := fun a f hf => by rw [LinearMap.mem_ker, eq, show T' f = 0 from hf, map_zero]
  let A : Submodule ℂ _ := ⨅ c : LinearMap.ker T', LinearMap.ker (B c.1)
  have mA : ∀ y, y ∈ A ↔ ∀ c, T' c = 0 → B c y = 0 := by simp [A]
  obtain ⟨ρ, a, S, b, i, f⟩ := BernsteinZelevinskyTheory.sub_irr (BernsteinZelevinskyTheory.admissible_IX_of_good g') (A := A) (fun k y hy => (mA _).2 fun c hc => by
    rw [← pi_inv' (π := BernsteinZelevinskyTheory.BlockInducedRepresentation π) k c, inv, (mA _).1 hy _ (hI _ c hc)]) fun z => by
      obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
      obtain ⟨y, rfl⟩ := sj y
      exact hy ((BernsteinZelevinskyTheory.perf LocalHarmonicAnalysis.GelfandKazhdan.small_GL smooth_induced_rep (BernsteinZelevinskyTheory.admissible_IX_of_good g') inv nd hI fun y hy => z.le ((mA y).2 hy)).ge trivial)
  obtain ⟨sc, hs⟩ := T'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sj)
  have hs : ∀ y, T' (sc y) = y := LinearMap.congr_fun hs
  have k : ∀ y z, B (sc (T' y)) (S z) = B y (S z) := fun y z => by
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]; exact (mA _).1 (f z) _ (by rw [map_sub, hs, sub_self])
  refine ⟨ρ, a, ?_, (BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).2 ⟨S, b, i⟩⟩
  exact ⟨B.compl₁₂ sc S, fun z => by
      obtain ⟨y, hy⟩ := @exists_ne _ a.2.1 0
      exact hy (i ((nd' _ (LinearMap.ext fun f => (k f y).symm.trans (LinearMap.congr_fun₂ z (T' f) y))).trans (map_zero S).symm)), fun h y z => by
    obtain ⟨y, rfl⟩ := sj y
    rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, ← eq, k, k, b h z trivial, inv]⟩
theorem segment_exponent_condition (R : R1) {ψ} (G : GoodPsi x ψ) {m k : ℕ} {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)} {t : ℝ} :
    IsSeg σ k Δ → HasCentralExponent₄ σ t → WhittakerTypeLFactors.SatisfiesTemperedBound Δ t := by
  rintro ⟨c, g, β, π, r, h, q⟩ ex
  choose e he using h
  obtain rfl : π = _ := funext he
  obtain ⟨p1, p2⟩ := G
  obtain ⟨B0, b0, hB0⟩ := (Ld.sc_unit c p1 p2).2
  have g' := good_dual₂ c.2.1
  have c' : SC (du σ) := ⟨c.1, g', fun a ⟨b, hb⟩ y => (WhittakerTypeLFactors.cv_radGL_le_cv_radGL_neg (ρ := σ.π) _).trans_eq (congrArg (cv _ <| unipotentRadicalGL · _) (neg_neg _))
    ((cusp_fin c.2.2 (-fun i => if i ≤ a then 1 else 0) trivial fun e => by simpa [hb.not_ge] using e a b trivial).ge
      Submodule.mem_top)⟩
  have ce : HasCentralExponent (du σ) (m * -t) := fun j => by
    obtain ⟨ω, h⟩ := Lt.exists_isLocalCentralCharacter c.2.1
    refine ⟨ω (unif x.v ^ (-j)), (congrArg σ.π (Units.ext ?_)).trans (h _), ?_⟩
    · show ((tG x.v fun _ => j)⁻¹).valᵀ = _
      rw [← tG_map_neg, uniformizerTorus_val, diagonal_transpose]
      exact Matrix.ext fun a b => by simp only [Pi.neg_apply]; generalize unif x.v ^ (-j) = u; simp [diagonal_apply]
    · rw [ex ω h, norm_unif_zpow, ← Real.rpow_intCast, ← Real.rpow_mul (residueCard_pos₃ _).le]; congr 1; push_cast; ring
  have u : Un β m := fun i => (Fintype.card_congr (e i)).trans (Fintype.card_fin m)
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 c.1.ne'
  let w : Fin β.r → ℝ := fun i => 0 + (β.rho i).re / m
  have hw : ∀ i, rhoB β.r i = w i := fun i => by simp only [w, u.rho, mul_div_cancel_right₀ _ m0]; simp [rhoB]
  have t' := fun i => (tw_tw g' Fin.revPerm (w i)).rx (e i)
  have g1 := fun i => good_tw (good_reidx (e i) c.2.1) (-rhoB β.r i)
  rw [← induced_twist_zero_eq] at q
  obtain ⟨ρ, a, d, E⟩ := quo_dual g1 (fun i => (t' i).1) (fun i => ⟨B0, b0, fun a y y' => by
    show B0 ((_ : ℂ) • σ.π (rx (e i) a) y) ((‖(rx (e i) a).val.det‖ : ℂ) ^ (w i : ℂ) • (th σ).π (rx (e i) a) y') = _
    rw [map_smul, map_smul, LinearMap.smul_apply, hB0, smul_smul, det_reindexGL₂, ← Complex.cpow_add _ _ (norm_det_ne_zero _), hw]; simp; rfl⟩) g q
  obtain ⟨ρ0, d0, H⟩ := exists_descendingProduct_submodule c' ce R k n (by rw [← u.mul, r, mul_comm]) 0
  have := WhittakerTypeLFactors.of_hc m.cast_nonneg (H.iso (IsDescendingProductSub.iso c' ce d0 ⟨a, β, _, t', E⟩))
  intro μ y h
  simpa using this _ _ (exponent_dual_neg g a d h)
end LocalHarmonicAnalysis.Ja
end
end
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.DescendingProductExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory hiding shift Smooth Irred
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.SquareIntegrableExponents SymplecticTransfer.LB LocalHarmonicAnalysis.Ja PiTensorProduct
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
def SegmentDescendingSubmodule : Prop := ∀ (x : Pt) (n m k : ℕ) (σ : Rp (GLv (Fin m) x.v)) (Δ : Rp (GLv (Fin n) x.v)) (s : ℝ), SC σ →
  (IsSeg (σ.tw s) k Δ ↔ n = m * (k + 1) ∧ IsDescendingProductSub σ Δ s)
def SegmentExponents : Prop := ∀ (x : Pt) (n m k : ℕ) (σ : Rp (GLv (Fin m) x.v)) (Δ : Rp (GLv (Fin n) x.v)) (t : ℝ),
  IsSeg σ k Δ → HasCentralExponent₄ σ t → HasExponentFormula Δ m t ∧ InD Δ t
def SegmentRepresentationGeneric : Prop := ∀ (x : Pt) (n m k : ℕ) (σ : Rp (GLv (Fin m) x.v)) (Δ : Rp (GLv (Fin n) x.v)) ψ,
  GoodPsi x ψ → IsSeg σ k Δ → BernsteinZelevinskyTheory.IsGenericRepresentation ψ Δ.π
def JacquetSegmentEmbeddingCriterion : Prop := ∀ (x : Pt) (n m k : ℕ) (σ : Rp (GLv (Fin m) x.v)) (Δ : Rp (GLv (Fin n) x.v)) (β : Blocks n)
  (α : ∀ i, Rp (GLv (β.B i) x.v)), IsSeg σ k Δ → (∀ i, (α i).Good) →
  (Emb (ParabolicInducedSpace β α 0) Δ ↔ ∀ i, ∃ j, IsSeg (σ.tw (((β.rho i).re / m : ℝ) : ℂ)) j (reindexToFin (α i)))
def SegmentJacquetModuleIrreducibleOrZero : Prop := ∀ (x : Pt) (n m k : ℕ) (σ : Rp (GLv (Fin m) x.v)) (Δ : Rp (GLv (Fin n) x.v)) (β : Blocks n), IsSeg σ k Δ →
  ∀ Y : Submodule ℂ Δ.Y, (∀ l p, β.HasLeviComponent l p → ∀ y ∈ Y, Δ.π p y ∈ Y) → cv Δ.π (unipotentRadicalGL (mu β) _) ≤ Y →
    Y = cv Δ.π (unipotentRadicalGL (mu β) _) ∨ Y = ⊤
def NongenericSubmoduleForcesTwist : Prop := ∀ (x : Pt) (n : ℕ) (β : Blocks n) (τ : ∀ i, Rp (GLv (β.B i) x.v)) (ρ : Rp (GLv (Fin n) x.v)) ψ,
  GoodPsi x ψ → β.r = 2 → (∀ i, (τ i).Good ∧ (glD x.v _).Cusp (τ i).π) → ρ.Good → Emb (ParabolicInducedSpace β τ 0) ρ → ¬ BernsteinZelevinskyTheory.IsGenericRepresentation ψ ρ.π →
  ∃ i j, i < j ∧ ∃ e : β.B j ≃ β.B i, AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e ((τ i).tw 1)) (τ j)
def CuspIrr : Prop := ∀ (x : Pt) (n : ℕ) (β : Blocks n) (τ : ∀ i, Rp (GLv (β.B i) x.v)),
  β.r = 2 → (∀ i, (τ i).Good ∧ (glD x.v _).Cusp (τ i).π) →
  (∀ i j (e : β.B j ≃ β.B i), ¬ AutomorphicRepresentationsGL.IsIsomorphicRep (reidx e ((τ i).tw 1)) (τ j)) → IrrFn (ParabolicInducedSpace β τ 0)
def CasselmanPairingExponents : Prop := ∀ (x : Pt) (n : ℕ) (ρ ρ' : Rp (GLv (Fin n) x.v)) (μ : Fin n → ℤ) z, ρ.Good → ρ'.Good → IsDual ρ ρ' →
  HasInvariantEigenfunctional ρ.π (unipotentRadicalGL μ _) (tG x.v μ) z → HasInvariantEigenfunctional ρ'.π (unipotentRadicalGL (-μ) _) (tG x.v (-μ)) z
end LocalHarmonicAnalysis.DescendingProductExponents
end
end
