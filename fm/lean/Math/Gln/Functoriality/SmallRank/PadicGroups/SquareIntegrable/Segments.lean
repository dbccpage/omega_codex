import Gln.Functoriality.SmallRank.PadicGroups.SquareIntegrable.JacquetModules
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
open NumberField IsDedekindDomain Matrix Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.SquareIntegrableExponents
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open SymplecticTransfer hiding IndS dualP
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Jac
open AutomorphicRepresentationsGL.Red hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_cuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
variable {x : Pt} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {a : BoundedIrreducibleWeilCharacter x.k x.P} {j : ℕ} {t : ℝ} {r : RecFun x}
abbrev dd (a : BoundedIrreducibleWeilCharacter x.k x.P) : ℕ := (locOf x).dim (a, 0)
theorem sup_one : sup (l := locOf x) {((a, j), t)} =
    (Multiset.range (j + 1)).map fun i : ℕ => (((a, 0), t + ((j : ℝ) / 2 - i)) : IrrF x × ℝ) := by
  simp [sup, locOf, -Multiset.range_succ]
structure ReciprocityProperties (x : Pt) (r : RecFun x) : Prop where
  pos : ∀ a, 0 < (locOf x).dim a
  iso : ∀ ι [Fintype ι] [DecidableEq ι] ι' [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) ρ ρ',
    Rp.Good ρ → IsIsomorphicRep (reidx e ρ) ρ' → r ι ρ = r ι' ρ'
  inj : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → r ι ρ = r ι ρ' → IsIsomorphicRep ρ ρ'
  dim : ∀ ι [Fintype ι] [DecidableEq ι] ρ, Rp.Good ρ → parameterDim (r ι ρ) = Fintype.card ι
  surj : ∀ ι [Fintype ι] [DecidableEq ι] (φ : Par x), parameterDim φ = Fintype.card ι → ∃ ρ, Rp.Good ρ ∧ r ι ρ = φ
  tw : ∀ {ι} [Fintype ι] [DecidableEq ι] {ρ}, Rp.Good ρ → ∀ z, r ι (ρ.tw z) = twP z (r ι ρ)
  expo : ∀ {n} {σ : Rp (GLv (Fin n) x.v)}, σ.Good → ∀ {a t}, r _ σ = {((a, 0), t)} → HasCentralExponent₄ σ t
  sc : ∀ ι [Fintype ι] [DecidableEq ι] [LinearOrder ι] ρ, Nonempty ι → Rp.Good ρ →
    (SCusp ρ ↔ ∃ a t, r ι ρ = {((a, 0), t)})
  seg : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) a (t : ℝ) ρ, 0 < n →
    (∀ i, (π i).Good ∧ r _ (π i) = {((a, 0), t)}) → Rp.Good ρ →
    Quo (ParabolicInducedSpace β π fun i => -rhoB β.r i) ρ → r _ ρ = {((a, β.r - 1), t)}
  lang : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (a : Fin β.r → IrrF x × ℝ) ρ,
    (∀ i, (π i).Good ∧ r _ (π i) = {a i}) → (∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j)) →
    Rp.Good ρ → Quo (ParabolicInducedSpace β π 0) ρ → r _ ρ = ∑ i, {a i}
  irr : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (a : Fin β.r → IrrF x × ℝ),
    (∀ i, (π i).Good ∧ r _ (π i) = {a i}) → (∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j)) →
    (IrrFn (ParabolicInducedSpace β π 0) ↔ Unlinked (l := locOf x) (∑ i, {a i}))
  gen : ∃ ψ, GoodPsi x ψ ∧ ∀ (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)), 0 < n → ρ.Good → Generic ρ ψ → Unlinked (r _ ρ)
theorem supercuspidal_of_cusp [LinearOrder ι] {ρ : Rp (GLv ι x.v)} (h : (glD x.v _).Cusp ρ.π) : SCusp ρ := fun c ⟨b, hb⟩ y =>
  (h (fun a => if a ≤ c then 1 else 0) trivial fun e => by simpa [hb.not_ge] using e c b trivial).ge (Submodule.mem_top (x := y))
variable (P : ReciprocityProperties x r)
include P
theorem rec_iso {ρ ρ' : Rp (GLv ι x.v)} (h : ρ.Good) (e : IsIsomorphicRep ρ ρ') : r ι ρ = r ι ρ' :=
  P.iso ι ι (.refl _) ρ ρ' h (let ⟨e, he⟩ := e; ⟨e, fun g y => by
    have : rx (.refl ι) g = g := Units.ext rfl
    rw [reidx_pi, this]; exact he g y⟩)
theorem rec_reidx {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : ρ.Good) :
    r ι' (reidx e ρ) = r ι ρ := (P.iso ι ι' e ρ _ h RIso.refl).symm
theorem card_eq {ρ : Rp (GLv ι x.v)} (g : ρ.Good) (e : r _ ρ = {((a, j), t)}) : Fintype.card ι = dd a * (j + 1) := by
  rw [← P.dim _ _ g, e]; simp [parameterDim, dd, locOf]
theorem cusp {ρ : Rp (GLv ι x.v)} [LinearOrder ι] (h : Nonempty ι) (g : ρ.Good) (e : r _ ρ = {((a, 0), t)}) :
    (glD x.v _).Cusp ρ.π := cusp_of ((P.sc _ _ h g).2 ⟨_, _, e⟩)
theorem sum_param_eq_support_of_subquotient {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (e : r _ ρ = {((a, j), t)}) {β : Blocks n}
    {σ : ∀ i, Rp (GLv (β.B i) x.v)} (c : ∀ i, (σ i).Good ∧ SCusp (σ i)) (s : IsSubquotientRep (ParabolicInducedSpace β σ 0) ρ) :
    ∑ i, r _ (σ i) = sup (l := locOf x) {((a, j), t)} := by
  obtain ⟨γ, u, e1, c1, -⟩ := AutomorphicComparison.exists_blocks (n := n) (Multiset.replicate (j + 1) ()) (fun _ => dd a)
    (fun _ => 0) (fun _ _ => P.pos _) (by have := card_eq P g e; rw [Fintype.card_fin] at this; simp; linarith)
  have hr : γ.r = j + 1 := by simpa using (congrArg Multiset.card e1).symm
  choose π gπ hπ using fun i => P.surj (γ.B i) {((a, 0), t)} (by simp [parameterDim, c1])
  obtain ⟨ρ', gρ, q⟩ := Ld.ex_quo (z := fun i => -rhoB γ.r i) gπ
  obtain ⟨b, -⟩ := γ.surj ⟨0, by omega⟩
  have e2 : ∀ i, r _ ((π i).tw (-rhoB γ.r i)) = {((a, 0), t - ((j : ℝ) / 2 - i))} := fun i => by
    have : -rhoB γ.r i = ((-((j : ℝ) / 2 - i) : ℝ) : ℂ) := by simp [rhoB, hr]
    rw [P.tw (gπ i), hπ, this, twistParameter_singleton, tw1, Complex.ofReal_im, Complex.ofReal_re, twistIrr_zero, sub_eq_add_neg t]
  obtain ⟨o, ho⟩ := bernsteinZelevinsky_cuspidal_support x _ ρ β γ σ (fun i => (π i).tw (-rhoB γ.r i)) g c (fun i => ⟨good_tw (gπ i) _,
    (P.sc _ _ (ne_B _ _) (good_tw (gπ i) _)).2 ⟨_, _, e2 i⟩⟩) s (by
      rw [induced_twist_zero_eq]; exact subquotient_of_iso (subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) q) (P.inj _ _ _ gρ g (by
        rw [P.seg _ γ π a t ρ' b.pos (fun i => ⟨gπ i, hπ i⟩) gρ q, hr, e]; rfl)))
  rw [Finset.sum_congr rfl fun i _ => let ⟨f, hf⟩ := ho i; P.iso _ _ f _ _ (c i).1 hf,
    Equiv.sum_comp o fun i => r _ ((π i).tw (-rhoB γ.r i))]
  simp only [e2]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ({((a, 0), t - ((j : ℝ) / 2 - i))} : Par x)), hr, ← Finset.sum_range_reflect]
  refine Eq.symm ((Multiset.singleton_bind _ _).trans ((Multiset.bind_singleton _ _).symm.trans
    (Finset.sum_congr (s₁ := Finset.range (j + 1)) rfl fun i hi => ?_)))
  have : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
  simp [locOf, this]; ring
theorem ce1 {ρ : Rp (GLv ι x.v)} (g : ρ.Good) (e : r _ ρ = {((a, 0), t)}) : HasCentralExponent ρ (Fintype.card ι * t) := by
  let o := (Fintype.equivFin ι).symm
  refine HasCentralExponent.hasCentralExponent_of_reindex o fun m => ?_
  obtain ⟨ω, h⟩ := Lt.exists_isLocalCentralCharacter (good_reidx o g)
  refine ⟨ω (unif x.v ^ m), (congrArg _ (Units.ext (uniformizerTorus_val.trans <| Matrix.ext fun a b => by
    generalize unif x.v ^ m = u; simp [diagonal_apply]))).trans (h _), ?_⟩
  rw [P.expo (good_reidx o g) ((rec_reidx P _ g).trans e) ω h, norm_unif_zpow, ← Real.rpow_intCast,
    ← Real.rpow_mul (residueCard_pos₃ _).le]; simp
theorem fam {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (e : r _ ρ = {((a, j), t)}) : ∃ (β : Blocks n)
    (σ : ∀ i, Rp (GLv (β.B i) x.v)) (s : Fin β.r → ℝ), (∀ i, (σ i).Good ∧ r _ (σ i) = {((a, 0), s i)}) ∧
      Emb (ParabolicInducedSpace β σ 0) ρ ∧ ∑ i, s i = (j + 1) * t := by
  obtain ⟨β, σ, c, m⟩ := emb_cusp g
  replace c := fun i => And.intro (c i).1 (supercuspidal_of_cusp (c i).2)
  choose b s h using fun i => (P.sc _ _ (ne_B _ i) (c i).1).1 (c i).2
  have k := sum_param_eq_support_of_subquotient P g e c m.subquotient_of_embedding
  simp only [h, sup_one] at k
  refine ⟨β, σ, s, fun i => ⟨(c i).1, ?_⟩, m, ?_⟩
  · obtain ⟨_, -, r⟩ := Multiset.mem_map.1 (k ▸ AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩)
    rw [h, ← show a = b i from congrArg (·.1.1) r]
  · have := congrArg (fun φ => (φ.map Prod.snd).sum) k
    simp only [AutomorphicComparison.sum_sing, Multiset.map_map, Function.comp] at this
    refine this.trans ((Finset.sum_add_distrib (s := Finset.range (j + 1))).trans ?_)
    have := congrArg (Nat.cast : ℕ → ℝ) (Finset.sum_range_id_mul_two (j + 1))
    simp at this ⊢; linarith
theorem ce3 {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {b} (e : r _ ρ = {b}) : HasCentralExponent ρ (Fintype.card ι * b.2) := by
  obtain ⟨⟨a, j⟩, t⟩ := b
  let o := (Fintype.equivFin ι).symm
  obtain ⟨β, σ, s, h, E, k⟩ := fam P (good_reidx o g) ((rec_reidx P _ g).trans e)
  refine HasCentralExponent.hasCentralExponent_of_reindex o ?_
  convert CE_sum_of_emb (good_reidx o g) E fun i => ce1 P (h i).1 (h i).2 using 1
  have := sum_blk (β := β) (x := 1) s
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, fun i => card_eq P (h i).1 (h i).2] at this
  simp [← Finset.mul_sum, k] at this
  rw [← this, card_eq P g e]; push_cast; ring
theorem fwd (n0 : 0 < n) (δ : SqInt x.v (Fin n)) : ∃ b, r _ (AutomorphicComparison.squareIntegrableRep δ) = {(b, 0)} := by
  obtain ⟨ψ, gp, Z7⟩ := P.gen
  have g := AutomorphicComparison.sq_good δ
  obtain ⟨l, l0, hl⟩ := GelfandKazhdan.sqInt_generic (casselmanCriterionGL_holds _) δ gp.1 gp.2
  obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
  have u := Z7 n _ n0 g ⟨_, ⟨l, hl, y, rfl⟩, fun e => hy (by simpa using congrFun e 1)⟩
  obtain ⟨β, b, e, c, m⟩ := AutomorphicComparison.exists_blocks (r _ (AutomorphicComparison.squareIntegrableRep δ)) (fun a => (locOf x).dim a.1) (fun a => -a.2)
    (fun _ _ => P.pos _) ((P.dim _ _ g).trans (Fintype.card_fin n))
  choose π gπ using fun i => P.surj (β.B i) {b i} (by simp [parameterDim, c])
  have np : ∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (b i) (b j) := fun i j _ =>
    u _ (e ▸ AutomorphicComparison.mem_sum_sing.2 ⟨i, rfl⟩) _ (e ▸ AutomorphicComparison.mem_sum_sing.2 ⟨j, rfl⟩)
  obtain ⟨ρ, gρ, q⟩ := Ld.ex_quo (z := 0) fun i => (gπ i).1
  have ir := P.irr _ β π b gπ np
  have := gρ.2.1
  obtain ⟨all, z⟩ := sq_emb δ (emb_iso (quo_emb (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (ir.2 (e ▸ u)) q)
    (P.inj _ _ _ gρ g (by rw [P.lang _ β π b ρ gπ np gρ q, e]))) (e := fun i => (b i).2) (fun i j h => neg_le_neg_iff.1 (m h))
    (fun i => ce3 P (gπ i).1 (gπ i).2) ⟨0, (β.blk ⟨0, n0⟩).pos⟩ fun i => Nat.zero_le _
  exact ⟨(b _).1, by rw [e, Finset.sum_eq_single _ (fun i _ h => absurd (all i) h) (by simp), ← z]⟩
theorem dsc {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) (e : r _ ρ = {((a, j), t)}) (H : HasExponentFormula ρ (dd a) t) : ∃ (β : Blocks n)
    (σ : ∀ i, Rp (GLv (β.B i) x.v)), (∀ i, (σ i).Good ∧ r _ (σ i) = {((a, 0), t + (β.rho i).re / dd a)}) ∧
      Emb (ParabolicInducedSpace β σ 0) ρ := by
  obtain ⟨β, σ, s, h, E, -⟩ := fam P g e
  refine ⟨β, σ, fun i => ⟨(h i).1, (h i).2.trans ?_⟩, E⟩
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 E
  let y : Fin n → ℤ := fun a => if β.blk a = i then 1 else 0
  have hy : ∀ a b, β.blk a = β.blk b → y a = y b := fun a b e => by simp only [y, e]
  obtain ⟨z, c, d⟩ := exists_QE_norm_eq_of_radGL_le (κ := mu β) q0 hq (fun i => ce1 P (h i).1 (h i).2) hy le_rfl
  rw [H _ _ _ (fun a b e => hy a b ((blk_eq (hmu β) _ _).1 e)) c, Real.rpow_right_inj (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne'] at d
  have k : ∀ f : Fin β.r → ℝ, ∑ b, y b * f (β.blk b) = dd a * f i := fun f => by
    rw [← sum_blk, Finset.sum_eq_single i (fun k _ e => by
      rw [Finset.sum_eq_zero fun b _ => if_neg (b.2.trans_ne e)]; simp) (by simp),
      Finset.sum_congr rfl (g := fun _ => 1) fun b _ => if_pos b.2, Finset.sum_const, Finset.card_univ,
      card_eq P (h i).1 (h i).2]; simp
  have k1 := k fun _ => 1
  have k2 := (rho_S (x := y)).symm.trans (k fun i => (β.rho i).re)
  have d0 : (dd a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (P.pos _).ne'
  simp only [mul_one] at k1
  rw [k s, Int.cast_sum, k1, show (S (mu β) y : ℝ) = 2 * (dd a * (β.rho i).re) by linarith] at d
  congr 2; field_simp at d ⊢; linarith
theorem mk (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (H0 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)) t, ρ.Good →
    r _ ρ = {((a, 0), t)} → HasExponentFormula ρ (dd a) t) (H : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)) t, ρ.Good →
    r _ ρ = {((a, j), t)} → HasExponentFormula ρ (dd a) t) (hn : n = dd a * (j + 2)) : ∃ (β γ : Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v))
    (τ : ∀ i, Rp (GLv (γ.B i) x.v)), (∀ i, (π i).Good) ∧ EmbedsEquivariantly₂ (ParabolicInducedSpace β π 0) (ParabolicInducedSpace γ τ 0) ∧
      (∀ k, (τ k).Good ∧ r _ (τ k) = {((a, 0), t + (γ.rho k).re / dd a)}) ∧
      ∀ ρ : Rp (GLv (Fin n) x.v), ρ.Good → Emb (ParabolicInducedSpace β π 0) ρ → ∀ (κ y : Fin n → ℤ) z, (∀ a b, κ a = κ b → y a = y b) →
        HasInvariantEigenfunctional ρ.π (unipotentRadicalGL κ _) (tG x.v y) z → ∃ a0, (ε = 1 → ‖z‖ = qv x.v ^ (-(GG (dd a) t κ y - HigherBlockSum κ a0 y))) ∧
          (ε = -1 → ‖z‖ = qv x.v ^ (-(GG (dd a) t κ y - Lo κ a0 y))) := by
  have d0 := P.pos (a, 0)
  have d1 : (dd a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  obtain ⟨β, b, e, c, m⟩ := AutomorphicComparison.exists_blocks (n := n) ({((a, 0), t + ε * (j + 1) / 2), ((a, j), t - ε / 2)} : Par x)
    (fun a => (locOf x).dim a.1) Prod.snd (fun _ _ => P.pos _) (by simp [hn, dd, locOf]; ring)
  obtain ⟨i1, h1⟩ := (AutomorphicComparison.mem_sum_sing (a := ((a, 0), t + ε * (j + 1) / 2)) (f := b)).1 (e ▸ Multiset.mem_cons_self _ _)
  obtain ⟨i0, h0⟩ := (AutomorphicComparison.mem_sum_sing (a := ((a, j), t - ε / 2)) (f := b)).1 (e ▸ Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
  have s1 : (b i1).2 = t + ε * (j + 1) / 2 := by rw [← h1]
  have s0 : (b i0).2 = t - ε / 2 := by rw [← h0]
  have o1 : ε = 1 → i1 < i0 := fun k => not_le.1 fun l => by have := m l; simp only [s0, s1, k] at this; linarith
  have o2 : ε = -1 → i0 < i1 := fun k => not_le.1 fun l => by have := m l; simp only [s0, s1, k] at this; linarith
  have ne : i0 ≠ i1 := hε.elim (fun k => (o1 k).ne') fun k => (o2 k).ne
  have r2 : β.r = 2 := by simpa [AutomorphicComparison.sum_sing] using (congrArg Multiset.card e).symm
  have two : ∀ i, i = i0 ∨ i = i1 := fun i => by
    have := i.2; have := i0.2; have := i1.2; simp only [Fin.ext_iff, ne_eq] at *; omega
  choose π gπ using fun i => P.surj (β.B i) {b i} (by simp [parameterDim, c])
  have e1 := (gπ i1).2; have e0 := (gπ i0).2
  rw [← h1] at e1; rw [← h0] at e0
  have c1 := card_eq P (gπ _).1 e1; have c0 := card_eq P (gπ _).1 e0
  have rh : ∀ i, (β.rho i).re = dd a * ((b i).2 - t) := fun i => by
    rcases hε with k | k
    · have := rho_two (o1 k) fun i => (two i).symm
      rcases two i with rfl | rfl <;> simp only [this, s0, s1, c0, c1, k] <;> push_cast <;> ring
    · have := rho_two (o2 k) two
      rcases two i with rfl | rfl <;> simp only [this, s0, s1, c0, c1, k] <;> push_cast <;> ring
  let o := fun i => monoEquivOfFin (β.B i) rfl
  have : ∀ i, ∃ j, r _ (π i) = {((a, j), (b i).2)} ∧ HasExponentFormula (reidx (o i).toEquiv (π i)) (dd a) (b i).2 := fun i => by
    rcases two i with rfl | rfl
    · exact ⟨j, s0 ▸ e0, H _ _ _ (good_reidx _ (gπ _).1) ((rec_reidx P _ (gπ _).1).trans (s0 ▸ e0))⟩
    · exact ⟨0, s1 ▸ e1, H0 _ _ _ (good_reidx _ (gπ _).1) ((rec_reidx P _ (gπ _).1).trans (s1 ▸ e1))⟩
  choose β' σ hσ E using fun i => (this i).elim fun j h =>
    dsc P (good_reidx (o i).toEquiv (gπ i).1) ((rec_reidx P _ (gπ _).1).trans h.1) h.2
  obtain ⟨γ, u, f, hr, L⟩ := stage' (fun i => (gπ i).1) o β' σ E
  refine ⟨β, γ, π, _, fun i => (gπ i).1, L, fun k => ⟨good_reidx _ (hσ _ _).1, ?_⟩, fun ρ g E κ y z hx q => ?_⟩
  · rw [rec_reidx P _ (hσ _ _).1, (hσ _ _).2, hr, Complex.add_re, rh]; congr 2; field_simp; ring
  · refine (half (ε := ε) (c := t) (fun i => (gπ i).1) ne two (cusp P (ne_B _ _) (gπ _).1 e1) (by simpa using c1) d0 ?_
      (H _ _ _ (gπ _).1 e0) g E hx q).imp fun a0 h => ⟨fun k => h.1 (o1 k) k, fun k => h.2 (o2 k) k⟩
    convert ce1 P (gπ _).1 e1 using 1
    rw [c1, hn]; push_cast; ring
theorem red {γ : Blocks n} {τ : ∀ i, Rp (GLv (γ.B i) x.v)} {T : ℝ}
    (h : ∀ k, (τ k).Good ∧ r _ (τ k) = {((a, 0), T - k)}) (r2 : γ.r = 2) : ¬ IrrFn (ParabolicInducedSpace γ τ 0) := fun ir => by
  let f : Fin γ.r → IrrF x × ℝ := fun k => ((a, 0), T - k)
  have u := (P.irr _ γ τ f h (noPrec fun i k l => sub_le_sub_left (by exact_mod_cast l) T)).1 ir
  have m : ∀ k, f k ∈ ∑ i, ({f i} : Par x) := fun k => AutomorphicComparison.mem_sum_sing.2 ⟨k, rfl⟩
  refine u _ (m ⟨1, by omega⟩) _ (m ⟨0, by omega⟩) (Lt.prec_iff.2 ⟨rfl, 1, ?_⟩)
  simp [f]
theorem hc_seg (j : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)) t, ρ.Good →
    r _ ρ = {((a, j), t)} → HasExponentFormula ρ (dd a) t := by
  have d0 := P.pos (a, 0)
  have d1 : (0 : ℝ) < dd a := Nat.cast_pos.2 d0
  have H0 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)) t, ρ.Good →
      r _ ρ = {((a, 0), t)} → HasExponentFormula ρ (dd a) t := fun ι _ _ ρ t g e => by
    let o := (Fintype.equivFin ι).symm
    have n0 : 0 < Fintype.card ι := by rw [card_eq P g e]; positivity
    have e' := (rec_reidx P o g).trans e
    exact HasExponentFormula.hasExponentFormula_of_reindex o (hc_cusp n0 (cusp P ⟨⟨0, n0⟩⟩ (good_reidx o g) e') (good_reidx o g)
      (by simpa using ce1 P (good_reidx o g) e') _)
  induction j with
  | zero => exact H0
  | succ j ih =>
  intro ι _ _ ρ t g e
  have hn := card_eq P g e
  have n0 : 0 < Fintype.card ι := by rw [hn]; positivity
  obtain ⟨β1, γ, π1, τ, g1, L1, h1, k1⟩ := mk (t := t) P 1 (.inl rfl) H0 ih hn
  obtain ⟨β2, γ2, π2, τ2, g2, L2, h2, k2⟩ := mk (t := t) P (-1) (.inr rfl) H0 ih hn
  have u : Un γ (dd a) := fun k => by simpa using card_eq P (h1 k).1 (h1 k).2
  obtain rfl := u.eq (γ := γ2) (fun k => by simpa using card_eq P (h2 k).1 (h2 k).2) d0
  have D : Desc τ (dd a) t := ⟨d0, u, fun k => ⟨(h1 k).1, cusp P (ne_B _ _) (h1 k).1 (h1 k).2⟩, fun k => ce1 P (h1 k).1 (h1 k).2⟩
  obtain ⟨ρ0, g0, E1, E2, E⟩ := D.irr (Ld.ind_adm fun k => (h1 k).1) g1 g2 L1
    (ExponentOrderRelation.trans L2 (ind_iso fun k => P.inj _ _ _ (h2 k).1 (h1 k).1 ((h2 k).2.trans (h1 k).2.symm)))
  have rr : γ.r = j + 2 := Nat.eq_of_mul_eq_mul_right d0 (u.mul.trans (hn.trans (mul_comm _ _)))
  have ex : ∀ k, (γ.rho k).re / dd a = ((γ.r : ℝ) - 1) / 2 - k := fun k => by rw [u.rho, mul_div_cancel_right₀ _ d1.ne']
  have red := red P (T := t + ((γ.r : ℝ) - 1) / 2) fun k => ⟨(h1 k).1, by rw [(h1 k).2, ex, add_sub_assoc]⟩
  have H : HasExponentFormula ρ0 (dd a) t := D.step (by omega) emb_cusp red g0 E fun κ y z hx q =>
    ⟨(k1 _ g0 E1 κ y z hx q).imp fun _ h => h.1 rfl, (k2 _ g0 E2 κ y z hx q).imp fun _ h => h.2 rfl⟩
  obtain ⟨δ, i⟩ := HasExponentFormula.sq n0 d0 (good_tw g0 (-t : ℝ)) (by simpa using H.tw (-t))
  obtain ⟨b, hb⟩ := fwd P n0 δ
  rw [← rec_iso P (good_tw g0 _) i, P.tw g0] at hb
  obtain ⟨⟨⟨a', j'⟩, t'⟩, hb, -⟩ := Multiset.map_eq_singleton.1 hb
  obtain rfl : a = a' := by
    have k := sum_param_eq_support_of_subquotient P g0 hb (fun k => ⟨(h1 k).1, supercuspidal_of_cusp (D.g k).2⟩) E.subquotient_of_embedding
    simp only [fun k => (h1 k).2, sup_one] at k
    obtain ⟨_, -, r⟩ := Multiset.mem_map.1 (k ▸ AutomorphicComparison.mem_sum_sing.2 ⟨(⟨0, by omega⟩ : Fin γ.r), rfl⟩)
    exact (congrArg (·.1.1) r).symm
  obtain rfl : j + 1 = j' := by
    have := card_eq P g0 hb
    rw [Fintype.card_fin, hn] at this; exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left d0 this)
  obtain rfl : t = t' := mul_left_cancel₀ (Nat.cast_ne_zero.2 n0.ne' : (Fintype.card ι : ℝ) ≠ 0)
    ((H.ce g0).uniq g0 (by simpa using ce3 P g0 hb))
  let o := (Fintype.equivFin ι).symm
  exact HasExponentFormula.hasExponentFormula_of_reindex o (H.iso (P.inj _ _ _ g0 (good_reidx o g) (hb.trans ((rec_reidx P o g).trans e).symm)))
theorem core {ρ : Rp (GLv ι x.v)} (ne : Nonempty ι) (g : ρ.Good) :
    (∃ δ : SymplecticTransfer.SqInt x.v ι, IsIsomorphicRep ρ (AutomorphicComparison.squareIntegrableRep δ)) ↔ ∃ a, r ι ρ = {(a, 0)} := by
  let o := (Fintype.equivFin ι).symm
  constructor
  · rintro ⟨δ, i⟩
    obtain ⟨δ', i'⟩ := sq_reidx o δ
    rw [rec_iso P g i, ← rec_reidx P o (AutomorphicComparison.sq_good δ), rec_iso P (good_reidx o (AutomorphicComparison.sq_good δ)) i']
    exact fwd P Fintype.card_pos δ'
  · rintro ⟨⟨a, j⟩, e⟩
    obtain ⟨δ, f, hf⟩ := (hc_seg P j _ _ 0 (good_reidx o g) ((rec_reidx P o g).trans e)).sq Fintype.card_pos
      (P.pos _) (good_reidx o g)
    obtain ⟨δ', f', hf'⟩ := sq_reidx o.symm δ
    refine ⟨δ', f.trans f', fun h y => ?_⟩
    have := hf (rx o.symm h) y
    rw [reidx_pi, rx_rx_symm] at this
    exact (congrArg f' this).trans (hf' h (f y))
end LocalHarmonicAnalysis.SquareIntegrableExponents
