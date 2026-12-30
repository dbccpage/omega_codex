import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PeriodRings.PolarPart
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.Characters
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
open PadicHodge (Γ Qp σD epsL)
open P (toPadicComplex₂ BdRScalarExtension)
open P.DeRhamPeriods₂ hiding cob
open Blk hiding cp H
open CharacterCase.PeriodRingComparison
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {k j : ℕ} {b c : BdRScalarExtension p} {x y l l' : Per p ℂ_[p]}
  {χ η : K.fixingSubgroup →ₜ* (Qp p)ˣ} {n m : Emb p K → ℤ}

variable (χ n) in
def HasType : Prop := ∀ u : Kˣ, ‖(u : K)‖ = 1 → (χ (art K u) : Qp p) = mono n u

theorem div_val {G C : Type} [Group G] [TopologicalSpace G] [NormedField C] (χ η : G →ₜ* Cˣ) (g) : ((χ / η) g : C) = χ g / η g :=
  eq_div_of_mul_eq (η g).ne_zero (congrArg (fun f : G →ₜ* Cˣ => (f g : C)) (div_mul_cancel χ η))

theorem HasType.div (a : HasType χ n) (b : HasType η m) : HasType (χ / η) (n - m) := fun u h => by
  simp [div_val, a u h, b u h, mono, zpow_sub₀]

variable (p) in
def tP : Per p ℂ_[p] := (exists_t p).choose
theorem isT : IsT₀ (tP p) := (exists_t p).choose_spec

variable (k b x) in
def Tr : Prop := ∀ w : Weil p, Cor (fun t => al (nw w ^ k) * (σD t (tt p k) * cp (t * gal w) b)) (res₀ (w • x))

theorem Tr.add (h : Tr k b x) (h' : Tr k c y) : Tr k (b + c) (x + y) := fun w =>
  ((h w).add (h' w)).congr (fun t => by rw [map_add]; ring) (by rw [smul_add, map_add])
theorem Tr.smul (h : Tr k b x) (a : Qp p) : Tr k (a • b) (toPadicComplex₂ a • x) := fun w =>
  ((h w).smul a).congr (fun t => by rw [component_smul]; ring) (by rw [smul_comm w, map_smul res₀ (toPadicComplex₂ a)])
theorem Tr.mul (h : Tr k b x) (h' : Tr j c y) : Tr (k + j) (b * c) (x * y) := fun w =>
  ((h w).mul (h' w)).congr (fun t => by simp only [Nat.cast_add, tt_add, pow_add, map_mul]; ring) (by rw [smul_mul', map_mul])
theorem tr_one (k) : Tr k 1 (tP p ^ k) := fun w => (Cor.pure (nw w ^ k) (PadicHodge.tB p _ ^ k)).congr (fun t => by rw [dr_tB_pow, map_one, mul_one])
  (by rw [smul_pow', isT.2, smul_pow, map_smul, map_pow res₀, isT.1, map_pow, map_pow])
theorem Tr.up (h : Tr k b x) (j) : Tr (k + j) b (x * tP p ^ j) := by simpa only [mul_one] using h.mul (tr_one j)
theorem Tr.act (h : Tr k b x) (v : Weil p) : Tr k (nw v ^ k • ga (gal v) b) (v • x) := fun w => (h (w * v)).congr (fun t => by
  have : nw (w * v) = nw w * nw v := by
    rw [nw, nw, nw, show deg (w * v) = deg w + deg v by simp, zpow_add₀ (mod_cast hp.out.ne_zero), map_mul, ε_mul, Units.val_mul]; ring
  simp only [this, mul_pow, map_mul, component_smul, component_galoisAction, mul_assoc t]; ring) (by rw [mul_smul])

def Rel (l : Per p ℂ_[p]) (b : BdRScalarExtension p) (y : Per p ℂ_[p]) : Prop := ∃ k x, Tr k b x ∧ tP p ^ k * y = l * x

theorem rel_one (l : Per p ℂ_[p]) : Rel l 1 l := ⟨0, _, tr_one 0, mul_comm ..⟩
theorem Rel.add : Rel l b x → Rel l c y → Rel l (b + c) (x + y) := fun ⟨k, _, h, e⟩ ⟨j, _, h', e'⟩ =>
  ⟨_, _, (h.up j).add (add_comm j k ▸ h'.up k), by linear_combination tP p ^ j * e + tP p ^ k * e'⟩
theorem Rel.smul (a : Qp p) : Rel l b x → Rel l (a • b) (toPadicComplex₂ a • x) := fun ⟨_, _, h, e⟩ => ⟨_, _, h.smul a, by rw [mul_smul_comm, e, mul_smul_comm]⟩
theorem Rel.mul : Rel l b x → Rel l' c y → Rel (l * l') (b * c) (x * y) := fun ⟨_, _, h, e⟩ ⟨_, _, h', e'⟩ =>
  ⟨_, _, h.mul h', by rw [pow_add, mul_mul_mul_comm, e, e']; ring⟩
theorem Rel.left (h : Rel l b x) (y) : Rel (y * l) b (y * x) := by simpa only [one_mul] using (rel_one y).mul h
theorem Rel.tw {w : Weil p} {d : ℂ_[p]} {a : Qp p} (e : d • w • l = toPadicComplex₂ a • l) : Rel l b y → Rel l (a • ga (gal w) b) (d • w • y) := by
  rintro ⟨k, x, h, f⟩
  have n := pow_ne_zero k (nw_ne_zero w)
  have h := ((h.act w).smul (nw w ^ k)⁻¹).smul a
  rw [inv_smul_smul₀ n] at h
  have f := congrArg (w • ·) f
  simp only [smul_mul', smul_pow', isT.2] at f
  rw [smul_pow, smul_mul_assoc, ← map_pow, ← eq_inv_smul_iff₀ ((map_ne_zero _).2 n)] at f
  exact ⟨k, _, h, by rw [mul_smul_comm, f, smul_comm d, ← smul_mul_assoc d, e, map_inv₀]; simp only [Algebra.smul_def]; ring⟩

theorem exists_rel (h : b ∈ ee p) : ∃ (k : ℕ) (y : _), Rel (tP p ^ k) b y := by
  obtain ⟨k, f⟩ := (cts_component_mul ∅ 1 b).bdd
  obtain ⟨x, e⟩ := transfer (k := k.natAbs) h fun t => fil_le (one_mul t ▸ f t) (by omega)
  exact ⟨_, x, _, x, e, rfl⟩

variable (l) in
def poles : Submodule (Qp p) (BdRScalarExtension p) where
  carrier := {b | ∃ y, Rel l b y}
  zero_mem' := ⟨0, by simpa using (rel_one l).smul 0⟩
  add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.add b⟩
  smul_mem' a _ := fun ⟨_, b⟩ => ⟨_, b.smul a⟩

variable (χ) in
theorem exists_push : ∃ δ : Kˣ →ₜ* ℂ_[p]ˣ, (∀ u, δ u = toPadicComplex₂ (χ (art K u) : Qp p)) ∧ ∀ w, δ (recip w) = toPadicComplex₂ (χ (weilToGalois w) : Qp p) :=
  ⟨push toPadicComplex₂ (continuous_algebraMap (Qp p) ℂ_[p]) (onUnits χ), fun _ => rfl, fun w => by rw [push_apply, onUnits_recip]⟩

variable (F : Frame K) (p2 : p ≠ 2)
include F p2

theorem t_reg : IsLeftRegular (tP p) := fun a b h => Per.res_injective (.pure 0) ((isT.reg F p2).1 (by simpa only [map_mul] using congrArg res₀ h))

theorem Rel.unique : Rel l b x → Rel l b y → x = y := fun ⟨k, _, h, e⟩ ⟨j, _, h', e'⟩ => (t_reg F p2).pow (k + j) <| by
  have := Per.res_injective _ ((h.up j 1).eq (h'.up k 1) fun t => by rw [add_comm])
  rw [one_smul, one_smul] at this
  linear_combination tP p ^ j * e - tP p ^ k * e' + l * this

variable (l) in
theorem exists_mul : ∃ Φ : BdRScalarExtension p →ₛₗ[toPadicComplex₂ (p := p)] Per p ℂ_[p], ∀ b y, Rel l b y → Φ b = y := by
  obtain ⟨r, hr⟩ := LinearMap.exists_extend (p := poles l) LinearMap.id
  choose f h using fun b : poles l => show ∃ y, Rel l b.1 y from b.2
  refine ⟨LinearMap.comp (σ₂₃ := toPadicComplex₂) ⟨⟨f, fun a b => (h _).unique F p2 ((h a).add (h b))⟩, fun a b => (h _).unique F p2 ((h b).smul a)⟩ r, fun b y e => ?_⟩
  exact (congrArg f (LinearMap.congr_fun hr ⟨b, y, e⟩)).trans ((h _).unique F p2 e)

theorem HasType.mem_poles (ty : HasType χ n) (le : n ≤ m) (hl : ∀ w : weil K, w.1 • l = toPadicComplex₂ (mono m (recip w)) • l) (hb : b ∈ ee p)
    (h : ∀ w : weil K, (χ (weilToGalois w) : Qp p) • ga (weilToGalois w).1 b - b ∈ poles l) : b ∈ poles l := by
  classical
  obtain ⟨δ, hl, wt⟩ : ∃ δ : Kˣ →ₜ* ℂ_[p]ˣ, (∀ w : weil K, (δ (recip w) : ℂ_[p]) • w.1 • l = toPadicComplex₂ (χ (weilToGalois w) : Qp p) • l) ∧
      ∀ σ : Emb p K, ∃ a ≤ (0 : ℤ), L.wt δ σ = a := by
    obtain ⟨δ, d, e⟩ := exists_push χ
    refine ⟨δ / BlockBundleRank.X _ m, fun w => ?_, fun σ => ⟨n σ - m σ, sub_nonpos.2 (le σ), ?_⟩⟩
    · rw [hl, smul_smul, div_val, ← show (BlockBundleRank.X ℂ_[p] m _ : ℂ_[p]) = toPadicComplex₂ _ from BlockBundleRank.X_val _, div_mul_cancel₀ _ (Units.ne_zero _), e]
    · rw [wt_div, BlockBundleRank.wt_X, (wt_eq_int_iff δ n).2 ((LocalCharacterWeights.eventually_norm p K).mono fun u h => by rw [d, ty u h]; rfl), Int.cast_sub]
  obtain ⟨q, mq, hq⟩ : ∃ q ∈ Submonoid.closure (.range F.l), b ∈ poles (q * l) := by
    obtain ⟨k, y, h⟩ := exists_rel hb
    obtain ⟨a, a0, e⟩ := isT.prod F p2
    have h := h.left ((a ^ k)⁻¹ • l)
    rw [e, smul_pow, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero _ a0), one_smul, mul_comm] at h
    exact ⟨_, pow_mem (prod_mem fun σ _ => Submonoid.subset_closure (Set.mem_range_self σ)) _, _, h⟩
  rename_i old; clear old
  induction mq using Submonoid.closure_induction_right generalizing l δ with
  | one => rwa [one_mul] at hq
  | mul_right q _ _ r ih =>
  obtain ⟨σ, rfl⟩ := r
  have hl' (w : weil K) : ((δ / emb ℂ_[p] σ) (recip w) : ℂ_[p]) • w.1 • (F.l σ * l) = toPadicComplex₂ (χ (weilToGalois w) : Qp p) • (F.l σ * l) := by
    rw [smul_mul', show w.1 • F.l σ = (emb ℂ_[p] σ (recip w) : ℂ_[p]) • F.l σ from F.smul_l σ w, smul_mul_assoc, smul_smul, div_val,
      div_mul_cancel₀ _ (Units.ne_zero _), ← mul_smul_comm, hl, mul_smul_comm]
  obtain ⟨s, hs⟩ := ih (l := F.l σ * l) (fun g => (h g).elim fun _ h => ⟨_, h.left _⟩) _ hl' (fun τ => by
    obtain ⟨a, l, e⟩ := wt τ
    exact ⟨a - if τ = σ then 1 else 0, by omega, by rw [wt_div, e, show emb ℂ_[p] σ = LocalCharacterWeights.char _ σ from rfl, wt_char]; simp⟩) (by rwa [← mul_assoc])
  obtain ⟨c, pol⟩ := polar_one F (σ := σ) (δ := δ / emb ℂ_[p] σ) (x := s) fun w => (h w).imp fun y h => by
    have := (hs.tw (hl' w)).add (hs.smul (-1))
    rw [map_neg, map_one, neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    exact this.unique F p2 (h.left _)
  rw [div_mul_cancel] at pol
  obtain ⟨y, rfl⟩ := F.ell_dvd_of_isPolar p2 pol <| not_not.1 fun z => by
    obtain ⟨a, l, e⟩ := wt σ
    have := e.symm.trans (wt_of_polar F p2 (k := 0) pol z)
    norm_cast at this; omega
  obtain ⟨k, x, t, e⟩ := hs
  exact ⟨y, k, x, t, (F.isClosedEmbedding_mul (R := ℂ_[p]) p2 σ).injective (by rw [ell_eq] at e ⊢; linear_combination e)⟩

theorem of_period (hb : b ∈ ee p) (hc : c ∈ ee p) (u : c * b = 1) (h : ∀ g, (χ g : Qp p) • ga g.1 b = b) : ∃ a : ℤ, (χ (art K (BlockBundleRank.P K)) : Qp p) = p ^ a := by
  obtain ⟨k, x, hx⟩ := exists_rel hb
  obtain ⟨j, y, hy⟩ := exists_rel hc
  obtain ⟨δ, d, e⟩ := exists_push χ
  have inv (w : weil K) : ((δ / BlockBundleRank.X ℂ_[p] fun _ : Emb p K => k) (recip w) : ℂ_[p]) • w.1 • x = x := by
    refine Rel.unique F p2 (hx.tw (a := χ (weilToGalois w)) ?_) ((congrArg (Rel _ · x) (h (weilToGalois w))).mpr hx)
    have : toPadicComplex₂ (nw w.1) ^ k = BlockBundleRank.X ℂ_[p] (fun _ => k) (recip w) := by
      rw [BlockBundleRank.X_val, nw_eq_prod_recip, ← map_pow, mono, Finset.prod_zpow, zpow_natCast]
    rw [smul_pow', isT.2, smul_pow, smul_smul, div_val, this, div_mul_cancel₀ _ (Units.ne_zero _), e]
  have : ¬ AvoidsH0Collisions (δ / BlockBundleRank.X ℂ_[p] fun _ : Emb p K => k) := fun n => by
    obtain rfl : x = 0 := congrFun ((Submodule.rank_eq_zero.1 ((rank_h0 p2 _).trans (if_pos n))).le (x := fun _ => x)
      (LinearMap.mem_ker.2 (funext₂ fun w _ => by simpa [Blk.cob, Blk.tw, sub_eq_zero] using inv w))) ()
    have : Nontrivial (Per p ℂ_[p]) := ⟨_, _, F.l_ne K.val⟩
    exact (((t_reg F p2).pow j).mul ((t_reg F p2).pow k)).ne_zero (((rel_one _).unique F p2 (u ▸ hy.mul hx)).trans (mul_zero _))
  simp only [AvoidsH0Collisions, BlockBundleRank.avoids0, not_forall, not_not, div_eq_iff_eq_mul, ← BlockBundleRank.X_add] at this
  obtain ⟨m, -, rfl⟩ := this
  have := (d _).symm.trans BlockBundleRank.X_P
  rw [← map_natCast (toPadicComplex₂ (p := p)), ← map_zpow₀] at this
  exact ⟨_, RingHom.injective _ this⟩

theorem exists_eigen (m : Emb p K → ℕ) : ∃ l ≠ (0 : Per p ℂ_[p]), ∀ w : weil K, w.1 • l = toPadicComplex₂ (∏ σ : Emb p K, σ (recip w) ^ m σ) • l :=
  have : Nontrivial (Per p ℂ_[p]) := ⟨_, _, F.l_ne K.val⟩
  ⟨∏ σ, F.ell _ σ ^ m σ, (IsLeftRegular.prod fun σ _ => .pow _ (F.isClosedEmbedding_mul p2 σ).injective).ne_zero, (F.eigen_iff p2 _).2 ⟨1, (one_smul ..).symm⟩⟩

end ArtinSoluble.L.Crys.CrystallineLifts
