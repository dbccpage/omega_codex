import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.Basic
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.GrunwaldWang
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.GeneralPosition
namespace ArtinSoluble.R.Setting
open Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : SliceRing p D.d} {y y' : D.Pt X} {w : Place p} {q : D.Probe}
  {g : 𝔾 p} {x : D.W} {S : Set (Place p)} {G : Type} [CommGroup G] [TopologicalSpace G]
open PointWeights

theorem NoInv.smul (h : D.NoInv y w) (hg : g ∈ D.Kc) : D.NoInv y (g • w) := by
  have key {g} (hg : g ∈ D.K) : D.NoInv y (g • w) := fun j => by
    obtain ⟨x, h1, h2, h3⟩ := h (D.act g⁻¹ j)
    exact ⟨_, Place.conj_mem_D_smul.2 h1, D.conj_mem_K1 (D.K_le_F hg) h2, by rwa [wt_conj _ hg h2]⟩
  refine (D.mem_Kc.1 hg).elim key fun hg j => ?_
  obtain ⟨x, h1, h2, h3⟩ := key hg (-j)
  refine ⟨_, ?_, D.conj_mem_K1 D.c_mem_F h2, by rwa [wt_c _ (D.K1_le_K h2), inv_mem_iff]⟩
  simpa only [mul_smul, smul_inv_smul] using (Place.conj_mem_D_smul (g := D.c)).2 h1

theorem Harmless.smul (h : D.Harmless y w) (hg : g ∈ D.Kc) : D.Harmless y (g • w) :=
  ⟨(D.good_smul (D.basicData_Kc_le_F hg)).2 h.good, h.noInv.smul hg⟩

theorem IsHarmlessFrobenius.harmless (h : D.IsHarmlessFrobenius y g) (hw : w ∉ pPlaces p) (hg : g ∈ w.D) : D.Harmless y w :=
  ⟨⟨hw, g, hg, h.1⟩, fun j => ⟨_, pow_mem hg _, pow_mem_K1 h.1.1, h.2 j⟩⟩

theorem PointWeights.wt_mem_of_frob {L : LimitField p} (hL : L ≤ D.K) (hw : w ∉ pPlaces p) (hφ : w.IsFrob L g) (N : Subgroup (D.W × D.Γ))
    (hN : IsClosed (N : Set (D.W × D.Γ))) (hs : ∀ {a} {n : ℕ}, n ≠ 0 → (a ^ n ∈ N ↔ a ∈ N)) {j} (h : D.wt j (g ^ (2 * p)) ∈ N)
    {x : 𝔾 p} (hD : x ∈ w.D) (hx : x ∈ D.K1) : D.wt j x ∈ N := by
  obtain ⟨H, h1, h2, h3⟩ := exists_preimage j N hN
  have hF := hφ.pow (L := L ⊓ D.K1) inf_le_left fun g hg => ⟨hg.2, D.K1_unram w ⟨hg.1, D.K_le_F (hL hg.2)⟩⟩
  have := hF.D_le h1 (fun g hg => h2 w hw ⟨hg.1, hL hg.2.1⟩) ((h3 _).2 ⟨hF.mem.2, by
    rw [← hs (two_p_ne_zero (p := p)), ← wt_pow j hF.mem.2, pow_right_comm, wt_pow j (pow_mem_K1 (hL hφ.mem))]
    exact pow_mem h _⟩)
  obtain ⟨n, hn, hx'⟩ := exists_pow_mem (L ⊓ D.K1) x
  rw [← hs hn, ← wt_pow j hx]
  exact ((h3 _).1 (this ⟨pow_mem hD n, hx'⟩)).2

theorem PointWeights.pow_mem_ker_snd {a : D.W × D.Γ} {n : ℕ} (hn : n ≠ 0) :
    a ^ n ∈ (MonoidHom.snd D.W D.Γ).ker ↔ a ∈ (MonoidHom.snd D.W D.Γ).ker := pow_eq_one_iff_left (a := a.2) hn

theorem harmless_iff {L : LimitField p} (hL : L ≤ D.K) (hw : w ∉ pPlaces p) (hφ : w.IsFrob L g) :
    D.Harmless y w ↔ D.IsHarmlessFrobenius y g := by
  refine ⟨fun h => ⟨?_, fun j e => ?_⟩, fun h => h.harmless hw hφ.mem_D⟩
  · obtain ⟨x, hD, hx⟩ := h.good.2
    have key {g} (hg : g ∈ D.K) := (D.goodElt_pow hg (two_p_ne_zero (p := p))).symm.trans (goodElt_iff 0 (pow_mem hg _))
    exact (key (hL hφ.mem)).2 fun e => (key hx.1).1 hx (wt_mem_of_frob hL hw hφ (MonoidHom.snd D.W D.Γ).ker
      (isClosed_eq continuous_snd continuous_const) pow_mem_ker_snd (j := 0) e (pow_mem hD _) (pow_mem_K1 hx.1))
  · obtain ⟨x, h1, h2, h3⟩ := h.noInv j
    exact h3 (wt_mem_of_frob hL hw hφ _ (isClosed_ptKer y) pow_mem_ptKer e h1 h2)

theorem IsHarmlessFrobenius.pow (h : D.IsHarmlessFrobenius y g) {n : ℕ} (hn : n ≠ 0) : D.IsHarmlessFrobenius y (g ^ n) :=
  ⟨(D.goodElt_pow h.1.1 hn).2 h.1, fun j => by rw [pow_right_comm, wt_pow j (pow_mem_K1 h.1.1), pow_mem_ptKer hn]; exact h.2 j⟩

theorem IsHarmlessFrobenius.det_notMem {g : D.GK} (h : D.IsHarmlessFrobenius y g) {s : Iwasawa X.Λbar D.Γ} (hs : s ^ 2 = 1) :
    (1 - s • D.VΓ X g).det ∉ y.asIdeal := by
  intro e
  have : (1 - (s • D.VΓ X g) ^ (2 * p)).det ∈ y.asIdeal := by
    rw [← mul_neg_geom_sum, Matrix.det_mul]; exact Ideal.mul_mem_right _ _ e
  rw [smul_pow, pow_mul s, hs, one_pow, one_smul, ← map_pow, VΓ_K1 (g := g ^ (2 * p)) (pow_mem_K1 g.2), ← Matrix.diagonal_one,
    Matrix.diagonal_sub, Matrix.det_diagonal, Ideal.IsPrime.prod_mem_iff] at this
  obtain ⟨j, -, hj⟩ := this
  exact h.2 j (mem_ptKer.2 (by simpa using neg_mem hj))

theorem isOpen_isHarmlessFrobenius (y : D.Pt X) : IsOpen {g | D.IsHarmlessFrobenius y g} := by
  choose H h1 _ h3 using fun j => exists_preimage j _ (isClosed_ptKer y)
  convert D.isOpen_goodElt.inter (isOpen_iInter_of_finite fun j => (h1 j).isOpen_compl.preimage (continuous_pow (2 * p))) using 1
  ext g
  exact and_congr_right fun hg => by simp [h3, pow_mem_K1 hg.1]

theorem MemOpenSet.exists_isHarmlessFrobenius (hy : D.MemOpenSet y) (hg : g ∈ D.K) (U : LimitField p) :
    ∃ z ∈ U, eps p z = 1 ∧ D.IsHarmlessFrobenius y (g * z) := by
  obtain ⟨x, hxU, -, hxε, hx⟩ := D.exists_goodElt hg U
  obtain ⟨z, hzU, hz, hzε, a, ha, e⟩ := hy.exists_scalar U
  suffices ∃ n : ℕ, D.IsHarmlessFrobenius y (g * x * z ^ n) from
    this.elim fun n h => ⟨x * z ^ n, mul_mem hxU (pow_mem hzU n), by simp [hxε, hzε], by rwa [← mul_assoc]⟩
  generalize g * x = g at hx
  have hK (n : ℕ) := mul_mem hx.1 (D.K1_le_K (pow_mem hz n))
  have h1 (n : ℕ) j : D.wt j (g * z ^ n) = D.wt j g * a ^ n := by rw [wt_mul_K1 _ hx.1 (pow_mem hz n), wt_pow _ hz, e]
  have h2 (n m : ℕ) j : D.wt j ((g * z ^ n) ^ m) = D.wt j (g ^ m) * (a ^ m) ^ n := by
    induction m generalizing j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, pow_succ, wt_mul _ (pow_mem (hK n) m) (hK n), wt_mul _ (pow_mem hx.1 m) hx.1, ih, h1,
        D.act_mul (D.K_le_F hx.1) (D.K_le_F (D.K1_le_K (pow_mem hz n))), D.act_K1 (pow_mem hz n), mul_pow, mul_mul_mul_comm]
  have ev (N : Subgroup (D.W × D.Γ)) (hs : ∀ {a} {n : ℕ}, n ≠ 0 → (a ^ n ∈ N ↔ a ∈ N)) (a b) (h : a ∉ N ∨ b ∉ N) :
      ∀ᶠ n : ℕ in atTop, a * b ^ n ∉ N :=
    Transversal.eventually_notMem N.toAddSubgroup (fun _ _ hn => (hs hn).1) (a := .ofMul a) (b := .ofMul b) h
  obtain ⟨n, hn, hn'⟩ := ((ev _ pow_mem_ker_snd (D.wt 0 g) a (.inl ((goodElt_iff 0 hx.1).1 hx))).and (eventually_all.2 fun j =>
    ev (D.ptKer y) pow_mem_ptKer (D.wt j (g ^ (2 * p))) (a ^ (2 * p)) (.inr (by rwa [pow_mem_ptKer two_p_ne_zero])))).exists
  exact ⟨n, (goodElt_iff 0 (hK n)).2 (by rw [h1]; exact hn), fun j => by rw [h2]; exact hn' j⟩

theorem MemOpenSet.rich_isHarmlessFrobenius (hy : D.MemOpenSet y) {L : LimitField p} (hL : L ≤ D.K) : Aux.Rich L {g | D.IsHarmlessFrobenius y g} :=
  GrunwaldWangPoints.generates (fun _ => hy.exists_isHarmlessFrobenius) hL fun _ => mem_epsKer.2

theorem MemOpenSet.plenty (hy : D.MemOpenSet y) : D.Plenty (D.Harmless y) :=
  ⟨fun _ h => h.good, fun _ hg _ h => h.smul hg, _, isOpen_isHarmlessFrobenius y, fun _ => hy.exists_isHarmlessFrobenius,
    fun _ hw _ hg h => IsHarmlessFrobenius.harmless h hw hg⟩
end ArtinSoluble.R.Setting
