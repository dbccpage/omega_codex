import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Defs
open scoped Matrix TensorProduct
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.EF.LocalAtP.Kinds
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.L.Blk.Sen
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C R S ν n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedCommRing S] [NormedAlgebra (PadicAlgCl p) S] [NormOneClass S] [IsUltrametricDist S] [CompleteSpace S]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable (F : Frame K) {σ ς : Emb p K} {δ δ' χ : Kˣ →ₜ* Rˣ} {k : ℕ} {c c' : weil K → Per p R}

def Triv (δ : Kˣ →ₜ* Rˣ) (σ : Emb p K) (k : ℕ) (c : weil K → Per p R) : Prop := ∃ z, ∀ w, F.ell R σ ^ k ∣ c w - dd δ w z

theorem twistedCoboundary_mul₂ (x y : Per p R) (w) : dd (δ * χ) w (x * y) = dd δ w x * y + (dd δ w x + x) * dd χ w y := by
  have : ((δ * χ) (recip w) : R) • w.1 • (x * y) = (δ (recip w) : R) • w.1 • x * (χ (recip w) : R) • w.1 • y := by
    rw [smul_mul_smul_comm, smul_mul' w.1]; rfl
  simp only [characterCoboundary_apply, this]; ring

theorem map_aux_naturality {f : R →+* S} {η} (s : Spec f δ η) (w x) : Per.map s.hom (dd δ w x) = dd η w (Per.map s.hom x) := by simp [characterCoboundary_apply, s.eq]

variable {F}
theorem Triv.congr (h : Triv F δ σ k c) (e : ∀ w, F.ell R σ ^ k ∣ c' w - c w) : Triv F δ σ k c' :=
  h.imp fun _ h w => by simpa using dvd_add (e w) (h w)

theorem Triv.smul (h : Triv F δ σ k c) (a : R) : Triv F δ σ k (a • c ·) :=
  h.imp' (a • ·) fun _ h w => by rw [map_smul, ← smul_sub]; exact dvd_smul_of_dvd _ (h w)

theorem Triv.mul (h : Triv F δ σ k c) {s} (d : ∀ w, F.ell R σ ^ k ∣ dd χ w s) : Triv F (δ * χ) σ k (c · * s) :=
  h.imp' (· * s) fun _ h w => by rw [twistedCoboundary_mul₂, ← sub_sub, ← sub_mul]; exact dvd_sub ((h w).mul_right _) ((d w).mul_left _)

theorem Triv.map (h : Triv F δ σ k c) {f : R →+* S} {η} (s : Spec f δ η) (l : IsLin p f) : Triv F η σ k fun w => Per.map s.hom (c w) :=
  h.imp' (Per.map s.hom) fun _ h w => by simpa only [map_pow, map_sub, map_ell F _ l, map_aux_naturality s] using map_dvd (Per.map s.hom) (h w)

variable (hp : p ≠ 2)
include hp

theorem Triv.cancel {s} (h : Triv F δ σ k (c · * s)) (z : wt χ σ = 0) (d : ∀ w, F.ell R σ ^ k ∣ dd χ w s) (v : val F σ s = 1) :
    Triv F (δ * χ⁻¹) σ k c := by
  obtain ⟨u, d', v'⟩ := exists_polar (δ := χ⁻¹) (σ := σ) F hp (by rw [wt_inv, z, neg_zero]) k
  have := polar_unique (δ := χ * χ⁻¹) (σ := σ) (n := k) (s := 1 - s * u) F hp (by rw [mul_inv_cancel, wt_one]) (fun w => by
    rw [map_sub, twistedCoboundary_mul₂, mul_inv_cancel]
    exact dvd_sub (by simp [characterCoboundary_apply]) (dvd_add ((d w).mul_right _) ((d' w).mul_left _))) (by simp [v, v'])
  exact (h.mul d').congr fun w => by convert this.mul_left (c w) using 1; ring

variable (F)
theorem triv_of_range {j} (h : Shift j δ' δ) (le : k ≤ j σ) {c} (m : c ∈ Z1 (ofChar δ)) (r : cls _ c ∈ LinearMap.range (F.shift h)) :
    Triv F δ σ k (c · ()) := by
  obtain ⟨y, e⟩ := r
  obtain ⟨b, mb, rfl⟩ := y.exists_cls
  rw [shift_cls F h mb, eq_comm, cls_eq_iff m ((eigen_ellMonomial R F j hp).mem.2 (shift_iff.1 h ▸ mb))] at e
  refine e.imp' (· ()) fun x e w => ?_
  rw [← cob_char x w (), e]
  simpa using (((pow_dvd_pow _ le).trans (Finset.dvd_prod_of_mem (fun σ => F.ell R σ ^ j σ) (Finset.mem_univ σ)) : _ ∣ lk R F j).mul_right (b w ()))

theorem rank_le (δ : Kˣ →ₜ* Cˣ) [HasQuad K] : Module.Finite C (H δ) ∧
    Module.finrank C (H δ) = Module.finrank ℚ_[p] K + if Off δ then 0 else 1 :=
  ⟨Module.finite_of_rank_eq_nat (rank_H hp δ), Module.finrank_eq_of_rank_eq (rank_H hp δ)⟩

omit hp in
theorem shift_col {m m' : Emb p K → ℤ} {j : Emb p K → ℕ} (e : ∀ x, m' x = m x + j x) :
    Shift j (BlockBundleRank.X C m' * BlockBundleRank.Abs K C) (BlockBundleRank.X C m * BlockBundleRank.Abs K C) := by
  rw [BlockBundleRank.shift_iff, mul_right_comm, ← BlockBundleRank.X_add]; congr 2; exact funext e

omit hp in
theorem col_avoids (m m' : Emb p K → ℤ) : Avoids (BlockBundleRank.X C m * BlockBundleRank.Abs K C) (mono m') := by
  have := char0 p C
  refine BlockBundleRank.avoids0.2 fun e => ?_
  obtain rfl : m = m' := funext fun σ => by
    have := congrArg (fun δ : Kˣ →ₜ* Cˣ => wt δ σ) e
    simpa only [BlockBundleRank.wt_mul', BlockBundleRank.wt_X, BlockBundleRank.wt_Abs, add_zero, Int.cast_inj] using this
  have h := BlockBundleRank.Abs_val (R := C) (BlockBundleRank.P K)
  rw [mul_eq_left.1 e, absK, ← BlockBundleRank.ord, BlockBundleRank.ord_P, eq_comm] at h
  have h : ((p ^ Module.finrank ℚ_[p] K : ℕ) : C) = 1 := by simpa using h
  exact (Nat.one_lt_pow Module.finrank_pos.ne' (Fact.out : p.Prime).one_lt).ne' (Nat.cast_eq_one.1 h)

variable [HasQuad K] {m : Emb p K → ℤ}

theorem range_col (ne : ς ≠ σ) {m' m'' : Emb p K → ℤ} {a b j} (h : Shift a (BlockBundleRank.X C m' * BlockBundleRank.Abs K C) (BlockBundleRank.X C m * BlockBundleRank.Abs K C))
    (h' : Shift b (BlockBundleRank.X C m'' * BlockBundleRank.Abs K C) (BlockBundleRank.X C m' * BlockBundleRank.Abs K C)) (h'' : Shift j (BlockBundleRank.X C m'' * BlockBundleRank.Abs K C) (BlockBundleRank.X C m * BlockBundleRank.Abs K C))
    (neg : m σ ≤ 0) (pos : ∀ x, x ≠ σ → x ≠ ς → 0 < m x) (pos' : 0 < m' σ) (neg' : m' ς ≤ 0) (pos'' : ∀ x, 0 < m'' x) :
    LinearMap.range (F.shift h'') = LinearMap.range (F.shift h) := by
  have fin := fun δ : Kˣ →ₜ* Cˣ => (rank_le hp δ).1
  refine Submodule.eq_of_le_of_finrank_le (by rintro _ ⟨x, rfl⟩; exact ⟨_, F.shift_shift h h' h'' x⟩) ?_
  have A := LinearMap.finrank_range_add_finrank_ker (F.shift h)
  have B := LinearMap.finrank_range_add_finrank_ker (F.shift h'')
  rw [(rank_le hp _).2, if_pos ⟨fun _ _ => col_avoids _ _, fun k l => BlockBundleRank.avoids2.2 fun e =>
    neg'.not_gt ((BlockBundleRank.pos2 rfl).1 ((BlockBundleRank.pos2 e).2 (l ς)))⟩] at A
  rw [(rank_le hp _).2, if_neg fun o => BlockBundleRank.avoids2.1 (o.2 m'' pos'') rfl] at B
  have P := (BlockBundleRank.pos2 (C := C) rfl).2 pos'
  have A' : 1 ≤ Module.finrank C (LinearMap.ker (F.shift h)) := by
    rw [Submodule.one_le_finrank_iff, F.ker_shift hp h fun _ _ _ => by simp [em], Submodule.ne_bot_iff]
    exact ⟨_, Submodule.subset_span ⟨σ, ⟨P, (BlockBundleRank.pos2 rfl).not.2 neg.not_gt⟩, rfl⟩,
      ((F.exp_independent hp (Set.singleton_nonempty σ) (by simpa using P)).2 fun _ _ => col_avoids _ _).ne_zero rfl⟩
  have B' : Module.finrank C (LinearMap.ker (F.shift h'')) ≤ 2 := by
    refine (Submodule.finrank_mono ?_).trans ((finrank_span_finset_le_card (R := C) {F.exp (BlockBundleRank.X C m'' * BlockBundleRank.Abs K C) σ, F.exp _ ς}).trans Finset.card_le_two)
    rw [F.ker_shift hp h'' fun _ _ _ => by simp [em]]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, ⟨-, n⟩, rfl⟩
    obtain rfl | rfl : x = σ ∨ x = ς := by by_contra! k; exact n ((BlockBundleRank.pos2 rfl).2 (pos x k.1 k.2))
    all_goals simp
  omega

theorem triv_col (ne : ς ≠ σ) (neg : m σ ≤ 0) (pos : ∀ x, x ≠ σ → x ≠ ς → 0 < m x) {c} (hc : c ∈ Z1 (ofChar (BlockBundleRank.X C m * BlockBundleRank.Abs K C)))
    (h : ∀ k, Triv F (BlockBundleRank.X C m * BlockBundleRank.Abs K C) σ k (c · ())) (k) : Triv F (BlockBundleRank.X C m * BlockBundleRank.Abs K C) ς k (c · ()) := by
  have := char0 p C
  obtain ⟨j, hj⟩ : ∃ j : Emb p K → ℕ, ∀ x, j x = (1 - m x).toNat := ⟨_, fun _ => rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : Emb p K → ℕ, ∀ x, a x = if x = σ then j σ else 0 := ⟨_, fun _ => rfl⟩
  have s := shift_col (C := C) (m := m) (j := a) fun _ => rfl
  have s'' := shift_col (C := C) (m := m) (j := j) fun _ => rfl
  have r : cls _ c ∈ LinearMap.range (F.shift s) := by
    obtain ⟨z, d⟩ := h (j σ)
    choose b d using d
    obtain ⟨mb, e⟩ := (eigen_ellMonomial C F a hp).mem_of (c := fun w _ => b w) (x := z) hc (by simpa [lk, ha] using d)
    rw [← shift_iff.1 s] at mb
    exact ⟨cls _ fun w _ => b w, by rw [shift_cls F s mb, e]⟩
  obtain ⟨y, e⟩ : cls _ c ∈ LinearMap.range (F.shift s'') := by
    by_cases l : m ς ≤ 0
    · rwa [range_col F hp ne s (shift_col (j := fun x => j x - a x) fun x => by grind) s'' neg pos (by grind) (by grind) (by grind)]
    · obtain rfl : a = j := funext fun x => by have := pos x; grind
      exact r
  have u := shift_col (C := C) (m := fun x => m x + j x) (j := fun _ => k) fun _ => rfl
  obtain ⟨y, rfl⟩ := (F.shift_bijective hp u (Ne.isUnit (Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun i _ => by
    rw [BlockBundleRank.wt_mul', BlockBundleRank.wt_X, BlockBundleRank.wt_Abs, add_zero]; norm_cast; grind))).2 y
  have v := shift_col (C := C) (m := m) (m' := fun x => m x + j x + k) (j := fun x => j x + k) (by simp [add_assoc])
  exact triv_of_range F hp v (by simp) hc ⟨y, (F.shift_shift s'' u v y).symm.trans e⟩

theorem triv_of_points (h : Shift (Pi.single σ 1) δ' δ) (z : wt δ σ = 0) {ι : Type} (f : ι → R →+* C) (dense : ∀ r, (∀ i, f i r = 0) → r = 0)
    {x : H δ} (pt : ∀ i, ∃ (η η' : _) (s : Spec (f i) δ η) (_ : Spec (f i) δ' η') (t : Shift (Pi.single σ 1) η' η), IsLin p (f i) ∧ AvoidsH2Collisions η ∧ AvoidsH2Collisions η' ∧
      s.map x ∈ LinearMap.range (F.shift t)) : x ∈ LinearMap.range (F.shift h) := by
  obtain ⟨e, k⟩ : ∃ e : H δ →ₗ[R] R, LinearMap.ker e = LinearMap.range (F.shift h) := by
    obtain ⟨e, k⟩ := F.exists_expStar hp h
    exact ⟨(Submodule.quotEquivOfEqBot _ (by simp [z])).toLinearMap ∘ₗ e, by rw [LinearEquiv.ker_comp, k]⟩
  refine k.le (dense _ fun i => ?_)
  obtain ⟨η, η', s, s', t, l, o, o', y, hy⟩ := pt i
  obtain ⟨E, hE⟩ : ∃ E : H η →ₗ[C] C, ∀ x, E (s.map x) = f i (e x) := by
    let _ := (f i).toAlgebra
    obtain ⟨b, hb⟩ := Spec.exists_baseChange hp s l o
    refine ⟨(Algebra.linearMap R C ∘ₗ e).liftBaseChange C ∘ₗ b.symm.toLinearMap, fun x => ?_⟩
    have : b.symm (s.map x) = 1 ⊗ₜ x := b.symm_apply_eq.2 ((hb 1 x).trans (one_smul ..)).symm
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, this, LinearMap.liftBaseChange_tmul, one_smul]; rfl
  have : E ∘ₗ F.shift t = 0 := LinearMap.ext_on_range (s'.span_eq_top hp l o') fun y => by
    rw [LinearMap.comp_apply, ← F.map_shift s s' l h t, hE, show e _ = 0 from k.ge ⟨y, rfl⟩, map_zero]; rfl
  rw [← hE, ← hy]; exact LinearMap.congr_fun this y

end ArtinAllFields.EF.LocalAtP.Kinds
