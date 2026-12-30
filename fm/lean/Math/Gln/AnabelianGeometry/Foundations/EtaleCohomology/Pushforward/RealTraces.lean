import Gln.AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.DualSystem
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardTrace
open HE FrobeniusDegreeDensity FrobeniusElementExistence₄ RealPushforwardRoots RealPushforwardPurity
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A : Type} [CommRing A] [IsDomain A] [Algebra ka A] {Λ : Subring (PadicAlgCl l)}
theorem trsub {K m n : Type} [Field K] [Fintype m] [Fintype n] (M : Matrix n n K) (e : m ≃ n) : (M.submatrix e e).trace = M.trace :=
  Equiv.sum_comp e fun i => M i i
theorem mul1 (hp : Pts) (hl : Lin) (hd : Det) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {R R' : LadicGaloisSystem l A} (hR : R.IsNormalizedPureSystem ka kb a) (hR' : R'.IsNormalizedPureSystem ka kb a) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (z : A →ₐ[ka] kb) => R.tr n z * R'.tr n z := by
  obtain ⟨P, e, hP⟩ := (hl l A).1 R (du R')
  have t : ∀ g, (P.ρ g).val.trace = (R.ρ g).val.trace * (R'.ρ g).val.trace := fun g => by
    rw [hP, trsub, trace_kronecker, trace_transpose, dual_trace_eq_trace_inv, inv_inv]
  have u : P.Unr kb ka a := fun z hz g hg => Units.ext (by
    rw [hP, map_inv, unr_du hR'.2.2.1 z hz g hg, hR.2.2.1 z hz g hg]; simp)
  have r : ∀ g, ∀ x ∈ (P.ρ g).val.charpoly.roots, ∃ y ∈ (R.ρ g).val.charpoly.roots, ∃ y' ∈ (R'.ρ g).val.charpoly.roots, y * y' = x := fun g x hx => by
    rw [roots_of (P.ρ g) ((R.ρ g).val.charpoly.roots.bind fun y => (R'.ρ g).val.charpoly.roots.map (y * ·))] at hx
    · simpa only [Multiset.mem_bind, Multiset.mem_map] using hx
    · simp only [Multiset.mem_bind, Multiset.mem_map]
      rintro ⟨y, hy, y', hy', h0⟩
      rcases mul_eq_zero.1 h0 with rfl | rfl
      exacts [nz _ hy, nz _ hy']
    · intro n _
      rw [← map_pow, t, map_pow, map_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, tr_pow, tr_pow]
      simp [Multiset.map_bind, Multiset.sum_bind, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
  obtain ⟨L, h1, h2⟩ := split hp hl hb h u
  refine RealPushforwardPurity.congr (lsum h L (fun T n z => T.tr n z) fun T hT => single h ⟨(h1 T hT).1, ?_, co_unr (h1 T hT) u, fun io => ?_⟩) h.1 fun n hn z hz => ?_
  · refine hd ka kb l A a 2 ![R, R'] T hb h (Fin.forall_fin_two.2 ⟨⟨hR.1, hR.2.1⟩, hR'.1, hR'.2.1⟩) (co_unr (h1 T hT) u) fun g x hx => ?_
    obtain ⟨y, hy, y', hy', rfl⟩ := r g x (co_roots (h1 T hT) g hx)
    exact mul_mem (Submonoid.subset_closure ⟨0, Or.inl hy⟩) (Submonoid.subset_closure ⟨1, Or.inl hy'⟩)
  · refine (pure_iff hp hb h (co_unr (h1 T hT) u)).2 fun n hn z hz g hg x hx => ?_
    obtain ⟨y, hy, y', hy', rfl⟩ := r _ x (co_roots (h1 T hT) _ hx)
    rw [map_mul, norm_mul, (pure_iff hp hb h hR.2.2.1).1 (hR.2.2.2 io) n hn z hz g hg y hy, (pure_iff hp hb h hR'.2.2.1).1 (hR'.2.2.2 io) n hn z hz g hg y' hy', mul_one]
  · obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
    rw [← h2 n z hz, tr_eq hp hb h u hz.1 hg, tr_eq hp hb h hR.2.2.1 hz.1 hg, tr_eq hp hb h hR'.2.2.1 hz.1 hg, t]
theorem mul (hp : Pts) (hl : Lin) (hd : Det) (hb : Base ka kb l) {f f' : ℕ → (A →ₐ[ka] kb) → PadicAlgCl l} (H : ∃ a, IsCombinationOfNormalizedSystems Λ a f) (H' : ∃ a, IsCombinationOfNormalizedSystems Λ a f') :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n z => f n z * f' n z := by
  obtain ⟨a, H⟩ := H
  obtain ⟨b, H'⟩ := H'
  obtain ⟨h1, L, h2, h3⟩ := Cb_of_dvd (dvd_mul_right a b) (mul_ne_zero H.1.1 H'.1.1) H
  obtain ⟨-, L', h2', h3'⟩ := Cb_of_dvd (dvd_mul_left b a) (mul_ne_zero H.1.1 H'.1.1) H'
  refine RealPushforwardPurity.congr (lsum h1 L _ fun t ht => smul (lsum h1 L' _ fun s hs => smul (mul1 hp hl hd hb h1 (h2 t ht).2.2 (h2' s hs).2.2) s.1 (h2' s hs).1 (h2' s hs).2.1)
    t.1 (h2 t ht).1 (h2 t ht).2.1) h1.1 fun n hn z hz => ?_
  rw [h3 n hn z hz, h3' n hn z hz, ← List.sum_map_mul_right]
  congr 2; ext t
  rw [mul_assoc, ← List.sum_map_mul_left]
  congr 3; ext s; ring
theorem det_abs {R : LadicGaloisSystem l A} (hf : R.HasFiniteDeterminant) (io : PadicAlgCl l →+* ℂ) (g) : ‖io (R.ρ g).val.det‖ = 1 := by
  have h2 : IsOfFinOrder (Matrix.GeneralLinearGroup.det (R.ρ g)) := by
    rw [← finite_powers]
    refine Set.Finite.of_finite_image (hf.subset ?_) Units.val_injective.injOn
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨g ^ k, by simp⟩
  exact (io.toMonoidHom.isOfFinOrder ((Units.coeHom _).isOfFinOrder h2)).norm_eq_one
theorem one1 (hp : Pts) (hn : Nrm) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {T : LadicGaloisSystem l A} (hs : T.Simple) (hu : T.Unr kb ka a) (hw : ∀ io, ∃ w, T.Pure kb ka a io w)
    (ha : ∀ n, 1 ≤ n → ∀ z : A →ₐ[ka] kb, z a ≠ 0 → ∀ g, Frb z n g → ∀ x ∈ (T.ρ g⁻¹).val.charpoly.roots, IsAlgebraic ℚ x) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (z : A →ₐ[ka] kb) => T.tr n z := by
  obtain ⟨ga, S, e, h0, s1, s2, s3, s4⟩ := hn ka kb l A a T hb h hu hs
  have t : ∀ g n, Deg ka g n → (T.ρ g⁻¹).val.trace = ga ^ n * (S.ρ g⁻¹).val.trace := fun g n hg => by
    rw [← smul_eq_mul, ← trace_smul, ← s4 g n hg]; exact (trsub _ (finCongr e)).symm
  have r : ∀ g n, Deg ka g n → (T.ρ g⁻¹).val.charpoly.roots = (S.ρ g⁻¹).val.charpoly.roots.map (ga ^ n * ·) := fun g n hg => by
    refine roots_of _ _ (fun h => ?_) fun k _ => ?_
    · obtain ⟨y, hy, h1⟩ := Multiset.mem_map.1 h
      exact nz _ ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ h0) ▸ hy)
    · rw [← map_pow, inv_pow, t _ _ (deg_pow hg k), ← inv_pow, map_pow, Units.val_pow_eq_pow_val, tr_pow]
      simp [mul_pow, pow_mul, Multiset.sum_map_mul_left]
  have cd : ∀ g, (S.ρ g).val.charpoly.roots.card = S.d := fun g => by rw [IsAlgClosed.card_roots_eq_natDegree]; simp
  have pu : ∀ io, S.Pure kb ka a io 0 := fun io => (pure_iff hp hb h s3).2 fun n hn z hz g hg x hx => by
    obtain ⟨w, hw⟩ := hw io
    have hw := hw n hn z hz
    rw [ev_eq hp hb h hu hz hg, r g n (deg_of hp hb h hz hg)] at hw
    have h1 : ∀ y ∈ (S.ρ g⁻¹).val.charpoly.roots, ‖io y‖ = ‖io x‖ := fun y hy => by
      have := (hw _ (Multiset.mem_map_of_mem _ hy)).trans (hw _ (Multiset.mem_map_of_mem _ hx)).symm
      rw [pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, map_mul, map_mul, norm_mul, norm_mul] at this
      exact mul_left_cancel₀ (by simp [h0]) this
    have h2 := det_abs s2 io g⁻¹
    rw [det_eq_prod_roots_charpoly, map_multiset_prod, ← normHom_apply, map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl (f := normHom ∘ io) (g := fun _ => ‖io x‖) h1,
      Multiset.map_const', Multiset.prod_replicate, cd] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := s1.1; omega)).1 h2
  have al : IsAlgebraic ℚ ga := by
    have := h.2.1
    obtain ⟨n, hn, z, hz⟩ := ex_pt hb h.1
    obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (S.ρ g⁻¹).val.charpoly.roots.card by rw [cd]; exact s1.1)
    have h1 := ha n hn z hz.1 g hg _ (by rw [r g n (deg_of hp hb h hz.1 hg)]; exact Multiset.mem_map_of_mem _ hx)
    have h2 := (alg_abs fun io => (pure_iff hp hb h s3).1 (pu io) n hn z hz.1 g hg x hx).inv
    have := h1.mul h2
    rw [mul_inv_cancel_right₀ fun h => nz _ (h ▸ hx)] at this
    exact this.of_pow hn
  refine RealPushforwardPurity.congr (smul (single h ⟨s1, s2, s3, pu⟩) 1 h0 al) h.1 fun n hn z hz => ?_
  obtain ⟨g, hg⟩ := exists_Frb_of_mem_PQ hp hb h hz
  rw [tr_eq hp hb h hu hz.1 hg, tr_eq hp hb h s3 hz.1 hg, t g n (deg_of hp hb h hz.1 hg)]; simp
theorem real (hp : Pts) (hl : Lin) (hn : Nrm) (hr : Real) (hb : Base ka kb l) {a : A} (h : Nice ka A a) {X X' : LadicGaloisSystem l A} (hu : X.Unr kb ka a) (hu' : X'.Unr kb ka a)
    (hi : ∀ (io : PadicAlgCl l →+* ℂ) n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, (io (X.tr n z + X'.tr n z)).im = 0) (ha : ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, IsAlgebraic ℚ (X.tr n z)) :
    ∃ a, IsCombinationOfNormalizedSystems Λ a fun n (z : A →ₐ[ka] kb) => X.tr n z := by
  obtain ⟨L, h1, h2⟩ := split hp hl hb h hu
  obtain ⟨L', h1', h2'⟩ := split hp hl hb h hu'
  obtain ⟨a', a0, aa, H⟩ := hr ka kb l A a _ (L ++ L').get hb h fun i =>
    (List.mem_append.1 (List.get_mem _ i)).elim (fun h => ⟨(h1 _ h).1, co_unr (h1 _ h) hu⟩) fun h => ⟨(h1' _ h).1, co_unr (h1' _ h) hu'⟩
  refine RealPushforwardPurity.congr (lsum h L (fun T n z => T.tr n z) fun T hT => one1 hp hn hb (nice h aa a0) (h1 T hT).1 (unr_mono aa (co_unr (h1 T hT) hu)) (fun io => ?_)
    fun n hn z hz g hg x hx => ?_) h.1 fun n _ => h2 n
  · obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_append_left L' hT)
    refine H io (fun n hn z hz => ?_) i
    by_cases hg : ∃ g, Frb z n g
    · have hz : z ∈ RationalPointsOfBasicOpen ka kb a n := ⟨hz, rat hg.choose_spec⟩
      have := hi io n hn z hz
      rw [h2 n z hz, h2' n z hz, ← List.sum_append, ← List.map_append, ← Fin.sum_univ_fun_getElem] at this
      exact this
    · simp [LadicGaloisSystem.ev, hg]
  · refine alg_pow _ (nz _) (fun k hk => ?_) x (co_roots (h1 T hT) _ hx)
    have hz := ne_of aa hz
    rw [← tr_pow, ← Units.val_pow_eq_pow_val, ← map_pow, inv_pow, ← tr_eq hp hb h hu hz (frobenius_pow₂ hg k)]
    exact ha _ (Nat.mul_pos hn hk) z ⟨hz, rat (frobenius_pow₂ hg k)⟩
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardTrace
