import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part29

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)
theorem countable_openSubgroup_of_dense_closure {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (s : Finset Q) (h : Dense (Subgroup.closure (s : Set Q) : Set Q)) : Countable (OpenSubgroup Q) := by
  let f := FreeGroup.lift (Subtype.val : s → Q)
  rw [← Subtype.range_coe (s := (s : Set Q))] at h
  replace h : Dense (f.range : Set Q) := FreeGroup.range_lift_eq_closure (f := (Subtype.val : s → Q)) ▸ h
  have : ∀ V : OpenSubgroup Q, (V.toSubgroup.comap f).FG := fun V => by
    have : Finite (Q ⧸ V.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V.isOpen
    have : V.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have : (V.toSubgroup.comap f).FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
    exact (Group.fg_iff_subgroup_fg _).1 inferInstance
  choose g e using this
  have k : ∀ V V', g V = g V' → V ≤ V' := fun V V' o => (h.open_subset_closure_inter V.isOpen).trans (closure_minimal (by
    rintro _ ⟨m, x, rfl⟩
    exact (((e V).symm.trans (o ▸ e V')).le (Subgroup.mem_comap.2 m) :)) V'.isClosed)
  exact Function.Injective.countable fun V V' o => le_antisymm (k _ _ o) (k _ _ o.symm)
theorem valuation_sum_eq_of_distinct_valuations {F I : Type} [Field F] [Fintype I] [Nonempty I] (V : ValuationSubring F) (f g : I → F) (e : ∀ i, V.valuation (g i) = V.valuation (f i)) (h : ∀ i j, i ≠ j → f j ≠ 0 → V.valuation (f i) ≠ V.valuation (f j)) :
    V.valuation (∑ i, g i) = V.valuation (∑ i, f i) := by
  classical
  obtain ⟨j, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (f i)) Finset.univ_nonempty
  have k : ∀ g : I → F, (∀ i, V.valuation (g i) = V.valuation (f i)) → V.valuation (∑ i, g i) = V.valuation (f j) := fun g e => by
    by_cases o : f j = 0
    · exact le_antisymm (V.valuation.map_sum_le fun i m => e i ▸ l i m) (by simp [o])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← e j]
    exact V.valuation.map_add_eq_of_lt_left (V.valuation.map_sum_lt (by simpa [e]) fun i m => by
      rw [e, e]; exact (l i (Finset.mem_univ i)).lt_of_ne (h i j (Finset.ne_of_mem_erase m) o))
  rw [k g e, k f fun _ => rfl]
theorem valuation_map_eq_of_mem_adjoin {p : ℕ} [hp : Fact p.Prime] {K F : Type} [Field K] [Field F] [Algebra K F] (V : ValuationSubring F) {y ω : F} {β : K} (y0 : y ≠ 0) (e : y ^ p = algebraMap K F β) (σ : F ≃ₐ[K] F) (u : σ y = ω * y)
    (w : V.valuation ω = 1) (n : ∀ g, V.valuation (y * algebraMap K F g) ≠ 1) {a} (m : a ∈ K⟮y⟯) : V.valuation (σ a) = V.valuation a := by
  have v0 : V.valuation y ≠ 0 := by simpa
  have k : ∀ (i j : ℕ) (b c : K), i < j → j < p → algebraMap K F c * y ^ j ≠ 0 → V.valuation (algebraMap K F b * y ^ i) ≠ V.valuation (algebraMap K F c * y ^ j) := fun i j b c l l' o q => by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt l
    obtain ⟨t, -, z⟩ := Nat.exists_mul_mod_eq_one_of_coprime (show (r + 1).Coprime p from ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt r.succ_pos (by omega))).symm) hp.out.one_lt
    have c0 : V.valuation (algebraMap K F c) ≠ 0 := by simpa using left_ne_zero_of_mul o
    rw [map_mul, map_mul, map_pow, map_pow, add_assoc, pow_add, mul_left_comm, mul_comm] at q
    have q := mul_left_cancel₀ (pow_ne_zero _ v0) q
    refine n (β ^ ((r + 1) * t / p) * (c / b) ^ t) ?_
    rw [map_mul, map_mul, map_pow, map_pow, ← e, map_mul, map_pow, map_pow, map_pow, map_div₀, map_div₀, q, ← pow_mul, ← mul_assoc, ← pow_succ', div_mul_cancel_left₀ c0, inv_pow, ← pow_mul,
      show p * ((r + 1) * t / p) + 1 = (r + 1) * t from (congrArg _ z.symm).trans (Nat.div_add_mod _ p), mul_inv_cancel₀ (pow_ne_zero _ v0)]
  obtain ⟨b, rfl⟩ := st_span (p := p) 0 β (by simpa using e) m
  have : Nonempty (Fin p) := ⟨⟨0, hp.out.pos⟩⟩
  rw [map_sum]
  refine valuation_sum_eq_of_distinct_valuations V _ _ (fun i => by simp [u, w]) fun i j o z q => ?_
  obtain l | l := o.lt_or_gt
  · exact k _ _ _ _ l j.2 z q
  · exact k _ _ _ _ l i.2 (fun x => z ((map_eq_zero V.valuation).1 (by rw [← q, x, map_zero]))) q.symm
section
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L L' : IntermediateField (Qb p) F} {W W' : ResidueDisc₂ F} {s : F}
theorem layerCount_sp (h : IsDiscParameter₂ v D L W s) (s0 : s ≠ 0) {a} (m : a ∈ W.A) : ∃ b : Qb p, ∃ a' ∈ W.A, a = algebraMap _ _ b + s * a' := by
  obtain ⟨-, -, -, -, -, _, _, -, -, x, y⟩ := h
  obtain ⟨V, u, w⟩ := x 0 (by simp)
  obtain ⟨b, -, -, z⟩ := (y V 0 u w).2 ⟨a, m⟩
  exact ⟨b, _, z, by rw [map_zero, sub_zero, mul_div_cancel₀ _ s0, add_sub_cancel]⟩
theorem ringHom_powerSeries_ext (h : IsDiscParameter₂ v D L W s) (s0 : s ≠ 0) (m : s ∈ W.A) (φ ψ : W.A →+* PowerSeries (Qb p)) (x : φ ⟨s, m⟩ = .X) (y : ψ ⟨s, m⟩ = .X) (z : ∀ (a : W.A) c, a.1 = algebraMap (Qb p) F c → φ a = ψ a) (a) : φ a = ψ a := by
  have k : ∀ n a, PowerSeries.X ^ n ∣ φ a - ψ a := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a
      obtain ⟨b, a', o, e⟩ := layerCount_sp h s0 a.2
      have := z (a - ⟨s, m⟩ * ⟨a', o⟩) b (sub_eq_of_eq_add e)
      rw [map_sub, map_sub, map_mul, map_mul, x, y] at this
      rw [show φ a - ψ a = (φ ⟨a', o⟩ - ψ ⟨a', o⟩) * .X by linear_combination this, pow_succ]
      exact mul_dvd_mul_right (ih _) _
  exact sub_eq_zero.1 (PowerSeries.ext fun n => PowerSeries.X_pow_dvd_iff.1 (k (n + 1) a) n n.lt_succ_self)
theorem Em_iSup {M : ℕ → IntermediateField (Qb p) F} {X : ℕ → ResidueDisc₂ F} (h : ∀ n, IsDiscParameter₂ v D (M n) (X n) s) (s0 : s ≠ 0) (e : ∀ n, HasIsometricExpansion v (M n) (X n).A s) (mo : Monotone fun n => (X n).A) (u : ∀ a, a ∈ L ↔ ∃ n, a ∈ M n) :
    HasIsometricExpansion v L (⨆ n, (X n).A) s := by
  have i := @Subring.mem_iSup_of_directed _ _ _ _ _ mo.directed_le
  choose m φ x y using fun n => (e n).2.2.2
  have k : ∀ n n' (l : n ≤ n') a o, φ n ⟨a, o⟩ = φ n' ⟨a, mo l o⟩ := fun n n' l a o => ringHom_powerSeries_ext (h n) s0 (m n) _ ((φ n').comp (Subring.inclusion (mo l))) (x n) (x n') (fun a c z => ((y n a).1 c z).trans ((y n' _).1 c z).symm) _
  choose N hN using fun a : (⨆ n, (X n).A : Subring F) => i.1 a.2
  have q : ∀ a n o, φ (N a) ⟨a, hN a⟩ = φ n ⟨a, o⟩ := fun a n o => (k _ _ (le_max_left _ n) _ _).trans (k _ _ (le_max_right _ n) _ _).symm
  have l := fun a b => mo (le_max_left (N a) (N b)) (hN a)
  have r := fun a b => mo (le_max_right (N a) (N b)) (hN b)
  refine ⟨fun a o => (u a).2 ((i.1 o).imp fun n => (e n).1 a), fun c o => i.2 ⟨0, (e 0).2.1 c o⟩, fun a o => ?_, i.2 ⟨0, m 0⟩,
    { toFun := fun a => φ (N a) ⟨a, hN a⟩
      map_one' := map_one (φ _)
      map_zero' := map_zero (φ _)
      map_mul' := fun a b => by rw [q a _ (l a b), q b _ (r a b), ← map_mul]; exact q _ _ _
      map_add' := fun a b => by rw [q a _ (l a b), q b _ (r a b), ← map_add]; exact q _ _ _ }, x _, fun a => y _ ⟨a, hN a⟩⟩
  obtain ⟨n, o⟩ := (u a).1 o
  obtain ⟨b, b1, b2, b3⟩ := (e n).2.2.1 a o
  exact ⟨b, i.2 ⟨n, b1⟩, b2, i.2 ⟨n, b3⟩⟩
variable (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖)
include hc
theorem specialization_of_disc_ring_le (h : IsDiscParameter₂ v D L W s) (h' : IsDiscParameter₂ v D L' W' s) (s0 : s ≠ 0) (l : W.A ≤ W'.A) {V} (z : CurveTowers.T.L.PlaceLiesInLocalDisc p W' V) : CurveTowers.T.L.PlaceLiesInLocalDisc p W V := ⟨z.1, fun a m => (z.2 a (l m)).imp fun c o => ⟨o.1, fun x => o.2 (by
  obtain ⟨b, a', u, rfl⟩ := layerCount_sp h s0 m
  have k : ∀ {L W}, IsDiscParameter₂ v D L W s → a' ∈ W.A → W.W.valuation (s * a') < 1 := fun h u => by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le h.2.1.2.1 ((ValuationSubring.valuation_le_one_iff _ _).2 (h.2.2.2.1 _ u))
  have := W.W.valuation.map_sub_lt x (k h u)
  rw [add_sub_cancel_right, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀] at this
  refine W'.W.valuation.map_add_lt ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (this.imp_right fun n q => n (h.1.2.2.1 _ ?_))) (k h' (l u))
  rw [← hc, map_inv₀]; exact h'.1.1 _ q)⟩⟩
theorem smooth_of_monotone_union (hv : IsNonarchimedean v) {M : ℕ → IntermediateField (Qb p) F} (h : ∀ n, IsSmoothWithCoordinate v D (M n) s) (mo : Monotone M) (u : ∀ a, a ∈ L ↔ ∃ n, a ∈ M n) : IsSmoothWithCoordinate v D L s := by
  classical
  have p1 : v (p : F) < 1 := by rw [s0_nat hc]; exact Padic.norm_p_lt_one
  have le : ∀ n, M n ≤ L := fun n a o => (u a).2 ⟨n, o⟩
  have r1 : ∀ {b : F} {n}, n ≠ 0 → v (b ^ n) ≤ 1 → v b ≤ 1 := fun n o => (pow_le_one_iff_of_nonneg (v.nonneg _) n).1 (v.map_pow _ _ ▸ o)
  refine ⟨⟨le 0 (h 0).1.1, (h 0).1.2.1, fun b o => ((u b).1 o).elim fun n => (h n).1.2.2 b⟩, fun A => ?_, fun a a1 x => ?_, (h 0).2.2.2.1, fun a o => ((u a).1 o).elim fun n o => ((h n).2.2.2.2 a o).imp_left (le n ·)⟩
  · choose N hN using fun a : L => (u a).1 a.2
    obtain ⟨E, ϖ, e1, e2, e3⟩ := (h (A.sup N)).2.1 (A.attach.image fun a : A => (⟨a.1.1, mo (Finset.le_sup (f := N) a.2) (hN a.1)⟩ : M (A.sup N)))
    exact ⟨E, ϖ, e1.trans (le _), fun a m => e2 _ (Finset.mem_image_of_mem _ (A.mem_attach ⟨a, m⟩)), e3⟩
  have k : ∀ j n, ∀ a ∈ M n, v a ≤ 1 → ∀ b ∈ L, v (a - b ^ p ^ j) < 1 → ∃ b ∈ M n, v (a - b ^ p ^ j) < 1 := fun j n => by
    induction j with
    | zero => exact fun a m _ _ _ _ => ⟨a, m, by simp⟩
    | succ j ih =>
      intro a m a1 b o x
      obtain ⟨n', o'⟩ := (u b).1 o
      rw [pow_succ, pow_mul] at x
      obtain ⟨c, c1, c2⟩ : ∃ c ∈ M n, v (a - c ^ p) < 1 := by
        by_contra! y
        exact (((s0_der hv hc (h (max n n')) a (mo (le_max_left _ _) m) a1).2 ((s0_der hv hc (h n) a m a1).1 ⟨m, a1, y⟩)).2.2 _ (pow_mem (mo (le_max_right _ _) o') _)).not_gt x
      have c3 := r1 hp.out.ne_zero (st_of_sub hv c2 a1)
      have b3 := r1 hp.out.ne_zero (st_of_sub hv x a1)
      have y := (st_bin hv (p := p) ((s0_sub hv c _).trans (max_le c3 b3)) b3).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) p1 b3)
      have z : v ((c - b ^ p ^ j) ^ p) < 1 := by
        refine (congrArg v ?_).trans_lt ((s0_sub hv _ _).trans_lt (max_lt ((s0_sub hv _ _).trans_lt (max_lt x c2)) y))
        rw [sub_add_cancel]; ring
      obtain ⟨d, d1, d2⟩ := ih c c1 c3 b o ((pow_lt_one_iff_of_nonneg (v.nonneg _) hp.out.ne_zero).1 (v.map_pow _ _ ▸ z))
      exact ⟨d, d1, by rw [pow_succ, pow_mul]; exact st_tr hv c2 ((st_pow hv c3 (st_of_sub hv d2 c3) p).trans_lt d2)⟩
  obtain ⟨b, o, y⟩ := x 0
  rw [pow_zero, pow_one] at y
  obtain ⟨n, o'⟩ := (u b).1 o
  refine (h n).2.2.1 a a1 fun j => ?_
  obtain ⟨c, c1, c2⟩ := x j
  obtain ⟨d, d1, d2⟩ := k j n b o' (st_of_sub hv y a1) c c1 (st_tr hv (v.map_sub a b ▸ y) c2)
  exact ⟨d, d1, st_tr hv y d2⟩
end
theorem isAlgebraic_adjoin_branchedGaloisCover {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q) {s : T.KK} (t : Transcendental k s) : Algebra.IsAlgebraic k⟮s⟯ T.KK := by
  obtain ⟨x, o⟩ : ∃ x : fx k T.af ⊤, Transcendental k x := by
    by_contra! n
    have : Algebra.IsAlgebraic k (fx k T.af ⊤) := ⟨fun x => not_not.1 (n x)⟩
    have := tower_isGalois_fixedField_top T
    exact t ((Algebra.IsAlgebraic.trans k (fx k T.af ⊤) T.KK).1 s)
  exact L.tower_isAlgebraic_adjoin_transcendental ⟨T.KK, T.af, T.lin, T.inj, x, x.2, A.P.k0_alg T x.2 fun a => o (IntermediateField.isAlgebraic_iff.2 a)⟩ t
theorem discOverInertiaField_of (lu : K.SmoothLayersFormModPower) (h0 : ForAllExpansionData fun _ _ _ _ _ v D L s => (∀ W, IsDiscParameter₂ v D L W s → HasIsometricExpansion v L W.A s) ∧ ∀ A, HasIsometricExpansion v L A s → ∃ W, IsDiscParameter₂ v D L W s ∧ ∀ a ∈ A, v a ≤ 1 → a ∈ W.A) (h1 : H1) : DiscOverInertiaField := by
  intro p hp Y T v D z U s hv hc hz hs K I W kU _ _ hI dk ur
  have l := (lu p Y T v D z U s hv hc hz hs).2.2.1
  have d0 := hs.2.2.2.1
  have s0 : s ≠ 0 := fun o => d0 (by rw [o, map_zero])
  have al := isAlgebraic_adjoin_branchedGaloisCover T (A.P.k0_tr T d0)
  replace h0 := fun L => h0 p T.KK v D L Y.odd hv hc s al d0
  have jU : I ⊔ K ≤ U := sup_le (fun _ o => (hI.le o).2) kU
  have sm : ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → I ⊔ K ≤ V → V ≤ U → IsSmoothWithCoordinate v D (fx _ T.af V) s := fun V o a b => (l ⟨V, o⟩ b).2 fun _ m => a (Subgroup.mem_sup_left (hI.ge m))
  have up : ∀ {L L' W' A}, IsDiscParameter₂ v D L W' s → W'.A ≤ A → HasIsometricExpansion v L' A s → ∃ W'', IsDiscParameter₂ v D L' W'' s ∧ W'.A ≤ W''.A := fun a b c => ((h0 _).2 _ c).imp fun _ o => ⟨o.1, fun x m => o.2 x (b m) ((a.2.2.1 x).1 m).2.1⟩
  have step : ∀ (V : Subgroup Y.Q), ∀ d ∈ U, IsOpen (V : Set Y.Q) → I ⊔ K ≤ V → V ≤ U → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V → ∀ W', IsDiscParameter₂ v D (fx _ T.af (Subgroup.zpowers d ⊔ V)) W' s → W.A ≤ W'.A →
      ∃ W'', IsDiscParameter₂ v D (fx _ T.af V) W'' s ∧ W'.A ≤ W''.A := by
    intro V d dU hV jV vU h hn hd W' dk' le
    have hs := sm (Subgroup.zpowers d ⊔ V) (Subgroup.isOpen_mono le_sup_right hV) (jV.trans le_sup_right) (sup_le (Subgroup.zpowers_le.2 dU) vU)
    obtain ⟨ζ, hζ, y, hy, y0, e⟩ := kummer_exists_primitiveRoot_eigenvector_af T hV hn hd h
    have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
      rw [tower_mem_fixedField_iff T, tower_mem_fixedField_iff T]
      refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
      exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
    obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := kummerNormalForm_of s0_holds p T.KK v D _ Y.odd hv hc s ζ hs hζ (y ^ p)
      ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
    have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
    have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
    have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
    have e4 := adjoin_eigenvector_eq_fixedField T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
    let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
    rcases hη with rfl | ⟨h1, h2, h3⟩
    · obtain ⟨A, a1, a2⟩ := h1 p T.KK v D _ Y.odd hv hc s al d0 W' ζ G (y / g) hs dk' hζ hG vG e2 fun R r => by
        by_contra! n
        obtain ⟨c, c1, c2⟩ := A.P.exists_conj_valuationSubring_of_eq_on_fixedField T ⟨V, hV⟩ R (R.comap (T.af d : T.KK →+* T.KK)) fun a m => by
          rw [ValuationSubring.mem_comap, ← R.valuation_le_one_iff, ← R.valuation_le_one_iff]
          exact iff_of_eq (congrArg (· ≤ 1) (valuation_map_eq_of_mem_adjoin (p := p) R (β := ⟨_, add_mem (one_mem _) (IntermediateField.smul_mem _ hG)⟩) (div_ne_zero y0 g0) e2 σ (e3.trans (Algebra.smul_def _ _))
            ((pow_eq_one_iff_left hp.out.ne_zero).1 (by rw [← map_pow, ← map_pow, hζ.pow_eq_one, map_one, map_one])) (fun b => n b b.2) (e4.ge m)).symm)
        exact h ((Subgroup.mul_mem_cancel_right V c1).1 (jV (Subgroup.mem_sup_right (ur R (specialization_of_disc_ring_le hc dk dk' s0 le r) (d * c) (mul_mem dU (vU c1)) fun a => by rw [map_mul]; exact c2 a))))
      exact up dk' a1 (e4 ▸ a2)
    · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
      obtain ⟨-, -, -, a2⟩ := st_of s0_holds p T.KK v D _ Y.odd hv hc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
        ⟨hζ, h1, h2, ((s0_holds p T.KK v D _ Y.odd hv hc s hs).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
      obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v hv V hV d fun a ha va => lt_of_mul_lt_mul_right (a := ‖η‖)
        ((a2 a ha).2.1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) va).trans_lt (by rwa [one_mul]))) η0.le
      have cU : c ∈ U.toSubgroup := by simpa using U.toSubgroup.mul_mem dU (inv_mem (vU c2))
      exact (h (by simpa using V.mul_mem (jV (Subgroup.mem_sup_left (hI.ge ⟨c1, cU⟩))) c2)).elim
  have main : ∀ O ≤ U.toSubgroup, ∀ W', IsDiscParameter₂ v D (fx _ T.af O) W' s → W.A ≤ W'.A → ∀ n, ∀ V ≤ O, IsOpen (V : Set Y.Q) → I ⊔ K ≤ V → V.index = n → ∃ W'', IsDiscParameter₂ v D (fx _ T.af V) W'' s ∧ W'.A ≤ W''.A := by
    intro O oU W' dk' le n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hle hV jV hn
      rcases hle.eq_or_lt with rfl | hl
      · exact ⟨W', dk', le_rfl⟩
      obtain ⟨d, dO, dV, dn, dp⟩ := ProPGrothendieck.CurveTowers.A.P.exists_mem_normalizer_pow_mem_of_lt Y O V hV hl
      have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
      have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
      obtain ⟨W1, i1, i2⟩ := ih _ (hn ▸ Subgroup.index_strictAnti l) _ (sup_le (Subgroup.zpowers_le.2 dO) hle) (Subgroup.isOpen_mono l.le hV) (jV.trans l.le) rfl
      exact (step V d (oU dO) hV jV (hle.trans oU) dV dn dp W1 i1 (le.trans i2)).imp fun _ o => ⟨o.1, i2.trans o.2⟩
  obtain ⟨S, hS⟩ := Y.sf.2.2
  have := countable_openSubgroup_of_dense_closure S hS
  have : Nonempty {V : OpenSubgroup Y.Q // I ⊔ K ≤ V} := ⟨⟨U, jU⟩⟩
  obtain ⟨e, su⟩ := exists_surjective_nat {V : OpenSubgroup Y.Q // I ⊔ K ≤ V}
  let O : ℕ → OpenSubgroup Y.Q := Nat.rec U fun n V => V ⊓ (e n).1
  have an : Antitone O := antitone_nat_of_succ_le fun _ => inf_le_left
  have jO : ∀ n, I ⊔ K ≤ (O n).toSubgroup := fun n => by
    induction n with
    | zero => exact jU
    | succ n o => exact fun _ m => ⟨o m, (e n).2 m⟩
  have u : ∀ a, a ∈ fx (Qb p) T.af (I ⊔ K) ↔ ∃ n, a ∈ fx (Qb p) T.af (O n).toSubgroup := fun a => by
    simp only [tower_mem_fixedField_iff T]
    refine ⟨fun o => ?_, fun ⟨n, o⟩ d m => o d (jO n m)⟩
    obtain ⟨n, q⟩ := su ⟨⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩, o⟩
    exact ⟨n + 1, fun d m => (congrArg Subtype.val q).le m.2⟩
  refine ⟨smooth_of_monotone_union hc hv (M := fun n => fx (Qb p) T.af (O n).toSubgroup) (fun n => sm _ (O n).isOpen (jO n) (an n.zero_le)) (fun n n' l => SetLike.le_def.2 fun {a} o => (tower_mem_fixedField_iff T _ a).2 fun d m => (tower_mem_fixedField_iff T _ a).1 o d (an l m)) u, ?_⟩
  choose f f1 f2 using fun n (x : {W' // IsDiscParameter₂ v D (fx (Qb p) T.af (O n).toSubgroup) W' s ∧ W.A ≤ W'.A}) => main _ (an n.zero_le) x x.2.1 x.2.2 _ _ (an n.le_succ) (O (n + 1)).isOpen (jO (n + 1)) rfl
  let X : ∀ n, {W' // IsDiscParameter₂ v D (fx (Qb p) T.af (O n).toSubgroup) W' s ∧ W.A ≤ W'.A} := Nat.rec ⟨W, dk, le_rfl⟩ fun n x => ⟨f n x, f1 n x, x.2.2.trans (f2 n x)⟩
  exact up dk (le_iSup (fun n => (X n).1.A) 0) (Em_iSup (M := fun n => fx (Qb p) T.af (O n).toSubgroup) (X := fun n => (X n).1) (fun n => (X n).2.1) s0 (fun n => (h0 _).1 _ (X n).2.1) (monotone_nat_of_le_succ fun n => f2 n (X n)) u)
end ProPGrothendieck.CurveTowers.T.B
