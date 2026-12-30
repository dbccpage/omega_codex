import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ShortestGauge
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.AlternatingRigidity
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.LagrangianSigns
open Charts Function Matrix Module Filter AltRigid
set_option linter.unusedSectionVars false
variable {P R κ : Type} [DecidableEq P] [CommRing R] [Field κ] {Q Q' Q₀ : Finset P} {good : Finset P → Prop} {𝓕 : Ultrafilter P}

abbrev inc (h : Q ⊆ Q') (q : Q) : Q' := ⟨q, h q.2⟩
abbrev last (q : P) (Q : Finset P) : ↥(insert q Q) := ⟨q, Q.mem_insert_self q⟩
abbrev rs (h : Q ⊆ Q') : (Q' ⊕ Q' → R) →ₗ[R] Q ⊕ Q → R := .funLeft R R (Sum.map (inc h) (inc h))
abbrev sg (δ : P ⊕ P → ℤˣ) : (Q ⊕ Q → R) →ₗ[R] Q ⊕ Q → R := mono id fun k => (δ (k.map (·.1) (·.1)) : ℤ)
def Unr (Q : Finset P) (v : Q' ⊕ Q' → R) : Prop := ∀ q : Q', q.1 ∉ Q → v (.inl q) = 0

theorem unr_insert {q : P} {v : _ → R} (h : v (.inl (last q Q)) = 0) : Unr (Q' := insert q Q) Q v := fun r n =>
  (show r = last q Q from Subtype.ext ((Finset.mem_insert.1 r.2).resolve_right n)) ▸ h

theorem signAction_signAction (δ δ') (v : Q ⊕ Q → R) : sg δ (sg δ' v) = sg (δ * δ') v := by ext; simp [mul_assoc]
theorem sg_involutive (δ) : Involutive (sg (Q := Q) (R := R) δ) := fun v => by ext; simp [← mul_assoc, sign_mul_self]

variable (P R) in
abbrev Fam := ∀ Q : Finset P, Submodule R (Q ⊕ Q → R)

structure Drops (h : Q ⊆ Q') (V : Submodule R (Q ⊕ Q → R)) (W : Submodule R (Q' ⊕ Q' → R)) : Prop where
  mem : ∀ v ∈ W, Unr Q v → rs h v ∈ V
  inj : ∀ v ∈ W, Unr Q v → rs h v = 0 → v = 0
  lift : ∀ u ∈ V, ∃ v ∈ W, Unr Q v ∧ rs h v = u
  onto : ∀ a : Q' → R, ∃ v ∈ W, ∀ q : Q', q.1 ∉ Q → v (.inl q) = a q

variable (good) in
structure Sys (W : Fam P R) : Prop where
  chart : ∀ {Q}, good Q → ∃ J A, W Q = Charts.graph J A
  iso : ∀ {Q}, good Q → ∀ v ∈ W Q, ∀ v' ∈ W Q, form id v v' = 0
  drops : ∀ {Q Q'}, good Q → good Q' → ∀ h : Q ⊆ Q', Drops h (W Q) (W Q')

variable (good 𝓕) in
def Seen (Y : Fam P κ) : Prop := ∀ Q, good Q → ∀ u ≠ 0, ∀ᶠ q in 𝓕, ∀ y ∈ Y (insert q Q),
  y (.inl (last q Q)) = 0 → y (.inr (last q Q)) = 0 → rs (Q.subset_insert q) y ≠ u

abbrev sub (J Q : Finset P) : Finset Q := J.subtype (· ∈ Q)

theorem sel_map_inc_of_subset (h : Q ⊆ Q') (J q) : (sel (sub J Q) q).map (inc h) (inc h) = sel (sub J Q') (inc h q) := by
  by_cases k : q.1 ∈ J <;> simp [sel, k]
theorem complementCoordinate_inc (h : Q ⊆ Q') (J q) : (complementCoordinate (sub J Q) q).map (inc h) (inc h) = complementCoordinate (sub J Q') (inc h q) := by
  by_cases k : q.1 ∈ J <;> simp [complementCoordinate, k]

theorem col_mem (J) (A : Matrix Q Q R) (j) : (fun k => frame J A k j) ∈ Charts.graph J A := mem_graph'.2 (by simp [Matrix.one_apply])

theorem Drops.col {h : Q ⊆ Q'} {J A} {B : Matrix Q' Q' R} (d : Drops h (Charts.graph (sub J Q) A) (Charts.graph (sub J Q') B)) (hJ : J ⊆ Q) (a b) :
    B (inc h a) (inc h b) = A a b := by
  have := mem_graph'.1 (d.mem _ (col_mem _ B (inc h b)) fun q n => by
    simp [frame, mt (@hJ q) n, Matrix.one_apply_ne (show q ≠ inc h b from fun e => n (e ▸ b.2))]) a
  simpa [sel_map_inc_of_subset, complementCoordinate_inc, Matrix.one_apply] using this

variable {W V : Fam P R} {Y : Fam P κ}

theorem Sys.exists_chart (S : Sys good W) (g₀ : good Q₀) : ∃ J ⊆ Q₀, ∀ Q, good Q → Q₀ ⊆ Q → ∃ A, W Q = Charts.graph (sub J Q) A := by
  obtain ⟨J, A, e⟩ := S.chart g₀
  obtain ⟨J, hJ, rfl⟩ : ∃ I ⊆ Q₀, J = sub I Q₀ := ⟨J.image (·.1), Finset.image_subset_iff.2 fun q _ => q.2, by ext; simp⟩
  refine ⟨J, hJ, fun Q g h => ?_⟩
  obtain ⟨I, B, f⟩ := S.chart g
  rw [← colSpan_frame] at f
  rw [f, exists_chart_iff, pluckerVector₂, ← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
  intro a
  obtain ⟨v, m, hv⟩ := (S.drops g₀ g h).onto a
  obtain ⟨u, m', unr, hu⟩ := (S.drops g₀ g h).lift _ (e.ge (frame_mulVec_mem _ A ((a - v ∘ sel (sub J Q)) ∘ inc h)))
  obtain ⟨x, hx⟩ := f.le (add_mem m' m)
  refine ⟨x, funext fun q => (congrFun hx (sel _ q)).trans ?_⟩
  by_cases k : q.1 ∈ Q₀
  · have := (congrFun hu (sel (sub J Q₀) ⟨q, k⟩)).trans (congrFun (frame_mulVec_comp_chartCoordinate ..) _)
    rw [LinearMap.funLeft_apply, sel_map_inc_of_subset] at this
    exact eq_sub_iff_add_eq.1 this
  simp [sel, mt (@hJ q) k, unr q k, hv q k]

theorem Sys.exists_kernel (S : Sys good W) (inter : ∀ {Q Q'}, good Q → good Q' → good (Q ∩ Q')) {J} (hJ : ∀ Q, good Q → J ⊆ Q)
    (h : ∀ Q, good Q → ∃ A, W Q = Charts.graph (sub J Q) A) : ∃ A : P → P → R,
    (∀ Q, good Q → W Q = Charts.graph (sub J Q) (of fun a b => A a b)) ∧ ∀ Q, good Q → ∀ a ∈ Q, ∀ b ∈ Q, A b a = -A a b := by
  choose B e using h
  have k : ∀ {Q Q'} g g' (h : Q ⊆ Q') a b, B Q' g' (inc h a) (inc h b) = B Q g a b := fun g g' h =>
    Drops.col (by simpa only [e _ g, e _ g'] using S.drops g g' h) (hJ _ g)
  have : ∀ a b, ∃ x, ∀ Q g ha hb, B Q g ⟨a, ha⟩ ⟨b, hb⟩ = x := fun a b => by
    by_cases h : ∃ Q, good Q ∧ a ∈ Q ∧ b ∈ Q
    · obtain ⟨Q, g, ha, hb⟩ := h
      exact ⟨B Q g ⟨a, ha⟩ ⟨b, hb⟩, fun Q' g' ha' hb' => (k (inter g g') g' Finset.inter_subset_right ⟨a, Finset.mem_inter.2 ⟨ha, ha'⟩⟩
        ⟨b, Finset.mem_inter.2 ⟨hb, hb'⟩⟩).trans (k _ g Finset.inter_subset_left _ _).symm⟩
    exact ⟨0, fun Q g a b => (h ⟨Q, g, a, b⟩).elim⟩
  choose A hA using this
  refine ⟨A, fun Q g => (e Q g).trans (congrArg _ (Matrix.ext fun a b => hA a b Q g a.2 b.2)), fun Q g a ha b hb => ?_⟩
  have f : ∀ u v : Q ⊕ Q → R, form id u v = ∑ i, (u (sel (sub J Q) i) * v (complementCoordinate (sub J Q) i) + u (complementCoordinate (sub J Q) i) * v (sel (sub J Q) i)) :=
    fun u v => Finset.sum_congr rfl fun i _ => by by_cases k : i.1 ∈ J <;> simp [sel, complementCoordinate, k, add_comm]
  simpa [f, Matrix.one_apply, Finset.sum_add_distrib, hA, eq_neg_iff_add_eq_zero] using
    S.iso g _ ((e Q g).ge (col_mem _ _ ⟨b, hb⟩)) _ ((e Q g).ge (col_mem _ _ ⟨a, ha⟩))

variable (new : ∀ Q, good Q → ∀ᶠ q in 𝓕, q ∉ Q ∧ good (insert q Q))
include new

section
variable (π : R →+* κ) (loc : ∀ x, π x ≠ 0 → IsUnit x) (h2 : (2 : κ) ≠ 0)
include loc h2

theorem kernel_signs {A B : P → P → R} (weylNumeratorGL : ∀ Q, good Q → ∀ a ∈ Q, ∀ b ∈ Q, A b a = -A a b)
    (altB : ∀ Q, good Q → ∀ a ∈ Q, ∀ b ∈ Q, B b a = -B a b)
    (min : ∀ Q, good Q → ∀ n (v : Fin n → P), Injective v → (∀ i, v i ∈ Q) → (of fun i j => A (v i) (v j)).det = (of fun i j => B (v i) (v j)).det)
    (rich : ∀ Q, good Q → ∀ x : P → R, ∀ a ∈ Q, π (x a) ≠ 0 → ∀ᶠ q in 𝓕, π (∑ r ∈ Q, B q r * x r) ≠ 0) :
    ∃ c d : P → ℤˣ, (∀ᶠ q in 𝓕, c q = 1) ∧ ∀ Q, good Q → ∀ a ∈ Q, ∀ b ∈ Q, (c a : ℤ) * A a b = B a b * (d b : ℤ) := by
  have half : ∀ {x : R}, x = -x → x = 0 := fun h => (loc 2 (by rwa [map_ofNat])).mul_left_cancel (by linear_combination h)
  have one : ∀ Q, good Q → ∀ a ∈ Q, ∀ᶠ q in 𝓕, π (B q a) ≠ 0 := fun Q g a h => by
    simpa [Pi.single_apply, h] using rich Q g (Pi.single a 1) a h (by simp)
  have : ∀ a, (∃ Q, good Q ∧ a ∈ Q) → ∃ d : ℤˣ, ∀ᶠ q in 𝓕, A q a = (d : ℤ) * B q a := fun a ⟨Q, g, h⟩ => by
    rw [← Ultrafilter.eventually_exists_iff]
    filter_upwards [new Q g, one Q g a h] with q ⟨n, g⟩ ne
    have m : ∀ i, ![q, a] i ∈ insert q Q := by simp [h]
    have e := min _ g 2 _ (by simpa using (ne_of_mem_of_not_mem h n).symm) m
    rw [det_two (of _) (fun i j => weylNumeratorGL _ g _ (m i) _ (m j)) fun i => half (weylNumeratorGL _ g _ (m i) _ (m i)),
      det_two (of _) (fun i j => altB _ g _ (m i) _ (m j)) fun i => half (altB _ g _ (m i) _ (m i))] at e
    change A q a ^ 2 = B q a ^ 2 at e
    by_cases k : π (A q a + B q a) = 0
    · exact ⟨-1, (loc (A q a + B q a - 2 * B q a) (by rw [map_sub, k]; simp [map_ofNat, h2, ne])).mul_left_cancel (by push_cast; linear_combination e)⟩
    exact ⟨1, (loc _ k).mul_left_cancel (by push_cast; linear_combination e)⟩
  choose! d hd using this
  obtain ⟨e, he⟩ : ∃ e, ∀ᶠ q in 𝓕, d q = e := Ultrafilter.eventually_exists_iff.1 (by simp)
  refine ⟨(e * d ·), d, he.mono fun q h => by simp [h], fun Q g a ha b hb => ?_⟩
  obtain rfl | ab := eq_or_ne a b
  · simp [half (weylNumeratorGL Q g a ha a ha), half (altB Q g a ha a ha)]
  have both := (hd a ⟨Q, g, ha⟩).and (hd b ⟨Q, g, hb⟩)
  obtain ⟨c, ⟨cn, g'⟩, ne, rfl, ca, cb⟩ := ((new Q g).and ((one Q g b hb).and (he.and both))).exists
  have hc := Q.mem_insert_self c
  obtain ⟨s, hs⟩ : ∃ s : R, s = (d a : ℤ) * (d b : ℤ) := ⟨_, rfl⟩
  have ss : s * s = 1 := by simpa [hs] using sign_mul_self (R := R) (d a * d b)
  obtain ⟨q, ⟨qn, g''⟩, nc, qc, ⟨qa, qb⟩, u⟩ := ((new _ g').and ((one _ g' c hc).and ((hd c ⟨_, g', hc⟩).and (both.and
    (rich _ g' (Pi.single a (2 * s * B c b) - Pi.single b (2 * s * B c a) - Pi.single c ((d c : ℤ) * A a b + s * B a b)) a (by simp [ha])
      (by simp [ab, ne_of_mem_of_not_mem ha cn, map_ofNat, h2, ne, ((IsUnit.of_mul_eq_one _ ss).map π).ne_zero])))))).exists
  have m : ∀ i, ![q, c, a, b] i ∈ insert q (insert c Q) := by simp [Fin.forall_fin_succ, ha, hb]
  rw [Finset.mem_insert, not_or] at qn
  have e := min _ g'' 4 _ (List.nodup_ofFn.1 (by
    simp [ab, qn.1, (ne_of_mem_of_not_mem ha cn).symm, (ne_of_mem_of_not_mem hb cn).symm, (ne_of_mem_of_not_mem ha qn.2).symm,
      (ne_of_mem_of_not_mem hb qn.2).symm])) m
  rw [det_four (of _) (fun i j => weylNumeratorGL _ g'' _ (m i) _ (m j)) fun i => half (weylNumeratorGL _ g'' _ (m i) _ (m i)),
    det_four (of _) (fun i j => altB _ g'' _ (m i) _ (m j)) fun i => half (altB _ g'' _ (m i) _ (m i))] at e
  change pfaffianFour A q c a b ^ 2 = pfaffianFour B q c a b ^ 2 at e
  rw [← one_mul (pfaffianFour B q c a b ^ 2), ← ss, pfaffianFour, pfaffianFour, qc, qa, qb, ca, cb] at e
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', hc,
    Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, if_true] at u
  have : (d c : ℤ) * A a b = s * B a b := ((loc _ u).mul (loc _ nc)).mul_left_cancel (by subst hs; linear_combination -e)
  subst hs; push_cast
  linear_combination ((d a : ℤ) : R) * this + B a b * ((d b : ℤ) : R) * sign_mul_self (R := R) (d a)

theorem exists_signs (S : Sys good W) (T : Sys good V) (g₀ : good Q₀) (base : ∀ Q, good Q → Q₀ ⊆ Q)
    (inter : ∀ {Q Q'}, good Q → good Q' → good (Q ∩ Q')) (seen : Seen good 𝓕 Y) (red : ∀ Q, good Q → ∀ v ∈ V Q, π ∘ v ∈ Y Q)
    (same : ∀ Q, good Q → ∀ J B, V Q = Charts.graph J B → ∃ A, W Q = Charts.graph J A ∧ ∀ I, pminor A I = pminor B I) :
    ∃ δ : P ⊕ P → ℤˣ, (∀ᶠ q in 𝓕, δ (.inr q) = 1) ∧ ∀ Q, good Q → ∀ v ∈ W Q, sg δ v ∈ V Q := by
  obtain ⟨J, hJ, ch⟩ := T.exists_chart g₀
  replace hJ := fun Q g => hJ.trans (base Q g)
  obtain ⟨B, eB, altB⟩ := T.exists_kernel inter hJ fun Q g => ch Q g (base Q g)
  replace same := fun Q g => same Q g _ _ (eB Q g)
  obtain ⟨A, eA, weylNumeratorGL⟩ := S.exists_kernel inter hJ fun Q g => (same Q g).imp fun _ => And.left
  obtain ⟨c, d, one, h⟩ := kernel_signs new π loc h2 weylNumeratorGL altB (fun Q g n v inj m => by
    obtain ⟨_, e, k⟩ := same Q g
    obtain rfl := Charts.graph_injective _ ((eA Q g).symm.trans e)
    have := fun A : Matrix Q Q R => principalMinor_eq_det_submatrix A (J := .image (fun i => ⟨v i, m i⟩) .univ) (fun i => ⟨v i, m i⟩) (.of_comp (f := Subtype.val) inj) (by simp)
    exact ((this _).symm.trans ((k _).trans (this _)) :)) fun Q g x a ha ne => by
    filter_upwards [new Q g, seen Q g (π ∘ (frame (sub J Q) (of fun a b : Q => B a b) *ᵥ fun r => x r))
      fun e => ne ((congrArg (fun f => π (f ⟨a, ha⟩)) (frame_mulVec_comp_chartCoordinate (sub J Q) _ fun r => x r)).symm.trans (congrFun e _))] with q ⟨n, g'⟩ k z
    obtain ⟨v, m, s⟩ : ∃ v ∈ V (insert q Q), ∀ r, v (sel (sub J _) r) = if r.1 ∈ Q then x r else 0 :=
      ⟨_, (eB _ g').ge (frame_mulVec_mem ..), congrFun (frame_mulVec_comp_chartCoordinate ..)⟩
    have nJ := mt (@hJ Q g q) n
    have s0 : v (.inl (last q Q)) = 0 := by simpa [sel, n, nJ] using s (last q Q)
    have f := mem_graph'.1 ((eB _ g').le m) (last q Q)
    simp only [s, of_apply] at f
    rw [Finset.sum_coe_sort _ fun r => B q r * if r ∈ Q then x r else 0] at f
    refine k _ (red _ g' v m) (by simp [s0]) ((congrArg π (by simpa [complementCoordinate, nJ, n] using f)).trans z) (congrArg (π ∘ ·)
      ((eq_frame_mulVec ((eB Q g).le ((T.drops g g' (Q.subset_insert q)).mem v m (unr_insert s0)))).trans (congrArg _ ?_)))
    ext; simp [sel_map_inc_of_subset, s]
  refine ⟨Sum.elim (J.piecewise c d) (J.piecewise d c), ?_, fun Q g v m => (eB Q g).ge (mem_graph'.2 fun a => ?_)⟩
  · filter_upwards [one, new _ g₀] with q a b
    simp [a, mt (@hJ _ g₀ q) b.1]
  rw [mono_apply, id, mem_graph'.1 ((eA Q g).le m), Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    by_cases i : a.1 ∈ J <;> by_cases j : b.1 ∈ J <;> simp [sel, complementCoordinate, i, j, ← mul_assoc, h Q g a a.2 b b.2]
end

theorem signs_eq_one (h2 : (2 : κ) ≠ 0) {V : Bool → Bool → Fam P κ} (S : ∀ b t, Sys good (V b t)) (seen : ∀ b, Seen good 𝓕 fun Q => V b true Q ⊔ V b false Q)
    (δ : Bool → P ⊕ P → ℤˣ) (one : ∀ b, ∀ᶠ q in 𝓕, δ b (.inr q) = 1) {r : ℕ}
    (full : ∀ Q, good Q → ∑ b, finrank κ ↥(V b true Q ⊓ V b false Q) + r ≤ 2 * Q.card)
    (bd : ∀ Q, good Q → 2 * Q.card ≤ ∑ b, finrank κ ↥(V b true Q ⊓ (V b false Q).comap (sg (δ b))) + r)
    (g₀ : good Q₀) (b) (k : Q₀ ⊕ Q₀) : δ b (k.map (·.1) (·.1)) = 1 := by
  let Z b Q := V b true Q ⊓ (V b false Q).comap (sg (δ b))
  change ∀ Q, good Q → _ ≤ ∑ b, finrank κ (Z b Q) + r at bd
  let N b Q q := (Z b (insert q Q) ⊓ LinearMap.ker (LinearMap.proj (.inl (last q Q)))).map (rs (Q.subset_insert q))
  let m Q := ∑ b, finrank κ (Z b Q) + r - 2 * Q.card
  let Min Q := (good Q ∧ Q₀ ⊆ Q) ∧ ∀ Q', good Q' ∧ Q₀ ⊆ Q' → m Q ≤ m Q'
  have step : ∀ Q, Min Q → ∀ᶠ q in 𝓕, Min (insert q Q) ∧ ∀ b, N b Q q = Z b Q := fun Q ⟨⟨g, s⟩, min⟩ => (new Q g).mono fun q ⟨n, g'⟩ => by
    have d := fun b t => (S b t).drops g g' (Q.subset_insert q)
    have le : ∀ b, N b Q q ≤ Z b Q := fun b => Submodule.map_le_iff_le_comap.2 fun v ⟨h, (z : v _ = 0)⟩ =>
      ⟨(d b _).mem v h.1 (unr_insert z), Set.mem_of_eq_of_mem (s := (V b false Q).carrier) (by ext (k | k) <;> rfl) ((d b _).mem (sg (δ b) v) h.2 (unr_insert (by simp [z])))⟩
    have rk : ∀ b, finrank κ (Z b (insert q Q)) ≤ finrank κ (N b Q q) + 1 := fun b => by
      let s := (LinearMap.proj (.inl (last q Q))).comp (Z b (insert q Q)).subtype
      rw [← s.finrank_range_add_finrank_ker, add_comm]
      exact add_le_add (LinearMap.finrank_le_finrank_of_injective (f := (rs (Q.subset_insert q) ∘ₗ (Z b _).subtype).restrict (p := LinearMap.ker s) (q := N b Q q)
        fun v h => ⟨v, ⟨v.2, h⟩, rfl⟩) ((injective_iff_map_eq_zero _).2 fun v h => Subtype.ext (Subtype.ext
          ((d b _).inj _ v.1.2.1 (unr_insert v.2) (congrArg Subtype.val h))))) ((Submodule.finrank_le _).trans (by simp))
    have s' := And.intro g' (s.trans (Q.subset_insert q))
    have : m (insert q Q) ≤ m Q ∧ ∀ b, finrank κ (Z b Q) ≤ finrank κ (N b Q q) := by
      have a := min _ s'; have b := bd _ g'; have c := fun b => Submodule.finrank_mono (le b)
      simp only [m, Fintype.sum_bool, Finset.card_insert_of_notMem n, Bool.forall_bool] at a b c rk ⊢
      omega
    exact ⟨⟨s', fun _ h => this.1.trans (min _ h)⟩, fun b => Submodule.eq_of_le_of_finrank_le (le b) (this.2 b)⟩
  have fix : ∀ Q, Min Q → ∀ b, ∀ x ∈ Z b Q, x = sg (δ b) x := fun Q h b x hx => by
    by_contra ne
    obtain ⟨q, ⟨-, e⟩, o, k⟩ := ((step Q h).and ((one b).and (seen b Q h.1.1 _ (sub_ne_zero.2 ne)))).exists
    obtain ⟨v, ⟨h, z : v _ = 0⟩, rfl⟩ := (e b).ge hx
    exact k (v - sg (δ b) v) (Submodule.sub_mem_sup h.1 h.2) (by simp [z]) (by simp [o]) (by ext (k | k) <;> rfl)
  obtain ⟨Q, h⟩ : ∃ Q, Min Q := ⟨_, argminOn_mem m {Q | good Q ∧ Q₀ ⊆ Q} ⟨Q₀, g₀, subset_rfl⟩, fun _ h => argminOn_le m {Q | good Q ∧ Q₀ ⊆ Q} h⟩
  obtain ⟨i, e⟩ : ∃ i : Q ⊕ Q, k.map (·.1) (·.1) = i.map (·.1) (·.1) := ⟨k.map (inc h.1.2) (inc h.1.2), by cases k <;> rfl⟩
  rw [e]; by_contra ne
  obtain ⟨q, ⟨⟨h, -⟩, qn, -⟩, no⟩ := (((step Q h).and (new Q h.1.1)).and (seen b Q h.1.1 (Pi.single i.swap 1) (by simp))).exists
  have le : ∀ b, Z b _ ≤ V b true (insert q Q) ⊓ V b false _ := fun b x m => ⟨m.1, by rw [fix _ h b x m]; exact m.2⟩
  have eq := Submodule.eq_of_le_of_finrank_le (le b) (by
    have a := (full _ h.1.1).trans (bd _ h.1.1); have c := fun b => Submodule.finrank_mono (le b)
    simp only [Fintype.sum_bool, Bool.forall_bool] at a c
    cases b <;> omega)
  have : ∀ t, ∃ w : (↥(insert q Q) → _) → κ, IsVec w ∧ space w = V b t (insert q Q) := fun t => by
    obtain ⟨J, A, e⟩ := (S b t).chart h.1.1
    have : IsVec (pluckerVector₂ (frame J A)) := ⟨isPlucker_pluckerVector₂ _, fun e => by simpa using congrFun e (sel J)⟩
    exact ⟨_, this, by rw [this.space_eq (one_smul κ _).symm, colSpan_frame, e]⟩
  choose w vec sp using this
  obtain ⟨j, hj⟩ : ∃ j, j = i.map (inc (Q.subset_insert q)) (inc (Q.subset_insert q)) := ⟨_, rfl⟩
  have := mem_flag_iff (c := id) (y := Pi.single j.swap 1) (fun _ => rfl) vec fun t => by rw [sp]; exact (S b t).iso h.1.1
  simp only [flag, sp] at this
  have n : ∀ a : Q, q ≠ a := fun a e => qn (e ▸ a.2)
  refine no _ (this.2 fun x m => ?_) (by cases i <;> simp [hj, n]) (by cases i <;> simp [hj, n]) (by ext (k | k) <;> cases i <;> simp [hj, Pi.single_apply])
  have := congrFun (fix _ h b x (eq.ge m)) j
  rw [mono_apply, show j.map (·.1) (·.1) = i.map (·.1) (·.1) by subst hj; cases i <;> rfl, Int.units_ne_iff_eq_neg.1 ne] at this
  have : x j = 0 := mul_left_cancel₀ h2 (by push_cast [id] at this; linear_combination this)
  cases j <;> simpa [form, Pi.single_apply, -Finset.univ_eq_attach] using this

end ArtinSoluble.L.LagrangianBundles.LagrangianSigns
