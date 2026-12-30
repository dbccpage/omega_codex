import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TriangularFlatStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.TraceFormKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.PowerSeriesRing

noncomputable section
namespace ProPGrothendieck.SO.F
open Module ProPGrothendieck.VirtuallySolubleAction MulAction
open scoped Pointwise
section
variable {F V K : Type} [Field F] [AddCommGroup V] [Module F V] [Group K]
theorem tr_det [FiniteDimensional F V] (f : End F V) {W₁ W₂ : Submodule F V} (l : W₁ ≤ W₂) (h₁ : ∀ v ∈ W₁, f v ∈ W₁) (h₂ : ∀ v ∈ W₂, f v ∈ W₂) {a : F} (e : ∀ v ∈ W₂, f v - a • v ∈ W₁) :
    (f.restrict h₂).det = (f.restrict h₁).det * a ^ (finrank F W₂ - finrank F W₁) := by
  have t : W₁.submoduleOf W₂ ≤ (W₁.submoduleOf W₂).comap (f.restrict h₂) := fun v m => h₁ _ m
  rw [LinearMap.det_eq_det_mul_det _ _ t, ← LinearMap.det_conj _ (Submodule.submoduleOfEquivOfLe l), show Submodule.mapQ _ _ _ t = a • 1 from Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    (Submodule.Quotient.eq _ (y := a • v)).2 (e v v.2)), LinearMap.det_smul, map_one, mul_one, ← (Submodule.submoduleOfEquivOfLe l).finrank_eq, ← (W₁.submoduleOf W₂).finrank_quotient_add_finrank, Nat.add_sub_cancel]
  rfl
def trF {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (f : M → M) (l : List R) (v : M) : M := l.foldr (fun a v => f v - a • v) v
theorem finite_eigencharacters [FiniteDimensional F V] (ρ : K →* End F V) : {ν : K →* F | ∃ y ≠ 0, ∀ d, ρ d y = ν d • y}.Finite := by
  choose y y0 hy using fun ν : {ν : K →* F | ∃ y ≠ 0, ∀ d, ρ d y = ν d • y} => ν.2
  refine LinearIndependent.finite_of_isNoetherian (R := F) (v := y) (linearIndependent_iff'.2 fun s c e ν m => (smul_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff F _).1 fun φ => ?_)).resolve_right (y0 ν))
  have := linearIndependent_iff'.1 ((linearIndependent_monoidHom K F).comp _ Subtype.val_injective) s (fun ν => φ (c ν • y ν)) (funext fun d => ?_) ν m
  · exact this
  have := congrArg (fun z => φ (ρ d z)) e
  simp only [map_sum, map_smul, hy, map_zero, smul_eq_mul] at this
  exact (Finset.sum_apply ..).trans ((Finset.sum_congr rfl fun x _ => show φ (c x • y x) * x.1 d = _ by rw [map_smul, smul_eq_mul]; ring).trans this)
variable [CharZero F] [FiniteDimensional F V] [Nontrivial V] {ρ : K →* End F V}
theorem exists_fixed_vector_of_unipotent₄ (n : ∀ c, IsNilpotent (ρ c - 1)) : ∃ x ≠ 0, ∀ c, ρ c x = x := by
  let Φ := LinearMap.toMatrixAlgEquiv (finBasis F V)
  have j c : Φ (ρ c - 1) ∈ Submodule.span F (Set.range fun c => Φ (ρ c - 1)) := Submodule.subset_span ⟨c, rfl⟩
  obtain ⟨m, hm⟩ := exists_pow_eq_bot_of_trace_zero (I := Submodule.span F (Set.range fun c => Φ (ρ c - 1))) (Submodule.mul_le.1 (by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (j (a * b)) (j a)) (j b)
    rwa [← map_sub, ← map_sub, map_mul, show ρ a * ρ b - 1 - (ρ a - 1) - (ρ b - 1) = (ρ a - 1) * (ρ b - 1) by noncomm_ring, map_mul] at this)) fun a m =>
    (Submodule.span_le (p := LinearMap.ker (Matrix.traceLinearMap _ F F))).2 (by rintro _ ⟨c, rfl⟩; exact (Matrix.isNilpotent_trace_of_isNilpotent ((n c).map Φ)).eq_zero) m
  by_contra! h
  have : ∀ m : ℕ, ∀ x : V, x ≠ 0 → ∃ a ∈ Submodule.span F (Set.range fun c => Φ (ρ c - 1)) ^ m, Φ.symm a x ≠ 0 := fun m x x0 => by
    induction m with
    | zero => exact ⟨1, Submodule.one_le.1 le_rfl, by simpa⟩
    | succ m i =>
      obtain ⟨a, u, w⟩ := i
      obtain ⟨c, e⟩ := h _ w
      exact ⟨Φ (ρ c - 1) * a, by rw [pow_succ']; exact Submodule.mul_mem_mul (j c) u, by simpa [sub_eq_zero] using e⟩
  obtain ⟨x, x0⟩ := exists_ne (0 : V)
  obtain ⟨a, u, w⟩ := this m x x0
  exact w (by simp [(Submodule.mem_bot F).1 (hm ▸ u)])
theorem tr_ev (n : ∀ c ∈ commutator K, IsNilpotent (ρ c - 1)) {S : Set K} (s : ∀ e ∈ S, ∃ l : List F, ∀ v, trF (ρ e) l v = 0) : ∃ x ≠ 0, ∀ e ∈ S, ∃ a : F, ρ e x = a • x := by
  obtain ⟨M, -, m⟩ := exists_minimal_le_of_wellFoundedLT (fun M : Submodule F V => M ≠ ⊥ ∧ ∀ g, ∀ x ∈ M, ρ g x ∈ M) ⊤ ⟨top_ne_bot, fun _ _ _ => trivial⟩
  have k : ∀ N : Submodule F V, (∃ x ∈ M, x ≠ 0 ∧ x ∈ N) → (∀ g, ∀ x ∈ M, x ∈ N → ρ g x ∈ N) → M ≤ N := fun N ⟨x, a, b, c⟩ h =>
    (m.2 (y := M ⊓ N) ⟨fun o => b ((Submodule.mem_bot F).1 (o ▸ ⟨a, c⟩)), fun g x o => ⟨m.1.2 g x o.1, h g x o.1 o.2⟩⟩ inf_le_left).trans inf_le_right
  obtain ⟨x, a, b⟩ := Submodule.exists_mem_ne_zero_of_ne_bot m.1.1
  have fn := eq_zero_of_zero_mem_intertwinedPairsInto M.injective_subtype
  obtain ⟨r, h⟩ := exists_monoidHom_pair_mem fn fun k => exists_mem_intertwinedPairsInto_subtype (m.1.2 k)
  have := Submodule.nontrivial_iff_ne_bot.2 m.1.1
  obtain ⟨y, y0, hy⟩ := exists_fixed_vector_of_unipotent₄ (ρ := r.comp (commutator K).subtype) fun c => isNilpotent_sub_one_of_pair_mem fn h (n c c.2)
  have f := k (⨅ c : commutator K, LinearMap.eqLocus (ρ c) 1) ⟨y, y.2, fun o => y0 (Subtype.ext o), (Submodule.mem_iInf _).2 fun c => (h c y).trans (congrArg Subtype.val (hy c))⟩ fun g z _ o => (Submodule.mem_iInf _).2 fun c => by
    have := congrArg (ρ g) ((Submodule.mem_iInf _).1 o ⟨_, (inferInstance : (commutator K).Normal).conj_mem' _ c.2 g⟩)
    simpa [← End.mul_apply, ← map_mul, mul_assoc] using this
  have cm g e z (o : z ∈ M) : ρ e (ρ g z) = ρ g (ρ e z) := by
    have := congrArg (ρ (g * e)) ((Submodule.mem_iInf _).1 (f o) ⟨_, Subgroup.commutator_mem_commutator (trivial : e⁻¹ ∈ ⊤) (trivial : g⁻¹ ∈ ⊤)⟩)
    simpa [← End.mul_apply, ← map_mul, mul_assoc, commutatorElement_def] using this
  refine ⟨x, b, fun e o => ?_⟩
  obtain ⟨l, hl⟩ := s e o
  have : trF (ρ e) l x ∈ M ∧ (trF (ρ e) l x = 0 → ∃ a : F, ∃ z ∈ M, z ≠ 0 ∧ ρ e z = a • z) := by
    clear hl
    induction l with
    | nil => exact ⟨a, fun o => (b o).elim⟩
    | cons c l i => exact ⟨sub_mem (m.1.2 _ _ i.1) (M.smul_mem _ i.1), fun o => (em _).elim i.2 fun q => ⟨c, _, i.1, q, sub_eq_zero.1 o⟩⟩
  obtain ⟨c, z⟩ := this.2 (hl x)
  exact ⟨c, k (LinearMap.eqLocus (ρ e) (c • 1)) z (fun g z u (w : ρ e z = c • z) => show ρ e _ = c • _ by rw [cm g e z u, w, map_smul]; rfl) a⟩
end
variable {F V Γ : Type} [Field F] [AddCommGroup V] [Module F V] [Group Γ] [MulSemiringAction Γ F] [DistribMulAction Γ V] [SMulDistribClass Γ F V] {D : Subgroup Γ} (tv : ∀ d ∈ D, ∀ f : F, d • f = f)
variable (Γ) in
abbrev trS (W : Submodule F V) : Subgroup Γ := stabilizer Γ (W : Set V)
omit [MulSemiringAction Γ F] [SMulDistribClass Γ F V] in
theorem tr_s {W : Submodule F V} {g : Γ} : g ∈ trS Γ W ↔ ∀ v, g • v ∈ W ↔ v ∈ W := mem_stabilizer_set
variable (V) in
def trR : D →* End F V where
  toFun d := ⟨⟨(d.1 • ·), smul_add _⟩, fun f v => by simp [smul_distrib_smul, tv _ d.2]⟩
  map_one' := LinearMap.ext (one_smul Γ)
  map_mul' a b := LinearMap.ext (mul_smul a.1 b.1)
variable [FiniteDimensional F V]
include tv in
theorem tr_st {W : Submodule F V} {d} (m : d ∈ D) (h : ∀ v ∈ W, d • v ∈ W) : d ∈ trS Γ W := tr_s.2 fun v => ⟨fun o => by
  obtain ⟨w, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((trR V tv ⟨d, m⟩).restrict h) from fun a b e => Subtype.ext (MulAction.injective d (congrArg Subtype.val e))) ⟨_, o⟩
  exact MulAction.injective d (congrArg Subtype.val e) ▸ w.2, h v⟩
variable (D) in
def trG (W : Submodule F V) : Prop := D ≤ trS Γ W ∧ (trS Γ W).FiniteIndex
variable [CharZero F] [D.Normal] {S : Set Γ} (sD : S ⊆ D) (cl : ∀ W : Submodule F V, S ⊆ trS Γ W → D ≤ trS Γ W) (nl : ∀ c ∈ ⁅D, D⁆, ∃ n, ∀ v : V, trF (c • ·) (List.replicate n (1 : F)) v = 0)
  (sp : ∀ e ∈ S, ∃ l : List F, ∀ v : V, trF (e • ·) l v = 0)
include tv sD cl nl sp
omit [D.Normal] in
theorem tr_vec {W : Submodule F V} (h : trG D W) (t : W ≠ ⊤) : ∃ ρ : D →* End F (V ⧸ W), (∀ (d : D) v, ρ d (W.mkQ v) = W.mkQ (d.1 • v)) ∧ ∃ x ∉ W, ∃ μ : Γ → F, ∀ d ∈ D, d • x - μ d • x ∈ W := by
  have kp d (m : d ∈ D) v := (tr_s.1 (h.1 m) v).2
  obtain ⟨ρ, hρ⟩ := exists_monoidHom_pair_mem (ρ := trR V tv) (eq_zero_of_zero_pair_mem_intertwined_mkQ W) fun d => exists_mem_intertwinedPairsOutOf_mkQ (kp _ d.2)
  replace hρ : ∀ (d : D) v, ρ d (W.mkQ v) = W.mkQ (d.1 • v) := fun d v => (hρ d v).symm
  have fl (d : D) (l : List F) v : trF (ρ d) l (W.mkQ v) = W.mkQ (trF (d.1 • ·) l v) := by
    induction l with
    | nil => rfl
    | cons a l i => exact (congrArg (fun x => ρ d x - a • x) i).trans (by rw [hρ]; exact (map_sub W.mkQ _ (a • _)).symm)
  have := Submodule.Quotient.nontrivial_iff.2 t
  obtain ⟨x, x0, hx⟩ := tr_ev (ρ := ρ) (S := Subtype.val ⁻¹' S) (fun c m => by
    obtain ⟨n, hn⟩ := nl c (by rw [← Subgroup.map_subtype_commutator]; exact ⟨c, m, rfl⟩)
    refine ⟨n, LinearMap.ext (W.mkQ_surjective.forall.2 fun v => .trans ?_ ((fl c _ v).trans (by rw [hn, map_zero]; rfl)))⟩
    clear hn
    induction n with
    | zero => rfl
    | succ n i => rw [pow_succ', End.mul_apply, i]; simp [trF, List.replicate_succ]) fun e m => (sp e m).imp fun l o => W.mkQ_surjective.forall.2 fun v => (fl e l v).trans (by rw [o, map_zero])
  obtain ⟨x, rfl⟩ := W.mkQ_surjective x
  replace x0 : x ∉ W := fun o => x0 ((Submodule.Quotient.mk_eq_zero W).2 o)
  have ml {y} : y ∈ W ⊔ F ∙ x ↔ ∃ a : F, y - a • x ∈ W := by
    simp only [Submodule.mem_sup, Submodule.mem_span_singleton]
    exact ⟨by rintro ⟨w, m, _, ⟨a, rfl⟩, rfl⟩; exact ⟨a, by simpa⟩, fun ⟨a, m⟩ => ⟨_, m, _, ⟨a, rfl⟩, sub_add_cancel _ _⟩⟩
  have := cl (W ⊔ F ∙ x) fun e m => tr_st tv (sD m) fun v o => by
    obtain ⟨a, u⟩ := ml.1 o
    obtain ⟨b, w⟩ := hx ⟨e, sD m⟩ m
    have w : e • x - b • x ∈ W := (Submodule.Quotient.eq W).1 ((hρ _ x).symm.trans w)
    refine ml.2 ⟨a * b, ?_⟩
    have := add_mem (kp e (sD m) _ u) (W.smul_mem a w)
    rwa [smul_sub, smul_distrib_smul, tv _ (sD m), smul_sub, sub_add_sub_cancel, smul_smul] at this
  choose! μ hμ using fun d (m : d ∈ D) => ml.1 ((tr_s.1 (this m) x).2 (ml.2 ⟨1, by simp⟩))
  exact ⟨ρ, hρ, x, x0, μ, hμ⟩
theorem tr_step {W : Submodule F V} (h : trG D W) (t : W ≠ ⊤) : ∃ W' > W, trG D W' ∧ ∀ d ∈ D, ∃ a : F, ∀ v ∈ W', d • v - a • v ∈ W := by
  have kp d (m : d ∈ D) v := (tr_s.1 (h.1 m) v).2
  obtain ⟨ρ, hρ, x, x0, μ, hμ⟩ := tr_vec tv sD cl nl sp h t
  obtain ⟨E, mE⟩ : ∃ E : (Γ → F) → Submodule F V, ∀ μ v, v ∈ E μ ↔ ∀ d ∈ D, d • v - μ d • v ∈ W := ⟨fun μ => ⨅ d : D, W.comap (trR V tv d - μ d • 1), fun _ _ => (Submodule.mem_iInf _).trans Subtype.forall⟩
  have lE μ : W ≤ E μ := fun v o => (mE _ _).2 fun d m => sub_mem (kp d m v o) (W.smul_mem _ o)
  have mv μ (g : Γ) (o : g ∈ trS Γ W) v (u : v ∈ E μ) : g • v ∈ E fun d => g • μ (g⁻¹ * d * g) := (mE _ _).2 fun d m => by
    have := (tr_s.1 o _).2 ((mE _ _).1 u _ (‹D.Normal›.conj_mem' d m g))
    rwa [smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel_left, mul_smul, smul_distrib_smul g (μ _)] at this
  have fi := finite_eigencharacters ρ
  have xE := (mE μ x).2 hμ
  refine ⟨E μ, lt_of_le_of_ne (lE μ) fun o => x0 (o ▸ xE), ⟨fun d m => tr_st tv m fun v o => ?_, ?_⟩, fun d m => ⟨μ d, fun v o => (mE _ _).1 o d m⟩⟩
  · simpa using add_mem (lE μ ((mE _ _).1 o d m)) ((E μ).smul_mem (μ d) o)
  have : (orbit (trS Γ W) (E μ : Set V)).Finite := (fi.image fun ν => {v : V | ∀ d : D, d.1 • v - ν d • v ∈ W}).subset (by
    rintro _ ⟨⟨g, o⟩, rfl⟩
    have e : g • (E μ : Set V) = E fun d => g • μ (g⁻¹ * d * g) := Set.Subset.antisymm (by rintro _ ⟨v, u, rfl⟩; exact mv μ g o v u) fun v u => ⟨g⁻¹ • v, by
      simpa [mul_assoc] using mv _ g⁻¹ (inv_mem o) v u, smul_inv_smul g v⟩
    have y0 : W.mkQ (g • x) ≠ 0 := fun z => x0 ((tr_s.1 o x).1 ((Submodule.Quotient.mk_eq_zero W).1 z))
    have q (d : D) : ρ d (W.mkQ (g • x)) = (g • μ (g⁻¹ * d * g)) • W.mkQ (g • x) := (hρ _ _).trans ((Submodule.Quotient.eq W).2 ((mE _ _).1 (mv μ g o x xE) d d.2))
    refine ⟨⟨⟨fun d => g • μ (g⁻¹ * d * g), smul_left_injective F y0 ?_⟩, fun a b => smul_left_injective F y0 ?_⟩, ⟨_, y0, q⟩, (e.trans (Set.ext fun v => (mE _ _).trans Subtype.forall')).symm⟩
    · exact (q 1).symm.trans (by rw [map_one]; exact (one_smul F _).symm)
    · exact (q (a * b)).symm.trans (by simp only [map_mul, End.mul_apply, q, map_smul, smul_smul, mul_comm]))
  have i : (trS Γ (E μ)).relIndex (trS Γ W) ≠ 0 := (index_stabilizer (trS Γ W) (E μ : Set V)).trans_ne (Set.ncard_ne_zero_of_mem (mem_orbit_self _) this)
  exact ⟨Subgroup.relIndex_top_right (trS Γ (E μ)) ▸ Subgroup.relIndex_ne_zero_trans i (by rw [Subgroup.relIndex_top_right]; exact h.2.index_ne_zero)⟩
theorem tr_pair {k} (m : k ∈ D) (τ : F) (W : Submodule F V) (h : trG D W) (n : ∃ v : V, ∀ w, v - (k • w - τ • w) ∉ W) : ∃ W₁ ≥ W, ∃ W₂ > W₁, trG D W₁ ∧ trG D W₂ ∧ ∀ v ∈ W₂, k • v - τ • v ∈ W₁ := by
  induction W using WellFoundedGT.induction with
  | ind W i =>
    obtain ⟨v, n⟩ := n
    obtain ⟨W', l, g, e⟩ := tr_step tv sD cl nl sp h fun o => n 0 (o ▸ trivial)
    obtain ⟨a, e⟩ := e k m
    by_cases o : a = τ
    · exact ⟨W, le_rfl, W', l, h, g, o ▸ e⟩
    obtain ⟨W₁, l', r⟩ := i W' l g ⟨v, fun w u => n (w + (a - τ)⁻¹ • (v - (k • w - τ • w))) (by
      have := neg_mem (e _ (W'.smul_mem (a - τ)⁻¹ u))
      generalize hy : v - (k • w - τ • w) = y at this
      refine (congrArg (· ∈ W) ?_).mpr this
      rw [smul_add, smul_add, show a • (a - τ)⁻¹ • y = y + τ • (a - τ)⁻¹ • y by rw [← sub_eq_iff_eq_add, ← sub_smul, smul_inv_smul₀ (sub_ne_zero.2 o)], sub_eq_iff_eq_add.1 hy]
      abel)⟩
    exact ⟨W₁, l.le.trans l', r⟩
end ProPGrothendieck.SO.F
