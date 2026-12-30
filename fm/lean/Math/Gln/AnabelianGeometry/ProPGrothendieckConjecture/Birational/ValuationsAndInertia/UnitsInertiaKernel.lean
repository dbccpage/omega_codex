import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.KummerTheory.RootOfFixedElement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.DecompositionGroup

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Function
theorem exists_isProLElement_mem_closed {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {l : ℕ} (hl : l.Prime) (z : G) :
    ∃ y, IsProLElement₂ l y ∧ ∀ T : Set G, IsClosed T → (∀ k, ¬ l ∣ k → z ^ k ∈ T) → y ∈ T := by
  have : Nonempty {d // ¬ l ∣ d} := ⟨⟨1, hl.not_dvd_one⟩⟩
  obtain ⟨y, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun d : {d // ¬ l ∣ d} => closure ((z ^ ·) '' {k | ¬ l ∣ k ∧ d.1 ∣ k}))
    (fun d e => ⟨⟨_, hl.not_dvd_mul d.2 e.2⟩, closure_mono (Set.image_mono fun k o => ⟨o.1, (dvd_mul_right _ _).trans o.2⟩), closure_mono (Set.image_mono fun k o => ⟨o.1, (dvd_mul_left _ _).trans o.2⟩)⟩)
    (fun d => ⟨_, subset_closure ⟨d, ⟨d.2, dvd_rfl⟩, rfl⟩⟩) (fun _ => isClosed_closure.isCompact) fun _ => isClosed_closure
  rw [Set.mem_iInter] at h
  refine ⟨y, fun V => ?_, fun T c o => closure_minimal (by rintro _ ⟨k, a, rfl⟩; exact o k a.1) c (h this.some)⟩
  have : V.toSubgroup.FiniteIndex := V.toOpenSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, d, a, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd this.1 l hl.one_lt.ne'
  refine ⟨n, closure_minimal (t := (· ^ l ^ n) ⁻¹' (V.toSubgroup : Set G)) ?_ (V.toOpenSubgroup.isClosed.preimage (continuous_pow _)) (h ⟨d, a⟩)⟩
  rintro _ ⟨_, ⟨-, k, rfl⟩, rfl⟩
  show (z ^ (d * k)) ^ l ^ n ∈ V.toSubgroup
  rw [← pow_mul, mul_comm, ← mul_assoc, ← e, pow_mul]
  exact pow_mem (V.toSubgroup.pow_index_mem z) k
section
variable {Ω : Type} [Field Ω] {V : ValuationSubring Ω}
theorem isAlgebraic_of_range_algebraMap_le {R S : Type} [Field R] [Field S] [Algebra R Ω] [Algebra S Ω] (h : ∀ r, ∃ s, algebraMap S Ω s = algebraMap R Ω r) {x : Ω} (a : IsAlgebraic R x) : IsAlgebraic S x := by
  obtain ⟨f, f0, e⟩ := a
  obtain ⟨q, u⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap S Ω) (f.map (algebraMap R Ω))).2 fun i => by rw [Polynomial.coeff_map]; exact h _)
  exact ⟨q, fun o => f0 (by simpa [o] using u.symm), by rwa [← Polynomial.eval_map_algebraMap, u, Polynomial.eval_map_algebraMap]⟩
theorem valuation_map_eq_of_mem_subfield_closure (σ : Ω →+* Ω) (A : Submonoid Ω) (h : ∀ a ∈ A, V.valuation (σ a) = V.valuation a ∧ ∀ b ∈ A, V.valuation a = V.valuation b → a - b = 0 ∨ a - b ∈ A ∧ V.valuation (a - b) = V.valuation a)
    (n : ∀ a ∈ A, -a ∈ A) {x : Ω} (m : x ∈ Subfield.closure (A : Set Ω)) : V.valuation (σ x) = V.valuation x := by
  classical
  suffices ∀ x ∈ Subring.closure (A : Set Ω), V.valuation (σ x) = V.valuation x by
    obtain ⟨y, a, z, b, rfl⟩ := Subfield.mem_closure_iff.1 m
    simp [this y a, this z b]
  intro x m
  rw [Subring.mem_closure_iff, Submonoid.closure_eq] at m
  obtain ⟨g, a, rfl⟩ : ∃ g : V.ValueGroup →₀ Ω, (∀ γ, g γ = 0 ∨ g γ ∈ A ∧ V.valuation (g γ) = γ) ∧ x = g.sum fun _ a => a := by
    induction m using AddSubgroup.closure_induction with
    | mem x m => exact ⟨.single (V.valuation x) x, fun γ => by rw [Finsupp.single_apply]; split_ifs with o <;> simp [*, show x ∈ A from m], by simp⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ u v =>
      obtain ⟨f, a, rfl⟩ := u
      obtain ⟨g, b, rfl⟩ := v
      refine ⟨f + g, fun γ => ?_, (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
      rcases a γ with o | o
      · simpa [o] using b γ
      rcases b γ with o' | o'
      · simp [o, o']
      simpa [o.2] using (h _ o.1).2 _ (n _ o'.1) (by simp [o.2, o'.2])
    | neg x _ u =>
      obtain ⟨f, a, rfl⟩ := u
      exact ⟨-f, fun γ => (a γ).imp (by simp) fun o => ⟨n _ o.1, by simp [o.2]⟩, by simp [Finsupp.sum]⟩
  obtain rfl | g0 := eq_or_ne g 0
  · simp
  obtain ⟨γ, b, c⟩ := g.support.exists_max_image id (Finsupp.support_nonempty_iff.2 g0)
  have d := fun γ (o : γ ∈ g.support) => (a γ).resolve_left (Finsupp.mem_support_iff.1 o)
  have e : ∀ f : V.ValueGroup → Ω, (∀ γ ∈ g.support, V.valuation (f γ) = γ) → V.valuation (∑ γ ∈ g.support, f γ) = γ := fun f u =>
    (V.valuation.map_sum_eq_of_lt b fun i o => by
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at o
      rw [u i o.1, u γ b]
      exact lt_of_le_of_ne (c i o.1) o.2).trans (u γ b)
  rw [Finsupp.sum, map_sum, e _ fun γ o => (d γ o).2, e _ fun γ o => (h _ (d γ o).1).1.trans (d γ o).2]
variable {k : Subfield Ω} (kV : ∀ c ∈ k, c ∈ V) (rc : ∀ a, ∀ n > 0, a ^ n ∈ k → a ∈ k) {j : ℕ} {t : Fin j → Ω} {l : ℕ} [hl : Fact l.Prime]
theorem ke_iterate {g : Ω → Ω} (h : PreservesValuationSubring₂ V g) (n : ℕ) : PreservesValuationSubring₂ V g^[n] := fun x => by
  induction n with
  | zero => rfl
  | succ n i => rw [iterate_succ_apply', h, i]
theorem ie_of_ke_of_fixes_constants (rs : ∀ x ∈ V, ∃ c ∈ k, V.valuation (x - c) < 1) (g : Ω ≃+* Ω) (h : PreservesValuationSubring₂ V g) (f : ∀ c ∈ k, g c = c) : IsInertiaElement₃ V g := fun x m => by
  obtain ⟨c, a, b⟩ := rs x m
  have : V.valuation (g (x - c)) < 1 := by rwa [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← map_inv₀, h, map_eq_zero, ← FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂]
  simpa [f c a] using V.valuation.map_sub_lt this b
include kV
theorem valuation_eq_one_of_mem_constants {c : Ω} (m : c ∈ k) (o : c ≠ 0) : V.valuation c = 1 := (HyperbolicCurves.valuation_eq_one_iff_mem_and_inv_mem₁₀ o).2 ⟨kV _ m, kV _ (inv_mem m)⟩
include rc
theorem exists_ringEquiv_moving_single_root [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosed k] (ab : ValuationIndependenceStatement) (xt : ValuationPreservingExtension) (id : IsMulIndependentModulo t (V.valuation · = 1)) (al : ∀ S : Subfield Ω, k ≤ S → (∀ i, t i ∈ S) → Algebra.IsAlgebraic S Ω) (i : Fin j) :
    ∃ τ : Ω ≃+* Ω, PreservesValuationSubring₂ V τ ∧ (∀ c ∈ k, τ c = c) ∧ τ (t i) = t i ∧ (∀ h ≠ i, ∀ n b, b ^ l ^ n = t h → τ b = b) ∧ ∃ r, r ^ l = t i ∧ τ r ≠ r := by
  classical
  have p0 : ∀ e : Fin j → ℤ, ∏ i, t i ^ e i ≠ 0 := fun e => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (id.1 i)
  have tr : Transcendental (adjoin k (t '' {i}ᶜ)) (t i) := transcendental_adjoin_iff.2 ((ab k Ω V j t ⟨id.1, fun e ⟨c, o⟩ => id.2 e (o.trans (valuation_eq_one_of_mem_constants kV c.2 fun z => p0 e (by
    rwa [show algebraMap k Ω c = 0 from z, map_zero, map_eq_zero] at o)))⟩).1.transcendental_adjoin (by simp))
  have mK : ∀ x ∈ adjoin k (t '' {i}ᶜ), x ∈ (adjoin k (t '' {i}ᶜ))⟮t i⟯ := fun x m => _root_.algebraMap_mem _ (⟨x, m⟩ : adjoin k (t '' {i}ᶜ))
  have kK : ∀ c ∈ k, c ∈ (adjoin k (t '' {i}ᶜ))⟮t i⟯ := fun c m => mK _ (_root_.algebraMap_mem _ (⟨c, m⟩ : k))
  have tK : ∀ h, t h ∈ (adjoin k (t '' {i}ᶜ))⟮t i⟯ := fun h => (eq_or_ne h i).elim (· ▸ mem_adjoin_simple_self _ _) fun o => mK _ (subset_adjoin _ _ ⟨h, o, rfl⟩)
  have : Algebra.IsAlgebraic (adjoin k (t '' {i}ᶜ))⟮t i⟯ Ω := al (adjoin k (t '' {i}ᶜ))⟮t i⟯.toSubfield kK tK
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (t i) hl.out.pos
  obtain ⟨W, w, o⟩ := (HyperbolicCurves.exists_inertia_moving_root_of_coordinate l tr rfl).1 0
  obtain ⟨⟨s, sg⟩, -, mv⟩ := ((HyperbolicCurves.exists_inertia_moving_root_of_coordinate l tr rfl).2 r hr).1 W w (by simpa using o)
  let A : Submonoid Ω := {
    carrier := {a | ∃ n > 0, ∃ c ∈ k, ∃ e : Fin j → ℤ, a ^ n = c * ∏ i, t i ^ e i}
    one_mem' := ⟨1, one_pos, 1, one_mem _, 0, by simp⟩
    mul_mem' := fun ⟨n, a, c, b, e, u⟩ ⟨n', a', c', b', e', u'⟩ => ⟨n * n', mul_pos a a', c ^ n' * c' ^ n, mul_mem (pow_mem b _) (pow_mem b' _), fun i => e i * n' + e' i * n, by
      rw [mul_pow, pow_mul, pow_mul', u, u']
      simp only [zpow_add₀ (id.1 _), zpow_mul, zpow_natCast, Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]
      ring⟩ }
  have kA : ∀ c ∈ k, c ∈ A := fun c m => ⟨1, one_pos, c, m, 0, by simp⟩
  have tA : ∀ h b, ∀ n > 0, b ^ n = t h → b ∈ A := fun h b n a u => ⟨n, a, 1, one_mem _, Pi.single h 1, by simp [u, Pi.single_apply, apply_ite]⟩
  have iA : ∀ a ∈ A, a⁻¹ ∈ A := fun a ⟨n, b, c, d, e, u⟩ => ⟨n, b, c⁻¹, inv_mem d, -e, by simp [u, mul_comm]⟩
  have sA : ∀ (g : Ω ≃ₐ[(adjoin k (t '' {i}ᶜ))⟮t i⟯] Ω), ∀ a ∈ A, g a ∈ A ∧ V.valuation (g a) = V.valuation a := fun g a ⟨n, b, c, d, e, u⟩ => by
    have : g a ^ n = a ^ n := by rw [← map_pow, u]; exact g.commutes ⟨_, mul_mem (kK c d) (prod_mem fun h _ => zpow_mem (tK h) _)⟩
    exact ⟨⟨n, b, c, d, e, this.trans u⟩, (pow_left_inj₀ zero_le zero_le b.ne').1 (by rw [← map_pow, this, map_pow])⟩
  have sE : ∀ (g : Ω ≃ₐ[(adjoin k (t '' {i}ᶜ))⟮t i⟯] Ω), ∀ x ∈ Subfield.closure (A : Set Ω), g x ∈ Subfield.closure (A : Set Ω) := fun g =>
    (Subfield.closure_le (t := (Subfield.closure (A : Set Ω)).comap (g : Ω →+* Ω))).2 fun a m => Subfield.subset_closure (sA g a m).1
  have := al (.closure A) (fun c m => Subfield.subset_closure (kA c m)) fun h => Subfield.subset_closure (tA h _ 1 one_pos (pow_one _))
  obtain ⟨τ, a, b⟩ := xt Ω (.closure A) V s.toRingEquiv (fun x => ⟨fun m => by simpa using sE s.symm _ m, sE s x⟩) fun x m => by
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, ← valuation_map_eq_of_mem_subfield_closure (V := V) (s : Ω →+* Ω) A (fun a ha => ⟨(sA s a ha).2, fun b hb o => ?_⟩) (fun a ha => neg_one_mul a ▸ mul_mem (kA _ (neg_mem (one_mem _))) ha) m]
    · rfl
    obtain rfl | a0 := eq_or_ne a 0
    · exact .inl (by simpa using o.symm)
    obtain ⟨n, n0, c, d, e, u⟩ := mul_mem hb (iA a ha)
    have v : V.valuation (c * ∏ i, t i ^ e i) = 1 := by rw [← u, map_pow, map_mul, map_inv₀, ← o, mul_inv_cancel₀ (by simpa), one_pow]
    rw [map_mul, valuation_eq_one_of_mem_constants kV d (by rintro rfl; simp at v), one_mul] at v
    have q : 1 - b * a⁻¹ ∈ k := sub_mem (one_mem _) (rc _ n n0 (by simpa [u, id.2 e v] using d))
    rw [show a - b = (1 - b * a⁻¹) * a by field_simp]
    exact (eq_or_ne (1 - b * a⁻¹) 0).imp (by simp +contextual) fun z => ⟨mul_mem (kA _ q) ha, by rw [map_mul, valuation_eq_one_of_mem_constants kV q z, one_mul]⟩
  replace b : ∀ x ∈ A, τ x = s x := fun x m => b x (Subfield.subset_closure m)
  refine ⟨τ, a, fun c m => (b c (kA c m)).trans (s.commutes ⟨c, kK c m⟩), (b _ (tA i _ 1 one_pos (pow_one _))).trans (s.commutes ⟨_, tK i⟩), fun h o n x u => ?_, r, hr, b r (tA i r l hl.out.pos hr) ▸ mv⟩
  exact (b x (tA h x _ (pow_pos hl.out.pos n) u)).trans ((mem_Ge_iff_fixes_algebraic _ _).1 sg x (.of_pow (pow_pos hl.out.pos n) (u ▸ isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨h, o, rfl⟩⟩ : adjoin k (t '' {i}ᶜ)))))
omit kV in
theorem cy_of_fixes_constants {g : Ω → Ω} (f : ∀ c ∈ k, g c = c) : FixesPowerRootsOfUnity l g := fun n z e => f z (rc z _ (pow_pos hl.out.pos n) (e ▸ one_mem _))
theorem hy_of_valuation_eq_one (rs : ∀ x ∈ V, ∃ c ∈ k, V.valuation (x - c) < 1) (g : Ω ≃+* Ω) (h : PreservesValuationSubring₂ V g) (f : ∀ c ∈ k, g c = c) (fo : HasFiniteOrbits g) {a : Ω} (v : V.valuation a = 1) : IterateFixesPowerRoots l g a := by
  obtain ⟨m, m0, e⟩ := fo a
  refine ⟨m, m0, fun n b u => ?_⟩
  have w : V.valuation b = 1 := (pow_eq_one_iff_left (pow_pos hl.out.pos n).ne').1 (by rwa [← map_pow, u])
  obtain ⟨ζ, z, o⟩ := exists_rootOfUnity_iterate_eq_pow_mul (cy_of_fixes_constants rc f) (k := m) (n := n) (b := b) (by rintro rfl; simp at w) (u ▸ e)
  have o := o 1
  rw [mul_one, pow_one] at o
  have c : ⇑(g ^ m : RingAut Ω) = g^[m] := hom_coe_pow (fun g : RingAut Ω => ⇑g) rfl (fun _ _ => rfl) g m
  have := ie_of_ke_of_fixes_constants rs (g ^ m : RingAut Ω) (c ▸ ke_iterate h m) (fun x y => c ▸ iterate_fixed (f x y) m) b ((V.valuation_le_one_iff _).1 w.le)
  rw [c, o, ← sub_one_mul, map_mul, w, mul_one] at this
  rw [o, sub_eq_zero.1 (by_contra fun q => this.ne (valuation_eq_one_of_mem_constants kV (sub_mem (rc ζ _ (pow_pos hl.out.pos n) (z ▸ one_mem _)) (one_mem _)) q)), one_mul]
end
theorem fo_of_isAlgebraic {F Ω : Type} [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (g : Ω ≃ₐ[F] Ω) : HasFiniteOrbits g := fun a => by
  have : IsAlgClosure F Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨V, h⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Ω ≃ₐ[F] Ω) (stabilizer_isOpen_of_isIntegral (K := F) a) (one_mem _)
  have : V.toSubgroup.FiniteIndex := V.toOpenSubgroup.finiteIndex_of_finite_quotient
  exact ⟨_, this.1.bot_lt, AlgEquiv.coe_pow g _ ▸ h (V.toSubgroup.pow_index_mem g)⟩
theorem proLInertiaElementsExist_of_residue (ab : ValuationIndependenceStatement) (rs : ResidueFieldValueGroupDimension) (xt : ValuationPreservingExtension) (hy : RootFixingSubgroupProperties) : ProLInertiaElementsExist := by
  classical
  intro X U V j t vv l hl
  have := Fact.mk hl
  have : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap X.L X.Ω).injective
  have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
  obtain ⟨r1, r2, -⟩ := rs X U V j t vv
  obtain ⟨k, _, hk⟩ : ∃ k : Subfield X.Ω, IsAlgClosed k ∧ ∀ x, X.IsAlgebraicOverAdjoin U x ↔ x ∈ k :=
    ⟨(algebraicClosure (adjoin X.L (U : Set X.Ω)) X.Ω).toSubfield, (algebraicClosure.isAlgClosure _ X.Ω).isAlgClosed, fun x => mem_algebraicClosure_iff.symm⟩
  have kV : ∀ c ∈ k, c ∈ V := fun c m => vv.1 c ((hk c).2 m)
  have rc : ∀ a, ∀ n > 0, a ^ n ∈ k → a ∈ k := fun a n o m => (hk a).1 (.of_pow o ((hk _).2 m))
  have mk : ∀ x ∈ adjoin X.L (U : Set X.Ω), x ∈ k := fun x m => (hk x).1 (isAlgebraic_algebraMap (⟨x, m⟩ : adjoin X.L (U : Set X.Ω)))
  simp only [hk] at r1
  have al : ∀ S : Subfield X.Ω, k ≤ S → (∀ i, t i ∈ S) → Algebra.IsAlgebraic S X.Ω := fun S a b => ⟨fun x => isAlgebraic_of_range_algebraMap_le (fun r => ⟨⟨r, (Subfield.closure_le (t := S)).2 (by
    rintro _ (⟨c, rfl⟩ | m | ⟨i, rfl⟩)
    exacts [a (mk _ (_root_.algebraMap_mem _ c)), a (mk _ (subset_adjoin _ _ m)), b i]) r.2⟩, rfl⟩) (vv.2.2.1 x)⟩
  have A : ∀ i, ∃ y : X.G, (PreservesValuationSubring₂ V y ∧ ∀ c ∈ k, y c = c) ∧ IsProLElement₂ l y ∧ ¬ IterateFixesPowerRoots l y (t i) ∧ ∀ h ≠ i, ∀ n b, b ^ l ^ n = t h → y b = b := fun i => by
    obtain ⟨τ, a, b, c, d, r, e, f⟩ := exists_ringEquiv_moving_single_root (l := l) kV rc ab xt vv.2.1 al i
    have := al (RingHom.eqLocusField (τ : X.Ω →+* X.Ω) (.id _)) b fun h => (eq_or_ne h i).elim (· ▸ c) fun o => d h o 0 _ (by simp)
    let σ : X.Ω ≃ₐ[RingHom.eqLocusField (τ : X.Ω →+* X.Ω) (.id _)] X.Ω := .ofRingEquiv (f := τ) fun x => x.2
    have fo : HasFiniteOrbits τ := fo_of_isAlgebraic σ
    obtain ⟨S, hS⟩ := X.fg
    choose m m0 hm using id fo
    let z : X.G := .ofRingEquiv (f := (σ ^ ∏ x ∈ S, m x).toRingEquiv) fun x => (Subfield.closure_le (t := RingHom.eqLocusField ((σ ^ ∏ x ∈ S, m x :) : X.Ω →+* X.Ω) (.id _))).2 (by
      rintro x (⟨c, rfl⟩ | o)
      · exact (σ ^ _).commutes ⟨_, b _ (mk _ (_root_.algebraMap_mem _ c))⟩
      · exact (congrFun (AlgEquiv.coe_pow σ _) x).trans (IsPeriodicPt.trans_dvd (hm x) (Finset.dvd_prod_of_mem m o))) (hS.ge x.2)
    have hz : ∀ n, ⇑(z ^ n) = τ^[(∏ x ∈ S, m x) * n] := fun n => by rw [AlgEquiv.coe_pow, iterate_mul]; exact congrArg (·^[n]) (AlgEquiv.coe_pow σ _)
    have M0 : 0 < ∏ x ∈ S, m x := Finset.prod_pos fun x _ => m0 x
    generalize ∏ x ∈ S, m x = M at hz M0
    obtain ⟨y, p, q⟩ := exists_isProLElement_mem_closed hl z
    replace q : ∀ x, ∃ n, ¬ l ∣ n ∧ τ^[M * n] x = y x := fun x => q _ (HigherDimensionalSources.isClopen_apply_mem x {w | ∃ n, ¬ l ∣ n ∧ τ^[M * n] x = w}).1 fun n o => ⟨n, o, by rw [hz]⟩
    have fx : ∀ x, τ x = x → y x = x := fun x o => (q x).elim fun n u => u.2.symm.trans (iterate_fixed o _)
    refine ⟨y, ⟨fun x => (q x).elim fun n u => u.2 ▸ ke_iterate a _ x, fun c o => fx c (b c o)⟩, p, fun o => f ?_, fun h o n x u => fx x (d h o n x u)⟩
    refine (hy l _ τ V fo (cy_of_fixes_constants rc b) _).2.2.1 c ⟨M, M0, fun n x u => ?_⟩ 1 r (by simpa)
    obtain ⟨s, v, w⟩ := q x
    have x0 : x ≠ 0 := fun g => vv.2.1.1 i (by rw [← u, g, zero_pow (pow_pos hl.pos n).ne'])
    obtain ⟨ζ, z1, z2⟩ := exists_rootOfUnity_iterate_eq_pow_mul (cy_of_fixes_constants rc b) (k := M) (n := n) x0 (u ▸ iterate_fixed c M)
    rw [z2, show y x = x from (hy l _ y.toRingEquiv V (fo_of_isAlgebraic y) (cy_of_fixes_constants rc fun c o => fx c (b c o)) _).2.2.1 (fx _ c) o n x u, mul_eq_right₀ x0] at w
    have := pow_gcd_eq_one.2 ⟨z1, w⟩
    rw [((hl.coprime_iff_not_dvd.2 v).pow_left n).gcd_eq_one, pow_one] at this
    simpa [this] using z2 1
  choose y a b c d using A
  have un : ∀ i x, V.valuation x = 1 → IterateFixesPowerRoots l (y i) x := fun i x => hy_of_valuation_eq_one kV rc r1 (y i).toRingEquiv (a i).1 (a i).2 (fo_of_isAlgebraic _)
  refine ⟨y, fun i => ⟨ie_of_ke_of_fixes_constants r1 (y i).toRingEquiv (a i).1 (a i).2, b i, c i, d i⟩, fun x x0 => ⟨fun h => ?_, fun o i => un i x o⟩⟩
  obtain ⟨n, n0, e, u⟩ := r2 x x0
  have p0 : ∀ s : Finset (Fin j), ∏ i ∈ s, t i ^ e i ≠ 0 := fun s => Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (vv.2.1.1 i)
  obtain rfl : e = 0 := funext fun i => by_contra fun o => c i (by
    have H := hy l _ (y i).toRingEquiv V (fo_of_isAlgebraic _) (cy_of_fixes_constants rc (a i).2)
    have dv : ∀ f g, IterateFixesPowerRoots l (y i) f → IterateFixesPowerRoots l (y i) g → IterateFixesPowerRoots l (y i) (f / g) := fun f => (H f).1
    have pw : ∀ f, ∀ m > 0, IterateFixesPowerRoots l (y i) (f ^ m) ↔ IterateFixesPowerRoots l (y i) f := fun f m o => ((H f).2.1 m o).1
    have o1 := un i 1 (map_one _)
    have iv : ∀ f, IterateFixesPowerRoots l (y i) f⁻¹ ↔ IterateFixesPowerRoots l (y i) f := fun f => ⟨fun o => by simpa using dv _ _ o1 o, fun o => by simpa using dv _ _ o1 o⟩
    have zp : ∀ f (m : ℤ), m ≠ 0 → (IterateFixesPowerRoots l (y i) (f ^ m) ↔ IterateFixesPowerRoots l (y i) f) := fun f m o => by
      obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
      · rw [zpow_natCast, pw f m (by omega)]
      · rw [zpow_neg, iv, zpow_natCast, pw f m (by omega)]
    have q := dv _ _ (dv _ _ ((pw x n n0).2 (h i)) (un i (x ^ n / ∏ i, t i ^ e i) (by rw [map_div₀, u, div_self ((map_ne_zero _).2 (p0 _))])))
      (Finset.prod_induction (s := Finset.univ.erase i) (fun i => t i ^ e i) _ (fun f g v w => by simpa using dv _ _ v ((iv g).2 w)) o1 fun s w =>
        (eq_or_ne (e s) 0).elim (fun z => by simpa [z] using o1) fun z => (zp _ _ z).2 ⟨1, one_pos, d i s (Finset.ne_of_mem_erase w)⟩)
    rwa [div_div_cancel₀ (pow_ne_zero _ x0), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_div_cancel_right₀ _ (p0 _), zp _ _ o] at q)
  exact (pow_eq_one_iff_left n0.ne').1 (by simpa using u)
end ProPGrothendieck.Birational₂
