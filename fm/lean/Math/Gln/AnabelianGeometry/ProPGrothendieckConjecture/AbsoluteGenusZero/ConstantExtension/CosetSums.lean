import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CompleteCurveSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Filter Topology
section
variable {k k' K F : Type} [Field k] [Field k'] [Field K] [Field F] [Algebra k K] [Algebra k' F]

theorem eventually_eq_of_mem_adjoin {X : Type} (l : Filter X) (S T : X → RingAut F) (s : Set F) (h1 : ∀ z ∈ s, ∀ᶠ x in l, S x z = T x z)
    (h2 : ∀ c, ∀ᶠ x in l, S x (algebraMap k' F c) = T x (algebraMap k' F c)) (z : F) (hz : z ∈ adjoin k' s) : ∀ᶠ x in l, S x z = T x z := by
  induction hz using adjoin_induction with
  | mem y hy => exact h1 y hy
  | algebraMap c => exact h2 c
  | add y y' _ _ h h' => filter_upwards [h, h'] with x a b; rw [map_add, map_add, a, b]
  | inv y _ h => filter_upwards [h] with x a; rw [map_inv₀, map_inv₀, a]
  | mul y y' _ _ h h' => filter_upwards [h, h'] with x a b; rw [map_mul, map_mul, a, b]

theorem ringAut_eq_of_mem_adjoin (S T : RingAut F) (s : Set F) (h1 : ∀ z ∈ s, S z = T z) (h2 : ∀ c, S (algebraMap k' F c) = T (algebraMap k' F c)) (z : F)
    (hz : z ∈ adjoin k' s) : S z = T z :=
  (eventually_eq_of_mem_adjoin (pure ()) (fun _ => S) (fun _ => T) s h1 h2 z hz :)

theorem map_mem_adjoin_image₂ (J : K →+* F) (A : RingAut F) (a : RingAut K) (g : k' → k') (E E1 : IntermediateField k K) (a1 : ∀ z, A (J z) = J (a z))
    (a2 : ∀ c, A (algebraMap k' F c) = algebraMap k' F (g c)) (h : ∀ z ∈ E, a z ∈ E1) (z : F) (hz : z ∈ adjoin k' (J '' E)) : A z ∈ adjoin k' (J '' E1) := by
  induction hz using adjoin_induction with
  | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; rw [a1]; exact subset_adjoin _ _ ⟨_, h y hy, rfl⟩
  | algebraMap c => rw [a2]; exact IntermediateField.algebraMap_mem _ _
  | add y y' _ _ h h' => rw [map_add]; exact add_mem h h'
  | inv y _ h => rw [map_inv₀]; exact inv_mem h
  | mul y y' _ _ h h' => rw [map_mul]; exact mul_mem h h'

theorem map_mem_adjoin_image_iff (J : K →+* F) (A : RingAut F) (a : RingAut K) (g : RingAut k') (E E1 : IntermediateField k K) (a1 : ∀ z, A (J z) = J (a z))
    (a2 : ∀ c, A (algebraMap k' F c) = algebraMap k' F (g c)) (h : ∀ z, a z ∈ E1 ↔ z ∈ E) (z : F) : A z ∈ adjoin k' (J '' E1) ↔ z ∈ adjoin k' (J '' E) := by
  refine ⟨fun hz => ?_, map_mem_adjoin_image₂ J A a g E E1 a1 a2 (fun z => (h z).2) z⟩
  have := map_mem_adjoin_image₂ J A.symm a.symm g.symm E1 E (fun z => A.symm_apply_eq.2 (by rw [a1, a.apply_symm_apply]))
    (fun c => A.symm_apply_eq.2 (by rw [a2, g.apply_symm_apply])) (fun z hz => (h _).1 (by rwa [a.apply_symm_apply])) _ hz
  rwa [A.symm_apply_apply] at this

def geometricElementOfFixing [IsAlgClosed k'] (M : IntermediateField k' F) (A : RingAut F) (h : ∀ z ∈ M, A z = z) : Ge M :=
  ⟨AlgEquiv.ofRingEquiv (f := A) fun z => h z z.2, (_root_.mem_fixingSubgroup_iff _).2 fun y hy => by
    obtain ⟨c, rfl⟩ := exists_algebraMap_eq_of_isAlgClosed (k := k') hy
    exact h _ (M.algebraMap_mem c)⟩
end

theorem isOpen_stabilizer_of_eventually {G I X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (σ : G →* Equiv.Perm I) (A : G → I → X → X) (i : I) (z : X)
    (h : ∀ e e', A (e' * e) i z = A e' (σ e i) (A e i z)) (o : ∀ᶠ e in 𝓝 1, σ e i = i ∧ A e i z = z) : IsOpen {e | σ e i = i ∧ A e i z = z} := by
  refine isOpen_iff_mem_nhds.2 fun e ⟨e1, e2⟩ => ?_
  have t : Tendsto (fun x => x * e⁻¹) (𝓝 e) (𝓝 1) := by
    simpa using (continuous_mul_const e⁻¹).tendsto e
  filter_upwards [t.eventually o] with x ⟨x1, x2⟩
  have hx : x = x * e⁻¹ * e := by simp
  constructor
  · rw [hx, map_mul, Equiv.Perm.mul_apply, e1, x1]
  · rw [hx, h, e1, e2, x2]

variable {p : ℕ} [Fact p.Prime]
theorem span_padicComplexHoms_map_mul {G : Type} [Group G] [TopologicalSpace G] {S : Set G} (l : Submodule.span ℂ_[p] (PadicComplexHoms p S)) (x y : G) : l.1 (x * y) = l.1 x + l.1 y := by
  obtain ⟨l, hl⟩ := l
  induction hl using Submodule.span_induction with
  | mem l h => exact h.2.1 x y
  | zero => simp
  | add l l' _ _ h h' => simp only [Pi.add_apply] at *; rw [h, h']; ring
  | smul c l _ h => simp only [Pi.smul_apply] at *; rw [h, smul_add]

theorem exists_linearEquiv_span_of_bijOn {G G' : Type} (r : G' → G) (hr : Function.Surjective r) {S : Set (G → ℂ_[p])} {S' : Set (G' → ℂ_[p])} (h : Set.BijOn (· ∘ r) S S') :
    ∃ Φ : Submodule.span ℂ_[p] S ≃ₗ[ℂ_[p]] Submodule.span ℂ_[p] S', ∀ l x, (Φ l).1 x = l.1 (r x) :=
  ⟨(Submodule.equivMapOfInjective (LinearMap.funLeft ℂ_[p] ℂ_[p] r) (LinearMap.funLeft_injective_of_surjective _ _ _ hr) _).trans
    (LinearEquiv.ofEq _ _ (by rw [Submodule.map_span, ← h.image_eq]; rfl)), fun _ _ => rfl⟩

theorem finsum_quotient_comap_conjNormal {G G' A : Type} [Group G] [Group G'] [AddCommGroup A] (r : G' →* G) (hr : Function.Surjective r) (N : Subgroup G) [N.Normal]
    (m : N → A) (hm : ∀ x y, m (x * y) = m x + m y) (u : N) :
    ∑ᶠ t : G' ⧸ N.comap r, m (MulAut.conjNormal (r t.out) u) = ∑ᶠ t : G ⧸ N, m (MulAut.conjNormal t.out u) := by
  let q := QuotientGroup.map (N.comap r) N r le_rfl
  have hq : Function.Bijective q := ⟨(MonoidHom.ker_eq_bot_iff q).1 (by
      rw [QuotientGroup.ker_map, eq_bot_iff]; rintro _ ⟨x, hx, rfl⟩; exact (QuotientGroup.eq_one_iff x).2 hx),
    QuotientGroup.map_surjective_of_surjective _ _ _ (QuotientGroup.mk_surjective.comp hr) _⟩
  refine finsum_eq_of_bijective q hq fun t => ?_
  have e : q t = (r t.out : G ⧸ N) := by
    conv_lhs => rw [← t.out_eq']
    rfl
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N (r t.out)
  have h1 : m 1 = 0 := by simpa using hm 1 1
  rw [e, hn, map_mul, MulAut.mul_apply, show MulAut.conjNormal (n : G) u = n * u * n⁻¹ from Subtype.ext rfl, map_mul, map_mul, hm, hm,
    add_right_comm, ← hm, ← map_mul, mul_inv_cancel, map_one, h1, zero_add]
end ProPGrothendieck.AbsoluteGenusZero
