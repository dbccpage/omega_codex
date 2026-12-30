import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Cutoff.IntegralBlock
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.LocalEmbedding

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.CutoffFinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

theorem on_inv {T : Finset (Pl k)} {x : G k n} (hx : IsTrivialOffPlaces T x) : IsTrivialOffPlaces T x⁻¹ :=
  ⟨by rw [map_inv, hx.1, inv_one], fun v hv => by rw [map_inv, hx.2 v hv, inv_one]⟩

theorem supp (hblk : St_blk) (hM : MatApi (Ad k) (m + 1)) (hMm : MatApi (Ad k) m) (C : AdelicGLComponentProperties k (m + 1)) (C' : AdelicGLComponentProperties k m) {u u' : Pl k} {M₀ : (Ad k)ˣ} (hM₀ : IsIntegralAdele₂ M₀.val)
    {g' : G k m} (hg : IsTrivialOffPlaces {u, u'} g') {b η : G k (m + 1)} (hη : Near (↑({u, u'} : Finset (Pl k))) 0 M₀ η) (hb : IsUnipotentFromRow 0 b) (e : uh g' = b * η) :
    ∃ b₁ η₁ : G k m, Uni b₁ ∧ IsTrivialOffPlaces {u, u'} b₁ ∧ IsTrivialOffPlaces {u, u'} η₁ ∧ η₁ ∈ (BoundedEntriesSet₂ 1 : Set (G k m)) ∧ g' = b₁ * η₁ := by
  have ub : Uni b := (hM.z0 b).1.2 hb
  have onη : IsTrivialOffPlaces {u, u'} η := ⟨archComponent_eq_one_of_near₃ hη, hη.2.1⟩
  have quh : IsUnipotentFromRow m (uh g') := ((hM.up m m.le_succ g').2.1 m le_rfl).2 (hMm.z0 g').2.2.2.2.1
  have qη : IsUnipotentFromRow m η := by
    rw [show η = b⁻¹ * uh g' by rw [e]; group]
    exact (hM.qs m).2.1 _ _ ((hM.qs m).2.2 _ fun a c _ h => ub a c h) quh
  have onb : IsTrivialOffPlaces {u, u'} b := by
    rw [show b = uh g' * η⁻¹ by rw [e]; group]
    exact on_mul (supportedOn_adelicBlockEmbed hM hg) (on_inv onη)
  obtain ⟨β, b₁, ub₁, rfl⟩ := dec_uni hM ub
  obtain ⟨x, η₁, rfl⟩ := dec hM qη
  refine ⟨b₁, η₁, ub₁, (on_dec hM onb).2, (on_dec hM onη).2, mem_Om_of_near_col_mul hblk hM C C' hM₀ hη, ?_⟩
  refine (col_mul_up_inj (x := 0) (x' := β + b₁.val *ᵥ x) ?_).2
  rw [col_zero₂, one_mul, map_mul, (hM.col m β (b₁.val *ᵥ x)).2.1]
  show uh g' = _
  rw [e, mul_assoc, mul_assoc, ← mul_assoc (uh b₁), (hM.cj m m.le_succ b₁ x).1]
  simp only [mul_assoc]

def Q (u u' : Pl k) (x : G k m) : G k m := x * finitePlaceEmbedding u (gv u x)⁻¹ * finitePlaceEmbedding u' (gv u' x)⁻¹

theorem Q_cont (B : St_base) (u u' : Pl k) : Continuous (Q (m := m) u u') :=
  (continuous_id.mul ((GeneralLinearForms.Proofs₂.LocalWhittakerTest.jFin_cont B u).comp ((B.cmp k m).cont.2.2 u).inv)).mul ((GeneralLinearForms.Proofs₂.LocalWhittakerTest.jFin_cont B u').comp ((B.cmp k m).cont.2.2 u').inv)

theorem Q_inf (C : AdelicGLComponentProperties k m) (u u' : Pl k) (x : G k m) : glInfiniteComponent (Q u u' x) = glInfiniteComponent x := by
  unfold Q; rw [map_mul, map_mul, (C.jF u _).1, (C.jF u' _).1, mul_one, mul_one]
theorem Q_v (C : AdelicGLComponentProperties k m) {u u' v : Pl k} (h : v ≠ u) (h' : v ≠ u') (x : G k m) : gv v (Q u u' x) = gv v x := by
  unfold Q; rw [map_mul, map_mul, (C.jF u _).2.2 v h, (C.jF u' _).2.2 v h', mul_one, mul_one]
theorem Q_u (C : AdelicGLComponentProperties k m) {u u' : Pl k} (h : u ≠ u') (x : G k m) : gv u (Q u u' x) = 1 := by
  unfold Q; rw [map_mul, map_mul, (C.jF u _).2.1, (C.jF u' _).2.2 u h, mul_one, mul_inv_cancel]
theorem Q_u' (C : AdelicGLComponentProperties k m) {u u' : Pl k} (h : u ≠ u') (x : G k m) : gv u' (Q u u' x) = 1 := by
  unfold Q; rw [map_mul, map_mul, (C.jF u' _).2.1, (C.jF u _).2.2 u' h.symm, mul_one, mul_inv_cancel]

theorem Q_uni (B : AdeleComponentProperties k) (C : AdelicGLComponentProperties k m) {u u' : Pl k} (h : u ≠ u') {y : G k m} (hy : Uni y) : Uni (Q u u' y) := by
  refine uni_of B (by rw [Q_inf C]; exact unipotent_archComponent₂ hy) fun v => ?_
  by_cases e : v = u
  · subst e; rw [Q_u C h]; exact fun a b _ => by simp [Matrix.one_apply]
  by_cases e' : v = u'
  · subst e'; rw [Q_u' C h]; exact fun a b _ => by simp [Matrix.one_apply]
  rw [Q_v C e e']; exact unipotent_localComponent hy v

theorem cpt (B : St_base) {S : Finset (Pl k)} {u u' : Pl k} (hu : u ∉ S) (hu' : u' ∉ S) (hne : u ≠ u') {C₁ : Set (G k m)} {g y₁ x₁ b₁ η₁ : G k m} (hy : Uni y₁) (hx : x₁ ∈ C₁)
    (hS : ∀ v ∈ S, gv v g = gv v (y₁ * x₁)) (ub : Uni b₁) (ob : IsTrivialOffPlaces {u, u'} b₁) (oη : IsTrivialOffPlaces {u, u'} η₁) (hη : η₁ ∈ (BoundedEntriesSet₂ 1 : Set (G k m)))
    (e1 : gv u g = gv u (b₁ * η₁)) (e2 : gv u' g = gv u' (b₁ * η₁)) :
    ∃ y, ∃ x ∈ (Q u u' '' C₁) * (BoundedEntriesSet₂ 1 : Set (G k m)), Uni y ∧ ∀ v ∈ insert u (insert u' S), gv v g = gv v (y * x) := by
  have C := B.cmp k m
  have hM := B.mat (Ad k) m
  refine ⟨Q u u' y₁ * b₁, Q u u' x₁ * η₁, Set.mul_mem_mul (Set.mem_image_of_mem _ hx) hη, ?_, fun v hv => ?_⟩
  · exact (hM.z0 _).1.2 ((hM.qs 0).2.1 _ _ ((hM.z0 _).1.1 (Q_uni (B.bas k) C hne hy)) ((hM.z0 _).1.1 ub))
  simp only [Finset.mem_insert] at hv
  rcases hv with rfl | rfl | hv
  · rw [e1]; simp only [map_mul, Q_u C hne, one_mul, mul_one]
  · rw [e2]; simp only [map_mul, Q_u' C hne, one_mul, mul_one]
  · have h1 : v ≠ u := fun e => hu (e ▸ hv)
    have h2 : v ≠ u' := fun e => hu' (e ▸ hv)
    have hv' : v ∉ ((({u, u'} : Finset (Pl k)) : Finset (Pl k)) : Set (Pl k)) := by simp [h1, h2]
    rw [hS v hv]; simp only [map_mul, Q_v C h1 h2, ob.2 v hv', oη.2 v hv', one_mul, mul_one]

end GeneralLinearForms.Proofs₂.CutoffFinitePlaces
