import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Basis
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Finiteness.Line.Koszul
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Value.Line
noncomputable section
namespace ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
open CategoryTheory Sh Function
open GeneralisedEigenspace₂ (hm)
open scoped Matrix
variable {k O I ι : Type} {κ : Type*} [Field k] [CommRing O] {A B : Set (κ × k)} {X : ArtinAllFields.OperatorCalculus.Cx k} {d : ℤ} {r : ℕ}

theorem of_proj {H : ℤ → Type} [∀ j, AddCommGroup (H j)] [∀ j, Module k (H j)] {𝓔 : Type} [Ring 𝓔] [Algebra k 𝓔] (ρ : ∀ j, 𝓔 →ₐ[k] Module.End k (H j)) (op : κ → 𝓔)
    (T : ι → κ) (t : ι → k) (c : ∀ a b, Commute (op (T a)) (op (T b))) {e} (m : e ∈ Algebra.adjoin k (.range fun a => op (T a))) {U : Submodule k (H d)}
    (fix : ∀ v ∈ U, ρ d e v = v) (im : ∀ x, ρ d e x ∈ U) (ne : U ≠ ⊥) (zero : ∀ x, ρ (d + 1) e x = 0) (sc : ∀ a, ∀ v ∈ U, ρ d (op (T a)) v = t a • v)
    (h : ∀ b ∈ B, (∀ a, Commute (ρ d (op b.1)) (ρ d (op (T a)))) ∧ ∀ v ∈ U, ρ d (op b.1) v = b.2 • v) :
    let J (j) := rels (.range fun a => (T a, t a)) fun a => ρ j (op a)
    J (d + 1) = ⊤ ∧ J d ≠ ⊤ ∧ rels B (fun a => ρ d (op a)) ≤ J d := by
  intro J
  obtain ⟨v, hv, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨s, a, q⟩ : ∃ s : k, ρ d e v = s • v ∧ ∀ j x, ρ j e x - s • x ∈ J j := by
    clear fix im zero
    induction m using Algebra.adjoin_induction with
    | mem _ m => obtain ⟨a, rfl⟩ := m; exact ⟨t a, sc a v hv, fun j => rels_le.1 (le_refl (J j)) _ ⟨a, rfl⟩⟩
    | algebraMap s => exact ⟨s, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨s, a⟩ := a; obtain ⟨u, b⟩ := b
      exact ⟨s + u, by simp [a.1, b.1, add_smul], fun j x => by simpa [add_smul, add_sub_add_comm] using add_mem (a.2 j x) (b.2 j x)⟩
    | mul _ y _ _ a b =>
      obtain ⟨s, a⟩ := a; obtain ⟨u, b⟩ := b
      exact ⟨s * u, by simp [a.1, b.1, smul_smul, mul_comm u], fun j x => by simpa [smul_sub, mul_smul] using add_mem (a.2 j (ρ j y x)) ((J j).smul_mem s (b.2 j x))⟩
  obtain rfl : s = 1 := smul_left_injective k ne (by simp [← a, fix v hv])
  simp only [one_smul] at q
  refine ⟨top_unique fun x _ => by simpa [zero] using q _ x, fun top => ne ?_, rels_le.2 fun b m x => ?_⟩
  · suffices J d ≤ (ρ d e).ker from (fix v hv).symm.trans (this (top.ge trivial))
    refine rels_le.2 (Set.forall_mem_range.2 fun a x => ?_)
    rw [LinearMap.sub_mem_ker_iff, map_smul, ← sc a _ (im x)]
    exact LinearMap.congr_fun ((Algebra.commute_of_mem_adjoin_of_forall_mem_commute m (Set.forall_mem_range.2 (c a))).map (ρ d)).symm x
  have : J d ≤ (J d).comap (ρ d (op b.1)) := rels_map (Set.forall_mem_range.2 fun a => LinearMap.congr_fun ((h b m).1 a))
  have := (J d).sub_mem ((J d).smul_mem b.2 (q d x)) (this (q d x))
  rwa [map_sub, (h b m).2 _ (im x), smul_sub, sub_sub_sub_cancel_left] at this

theorem last_of (op : κ → End X) (_ : ∀ j, FiniteDimensional k (X.homology j)) (bd : ∃ b, ∀ i > b, Subsingleton (X.X i)) (T : ι → κ) (t : ι → k)
    (c : ∀ a b, Commute (op (T a)) (op (T b))) (one : Module.finrank k (genEig X (fun a => op (T a)) t d) = 1)
    (zero : Module.finrank k (genEig X (fun a => op (T a)) t (d + 1)) = 0)
    (h : ∀ b ∈ B, (∀ a, Commute (hm d (op b.1)) (hm d (op (T a)))) ∧ ∀ v ∈ genEig X (fun a => op (T a)) t d, hm d (op b.1) v = b.2 • v) :
    Last (.range fun a => (T a, t a)) B op d := by
  obtain ⟨e, m, fix, im⟩ := GeneralisedEigenspace₂.exists_proj bd c t d
  obtain ⟨a, b, c⟩ := of_proj (H := fun j => X.homology j) (fun j => hm j) op T t c m fix (im d le_rfl) (Submodule.one_le_finrank_iff.1 one.ge)
    (fun x => (Submodule.finrank_eq_zero.1 zero).le (im _ (by omega) x)) (GeneralisedEigenspace₂.actsBy_line c one) h
  exact ⟨a, b, c⟩

variable (A B) in
structure Row (M : κ → Matrix (Fin r) (Fin r) k) : Prop where
  ex : ∃ ℓ ≠ 0, ∀ a ∈ A, ℓ ᵥ* M a.1 = a.2 • ℓ
  all : ∀ ℓ, (∀ a ∈ A, ℓ ᵥ* M a.1 = a.2 • ℓ) → ∀ a ∈ B, ℓ ᵥ* M a.1 = a.2 • ℓ

theorem Bas.exists_equiv {w} (β : Bas r X d w) (ne : w ≠ 0) : ∃ ε : X.homology d ≃ₗ[k] Fin r → k, ∀ (T : X ⟶ X) v, ε ((HomologicalComplex.homologyMap T d).hom v) = β.mat T *ᵥ ε v := by
  obtain ⟨i, π, a, b, c⟩ := GeneralisedEigenspace₂.exists_class X d
  have e (z) (h : (X.d d (d + 1)).hom z = 0) (n) : β.ℓ n (i (π z)) = β.ℓ n z := by
    obtain ⟨y, e⟩ := (c (i (π z) - z) (by simp [a, h])).1 (by simp [a])
    rw [← sub_eq_zero, ← map_sub, ← e, β.cocyc]
  refine ⟨.ofLinear (.pi β.ℓ ∘ₗ i) (π ∘ₗ Fintype.linearCombination k β.v) ?_ (LinearMap.ext fun v => .symm ?_), fun T v => funext fun n => ?_⟩
  · ext; simp [e _ (β.cyc _), β.dual, Pi.single_apply]
  · simpa [a, b, ne, sub_eq_zero, Fintype.linearCombination_apply] using congrArg π (β.eq (i v)).symm
  have := mul_left_cancel₀ ne (β.on_cycle T (a v).1 n)
  rwa [← e _ (by rw [d_map, (a v).1, map_zero]), (c _ (a v).1).2, (a v).2] at this

theorem Last.row {op : κ → (X ⟶ X)} (h : Last A B op d) {w} (β : Bas r X d w) (ne : w ≠ 0) : Row A B fun T => β.mat (op T) := by
  obtain ⟨ε, e⟩ := β.exists_equiv ne
  obtain ⟨δ, hδ⟩ : ∃ δ : _ ≃ₗ[k] X.homology d →ₗ[k] k, ∀ ℓ v, δ ℓ v = ℓ ⬝ᵥ ε v := ⟨dotProductEquiv k _ ≪≫ₗ ε.dualMap, fun _ _ => rfl⟩
  have key (A ℓ) : homologyRelations A op d ≤ (δ ℓ).ker ↔ ∀ a ∈ A, ℓ ᵥ* β.mat (op a.1) = a.2 • ℓ := rels_le.trans (forall₂_congr fun a _ => by
    rw [← δ.injective.eq_iff, LinearMap.ext_iff]; simp [hδ, e, sub_eq_zero, Matrix.dotProduct_mulVec])
  obtain ⟨ℓ, a, b⟩ := δ.surjective.exists.1 (Submodule.exists_le_ker_of_lt_top _ h.ne.lt_top)
  exact ⟨⟨ℓ, by simpa using a, (key ..).1 b⟩, fun ℓ a => (key ..).1 (h.le.trans ((key ..).2 a))⟩

theorem Bas.exists_vec {Y : ArtinAllFields.OperatorCalculus.Cx O} {w} (β : Bas r Y d w) {ℓ v} (h : ℓ ⬝ᵥ v = 1) : ∃ y : RankInduction₂.Vec Y d, ∀ T, y.val T = ℓ ᵥ* β.mat T ⬝ᵥ v := by
  have e (T : Y ⟶ Y) : (∑ i, ℓ i • β.ℓ i) ((T.f d).hom (∑ i, v i • β.v i)) = ℓ ᵥ* β.mat T ⬝ᵥ v := by
    rw [dotProduct_comm]; simp [dotProduct, Matrix.vecMul, mat_apply]
  exact ⟨⟨∑ i, v i • β.v i, ∑ i, ℓ i • β.ℓ i, by simp [β.cyc], by ext; simp [β.cocyc], (e (𝟙 _)).trans (by simpa [mat_id])⟩, e⟩

variable (x : (I → O) →+* k)

def lm (Z : I → Matrix (Fin r) (Fin r) O) : Matrix (Fin r) (Fin r) k := .of fun a b => x (Z · a b)

theorem lim_dot (ℓ : Fin r → O) (z : I → Fin r → O) : (x fun n => ℓ ⬝ᵥ z n) = (fun i => x fun _ => ℓ i) ⬝ᵥ fun i => x (z · i) := by
  simp only [dotProduct, ← map_mul, ← map_sum]; congr 1; ext; simp

theorem Row.descend [IsDomain O] [IsPrincipalIdealRing O] {M : κ → Matrix (Fin r) (Fin r) k} (h : Row A B M) (inj : ∀ c, (x fun _ => c) = 0 → c = 0)
    (H : ι → Matrix (Fin r) (Fin r) O) (t : ι → O) (hA : ∀ a ∈ A, ∃ f : I → ι, M a.1 = lm x fun n => H (f n))
    (hH : ∀ b, ∃ a ∈ A, M a.1 = lm x (fun _ => H b) ∧ a.2 = x fun _ => t b) :
    ∃ ℓ v, ℓ ⬝ᵥ v = 1 ∧ (∀ b, ℓ ᵥ* H b = t b • ℓ) ∧ ∀ a ∈ B, ∀ Z, M a.1 = lm x Z → a.2 = x fun n => ℓ ᵥ* Z n ⬝ᵥ v := by
  obtain ⟨μ, ne, eig⟩ := h.ex
  obtain ⟨j, ne : μ j ≠ 0⟩ := ne_iff.1 ne
  obtain ⟨c, hc⟩ : ∃ c : O →+* k, ∀ a, (x fun _ => a) = c a := ⟨x.comp (Pi.constRingHom I O), fun _ => rfl⟩
  let := c.toAlgebra
  obtain ⟨f, hf⟩ : ∃ f : (Fin r → O) →ₗ[O] k, ∀ z, f z = μ ⬝ᵥ fun i => c (z i) := ⟨Fintype.linearCombination O μ, fun z => dotProduct_comm (fun i => c (z i)) μ⟩
  let col (b j) : Fin r → O := (H b · j) - Pi.single j (t b)
  have hcol (s : I → ι) (j) : μ ⬝ᵥ (fun i => x fun n => col (s n) j i) = (μ ᵥ* lm x fun n => H (s n)) j - μ j * x fun n => t (s n) := by
    rw [← dotProduct_single μ, Matrix.vecMul, ← dotProduct_sub]
    refine congrArg _ (funext fun i => (x.map_sub _ _).trans (congrArg _ ?_))
    by_cases e : i = j <;> simp [e, hc]
  have mem (b j) : col b j ∈ f.ker := by
    obtain ⟨a, m, p, q⟩ := hH b
    have := hcol (fun _ => b) j
    rw [← p, ← q, eig a m] at this; simpa [hc, hf, mul_comm] using this
  have closed (z : I → Fin r → O) (m : ∀ n, z n ∈ f.ker) : μ ⬝ᵥ (fun i => x (z · i)) = 0 := by
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian f.ker)
    choose a ha using fun n => (Submodule.mem_span_range_iff_exists_fun O).1 (e.ge (m n))
    have : (fun i => x (z · i)) = ∑ l, x (a · l) • fun i => c (g l i) := funext fun i => by simpa [← ha, hc, dotProduct, mul_comm] using lim_dot x (g · i) a
    simp [this, dotProduct_sum, ← hf, show ∀ l, f (g l) = 0 from fun l => e.le (Submodule.subset_span ⟨l, rfl⟩)]
  obtain ⟨_ | n, q, s, w, w0, qs, z, sat⟩ := exists_sat f.ker
  · have : c w * _ = 0 := (f.map_smul w _).symm.trans (sat (Pi.single j 1))
    rw [Subsingleton.elim (q _) 0, s.map_zero] at this
    exact (w0 (inj w (by simpa [hc, hf, dotProduct, Pi.single_apply, ne] using this))).elim
  obtain ⟨ℓ, e⟩ : ∃ ℓ, ∀ z, ℓ ⬝ᵥ z = q z 0 := ((dotProductEquiv O _).surjective (.proj 0 ∘ₗ q)).imp fun _ => LinearMap.congr_fun
  have one : ℓ ⬝ᵥ s 1 = 1 := by rw [e, qs]; rfl
  have row (b) : ℓ ᵥ* H b = t b • ℓ := funext fun j => by
    have := (e _).trans (congrFun (z _ (mem b j)) 0)
    simpa [col, sub_eq_zero, mul_comm, Matrix.vecMul] using this
  have up (Z) : (fun i => c (ℓ i)) ᵥ* lm x Z = fun j => x fun n => (ℓ ᵥ* Z n) j := funext fun j => by simp only [← hc]; exact (lim_dot x ℓ (Z · · j)).symm
  refine ⟨ℓ, _, one, row, fun a m Z hZ => ?_⟩
  simp only [← dotProduct_comm (s 1), lim_dot, hc]
  rw [← up, ← hZ, h.all _ (fun a m => ?_) a m, dotProduct_smul, dotProduct_comm]
  · erw [← c.map_dotProduct ℓ (s 1)]; simp [one]
  obtain ⟨s, e⟩ := hA a m
  have := closed _ fun n => mem (s n) j
  rw [hcol, ← e, eig a m, sub_eq_zero, mul_comm] at this
  rw [e, up, mul_right_cancel₀ ne this]
  simp only [row, ← hc]; exact funext fun i => x.map_mul _ _

end ArtinAllFields.EF.MC.TupleFiniteness.FinitenessOnLine
