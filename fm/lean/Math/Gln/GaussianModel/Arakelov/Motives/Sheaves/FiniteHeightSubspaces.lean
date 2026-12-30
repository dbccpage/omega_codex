import Gln.GaussianModel.Arakelov.Lattices.RanksAndHeights
import Gln.GaussianModel.Arakelov.GradedModules.GaugeHomology

noncomputable section
namespace Arakelov.Motive
open GaussianVarieties GaussianFoundations.Laurent Arakelov.Lattice Matrix Function
open GaussianFoundations (Site)
open scoped ENNReal

instance instNominalSite : Nominal Site := ⟨fun s => ⟨{s}, Set.subset_univ _, Set.countable_singleton _, fun _ h => h s rfl⟩⟩

@[simp] theorem lies_site {S : Set Site} {s : Site} : Lies S s ↔ s ∈ S := by
  refine ⟨fun ⟨T, l, c, h⟩ => l (by_contra fun n => ?_), fun h => ⟨{s}, by simpa, Set.countable_singleton _, fun _ h => h s rfl⟩⟩
  classical
  obtain ⟨u, -, k⟩ := Site.exists_new Unit (c.insert s)
  have := h (.swap s (u ())) fun t m => Equiv.swap_apply_of_ne_of_ne (by grind) (by grind)
  exact k () (.inl (by simpa using this))

theorem lies_family {ι : Type*} {α : ι → Type*} [∀ i, MulAction Sym (α i)] [Countable ι] {x : ∀ i, α i} {S} : Lies S x ↔ ∀ i, Lies S (x i) := by
  refine ⟨fun h i => h.of fun _ e => congrFun e i, fun h => ?_⟩
  choose T l c h using h
  exact ⟨_, Set.iUnion_subset l, Set.countable_iUnion c, fun g k => funext fun i => h i g fun s m => k s (Set.mem_iUnion_of_mem i m)⟩

variable [Ground] {ι ι' κ κ' μ ν : Type} {γ : Type*} [MulAction Sym γ] {z : γ} {g : Sym}

abbrev Space (ι : Type) := Submodule Tame (ι → Tame)

variable {U U' : Space ι} {V : Space κ} {v : ι → Tame}

instance : MulAction Sym (Space ι) where
  smul g U := ⟨U.toAddSubmonoid.comap (DistribSMul.toAddMonoidHom _ g⁻¹), fun a u h => by
    have := U.smul_mem (g⁻¹ • a) (x := g⁻¹ • u) h
    rwa [show (g⁻¹ • a) • g⁻¹ • u = g⁻¹ • a • u from funext fun _ => (smul_mul' ..).symm] at this⟩
  one_smul U := Submodule.ext fun u => show (1 : Sym)⁻¹ • u ∈ U ↔ _ by simp
  mul_smul g h U := Submodule.ext fun u => show (g * h)⁻¹ • u ∈ U ↔ h⁻¹ • g⁻¹ • u ∈ U by simp [mul_smul]

theorem mem_smul : v ∈ g • U ↔ g⁻¹ • v ∈ U := .rfl
@[simp] theorem smul_mem_smul : g • v ∈ g • U ↔ v ∈ U := by simp [mem_smul]

theorem smul_space (h : ∀ v, g • v ∈ U' ↔ v ∈ U) : g • U = U' := Submodule.ext fun v => by simp [mem_smul, ← h]

@[simp] theorem smul_inf : g • (U ⊓ U') = g • U ⊓ g • U' := rfl
@[simp] theorem smul_top : g • (⊤ : Space ι) = ⊤ := rfl

def slices (f : κ → ι → μ) (U : Space ι) : Space μ := ⨅ k, U.comap (.funLeft _ _ (f k))

@[simp] theorem mem_slices {f : κ → ι → μ} {w} : w ∈ slices f U ↔ ∀ k, (fun i => w (f k i)) ∈ U := Submodule.mem_iInf _

@[simp] theorem smul_slices {f : κ → ι → μ} : g • slices f U = slices f (g • U) :=
  smul_space fun v => by simp only [mem_slices]; exact forall_congr' fun k => smul_mem_smul (v := v ∘ f k)

def tens (U : Space ι) (V : Space κ) : Space (ι × κ) := slices (fun k i => (i, k)) U ⊓ slices Prod.mk V

@[simp] theorem mem_tens {w} : w ∈ tens U V ↔ (∀ k, (fun i => w (i, k)) ∈ U) ∧ ∀ i, (fun k => w (i, k)) ∈ V := by simp [tens]

@[simp] theorem smul_tens : g • tens U V = tens (g • U) (g • V) := by simp [tens]

theorem fg_comap [Finite ι] [Finite κ] (f : (κ → Tame) →ₗ[Tame] ι → Tame) (h : U.FG) : (U.comap f).FG := by
  simpa using fg_inf_comap f Module.Finite.fg_top h

theorem fg_ker [Finite ι] [Finite κ] (f : (κ → Tame) →ₗ[Tame] ι → Tame) : f.ker.FG := fg_comap f Submodule.fg_bot

theorem fg_iInf [Finite ι] [Finite κ] {U : κ → Space ι} (h : ∀ k, (U k).FG) : (⨅ k, U k).FG := by
  have := Fintype.ofFinite κ
  exact Finset.inf_univ_eq_iInf U ▸ Finset.inf_induction Module.Finite.fg_top (fun _ a _ => fg_inf a) fun _ _ => h _

theorem fg_slices [Finite ι] [Finite κ] [Finite μ] (f : κ → ι → μ) (h : U.FG) : (slices f U).FG := fg_iInf fun _ => fg_comap _ h

theorem fg_tens [Finite ι] [Finite κ] (h : U.FG) (k : V.FG) : (tens U V).FG := fg_inf (fg_slices _ h) (fg_slices _ k)

theorem le_of_rank {M : Type} [AddCommGroup M] [Module Tame M] [Module.Projective Tame M] {X Y : Submodule Tame M} (h : Y.FG) (z : rank X Y = 0) : X ≤ Y := fun x m => by
  have := Module.Finite.of_fg h
  obtain ⟨φ, e⟩ := GaussianCohomology.exists_functional (R := Tame) (Y.mkQ x)
  have l := (rank.map_le (φ ∘ₗ Y.mkQ) _ _).trans ((rank.mono_left ((X.span_singleton_le_iff_mem x).2 m)).trans z.le)
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_comp, Submodule.mkQ_map_self, Submodule.map_bot, Lattice.rank_span] at l
  have : ENNReal.ofReal ‖(φ (Y.mkQ x)).val‖ ≤ 0 := le_trans (le_iInf₂ fun a (k : a * φ (Y.mkQ x) = 0) => ENNReal.ofReal_le_ofReal <| by
    have := GaussianCohomology.Neumann.sylvester a.val (φ (Y.mkQ x)).val
    rw [← map_mul, k] at this; simp at this ⊢; linarith) l
  rw [show φ (Y.mkQ x) = 0 from Tame.ext (by simpa using this), zero_smul] at e
  exact (Submodule.Quotient.mk_eq_zero _).1 e.symm

instance [Finite ι] [Finite κ] : Nominal (Matrix ι κ Tame) := inferInstanceAs (Nominal (ι → κ → Tame))

theorem commute {x y : Tame} (h : x ⫫ y) : Commute x y :=
  Tame.ext <| by simpa using (Apart.commute (h.imp fun _ => .imp Tame.lies_val.2 Tame.lies_val.2)).eq

theorem entry_apart {α : Type} [MulAction Sym α] {m : Matrix ι κ α} (h : m ⫫ z) (i k) : m i k ⫫ z := h.of fun _ e => congr($e i k)

theorem commute_entry {m : Matrix ι κ Tame} {n : Matrix μ ν Tame} (h : m ⫫ n) (i k j l) : Commute (m i k) (n j l) :=
  commute (entry_apart (entry_apart h.symm j l).symm i k)

variable [Fintype ι] [Fintype κ]

theorem smul_vecMul (v : ι → Tame) (m : Matrix ι μ Tame) : g • (v ᵥ* m) = (g • v) ᵥ* (g • m) := by
  ext; simp [vecMul, dotProduct, Finset.smul_sum]

theorem exists_proj (h : U.FG) : ∃ p : Matrix ι ι Tame, (∀ v, v ᵥ* p ∈ U) ∧ ∀ v ∈ U, v ᵥ* p = v := by
  classical
  obtain ⟨p, k⟩ := GaussianCohomology.exists_retraction_of_fg h
  obtain ⟨p, rfl⟩ := Matrix.toLinearMapRight'.surjective p
  exact ⟨p, k⟩

theorem fg_smul (h : U.FG) : (g • U).FG := by
  obtain ⟨p, a, b⟩ := exists_proj h
  rw [smul_space (U' := (LinearMap.id - (g • p).vecMulLinear).ker) fun v => ?_]; exact fg_ker _
  simpa [← smul_vecMul, sub_eq_zero] using ⟨(· ▸ a v), (b v · |>.symm)⟩

theorem lies_of_fg (h : U.FG) : Lies .univ U :=
  have ⟨p, a, b⟩ := exists_proj h
  have k (v) : v ∈ U ↔ v ᵥ* p = v := ⟨b v, (· ▸ a v)⟩
  (Nominal.lies p).of fun g e => smul_space fun v => by rw [k, k, ← smul_left_cancel_iff g (y := v), smul_vecMul, e]

theorem exists_proj_apart (h : U.FG) (k : U ⫫ z) : ∃ p : Matrix ι ι Tame, p ⫫ z ∧ (∀ v, v ᵥ* p ∈ U) ∧ ∀ v ∈ U, v ᵥ* p = v := by
  obtain ⟨p, a, b⟩ := exists_proj h
  obtain ⟨g, e, k⟩ := k.exists_copy p
  refine ⟨_, k, ?_, ?_⟩ <;> rw [← e] <;> refine (MulAction.surjective g).forall.2 ?_ <;> simpa [← smul_vecMul]

theorem mul_mem_of_apart (h : U.FG) {x : Tame} (k : U ⫫ x) (m : v ∈ U) : (v · * x) ∈ U := by
  obtain ⟨p, k, a, b⟩ := exists_proj_apart h k
  convert a (v · * x) using 1
  conv_lhs => rw [← b v m]
  ext; simp [vecMul, dotProduct, Finset.sum_mul, mul_assoc, (commute (entry_apart k _ _)).eq]

theorem vecMul_mem_of_apart (h : U.FG) {m : Matrix κ μ Tame} (k : U ⫫ m) {w : ι → κ → Tame} (mem : ∀ k, (w · k) ∈ U) (j) : (fun i => (w i ᵥ* m) j) ∈ U := by
  convert sum_mem fun n (_ : n ∈ Finset.univ) => mul_mem_of_apart h (entry_apart k.symm n j).symm (mem n) using 1
  ext; simp [vecMul, dotProduct]

theorem vecMul_comm {m : Matrix ι μ Tame} {n : Matrix κ ν Tame} (h : m ⫫ n) (w : ι → κ → Tame) (i k) :
    ((fun i => (w i ᵥ* n) k) ᵥ* m) i = ((fun k => ((w · k) ᵥ* m) i) ᵥ* n) k := by
  simp only [vecMul, dotProduct, Finset.sum_mul, mul_assoc, (commute_entry h ..).eq]; exact Finset.sum_comm

variable {σ : Type} [Fintype σ] {I J : σ → Type} [∀ u, Fintype (I u)] [∀ u, Fintype (J u)]

def total (φ : ∀ u w, Matrix (I u) (I w) Tame) : Module.End Tame (∀ u, I u → Tame) := .pi fun w => ∑ u, (φ u w).vecMulLinear ∘ₗ .proj u

theorem total_apply (φ : ∀ u w, Matrix (I u) (I w) Tame) (v w) : total φ v w = ∑ u, v u ᵥ* φ u w := by simp [total]

def homology (U : ∀ u, Space (I u)) (φ : ∀ u w, Matrix (I u) (I w) Tame) : ℝ≥0∞ := rank.homology (total φ) (.pi .univ U) (.pi .univ U)

def rk (U : Space ι) : ℝ := rank.real U ⊥

def size (s : ℝ) (U : Space ι) : ℝ := rk U + s * GaussianFoundations.ht (space U)

end Arakelov.Motive
