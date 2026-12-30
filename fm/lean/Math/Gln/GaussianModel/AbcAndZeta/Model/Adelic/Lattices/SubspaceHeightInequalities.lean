import Gln.ForMathlib.NumberField.House.MatrixRowNorm
import Gln.GaussianModel.AbcAndZeta.Model.Adelic.Lattices.Defs

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset Filter
  MetricLattice

noncomputable section

variable {K G : Type} [Field K] [Monoid G] {M : RankModule K} {ι κ ρ : Type} [Fintype ι] [Fintype κ]
  [Fintype ρ]

theorem PlaceModule.IntegralStructure.truncatedIndex_map_le {O R : Type} [CommRing O] [Algebra O K]
    [CommRing R] [Algebra O R] {P : PlaceModule R} (L : P.IntegralStructure O M) (v : Matrix ρ κ O)
    (n) (S : M.Sub ι) (w : Matrix κ ι O) :
    L.truncatedIndex v (S.map (w.mapAlgebraMap K)) n ≤ L.truncatedIndex (v * w) S n := by
  refine sub_le_sub (by simp [Sub.map_map]) (val_mono ?_)
  rw [mapAlgebraMap, Matrix.map_mul, Sub.mapSup_le_iff]
  exact ⟨Sub.mul_mem_hom (Sub.mem_hom_mapSup _ _ _) (L.mem_hom_lattice le_rfl n),
    Sub.right_le_mapSup ..⟩

variable [NumberField K]

namespace GlobalLattices

variable {action : M.Action G} {L : GlobalLattices action} {𝒰 : Set (M.Sub Unit)} {A : M.Sub κ}
  {B : M.Sub ι} {x y : ℝ}

variable (L 𝒰) in
inductive IsBuiltFrom (B : M.Sub ι) : ∀ {κ : Type} [Fintype κ], M.Sub κ → ℝ → Prop
  | refl : IsBuiltFrom B B 0
  | box {κ μ : Type} [Fintype κ] [Fintype μ] {A : M.Sub κ} {U : μ → M.Sub Unit} {x} :
    (∀ i, U i ∈ 𝒰) → IsBuiltFrom B (A.directSum (.box U)) x →
      IsBuiltFrom B A (x + Fintype.card μ * Real.log 2)
  | infKer {κ ρ : Type} [Fintype κ] [Fintype ρ] {A : M.Sub κ} (p : Matrix ρ κ (𝓞 K)) (s n) {x y} :
    IsBuiltFrom B (A.infKer (p.mapAlgebraMap K)) x → x + p.hadamardSize ≤ y + L.index s n p A →
      IsBuiltFrom B A y
  | map {κ μ : Type} [Fintype κ] [Fintype μ] {A : M.Sub κ} (f : μ → κ) {C x} :
    IsBuiltFrom B C x → C = A.map (selectionMatrix K f) → IsBuiltFrom B A x

variable (L 𝒰) in
def HadamardBound : Prop := ∀ x, L.IsBuiltFrom 𝒰 (⊥ : M.Sub Empty) (⊥ : M.Sub Empty) x → 0 ≤ x

variable (A) in
theorem hadamardSize_mul_add_index_le (f : ι → κ) (p : Matrix ρ ι (𝓞 K)) (s n) :
    (p * selectionMatrix (𝓞 K) f).hadamardSize + L.index s n p (A.map (selectionMatrix K f)) ≤
      p.hadamardSize + L.index s n (p * selectionMatrix (𝓞 K) f) A := by
  set w := selectionMatrix (𝓞 K) f
  have rows_le (i) : w.rowNorm i ≤ 1 := by
    simp [w, rowNorm, selectionMatrix, apply_ite, house, card_le_one]
  refine add_le_add (hadamardSize_le fun j => ?size) (sum_le_sum fun 𝔭 _ => ?index)
  case size => simpa [rowNorm] using p.rowNorm_mul_le rows_le j
  case index =>
    refine mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
    simpa only [w, selectionMatrix_map] using (L 𝔭).truncatedIndex_map_le p n A w

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix selectionMatrix_map onTuples_mul Sum.elim_eq_iff

namespace IsBuiltFrom

theorem trans {C : M.Sub ρ} (h : L.IsBuiltFrom 𝒰 B A x) (h' : L.IsBuiltFrom 𝒰 C B y) :
    L.IsBuiltFrom 𝒰 C A (y + x) := by
  induction h with
  | refl => simpa
  | box mem _ ih => simpa only [add_assoc] using ih.box mem
  | infKer p s n _ price ih => exact ih.infKer p s n (by linarith)
  | map f _ eq ih => exact ih.map f eq

theorem swap {μ : Type} [Fintype μ] {D : M.Sub μ} {E : M.Sub ρ}
    (h : L.IsBuiltFrom 𝒰 B ((A.directSum D).directSum E) x) :
    L.IsBuiltFrom 𝒰 B ((A.directSum E).directSum D) x :=
  h.map (Sum.elim (Sum.map .inl id) (.inl ∘ .inr))
    (by simp [Sum.comp_elim, Sum.elim_comp_map, ← Function.comp_assoc, and_right_comm])

theorem directSum (h : L.IsBuiltFrom 𝒰 B A x) (E : M.Sub ρ) :
    L.IsBuiltFrom 𝒰 (B.directSum E) (A.directSum E) x := by
  induction h with
  | refl => exact .refl
  | box mem _ ih => exact ih.swap.box mem
  | @infKer κ _ _ _ A p s n _ _ _ price ih =>
    let p' := p * selectionMatrix (𝓞 K) (Sum.inl : κ → κ ⊕ ρ)
    have first : (A.directSum E).map (selectionMatrix K .inl) = A := by
      simpa using fun _ _ => ⟨0, zero_mem _⟩
    have cheaper : p'.hadamardSize + L.index s n p A ≤
        p.hadamardSize + L.index s n p' (A.directSum E) := by
      simpa only [first] using L.hadamardSize_mul_add_index_le (A.directSum E) .inl p s n
    have kernel : (A.directSum E).infKer (p'.mapAlgebraMap K) =
        (A.infKer (p.mapAlgebraMap K)).directSum E := by
      simp [p', and_right_comm]
    exact .infKer p' s n (by rwa [kernel]) (by linarith)
  | map f _ eq ih =>
    exact ih.map (Sum.map f id) (by simp [eq, Sum.elim_comp_map, and_right_comm (b := _ ∈ E)])

theorem app (h : L.IsBuiltFrom 𝒰 B A x) {g : G} (keeps : Set.MapsTo (action g).app 𝒰 𝒰) :
    L.IsBuiltFrom 𝒰 ((action g).app B) ((action g).app A) x := by
  induction h with
  | refl => exact .refl
  | box mem _ ih =>
    rw [(action g).isLax.map_directSum, Reduction.app_box] at ih
    exact ih.box fun i => keeps (mem i)
  | infKer p s n _ price ih =>
    exact .infKer p s n (by rwa [← Hom.app_infKer]) (by rwa [L.index_app])
  | map f _ eq ih => exact ih.map f (by rw [eq, Hom.app_map])

end IsBuiltFrom

end GlobalLattices
