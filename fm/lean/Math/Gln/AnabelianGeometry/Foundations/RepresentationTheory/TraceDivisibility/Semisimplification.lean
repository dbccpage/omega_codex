import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.Traces.StableSubspace
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfA
open Module
section
variable {F L : Type} [Field F] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
theorem dense (A : Subalgebra F (Module.End F L)) [Nontrivial L]
    (hsim : ∀ N : Submodule F L, (∀ f ∈ A, ∀ x ∈ N, f x ∈ N) → N = ⊥ ∨ N = ⊤)
    (hcom : ∀ η : Module.End F L, (∀ f ∈ A, f * η = η * f) → ∃ c : F, η = c • 1) : A = ⊤ := by
  have hs : ∀ (f : A) (x : L), f • x = f.1 x := fun _ _ => rfl
  have _ : IsSimpleModule A L := by
    rw [isSimpleModule_iff]
    refine { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩, eq_bot_or_eq_top := fun N' => ?_ }
    rcases hsim (N'.restrictScalars F) (fun f hf x hx => by
        have := N'.smul_mem (⟨f, hf⟩ : A) hx
        exact this) with h | h
    · left; exact (Submodule.restrictScalars_eq_bot_iff F A L).mp h
    · right; exact (Submodule.restrictScalars_eq_top_iff F A L).mp h
  let scal : F → Module.End A L := fun c =>
    { toFun := fun y => c • y
      map_add' := smul_add c
      map_smul' := fun f y => by
        show c • f.1 y = f.1 (c • y)
        exact (f.1.map_smul c y).symm }
  have _ : Module.Finite (Module.End A L) L := by
    classical
    let bs := Module.finBasis F L
    refine ⟨⟨Finset.univ.image bs, ?_⟩⟩
    rw [eq_top_iff]
    intro x _
    rw [← bs.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmem : bs i ∈ Submodule.span (Module.End A L) (↑(Finset.univ.image bs) : Set L) :=
      Submodule.subset_span (by simp)
    have := Submodule.smul_mem _ (scal (bs.repr x i)) hmem
    exact this
  rw [eq_top_iff]
  intro f _
  have hφ : ∀ φ : Module.End A L, ∃ c : F, ∀ x, φ x = c • x := by
    intro φ
    have e : ∀ (c : F) (y : L), c • y = (algebraMap F A c) • y := fun c y => by
      rw [hs]; simp [Algebra.algebraMap_eq_smul_one]
    let φF : Module.End F L :=
      { toFun := φ
        map_add' := φ.map_add
        map_smul' := fun c x => by
          show φ (c • x) = c • φ x
          rw [e, φ.map_smul, ← e] }
    obtain ⟨c, hc⟩ := hcom φF (fun g hg => LinearMap.ext fun x => by
      show g (φ x) = φ (g x)
      exact (φ.map_smul (⟨g, hg⟩ : A) x).symm)
    exact ⟨c, fun x => by
      have := congrArg (fun ψ : Module.End F L => ψ x) hc
      simp only [LinearMap.smul_apply, Module.End.one_apply] at this
      exact this⟩
  let g : L →ₗ[Module.End A L] L :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun φ x => by
        obtain ⟨c, hc⟩ := hφ φ
        show f (φ x) = φ (f x)
        rw [hc, hc, f.map_smul] }
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := L) g
  have hrf : r.1 = f := LinearMap.ext fun x => by
    have := congrArg (fun ψ : Module.End (Module.End A L) L => ψ x) hr
    exact this
  rw [← hrf]; exact r.2


end

abbrev MatrixRepresentation₂ (K G : Type) [Field K] [Group G] := Σ d : ℕ, G →* GL (Fin d) K
variable {K G : Type} [Field K] [Group G]
def MatrixRepresentation₂.tr (τ : MatrixRepresentation₂ K G) (g : G) : K := (τ.2 g).val.trace
def MatrixRepresentation₂.HasCoefficientsInSubalgebra (S : Subalgebra K (G → K)) (τ : MatrixRepresentation₂ K G) : Prop := ∀ u v, (fun g => (τ.2 g).val u v) ∈ S
def MatrixRepresentation₂.Irr (τ : MatrixRepresentation₂ K G) : Prop := 1 ≤ τ.1 ∧ Submodule.span K (Set.range fun g => (τ.2 g).val) = ⊤

theorem burnside_span_range_eq_top [IsAlgClosed K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (R : G →* End K V) (h : ∀ N : Submodule K V, (∀ g, ∀ x ∈ N, R g x ∈ N) → N = ⊥ ∨ N = ⊤) :
    Submodule.span K (Set.range R) = ⊤ := by
  have hm : ∀ g, R g ∈ Algebra.adjoin K (Set.range R) := fun g => Algebra.subset_adjoin ⟨g, rfl⟩
  have := dense (Algebra.adjoin K (Set.range R)) (fun N hN => h N fun g => hN _ (hm g)) (fun η hη => by
    obtain ⟨c, hc⟩ := End.exists_eigenvalue η
    refine ⟨c, ?_⟩
    rcases h (η.eigenspace c) (fun g x hx => by
      rw [End.mem_eigenspace_iff] at hx ⊢
      have := congrArg (fun ψ : End K V => ψ x) (hη _ (hm g))
      simp only [End.mul_apply] at this
      rw [← this, hx, map_smul]) with h0 | h0
    · exact absurd h0 hc
    · ext x
      have : x ∈ η.eigenspace c := h0 ▸ Submodule.mem_top
      simpa using End.mem_eigenspace_iff.mp this)
  have h2 := congrArg Subalgebra.toSubmodule this
  rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq] at h2
  exact h2

theorem exists_trace_eq_sum_irreducible [IsAlgClosed K] (S : Subalgebra K (G → K)) (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (R : Representation K G V), finrank K V = n → (∀ (f : Dual K V) v, (fun g => f (R g v)) ∈ S) →
    ∃ (ι : Type) (_ : Fintype ι) (τ : ι → MatrixRepresentation₂ K G), (∀ i, (τ i).HasCoefficientsInSubalgebra S ∧ (τ i).Irr) ∧
      ∀ g, LinearMap.trace K V (R g) = ∑ i, (τ i).tr g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ R hn hS
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨Empty, inferInstance, fun x => x.elim, fun x => x.elim, fun g => by
      rw [Subsingleton.elim (R g) 0]; simp⟩
  by_cases h : ∀ N : Submodule K V, (∀ g, ∀ x ∈ N, R g x ∈ N) → N = ⊥ ∨ N = ⊤
  · let b := finBasis K V
    let e := LinearMap.toMatrixAlgEquiv b
    let ρ : G →* GL (Fin (finrank K V)) K := ((e : End K V →* _).comp R).toHomUnits
    have hρ : ∀ g, (ρ g).val = LinearMap.toMatrix b b (R g) := fun g => rfl
    refine ⟨Unit, inferInstance, fun _ => ⟨_, ρ⟩, fun _ => ⟨fun u v => ?_, finrank_pos, ?_⟩, fun g => ?_⟩
    · simp only [hρ, LinearMap.toMatrix_apply]
      exact hS (b.coord u) (b v)
    · have := congrArg (Submodule.map (LinearMap.toMatrix b b).toLinearMap) (burnside_span_range_eq_top R h)
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this
      exact this
    · simp [MatrixRepresentation₂.tr, hρ, LinearMap.trace_eq_matrix_trace K b]
  · push Not at h
    obtain ⟨N, hN, h0, h1⟩ := h
    have hlt := Submodule.finrank_lt h1
    have hq := N.finrank_quotient_add_finrank
    have hpos : finrank K N ≠ 0 := fun h => h0 (Submodule.finrank_eq_zero.mp h)
    obtain ⟨ι, _, τ, a1, a2⟩ := ih _ (hn ▸ hlt) N (R.subrepresentation N hN) rfl (fun f v => by
      obtain ⟨f', hf⟩ := LinearMap.exists_extend f
      rw [← hf]; exact hS f' v)
    obtain ⟨ι', _, τ', b1, b2⟩ := ih (finrank K (V ⧸ N)) (by omega) (V ⧸ N) (R.quotient N hN) rfl (fun f v => by
      obtain ⟨v, rfl⟩ := N.mkQ_surjective v
      exact hS (f.comp N.mkQ) v)
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim τ τ', by rintro (i | i) <;> simp [a1, b1], fun g => ?_⟩
    rw [Fintype.sum_sum_type, trace_eq_trace_restrict_add_trace_mapQ (R g) N (hN g)]
    exact congrArg₂ (· + ·) (a2 g) (b2 g)

theorem ss [IsAlgClosed K] (S : Subalgebra K (G → K)) (ρ : MatrixRepresentation₂ K G) (h : ρ.HasCoefficientsInSubalgebra S) :
    ∃ (ι : Type) (_ : Fintype ι) (τ : ι → MatrixRepresentation₂ K G), (∀ i, (τ i).HasCoefficientsInSubalgebra S ∧ (τ i).Irr) ∧
      ∀ g, ρ.tr g = ∑ i, (τ i).tr g := by
  let R : Representation K G (Fin ρ.1 → K) :=
    ((Matrix.toLinAlgEquiv' (R := K) (n := Fin ρ.1) : _ →* _).comp (Units.coeHom _)).comp ρ.2
  have hR : ∀ g, R g = Matrix.toLin' (ρ.2 g).val := fun g => rfl
  obtain ⟨ι, _, τ, a1, a2⟩ := exists_trace_eq_sum_irreducible S _ _ R rfl (fun f v => by
    have : (fun g => f (R g v)) = ∑ a, ∑ b, (v b * f (Pi.single a 1)) • fun g => (ρ.2 g).val a b := by
      funext g
      rw [hR, Matrix.toLin'_apply, LinearMap.pi_apply_eq_sum_univ]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have : (fun j => if a = j then (1 : K) else 0) = Pi.single a 1 := by
        funext j; simp [Pi.single_apply, eq_comm]
      rw [this]; ring
    rw [this]
    exact S.sum_mem fun a _ => S.sum_mem fun b _ => S.smul_mem (h a b) _)
  exact ⟨ι, inferInstance, τ, a1, fun g => by rw [← a2, hR, Matrix.trace_toLin'_eq]; rfl⟩
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfA
