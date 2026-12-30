import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.GlobalModels

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R ν κ M : Type} [CommRing R] [Fintype ν] [DecidableEq ν]
  [Fintype κ] [DecidableEq κ] [AddCommGroup M] [Module R M]

def localCocycleFamily (ρ : MatRep K.toSubgroup ν R) (v : κ → Place p) : Fam R (Σ k, ↥((v k).D ⊓ K.toSubgroup)) ν := fun M _ _ =>
  { carrier := {c | ∀ k, (fun g => c ⟨k, g⟩) ∈ (ρ.res (inf_le_right : (v k).D ⊓ K.toSubgroup ≤ _)).cocycleFam R ∅ M}
    zero_mem' _ := Submodule.zero_mem _
    add_mem' a b k := Submodule.add_mem _ (a k) (b k)
    smul_mem' r _ a k := Submodule.smul_mem _ r (a k) }

variable (R ν) in
def pick (k : κ) : Matrix ν (κ × ν) R := .of fun i => Pi.single (k, i) 1

@[simp] theorem mv_pick (k : κ) (a : κ × ν → M) : mvec (pick R ν k) a = fun i => a (k, i) := by
  ext; simp [mvec, pick, Pi.single_apply]

def stack {b : Type} (A : κ → Matrix ν b R) : Matrix (κ × ν) b R := .of fun i => A i.1 i.2

omit [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] in
@[simp] theorem mv_stack {b : Type} [Fintype b] (A : κ → Matrix ν b R) (x : b → M) (k i) :
    mvec (stack A) x (k, i) = mvec (A k) x i := rfl

@[simp] theorem pick_stack {b : Type} [Fintype b] (A : κ → Matrix ν b R) (k : κ) : pick R ν k * stack A = A k :=
  mv_ext fun x => by rw [matVec_mul, mv_pick]; rfl

variable [CA.IsCNL R] {ρ : MatRep K.toSubgroup ν R}

theorem exists_pres_localCocycleFamily (h : ρ.IsRep R (pPlaces p)) (v : κ → Place p) : ∃ P : Pres (localCocycleFamily ρ v), (∀ k, v k ∈ pPlaces p) →
    ∀ (k : Type) [Field k] [Algebra R k], Reg k (ρ.tate R) → Surjective (mvec (M := k) P.B) := by
  choose m n D u u' hP hu _ using fun k => h.exists_presents_local (v k)
  have key : ∀ {M : Type} [AddCommGroup M] [Module R M] {a : κ → Type} (A : ∀ k, Matrix (a k) (Fin (n k)) R) (x : _ → M) k i,
      mvec (blockDiagonal' A) x ⟨k, i⟩ = mvec (A k) (fun j => x ⟨k, j⟩) i := fun A x k i => by
    simp only [mvec, Fintype.sum_sigma]
    rw [Fintype.sum_eq_single k fun l hl => by simp [blockDiagonal'_apply_ne _ _ _ hl.symm]]
    simp
  let U := blockDiagonal' fun k => Matrix.of fun t : _ × ν => u k t.1 t.2
  obtain ⟨P, H⟩ := Pres.exists_of (F := localCocycleFamily ρ v) (blockDiagonal' D) (fun t => .of fun i => U ⟨t.1, t.2, i⟩) fun M _ _ => by
    have e1 : ∀ x : _ → M, mvec (blockDiagonal' D) x = 0 ↔ ∀ k, mvec (D k) (fun j => x ⟨k, j⟩) = 0 := fun x => by
      simp [funext_iff, Sigma.forall, key]
    have e2 : ∀ (x : _ → M) k g, mvec (Matrix.of fun i => U ⟨k, g, i⟩) x = mvec (u k g) fun j => x ⟨k, j⟩ :=
      fun x k g => funext fun i => key (fun k => Matrix.of fun t : _ × ν => u k t.1 t.2) x k (g, i)
    simp only [e1, e2]
    refine ⟨fun x hx k => (hP k M).mapsTo (hx k), fun x hx y hy e => funext fun ⟨k, j⟩ =>
      congrFun ((hP k M).injOn (hx k) (hy k) (funext fun g => congrFun e ⟨k, g⟩)) j, fun c hc => ?_⟩
    choose x hx e using fun k => (hP k M).surjOn (hc k)
    exact ⟨fun t => x t.1 t.2, hx, funext fun t => congrFun (e t.1) t.2⟩
  refine ⟨P, fun hv k _ _ r => H k fun y => ?_⟩
  have : ∀ l, Surjective (mvec (M := k) (D l)) := fun l => by
    have inj : Injective ((D l).map (algebraMap R k))ᵀ.mulVecLin := (injective_iff_map_eq_zero _).2 fun z hz => by
      replace hz := (mv_alg (D l)ᵀ z).symm.trans hz
      exact (hu l k).injOn hz (mv_zero _) ((r _ (hv l) _ ((hu l k).mapsTo hz)).trans (mv_zero _).symm)
    rw [← funext (mv_alg (k := k) (D l))]
    exact (LinearMap.range_eq_top (f := ((D l).map (algebraMap R k)).mulVecLin)).1 (Submodule.eq_top_of_finrank_eq
      ((rank_transpose _).symm.trans (LinearMap.finrank_range_of_inj inj)))
  choose x hx using fun l => this l fun i => y ⟨l, i⟩
  exact ⟨fun t => x t.1 t.2, funext fun ⟨l, i⟩ => (key D _ l i).trans (congrFun (hx l) i)⟩

def localComplexModel (h : ρ.IsRep R (pPlaces p)) (v : κ → Place p) : FunctorComplex R ν (κ × ν) (Σ k, ↥((v k).D ⊓ K.toSubgroup)) Empty where
  F := localCocycleFamily ρ v
  P := (exists_pres_localCocycleFamily h v).choose
  d t := (ρ ⟨t.2, t.2.2.2⟩ - 1) * pick R ν t.1
  τ := Empty.elim
  ℓ := Empty.elim
  d_mem M _ _ a k := by
    simp only [matVec_mul, sub_mv, matVec_one]
    exact ((h.res inf_le_right).cobd _).anti (Set.empty_subset _)
  d_τ k := k.elim

end ArtinSoluble.R.ModelComparison₂
