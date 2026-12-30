import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.LocalConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule.DualCocycleLocal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R]

theorem coe_pr_eq_sub_trace_smul_one (hN : IsUnit ((n + 1 : ℕ) : R)) (M : Mat n R) :
    (pr hN M).1 = M - ((↑hN.unit⁻¹ : R) * M.trace) • (1 : Mat n R) := rfl

theorem pr_coe_traceZero (hN : IsUnit ((n + 1 : ℕ) : R)) (N : M0 n R) : pr hN N.1 = N := by
  apply Subtype.ext; rw [coe_pr_eq_sub_trace_smul_one, mem_M0.1 N.2, mul_zero, zero_smul, sub_zero]

theorem pr_smul_one (hN : IsUnit ((n + 1 : ℕ) : R)) (r : R) : pr hN (r • (1 : Mat n R)) = 0 := by
  apply Subtype.ext
  rw [coe_pr_eq_sub_trace_smul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm r, ← mul_assoc,
    IsUnit.val_inv_mul, one_mul, sub_self]
  rfl

theorem coe_pr_conj (hN : IsUnit ((n + 1 : ℕ) : R)) (A B M : Mat n R) (hBA : B * A = 1) (hAB : A * B = 1) :
    (pr hN (A * M * B)).1 = A * (pr hN M).1 * B := by
  rw [coe_pr_eq_sub_trace_smul_one, coe_pr_eq_sub_trace_smul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hBA, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hAB]

variable [IsLocalRing R]

theorem deep_tame {D : Setting p} {A : D.Cls} {S : D.K.Lev} (hSA : D.IsLevel A.set S)
    (v : TamePrime D.K) (hv : v.1 ∈ S.primes) : Place.IsDeep D.K.G v.1.place ∧ v.1.place.D ≤ D.K.G := by
  have hS : v.1.place ∈ S.set := (Fld.Lev.mem_primes S).1 hv
  have hA : v.1.place ∈ A.set := (hSA.mem _ hS).resolve_left v.2
  have hΓ : D.Γ ≤ D.K.G := fun g hg => D.mem_K g (Subgroup.mem_inf.1 hg).1 (by
    rw [show (eps p) g = 1 from MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 hg).2]; simp)
  have hD := A.split _ hA
  exact ⟨⟨A.moving _ hA, fun g hg => (Subgroup.mem_inf.1 (hD (Subgroup.mem_inf.1 hg).1)).2⟩, hD.trans hΓ⟩

def zOf (hN : IsUnit ((n + 1 : ℕ) : R)) (y : F.G → M0D p n R) : F.G → Mat n R →+ ZMod p :=
  fun g => (y g).comp (pr hN)


theorem tau_isTau {E₁ : ImagQuad p} {F : Fld E₁} (v : TamePrime F) (hI : v.1.place.I ≤ F.G) :
    Place.IsTau F.G v.1.place (tau v.1 : 𝔾 p) := by
  have hex : ∃ g : F.G, Place.IsTau F.G v.1.place ↑g ∧ (v.1.place.I ≤ F.G → v.1.place.tame ↑g = 1) := by
    obtain ⟨τ, hτ, h1⟩ := Place.tame_surjOn (w := v.1.place) v.2 1
    refine ⟨⟨τ, hI hτ⟩, ⟨⟨hτ, hI hτ⟩, fun σ _ => by rw [h1]; exact one_dvd _⟩, fun _ => h1⟩
  exact (Classical.epsilon_spec hex).1

omit [IsLocalRing R] in
theorem x_tau_one {E₁ : ImagQuad p} {F : Fld E₁} {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (v : TamePrime F) (hη0 : P.η v = 0) :
    P.x (tau v.1) = 1 := by
  rw [hP.chart v, hη0]; simp

theorem x_unram_new {D : Setting p} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hSA : D.IsLevel A.set S) [Finite R]
    (P : Sol D.K n R) (hP : IsSol S P) (hη : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → P.η v = 0)
    (v : TamePrime D.K) (hv : v.1 ∈ S.primes) (hv0 : v.1 ∉ S₀.1.primes) :
    ∀ g : D.K.G, ↑g ∈ v.1.place.I → P.x g = 1 := by
  intro g hg
  have hdeep := deep_tame hSA v hv
  have hI : v.1.place.I ≤ D.K.G := (Place.I_le_D _).trans hdeep.2
  have hτ := tau_isTau v hI
  let xh : D.K.G →* Mat n R := { toFun := P.x, map_one' := x_one hP.rep, map_mul' := hP.rep.mul }
  let H : Subgroup (𝔾 p) := (MonoidHom.ker xh).map D.K.G.subtype
  have hopen : IsOpen (MonoidHom.ker xh : Set D.K.G) := (isLocallyConstant_of_isCont hP.rep.cont).isOpen_fiber 1
  have hHo : IsOpen (H : Set (𝔾 p)) := by
    have : (H : Set (𝔾 p)) = Subtype.val '' (MonoidHom.ker xh : Set D.K.G) := by
      ext a; simp [H, Subgroup.mem_map]
    rw [this]
    exact D.K.K.isOpen.isOpenMap_subtype_val _ hopen
  have hHc : IsClosed (H : Set (𝔾 p)) := Subgroup.isClosed_of_isOpen H hHo
  have hτH : ((tau v.1 : D.K.G) : 𝔾 p) ∈ H := ⟨tau v.1, x_tau_one hP v (hη v hv hv0), rfl⟩
  have hle := Place.IsTau.I_le (K := D.K.K) hdeep.1.1 hτ hHc hτH
  obtain ⟨g', hg', hgg⟩ := hle ⟨hg, g.2⟩
  have : g' = g := Subtype.ext hgg
  rw [← this]; exact hg'



end ArtinAllFieldsProofs.TraceZeroAdjointModule.DualCocycleLocal
