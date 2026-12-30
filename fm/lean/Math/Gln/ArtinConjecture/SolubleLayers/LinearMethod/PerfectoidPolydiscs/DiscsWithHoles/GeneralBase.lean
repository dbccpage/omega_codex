import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.GaloisCover
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.LerayHirsch
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.AlgebraicallyClosedField
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent
noncomputable section
open Polynomial
namespace ArtinSoluble.L.BerkovichSpaces.Hole.Gal
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {R S ι Γ : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S] [Fintype ι]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {ρ : ℝ} {a : ι → R} {r : ι → ℝ}
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] {σ : Γ →* S →ₐ[ℂ_[p]] S}

def dg (j : Option ι) : ℕ := j.elim 0 fun _ => 1
def gen (a : ι → R) (r : ι → ℝ) (j : Option ι) : AlexanderSpanierDeRhamCochain p R[X] := j.elim 1 fun j => AlexanderSpanierDeRhamCochain.dlog (r j / 2) (X - .C (a j))

theorem sum_gen (ψ : Option ι → AlexanderSpanierDeRhamCochain p R) : LerayHirsch.sum CAlgHom (gen a r) ψ = holeSum a r (ψ none) fun j => ψ (some j) := by
  rw [LerayHirsch.sum_apply, Fintype.sum_option]; exact congrArg (· + _) (mul_one _)

theorem nullOn {φ : AlexanderSpanierDeRhamCochain p R} (h : AlexanderSpanierDeRhamCochain.D φ = 0) : deRhamComplex.NullOn Z (deRhamComplex.d φ) := fun _ _ => by rw [show deRhamComplex.d φ = 0 from h]; exact zero_mem _

theorem one_cocycle : deRhamComplex.Cocycle Z 0 (1 : AlexanderSpanierDeRhamCochain p R) := by
  refine ⟨?_, fun x _ => ?_, nullOn AlexanderSpanierDeRhamCochain.D_one⟩ <;> rw [← map_one (AlexanderSpanierDeRhamCochain.fn (p := p) (R := R))]
  exacts [AlexanderSpanierDeRhamCochain.deg_fn 1, AlexanderSpanierDeRhamCochain.reg_fn ⟨_, Filter.univ_mem, fun ε h => ⟨1, 1, by simp [h.le]⟩⟩]

theorem dlog_cocycle {r : ℝ} {a : R} (h : ∀ x ∈ Z, r < x a) : deRhamComplex.Cocycle Z 1 (AlexanderSpanierDeRhamCochain.dlog r a) := by
  refine ⟨?_, fun x m => ?_, nullOn (AlexanderSpanierDeRhamCochain.D_dlog r a)⟩ <;> rw [AlexanderSpanierDeRhamCochain.dlog, show ∀ φ : AlexanderSpanierDeRhamCochain p R, AlexanderSpanierDeRhamCochain.D φ = deRhamComplex.d φ from fun _ => rfl]
  · rw [show (1 : ℤ) = 0 + (0 + 1) from rfl, AlexanderSpanierDeRhamCochain.inv, AlexanderSpanierDeRhamCochain.var]; exact AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) (isSoft_deRham.d_deg _ _ (AlexanderSpanierDeRhamCochain.deg_fn _))
  · exact AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_inv (h x m)) (isSoft_deRham.d_reg _ _ (AlexanderSpanierDeRhamCochain.reg_var _))

theorem cocycle (h : ∀ j, 0 < r j) (j) : deRhamComplex.Cocycle (discWithHoles Z ρ a r) (dg j) (gen a r j) := by
  obtain _ | j := j <;> simp only [dg, gen, Option.elim, Nat.cast_zero, Nat.cast_one]
  exacts [one_cocycle, dlog_cocycle fun _ m => (half_lt_self (h j)).trans_le (m.2.2 j)]

theorem holds_iff : Holds Z ρ a r ↔ LerayHirsch.Free CAlgHom Z (discWithHoles Z ρ a r) dg (gen a r) := by
  have o : ∀ (P : ℤ → AlexanderSpanierDeRhamCochain p R → Prop) (k : ℤ) (ψ : Option ι → AlexanderSpanierDeRhamCochain p R), (∀ j, P (k - dg j) (ψ j)) ↔ P k (ψ none) ∧ ∀ j, P (k - 1) (ψ (some j)) := by
    simp [Option.forall, dg]
  refine ⟨fun ⟨s, i⟩ => ?_, fun ⟨s, i⟩ => ?_⟩
  · constructor <;> simp only [o (deRhamComplex.Closed Z), o (deRhamComplex.Exact Z), sum_gen]
    · exact fun k ω c => let ⟨φ, ψ, e, c⟩ := s k ω c; ⟨(·.elim φ ψ), c, e⟩
    · exact fun k ψ c e => i k _ _ e c.1 c.2
  · simp only [o (deRhamComplex.Closed Z), o (deRhamComplex.Exact Z), sum_gen] at s i
    exact ⟨fun k ω c => let ⟨ψ, c, e⟩ := s k ω c; ⟨_, _, e, c⟩, fun k φ ψ e c d => i k (·.elim φ ψ) ⟨c, d⟩ e⟩

variable (f) in
theorem map_gen (ψ : Option ι → AlexanderSpanierDeRhamCochain p R) :
    AlexanderSpanierDeRhamCochain.map (mapAlgHom f) (LerayHirsch.sum CAlgHom (gen a r) ψ) = LerayHirsch.sum CAlgHom (gen (f ∘ a) r) fun j => AlexanderSpanierDeRhamCochain.map f (ψ j) := by
  have : ∀ j, mapAlgHom f (X - .C (a j)) = X - .C ((f ∘ a) j) := by simp
  simp only [sum_gen, holeSum, AlexanderSpanierDeRhamCochain.dlog, map_add, map_sum, map_mul, AlexanderSpanierDeRhamCochain.map_map, map_C, ← AlexanderSpanierDeRhamCochain.D_map, AlexanderSpanierDeRhamCochain.map_var, AlexanderSpanierDeRhamCochain.map_inv, this]

theorem descend (h : IsCover σ f Z' Z) (c' : IsCompact Z') (c : IsCompact Z) (pos : 0 < ρ) (r0 : ∀ j, 0 < r j) (H : Holds Z' ρ (f ∘ a) r) : Holds Z ρ a r := by
  rw [holds_iff] at H ⊢
  have g := cover_discWithHoles (a := a) (r := r) h c' c pos
  refine ⟨fun k ω z => ?_, fun k ψ z e j => h.exact_of_map (z j) (H.inj k _ (fun j => (z j).map h.isProper) (by rw [← map_gen]; exact e.map g.isProper) j)⟩
  obtain ⟨ψ, d, e⟩ := H.surj k _ (z.map g.isProper)
  have inv := fun γ => H.inj k ((fun j => AlexanderSpanierDeRhamCochain.map (σ γ) (ψ j)) - ψ) (fun j => ((d j).map (proper_of c' (h.stable γ))).sub (d j)) (by
    have := e.sub (e.map (proper_of (compact c') (g.stable γ)))
    rwa [map_sub, AlexanderSpanierDeRhamCochain.map_map, g.fix, sub_sub_sub_cancel_left, show act σ γ = mapAlgHom (σ γ) from rfl, map_gen, ← Function.comp_assoc, ← AlgHom.coe_comp,
      h.fix, ← map_sub] at this)
  choose φ cl ex using fun j => h.descend (d j) fun γ => inv γ j
  refine ⟨φ, cl, g.exact_of_map (z.sub (LerayHirsch.closed_sum proper (cocycle r0) cl)) ?_⟩
  have := e.add (LerayHirsch.exact_sum (ψ := ψ - fun j => AlexanderSpanierDeRhamCochain.map f (φ j)) proper (cocycle r0) ex)
  rwa [map_sub, sub_add_sub_cancel, ← map_gen, ← map_sub] at this

theorem holds (h : IsDiscWithHoles Z ρ a r) : Holds Z ρ a r := by
  have r0 := fun j => (h.rad j).1
  refine holds_iff.2 (LerayHirsch.free_of_fibres proper h.space (cocycle r0) fun x m => ?_)
  rw [above_eq (Set.singleton_subset_iff.2 m), ← holds_iff]
  obtain ⟨H, _, _, _, _, _, _, _⟩ := exists_field x
  obtain ⟨σ, f, c⟩ := cover_point x H
  have := c.maps.mono_right (Set.singleton_subset_iff.2 m)
  exact descend c isCompact_singleton isCompact_singleton h.pos r0 (holds_base
    ⟨c.top, h.pos, h.rad, fun y k => h.mem _ (this k), fun y k => by simpa using h.apart _ (this k)⟩)

end ArtinSoluble.L.BerkovichSpaces.Hole.Gal
