import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine.StandardCoverPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.FarguesFontaine
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
open C.Rec
open P.Phase (frobeniusZPow frobenius_frobenius frobeniusIterate_zero frobeniusIterate_natCast frobenius_pow_prime_pow norm_frobeniusIterate pw)
open Tower₄ (TiltCp co)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  [IsUltrametricDist K] {U : Unif p K} {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {Ω : Geo p}
open Per

scoped instance normedB : NormedCommRing (ut U Ω).P.B := { ((ut U Ω).P.N 0).toNormedRing with mul_comm := mul_comm }
scoped instance algB : NormedAlgebra K (ut U Ω).P.B := { (ut U Ω).P.algebra with norm_smul_le := fun k _ => (N_smul k).le }

theorem coord_comp_pull {ν Z : Type} [Fintype ν] {G : Disc p ν Z} [Nonempty Y] {ψ χ} (h : E.IsMor G (CompletedUnramifiedIntegers p K) ψ) (m : D.IsMor E (CompletedUnramifiedIntegers p K) χ) (φ : Hol D →ₐ[ℂ_[p]] Ω) :
    tiltCoordinates U G ψ (φ.comp (Hol.pull D E χ)) = tiltCoordinates U G (fun x => ψ (χ x)) φ := funext fun c => flat_pull m (Tower₄.isMor_iff.1 h c)

theorem prod_spec {N} (T : Tower U N) (j h) (x : X → Fin (j + 1) → (T.G 0 N.zero_le).X) (m : ∀ i, D.IsMor (T.G 0 _).D (CompletedUnramifiedIntegers p K) (x · i)) :
    D.IsMor (T.G j h).D (CompletedUnramifiedIntegers p K) (fun z => T.prod j h (x z)) ∧ ∀ σ z, (T.G j h).q σ (T.prod j h (x z)) = ∏ i, (T.G 0 _).q σ (x z i) := by
  induction j with
  | zero => simpa [T.prod_zero] using m 0
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (by omega) (fun z => x z ∘ Fin.succAbove 0) fun _ => m _
    simp only [T.prod_succ j h _ 0]
    exact ⟨((T.mul j h).mor.comp ((m 0).prod a) :), fun σ z => by rw [(T.mul j h).q_map, b, Fin.prod_univ_succAbove (n := j + 1) _ 0]; rfl⟩

section
variable [AddCommGroup X] {j : ℕ} [NeZero j] {G : Cover p K (Fin j)} (e : X ≃+ G.X) (m : D.IsMor G.D (CompletedUnramifiedIntegers p K) e) (m' : G.D.IsMor D (CompletedUnramifiedIntegers p K) e.symm)
include m m'

variable (U) in
theorem bdd (M : ℝ) : ∃ ρ < 1, ∀ {Ω : Geo p} (φ : Hol D →ₐ[ℂ_[p]] Ω), .of φ ∈ spec D → ‖sec (tiltCoordinates U G.D e φ)‖ ≤ M → .of φ ∈ ball D ρ := by
  obtain ⟨ρ, l, H⟩ := sec_bdd U j M
  obtain ⟨r, l', R⟩ := m'.rad_le l.2
  refine ⟨r, l', fun φ s b f B h => ?_⟩
  have : Pt.of (φ.comp (Hol.pull D G.D e)) ∈ ball G.D ρ := (mem_ball_iff _ l).2 ⟨Hol.mapsTo_pull (m.mono le_top) s, fun i => by
    rw [← norm_co (U := U), flat_pull m (.coord i)]
    exact (norm_le_pi_norm (tiltCoordinates U G.D e φ) i).trans (H _ _ (norm_coord_lt_one m s) b)⟩
  refine le_of_eq_of_le (congrArg (‖φ ·‖) (Hol.ext fun x => ?_)) (this (Hol.pull _ _ e.symm f) B fun x l => ?_)
  · simp [Hol.ev_pull (m.mono le_top), Hol.ev_pull (m'.mono le_top)]
  · rw [Hol.ev_pull (m'.mono le_top)]; exact h _ (R x l)

theorem bij (hG : G.IsStd U) (s : ∀ w ∈ (ut U Ω).P.E j, ∃ x : Fin j → (ut U Ω).T, ‖x‖ < 1 ∧ sec x = w) :
    Set.BijOn (fun φ : Hol D →ₐ[ℂ_[p]] Ω => sec (tiltCoordinates U G.D e φ)) {φ | .of φ ∈ spec D} ((ut U Ω).P.E j) := by
  refine ⟨fun φ s => sec_mem (norm_coord_lt_one m s), fun φ a ψ b q => ?_, fun w i => ?_⟩
  · have q := sec_inj hG (norm_coord_lt_one m a) (norm_coord_lt_one m b) q
    have : φ.comp (Hol.pull D G.D e) = ψ.comp (Hol.pull D G.D e) := (existsUnique_flat G.D ((pi_norm_lt_iff one_pos).1 (norm_coord_lt_one (U := U) m b))).unique
      ⟨Hol.mapsTo_pull (m.mono le_top) a, fun i => (flat_pull m (.coord i)).trans (congrFun q i)⟩ ⟨Hol.mapsTo_pull (m.mono le_top) b, fun i => flat_pull m (.coord i)⟩
    exact (AlgHom.cancel_right fun f => ⟨Hol.pull _ _ e.symm f, Hol.ext fun x => by simp [Hol.ev_pull (m.mono le_top), Hol.ev_pull (m'.mono le_top)]⟩).1 this
  obtain ⟨x, l, rfl⟩ := s w i
  obtain ⟨φ, ⟨s, q⟩, -⟩ := existsUnique_flat G.D ((pi_norm_lt_iff one_pos).1 l)
  exact ⟨φ.comp (Hol.pull _ _ e.symm), Hol.mapsTo_pull (m'.mono le_top) s, congrArg sec ((coord_comp_pull m m' φ).trans (funext (by simpa [tiltCoordinates] using q)))⟩

theorem add (hG : G.IsStd U) (φ : Hol (D.prod D) →ₐ[ℂ_[p]] Ω) (s : .of φ ∈ spec (D.prod D)) : sec (tiltCoordinates U G.D e (φ.comp (Hol.pull _ D fun x => x.1 + x.2))) =
    sec (tiltCoordinates U G.D e (φ.comp (Hol.pull _ D Prod.fst))) + sec (tiltCoordinates U G.D e (φ.comp (Hol.pull _ D Prod.snd))) := by
  have a := m.comp (Disc.isMor_fst (E := D))
  have b := m.comp (Disc.isMor_snd (D := D))
  rw [coord_comp_pull m (by simpa [Function.comp_def] using m'.comp (G.add_mor.comp (a.prod b))), coord_comp_pull m Disc.isMor_fst, coord_comp_pull m Disc.isMor_snd]
  simp only [map_add]
  exact sec_add hG a b s

theorem smul (hG : G.IsStd U) {f : K → X → X} (h : ∀ k x, e.symm (k • x) = f k (e.symm x)) (φ : Hol D →ₐ[ℂ_[p]] Ω) (s : .of φ ∈ spec D) (k) :
    sec (tiltCoordinates U G.D e (φ.comp (Hol.pull D D (f k)))) = k • sec (tiltCoordinates U G.D e φ) := by
  rw [show f k = e.symm ∘ (k • ·) ∘ e by ext; simp [h], coord_comp_pull m (m'.comp ((G.smul_mor k).comp m))]
  simpa using sec_smul hG m k s

end

section
variable {N : ℕ} (T : Tower U N) {j : ℕ} (h : j < N) {P : Disc p (Fin (j + 1)) (Fin (j + 1) → (T.G 0 N.zero_le).X)} (hP : ∀ x i, (T.G 0 _).D.T (x i) 0 = P.T x i)
include hP

theorem leg (i) : P.IsMor (T.G 0 _).D (CompletedUnramifiedIntegers p K) (· i) := Fin.forall_fin_one.2 (by simpa only [hP] using Disc.T_mem i)

theorem sec_prod {φ : Hol P →ₐ[ℂ_[p]] Ω} (s : .of φ ∈ spec P) : sec (tiltCoordinates U (T.G j h.le).D (T.prod j h.le) φ) = ∏ i, sec (tiltCoordinates U (T.G 0 N.zero_le).D (· i) φ) :=
  have H := prod_spec T j h.le id (leg T hP)
  (rep (T.isStd j h) H.1 IsAlgClosed.lift).unique (.prod fun i => rep (T.isStd 0 T.pos) (leg T hP i) _) (H.2 _) s

include h in
theorem surj (w) (m : w ∈ (ut U Ω).P.E (j + 1)) : ∃ x : Fin (j + 1) → (ut U Ω).T, ‖x‖ < 1 ∧ sec x = w := by
  obtain ⟨y, k, rfl⟩ := factor _ m
  choose x l e using fun i => sec_surj (T.isStd 0 T.pos) (k i)
  obtain ⟨φ, ⟨s, q⟩, -⟩ := existsUnique_flat P fun i => (norm_le_pi_norm _ 0).trans_lt (l i)
  refine ⟨_, norm_coord_lt_one (prod_spec T j h.le id (leg T hP)).1 s, (sec_prod T h hP s).trans (Finset.prod_congr rfl fun i _ => ?_)⟩
  exact (congrArg sec (funext (Fin.forall_fin_one.2 (by simpa only [tiltCoordinates, co, hP] using q i)))).trans (e i)

end
end ArtinSoluble.L.BerkovichSpaces.Far.CoverSections
