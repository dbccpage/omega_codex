import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusCohomology.Classes
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.AnnulusCohomology.TeichmullerIdempotents
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.TwistFamilies.BoundaryValueHypotheses
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.ExponentialFunctoriality
noncomputable section
namespace ArtinSoluble.X.CohomologyInFamilies.AnnulusCohomology
open Filter Topology ArtinSoluble.P
open PadicHodge (Qp Γ tm)
open ArtinGalois.AinfAnnulus (AnnulusBaseChange ιQ PolynomialVariableImage IsLayer cyclotomicTwistAtLevel ρU)
open ArtinGaloisProofs.WeightLogAdditivity (RootOfUnityInTilt)
open scoped Matrix Polynomial
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {d f n : ℕ} [NeZero f] {J O : Type} [Fintype J] [CommRing O]

section
variable (H) (ρ : Γ p → Module.End (Qp p) (Fin d → Qp p)) (n) (t : Qp p) (c : J → Γ p → Fin d → Qp p) (y : ZMod f → J → Γ p → Fin d → Qp p)

structure At (a : J → Qp p) (w : Fin d → Qp p) : Prop where
  mem_c : ∀ j, c j ∈ P.Z1 H ρ
  mem : ∀ ν j, y ν j ∈ P.Z1 H ρ
  sum : ∀ j, ∑ ν, y ν j - t • c j ∈ P.B1 H ρ
  ker : ∀ ν, (∀ g ∈ H, (∑ j, a j • y ν j) g = ρ g w - w) → ∑ j, a j • c j ∈ Fn.hod true H ρ (idem p f (ν + n))
  im : ∀ ν, (∑ j, a j • c j ∈ Fn.hod false H ρ (idem p f (ν + n)) ∨ ∃ i, ∀ g ∈ H, (y ν i - ∑ j, a j • c j) g = ρ g w - w) → ∀ μ ≠ ν, ∑ j, a j • y μ j ∈ P.B1 H ρ

variable {H ρ n t c y}

theorem parts_of (hH : IsExt f H) (h : ∀ a w, At H n ρ t c y a w) : Parts H ρ n t c y := by
  refine ⟨(h 0 0).1, (h 0 0).2, (h 0 0).3, fun a ν x _ m ⟨w, e⟩ => (Submodule.sub_mem_iff_left _ ((h a w).ker ν e)).1 (Fn.coboundaries_le_hodge (NeZero.pos f) hH m), ?_⟩
  rintro a ν x - m (k | ⟨j, rfl⟩)
  exacts [(h a 0).im ν (.inl (((Fn.hod false H ρ _).sub_mem_iff_right k).1 (Fn.coboundaries_le_hodge (NeZero.pos f) hH m))), m.elim fun w e => (h a w).im ν (.inr ⟨j, e⟩)]
end

variable [Algebra ℤ_[p][X] O] {z : Roots p} {ι : O →+* Qp p} (L : IsLayer p O f n z ι) (r : RootOfUnityInTilt p f) (hH : IsExt f H)
  {τ : Γ p → Matrix (Fin d) (Fin d) O} {θ : Γ p → O} {F G : O[X]}

def gen : Inv H := ⟨tm r.y, fun g m => (WittVector.map_teichmuller p (PadicHodge.σF g) r.y).trans (congrArg _ (y_fix r (hH.2 g m)))⟩

theorem ρU_comp (g v) : ρU p O n ι τ g (ι ∘ v) = ι ∘ (cyclotomicTwistAtLevel p O n g • τ g *ᵥ v) := by rw [← Matrix.smul_mulVec, comp_mulVec, map_smul_matrix₂]; rfl

include L

theorem eval_eq (h : ∀ μ, F.eval₂ ι (cj r μ) = G.eval₂ ι (cj r μ)) : F.eval₂ (ιQ p O) (sH p O (tm r.y)) = G.eval₂ (ιQ p O) (sH p O (tm r.y)) :=
  eval_congr r ((algebraMap ℤ_[p][X] O).comp Polynomial.C) L.inj L.zp _ _ sH_algebraMap_padicInt h

theorem smul_eq (h : ∀ μ, F.eval₂ ι (cj r μ) = G.eval₂ ι (cj r μ)) (c) : F • cl τ θ (gen r hH) c = G • cl τ θ (gen r hH) c := by
  rw [← sub_eq_zero, ← sub_smul, cl_zero]
  have := (cl_zero (gen r hH)).1 (zero_smul O[X] (cl τ θ _ c))
  simp only [gen] at this ⊢
  rwa [eval_eq L r (G := 0) (by simp [Polynomial.eval₂_sub, h])]

theorem proj_eq {ν} (h : ∀ μ, F.eval₂ ι (cj r μ) = if μ = ν then 1 else 0) : proj p O f n ι (ν + n) = (r.N * F).eval₂ (ιQ p O) (sH p O (tm r.y)) := by
  obtain ⟨ω, e⟩ := L.roots r.ω (N_eq r ▸ r.prim.pow_eq_one)
  have s : {z : O × PadicHodge.Fl p | z.2 ^ (p ^ f - 1) = 1 ∧ ((z.2.untilt : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = ((ι z.1 : Qp p) : ℂ_[p])} = (fun j => (ω ^ j, r.y ^ j)) '' (Finset.range r.N : Set ℕ) :=
    Set.ext fun z => (Set.ext_iff.1 (ArtinGaloisProofs.WeightLogAdditivity.roots_set r) (ι z.1, z.2)).trans (by simp [Prod.ext_iff, ← L.inj.eq_iff, e])
  have it (n : ℕ) (x : PadicHodge.Fl p) : (⇑(PadicHodge.φA (p := p)))^[n] (tm x) = tm x ^ p ^ n := by
    rw [← map_pow, ← congrFun (pow_iterate p n) x]; exact (Function.Semiconj.iterate_right (fun x => (PadicHodge.frobenius_teichmuller_ainf x).symm) n x).symm
  rw [proj, s, finsum_mem_image fun i a j b e => r.hy.injOn_pow a b (congrArg Prod.snd e), finsum_mem_coe_finset,
    eval_eq L r (G := (pol p ω (ν + n : ZMod f)).comp (.X ^ p ^ n)) fun μ => ?_] <;> rw [Polynomial.eval₂_comp, Polynomial.eval₂_X_pow]
  · rw [eval_pol, N_eq r]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [it, ← sH_apply, ← RingHom.map_pow (sH p O), ← RingHom.map_pow (sH p O), pow_right_comm (tm r.y), ← map_pow (WittVector.teichmuller p) r.y]
  · rw [conjugateRoot_pow, idempotentPolynomial_eval_conjugateRoot r e, Polynomial.eval₂_mul, h]; simp

theorem mem_cocycles_of_mem_twistedCocycles (lt : ‖ι (PolynomialVariableImage p O)‖ < 1) {c} (h : c ∈ twistedCocycles₃ H τ (cyclotomicTwistAtLevel p O n) (PolynomialVariableImage p O)) : up ι c ∈ P.Z1 H (ρU p O n ι τ) := by
  refine ⟨(up_mem_cocycles ι h).mul, fun φ => φ.continuous_on_pi.comp_continuousOn (continuousOn_pi.2 fun i g m => Metric.tendsto_nhds.2 fun e e0 => ?_)⟩
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one e0 lt
  filter_upwards [h.cts i k g m] with a b
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at b
  exact (dist_le ι L.ball b).trans_lt l

theorem at_up_integers (h7 : 7 ≤ p) (n0 : 0 < n) (fin : IsRingOfIntegers ι) (lt : ‖ι (PolynomialVariableImage p O)‖ < 1) (mat : IsMat (.span {PolynomialVariableImage p O}) H τ) {t : O} {m : ℕ} (dvd : t ∣ p ^ m)
    (hθ : θ = cyclotomicTwistAtLevel p O n) {t' : O} (iso : Iso τ θ (gen r hH) t') (t0 : ι t' ≠ 0) {F : ZMod f → O[X]} (hF : ∀ ν μ, (F ν).eval₂ ι (cj r μ) = if μ = ν then 1 else 0)
    {c : J → Γ p → Fin d → O} {y : ZMod f → J → Γ p → Fin d → O} (hc : ∀ j, c j ∈ twistedCocycles₃ H τ θ (PolynomialVariableImage p O)) (hy : ∀ ν j, y ν j ∈ twistedCocycles₃ H τ θ (PolynomialVariableImage p O))
    (rel : ∀ ν j, (t • F ν) • cl τ θ (gen r hH) (c j) = cl τ θ (gen r hH) (y ν j)) {a : J → Qp p} {w : Fin d → Qp p} {s : O} (s0 : ι s ≠ 0)
    (ha : ∀ j, ∃ b, ι b = ι s * a j) (hw : ∀ i, ∃ v, ι v = ι s * w i) :
    At H n (ofMatrix fun g => ι (θ g) • (τ g).map ι) (ι t) (fun j => up ι (c j)) (fun ν j => up ι (y ν j)) a w := by
  subst hθ
  change At H n (ρU p O n ι τ) ..
  choose b hb using ha
  choose v hv using hw
  have p0 (k : ℕ) : ι (p ^ k) ≠ 0 := by simp [NeZero.ne p]
  have inj {u} (z : u ∈ twistedCocycles₃ H τ (cyclotomicTwistAtLevel p O n) (PolynomialVariableImage p O)) (k : ℕ) (h : (p ^ k : O) • cl τ (cyclotomicTwistAtLevel p O n) (gen r hH) u = 0) : up ι u ∈ P.B1 H (ρU p O n ι τ) := by
    obtain ⟨w, e⟩ := iso.inj _ (Submodule.smul_mem _ (p ^ k : O) z) (by rwa [LinearMap.map_smul])
    rw [← Submodule.smul_mem_iff _ (p0 k), ← Submodule.smul_mem_iff _ t0, ← LinearMap.map_smulₛₗ, ← LinearMap.map_smulₛₗ]
    exact ⟨ι ∘ w, fun g m => by rw [ρU_comp, ← map_comp_sub, ← e g m]; rfl⟩
  have cob {u x} (e : up ι u = ι s • x) (h : ∀ g ∈ H, x g = ρU p O n ι τ g w - w) : cl τ (cyclotomicTwistAtLevel p O n) (gen r hH) u = 0 :=
    cl_cob _ (w := v) fun g m => L.inj.comp_left <| (congrFun e g).trans <| by
      dsimp only; rw [map_comp_sub, ← ρU_comp, show ι ∘ v = ι s • w from funext hv, LinearMap.map_smul, Pi.smul_apply, h g m, smul_sub]
  have lin (u : J → Γ p → Fin d → O) : up ι (∑ j, b j • u j) = ι s • ∑ j, a j • up ι (u j) := by simp only [map_sum, LinearMap.map_smulₛₗ, hb, Finset.smul_sum, mul_smul]
  have rel' (ν) : cl τ (cyclotomicTwistAtLevel p O n) (gen r hH) (∑ j, b j • y ν j) = t • F ν • cl τ (cyclotomicTwistAtLevel p O n) (gen r hH) (∑ j, b j • c j) := by
    rw [← smul_assoc, map_sum, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [LinearMap.map_smul, LinearMap.map_smul, ← rel, smul_comm]
  have null (ν u) : Null p O f n ι H τ (ν + n) u ↔ ∃ k : ℕ, (p ^ k : O) • F ν • cl τ (cyclotomicTwistAtLevel p O n) (gen r hH) u = 0 := exists_congr fun k => by
    have un := (N_unit r).map (Polynomial.C.comp ((algebraMap ℤ_[p][X] O).comp Polynomial.C))
    rw [map_natCast] at un
    rw [← un.smul_eq_zero, smul_comm, smul_smul, ← smul_assoc, cl_zero, proj_eq L r (hF ν), Polynomial.eval₂_smul, RingHom.map_pow, map_natCast]
    exact exists_congr fun _ => forall₂_congr fun _ _ => Eq.congr_left (funext fun _ => (mul_assoc ..).symm)
  have five (ν : ZMod f) := annulusCohomology_null p h7 (NeZero.pos f) n0 L fin hH mat.one mat.mul (fun k g m => eventually_all.2 fun i => eventually_all.2 fun j => mat.cts i j k g m)
    (ν + n) ((isCocycle_iff_mem_twistedCocycles (ρ := ArtinGalois.AinfAnnulus.twistedMatrixAction p O τ (cyclotomicTwistAtLevel p O n)) fun _ _ _ => rfl).2 (Submodule.sum_smul_mem (t := .univ) _ b fun j _ => hc j))
  refine ⟨fun j => mem_cocycles_of_mem_twistedCocycles L lt (hc j), fun ν j => mem_cocycles_of_mem_twistedCocycles L lt (hy ν j), fun j => ?_, fun ν h => ?_, fun ν h μ ne => ?_⟩
  · rw [← map_sum, ← LinearMap.map_smulₛₗ, ← map_sub]
    refine inj (sub_mem (sum_mem fun ν _ => hy ν j) (Submodule.smul_mem _ _ (hc j))) 0 (smul_eq_zero_of_right _ ?_)
    simp only [map_sub, map_sum, LinearMap.map_smul, ← rel]
    rw [← Finset.sum_smul, smul_eq L r hH (G := t • 1) (by simp [Polynomial.eval₂_finset_sum, hF]), smul_one_smul, sub_self]
  · rw [← Submodule.smul_mem_iff _ s0, ← lin]
    obtain ⟨q, e⟩ := dvd
    exact (five ν).1 ((null _ _).2 ⟨m, by rw [e, mul_comm, mul_smul, ← rel', cob (lin _) h, smul_zero]⟩)
  rw [← Submodule.smul_mem_iff _ s0, ← lin] at h ⊢
  suffices ∃ k : ℕ, (p ^ k : O) • F μ • cl τ (cyclotomicTwistAtLevel p O n) (gen r hH) (∑ j, b j • c j) = 0 from this.elim fun k e =>
    inj (Submodule.sum_smul_mem _ b fun j _ => hy μ j) k (by rw [rel', smul_comm, e, smul_zero])
  obtain h | ⟨i, h⟩ := h
  · exact (null _ _).1 ((five μ).2 (ν + n) (by simpa using ne.symm) h)
  have := cob (u := s • y ν i - ∑ j, b j • c j) (by rw [map_sub, lin, LinearMap.map_smulₛₗ, smul_sub]) h
  rw [map_sub, sub_eq_zero, LinearMap.map_smul, ← rel, ← smul_assoc] at this
  exact ⟨0, by rw [← this, smul_smul (F μ), smul_eq L r hH (G := 0) (by simp [hF, ne, ne.symm]), zero_smul, smul_zero]⟩

end ArtinSoluble.X.CohomologyInFamilies.AnnulusCohomology
