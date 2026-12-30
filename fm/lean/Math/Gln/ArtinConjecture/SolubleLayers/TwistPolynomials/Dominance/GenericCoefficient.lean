import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.GaussGenericCharacters
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.MeasureFormulaKey
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Congruences
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : Place p} {S W Q F : Set (Place p)} {g : 𝔾 p}
  {R : Subalgebra C.X.Λ C.O} {B T ι σ : Type} [CommRing B] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T]
  {χ χ₀ ψ η : C.UnitValuedFunctions} {γ : 𝔾 p → T} {ρ θ : T →* C.Oˣ} {j : Iwasawa R T →+* C.O} {w : ι → Place p}

theorem sys_through (r : C.Reg L χ) {b f} (h : C.IsPoint L b S χ f) (d : Distinct L w) (t : ∀ i, C.Through L χ (w i)) (hS : ∀ i, w i ∉ S) (e) :
    (C.I.sys e b L r.reached.le_K).Through S (fun i => C.mark L (w i)) f.toRingHom := Calc.through h r.reached r.nondeg d t hS e

theorem line_notMem (l : Line D v) : v ∉ D.pR := fun h => h.elim l.deep.1.not_mem_pPlaces l.notMem

theorem xi_eq (C : Ctx D) (k g) : ∃ a, C.xi k g = C.red (algebraMap C.X.Λ _ a) :=
  (Ideal.Quotient.mk_surjective (C.X.axis₀ (D.θ₀ (D.ξ k g)))).imp fun _ e => congrArg C.bar e.symm

theorem ram_primeSet (h : C.IsChar' L χ) : IsPrimeSet L {v | ¬ C.Unr L χ v} := by
  rcases h with h | ⟨rfl, h⟩
  · exact ⟨Mul.stable h.map_mul, h.bdd⟩
  have e : ∀ v, C.Unr D.K χ v ↔ C.Unr D.K (χ * C.om) v := fun v => forall₃_congr fun g i l => by
    simp [Ctx.om, (D.mem_Kω.1 (D.K1_le_Kω (D.K1_unram v ⟨i, D.K_le_F l⟩))).2]
  simp only [e]; exact ⟨Mul.stable h.map_mul, h.bdd⟩

def EulerUnit (L : LimitField p) (i : C.O →+* B) (χ : C.UnitValuedFunctions) (v : Place p) : Prop :=
  ∀ (hL : Reached D L) b S f, C.IsPoint L b S χ f → v ∉ S → ∀ φ, v.IsFrob L φ → ∀ e, IsUnit (i (f ((C.I.sys e b L hL.le_K).euler S v φ)))

theorem EulerUnit.of_moves {i : C.O →+* B} (m : C.Moves L χ v) : EulerUnit L i χ v := fun hL _ _ _ h n _ f e => (h.isUnit_euler hL n m f e).map i

theorem unit_of_euler {i : C.O →+* B} (r : C.Reg L χ) {b f} (h : C.IsPoint L b S χ f) (u : ∀ v, ¬ C.Unr L χ v → v ∈ S)
    (m : ∀ v ∈ S, v ∉ D.pR → C.Unr L χ v → EulerUnit L i χ v) (e) : IsUnit (i (f (C.I.Θ e b L S))) := by
  obtain ⟨f₀, h0⟩ := h.exists_level ((D.isGoodModulus_basePlaces.toIsLevel.mono r.reached.le_K).union (ram_primeSet r.isChar'))
    (fun _ m => .inl (.inr m)) fun v => Not.imp_symm .inr
  have k : D.pR ∪ {v | ¬ C.Unr L χ v} ⊆ S := Set.union_subset (Set.union_subset h.level.pPlaces_subset h.R_subset) u
  have : System.lower L.toSubgroup C.X.Λ k (C.I.Θ e b L S) = _ := (sys_through r h0 (w := Empty.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) e).normRel.lower_meas h.level k
  rw [(h.unique (b' := b) (f' := f₀.comp (System.lower L.toSubgroup C.X.Λ k))
    ⟨h.level, h.R_subset, h.branch, h0.small.imp fun _ s => ⟨s.1, fun _ => s.2 _⟩, fun g hg => by simpa using h0.eq g hg⟩).2, AlgHom.comp_apply, this, map_mul, map_mul]
  exact (System.isUnit_eul _ (i.comp f₀.toRingHom) fun v hv φ hφ => m v hv.1 (fun x => hv.2 (.inl x)) (by_contra fun x => hv.2 (.inr x)) r.reached _ _ _ h0 hv.2 φ hφ e).mul
    ((r.isUnit h0 (fun v s n u => (s.resolve_left n u).elim) e).map i)

variable (L γ j θ ρ χ₀ ψ χ) in
structure Above : Prop where
  hom : Hom L γ
  gauss : C.Gauss R (fun t => θ t) j
  small : HasSmallValues ρ
  mem : ∀ g ∈ L, (χ₀ g : C.O) ∈ R
  up : ∀ g ∈ L, ψ g = χ₀ g * θ (γ g)
  down : ∀ g ∈ L, χ g = χ₀ g * ρ (γ g)

namespace Above
variable (h : Above L χ χ₀ ψ γ ρ θ j)
include h
theorem agree (hg : g ∈ L) (e : γ g = 1) : ψ g = χ g := by simp [h.up g hg, h.down g hg, e]

theorem ext (le : L' ≤ L) (m : ∀ g ∈ L', (η g : C.O) ∈ R) : Above L' (χ * η) (χ₀ * η) (ψ * η) γ ρ θ j :=
  ⟨h.hom.mono le, h.gauss, h.small, fun g hg => mul_mem (h.mem g (le hg)) (m g hg), fun g hg => by simp [h.up g (le hg), mul_right_comm],
    fun g hg => by simp [h.down g (le hg), mul_right_comm]⟩

theorem moves (m : ¬ Triv L γ v.D ∨ C.Moves L χ v) : C.Moves L ψ v := by
  have key : ∀ g ∈ L, ∀ k, C.red (ψ g) * C.xi k g = 1 → γ g = 1 := fun g hg k e => by
    obtain ⟨a, ha⟩ := xi_eq C k g
    exact gauss_eq_one h.gauss (mul_mem (h.mem g hg) (R.algebraMap_mem a)) (by rw [← e, ha, h.up g hg]; simp [mul_right_comm])
  rcases m with m | ⟨g, d, l, k1, m⟩
  · simp only [Triv, not_forall] at m
    obtain ⟨g, d, l, ne⟩ := m
    obtain ⟨n, n0, hn⟩ := exists_pow_mem (L ⊓ D.K1) g
    exact ⟨g ^ n, pow_mem d n, hn.1, hn.2, fun k e => ne ((pow_eq_one_iff_left n0).1 ((h.hom.mul.pow l n).symm.trans (key _ hn.1 k e)))⟩
  · exact ⟨g, d, l, k1, fun k e => m k (by rwa [← h.agree l (key g l k e)])⟩

theorem nondeg : C.Nondeg L χ → C.Nondeg L ψ := by
  rintro ⟨g, l, k1, ep, n⟩
  choose a ha using fun k => xi_eq C k g
  refine ⟨g, l, k1, ep, fun e => n ?_⟩
  have : γ g ^ p = 1 := gauss_eq_one h.gauss (mul_mem (pow_mem (h.mem g l) p) (R.algebraMap_mem (∏ k, a k))) (by
    rw [← e, h.up g l]; simp [ha, Finset.prod_mul_distrib]; ring)
  rwa [← h.agree l ((pow_eq_one_iff_left (NeZero.ne p)).1 this)]

theorem through (hL : L ≤ D.K) (t : C.Through L χ v) (e : Triv L γ v.D) : C.Through L ψ v :=
  have f := (Ctx.mark_isDeep (C := C) hL t.line t.unram).isFrob
  ⟨t.line, t.unram, fun g i l => (h.agree l (e g (v.I_le_D i) l)).trans (t.unr g i l), by rw [h.agree f.mem (e _ f.mem_D f.mem), t.eq]⟩

theorem level (r : C.Reg L χ) : ∃ b S f, C.IsPoint L b S χ f ∧ ∀ v, v ∈ S ↔ v ∈ D.pR ∨ ¬ C.Unr L χ v ∨ ¬ Triv L γ v.I := by
  obtain ⟨b, S, f, hf, -⟩ := r.unit
  obtain ⟨f', hf'⟩ := hf.exists_level ((D.isGoodModulus_basePlaces.toIsLevel.mono r.reached.le_K).union ((ram_primeSet r.isChar').union ⟨h.hom.mul.stable, h.hom.bdd⟩))
    (fun _ m => .inl (.inr m)) fun v => Not.imp_symm fun n => .inr (.inl n)
  exact ⟨b, _, f', hf', fun _ => .rfl⟩

theorem reg (r : C.Reg L χ) (m : ∀ v ∉ D.pR, Triv L γ v.I ∨ C.Moves L χ v) : C.Reg L ψ := by
  obtain ⟨b, S, f, hf, hS⟩ := h.level r
  obtain ⟨Φ, -, -, pt⟩ := exists_lift hf h.hom (fun v => by rw [hS]; tauto) h.small h.down h.gauss.base h.mem
  obtain ⟨k, hk⟩ := h.small.ev h.gauss.base
  obtain ⟨f₁, h1, e1⟩ := pt hk h.down
  obtain ⟨f₂, h2, e2⟩ := pt (gauss_ev h.gauss) h.up
  refine ⟨r.reached, h.nondeg r.nondeg, b, S, f₂, h2, fun e => ?_⟩
  rw [e2]; apply gauss_isUnit h.gauss hk; rw [← e1]
  exact r.isUnit h1 (fun v s n u => (m v n).resolve_left ((((hS v).1 s).resolve_left n).neg_resolve_left u)) e

theorem item [Fintype ι] [DecidableEq ι] (r : C.Reg L χ) (r' : C.Reg L ψ) (d : Distinct L w) (th : ∀ i, C.Through L χ (w i)) (Z : Finset ι)
    (keep : ∀ i ∉ Z, Triv L γ (w i).D) (i : C.O →+* B) (m : ∀ v ∉ D.pR, Triv L γ v.I ∨ (∃ i, v ∈ (w i).prime L) ∨ EulerUnit L i χ v)
    {k} (hk : IsSmallEvaluation R ρ k) (F : Iwasawa R T →+* PowerSeries B) (FA : ∀ a, F (algebraMap R _ a) = .C (i a))
    (F0 : ∀ x, PowerSeries.constantCoeff (F x) = i (k x)) {t : ι → B} (ht : ∀ z ∉ Z, t z = 0)
    (arc : ∀ z ∈ Z, ρ = 1 ∧ ¬ Triv L γ (w z).I ∧ 1 - F (of R (γ (C.mark L (w z)).φ)) ∈ nonZeroDivisors _ ∧
      ∃ x, F (of R (γ (C.τ (w z)))) - 1 = (1 - F (of R (γ (C.mark L (w z)).φ))) * x ∧ PowerSeries.constantCoeff x = t z)
    {e} (den : IsUnit (ev (C.P L i χ w e) t)) {J} (dj : Disjoint J Z) : (C.A L ψ w e J, slope (C.P L i χ w e) t J) ∈ tends j F := by
  have hL := r.reached.le_K
  obtain ⟨b, S, f, hf, hS⟩ := h.level r
  obtain ⟨Φ, ΦA, Φg, pt⟩ := exists_lift hf h.hom (fun v => Not.imp_symm fun n => (hS v).2 (.inr (.inr n))) h.small h.down h.gauss.base h.mem
  obtain ⟨f₁, h1, e1⟩ := pt hk h.down
  obtain ⟨f₂, h2, e2⟩ := pt (gauss_ev h.gauss) h.up
  have sub : D.pR ⊆ S \ ⋃ i, (w i).prime L := Set.subset_diff.2 ⟨fun v m => (hS v).2 (.inl m),
    Set.disjoint_iUnion_right.2 fun i => System.disjoint_prime (D.isGoodModulus_basePlaces.stable.mono hL) (line_notMem (th i).line)⟩
  have ram : ∀ v, ¬ C.Unr L χ v → v ∈ S \ ⋃ i, (w i).prime L := fun v n => ⟨(hS v).2 (.inr (.inl n)), fun m => by
    obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.1 m
    exact n ((th i).smul hL r.isChar' hg).unr⟩
  obtain ⟨f₀, h0⟩ := hf.exists_level (S' := S \ ⋃ i, (w i).prime L) ⟨hf.level.toIsPrimeSet.diff (System.isPrimeSet_iUnion w).stable, fun _ m => sub (.inl m)⟩
    (fun _ m => sub (.inr m)) fun v => Not.imp_symm (ram v)
  have e0 : ∀ x, f₀ (System.lower L.toSubgroup C.X.Λ Set.diff_subset x) = k (Φ x) := fun x => by
    rw [← e1, (h1.unique (b' := b) (f' := f₀.comp (System.lower L.toSubgroup C.X.Λ Set.diff_subset))
      ⟨hf.level, hf.R_subset, hf.branch, h0.small.imp fun _ s => ⟨s.1, fun _ => s.2 _⟩, fun g hg => by simpa using h0.eq g hg⟩).2]; rfl
  have n0 : ∀ i, w i ∉ S \ ⋃ i, (w i).prime L := fun i m => m.2 (Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩)
  have n2 : ∀ i : {i // i ∉ Z}, w i ∉ S := fun i m => (((hS _).1 m).resolve_left (line_notMem (th i).line)).neg_resolve_left (th i).unr
    fun g m => keep i i.2 g (Place.I_le_D _ m)
  have d2 : Distinct L (w ∘ (Subtype.val : {i // i ∉ Z} → ι)) := fun _ _ m => Subtype.ext (d _ _ m)
  have t2 := fun i : {i // i ∉ Z} => h.through hL (th i) (keep i i.2)
  obtain ⟨N, M, y, a1, a2, a3, a4⟩ := key (Z := Z) (S := S \ ⋃ i, (w i).prime L) Set.diff_subset (Set.subset_diff_union _ _) (Q := fun i => C.mark L (w i))
    i (unit_of_euler r h0 ram (fun v s n u => ((m v n).resolve_left ((((hS v).1 s.1).resolve_left n).neg_resolve_left u)).resolve_left (mt Set.mem_iUnion.2 s.2)) e)
    (r'.A_empty w e) (sys_through r h0 d th n0 e) (sys_through r' h2 d2 t2 n2 e) ((r.isKurihara_iff h0 d th n0 e _).2 fun _ => rfl)
    ((r'.isKurihara_iff h2 d2 t2 n2 e fun J => f₂ (C.I.Θ e b L S) * C.A L ψ w e (J.image Subtype.val)).2 fun _ => by rw [Ctx.A_comp]; rfl)
    (fun x (u : IsUnit (f₀ _)) => show IsUnit (f₂ x) by rw [e0] at u; rw [e2]; exact gauss_isUnit h.gauss hk u)
    (F.comp Φ) (fun x => (F0 _).trans (congrArg i (e0 x).symm)) (fun a => by simp [ΦA, FA]) ht (fun z hz => by
      obtain ⟨rfl, -, nz, x, hx, x0⟩ := arc z hz
      have dp := Ctx.mark_isDeep (C := C) hL (th z).line (th z).unram
      have val : ∀ g ∈ L, F (Φ (of _ (cl L S g))) = .C (i (f₀ (of _ (cl L.toSubgroup _ g)))) * F (of R (γ g)) := fun g hg => by
        obtain ⟨a, ha⟩ := Φg g hg
        rw [← System.lower_of Set.diff_subset, e0, ha]; simp [FA, hk.alg, hk.eq]
      refine ⟨_, x, nz, (val _ dp.isFrob.mem).trans (by simp), ?_, x0⟩
      rw [← hx, map_sub, RingHom.comp_apply, val _ dp.isTau.1.2, System.cl_tau dp (n0 z)]; simp [Ctx.mark]) den dj
  exact ⟨Φ N, Φ M, y, a1, by rw [← e2, ← e2]; exact a2, a3, a4⟩
end Above
end ArtinSoluble.G.CharacterDominance
