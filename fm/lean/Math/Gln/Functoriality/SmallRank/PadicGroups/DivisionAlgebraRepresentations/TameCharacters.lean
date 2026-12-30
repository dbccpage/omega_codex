import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.SupercuspidalConjugation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.TameGenerator

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
section
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)}
theorem HasChar.iso (h : IsIsomorphicRep σ σ') {g a} (c : HasChar σ g a) : HasChar σ' g a := by
  obtain ⟨e, h⟩ := h
  simpa using c.tr (.refl _) (.refl ℂ) e.toAddEquiv (fun z y => e.map_smul z y)
    (.of_forall fun k y => (h k y).symm) (c := 1) (g' := g) fun y => by rw [one_smul]; exact (h g y).symm
theorem HasChar.tw {g a} (c : HasChar σ g a) (z : ℂ) : HasChar (σ.tw z) g ((‖g.val.det‖ : ℂ) ^ z * a) := by
  refine c.tr (σ' := σ.tw z) (.refl _) (.refl ℂ) (.refl σ.Y) (fun _ _ => rfl) ?_ fun _ => rfl
  filter_upwards [SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _)] with k hk y
  change (‖k.val.det‖ : ℂ) ^ z • σ.π k y = σ.π k y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup hk]; simp
theorem HasChar.aut {s} (h : IsConjugateRep s σ σ') {g a} (c : HasChar σ g a) : HasChar σ' g (s a) := by
  obtain ⟨e, h1, h⟩ := h
  simpa using c.tr (.refl _) s e h1 (.of_forall fun k y => (h k y).symm) (c := 1) (g' := g)
    fun y => by rw [one_smul]; exact (h g y).symm
theorem HasChar.cc {ω} (h : IsLocalCentralCharacter σ ω) (u) {g a} (c : HasChar σ g a) :
    HasChar σ (Matrix.GeneralLinearGroup.scalar (Fin n) u * g) (ω u * a) :=
  c.tr (.refl _) (.refl ℂ) (.refl σ.Y) (fun _ _ => rfl) (.of_forall fun _ _ => rfl) fun y => by
    rw [map_mul, h u]; rfl
end

namespace LF
variable (A : LF) {x : Pt} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) x.v)}
include A
theorem parameterFunction_eq_character_of_exponent_zero {φ : WeilDeligneTheory.Par x} (h : ∀ a ∈ φ, a.1.2 = 0) (t g) : Z x φ t g = chP x φ g := by
  rw [parameterCharacter_eq_invariant A.w]
  refine (Z_apply x φ _ _).trans (Eq.trans ?_ (Z_apply x φ _ _).symm)
  exact congrArg _ (Multiset.map_congr rfl fun a ha => by simp only [TwistedIrreducibleInvariant]; rw [h a ha]; simp)
theorem ch1 {φ : WeilDeligneTheory.Par x} {a s} (h : φ = {((a, 0), s)}) (g) : chP x φ g = a.1 g * nrm x.k x.P s g := by
  rw [parameterCharacter_eq_invariant A.w, Z1 h]; simp
theorem mem_I {g : x.W} : g ∈ (dg A.w x).ker ↔ (g : G) ∈ LocalInertiaGroup x.k x.P := (A.w.ker x g g.2).1
theorem isUnramifiedTwist_of_eq_on_inertia (G : σ.Good) (G' : σ'.Good) (h : ∀ a ∈ rec' x _ σ, a.1.2 = 0)
    (h' : ∀ a ∈ rec' x _ σ', a.1.2 = 0) (ρ' : x.W →* Mat n ℂ) (s' : Smooth ρ') (i' : Irred ρ')
    (e' : ch ρ' = chP x (rec' x _ σ'))
    (e : ∀ g ∈ LocalInertiaGroup x.k x.P, chP x (rec' x _ σ) g = chP x (rec' x _ σ') g) : IsUnramifiedTwist σ σ' := by
  obtain ⟨m, ρ, s, -, hρ⟩ := isSmoothCharacterBounded_sum A.w (((rec' x _ σ : Multiset (IrrF x × ℝ))).map fun a => (a.1.1, a.2))
  have hρ' : ch ρ = chP x (rec' x _ σ) := funext fun g => by
    rw [← hρ, ← A.parameterFunction_eq_character_of_exponent_zero h 1, multiset_map_sum_apply₃, Multiset.map_map]
    refine Eq.trans ?_ (Z_apply x _ _ _).symm
    exact congrArg _ (Multiset.map_congr rfl fun a ha => by simp only [TwistedIrreducibleInvariant]; rw [h a ha]; simp)
  have t : ∀ g : x.W, (g : CharactersWithLocalConditions.G) ∈ LocalInertiaGroup x.k x.P → (ρ g).trace = (ρ' g).trace := fun g hg => by
    have := e g hg
    rwa [← hρ', ← e', ch, ch, subgroupExtendByZero_coe, subgroupExtendByZero_coe] at this
  obtain rfl : m = n := by simpa using t 1 (one_mem _)
  obtain ⟨N, a, b⟩ := s
  obtain ⟨N', a', b'⟩ := s'
  obtain ⟨M, c1, c2, c3, c4⟩ := exists_normal_gal_le_gal a a'
  have := gal_fi c1
  obtain ⟨X, x0, hX⟩ := hom_ne i'.1 ((Gal M).subgroupOf x.W |>.subgroupOf (dg A.w x).ker)
    (ρ'.comp (Subgroup.subtype _)) (ρ.comp (Subgroup.subtype _)) (fun u hu => b' _ (A.mem_I.1 u.2) (c4 hu))
    (fun u hu => b _ (A.mem_I.1 u.2) (c3 hu)) (funext fun g => t _ (A.mem_I.1 g.2))
  obtain ⟨p1, p2, -⟩ := A.w.phi x
  obtain ⟨c, c0, hc⟩ := cliff (dg A.w x) ⟨_, p1⟩⁻¹ (by
    rw [map_inv]; change (Multiplicative.ofAdd (deg _ _ (Phi _ _)))⁻¹ = _; rw [p2]; rfl) ρ' ρ i'
    ⟨X, x0, fun g hg => hX ⟨g, hg⟩⟩
  obtain ⟨z, hz⟩ := A.ex_nrm x c0
  refine (A.UT_iff_exists_Z_eq_mul_nrm G G').2 ⟨z, fun t g => ?_⟩
  rw [A.parameterFunction_eq_character_of_exponent_zero h, A.parameterFunction_eq_character_of_exponent_zero h', ← hρ', ← e', ch, ch]
  by_cases hg : g ∈ x.W
  · rw [subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ hg, hc, hz, mul_comm]; rfl
  · simp [subgroupExtendByZero_of_not_mem _ hg]
theorem aut (H : HenniartGaloisEquivariance) (hn : 0 < n) (G : σ.Good) (h : ∃ a s, rec' x _ σ = {((a, 0), s)}) (s : ℂ ≃+* ℂ) :
    EssSq (cjR s σ) ∧ ∀ g ∈ LocalInertiaGroup x.k x.P, chP x (rec' x _ (cjR s σ)) g = s (chP x (rec' x _ σ) g) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have c := ((A.isRec x).sc _ _ this G).2 h
  have G' := good_aut (isConjugateRep_conjugate s σ) G
  obtain ⟨a, t, e⟩ := ((A.isRec x).sc _ _ this G').1 (supercuspidal_of_isConjugateRep (isConjugateRep_conjugate s σ) c)
  refine ⟨(A.ess hn).2 ⟨G', _, e⟩, fun g hg => ?_⟩
  simpa [A.parameterCharacter_rec_twist G, A.parameterCharacter_rec_twist G', nrm_I A.w x _ hg] using H x n s σ _ _ _ hn G c (isConjugateRep_conjugate s σ) rfl rfl g
theorem struct (hn : n.Prime) (G : σ.Good) {a} (h : rec' x _ σ = {a}) {z}
    (hz : IsPrimitiveRoot (nrm x.k x.P z (Phi x.k x.P)) n) (i : IsIsomorphicRep σ (σ.tw z)) :
    (∃ a s, rec' x _ σ = {((a, 0), s)}) ∧ ∃ ρ : x.W →* Mat n ℂ, Smooth ρ ∧ Irred ρ ∧
      ch ρ = chP x (rec' x _ σ) ∧ trc (twR (weilNormHom A.w x z) ρ) = trc ρ := by
  obtain ⟨⟨a, j⟩, s⟩ := a
  have e : ∀ g, a.1 g * nrm x.k x.P z g = a.1 g := fun g => by
    have := A.Z_tw G z 1 g
    rw [← A.iso G i, Z1 h, symPowTrace_one] at this
    have n0 : nrm x.k x.P s g * (j + 1) ≠ 0 := mul_ne_zero (nrm_ne A.w x _ _) (by exact_mod_cast j.succ_ne_zero)
    exact mul_right_cancel₀ n0 (by linear_combination -this)
  have d := Z_dim A.w x (rec' x _ σ)
  obtain ⟨m, ρ, h1, h2, h3, h4⟩ := a.2
  have a1 : a.1 1 = m := IsSmoothCharacterBounded.one (b := False) ⟨ρ, h1, False.elim, h4⟩
  rw [(A.isRec x).dim _ _ G, Z1 h, symPowTrace_one, a1, nrm_I A.w x _ (one_mem _), mul_one, Fintype.card_fin] at d
  have d' : n = m * (j + 1) := by exact_mod_cast d
  rcases (Nat.dvd_prime hn).1 (Dvd.intro _ d'.symm) with rfl | rfl
  · obtain ⟨χ, c1, c2⟩ := IsSmoothCharacterBounded.hom (θ := a.1) ⟨ρ, h1, fun _ => h3, h4⟩
    have := e (Phi x.k x.P)
    rw [c2, subgroupExtendByZero_of_mem₂ _ (A.w.phi x).1, mul_eq_left₀ (by rw [← norm_ne_zero_iff, c1]; simp)] at this
    exact (hz.ne_one hn.one_lt this).elim
  · obtain rfl : j = 0 := by have := hn.pos; nlinarith
    refine ⟨⟨a, s, h⟩, twR (weilNormHom A.w x s) ρ, h1.tw A.w _, h2.tw _, funext fun g => ?_, funext fun g => ?_⟩
    · rw [character_twist_weilNormHom, A.ch1 h, h4]; rfl
    · have := e g
      rw [h4, ch, subgroupExtendByZero_coe] at this
      simp only [trc, twistRep_apply₅, Matrix.trace_smul, smul_eq_mul]
      rw [mul_left_comm, mul_comm _ (ρ g).trace]; exact congrArg _ this
end LF

theorem tame_pair {P : Ideal Zb} (hP : P.IsMaximal) {q t : ℕ} (hq : q.Prime) (hP' : (q : Zb) ∈ P) (ht : t.Prime)
    (co : t.Coprime q) {θ ξ : G → ℂˣ} (h : Tame P t θ) (h' : Tame P t ξ) :
    (∃ s : ℂ ≃+* ℂ, ∀ g ∈ Ine P, s (ξ g) = θ g) ∧ ∀ φ, IsFrob ⊥ P φ → ∀ g ∈ Ine P, θ (φ * g * φ⁻¹) = θ g ^ q := by
  have := Fact.mk ht
  have : NeZero t := ⟨ht.ne_zero⟩
  obtain ⟨a1, a2, ⟨g1, a3, a4⟩, N, a5, a6⟩ := h
  obtain ⟨b1, b2, ⟨g2, b3, b4⟩, N', b5, b6⟩ := h'
  obtain ⟨M, c1, -, c3, c4⟩ := exists_normal_gal_le_gal a5 b5
  obtain ⟨⟨s₀, hs⟩, T⟩ := LarsenPink.tameStruct P q hP hq hP'
  obtain ⟨t1, t2⟩ := T (ℂˣ × ℂˣ) t (fun g => (θ g, ξ g)) M co
    (fun a ha b hb => Prod.ext (a1 a ha b hb) (b1 a ha b hb)) (fun g _ => Prod.ext (a2 g) (b2 g)) c1
    fun g hg => Prod.ext (a6 g ⟨hg.1, c3 hg.2⟩) (b6 g ⟨hg.1, c4 hg.2⟩)
  refine ⟨?_, fun φ hφ g hg => congrArg Prod.fst (t2 φ hφ g hg)⟩
  have k : ∀ g ∈ Ine P, ∃ k : ℤ, θ s₀ ^ k = θ g ∧ ξ s₀ ^ k = ξ g := fun g hg =>
    (t1 s₀ hs g hg).imp fun k hk => ⟨congrArg Prod.fst hk, congrArg Prod.snd hk⟩
  have p1 : IsPrimitiveRoot (θ s₀) t := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (a2 _) fun c => by
    obtain ⟨k, e, -⟩ := k g1 a3
    exact a4 (by rw [← e, c, one_zpow]))
  have p2 : IsPrimitiveRoot (ξ s₀) t := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (b2 _) fun c => by
    obtain ⟨k, -, e⟩ := k g2 b3
    exact b4 (by rw [← e, c, one_zpow]))
  rw [← IsPrimitiveRoot.coe_units_iff] at p1 p2
  obtain ⟨e, -, he⟩ := p2.eq_pow_of_pow_eq_one p1.pow_eq_one
  obtain ⟨s, hs⟩ := ex_aut ht.pos ((p2.pow_iff_coprime ht.pos e).1 (he ▸ p1))
  refine ⟨s, fun g hg => ?_⟩
  obtain ⟨k, e1, e2⟩ := k g hg
  rw [← e1, ← e2, Units.val_zpow_eq_zpow_val, map_zpow₀, hs _ p2.pow_eq_one, he, Units.val_zpow_eq_zpow_val]
end DefiniteUnitaryGroup
