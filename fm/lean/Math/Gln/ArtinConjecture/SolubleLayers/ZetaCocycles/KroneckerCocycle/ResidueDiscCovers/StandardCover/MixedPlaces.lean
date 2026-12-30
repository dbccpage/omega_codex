import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.MixedPlaceFactors
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.WittVectors
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TowerExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MultilinearForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.FieldPlace
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.ClassicalVectors
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Statement
noncomputable section
open Matrix NumberField Filter Topology Function
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open C.Rec (Disc M Emb Pole)
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {n J : Type} [Fintype n] [Fintype J]
  {𝕂 κ : Type} [NormedField 𝕂] [NormedAlgebra (PadicAlgCl p) 𝕂] {B : P.Boundary p 𝕂} {f : ℕ} [Field κ] [Fintype κ] [CharP κ p]

open C.Zeta.Flip.LubinTateCoverComparison.Fld (Cyc pl induces τ_mem τ_eq_iff mem_cm mixed_eq pl_mem_conn_iff exists_cyc closedEmb)

namespace Mx
open P.Phase (IntAwayPrime Idx)

variable (p) in
theorem exists_pole : ∃ pol : IntAwayPrime p → Pole p (Fin 1), (∀ (s : ℕ) a, 0 < a → ((pol (p ^ s • a)).e 0 : ℚ) = p ^ s * a) ∧
    ∀ (s : ℕ) d, Bijective fun (α : Idx p d) a => pol (p ^ s • α.1 a) := by
  have p0 : (0 : ℚ) < p := Nat.cast_pos.2 (Nat.Prime.pos Fact.out)
  have : Nonempty (Pole p (Fin 1)) := ⟨C.Rec.Symb.onePole⟩
  have (a : IntAwayPrime p) (h : 0 < a.1) : ∃ b : Pole p (Fin 1), (b.e 0 : ℚ) = a := by
    obtain ⟨n, m, e⟩ := a.2
    lift m to ℕ using (by rw [← Int.cast_nonneg_iff (R := ℚ), ← e]; positivity)
    exact ⟨⟨fun _ => ⟨a, n, m, e⟩, fun _ => h⟩, rfl⟩
  choose! pol h using this
  have k (s : ℕ) (a : IntAwayPrime p) (ha : 0 < a.1) : ((pol (p ^ s • a)).e 0 : ℚ) = p ^ s * a := by rw [h] <;> simp; positivity
  refine ⟨pol, k, fun s d => ⟨fun α β e => ?_, fun β => ?_⟩⟩
  · ext a
    refine mul_left_cancel₀ (pow_pos p0 s).ne' ?_
    rw [← k _ _ (α.2 a), ← k _ _ (β.2 a)]; exact congrArg (fun x => ((x a).e 0).1) e
  · have pos a : 0 < ((β a).e 0).1 / p ^ s := div_pos ((β a).pos 0) (pow_pos p0 s)
    refine ⟨⟨fun a => ⟨((β a).e 0).1 / p ^ s, ?_⟩, pos⟩, funext fun a => C.Rec.Pole.ext (funext (Fin.forall_fin_one.2
      (Subtype.ext ((k _ _ (pos a)).trans (mul_div_cancel₀ _ (pow_pos p0 s).ne')))))⟩
    obtain ⟨n, m, e⟩ := ((β a).e 0).2
    exact ⟨s + n, m, by rw [Int.cast_natCast, ← e, pow_add]; field_simp⟩

variable {X : CMTypeData k p} {T : FlipDat X B f} {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (V : Cyc K f T)

theorem exists_comp (u : Bool) : ∃ (j : Af k →+* K) (σ : Emb p K → k →+* ℂ), Surjective j ∧ (∀ s, Induces X.ι s (pl T u) ↔ ∃ τ, σ τ = s) ∧
    (∀ (τ : Emb p K) x, τ (j x) = padicEmb X.ι (σ τ) x) ∧ ∀ r, σ (V.e r) = T.τ u r := by
  obtain ⟨j, -, ej, -, dn, -⟩ := V.component u
  choose r hr using V.surj
  have e n : T.τ u (r (V.e n)) = T.τ u n := (τ_eq_iff T _ _ _).2 ((V.eq_iff _ _).1 (hr _))
  refine ⟨j, fun τ => T.τ u (r τ), fun a => ?_, fun s => (V.induces_iff u).trans ⟨fun ⟨n, h⟩ => ⟨_, (e n).trans h⟩, fun ⟨_, h⟩ => ⟨_, h⟩⟩,
    fun τ x => (DFunLike.congr_fun (hr τ) _).symm.trans (ej _ _), e⟩
  obtain ⟨F, hF⟩ := exists_fld X (induces T u 0)
  obtain ⟨τ, hτ⟩ := (F.induces _).1 (hF ▸ induces T u 0)
  have eq x : τ (F.j x) = V.e 0 (j x) := by rw [F.eq, hτ, ej]
  obtain ⟨x, hx⟩ := F.onto.exists.1 (dn.induction_on (p := fun a => V.e 0 a ∈ Set.range τ) a
    ((closedEmb τ).isClosed_range.preimage (closedEmb _).continuous) fun _ => ⟨_, eq _⟩)
  exact ⟨x, (V.e 0).injective ((eq x).symm.trans hx)⟩

theorem exists_unif {U : C.Rec.Unif p K} (hU : U.π = p) : ∃ U : C.Rec.Unif p K, U.π = p ∧ ∀ r, U.d (V.e r) = r % f := by
  choose r hr using V.surj
  refine ⟨{ U with d := (r ·), residue := fun σ τ a ha => ?_ }, hU, fun n => (Nat.mod_eq_of_lt (r _).2).symm.trans ((V.eq_iff _ _).1 (hr _))⟩
  obtain ⟨t, ⟨ht, lt⟩, -⟩ := C.Rec.LF.existsUnique_digit U ha
  have fr (n : ℕ) : V.e n t = V.e 0 t ^ p ^ n := by
    have p0 := (Fact.out : p.Prime).ne_zero
    rcases eq_or_ne t 0 with rfl | t0
    · simp [p0]
    have := C.Zeta.Flip.LubinTateCoverComparison.Fld.neZero (p := p) (r σ).pos.ne'
    rw [unif_f hU, (V.completion true).1, ← pow_sub_one_mul (pow_ne_zero f p0), mul_eq_right₀ t0] at ht
    obtain ⟨i, -, rfl⟩ := V.root.eq_pow_of_pow_eq_one ht
    rw [map_pow, map_pow, V.gen, pow_right_comm]
  have near (σ : Emb p K) (m : ℕ) : ‖σ a ^ m - (V.e 0 t ^ p ^ (r σ).1) ^ m‖ < 1 := by
    have := C.Rec.LF.ultra p K
    rw [← fr, show V.e (r σ) = σ from hr σ, ← map_pow, ← map_pow, ← map_sub, C.Rec.norm_emb]
    exact (C.Rec.LF.norm_pow_sub_le ha (C.Rec.LF.norm_digit U ht) m).trans_lt lt
  exact (C.Rec.LF.norm_sub_le_max _ _ _).trans_lt (max_lt (near σ _) (by rw [norm_sub_rev, pow_right_comm]; exact near τ _))

theorem witt_type {U : C.Rec.Unif p K} (hU : U.π = p) (L : P.Cover B f κ) :
    ∃ j : WittVector p κ →+* K, Set.range j = {a | ‖a‖ ≤ 1} ∧ ∀ r a, T.c (V.e r (j a)) = B.type L.τ₀ r a := by
  obtain ⟨j, h, e⟩ := exists_witt hU (by rw [L.card, unif_f hU, (V.completion true).1]) (T.c.comp (V.e 0).toRingHom)
    (fun a => (T.norm_c _).trans (V.norm a)) (B.type L.τ₀ 0) fun _ => B.norm_j _
  refine ⟨j, h, fun r a => ?_⟩
  induction r with
  | zero => exact e a
  | succ r ih =>
    rw [V.succ, ih]
    refine (B.ς_j _).trans (congrArg B.j ?_)
    ext; simp [iterateFrobenius_def, pow_succ, pow_mul]

theorem conn_eq (hf : 2 ≤ f) (cs r) : (T.cm cs r).conn = insert (pl T false) X.conn := by
  ext w
  by_cases h : w ∈ Set.range (pl T)
  · refine iff_of_true ((mixed_eq T hf cs r).ge h).1 ?_
    obtain ⟨_ | _, rfl⟩ := h
    exacts [.inl rfl, .inr ((pl_mem_conn_iff T _).2 rfl)]
  rw [Set.mem_insert_iff, or_iff_right fun e => h ⟨_, Eq.symm e⟩]
  exact exists_congr fun σ => and_congr_left fun i => (mem_cm T cs r).trans
    (iff_true_right fun u e => h ⟨u, (existsUnique_induces X.ι σ).unique (e ▸ induces T u r) i⟩)

theorem fits (cs u r s) : T.τ u s ∈ (T.cm cs r).Φ ↔ (u ↔ V.e s ≠ V.e r) := by
  rw [mem_cm, τ_mem, Ne, V.eq_iff, ← τ_eq_iff T u]
  refine iff_congr .rfl ⟨(· u), fun h v e => ?_⟩
  obtain rfl : u = v := Bool.eq_iff_iff.2 (by rw [← τ_mem T u s, e, τ_mem])
  exact h e

theorem expand {d : J → ℕ} (Θ : ContinuousMultilinearMap ℂ_[p] (fun a => M p (Fin (d a))) ℂ_[p])
    (A : ∀ a, M p (Fin 1) →L[ℂ_[p]] M p (Fin (d a))) (b : J → M p (Fin 1)) :
    HasSum (fun β : J → Pole p (Fin 1) => (∏ a, b a (β a)) * Θ fun a => A a (.single (β a))) (Θ fun a => A a (b a)) :=
  (C.Zeta.Flip.Proj.hasSum_multi (Θ.compContinuousLinearMap A) fun a => C.Rec.Symb.hasSum_single (b a)).congr_fun
    fun β => ((Θ.compContinuousLinearMap A).map_smul_univ (fun a => b a (β a)) fun a => .single (β a)).symm
end Mx

theorem exists_mixed {X : CMTypeData k p} (T : FlipDat X B f) (L : P.Cover B f κ) (z : P.Roots p) :
    ∃ (cs : FlipCst k p 𝕂 f) (l : Bool → Leg k X.ι) (t : ℕ → ∀ u, (l u).LocalFactorType z) (A : ∀ u, P.Phase.IntAwayPrime p → M p (Fin (l u).d)),
      (∀ r, (T.cm cs r).conn = insert (l false).w X.conn ∧ (T.cm cs r).mixed = Set.range fun u => (l u).w) ∧ (∀ u, (l u).w ∈ X.conn ↔ u) ∧
      (∀ r u, (t r u).Fits (T.cm cs r).Φ) ∧ (∀ u α b, A u α b ∈ Witt p) ∧
      ∀ (n : Type) [Fintype n] [DecidableEq n] (Θ : ContinuousMultilinearMap ℂ_[p] (fun a : n × Bool => M p (Fin (l a.2).d)) ℂ_[p])
        (ν : (n × Bool → P.Phase.IntAwayPrime p) → AdelicDistribution k p n) r s x m e, m ≠ 0 → T.IsDen s x → (∀ α, ν α ((T.cm cs r).test x m e) = Θ fun a => A a.2 (α a)) →
        T.value L cs ν r s x m e = T.c (Θ fun a => (t r a.2).vec ((l a.2).localSchwartzFactor z a.2 (x a.1) m) (e a.1)) := by
  have hf := L.two_le
  obtain ⟨N, hN⟩ : ∃ N, f = N + 1 + 1 := ⟨f - 2, by omega⟩
  obtain ⟨K, _, ⟨V⟩⟩ := exists_cyc (g := f) T (by omega)
  choose j σ onto ind eq hσ using Mx.exists_comp V
  let F (u : Bool) : Fld k X.ι := ⟨pl T u, K, j u, onto u, σ u, ind u, eq u⟩
  obtain ⟨U, hU, hd⟩ := Mx.exists_unif V (F true).unr.1.choose_spec
  obtain ⟨W⟩ := C.Rec.exists_tower U ((V.completion true).1.trans hN) N.succ_pos
  obtain ⟨o, ho, ty⟩ := Mx.witt_type V hU L
  choose v h hv nh tv using W.exists_classical_vector_eq z L T.c T.norm_c o ho V.e ty hU hN hd
  choose d pos G rank small A ov H using fun u => Mx.exists_leg (F u) W hU z u
  choose t c sg nc ns rg val using fun r u => H u (V.e r) (v r) (hv r)
  obtain ⟨pol, polarization_condition, bij⟩ := Mx.exists_pole p
  obtain ⟨cs, ch, cu⟩ : ∃ cs : FlipCst k p 𝕂 f, (∀ u r, cs.h u r = h r / T.c (sg r u)) ∧ ∀ r, cs.u r = ∏ u, T.c (c r u) :=
    ⟨⟨1, fun u r => h r / T.c (sg r u), fun r => ∏ u, T.c (c r u), fun u r => by rw [norm_div, T.norm_c, ns, div_one, nh],
      by simp [T.norm_c, nc]⟩, fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨cs, fun u => ⟨F u, d u, pos u, G u, rank u, small u⟩, t, fun u α => A u (.single (pol α)),
    fun r => ⟨Mx.conn_eq hf cs r, mixed_eq T hf cs r⟩, pl_mem_conn_iff T, fun r u τ => ?_, fun u _ => ov u _, fun n _ _ Θ ν r s x m e m0 den hν => ?_⟩
  · obtain ⟨s, rfl⟩ := V.surj τ
    exact (iff_of_eq (congrArg _ (hσ u s))).trans ((Mx.fits V cs u r s).trans (rg r u _).symm)
  have ej u x : padicEmb X.ι (T.τ u 0) x = V.e 0 (j u x) := by rw [eq, hσ]
  have nm (a : K) : ‖a‖ = ‖T.c (V.e 0 a)‖ := by rw [T.norm_c, V.norm]
  replace tv α := tv r (n × Bool) s m (fun a => j a.2 (x a.1)) (fun a τ => e a.1 (σ a.2 τ)) m0
    (fun a => by rw [← V.norm, map_mul, map_pow, map_natCast, ← ej]; exact den _ _) α _ fun a => polarization_condition _ _ (α.2 a)
  dsimp only at Θ hν ⊢
  simp only [val _ _ _ _ _ m0]
  rw [Θ.map_smul_univ, smul_eq_mul, map_mul, ← (((Equiv.ofBijective _ (bij (f * s) _)).hasSum_iff.2 (Mx.expand Θ (fun a => A a.2) _)).map T.c
    (AddMonoidHomClass.isometry_of_norm T.c T.norm_c).continuous).tsum_eq, FlipDat.value, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun α => ?_
  rw [hν, Function.comp_apply, Function.comp_apply, map_mul, ← mul_assoc, ← mul_assoc, map_prod, map_prod]
  refine congrArg₂ _ (Eq.trans ?_ (congrArg (_ * ·) (tv α))) rfl
  rw [← mul_assoc]
  refine congrArg₂ _ ?_ ?_
  · rw [cu, ← Finset.card_univ, ← Finset.prod_const, ← Fintype.prod_prod_type', ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun a => ?_
    simp only [F, hσ, ch, map_mul, map_pow, div_div_eq_mul_div]; ring
  · unfold FlipDat.locFn
    simp only [hσ, nm, map_sub, map_div₀, map_pow, map_natCast, ty, ej]

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
