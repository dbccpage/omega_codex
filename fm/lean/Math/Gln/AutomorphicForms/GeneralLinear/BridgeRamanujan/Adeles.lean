import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas
import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.BoxesAndLattices

open NumberField Filter Topology RamanujanSelberg GeneralLinearForms.RankinSelbergDefinitions
open scoped Classical

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.MathlibAdelesIsAdeles

variable {E : Type} [Field E] [NumberField E] {d : ℕ}

def J (x y : E) : Ad E := eps E * algebraMap E _ x + (1 + -eps E) * algebraMap E _ y

theorem pinf_eps : pinf (eps E) = 1 := map_one (InfiniteAdeleRing.ringEquiv_mixedSpace E)
theorem pv_eps (v : Pl E) : pv v (eps E) = 0 := rfl
theorem J1 (B : AdelicAnalysis.AdeleComponentProperties E) (x y : E) : pinf (J x y) = mixedEmbedding E x := by simp [J, pinf_eps, (B.alg x).1]
theorem J0 (v : Pl E) (x y : E) : pv v (J x y) = pv v (algebraMap E _ y) := by simp [J, pv_eps]
theorem algebraMap_mul_pair_adele (c x y : E) : algebraMap E _ c * J x y = J (c * x) (c * y) := by simp only [J, map_mul]; ring
theorem integral_pair_adele_iff (B : AdelicAnalysis.AdeleComponentProperties E) (x y : E) : IsIntegralAdele₂ (J x y) ↔ ∃ o : 𝓞 E, (o : E) = y := by
  rw [← (B.alg y).2.2]; simp only [IsIntegralAdele₂, J0]

theorem lat' (B : AdelicAnalysis.AdeleComponentProperties E) (b : Fin d → E) : ∃ D : ℕ, D ≠ 0 ∧ ∀ m, ∃ o : 𝓞 E, (o : E) = D * comb b m := by
  obtain ⟨D, h0, h⟩ := mult b (Submodule.span ℤ (Set.range (integralBasis E))) fun i => by
    obtain ⟨N, h0, h⟩ := B.den (algebraMap E _ (b i))
    exact ⟨N, h0, (mem_int _).2 ((B.alg _).2.2.1 (by rwa [map_mul, map_natCast]))⟩
  exact ⟨D, h0, fun m => (mem_int _).1 (h _ ((mem_span _ _).2 ⟨m, rfl⟩))⟩

theorem fwd (B : AdelicAnalysis.AdeleComponentProperties E) (b : Fin d → E) (U : Set (Ad E)) (hU : U ∈ 𝓝 0) :
    ∃ N : ℕ, ∀ x m, Box b N x → J x (nat (N + 1) * comb b m) ∈ U := by
  obtain ⟨δ, M, hδ, hM, h⟩ := B.nhd U hU
  obtain ⟨D, hD, h2⟩ := lat' B b
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  obtain ⟨K, hK⟩ := small b δ hδ
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (mul_ne_zero (mul_ne_zero hM hD) K.succ_ne_zero)
  have le : K ≤ N := Nat.le_of_succ_le_succ (hN ▸ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (mul_ne_zero hM hD)))
  refine ⟨N, fun x m hx => ?_⟩
  obtain ⟨o, ho⟩ := h2 m
  have hE : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have := h (J ((M : ℚ)⁻¹ • x) ((K.succ : ℕ) * o)) ⟨?_, (integral_pair_adele_iff B _ _).2 ⟨(K.succ : ℕ) * o, by simp⟩⟩
  · rw [← map_natCast (algebraMap E (Ad E)), algebraMap_mul_pair_adele] at this
    have e : N + 1 = M * D * K.succ := hN.symm
    convert this using 2
    · simp [Rat.smul_def, hE]
    · rw [nat_eq, e, ho]; push_cast; ring
  · rw [J1 B, map_rat_smul, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hK N le x hx)
    simpa using inv_le_one_of_one_le₀ hM'

theorem bwd (B : AdelicAnalysis.AdeleComponentProperties E) (b : Fin d → E) (hb : ∀ x, Box b 0 x) (N : ℕ) :
    ∃ U ∈ 𝓝 (0 : Ad E), ∀ x y, J x y ∈ U → Box b N x ∧ ∃ m, y = nat (N + 1) * comb b m := by
  obtain ⟨D, hD, h⟩ := lat b hb
  have h1 : ∀ᶠ z in 𝓝 (0 : Ad E), ∀ x, mixedEmbedding E x = pinf z → Box b N x :=
    (B.cont.1.tendsto' 0 0 (map_zero _)).eventually (near b hb N)
  let c : E := (((N + 1 : ℕ) : E) * D)
  have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 N.succ_ne_zero) (Nat.cast_ne_zero.2 hD)
  have h2 : ∀ᶠ z in 𝓝 (0 : Ad E), IsIntegralAdele₂ (algebraMap E (Ad E) c⁻¹ * z) :=
    ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)).eventually (B.opn.isOpen.mem_nhds fun v => by simp)
  refine ⟨_, h1.and h2, fun x y ⟨a1, a2⟩ => ⟨a1 x (J1 B x y).symm, ?_⟩⟩
  rw [algebraMap_mul_pair_adele, integral_pair_adele_iff B] at a2
  obtain ⟨o, ho⟩ := a2
  obtain ⟨m, hm⟩ := h o
  exact ⟨m, by rw [hm, nat_eq, ho, ← mul_assoc, mul_inv_cancel_left₀ hc]⟩

theorem dense (B : AdelicAnalysis.AdeleComponentProperties E) (h : DenseRange fun x : E × EE E => algebraMap E (Ad E) x.1 + infiniteInclusion x.2) : DenseRange fun p : E × E => J p.1 p.2 := by
  refine Dense.of_closure (Dense.mono ?_ h)
  rintro _ ⟨⟨x, e⟩, rfl⟩
  have hc : Continuous fun a : InfiniteAdeleRing E => algebraMap E (Ad E) x + (show Ad E from (a, 0)) :=
    continuous_const.add (continuous_id.prodMk continuous_const)
  refine (map_mem_closure hc (InfiniteAdeleRing.denseRange_algebraMap E ((InfiniteAdeleRing.ringEquiv_mixedSpace E).symm e)) ?_ :)
  rintro _ ⟨y, rfl⟩
  refine ⟨(x + y, x), ?_⟩
  have : (show Ad E from (algebraMap E (InfiniteAdeleRing E) y, 0)) = eps E * algebraMap E _ y := Prod.ext (one_mul _).symm (zero_mul _).symm
  refine Eq.trans ?_ (congrArg (algebraMap E (Ad E) x + ·) this).symm
  show J (x + y) x = _
  rw [J, map_add]; ring

theorem main' (A : AdelicAnalysis.AdelesLocallyCompact) (B : AdelicAnalysis.St_bas) (S : AdelicAnalysis.St_sa) : RamanujanBridge.St_ad := fun E _ _ => ⟨ex_span, fun d b hb =>
  have := A E
  have u : ∀ m : ℕ, IsUnit ((m + 1 : ℕ) : E) := fun m => (Nat.cast_ne_zero.2 m.succ_ne_zero).isUnit
  { toIsRing := isRing _ fun m => map_natCast (algebraMap E (Ad E)) (m + 1) ▸ (u m).map _
    add := continuous_add
    mul := continuous_mul
    t2 := inferInstance
    lc := inferInstance
    ring := isRing _ u
    ne := one_ne_zero
    inv := fun x h => ⟨x⁻¹, mul_inv_cancel₀ h⟩
    span := hb
    map_one := map_one _
    map_add := map_add _
    map_mul := map_mul _
    idem := Prod.ext (one_mul _) (zero_mul _)
    dense := dense (B E) (S E).2.2.2.2.1
    nhds := fun T => ⟨fun ⟨U, hU, h⟩ => (fwd (B E) b U hU).imp fun N k x m hx => h (x, _) (k x m hx), fun ⟨N, k⟩ => by
      obtain ⟨U, hU, h⟩ := bwd (B E) b hb N
      refine ⟨U, hU, fun p hp => ?_⟩
      obtain ⟨a, m, e⟩ := h p.1 p.2 hp
      have := k p.1 m a
      rwa [← e] at this⟩ }⟩

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_bas → AdelicAnalysis.St_sa → RamanujanBridge.St_ad := main'

end GeneralLinearForms.RamanujanBridge.MathlibAdelesIsAdeles
