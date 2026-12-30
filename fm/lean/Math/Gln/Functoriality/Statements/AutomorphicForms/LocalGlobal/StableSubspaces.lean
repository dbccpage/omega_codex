import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.GaloisCompatibility
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
open scoped Classical Matrix
open Module Finset CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.P
noncomputable section
namespace WeilDeligneDictionary.RegularParameters
variable {x : Pt} {n : ℕ}

theorem twisted_trace_mem_irreducibleTraces {m : ℕ} {σ : x.W →* Mat m ℂ} (h : Irred σ) (z : ℂ) :
    (fun g : x.W => nrm x.k x.P z g * (σ g).trace) ∈ IrreducibleCharacters ℂ x.W :=
  ⟨m, twR (weilNormHom weil x z) σ, h.tw _, funext fun g => by simp [trc, twR, weilNormHom]⟩

theorem twisted_trace_minimal_mem_irreducibleTraces {ρ : x.W →* Mat n ℂ} {S : Submodule ℂ (Fin n → ℂ)} (h : Min ρ S) (z : ℂ) :
    (fun g : x.W => nrm x.k x.P z g * tO (L (ρ g)) S) ∈ IrreducibleCharacters ℂ x.W := by
  obtain ⟨a, σ, -, -, i, -, -, -, e⟩ := h.irr
  convert twisted_trace_mem_irreducibleTraces i z using 3 with g
  rw [← congrFun e g]; rfl

theorem mul_norm_mem_irreducibleTraces (c : BoundedIrreducibleWeilCharacter x.k x.P × ℝ) :
    (fun g : x.W => c.1.1 g * nrm x.k x.P c.2 g) ∈ IrreducibleCharacters ℂ x.W := by
  obtain ⟨m, ρ, -, i, -, e⟩ := c.1.2
  have h2 : (fun g : x.W => c.1.1 g * nrm x.k x.P c.2 g) =
      fun g : x.W => nrm x.k x.P c.2 g * (ρ g).trace := funext fun g => by rw [e, ch, subgroupExtendByZero_coe, mul_comm]
  rw [h2]; exact twisted_trace_mem_irreducibleTraces i c.2

theorem dec_sum (V : WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ) (g : x.W) :
    ((dec x.k x.P (V.prim j)).map fun c => c.1.1 g * nrm x.k x.P c.2 g).sum = V.prim j g := by
  obtain ⟨m, hm⟩ := isSmoothCharacterBounded_prim V j
  have := congrFun (character_decomposition.ex x m _ (isWeilCharacter_iff.2 hm)) (g : G)
  rw [Pi.multiset_sum_apply, Multiset.map_map] at this
  exact this

theorem chr (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : V.IsFrobeniusSemisimple) {U T : Submodule ℂ (Fin n → ℂ)} (hU : StA V.ρ U)
    (hT : Min V.ρ T) (hTU : T ≤ U) (z : ℂ) (J : Finset ℕ)
    (e : ∀ w : x.W, nrm x.k x.P z w * tO (L (V.ρ w)) U = ∑ j ∈ J, V.prim j w) :
    ∃ j ∈ J, ∃ c ∈ dec x.k x.P (V.prim j), ∀ w : x.W,
      nrm x.k x.P z w * tO (L (V.ρ w)) T = c.1.1 w * nrm x.k x.P c.2 w := by
  obtain ⟨D, -, k1, -, -, k3⟩ := (complemented_of_frobeniusSemisimple h).split hT.1 hU hTU hT.2.1
  obtain ⟨M, m1, m2⟩ := exists_sum_minimal_traceOn_eq (complemented_of_frobeniusSemisimple h) _ _ rfl k1
  let tw : (x.W → ℂ) → x.W → ℂ := fun f g => nrm x.k x.P z g * f g
  let F : BoundedIrreducibleWeilCharacter x.k x.P × ℝ → x.W → ℂ := fun c g => c.1.1 g * nrm x.k x.P c.2 g
  have key : ((fun g => tO (L (V.ρ g)) T) ::ₘ M).map tw =
      J.val.bind fun j => (dec x.k x.P (V.prim j)).map F := by
    refine multiset_eq_of_sum_irreducible_eq ?_ ?_ ?_
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 ha
      rcases Multiset.mem_cons.1 hf with rfl | hf
      · exact twisted_trace_minimal_mem_irreducibleTraces hT z
      · obtain ⟨S, -, hS, rfl⟩ := m1 f hf
        exact twisted_trace_minimal_mem_irreducibleTraces hS z
    · intro a ha
      obtain ⟨j, -, hj⟩ := Multiset.mem_bind.1 ha
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 hj
      exact mul_norm_mem_irreducibleTraces c
    · funext g
      have hM := congrFun m2 g
      rw [Pi.multiset_sum_apply] at hM
      rw [Pi.multiset_sum_apply, Pi.multiset_sum_apply, Multiset.map_map, Multiset.map_bind,
        Multiset.sum_bind, Multiset.map_cons, Multiset.sum_cons]
      simp only [Function.comp_def, tw, Multiset.map_map, F]
      rw [Multiset.sum_map_mul_left, hM, ← mul_add, ← k3, e g, Finset.sum_eq_multiset_sum]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun j _ => (dec_sum V j g).symm)
  have hm : tw (fun g => tO (L (V.ρ g)) T) ∈ J.val.bind fun j => (dec x.k x.P (V.prim j)).map F :=
    key ▸ Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _)
  obtain ⟨j, hj, hc⟩ := Multiset.mem_bind.1 hm
  obtain ⟨c, hc, e2⟩ := Multiset.mem_map.1 hc
  exact ⟨j, hj, c, hc, fun w => (congrFun e2 w).symm⟩

theorem exists_constituent_of_mem_primitive_trace (V : WeilDeligneRep₂ x.k x.P ℂ n) (h : V.IsFrobeniusSemisimple) {U : Submodule ℂ (Fin n → ℂ)} (hU : StA V.ρ U)
    (z : ℂ) (j : ℕ) (e : ∀ w : x.W, nrm x.k x.P z w * tO (L (V.ρ w)) U = V.prim j w)
    {c : BoundedIrreducibleWeilCharacter x.k x.P × ℝ} (hc : c ∈ dec x.k x.P (V.prim j)) : ∃ T ≤ U, Min V.ρ T ∧ ∀ w : x.W,
      nrm x.k x.P z w * tO (L (V.ρ w)) T = c.1.1 w * nrm x.k x.P c.2 w := by
  obtain ⟨M, m1, m2⟩ := exists_sum_minimal_traceOn_eq (complemented_of_frobeniusSemisimple h) _ _ rfl hU
  let tw : (x.W → ℂ) → x.W → ℂ := fun f g => nrm x.k x.P z g * f g
  let F : BoundedIrreducibleWeilCharacter x.k x.P × ℝ → x.W → ℂ := fun c g => c.1.1 g * nrm x.k x.P c.2 g
  have key : M.map tw = (dec x.k x.P (V.prim j)).map F := by
    refine multiset_eq_of_sum_irreducible_eq ?_ ?_ ?_
    · intro a ha
      obtain ⟨f, hf, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨S, -, hS, rfl⟩ := m1 f hf
      exact twisted_trace_minimal_mem_irreducibleTraces hS z
    · intro a ha
      obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha
      exact mul_norm_mem_irreducibleTraces c
    · funext g
      have hM := congrFun m2 g
      rw [Pi.multiset_sum_apply] at hM
      rw [Pi.multiset_sum_apply, Pi.multiset_sum_apply, Multiset.map_map, Multiset.map_map]
      simp only [Function.comp_def, tw, F]
      rw [Multiset.sum_map_mul_left, hM, e g, dec_sum V j g]
  have hm : F c ∈ M.map tw := key ▸ Multiset.mem_map_of_mem _ hc
  obtain ⟨f, hf, e2⟩ := Multiset.mem_map.1 hm
  obtain ⟨S, hS1, hS, rfl⟩ := m1 f hf
  exact ⟨S, hS1, hS, fun w => congrFun e2 w⟩

theorem nu_nrm (w : G) : (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w = nrm x.k x.P 1 w := by
  rw [nrm, mul_one, Complex.cpow_intCast]

theorem nu_pow (w : G) (j : ℕ) : ((GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w) ^ j = nrm x.k x.P j w := by
  rw [nu_nrm, ← nrm_nat weil x j 1 w, mul_one]

theorem prim_P (V : WeilDeligneRep₂ x.k x.P ℂ n) {P : ℕ → Submodule ℂ (Fin n → ℂ)} (J : EquivariantJordanDecomposition (L V.N) P)
    (hP : ∀ (w : x.W) j, IsStableUnderEnd (L (V.ρ w)) (P j)) (j : ℕ) (w : x.W) :
    nrm x.k x.P j w * tO (L (V.ρ w)) (P j) = V.prim j w := by
  rw [prim_eq, J.primitiveTrace_eq_pow_mul_trace (rel V w) (nu_ne ℂ x _) (hP w j), nu_pow]

theorem trace_eq_sum_primitive_traces (V : WeilDeligneRep₂ x.k x.P ℂ n) (r : ℕ) (w : x.W) :
    nrm x.k x.P 0 w * tO (L (V.ρ w)) (KerInfRangePow₂ (L V.N) r) = ∑ j ∈ Finset.Ico r n, V.prim j w := by
  rw [congrFun (nrm_zero (k := x.k) (P := x.P)) (w : G), Pi.one_apply, one_mul, traceOn_kerInfRangePow (N_pow V) r]
  exact Finset.sum_congr rfl fun j _ => (prim_eq V j w).symm

theorem exists_min_ne {ρ : x.W →* Mat n ℂ} (hc : Cmp ρ) (Y : Module.End ℂ (Fin n → ℂ)) :
    ∀ (d : ℕ) (U : Submodule ℂ (Fin n → ℂ)), finrank ℂ U = d → StA ρ U → (∃ v ∈ U, Y v ≠ 0) →
      ∃ S ≤ U, Min ρ S ∧ ∃ v ∈ S, Y v ≠ 0 := fun d => by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U hd hU ⟨v, hv, hY⟩
    have h0 : U ≠ ⊥ := fun e => hY (by rw [e, Submodule.mem_bot] at hv; rw [hv, map_zero])
    obtain ⟨S, h1, h2⟩ := exists_min _ U rfl hU h0
    by_cases hS : ∃ v ∈ S, Y v ≠ 0
    · exact ⟨S, h1, h2, hS⟩
    simp only [not_exists, not_and, not_not] at hS
    obtain ⟨D, -, k1, k4, k2, -⟩ := hc.split h2.1 hU h1 h2.2.1
    rw [← k4] at hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, hS a ha, zero_add] at hY
    obtain ⟨S', a1, a2⟩ := ih _ (hd ▸ k2) _ rfl k1 ⟨b, hb, hY⟩
    exact ⟨S', a1.trans inf_le_right, a2⟩

theorem min_map {ρ : x.W →* Mat n ℂ} {S : Submodule ℂ (Fin n → ℂ)} (hS : Min ρ S)
    (Y : Module.End ℂ (Fin n → ℂ)) (c : x.W → ℂ) (hc0 : ∀ g, c g ≠ 0)
    (hc : ∀ g, ∀ v ∈ S, Y (L (ρ g) v) = c g • L (ρ g) (Y v)) (hY : ∃ v ∈ S, Y v ≠ 0) :
    Min ρ (S.map Y) ∧ ∀ g, c g * tO (L (ρ g)) (S.map Y) = tO (L (ρ g)) S := by
  have inj : ∀ v ∈ S, Y v = 0 → v = 0 := by
    rcases hS.2.2 (S ⊓ LinearMap.ker Y) inf_le_left (fun g v hv => ⟨hS.1 g v hv.1, by
        show Y (L (ρ g) v) = 0
        rw [hc g v hv.1, show Y v = 0 from hv.2, map_zero, smul_zero]⟩) with e | e
    · intro v hv h0
      have : v ∈ S ⊓ LinearMap.ker Y := ⟨hv, h0⟩
      rwa [e, Submodule.mem_bot] at this
    · obtain ⟨v, hv, hv0⟩ := hY
      exact absurd ((e.ge hv).2) hv0
  have st : StA ρ (S.map Y) := fun g => by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨(c g)⁻¹ • L (ρ g) v, S.smul_mem _ (hS.1 g v hv), ?_⟩
    rw [map_smul, hc g v hv, smul_smul, inv_mul_cancel₀ (hc0 g), one_smul]
  refine ⟨⟨st, fun e => ?_, fun S' hS' hst => ?_⟩, fun g => ?_⟩
  · obtain ⟨v, hv, hv0⟩ := hY
    have : Y v ∈ S.map Y := ⟨v, hv, rfl⟩
    rw [e, Submodule.mem_bot] at this
    exact hv0 this
  · rcases hS.2.2 (S ⊓ S'.comap Y) inf_le_left (fun g v hv => ⟨hS.1 g v hv.1, by
        show Y (L (ρ g) v) ∈ S'
        rw [hc g v hv.1]
        exact S'.smul_mem _ (hst g _ hv.2)⟩) with e | e
    · left
      rw [eq_bot_iff]
      intro t ht
      obtain ⟨v, hv, rfl⟩ := hS' ht
      have : v ∈ S ⊓ S'.comap Y := ⟨hv, ht⟩
      rw [e, Submodule.mem_bot] at this
      rw [this, map_zero, Submodule.mem_bot]
    · right
      refine le_antisymm hS' ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (e.ge hv).2
  · rw [← traceOn_smul (st g) (c g)]
    exact traceOn_map_of_injOn Y (hS.1 g) inj fun v hv => hc g v hv

theorem mem_par (V : WeilDeligneRep₂ x.k x.P ℂ n) {j : ℕ} (hj : j < n) {c : BoundedIrreducibleWeilCharacter x.k x.P × ℝ}
    (hc : c ∈ dec x.k x.P (V.prim j)) : (((c.1, j), c.2 - (j : ℝ) / 2) : (BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ) ∈ V.par := by
  rw [WeilDeligneRep₂.par, Multiset.mem_sum]
  exact ⟨j, Finset.mem_range.2 hj, Multiset.mem_map_of_mem _ hc⟩

theorem mem_par' (V : WeilDeligneRep₂ x.k x.P ℂ n) {a : (BoundedIrreducibleWeilCharacter x.k x.P × ℕ) × ℝ} (ha : a ∈ V.par) :
    ∃ j < n, ∃ c ∈ dec x.k x.P (V.prim j), a = ((c.1, j), c.2 - (j : ℝ) / 2) := by
  rw [WeilDeligneRep₂.par, Multiset.mem_sum] at ha
  obtain ⟨j, hj, ha⟩ := ha
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 ha
  exact ⟨j, Finset.mem_range.1 hj, c, hc, rfl⟩

theorem uniq {c d : BoundedIrreducibleWeilCharacter x.k x.P × ℝ}
    (h : ∀ w : x.W, c.1.1 w * nrm x.k x.P c.2 w = d.1.1 w * nrm x.k x.P d.2 w) : c = d := by
  have := character_decomposition.inj x (a₁ := {c}) (a₂ := {d}) (by
    funext g
    simp only [Multiset.map_singleton, Multiset.sum_singleton]
    by_cases hg : g ∈ x.W
    · exact h ⟨g, hg⟩
    · simp [BoundedIrreducibleWeilCharacter.not_mem _ hg])
  simpa using this

theorem nrm_mul (a b : ℂ) (g : G) : nrm x.k x.P a g * nrm x.k x.P b g = nrm x.k x.P (a + b) g :=
  (congrFun (nrm_add weil x a b) g).symm

theorem nrm_z (g : G) : nrm x.k x.P 0 g = 1 := by
  rw [congrFun (nrm_zero (k := x.k) (P := x.P)) g, Pi.one_apply]

def IsRegularWeilDeligne (V : WeilDeligneRep₂ x.k x.P ℂ n) : Prop := ∀ Z : Mat n ℂ,
  (∀ w : x.W, V.ρ w * Z = nrm x.k x.P (-1) w • (Z * V.ρ w)) → Z * V.N = V.N * Z → Z = 0

end WeilDeligneDictionary.RegularParameters
