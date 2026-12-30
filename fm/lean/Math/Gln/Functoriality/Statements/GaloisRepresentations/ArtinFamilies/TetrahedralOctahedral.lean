import Gln.Functoriality.Statements.Statements.Cuspidality.PrimeBaseChange
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.Adjunction
import Gln.Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.SelfTwistInduced
import Gln.Functoriality.Statements.AutomorphicForms.TensorCuspidality.SymmetricPowerCriterion
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality
namespace FiniteOrderSolubleArtin

section
variable {F : Type} [Field F] [NumberField F]

theorem twist_twist_comm (c d : Pl F → ℂ) (a : Fam F) : tw c (tw d a) = tw d (tw c a) := by
  funext v
  simp [tw, Multiset.map_map, mul_left_comm]

theorem symIff (hS : SymCrit) (hAdm : SolubleTowers.Admissible F) {f : Form F} {α β : Pl F → ℂ} (hf : Par f (two α β)) (m : ℕ) :
    IsCuspidalFamily (sym α β m) ↔ (IsDihedral₂ α β → m < 2) ∧ (IsTetrahedral α β → m < 3) ∧ (IsOctahedral α β → m < 4) ∧ (IsQuasiIcosahedral α β → m < 6) :=
  ((hS F hAdm f α β hf).1 m).2.1

theorem twSym (k : CuspidalityInputs) {α β : Pl F → ℂ} (hc : IsCuspidalFamily (two α β)) {μ : Pl F → ℂ}
    (h : Iso (tw μ (ad (two α β))) (ad (two α β))) : Iso (tw μ (sym α β 2)) (sym α β 2) := by
  have L := k.l0 F
  have hnz := ((k.ops F).2.2 _ hc).2.2.2
  have hz : ∀ᶠ v in cofinite, 0 ∉ two α β v := hnz.mono fun v hv => hv.1
  have hA := ((k.l3 F).adj α β hz).1
  have e0 : Iso (tw (α * β) (tw (α * β)⁻¹ (sym α β 2))) (sym α β 2) := by
    unfold Iso
    filter_upwards [hz] with v hv
    have h1 : α v ≠ 0 := fun e => hv (by simp [two, e])
    have h2 : β v ≠ 0 := fun e => hv (by simp [two, e])
    have h3 : α v * β v ≠ 0 := mul_ne_zero h1 h2
    simp only [tw, Multiset.map_map, Function.comp_def, Pi.mul_apply, Pi.inv_apply]
    have : ∀ x : ℂ, α v * β v * ((α v * β v)⁻¹ * x) = x := fun x => by field_simp
    simp only [this, Multiset.map_id']
  have e1 : Iso (tw (α * β) (ad (two α β))) (sym α β 2) := L.trans _ _ _ (L.twI _ _ _ hA) e0
  have e2 := L.twI μ _ _ e1
  rw [twist_twist_comm] at e2
  exact L.trans _ _ _ (L.symm _ _ e2) (L.trans _ _ _ (L.twI _ _ _ h) e1)

end

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

variable (K) in
def up (α : Pl F → ℂ) : Pl K → ℂ := fun w => α (w.under (𝓞 F)) ^ w.asIdeal.inertiaDeg (𝓞 F)

theorem baseChangeSatake_two (α β : Pl F → ℂ) : bc K (two α β) = two (up K α) (up K β) := by
  funext w
  simp [bc, two, up]

theorem bc_sym_eq_sym_up (α β : Pl F → ℂ) (m : ℕ) : bc K (sym α β m) = sym (up K α) (up K β) m := by
  funext w
  simp only [bc, sym, up, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun j _ => ?_
  rw [mul_pow, pow_right_comm, pow_right_comm (β _)]

theorem finiteOrder_baseChange (L1 : BaseChangeSatakeIdentities F K) {a : Fam F} (h : FinOrd a) : FinOrd (bc K a) := by
  obtain ⟨N, hN, he⟩ := h
  refine ⟨N, hN, ?_⟩
  filter_upwards [L1.up _ he] with w hw z hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [pow_right_comm, hw y hy, one_pow]

theorem finOrd_of_finOrd_induction (L1 : BaseChangeSatakeIdentities F K) {c : Pl K → ℂ} (h : FinOrd (automorphicInductionSatake F (sing c))) : FinOrd (sing c) := by
  obtain ⟨N, hN, he⟩ := h
  refine ⟨N, hN, ?_⟩
  filter_upwards [L1.up _ he] with w hw z hz
  have hzc : z = c w := by simpa [sing] using hz
  subst hzc
  have hf := (L1.deg w).1
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (c w) hf
  have hm : y ∈ automorphicInductionSatake F (sing c) (w.under (𝓞 F)) := by
    unfold automorphicInductionSatake
    rw [finsum_mem_eq_finite_toFinset_sum _ (L1.fin _)]
    refine Multiset.mem_sum.2 ⟨w, by simp, ?_⟩
    refine Multiset.mem_bind.2 ⟨c w, by simp [sing], (Polynomial.mem_nthRoots hf).2 hy⟩
  rw [← hy, pow_right_comm, hw y hm, one_pow]

theorem solv (hG : IsGalois F K) (hp : (Module.finrank F K).Prime) : Group.IsSolvable Gal(K/F) := by
  have : Fact (Module.finrank F K).Prime := ⟨hp⟩
  have hc : IsCyclic Gal(K/F) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F K)
  let := IsCyclic.commGroup (α := Gal(K/F))
  exact Group.isSolvable_of_comm fun a b => mul_comm a b

theorem cusp_baseChange_iff_no_selfTwist (k : CuspidalityInputs) (hY : PrimeCyclicExtensions) (hC : TransferCuspidalityCriteria) (hAdm : SolubleTowers.Admissible F) (hG : IsGalois F K)
    (hp : (Module.finrank F K).Prime) {a : Fam F} (ha : IsCuspidalFamily a) :
    IsCuspidalFamily (bc K a) ↔ ¬ ∃ c, IsNontrivialHeckeCharacter c ∧ Iso (bc K fun v => {c v}) (fun _ => {1}) ∧ Iso (tw c a) a :=
  ((hC F K).1 a ha (BaseChangeInductionAdjunction.automorphic_baseChange_of_cuspidal k (hY F K hAdm hG hp).2.1 a ha)).2 (SelfTwistInduction.abel hG hp)

end

section
variable {F : Type} [Field F] [NumberField F]

theorem solubleGalois_of_dihedral (k : CuspidalityInputs) (hDI : DihedralIffInduced) (hG : SolubleGaloisTypeClosure) (hAdm : SolubleTowers.Admissible F) {f : Form F} {α β : Pl F → ℂ}
    (hf : Par f (two α β)) (hd : IsDihedral₂ α β) (ho : FinOrd (two α β)) : GalSol (two α β) := by
  obtain ⟨K, iK, nK, alg, μ, h2, h1, hAI⟩ := (hDI F hAdm f α β hf).1 hd
  obtain ⟨b, hb, hI⟩ := SelfTwistInduction.exists_iso_induction_of_isAI k f _ hf μ hAI
  have r : Rank b 1 := h1 ▸ (k.dec K).rankP μ b hb
  obtain ⟨c, hc, hbc⟩ := (k.dec K).rank1 b ((k.dec K).ofCusp b ⟨μ, hb⟩) r
  have L := k.l0 F
  have hI' : Iso (two α β) (automorphicInductionSatake F (sing c)) := L.trans _ _ _ hI ((k.l1 F K).aiI _ _ hbc)
  have hfo : FinOrd (sing c) := by
    apply finOrd_of_finOrd_induction (k.l1 F K)
    obtain ⟨N, hN, he⟩ := ho
    refine ⟨N, hN, ?_⟩
    filter_upwards [he, hI'] with v h3 h4
    rw [← h4]
    exact h3
  have hQ : Algebra.IsQuadraticExtension F K := { toFree := inferInstance, finrank_eq_two' := h2 }
  have hGal : IsGalois F K := inferInstance
  have hs := solv hGal (h2 ▸ Nat.prime_two)
  exact (hG.1 F).2.2.1 _ _ (L.symm _ _ hI') (hG.2 F K hGal hs _ ((hG.1 K).1 c hc hfo))

theorem step (k : CuspidalityInputs) (hY : PrimeCyclicExtensions) (hM : AdmissibleOfPrimeCyclic) (hC : TransferCuspidalityCriteria) (hD : GaloisTypePrimeDescent) (hAdm : SolubleTowers.Admissible F) {f : Form F}
    {α β : Pl F → ℂ} (hf : Par f (two α β)) (hnd : ¬ IsDihedral₂ α β) (ho : FinOrd (two α β)) (m : ℕ)
    (hcm : IsCuspidalFamily (sym α β m)) {c : Pl F → ℂ} (hc : IsNontrivialHeckeCharacter c) (n : ℕ) (hn : 0 < n) (hcn : ∀ᶠ v in cofinite, c v ^ n = 1)
    (htw : Iso (tw c (sym α β m)) (sym α β m))
    (hK : ∀ (K : Type) [Field K] [NumberField K] (f' : Form K) (α' β' : Pl K → ℂ), SolubleTowers.Admissible K →
      Par f' (two α' β') → FinOrd (two α' β') → ¬ IsCuspidalFamily (sym α' β' m) → GalSol (two α' β')) :
    GalSol (two α β) := by
  obtain ⟨K, iK, nK, alg, j, hG, hp, hNT, hbc⟩ := k.cf1 F c n hc hn hcn
  have hAK := hM F K hG hp hAdm
  have hc2 : IsCuspidalFamily (two α β) := ⟨f, hf⟩
  have h2 : IsCuspidalFamily (bc K (two α β)) :=
    (cusp_baseChange_iff_no_selfTwist k hY hC hAdm hG hp hc2).2 fun ⟨c', h1, _, h3⟩ => hnd ⟨c', h1, h3⟩
  have hs : ¬ IsCuspidalFamily (bc K (sym α β m)) := fun h =>
    (cusp_baseChange_iff_no_selfTwist k hY hC hAdm hG hp hcm).1 h ⟨c ^ j, hNT, hbc, SelfTwistInduction.twPow k c _ htw j⟩
  have hfo := finiteOrder_baseChange (k.l1 F K) ho
  have hgs : GalSol (bc K (two α β)) := by
    have h2' := h2
    rw [baseChangeSatake_two] at h2' hfo ⊢
    rw [bc_sym_eq_sym_up] at hs
    obtain ⟨f', hf'⟩ := h2'
    exact hK K f' _ _ hAK hf' hfo hs
  exact hD F K hAdm hG hp _ hc2 h2 hgs

theorem solubleGalois_of_tetrahedral (k : CuspidalityInputs) (hY : PrimeCyclicExtensions) (hM : AdmissibleOfPrimeCyclic) (hS : SymCrit) (hSD : SymDec) (hDI : DihedralIffInduced) (hC : TransferCuspidalityCriteria) (hG : SolubleGaloisTypeClosure)
    (hD : GaloisTypePrimeDescent) (hAdm : SolubleTowers.Admissible F) {f : Form F} {α β : Pl F → ℂ} (hf : Par f (two α β)) (ht : IsTetrahedral α β)
    (ho : FinOrd (two α β)) : GalSol (two α β) := by
  have hnd : ¬ IsDihedral₂ α β := ht.1
  obtain ⟨μ, hμ, h3, hi, -⟩ := (hSD F hAdm f α β hf).1 ht
  have hcm : IsCuspidalFamily (sym α β 2) := (symIff hS hAdm hf 2).2
    ⟨fun h => absurd h hnd, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
  refine step k hY hM hC hD hAdm hf hnd ho 2 hcm hμ 3 (by omega) h3 (twSym k ⟨f, hf⟩ hi) ?_
  intro K _ _ f' α' β' hAK hf' ho' hns
  refine solubleGalois_of_dihedral k hDI hG hAK hf' ?_ ho'
  by_contra hn
  exact hns ((symIff hS hAK hf' 2).2
    ⟨fun h => absurd h hn, fun _ => by omega, fun _ => by omega, fun _ => by omega⟩)

theorem solubleGalois_of_octahedral (k : CuspidalityInputs) (hY : PrimeCyclicExtensions) (hM : AdmissibleOfPrimeCyclic) (hS : SymCrit) (hSD : SymDec) (hDI : DihedralIffInduced) (hC : TransferCuspidalityCriteria) (hG : SolubleGaloisTypeClosure)
    (hD : GaloisTypePrimeDescent) (hAdm : SolubleTowers.Admissible F) {f : Form F} {α β : Pl F → ℂ} (hf : Par f (two α β)) (ht : IsOctahedral α β)
    (ho : FinOrd (two α β)) : GalSol (two α β) := by
  have hnd : ¬ IsDihedral₂ α β := ht.1
  have hnt : ¬ IsTetrahedral α β := ht.2.1
  obtain ⟨η, -, hη, h2, hi, -⟩ := (hSD F hAdm f α β hf).2.1 ht
  have hcm : IsCuspidalFamily (sym α β 3) := (symIff hS hAdm hf 3).2
    ⟨fun h => absurd h hnd, fun h => absurd h hnt, fun _ => by omega, fun _ => by omega⟩
  refine step k hY hM hC hD hAdm hf hnd ho 3 hcm hη 2 (by omega) h2 hi ?_
  intro K _ _ f' α' β' hAK hf' ho' hns
  by_cases h1 : IsDihedral₂ α' β'
  · exact solubleGalois_of_dihedral k hDI hG hAK hf' h1 ho'
  by_cases h2' : IsTetrahedral α' β'
  · exact solubleGalois_of_tetrahedral k hY hM hS hSD hDI hC hG hD hAK hf' h2' ho'
  exact absurd ((symIff hS hAK hf' 3).2
    ⟨fun h => absurd h h1, fun h => absurd h h2', fun _ => by omega, fun _ => by omega⟩) hns

theorem finOrd0 (k : CuspidalityInputs) (hS : SymCrit) (hAdm : SolubleTowers.Admissible F) {f : Form F} {α β : Pl F → ℂ}
    (hf : Par f (two α β)) (ht : IsTetrahedral α β ∨ IsOctahedral α β) {M : ℕ} (hM : 0 < M)
    (he : ∀ᶠ v in cofinite, (α v * β v) ^ M = 1) : FinOrd (two α β) := by
  have hu := (k.ops F).2.1
  have hnd : ¬ IsDihedral₂ α β := ht.elim (fun h => h.1) fun h => h.1
  have hnc : ¬ ∀ m, IsCuspidalFamily (sym α β m) := fun h => by
    rcases ht with ht | ht
    · have := ((symIff hS hAdm hf 3).1 (h 3)).2.1 ht
      omega
    · have := ((symIff hS hAdm hf 4).1 (h 4)).2.2.1 ht
      omega
  have hB : Bounded f := by
    by_contra hb
    exact hnc (((hS F hAdm f α β hf).2.2.2.1).2 ⟨fun h => hnd (SymPowerCuspidalityCriterion.of_dihedral hu hf h), hb⟩)
  obtain ⟨N, hN, hB⟩ := hB
  refine ⟨2 * N * M, by positivity, ?_⟩
  filter_upwards [hB, hf, he] with v ⟨x, y, hs, hxy⟩ hv hev
  have e := hu f v _ _ hs hv
  have hab : α v ^ N = β v ^ N := by
    have e' : ({x, y} : Multiset ℂ) = {α v, β v} := e
    have e2 : x = α v ∧ y = β v ∨ ¬ x = α v ∧ y = α v ∧ β v = x := by
      simpa [Multiset.insert_eq_cons, Multiset.cons_eq_cons] using e'
    rcases e2 with ⟨rfl, rfl⟩ | ⟨-, h1, h2⟩
    · exact hxy
    · rw [← h1, h2]
      exact hxy.symm
  have hm : (α v ^ N * β v ^ N) ^ M = 1 := by
    have : (α v ^ N * β v ^ N) ^ M = ((α v * β v) ^ M) ^ N := by ring
    rw [this, hev, one_pow]
  have ha : α v ^ (2 * N * M) = 1 := by
    have e1 : α v ^ (2 * N * M) = (α v ^ N * α v ^ N) ^ M := by ring
    have e2 : α v ^ N * α v ^ N = α v ^ N * β v ^ N := by rw [hab]
    rw [e1, e2, hm]
  have hb : β v ^ (2 * N * M) = 1 := by
    have e1 : β v ^ (2 * N * M) = (β v ^ N * β v ^ N) ^ M := by ring
    have e2 : β v ^ N * β v ^ N = α v ^ N * β v ^ N := by rw [hab]
    rw [e1, e2, hm]
  intro z hz
  simp only [two, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ha
  · exact hb

end

end FiniteOrderSolubleArtin

theorem finArtin : CuspidalityInputs → AdjunctionInExtensions → PrimeCyclicExtensions → AdmissibleOfPrimeCyclic → SymCrit → SymDec → DihedralIffInduced → TransferCuspidalityCriteria → SolubleGaloisTypeClosure → GaloisTypePrimeDescent → FinArtin := by
  intro k _ hY hM hS hSD hDI hC hG hD F _ _ hAdm f α β hf ht ⟨N, hN, he⟩
  have ho := FiniteOrderSolubleArtin.finOrd0 k hS hAdm hf ht hN he
  have hgs : GalSol (two α β) := ht.elim (fun h => FiniteOrderSolubleArtin.solubleGalois_of_tetrahedral k hY hM hS hSD hDI hC hG hD hAdm hf h ho)
    fun h => FiniteOrderSolubleArtin.solubleGalois_of_octahedral k hY hM hS hSD hDI hC hG hD hAdm hf h ho
  exact (hG.1 F).2.2.2 α β hgs

end TransferCuspidality
