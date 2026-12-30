import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.ConjugateFrobeniusPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.ConstantsFinite
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.SubgroupFromParts
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.FrobeniusExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.Limit
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem pow_pow_eq_pow_pow_mod₅ {R : Type} [Monoid R] {p n : ℕ} {x : R} (hx : x ^ (p ^ n) = x) (d : ℕ) :
    x ^ (p ^ d) = x ^ (p ^ (d % n)) := by
  have key : ∀ q : ℕ, x ^ (p ^ (n * q)) = x := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]
  calc x ^ (p ^ d) = x ^ (p ^ (n * (d / n)) * p ^ (d % n)) := by rw [← pow_add, Nat.div_add_mod]
    _ = (x ^ (p ^ (n * (d / n)))) ^ (p ^ (d % n)) := pow_mul _ _ _
    _ = x ^ (p ^ (d % n)) := by rw [key]

theorem exists_fixingSubgroup_acts_on_constants_by_pow (p : ℕ) [Fact p.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
    [Algebra ka K] (hFF : B.IsFunField ka K) (M : IntermediateField K (HE.Cl K))
    [FiniteDimensional K M] :
    ∃ f : ℕ, 1 ≤ f ∧ (∀ s ∈ M.fixingSubgroup, ∀ x ∈ HE.kSet (K := K) p, x ^ (p ^ f) = x → s x = x) ∧
      ∃ g ∈ M.fixingSubgroup, ∀ x ∈ HE.kSet (K := K) p, g x = x ^ (p ^ f) := by
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨d0, hd0, hd⟩ := constantsAreFrobeniusRoots_holds p ka K hFF M inferInstance
  obtain ⟨g, hg, hgd⟩ := constant_field_degree_on_fixingSubgroup frobeniusPowerLifts_holds profiniteDegreeOfLevels_holds absoluteGaloisCompact_holds M d0 hd
    (ProfiniteInteger.ofNat d0) (fun n => ⟨1, by simp [ProfiniteInteger.ofNat, ZMod.val_natCast]⟩)
  refine ⟨d0, hd0, fun s hs x _ hxq => ?_, g, hg, fun x hx => ?_⟩
  · exact (IntermediateField.mem_fixingSubgroup_iff _ s).1 hs x ((hd x).2 hxq).1
  · obtain ⟨n, hn, hxn⟩ := hx
    rw [hgd ⟨n, hn⟩ x ⟨n, hn, hxn⟩ hxn]
    show x ^ (p ^ ((d0 : ZMod n)).val) = _
    rw [ZMod.val_natCast, ← pow_pow_eq_pow_pow_mod₅ hxn]
theorem frobeniusPowersConjugateGenusFree_of_five_parts (h2a : FrattiniTrivialLiftsOpen) (h2b : BurnsideFrattiniSeriesPower) (h3 : InnerOfProLPartInner) (h4 : SemidirectFrobeniusConjugacy)
    (h5 : ExistsFrobeniusDegreeMultiple) : FrobeniusPowersConjugateGenusFree := by
  intro p l ka K _ _ _ _ _ E _ _ _ _ _ _ π S PL hp hl hpl hFun hcont hsurj hInn hPLS hDen hFg D hDP
    hR hDeg H hHo hH1
  haveI : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have hN : π.ker.Normal := π.normal_ker
  have hker : IsClosed ((π.ker : Subgroup E) : Set E) := isClosed_singleton.preimage hcont
  obtain ⟨m, xs, -, hXi0, hDegK⟩ := hDeg
  choose Xi hXi using hXi0
  obtain ⟨-, -, -, -, -, -, hKmono, hKfin, -, hz⟩ := hR.2.1
  haveI := (hKfin m).1
  obtain ⟨H2, hH2o, hH2⟩ := h2a l E (HE.GK K) π hl hcont hsurj hFg
  set H0 : Subgroup (HE.GK K) := H ⊓ H2 ⊓ (D.Km m).fixingSubgroup with hH0
  have hH0o : IsOpen (H0 : Set (HE.GK K)) := by
    rw [hH0, Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hHo.inter hH2o).inter (D.Km m).fixingSubgroup_isOpen
  obtain ⟨EM, hEMfin, hEMU⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) (H0 : Set (HE.GK K))).1
    (hH0o.mem_nhds H0.one_mem)
  haveI := hEMfin
  set H' : Subgroup (HE.GK K) := EM.fixingSubgroup with hH'
  have hH'o : IsOpen (H' : Set (HE.GK K)) := EM.fixingSubgroup_isOpen
  have hH'H : ∀ g ∈ H', g ∈ H := fun g hg => (hEMU hg).1.1
  have hH'2 : ∀ g ∈ H', g ∈ H2 := fun g hg => (hEMU hg).1.2
  have hH'm : ∀ g ∈ H', g ∈ (D.Km m).fixingSubgroup := fun g hg => (hEMU hg).2
  have hbar : ∀ g ∈ HE.barPart (K := K) p H', g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup :=
    fun g hg => ⟨hH'm g hg.1, hg.2⟩
  obtain ⟨f, hf1, hqfix, g0, hg0, hg0q⟩ := exists_fixingSubgroup_acts_on_constants_by_pow p ka K hFun EM
  have hqmod : p ^ f % l = 1 := by
    obtain ⟨z, hzK, hzp⟩ := hz
    have hzfix : g0 z = z :=
      (IntermediateField.mem_fixingSubgroup_iff _ g0).1 (hH'm g0 hg0) z (hKmono (Nat.zero_le m) hzK)
    have hord : 1 ≤ (if l = 2 then 4 else l) := by
      split_ifs
      · omega
      · exact hl.one_lt.le
    have hzk : z ∈ HE.kSet (K := K) p := mem_kSet_of_pow_eq_one₂ hord hzp.pow_eq_one
    have hz0 : z ≠ 0 := hzp.ne_zero (by omega)
    have hzq : z ^ (p ^ f) = z := by rw [← hg0q z hzk, hzfix]
    have hpf : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp.pos
    have hz1 : z ^ (p ^ f - 1) = 1 := by
      have : z ^ (p ^ f - 1) * z = z := by rw [← pow_succ, Nat.sub_add_cancel hpf, hzq]
      exact mul_right_cancel₀ hz0 (this.trans (one_mul z).symm)
    have hdvd := hzp.dvd_of_pow_eq_one _ hz1
    have hldvd : l ∣ p ^ f - 1 := by
      split_ifs at hdvd with hl2
      · subst hl2; exact dvd_trans ⟨2, rfl⟩ hdvd
      · exact hdvd
    obtain ⟨c, hc⟩ := hldvd
    rw [show p ^ f = l * c + 1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hl.one_lt]
  let XiI : xs → ℕ → HE.GK K → HE.Cl K := fun j => Xi j.1 j.2
  obtain ⟨B, -, hBcls⟩ := h4 p l K hp hl hpl inferInstance H' (p ^ f) f
    (Subgroup.isClosed_of_isOpen _ hH'o) hf1 rfl hqmod hqfix ⟨g0, hg0, hg0q⟩ xs XiI
    (fun j c g hg => (hXi j.1 j.2).1 c g (hbar g hg))
    (fun j c g hg => (hXi j.1 j.2).2.1 c g (hbar g hg))
    (fun j c g hg h hh => (hXi j.1 j.2).2.2.1 c g (hbar g hg) h (hbar h hh))
    (fun j c => by
      obtain ⟨N, hNo, hNX⟩ := (hXi j.1 j.2).2.2.2.1 c
      exact ⟨N, hNo, fun g hg hgN => hNX g (hbar g hg) hgN⟩)
    (fun j c s hs g hg => (hXi j.1 j.2).2.2.2.2.1 c s (hH'm s hs) g (hbar g hg))
  obtain ⟨B0, hB0c, hB0⟩ := exists_isClosed_subgroup_eq_barPart p H' hH'o
  have hmul : ∀ (j : xs) c, ∀ g ∈ B0, ∀ h ∈ B0, XiI j c (g * h) = XiI j c g * XiI j c h :=
    fun j c g hg h hh => (hXi j.1 j.2).2.2.1 c g (hbar g ((hB0 g).1 hg)) h (hbar h ((hB0 h).1 hh))
  have hone : ∀ (j : xs) c, XiI j c 1 = 1 := by
    intro j c
    have h1b : (1 : HE.GK K) ∈ HE.barPart (K := K) p H' := ⟨H'.one_mem, fun x _ => rfl⟩
    exact map_one_eq_one_of_mul_on_subgroup_of_pow B0 (XiI j c) (hmul j c) (Nat.one_le_pow _ _ hl.pos)
      ((hXi j.1 j.2).1 c 1 (hbar 1 h1b))
  let P : Set (HE.GK K) :=
    (B0 : Set (HE.GK K)) ∩ ⋂ (j : xs), ⋂ (c : ℕ), {g | g ∈ B0 ∧ XiI j (c + 1) g = 1}
  have hPc : IsClosed P := by
    refine hB0c.inter (isClosed_iInter fun j => isClosed_iInter fun c => ?_)
    obtain ⟨N, hNo, hNX⟩ := (hXi j.1 j.2).2.2.2.1 (c + 1)
    exact isClosed_setOf_mem_and_eq_one B0 hB0c (XiI j (c + 1)) (hmul j (c + 1)) N hNo
      (fun g hg hgN => hNX g (hbar g ((hB0 g).1 hg)) hgN)
  have hK0 : ∀ k : HE.GK K, k ∈ HE.barPart (K := K) p H' → (∀ (j : xs) c, 1 ≤ c → XiI j c k = 1) →
      ∀ kh : E, π kh = k → actsInnerOn π.ker kh := by
    intro k hk hkX kh hkh
    have hkB : k ∈ B0 := (hB0 k).2 hk
    refine actsInnerOn_of_actsTriviallyModulo_frattini h2b h3 hl hcont hFg hker P hPc kh ?_ ?_
      (hH2 kh (by rw [hkh]; exact hH'2 k hk.1))
    · intro z
      rw [hkh]
      refine ⟨B0.zpow_mem hkB z, Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun c => ?_⟩
      exact zpow_mem_and_map_zpow_eq_one B0 (XiI j (c + 1)) (hmul j (c + 1)) (hone j (c + 1)) hkB
        (hkX j (c + 1) (by omega)) z
    · intro e' hPe hpro
      obtain ⟨hg0B, hgI⟩ := hPe
      have hgbar : π e' ∈ HE.barPart (K := K) p H' := (hB0 _).1 hg0B
      have hPro : HE.IsProLElement l (π e') := by
        intro N hNo
        obtain ⟨a, ha⟩ := hpro (N.comap π) (hNo.preimage hcont)
        exact ⟨a, by rw [Subgroup.mem_comap, map_pow] at ha; exact ha⟩
      have apply_eq_root_pow_mul : ∀ x ∈ xs, HE.InKummerKernel p l D m x (π e') := by
        intro x hx
        refine ((hXi x hx).2.2.2.2.2 (π e') (hbar _ hgbar)).2 fun c hc => ?_
        have := (Set.mem_iInter.1 (Set.mem_iInter.1 hgI ⟨x, hx⟩) (c - 1)).2
        rwa [Nat.sub_add_cancel hc] at this
      exact hH1 e' (hH'H _ hgbar.1) (hDegK (π e') (hbar _ hgbar) hPro apply_eq_root_pow_mul)
  have h5' := h5 p l K hp hl hpl PL hDen inferInstance H' (p ^ f) f hH'o hf1 rfl hqfix ⟨g0, hg0, hg0q⟩
  let Good : HE.GK K → Prop := fun b => ∀ S0 : Set (ValuationSubring K), S0.Finite →
    ∃ u ∈ PL, HE.below u ∉ S0 ∧ ∃ n d : ℕ, HE.DegIs p u n ∧ n = f * d ∧ ∃ ph ∈ H', HE.Fr p ph u n ∧
      ∃ z ∈ H', ∃ k ∈ HE.barPart (K := K) p H', (∀ (j : xs) c, 1 ≤ c → XiI j c k = 1) ∧
        ph = z * b ^ d * z⁻¹ * k
  have hpig : ∃ b ∈ B, Good b := by
    by_contra hno
    have hS : ∀ b ∈ B, ∃ Sb : Set (ValuationSubring K), Sb.Finite ∧ ∀ u ∈ PL, HE.below u ∉ Sb →
        ∀ n d : ℕ, HE.DegIs p u n → n = f * d → ∀ ph ∈ H', HE.Fr p ph u n → ∀ z ∈ H',
        ∀ k ∈ HE.barPart (K := K) p H', (∀ (j : xs) c, 1 ≤ c → XiI j c k = 1) →
        ph ≠ z * b ^ d * z⁻¹ * k := by
      intro b hb
      by_contra hc
      apply hno
      refine ⟨b, hb, fun S0 hS0 => ?_⟩
      by_contra hc2
      apply hc
      exact ⟨S0, hS0, fun u hu hbu n d hdeg hn ph hph hfr z hz k hk hkX heq =>
        hc2 ⟨u, hu, hbu, n, d, hdeg, hn, ph, hph, hfr, z, hz, k, hk, hkX, heq⟩⟩
    choose! Sb hSbf hSb using hS
    obtain ⟨u, hu, hbu, n, d, hdeg, hd, hn, ph, hph, hfr, hact⟩ :=
      h5' (⋃ b ∈ (B : Set (HE.GK K)), Sb b) (B.finite_toSet.biUnion fun b hb => hSbf b hb)
    obtain ⟨b, hb, z, hz, k, hk, hkX, heq⟩ := hBcls ph hph d hd hact
    exact hSb b hb u hu (fun h => hbu (Set.mem_biUnion (Finset.mem_coe.2 hb) h)) n d hdeg hn ph hph
      hfr z hz k hk hkX heq
  obtain ⟨b, -, hgood⟩ := hpig
  obtain ⟨u, hu, -, n, d, hdeg, hn, ph, hph, hfr, z, hz, k, hk, hkX, heq⟩ :=
    hgood ∅ Set.finite_empty
  refine ⟨u, hu, n, hdeg, fun S' hS' => ?_⟩
  obtain ⟨u', hu', hbu', n', d', hdeg', hn', ph', hph', hfr', z', hz', k', hk', hkX', heq'⟩ :=
    hgood S' hS'
  have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; have := hfr.1; omega)
  have hd1' : 1 ≤ d' := Nat.pos_of_ne_zero (by rintro rfl; have := hfr'.1; omega)
  refine ⟨u', hu', hbu', n', d', d, hdeg', hd1', hd1, by rw [hn, hn']; ring, ?_⟩
  intro e e' he he'
  obtain ⟨bh, hbh⟩ := hsurj b
  obtain ⟨zh, hzh⟩ := hsurj z
  obtain ⟨zh', hzh'⟩ := hsurj z'
  obtain ⟨kh, hkh⟩ := hsurj k
  obtain ⟨kh', hkh'⟩ := hsurj k'
  have hs : ∀ (e0 : E) (u0 : ValuationSubring (HE.Cl K)) (n0 : ℕ) (ph0 : HE.GK K) (zh0 kh0 : E)
      (d0 : ℕ), actsInnerOn π.ker kh0 → HE.Fr p (π e0) u0 n0 → HE.Fr p ph0 u0 n0 → u0 ∈ PL →
      ph0 = π zh0 * b ^ d0 * (π zh0)⁻¹ * π kh0 → outerEqOn π.ker e0 (zh0 * bh ^ d0 * zh0⁻¹) := by
    intro e0 u0 n0 ph0 zh0 kh0 d0 hk0 hfe hfp hu0 heq0
    have hcc : π (zh0 * bh ^ d0 * zh0⁻¹ * kh0) = ph0 := by
      rw [heq0, map_mul, map_mul, map_mul, map_inv, map_pow, hbh]
    have hfp' : HE.Fr p (π (zh0 * bh ^ d0 * zh0⁻¹ * kh0)) u0 n0 := by rw [hcc]; exact hfp
    have hin := inertAt_inv_mul_of_frobenius₂ hfe hfp'
    have hnt : u0 ≠ ⊤ := fun h => hDen.1 (h ▸ hu0)
    obtain ⟨f1, hf1', hF1⟩ := hInn u0 hnt (hPLS u0 hu0) (e0⁻¹ * (zh0 * bh ^ d0 * zh0⁻¹ * kh0))
      (by rw [map_mul, map_inv]; exact hin)
    have h1 : outerEqOn π.ker (zh0 * bh ^ d0 * zh0⁻¹ * kh0) e0 := by
      have := outerEqOn_of_mul hN e0 _ ⟨f1, hf1', hF1⟩
      rwa [mul_inv_cancel_left] at this
    have h2 : outerEqOn π.ker (zh0 * bh ^ d0 * zh0⁻¹ * kh0) (zh0 * bh ^ d0 * zh0⁻¹) :=
      outerEqOn_of_mul hN _ kh0 hk0
    exact outerEqOn_trans hN (outerEqOn_symm hN h1) h2
  have A := hs e u n ph zh kh d (hK0 k hk hkX kh hkh) he hfr hu (by rw [hzh, hkh]; exact heq)
  have A' := hs e' u' n' ph' zh' kh' d' (hK0 k' hk' hkX' kh' hkh') he' hfr' hu'
    (by rw [hzh', hkh']; exact heq')
  have Ap := outerEqOn_pow hN A d'
  have Ap' := outerEqOn_pow hN A' d
  set w := zh * zh'⁻¹ with hw
  have C := outerEqOn_conj hN w (outerEqOn_symm hN Ap')
  have eqg : (zh * bh ^ d * zh⁻¹) ^ d' = w * (zh' * bh ^ d' * zh'⁻¹) ^ d * w⁻¹ := by
    rw [hw, conj_pow, conj_pow, ← pow_mul, ← pow_mul, mul_comm d d']
    group
  rw [eqg] at Ap
  obtain ⟨f0, hf0, H0⟩ := outerEqOn_trans hN Ap C
  refine ⟨w, f0, hf0, fun x hx => ?_⟩
  rw [H0 x hx]
  group


theorem cuspsAreConstants_of_frobeniusDegreeMultiple (h2a : FrattiniTrivialLiftsOpen) (h2b : BurnsideFrattiniSeriesPower) (h3 : InnerOfProLPartInner) (h4 : SemidirectFrobeniusConjugacy)
    (h5 : ExistsFrobeniusDegreeMultiple) (hF : NormedTupleGroupFinGenProL) (hI : ConjugationKeepsInertiaClasses) (h6 : NormedTuplesMatch) : CuspsAreConstants :=
  cuspsAreConstants_of_genusFree_statements (frobeniusPowersConjugateGenusFree_of_five_parts h2a h2b h3 h4 h5) hF hI h6

end HR
end G
end PadicSections
