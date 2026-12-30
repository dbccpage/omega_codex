import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TeichmullerLift.LinearIndependence
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem absoluteFrobeniusOnBaseRing_isAwayFromConstantTerms (hO : WittLiftExists) (hF : WittLiftInjectiveFrobeniusBound) : AbsoluteFrobeniusOnBaseRing := by
  intro l e _ B _ O sh k ϖ q R _ D te θ R₀ hB he hR0
  obtain ⟨om, hom⟩ := hO l B O sh k ϖ q R D te θ hB
  obtain ⟨hinj, hmono⟩ := hF l B O sh k ϖ q R D te θ hB om hom
  have hl : l.Prime := Fact.out
  have hCO : CharP O l := (CharP.charP_iff_prime_eq_zero hl).2 (natCast_prime_tiltIntegers_eq_zero D)
  have hcpl := D.uf.2.2.1
  have hl0 : ((l : ℕ) : k.1) ≠ 0 := by exact_mod_cast hl.ne_zero
  set a : R := D.al ((l : ℕ) : k.1)⁻¹ with ha
  have hla : a * ((l : ℕ) : R) = 1 := by
    rw [ha, ← map_natCast D.al l, ← map_mul, inv_mul_cancel₀ hl0, map_one]
  have homl : ∀ N : ℕ, om (((l : ℕ) : WittVector l O) ^ N) = ((l : ℕ) : R) ^ N := fun N => by
    rw [map_pow, map_natCast]
  let Fw : WittVector l O →+* WittVector l O := WittVector.map (frobenius O l)
  have hFw : ∀ x i, (Fw x).coeff i = x.coeff i ^ l := fun x i => by
    simp [Fw, WittVector.map_coeff, frobenius_def]
  have hFl : ∀ N : ℕ, Fw (((l : ℕ) : WittVector l O) ^ N) = ((l : ℕ) : WittVector l O) ^ N := fun N => by
    rw [map_pow, map_natCast]
  have hcan : ∀ (M N : ℕ) (v : R), a ^ (M + N) * (((l : ℕ) : R) ^ N * v) = a ^ M * v := fun M N v => by
    calc a ^ (M + N) * (((l : ℕ) : R) ^ N * v) = a ^ M * ((a * ((l : ℕ) : R)) ^ N) * v := by ring
      _ = a ^ M * v := by rw [hla, one_pow, mul_one]
  have hcan2 : ∀ (M N : ℕ) (v : R), ((l : ℕ) : R) ^ (M + N) * (a ^ M * v) = ((l : ℕ) : R) ^ N * v :=
    fun M N v => by
      calc ((l : ℕ) : R) ^ (M + N) * (a ^ M * v) = (a * ((l : ℕ) : R)) ^ M * (((l : ℕ) : R) ^ N * v) := by ring
        _ = _ := by rw [hla, one_pow, one_mul]
  have raise : ∀ (M N : ℕ) (x : WittVector l O),
      a ^ M * om x = a ^ (M + N) * om (((l : ℕ) : WittVector l O) ^ N * x) := fun M N x => by
    rw [map_mul, homl, hcan]
  have hwd : ∀ (M M' : ℕ) (x x' : WittVector l O), a ^ M * om x = a ^ M' * om x' →
      a ^ M * om (Fw x) = a ^ M' * om (Fw x') := by
    intro M M' x x' h
    have h1 : om (((l : ℕ) : WittVector l O) ^ M' * x) = om (((l : ℕ) : WittVector l O) ^ M * x') := by
      rw [map_mul, map_mul, homl, homl, ← hcan2 M M' (om x), h, Nat.add_comm, hcan2]
    have hx : ((l : ℕ) : WittVector l O) ^ M' * x = ((l : ℕ) : WittVector l O) ^ M * x' :=
      sub_eq_zero.1 (hinj _ (by rw [map_sub, h1, sub_self]))
    have h2 : om (Fw (((l : ℕ) : WittVector l O) ^ M' * x)) = om (Fw (((l : ℕ) : WittVector l O) ^ M * x')) := by
      rw [hx]
    simp only [map_mul, map_pow, map_natCast] at h2
    rw [← hcan M M' (om (Fw x)), h2, Nat.add_comm, hcan]
  obtain ⟨Φ0, hΦ0⟩ : ∃ Φ0 : R → R, ∀ (M : ℕ) (x : WittVector l O), Φ0 (a ^ M * om x) = a ^ M * om (Fw x) := by
    refine ⟨fun z => if h : ∃ (M : ℕ) (x : WittVector l O), z = a ^ M * om x then
      a ^ (Classical.choose h) * om (Fw (Classical.choose (Classical.choose_spec h))) else 0, ?_⟩
    intro M x
    have h : ∃ (M' : ℕ) (x' : WittVector l O), a ^ M * om x = a ^ M' * om x' := ⟨M, x, rfl⟩
    simp only [dif_pos h]
    exact hwd _ _ _ _ (Classical.choose_spec (Classical.choose_spec h)).symm
  have hcl : IsClosed (R₀ : Set R) := by rw [hR0]; exact Subring.isClosed_topologicalClosure _
  have hgen : Subring.closure (insert a (Set.range fun b => ((te b : D.A) : R))) ≤ R₀ := by
    rw [hR0]; exact Subring.le_topologicalClosure _
  have haR : a ∈ R₀ := hgen (Subring.subset_closure (Set.mem_insert _ _))
  have hteR : ∀ b, ((te b : D.A) : R) ∈ R₀ := fun b =>
    hgen (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  have homR : ∀ x, om x ∈ R₀ := by
    intro x
    have hd : ∀ i, IntegralFrobeniusInvPow D i (x.coeff i) ^ (l ^ i) = x.coeff i := fun i => by
      have := integralFrobeniusInvPow_add_pow D 0 i (x.coeff i)
      rwa [Nat.zero_add, integralFrobeniusInvPow_zero] at this
    refine hcl.mem_of_tendsto (hom.2.2 x _ hd).tendsto_sum_nat (Eventually.of_forall fun N => ?_)
    exact R₀.sum_mem (fun i _ => R₀.mul_mem (R₀.pow_mem (natCast_mem R₀ l) i) (hteR _))
  have hSR : ∀ (M : ℕ) (x : WittVector l O), a ^ M * om x ∈ R₀ := fun M x => R₀.mul_mem (R₀.pow_mem haR M) (homR x)
  let S : Subring R :=
    { carrier := {z | ∃ (M : ℕ) (x : WittVector l O), z = a ^ M * om x}
      mul_mem' := by
        rintro _ _ ⟨M, x, rfl⟩ ⟨M', x', rfl⟩
        exact ⟨M + M', x * x', by rw [map_mul, pow_add]; ring⟩
      one_mem' := ⟨0, 1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨M, x, rfl⟩ ⟨M', x', rfl⟩
        refine ⟨M + M', ((l : ℕ) : WittVector l O) ^ M' * x + ((l : ℕ) : WittVector l O) ^ M * x', ?_⟩
        rw [raise M M' x, raise M' M x', map_add, mul_add, Nat.add_comm M' M]
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨M, x, rfl⟩
        exact ⟨M, -x, by rw [map_neg]; ring⟩ }
  have hgenS : Subring.closure (insert a (Set.range fun b => ((te b : D.A) : R))) ≤ S := by
    rw [Subring.closure_le]
    intro z hz
    rcases hz with rfl | ⟨b, rfl⟩
    · exact ⟨1, 1, by simp⟩
    · exact ⟨0, WittVector.teichmuller l b, by rw [hom.2.1]; simp⟩
  have hR0S : ∀ z ∈ R₀, z ∈ closure (S : Set R) := by
    intro z hz
    rw [hR0] at hz
    exact (Subring.topologicalClosure_minimal _ (hgenS.trans (Subring.le_topologicalClosure S))
      (Subring.isClosed_topologicalClosure S)) hz
  let S' : Subring R₀ := S.comap R₀.subtype
  have hS'mem : ∀ z : S', ∃ (M : ℕ) (x : WittVector l O), ((z : R₀) : R) = a ^ M * om x := fun z => z.2
  have hΦR : ∀ z : S', Φ0 ((z : R₀) : R) ∈ R₀ := fun z => by
    obtain ⟨M, x, hz⟩ := hS'mem z
    rw [hz, hΦ0]; exact hSR M (Fw x)
  let f : S' →+* R₀ :=
    { toFun := fun z => ⟨Φ0 ((z : R₀) : R), hΦR z⟩
      map_one' := by
        apply Subtype.ext
        show Φ0 1 = 1
        have e1 : (1 : R) = a ^ 0 * om 1 := by simp
        rw [e1, hΦ0]; simp
      map_mul' := by
        intro z z'
        apply Subtype.ext
        obtain ⟨M, x, hz⟩ := hS'mem z
        obtain ⟨M', x', hz'⟩ := hS'mem z'
        show Φ0 (((z : R₀) : R) * ((z' : R₀) : R)) = Φ0 ((z : R₀) : R) * Φ0 ((z' : R₀) : R)
        rw [hz, hz', hΦ0, hΦ0]
        have e1 : a ^ M * om x * (a ^ M' * om x') = a ^ (M + M') * om (x * x') := by
          rw [map_mul, pow_add]; ring
        rw [e1, hΦ0, map_mul, map_mul, pow_add]; ring
      map_zero' := by
        apply Subtype.ext
        show Φ0 0 = 0
        have e1 : (0 : R) = a ^ 0 * om 0 := by simp
        rw [e1, hΦ0]; simp
      map_add' := by
        intro z z'
        apply Subtype.ext
        obtain ⟨M, x, hz⟩ := hS'mem z
        obtain ⟨M', x', hz'⟩ := hS'mem z'
        show Φ0 (((z : R₀) : R) + ((z' : R₀) : R)) = Φ0 ((z : R₀) : R) + Φ0 ((z' : R₀) : R)
        rw [hz, hz', hΦ0, hΦ0]
        have e1 : a ^ M * om x + a ^ M' * om x' =
            a ^ (M + M') * om (((l : ℕ) : WittVector l O) ^ M' * x + ((l : ℕ) : WittVector l O) ^ M * x') := by
          rw [raise M M' x, raise M' M x']
          simp only [map_add, map_mul, homl]
          rw [Nat.add_comm M' M]; ring
        have e2 : a ^ M * om (Fw x) + a ^ M' * om (Fw x') =
            a ^ (M + M') * om (Fw (((l : ℕ) : WittVector l O) ^ M' * x + ((l : ℕ) : WittVector l O) ^ M * x')) := by
          rw [raise M M' (Fw x), raise M' M (Fw x')]
          simp only [map_add, map_mul, hFl, homl]
          rw [Nat.add_comm M' M]; ring
        rw [e1, hΦ0, e2] }
  have hbd : ∀ z : S', ‖f z‖ ≤ 1 * ‖z‖ := by
    intro z
    obtain ⟨M, x, hz⟩ := hS'mem z
    show ‖Φ0 ((z : R₀) : R)‖ ≤ 1 * ‖((z : R₀) : R)‖
    rw [hz, hΦ0, one_mul, ha, ← map_pow, (D.nr _).1, (D.nr _).1]
    gcongr
    exact hmono x (Fw x) (hFw x)
  have huc : UniformContinuous f := AddMonoidHomClass.uniformContinuous_of_bound f 1 hbd
  have ue : IsUniformInducing S'.subtype := isUniformEmbedding_subtype_val.isUniformInducing
  have dr : DenseRange S'.subtype := by
    rw [Metric.denseRange_iff]
    intro w r hr
    obtain ⟨s, hsS, hs⟩ := Metric.mem_closure_iff.1 (hR0S _ w.2) r hr
    obtain ⟨M, x, rfl⟩ := hsS
    exact ⟨⟨⟨a ^ M * om x, hSR M x⟩, ⟨M, x, rfl⟩⟩, hs⟩
  have hcR : CompleteSpace R₀ := hcl.completeSpace_coe
  refine ⟨IsDenseInducing.extendRingHom ue dr huc, (uniformContinuous_uniformly_extend ue dr huc).continuous, ?_⟩
  intro b hb
  have hbS : (⟨((te b : D.A) : R), hb⟩ : R₀) ∈ S' := ⟨0, WittVector.teichmuller l b, by rw [hom.2.1]; simp⟩
  have e1 := IsDenseInducing.extend_eq (ue.isDenseInducing dr) huc.continuous (⟨_, hbS⟩ : S')
  show (((ue.isDenseInducing dr).extend f ⟨((te b : D.A) : R), hb⟩ : R₀) : R) = _
  rw [show (⟨((te b : D.A) : R), hb⟩ : R₀) = S'.subtype ⟨_, hbS⟩ from rfl, e1]
  show Φ0 ((te b : D.A) : R) = _
  have e2 : ((te b : D.A) : R) = a ^ 0 * om (WittVector.teichmuller l b) := by rw [hom.2.1]; simp
  have e3 : Fw (WittVector.teichmuller l b) = WittVector.teichmuller l (b ^ l) := by
    simp [Fw, WittVector.map_teichmuller, frobenius_def]
  rw [e2, hΦ0, e3, hom.2.1, pow_zero, one_mul, map_pow]
  simp [hom.2.1]
end PadicSections.G.LocalCurveModels
