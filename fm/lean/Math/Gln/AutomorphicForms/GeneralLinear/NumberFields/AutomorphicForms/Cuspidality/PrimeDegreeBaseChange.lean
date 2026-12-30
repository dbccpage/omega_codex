import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.TransitiveFixedPoints
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CuspidalSumPairings
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius
import Gln.AutomorphicForms.GeneralLinear.InducedSystems.TowerLemmas
open NumberField Filter MulAction
open RamanujanSelberg (Pl)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Mem
namespace PrimeDeg
variable {K : Type} (E N : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [Field N] [NumberField N] [Algebra K N] {γ : Sys K}

theorem cuspidalSum_one : IsWeaklyAutomorphic (ch 1 : Sys K) := wa_of_cuspidal isCuspidalSystem_one
theorem frob [IsGalois K N] (v : Pl K) : ∃ (Q : Pl N) (σ : Gal(N/K)), Q.under (𝓞 K) = v ∧ IsFr Q (placeAbsNorm₂ v) σ := by
  obtain ⟨Q, rfl⟩ := (s_fr K N).onto v
  exact ((s_fr K N).ex Q).elim fun σ h => ⟨Q, σ, rfl, h⟩

variable (r : Recip)
include r
theorem cuspidalSum_baseChange (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (res E γ) := ((r K E).2.2 γ _ h cuspidalSum_one).1
variable (K) in
theorem cuspidalSum_automorphicInduction_one : IsWeaklyAutomorphic (automorphicInduction K E (ch 1)) := ((r K E).2.2 _ _ cuspidalSum_one cuspidalSum_one).2.1
theorem pairing_baseChange_self₃ (h : IsWeaklyAutomorphic γ) : pr (res E γ) (res E γ) = pr (automorphicInduction K E (ch 1)) (tensorDualSystem γ) := by
  obtain ⟨a, b, c, d⟩ := (r K E).2.2 γ _ h (cuspidalSum_baseChange E r h)
  rw [← pairing_eq_of_pair ((c _).2 (pair_pairing a a))]
  exact pairing_eq_of_tr_mul_conj_eq b h (.of_forall fun v => by simp only [d, endo_eq, tr_hom, map_mul, Complex.conj_conj, Pi.mul_apply]; ring)
variable (K) in
theorem pairing_automorphicInduction_one : pr (automorphicInduction K E (ch 1)) (ch 1) = 1 := by
  have e : res E (ch 1 : Sys K) = ch 1 := funext fun v => by simp [res, ch]
  rw [pairing_eq_of_pair ((((r K E).2.2 _ _ cuspidalSum_one cuspidalSum_one).2.2.1 _).2 (pair_pairing cuspidalSum_one (cuspidalSum_baseChange E r cuspidalSum_one))), e, pairing_self_of_cuspidal isCuspidalSystem_one]
theorem pairing_baseChange_self (A : CuspidalMembershipRules K) {ε : Sys K} (w : IsWeaklyAutomorphic ε) (q : automorphicInduction K E (ch 1) =ᶠ[cofinite] ch 1 + ε) :
    pr (ch 1) ε = 0 ∧ ∀ γ : Sys K, IsWeaklyAutomorphic γ → pr (res E γ) (res E γ) = pr γ γ + pr ε (tensorDualSystem γ) := by
  refine ⟨?_, fun γ h => ?_⟩
  · have := pairing_automorphicInduction_one K E r
    rw [pairing_congr₂ (cuspidalSum_automorphicInduction_one K E r) cuspidalSum_one q .rfl, pairing_add_left₆ cuspidalSum_one w cuspidalSum_one, pairing_self_of_cuspidal isCuspidalSystem_one, pairing_comm₄] at this
    omega
  · have e := cuspidalSum_hom A h h
    rw [pairing_baseChange_self₃ E r h, endo_eq, pairing_congr₂ (cuspidalSum_automorphicInduction_one K E r) e q .rfl, pairing_add_left₆ cuspidalSum_one w e, pairing_one_hom h h]

variable [IsGalois K N] (cnt : Count) (mem : CuspidalMembershipAllFields) (hp : (Module.finrank K E).Prime) (cl : IsClosure K E N)
include cnt mem hp cl

theorem doubly (R0 : MainTheorems₃.PartialAllNumberFieldsTheorem) (c : St_char) (h : Doubly K E N) : ∃ α : Sys K, IsCuspidalSystem α ∧ automorphicInduction K E (ch 1) =ᶠ[cofinite] ch 1 + α ∧
    ∀ (f : RamanujanSelberg.Form K) γ, HasSatakeSystem f γ → (IsCuspidalSystem (res E γ) ↔ ¬ Member α (tensorDualSystem γ)) ∧ (f.n ^ 2 < Module.finrank K E → IsCuspidalSystem (res E γ)) := by
  obtain ⟨x⟩ := cl.1
  have cd := card K E N x
  have : Nontrivial (E →ₐ[K] N) := Finite.one_lt_card_iff_nontrivial.1 (cd ▸ hp.one_lt)
  obtain ⟨d, ρ, d0, ir, t⟩ := irr (Γ := Gal(N/K)) (E →ₐ[K] N) c h
  obtain ⟨R, A, P⟩ := R0.2.2.2
  obtain ⟨Y, α, T, hY, -, fit, -, -, -, -, one⟩ := P.strongArtin K N d ρ
  have cu : IsCuspidalSystem α := (((mem K).cu α).2 Y hY).1 ((one ir).1 d0)
  have dp : 1 + d = Module.finrank K E := by
    have := t 1
    rw [map_one, fx, fixedBy_one_eq_univ, Nat.card_univ, cd] at this
    exact_mod_cast (by simpa using this : (1 + d : ℂ) = (Module.finrank K E : ℕ))
  have ev : ∀ᶠ v in cofinite, (α v).card = d ∧ LanglandsGroupStatements.tr (automorphicInduction K E (ch 1)) v = LanglandsGroupStatements.tr (ch 1 + α) v := by
    filter_upwards [hY.2, cnt K E N cl.1] with v a b
    obtain ⟨Q, σ, q, f⟩ := frob N v
    have e := ((fit v _).1 a Q q σ).2 f
    refine ⟨by rw [← e, IsAlgClosed.card_roots_eq_natDegree]; simp, ?_⟩
    rw [b Q σ q f, tr_add, trace_rankOneSystem, Pi.add_apply, LanglandsGroupStatements.tr, ← e, ← Matrix.trace_eq_sum_roots_charpoly]
    exact (t σ).symm
  have q := eq_of_tr (cuspidalSum_automorphicInduction_one K E r) (cuspidalSum_one.add (wa_of_cuspidal cu)) (ev.mono fun _ a => a.2)
  obtain ⟨z, fm⟩ := pairing_baseChange_self E r (mem K) (wa_of_cuspidal cu) q
  refine ⟨α, cu, q, fun f γ o => ?_⟩
  have g : IsCuspidalSystem γ := ⟨f, o⟩
  have w := wa_of_cuspidal g
  have e : IsWeaklyAutomorphic (tensorDualSystem γ) := cuspidalSum_hom (mem K) w w
  have i : IsCuspidalSystem (res E γ) ↔ ¬ Member α (tensorDualSystem γ) := by
    rw [isCuspidalSystem_iff_pairing_eq_one (cuspidalSum_baseChange E r w), fm γ w, pairing_self_of_cuspidal g, member_iff cu e]; omega
  refine ⟨i, fun lt => i.2 fun ⟨_, ε, a, b⟩ => ?_⟩
  have := pairing_one_hom w w
  rw [pairing_self_of_cuspidal g, ← endo_eq, pairing_congr₂ cuspidalSum_one e .rfl b, pairing_add_right₅ cuspidalSum_one (wa_of_cuspidal cu) a] at this
  obtain ⟨-, ε', -, b'⟩ := (member_iff isCuspidalSystem_one a).2 (by omega)
  refine not_eventuallyEq_zero_of_cuspidal g ?_
  filter_upwards [o, b, b', ev] with v o b b' ev
  have := congrArg Multiset.card b
  rw [Pi.add_apply, b'] at this
  simp [tensorDualSystem, ten, cj, ch, o.1, ev.1] at this
  rw [pow_two] at lt
  omega

theorem soluble (ab : AbelianExtensionRules) (bu : St_burnside) (M : IntermediateField K N) [IsGalois K M] (hM : Module.finrank M N = Module.finrank K E) (g : IsCuspidalSystem γ) :
    IsCuspidalSystem (res E γ) ↔ ∀ (δ : Sys M) e, OnNorms M N e → Member δ (res M γ) → Member (tw δ e) (res M γ) → e =ᶠ[cofinite] 1 := by
  obtain ⟨x⟩ := cl.1
  have cd := card K E N x
  have : FaithfulSMul Gal(N/K) (E →ₐ[K] N) := ⟨fun {σ τ} h => inv_mul_eq_one.1 (cl.2 _ fun y => show (σ⁻¹ * τ) • y = y by rw [mul_smul, ← h, inv_smul_smul])⟩
  have fE := (bu Gal(N/K) (E →ₐ[K] N) (cd ▸ hp)).2 M.fixingSubgroup inferInstance (by rw [IsGalois.card_fixingSubgroup_eq_finrank, hM, cd])
  have fM := fixedPointCount_of_normal_stabilizer (Γ := Gal(N/K)) (M →ₐ[K] N) M.val M.fixingSubgroup inferInstance fun σ => by
    rw [IntermediateField.mem_fixingSubgroup_iff, AlgHom.ext_iff, Subtype.forall]; rfl
  have fN := fixedPointCount_of_normal_stabilizer (Γ := Gal(N/K)) (N →ₐ[K] N) (AlgHom.id K N) ⊥ inferInstance fun σ => by
    rw [Subgroup.mem_bot, AlgHom.ext_iff, AlgEquiv.ext_iff]; rfl
  rw [card K M N M.val] at fM
  rw [card K N N (AlgHom.id K N), ← Module.finrank_mul_finrank K M N, hM] at fN
  have d0 : 0 < Module.finrank K M := Module.finrank_pos
  generalize Module.finrank K M = d at fM fN d0
  have w := wa_of_cuspidal g
  have e : IsWeaklyAutomorphic (tensorDualSystem γ) := cuspidalSum_hom (mem K) w w
  have key : d * pr (res E γ) (res E γ) + pr (res M γ) (res M γ) = pr (res N γ) (res N γ) + d := by
    have s1 := IsWeaklyAutomorphic.sum (Finset.range d) (fun _ => automorphicInduction K E (ch 1)) fun _ _ => cuspidalSum_automorphicInduction_one K E r
    have s2 := IsWeaklyAutomorphic.sum (Finset.range d) (fun _ => (ch 1 : Sys K)) fun _ _ => cuspidalSum_one
    have := pairing_eq_of_tr_mul_conj_eq (s1.add (cuspidalSum_automorphicInduction_one K M r)) e (γ' := automorphicInduction K N (ch 1) + ∑ _i ∈ Finset.range d, ch 1) (δ' := tensorDualSystem γ) (by
      filter_upwards [cnt K E N cl.1, cnt K M N ⟨M.val⟩, cnt K N N ⟨AlgHom.id K N⟩] with v a b c
      obtain ⟨Q, σ, q, f⟩ := frob N v
      have a : _ = (fx (E →ₐ[K] N) σ : ℂ) := a Q σ q f
      have b : _ = (fx (M →ₐ[K] N) σ : ℂ) := b Q σ q f
      have c : _ = (fx (N →ₐ[K] N) σ : ℂ) := c Q σ q f
      congr 1
      simp only [tr_add, tr_sum, trace_rankOneSystem, Pi.add_apply, Finset.sum_apply, a, b, c, fM, fN, Subgroup.mem_bot]
      by_cases s : σ = 1
      · rw [s, fx, fixedBy_one_eq_univ, Nat.card_univ, cd]; simp
      · rw [fx, fE σ s]
        split_ifs <;> simp)
    rw [pairing_add_left₆ s1 (cuspidalSum_automorphicInduction_one K M r) e, pairing_add_left₆ (cuspidalSum_automorphicInduction_one K N r) s2 e, pairing_sum_left _ _ (fun _ _ => cuspidalSum_automorphicInduction_one K E r) e, pairing_sum_left _ _ (fun _ _ => cuspidalSum_one) e,
      ← pairing_baseChange_self₃ E r w, ← pairing_baseChange_self₃ M r w, ← pairing_baseChange_self₃ N r w, endo_eq, pairing_one_hom w w, pairing_self_of_cuspidal g] at this
    simpa using this
  obtain ⟨-, ε, a, b⟩ := (member_iff isCuspidalSystem_one (cuspidalSum_automorphicInduction_one M N r)).2 (by rw [pairing_comm₄, pairing_automorphicInduction_one M N r]; omega)
  obtain ⟨z, fm⟩ := pairing_baseChange_self N r (mem M) a b
  have w' := cuspidalSum_baseChange M r w
  have e' := cuspidalSum_hom (mem M) w' w'
  rw [← GeneralLinearForms.Proofs₂.InducedSystemsInTowers.part2 (M := M) (K := N) γ, fm _ w'] at key
  have : Fact (Module.finrank K E).Prime := ⟨hp⟩
  have cy := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank M N).trans hM)
  have ms := ((ab M N).2 fun σ τ => cy.commGroup.mul_comm σ τ).2
  have i : IsCuspidalSystem (res E γ) ↔ ¬ 0 < pr ε (hom (res M γ) (res M γ)) := by
    rw [isCuspidalSystem_iff_pairing_eq_one (cuspidalSum_baseChange E r w), ← endo_eq, ← Nat.mul_right_inj d0.ne']; omega
  generalize res M γ = γ' at *
  have tw_iff : ∀ e, IsWeaklyAutomorphic (ch e) → (Member (ch e) (hom γ' γ') ↔ ∃ δ, Member δ γ' ∧ Member (tw δ e) γ') := fun e k => by
    rw [member_iff (isCuspidalSystem_rankOneSystem k) e', pairing_ch_hom_eq_pairing_tw (mem M) w' w' k, pairing_pos_iff_exists_member (cuspidalSum_twist (mem M) w' k) w']
    exact ⟨fun ⟨α, s, t⟩ => ((member_tw_iff (mem M) k).1 s).imp fun _ u => ⟨u.1, member_congr t u.2 .rfl⟩, fun ⟨δ, s, t⟩ => ⟨_, member_tw (mem M) k s, t⟩⟩
  rw [i, pairing_pos_iff_exists_member a e']
  refine ⟨fun h δ e o s t => ?_, fun h ⟨α, s, t⟩ => ?_⟩
  · rcases (member_add cuspidalSum_one a).1 (member_congr ((ms _).2 ⟨e, o, .rfl⟩) .rfl b) with u | u
    · exact rankOneSystem_congr.1 ((member_iff_of_isCuspidalSystem isCuspidalSystem_one).1 u)
    · exact absurd ⟨_, u, (tw_iff e (wa_of_cuspidal o.1)).2 ⟨δ, s, t⟩⟩ h
  · obtain ⟨e, o, u⟩ := (ms α).1 (member_congr ((member_add cuspidalSum_one a).2 (.inr s)) .rfl b.symm)
    obtain ⟨δ, s', t'⟩ := (tw_iff e (wa_of_cuspidal o.1)).1 (member_congr t u .rfl)
    exact ((member_iff isCuspidalSystem_one a).1 (member_congr s (u.trans (rankOneSystem_congr.2 (h δ e o s' t'))) .rfl)).ne' z

omit r cnt mem in
theorem cases (bu : St_burnside) : Doubly K E N ∨ ∃ M : IntermediateField K N, IsGalois K M ∧ Module.finrank M N = Module.finrank K E := by
  obtain ⟨x⟩ := cl.1
  have cd := card K E N x
  have : FaithfulSMul Gal(N/K) (E →ₐ[K] N) := ⟨fun {σ τ} h => inv_mul_eq_one.1 (cl.2 _ fun y => show (σ⁻¹ * τ) • y = y by rw [mul_smul, ← h, inv_smul_smul])⟩
  exact (bu Gal(N/K) (E →ₐ[K] N) (cd ▸ hp)).1.imp id fun ⟨C, _, h⟩ =>
    ⟨IntermediateField.fixedField C, inferInstance, by rw [IntermediateField.finrank_fixedField_eq_card, h, cd]⟩
end PrimeDeg

theorem s_prime : St_prime := fun R0 c mem r cnt ab bu K E _ _ _ _ _ =>
  ⟨(r K E).1, fun g => ⟨(r K E).2.1 g, fun h => ((ab K E).2 h).1, (ab K E).1⟩, fun N _ _ _ _ hp cl =>
    ⟨PrimeDeg.cases E N hp cl bu, PrimeDeg.doubly E N r cnt mem hp cl R0 c, fun M _ hM _ g => PrimeDeg.soluble E N r cnt mem hp cl ab bu M hM g⟩⟩
end GeneralLinearForms.Cuspidal
