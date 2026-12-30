import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Complements.Basic
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter MulAction
open RamanujanSelberg (Pl RealIsobaricSum Sat)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.CuspA
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Cuspidal
open GeneralLinearForms.Cuspidal.Mem hiding pairing_baseChange₂

section
variable (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
def RecipAt : Prop := AnyBase K E ∧ (IsGalois K E → GaloisInd K E) ∧
  ∀ (γ : Sys K) (δ : Sys E), IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → IsWeaklyAutomorphic (res E γ) ∧ IsWeaklyAutomorphic (automorphicInduction K E δ) ∧ (∀ m, Pair (automorphicInduction K E δ) γ m ↔ Pair δ (res E γ) m) ∧
    LanglandsGroupStatements.tr (automorphicInduction K E (res E γ)) = LanglandsGroupStatements.tr γ * LanglandsGroupStatements.tr (automorphicInduction K E (ch 1))
variable {K E}
theorem mem [Footing] (G : Good K) : CuspidalMembershipRules K := (GoodField₂.s_mem K G).1
theorem artin [Footing] (G : Good K) : LocalRootRules K ∧ ∃ R A, MainTheorems₃.StrongArtin R A K := by
  obtain ⟨⟨-, -, -, -, h⟩, R, A, -, h'⟩ := Footing.fields
  exact ⟨(h K G).1.systems, R, A, (h' K G).1.artin.1⟩
theorem recipAt [Footing] (G : Good K) (GE : Good E) : RecipAt K E := by
  obtain ⟨-, R, A, -, h⟩ := Footing.fields
  have L := (h K G).1
  have wi : ∀ δ, IsWeaklyAutomorphic δ → IsWeaklyAutomorphic (automorphicInduction K E δ) := fun δ h => (L.induction E δ h (.inl GE)).1
  have wr := fun γ h => (L.baseChange E GE γ h).1
  refine ⟨(GoodField₂.s_mem K G).2.2 E GE, fun _ δ d => ⟨baseChange_automorphicInduction δ, ?_⟩, fun γ δ g d => ⟨wr γ g, wi δ d, pair_automorphicInduction_iff d (wr γ g), trace_automorphicInduction_baseChange γ⟩⟩
  · have w := wr _ (wi δ d)
    have n : pr (automorphicInduction K E δ) (automorphicInduction K E δ) = pr δ δ + ∑ σ ∈ Finset.univ.erase (1 : Gal(E/K)), pr δ (moved σ δ) := by
      rw [pairing_ai_eq_pairing_res d w, pairing_congr₂ d w .rfl (baseChange_automorphicInduction δ), pairing_sum_right _ _ d fun σ _ => cuspidalSum_moved σ d, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1), moved_one]
    have z : pr δ δ = 0 → pr (automorphicInduction K E δ) (automorphicInduction K E δ) = 0 := fun h => by rw [pairing_ai_eq_pairing_res d w, pairing_eq_zero_of_left_eventuallyEq_zero w ((pairing_self_eq_zero_iff d).1 h)]
    rw [isCuspidalSystem_iff_pairing_eq_one (wi δ d)]
    refine ⟨fun h => ?_, fun ⟨h, k⟩ => ?_⟩
    · have c1 : pr δ δ = 1 := by omega
      have c := (isCuspidalSystem_iff_pairing_eq_one d).2 c1
      refine ⟨c, fun σ s => not_not.1 fun ne => ((pairing_pos_iff_of_cuspidal c (cuspidal_moved σ c)).2 s.symm).ne' ?_⟩
      exact Finset.sum_eq_zero_iff.1 (by omega : ∑ σ ∈ Finset.univ.erase (1 : Gal(E/K)), pr δ (moved σ δ) = 0) σ (by simpa using ne)
    · rw [n, pairing_self_of_cuspidal h, Nat.add_eq_left]
      refine Finset.sum_eq_zero fun σ s => ?_
      rw [pairing_of_cuspidal_eq_ite h (cuspidal_moved σ h), ite_eq_right fun e => (Finset.mem_erase.1 s).1 (k σ e.symm)]
end

namespace Abel
open GeneralLinearForms.Cuspidal.Mem (pairing_baseChange₂)
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E]

theorem chars [Footing] (G : Good K) (r : RecipAt K E) (c : ∀ σ τ : Gal(E/K), σ * τ = τ * σ) : ∃ (ι : Type) (_ : AddCommGroup ι) (_ : Fintype ι) (e : ι → Pl K → ℂ),
    Fintype.card ι = Module.finrank K E ∧ e 0 = 1 ∧ (∀ i j, e (i + j) = e i * e j) ∧ (∀ i, IsCuspidalSystem (ch (e i))) ∧ automorphicInduction K E (ch 1) =ᶠ[cofinite] ∑ i, ch (e i) := by
  obtain ⟨A, _, _, P⟩ := artin G
  let : CommGroup Gal(E/K) := { mul_comm := c }
  choose Q hQ using (s_fr K E).onto
  choose F hF using fun v => (s_fr K E).ex (Q v)
  simp only [hQ] at hF
  have cd : Fintype.card (Additive Gal(E/K)) = Module.finrank K E := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_eq_fintype_card]; rfl
  have cu : ∀ ψ : AddChar (Additive Gal(E/K)) ℂ, IsCuspidalSystem (ch fun v => ψ (.ofMul (F v))) := fun ψ => by
    obtain ⟨Y, γ, -, h, -, s, -⟩ := P E 1 (Cuspidal.Abel.line ⟨⟨fun g => ψ (.ofMul g), ψ.map_zero_eq_one⟩, fun g g' => ψ.map_add_eq_mul _ _⟩ fun g => ψ.norm_apply _)
    refine isCuspidalSystem_rankOneSystem ((A.sat Y γ h).1.congr (h.2.mono fun v hv => ?_))
    rw [← ((s v _).1 hv (Q v) (hQ v) (F v)).2 (hF v)]
    simp [Cuspidal.Abel.line, ch, Matrix.charpoly, Matrix.det_unique]
  refine ⟨AddChar (Additive Gal(E/K)) ℂ, inferInstance, inferInstance, _, AddChar.card_eq.trans cd, rfl, fun _ _ => rfl, cu, ?_⟩
  refine eq_of_tr (r.2.2 0 _ cuspidalSum_zero (wa_of_cuspidal isCuspidalSystem_one)).2.1 (IsWeaklyAutomorphic.sum _ _ fun i _ => wa_of_cuspidal (cu i)) ((count K E E ⟨AlgHom.id K E⟩).mono fun v h => ?_)
  rw [h _ _ (hQ v) (hF v), tr_sum]
  simp only [trace_rankOneSystem, Finset.sum_apply, AddChar.sum_apply_eq_ite, cd]
  have i : ∀ x : E →ₐ[K] E, (F v).toAlgHom.comp x = x ↔ Additive.ofMul (F v) = 0 := fun x =>
    ⟨fun e => AlgEquiv.ext ((Algebra.IsAlgebraic.algHom_bijective x).2.forall.2 (DFunLike.congr_fun e)), fun e => by rw [show F v = 1 from e]; rfl⟩
  simp only [i]
  split_ifs with z
  · simp [z, card_emb (AlgHom.id K E)]
  · simp [z]

omit [IsGalois K E] in
theorem member_norms {e : Pl K → ℂ} (c : IsCuspidalSystem (ch e)) (w : IsWeaklyAutomorphic (automorphicInduction K E (ch 1))) (w' : IsWeaklyAutomorphic (res E (ch e))) : Member (ch e) (automorphicInduction K E (ch 1)) ↔ OnNorms K E e := by
  rw [member_iff c w, pairing_comm₄, pairing_ai_eq_pairing_res (wa_of_cuspidal isCuspidalSystem_one) w', pairing_pos_iff_of_cuspidal isCuspidalSystem_one (by rw [baseChange_rankOneSystem] at w' ⊢; exact isCuspidalSystem_rankOneSystem w'), OnNorms, and_iff_right c]
  exact eventuallyEq_comm

theorem main [Footing] (G : Good K) (A : CuspidalMembershipRules K) (r : RecipAt K E) (c : ∀ σ τ : Gal(E/K), σ * τ = τ * σ) :
    (AbelianBase K E ∧ ∀ α, Member α (automorphicInduction K E (ch 1)) ↔ ∃ e, OnNorms K E e ∧ α =ᶠ[cofinite] ch e) ∧
      ((Module.finrank K E).Prime → ∀ γ : Sys K, IsCuspidalSystem γ → pr (res E γ) (res E γ) = 1 ∨ pr (res E γ) (res E γ) = Module.finrank K E) := by
  obtain ⟨ι, _, _, e, cd, e0, ea, cu, s⟩ := chars G r c
  obtain ⟨any, -, t⟩ := r
  have wr : ∀ γ : Sys K, IsCuspidalSystem γ → IsWeaklyAutomorphic (res E γ) := fun γ h => (t γ 0 (wa_of_cuspidal h) cuspidalSum_zero).1
  have w1 := (t 0 _ cuspidalSum_zero (wa_of_cuspidal isCuspidalSystem_one)).2.1
  have mem : ∀ α, Member α (automorphicInduction K E (ch 1)) ↔ ∃ i, α =ᶠ[cofinite] ch (e i) := fun α => by
    refine Iff.trans ⟨(member_congr · .rfl s), (member_congr · .rfl s.symm)⟩ ?_
    simp [member_sum _ _ fun i _ => wa_of_cuspidal (cu i), member_iff_of_isCuspidalSystem (cu _)]
  have on : ∀ i, OnNorms K E (e i) := fun i => (member_norms (cu i) w1 (wr _ (cu i))).1 ((mem _).2 ⟨i, .rfl⟩)
  have mem' : ∀ α, Member α (automorphicInduction K E (ch 1)) ↔ ∃ e, OnNorms K E e ∧ α =ᶠ[cofinite] ch e := fun α =>
    ⟨fun h => ((mem α).1 h).elim fun i k => ⟨_, on i, k⟩, fun ⟨x, o, k⟩ => member_congr ((member_norms o.1 w1 (wr _ o.1)).2 o) k.symm .rfl⟩
  have n : ∀ γ γ' : Sys K, IsCuspidalSystem γ → IsCuspidalSystem γ' → pr (res E γ) (res E γ') = ∑ i, if tw γ (e i) =ᶠ[cofinite] γ' then 1 else 0 := fun γ γ' g g' => by
    have h := cuspidalSum_hom A (wa_of_cuspidal g') (wa_of_cuspidal g)
    rw [pairing_baseChange₂ (wr γ g) (wr γ' g'), pairing_congr₂ w1 h s .rfl, pairing_sum_left _ _ (fun i _ => wa_of_cuspidal (cu i)) h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairing_ch_hom_eq_pairing_tw A (wa_of_cuspidal g) (wa_of_cuspidal g') (wa_of_cuspidal (cu i)), pairing_of_cuspidal_eq_ite ((isCuspidalSystem_twist_iff A (wa_of_cuspidal g) (wa_of_cuspidal (cu i))).2 g) g']
  refine ⟨⟨fun γ g => ⟨?_, fun γ' g' => ⟨fun h => ?_, fun ⟨x, o, k⟩ => (res_tw_norms o γ).symm.trans (res_congr k)⟩⟩, mem'⟩, fun p γ g => ?_⟩
  · have f : ∀ x, IsCuspidalSystem (ch x) → (Member (ch x) (Cuspidal.tensorDualSystem γ) ↔ tw γ x =ᶠ[cofinite] γ) := fun x k => by
      rw [endo_eq, member_iff k (cuspidalSum_hom A (wa_of_cuspidal g) (wa_of_cuspidal g)), pairing_ch_hom_eq_pairing_tw A (wa_of_cuspidal g) (wa_of_cuspidal g) (wa_of_cuspidal k), pairing_pos_iff_of_cuspidal ((isCuspidalSystem_twist_iff A (wa_of_cuspidal g) (wa_of_cuspidal k)).2 g) g]
    rw [any γ (wa_of_cuspidal g), and_iff_right g]
    refine ⟨fun h ⟨x, o, k⟩ => k.2.1 (rankOneSystem_congr.1 (h _ ((mem' _).2 ⟨x, o, .rfl⟩) ((f x o.1).2 k.2.2))), fun h α a b => ?_⟩
    obtain ⟨x, o, k⟩ := (mem' α).1 a
    exact k.trans (rankOneSystem_congr.2 (not_not.1 fun z => h ⟨x, o, o.1, z, (f x o.1).1 (member_congr b k .rfl)⟩))
  · by_contra z
    have := n γ γ' g g'
    rw [← pairing_congr₂ (wr γ g) (wr γ g) .rfl h, n γ γ g g, Finset.sum_eq_zero (fun i _ => ite_eq_right fun k => z ⟨_, on i, k⟩), Finset.sum_eq_zero_iff] at this
    simpa [e0, tw_one] using this 0
  · let H : AddSubgroup ι :=
      { carrier := {i | tw γ (e i) =ᶠ[cofinite] γ}
        zero_mem' := by simp [e0, tw_one]
        add_mem' := fun {i j} a b => by
          rw [Set.mem_ofPred_eq, ea, ← tw_tw]; exact (tw_congr a .rfl).trans b
        neg_mem' := fun {i} a => (tw_congr (EventuallyEq.symm (show tw γ (e i) =ᶠ[cofinite] γ from a)) .rfl).trans (by rw [tw_tw, ← ea, add_neg_cancel, e0, tw_one]) }
    have : Fact (Nat.card ι).Prime := ⟨by rwa [Nat.card_eq_fintype_card, cd]⟩
    have h : ∀ i, tw γ (e i) =ᶠ[cofinite] γ ↔ i ∈ H := fun _ => .rfl
    refine H.eq_bot_or_eq_top_of_prime_card.imp (fun z => ?_) fun z => ?_ <;> simp [n γ γ g g, h, z, cd]

theorem cyclic (r : RecipAt K E) (p : (Module.finrank K E).Prime) (n : ∀ γ : Sys K, IsCuspidalSystem γ → pr (res E γ) (res E γ) = 1 ∨ pr (res E γ) (res E γ) = Module.finrank K E) : CyclicBase K E := by
  obtain ⟨-, gal, t⟩ := r
  have wr : ∀ γ : Sys K, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (res E γ) := fun γ h => (t γ 0 h cuspidalSum_zero).1
  have wi : ∀ δ : Sys E, IsCuspidalSystem δ → IsWeaklyAutomorphic (automorphicInduction K E δ) := fun δ h => (t 0 δ cuspidalSum_zero (wa_of_cuspidal h)).2.1
  have rc : ∀ (γ : Sys K) (δ : Sys E), IsCuspidalSystem γ → IsCuspidalSystem δ → (Member γ (automorphicInduction K E δ) ↔ Member δ (res E γ)) := fun γ δ g d => by
    rw [member_iff g (wi δ d), member_iff d (wr γ (wa_of_cuspidal g)), pairing_comm₄, pairing_ai_eq_pairing_res (wa_of_cuspidal d) (wr γ (wa_of_cuspidal g))]
  have mm : ∀ α δ : Sys E, IsCuspidalSystem δ → (Member α (res E (automorphicInduction K E δ)) ↔ ∃ σ : Gal(E/K), α =ᶠ[cofinite] moved σ δ) := fun α δ d => by
    refine Iff.trans ⟨(member_congr · .rfl (baseChange_automorphicInduction δ)), (member_congr · .rfl (baseChange_automorphicInduction δ).symm)⟩ ?_
    simp [member_sum _ _ fun (σ : Gal(E/K)) _ => wa_of_cuspidal (cuspidal_moved σ d), member_iff_of_isCuspidalSystem (cuspidal_moved _ d)]
  have key : ∀ (γ : Sys K) (δ : Sys E), IsCuspidalSystem δ → Member γ (automorphicInduction K E δ) → (∀ σ : Gal(E/K), moved σ δ =ᶠ[cofinite] δ) → IsCuspidalSystem (res E γ) := fun γ δ d ⟨g, ε, a, b⟩ inv => by
    have w := wr γ (wa_of_cuspidal g)
    obtain ⟨m, c, x, y⟩ := fam w
    have x' := fun i (_ : i ∈ Finset.univ) => wa_of_cuspidal (x i)
    have z : ∀ i, c i =ᶠ[cofinite] δ := fun i => by
      have := member_congr ((member_sum _ _ x').2 ⟨i, Finset.mem_univ i, (member_iff_of_isCuspidalSystem (x i)).2 .rfl⟩) .rfl y.symm
      obtain ⟨σ, k⟩ := (mm _ δ d).1 (member_congr ((member_add w (wr ε a)).2 (.inl this)) .rfl (res_add (E := E) γ ε ▸ res_congr b.symm))
      exact k.trans (inv σ)
    have sq : pr (res E γ) (res E γ) = m * m := by
      rw [pairing_congr₂ w w y y, pairing_sum_left _ _ x' (IsWeaklyAutomorphic.sum _ _ x')]
      simp [fun i => pairing_sum_right _ _ (wa_of_cuspidal (x i)) x', fun i j => pairing_of_cuspidal_eq_ite (x i) (x j), fun i j => (z i).trans (z j).symm]
    refine (isCuspidalSystem_iff_pairing_eq_one w).2 ((n γ g).resolve_right fun h => ?_)
    exact p.prime.not_isSquare ⟨m, h.symm.trans sq⟩
  have cd := IsGalois.card_aut_eq_finrank K E
  refine ⟨fun γ g => ⟨fun h => ?_, fun ⟨δ, d, e⟩ h => ?_⟩, fun δ d => ⟨fun inv => ?_, fun ⟨γ, _, e⟩ σ => (moved_congr σ e.symm).trans (by rwa [moved_res])⟩⟩
  · have w := wr γ (wa_of_cuspidal g)
    obtain ⟨δ, d, -⟩ := (pairing_pos_iff_exists_member w w).1 (by have := p.pos; have := n γ g; omega)
    have k := (rc γ δ g d.1).2 d
    let H : Subgroup Gal(E/K) :=
      { carrier := {σ | moved σ δ =ᶠ[cofinite] δ}
        one_mem' := by simp [moved_one]
        mul_mem' := fun {σ τ} a b => by
          rw [Set.mem_ofPred_eq, moved_mul]; exact (moved_congr σ b).trans a
        inv_mem' := fun {σ} a => (moved_congr σ⁻¹ (EventuallyEq.symm (show moved σ δ =ᶠ[cofinite] δ from a))).trans (by rw [← moved_mul, inv_mul_cancel, moved_one]) }
    have : Fact (Nat.card Gal(E/K)).Prime := ⟨cd ▸ p⟩
    have z := H.eq_bot_or_eq_top_of_prime_card.resolve_right fun z => h (key γ δ d.1 k ((Subgroup.eq_top_iff' H).1 z))
    exact ⟨δ, d.1, ((member_iff_of_isCuspidalSystem ((gal ‹_› δ (wa_of_cuspidal d.1)).2.2 ⟨d.1, (Subgroup.eq_bot_iff_forall H).1 z⟩)).1 k).symm⟩
  · have := (isCuspidalSystem_sum_iff_card_eq_one _ _ fun σ _ => cuspidal_moved σ d).1 (isCuspidalSystem_congr h ((res_congr e.symm).trans (baseChange_automorphicInduction δ)))
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, cd] at this
    exact p.ne_one this
  · have w := wi δ d
    obtain ⟨γ, g, -⟩ := (pairing_pos_iff_exists_member w w).1 (by rw [pairing_ai_eq_pairing_res (wa_of_cuspidal d) (wr _ w), ← member_iff d (wr _ w), mm δ δ d]; exact ⟨1, (inv 1).symm⟩)
    exact ⟨γ, g.1, ((member_iff_of_isCuspidalSystem (key γ δ d g inv)).1 ((rc γ δ g.1 d).1 g)).symm⟩
end Abel

namespace PrimeDeg
open GeneralLinearForms.Cuspidal.PrimeDeg (fx fixedPointCount_of_normal_stabilizer irr card)
open scoped GeneralLinearForms.Cuspidal.PrimeDeg
variable {K : Type} (E N : Type) [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [Field N] [NumberField N] [Algebra K N] {γ : Sys K}

theorem weaklyAutomorphic_trivial : IsWeaklyAutomorphic (ch 1 : Sys K) := wa_of_cuspidal isCuspidalSystem_one
theorem frob [IsGalois K N] (v : Pl K) : ∃ (Q : Pl N) (σ : Gal(N/K)), Q.under (𝓞 K) = v ∧ IsFr Q (placeAbsNorm₂ v) σ := by
  obtain ⟨Q, rfl⟩ := (s_fr K N).onto v
  exact ((s_fr K N).ex Q).elim fun σ h => ⟨Q, σ, rfl, h⟩

variable (r : RecipAt K E)
include r
theorem weaklyAutomorphic_baseChange (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (res E γ) := (r.2.2 γ _ h weaklyAutomorphic_trivial).1
variable (K) in
theorem weaklyAutomorphic_induction_trivial : IsWeaklyAutomorphic (automorphicInduction K E (ch 1)) := (r.2.2 _ _ weaklyAutomorphic_trivial weaklyAutomorphic_trivial).2.1
theorem rankinProduct_baseChange_eq_induced_mul_tensorDual (h : IsWeaklyAutomorphic γ) : pr (res E γ) (res E γ) = pr (automorphicInduction K E (ch 1)) (Cuspidal.tensorDualSystem γ) := by
  obtain ⟨a, b, c, d⟩ := r.2.2 γ _ h (weaklyAutomorphic_baseChange E r h)
  rw [← pairing_eq_of_pair ((c _).2 (pair_pairing a a))]
  exact pairing_eq_of_tr_mul_conj_eq b h (.of_forall fun v => by simp only [d, endo_eq, tr_hom, map_mul, Complex.conj_conj, Pi.mul_apply]; ring)
variable (K) in
theorem pairing_induction_trivial : pr (automorphicInduction K E (ch 1)) (ch 1) = 1 := by
  have e : res E (ch 1 : Sys K) = ch 1 := funext fun v => by simp [res, ch]
  rw [pairing_eq_of_pair (((r.2.2 _ _ weaklyAutomorphic_trivial weaklyAutomorphic_trivial).2.2.1 _).2 (pair_pairing weaklyAutomorphic_trivial (weaklyAutomorphic_baseChange E r weaklyAutomorphic_trivial))), e, pairing_self_of_cuspidal isCuspidalSystem_one]
theorem pairing_baseChange_self₂ (A : CuspidalMembershipRules K) {ε : Sys K} (w : IsWeaklyAutomorphic ε) (q : automorphicInduction K E (ch 1) =ᶠ[cofinite] ch 1 + ε) :
    pr (ch 1) ε = 0 ∧ ∀ γ : Sys K, IsWeaklyAutomorphic γ → pr (res E γ) (res E γ) = pr γ γ + pr ε (Cuspidal.tensorDualSystem γ) := by
  refine ⟨?_, fun γ h => ?_⟩
  · have := pairing_induction_trivial K E r
    rw [pairing_congr₂ (weaklyAutomorphic_induction_trivial K E r) weaklyAutomorphic_trivial q .rfl, pairing_add_left₆ weaklyAutomorphic_trivial w weaklyAutomorphic_trivial, pairing_self_of_cuspidal isCuspidalSystem_one, pairing_comm₄] at this
    omega
  · have e := cuspidalSum_hom A h h
    rw [rankinProduct_baseChange_eq_induced_mul_tensorDual E r h, endo_eq, pairing_congr₂ (weaklyAutomorphic_induction_trivial K E r) e q .rfl, pairing_add_left₆ weaklyAutomorphic_trivial w e, pairing_one_hom h h]

variable [IsGalois K N] (cnt : Count) (G : Good K) (hp : (Module.finrank K E).Prime) (cl : IsClosure K E N)
include cnt G hp cl

theorem doubly [Footing] (c : St_char) (h : Doubly K E N) : ∃ α : Sys K, IsCuspidalSystem α ∧ automorphicInduction K E (ch 1) =ᶠ[cofinite] ch 1 + α ∧
    ∀ (f : RamanujanSelberg.Form K) γ, HasSatakeSystem f γ → (IsCuspidalSystem (res E γ) ↔ ¬ Member α (Cuspidal.tensorDualSystem γ)) ∧ (f.n ^ 2 < Module.finrank K E → IsCuspidalSystem (res E γ)) := by
  obtain ⟨x⟩ := cl.1
  have cd := card K E N x
  have : Nontrivial (E →ₐ[K] N) := Finite.one_lt_card_iff_nontrivial.1 (cd ▸ hp.one_lt)
  obtain ⟨d, ρ, d0, ir, t⟩ := irr (Γ := Gal(N/K)) (E →ₐ[K] N) c h
  obtain ⟨-, R, A, P⟩ := artin G
  obtain ⟨Y, α, T, hY, -, fit, -, -, -, -, one⟩ := P N d ρ
  have cu : IsCuspidalSystem α := (((mem G).cu α).2 Y hY).1 ((one ir).1 d0)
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
  have q := eq_of_tr (weaklyAutomorphic_induction_trivial K E r) (weaklyAutomorphic_trivial.add (wa_of_cuspidal cu)) (ev.mono fun _ a => a.2)
  obtain ⟨z, fm⟩ := pairing_baseChange_self₂ E r (mem G) (wa_of_cuspidal cu) q
  refine ⟨α, cu, q, fun f γ o => ?_⟩
  have g : IsCuspidalSystem γ := ⟨f, o⟩
  have w := wa_of_cuspidal g
  have e : IsWeaklyAutomorphic (Cuspidal.tensorDualSystem γ) := cuspidalSum_hom (mem G) w w
  have i : IsCuspidalSystem (res E γ) ↔ ¬ Member α (Cuspidal.tensorDualSystem γ) := by
    rw [isCuspidalSystem_iff_pairing_eq_one (weaklyAutomorphic_baseChange E r w), fm γ w, pairing_self_of_cuspidal g, member_iff cu e]; omega
  refine ⟨i, fun lt => i.2 fun ⟨_, ε, a, b⟩ => ?_⟩
  have := pairing_one_hom w w
  rw [pairing_self_of_cuspidal g, ← endo_eq, pairing_congr₂ weaklyAutomorphic_trivial e .rfl b, pairing_add_right₅ weaklyAutomorphic_trivial (wa_of_cuspidal cu) a] at this
  obtain ⟨-, ε', -, b'⟩ := (member_iff isCuspidalSystem_one a).2 (by omega)
  refine not_eventuallyEq_zero_of_cuspidal g ?_
  filter_upwards [o, b, b', ev] with v o b b' ev
  have := congrArg Multiset.card b
  rw [Pi.add_apply, b'] at this
  simp [Cuspidal.tensorDualSystem, ten, cj, ch, o.1, ev.1] at this
  rw [pow_two] at lt
  omega

theorem soluble [Footing] (bu : St_burnside) (M : IntermediateField K N) [IsGalois K M] (GM : Good M) (GN : Good N) (hM : Module.finrank M N = Module.finrank K E) (g : IsCuspidalSystem γ) :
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
  have e : IsWeaklyAutomorphic (Cuspidal.tensorDualSystem γ) := cuspidalSum_hom (mem G) w w
  have key : d * pr (res E γ) (res E γ) + pr (res M γ) (res M γ) = pr (res N γ) (res N γ) + d := by
    have s1 := IsWeaklyAutomorphic.sum (Finset.range d) (fun _ => automorphicInduction K E (ch 1)) fun _ _ => weaklyAutomorphic_induction_trivial K E r
    have s2 := IsWeaklyAutomorphic.sum (Finset.range d) (fun _ => (ch 1 : Sys K)) fun _ _ => weaklyAutomorphic_trivial
    have := pairing_eq_of_tr_mul_conj_eq (s1.add (weaklyAutomorphic_induction_trivial K M (recipAt G GM))) e (γ' := automorphicInduction K N (ch 1) + ∑ _i ∈ Finset.range d, ch 1) (δ' := Cuspidal.tensorDualSystem γ) (by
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
    rw [pairing_add_left₆ s1 (weaklyAutomorphic_induction_trivial K M (recipAt G GM)) e, pairing_add_left₆ (weaklyAutomorphic_induction_trivial K N (recipAt G GN)) s2 e, pairing_sum_left _ _ (fun _ _ => weaklyAutomorphic_induction_trivial K E r) e, pairing_sum_left _ _ (fun _ _ => weaklyAutomorphic_trivial) e,
      ← rankinProduct_baseChange_eq_induced_mul_tensorDual E r w, ← rankinProduct_baseChange_eq_induced_mul_tensorDual M (recipAt G GM) w, ← rankinProduct_baseChange_eq_induced_mul_tensorDual N (recipAt G GN) w, endo_eq, pairing_one_hom w w, pairing_self_of_cuspidal g] at this
    simpa using this
  obtain ⟨-, ε, a, b⟩ := (member_iff isCuspidalSystem_one (weaklyAutomorphic_induction_trivial M N (recipAt GM GN))).2 (by rw [pairing_comm₄, pairing_induction_trivial M N (recipAt GM GN)]; omega)
  obtain ⟨z, fm⟩ := pairing_baseChange_self₂ N (recipAt GM GN) (mem GM) a b
  have w' := weaklyAutomorphic_baseChange M (recipAt G GM) w
  have e' := cuspidalSum_hom (mem GM) w' w'
  rw [← GeneralLinearForms.Proofs₂.InducedSystemsInTowers.part2 (M := M) (K := N) γ, fm _ w'] at key
  have : Fact (Module.finrank K E).Prime := ⟨hp⟩
  have cy := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank M N).trans hM)
  have ms := (Abel.main GM (mem GM) (recipAt GM GN) fun σ τ => cy.commGroup.mul_comm σ τ).1.2
  have i : IsCuspidalSystem (res E γ) ↔ ¬ 0 < pr ε (hom (res M γ) (res M γ)) := by
    rw [isCuspidalSystem_iff_pairing_eq_one (weaklyAutomorphic_baseChange E r w), ← endo_eq, ← Nat.mul_right_inj d0.ne']; omega
  generalize res M γ = γ' at *
  have tw_iff : ∀ e, IsWeaklyAutomorphic (ch e) → (Member (ch e) (hom γ' γ') ↔ ∃ δ, Member δ γ' ∧ Member (tw δ e) γ') := fun e k => by
    rw [member_iff (isCuspidalSystem_rankOneSystem k) e', pairing_ch_hom_eq_pairing_tw (mem GM) w' w' k, pairing_pos_iff_exists_member (cuspidalSum_twist (mem GM) w' k) w']
    exact ⟨fun ⟨α, s, t⟩ => ((member_tw_iff (mem GM) k).1 s).imp fun _ u => ⟨u.1, member_congr t u.2 .rfl⟩, fun ⟨δ, s, t⟩ => ⟨_, member_tw (mem GM) k s, t⟩⟩
  rw [i, pairing_pos_iff_exists_member a e']
  refine ⟨fun h δ e o s t => ?_, fun h ⟨α, s, t⟩ => ?_⟩
  · rcases (member_add weaklyAutomorphic_trivial a).1 (member_congr ((ms _).2 ⟨e, o, .rfl⟩) .rfl b) with u | u
    · exact rankOneSystem_congr.1 ((member_iff_of_isCuspidalSystem isCuspidalSystem_one).1 u)
    · exact absurd ⟨_, u, (tw_iff e (wa_of_cuspidal o.1)).2 ⟨δ, s, t⟩⟩ h
  · obtain ⟨e, o, u⟩ := (ms α).1 (member_congr ((member_add weaklyAutomorphic_trivial a).2 (.inr s)) .rfl b.symm)
    obtain ⟨δ, s', t'⟩ := (tw_iff e (wa_of_cuspidal o.1)).1 (member_congr t u .rfl)
    exact ((member_iff isCuspidalSystem_one a).1 (member_congr s (u.trans (rankOneSystem_congr.2 (h δ e o s' t'))) .rfl)).ne' z
end PrimeDeg

namespace MackeyInduction
open GeneralLinearForms.Cuspidal.MackeyCriterion (term trace_automorphicInduction_eq_sum_term sum_gal sum_move term_hom)
open GeneralLinearForms.Descent GeneralLinearForms.Main.Top
variable {K E N : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Field N] [NumberField N] [Algebra K E] [Algebra K N]
theorem pairing_induction_hom [Footing] (G : Good K) (GE : Good E) {a b : Sys E} (h : IsWeaklyAutomorphic a) (h' : IsWeaklyAutomorphic b) : IsWeaklyAutomorphic (automorphicInduction K E (hom a b)) ∧ pr (automorphicInduction K E (hom a b)) (ch 1) = pr a b := by
  have w := cuspidalSum_hom (mem GE) h h'
  obtain ⟨-, i, p, -⟩ := (recipAt G GE).2.2 (ch 1) _ (wa_of_cuspidal isCuspidalSystem_one) w
  refine ⟨i, pairing_eq_of_pair ((p _).2 ?_)⟩
  rw [show res E (ch 1 : Sys K) = ch 1 from funext fun v => by simp [res, ch], pair_iff w (wa_of_cuspidal isCuspidalSystem_one), pairing_comm₄, pairing_one_hom h' h, pairing_comm₄]

theorem weaklyAutomorphic_along [Footing] {F : Type} [Field F] [NumberField F] (GE : Good E) (GF : Good F) (x : E →+* F) {δ : Sys E} (h : IsWeaklyAutomorphic δ) : IsWeaklyAutomorphic (Cuspidal.along x δ) :=
  letI := x.toAlgebra
  ((recipAt GE GF).2.2 δ 0 h cuspidalSum_zero).1

theorem mackey [Footing] [IsGalois K N] (G : Good K) (GE : Good E) (GF : ∀ (F : IntermediateField K N) (x y : E →ₐ[K] F), x.fieldRange ⊔ y.fieldRange = ⊤ → Good F)
    (ne : Nonempty (E →ₐ[K] N)) (δ : Sys E) (w : IsWeaklyAutomorphic δ) : IsCuspidalSystem (automorphicInduction K E δ) ↔ IsCuspidalSystem δ ∧ ∀ (F : IntermediateField K N) (x y : E →ₐ[K] F), x ≠ y → x.fieldRange ⊔ y.fieldRange = ⊤ →
    ¬ ∃ α, Member α (Cuspidal.along x.toRingHom δ) ∧ Member α (Cuspidal.along y.toRingHom δ) := by
  have fx := trace_automorphicInduction_eq_sum_term K N
  choose Q hQ using (s_fr K N).onto
  choose σ hσ using fun v => (s_fr K N).ex (Q v)
  have o : IsWeaklyAutomorphic (ch 1 : Sys K) := wa_of_cuspidal isCuspidalSystem_one
  let U (p : (E →ₐ[K] N) × (E →ₐ[K] N)) (v) := ∑ τ : Gal(N/K), term (Q v) (σ v) δ (τ.toAlgHom.comp p.1) * conj (term (Q v) (σ v) δ (τ.toAlgHom.comp p.2))
  have key (F : IntermediateField K N) (x y : E →ₐ[K] F) (g : x.fieldRange ⊔ y.fieldRange = ⊤) : ∃ β, IsWeaklyAutomorphic β ∧ LanglandsGroupStatements.tr β =ᶠ[cofinite] U (F.val.comp x, F.val.comp y) ∧
      (pr β (ch 1) = 0 ↔ ¬ ∃ α, Member α (Cuspidal.along x.toRingHom δ) ∧ Member α (Cuspidal.along y.toRingHom δ)) := by
    obtain ⟨c, pos, hc⟩ := sum_gal F.val
    have wx := weaklyAutomorphic_along GE (GF F x y g) x.toRingHom w
    have wy := weaklyAutomorphic_along GE (GF F x y g) y.toRingHom w
    obtain ⟨a, b⟩ := pairing_induction_hom G (GF F x y g) wx wy
    refine ⟨∑ _i : Fin c, _, IsWeaklyAutomorphic.sum _ _ fun _ _ => a, (fx F ⟨F.val⟩).mono fun v h => ?_, ?_⟩
    · rw [tr_sum, Finset.sum_apply, h _ _ (hQ v) (hQ v ▸ hσ v), ← hc]
      exact Finset.sum_congr rfl fun τ _ => term_hom g (hσ v) δ _
    · rw [pairing_sum_left _ _ (fun _ _ => a) o, b, ← pairing_pos_iff_exists_member wx wy]
      simp [pos.ne']
  have all (p : (E →ₐ[K] N) × (E →ₐ[K] N)) : ∃ (F : IntermediateField K N) (x y : E →ₐ[K] F), x.fieldRange ⊔ y.fieldRange = ⊤ ∧ (F.val.comp x, F.val.comp y) = p := by
    refine ⟨p.1.fieldRange ⊔ p.2.fieldRange, p.1.codRestrict (IntermediateField.toSubalgebra _) fun a => le_sup_left (a := p.1.fieldRange) ⟨a, rfl⟩,
      p.2.codRestrict (IntermediateField.toSubalgebra _) fun a => le_sup_right (b := p.2.fieldRange) ⟨a, rfl⟩, IntermediateField.map_injective (IntermediateField.val _) ?_, rfl⟩
    rw [IntermediateField.map_sup, AlgHom.map_fieldRange, AlgHom.map_fieldRange, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    rfl
  choose F x y g e using all
  choose β wβ tβ zβ using fun p => key (F p) (x p) (y p) (g p)
  have wa := ((recipAt G GE).2.2 0 δ cuspidalSum_zero w).2.1
  have wh := cuspidalSum_hom (mem G) wa wa
  obtain ⟨wd, pd⟩ := pairing_induction_hom G GE w w
  have s : pr (∑ _τ : Gal(N/K), hom (automorphicInduction K E δ) (automorphicInduction K E δ)) (ch 1) = pr (∑ _τ : Gal(N/K), automorphicInduction K E (hom δ δ) + ∑ p ∈ Finset.univ.offDiag, β p) (ch 1) := by
    refine pairing_eq_of_tr_mul_conj_eq (IsWeaklyAutomorphic.sum _ _ fun _ _ => wh) o ?_
    filter_upwards [fx E ne, eventually_all.2 tβ] with v h t
    have h := h _ _ (hQ v) (hQ v ▸ hσ v)
    congr 1
    simp only [tr_add, tr_sum, Pi.add_apply, Finset.sum_apply, tr_hom, h, t, e, U]
    rw [Finset.sum_comm (s := Finset.univ.offDiag), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← sum_move τ, ← sum_move τ (term _ _ (hom δ δ)), map_sum, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
    congr 2
    funext z
    unfold term
    split_ifs <;> simp [tr_hom]
  rw [pairing_add_left₆ (IsWeaklyAutomorphic.sum _ _ fun _ _ => wd) (IsWeaklyAutomorphic.sum _ _ fun p _ => wβ p) o, pairing_sum_left _ _ (fun _ _ => wh) o, pairing_sum_left _ _ (fun _ _ => wd) o, pairing_sum_left _ _ (fun p _ => wβ p) o,
    pd, pairing_comm₄, pairing_one_hom wa wa] at s
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at s
  have z : ∑ p ∈ Finset.univ.offDiag, pr (β p) (ch 1) = 0 ↔ ∀ (F : IntermediateField K N) (x y : E →ₐ[K] F), x ≠ y → x.fieldRange ⊔ y.fieldRange = ⊤ →
      ¬ ∃ α, Member α (Cuspidal.along x.toRingHom δ) ∧ Member α (Cuspidal.along y.toRingHom δ) := by
    rw [Finset.sum_eq_zero_iff]
    refine ⟨fun h F' x' y' n g' => ?_, fun h p hp => (zβ p).2 (h _ _ _ (fun n => (Finset.mem_offDiag.1 hp).2.2 (by rw [← e p, n])) (g p))⟩
    obtain ⟨β', a, b, c⟩ := key F' x' y' g'
    refine c.1 ((pairing_eq_of_tr_mul_conj_eq a o ?_).trans (h (F'.val.comp x', F'.val.comp y') (Finset.mem_offDiag.2 ⟨by simp, by simp, fun k => n (AlgHom.ext fun a => Subtype.ext (DFunLike.congr_fun k a))⟩)))
    filter_upwards [b, tβ (F'.val.comp x', F'.val.comp y')] with v b t
    rw [b, t, e]
  rw [← z, isCuspidalSystem_iff_pairing_eq_one wa, isCuspidalSystem_iff_pairing_eq_one w]
  have pos := Fintype.card_pos (α := Gal(N/K))
  refine ⟨fun h => ?_, fun h => by simpa [h.1, h.2, pos.ne'] using s⟩
  have : pr δ δ ≠ 0 := fun k => by
    have := ((recipAt G GE).2.2 _ δ wa w)
    rw [pairing_eq_of_pair ((this.2.2.1 _).2 (pair_pairing w this.1)), pairing_eq_zero_of_left_eventuallyEq_zero this.1 ((pairing_self_eq_zero_iff w).1 k)] at h
    omega
  have k : pr δ δ = 1 := by
    have : Fintype.card Gal(N/K) * pr δ δ ≤ Fintype.card Gal(N/K) * 1 := by rw [← h]; omega
    have := Nat.le_of_mul_le_mul_left this pos
    omega
  exact ⟨k, by rw [h, k] at s; omega⟩
end MackeyInduction
end GeneralLinearForms.MainStatements₂.CuspA
