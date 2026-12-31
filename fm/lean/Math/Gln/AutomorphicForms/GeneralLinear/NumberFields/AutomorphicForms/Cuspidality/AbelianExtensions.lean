import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.BaseChangeInductionRules
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
open NumberField Filter
open RamanujanSelberg (Pl RealIsobaricSum Sat)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Mem
namespace Abel

def line {G : Type} [Group G] (χ : G →* ℂ) (h : ∀ g, ‖χ g‖ = 1) : G →* UnitaryMatrixGroup₂ 1 where
  toFun g := ⟨Matrix.scalar _ (χ g), Matrix.mem_unitaryGroup_iff.2 (by
    ext i j
    fin_cases i, j
    simp [Matrix.mul_apply, Complex.mul_conj', h])⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] [IsGalois K E]

theorem chars (R : MainTheorems₃.PartialAllNumberFieldsTheorem) (c : ∀ σ τ : Gal(E/K), σ * τ = τ * σ) : ∃ (ι : Type) (_ : AddCommGroup ι) (_ : Fintype ι) (e : ι → Pl K → ℂ),
    Fintype.card ι = Module.finrank K E ∧ e 0 = 1 ∧ (∀ i j, e (i + j) = e i * e j) ∧ (∀ i, IsCuspidalSystem (ch (e i))) ∧ automorphicInduction K E (ch 1) =ᶠ[cofinite] ∑ i, ch (e i) := by
  obtain ⟨-, -, A, _, _, P⟩ := R
  let : CommGroup Gal(E/K) := { mul_comm := c }
  choose Q hQ using (s_fr K E).onto
  choose F hF using fun v => (s_fr K E).ex (Q v)
  simp only [hQ] at hF
  have cd : Fintype.card (Additive Gal(E/K)) = Module.finrank K E := by
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_eq_fintype_card]; rfl
  have cu : ∀ ψ : AddChar (Additive Gal(E/K)) ℂ, IsCuspidalSystem (ch fun v => ψ (.ofMul (F v))) := fun ψ => by
    obtain ⟨Y, γ, -, h, -, s, -⟩ := P.strongArtin K E 1 (line ⟨⟨fun g => ψ (.ofMul g), ψ.map_zero_eq_one⟩, fun g g' => ψ.map_add_eq_mul _ _⟩ fun g => ψ.norm_apply _)
    refine isCuspidalSystem_rankOneSystem (((A.systems K).sat Y γ h).1.congr (h.2.mono fun v hv => ?_))
    rw [← ((s v _).1 hv (Q v) (hQ v) (F v)).2 (hF v)]
    simp [line, ch, Matrix.charpoly, Matrix.det_unique]
  refine ⟨AddChar (Additive Gal(E/K)) ℂ, inferInstance, inferInstance, _, AddChar.card_eq.trans cd, rfl, fun _ _ => rfl, cu, ?_⟩
  refine eq_of_tr ((P.localTransfers K E).1 _ (wa_of_cuspidal isCuspidalSystem_one)).1 (IsWeaklyAutomorphic.sum _ _ fun i _ => wa_of_cuspidal (cu i)) ((count K E E ⟨AlgHom.id K E⟩).mono fun v h => ?_)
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

theorem main (R : MainTheorems₃.PartialAllNumberFieldsTheorem) (A : CuspidalMembershipRules K) (r : Recip) (c : ∀ σ τ : Gal(E/K), σ * τ = τ * σ) :
    (AbelianBase K E ∧ ∀ α, Member α (automorphicInduction K E (ch 1)) ↔ ∃ e, OnNorms K E e ∧ α =ᶠ[cofinite] ch e) ∧
      ((Module.finrank K E).Prime → ∀ γ : Sys K, IsCuspidalSystem γ → pr (res E γ) (res E γ) = 1 ∨ pr (res E γ) (res E γ) = Module.finrank K E) := by
  obtain ⟨ι, _, _, e, cd, e0, ea, cu, s⟩ := chars R c
  obtain ⟨any, -, t⟩ := r K E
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
  · have f : ∀ x, IsCuspidalSystem (ch x) → (Member (ch x) (tensorDualSystem γ) ↔ tw γ x =ᶠ[cofinite] γ) := fun x k => by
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

theorem cyclic (r : Recip) (p : (Module.finrank K E).Prime) (n : ∀ γ : Sys K, IsCuspidalSystem γ → pr (res E γ) (res E γ) = 1 ∨ pr (res E γ) (res E γ) = Module.finrank K E) : CyclicBase K E := by
  obtain ⟨-, gal, t⟩ := r K E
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

theorem s_abelian : St_abelian := fun R m r _ K E _ _ _ _ _ _ => by
  refine ⟨fun p => Abel.cyclic r p ((Abel.main R (m K) r ?_).2 p), fun c => (Abel.main R (m K) r c).1⟩
  have := Fact.mk p
  have := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank K E)
  exact IsCyclic.commGroup.mul_comm
end GeneralLinearForms.Cuspidal
