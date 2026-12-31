import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.PointwiseDescent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Descent.RiemannSums
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)}
namespace Desc
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Γ →* S →ₐ[ℂ_[p]] S} {k : ℤ} {φ : AlexanderSpanierDeRhamCochain p R} {ψ : AlexanderSpanierDeRhamCochain p S}

theorem proper_act (h : IsAction ρ Z') (γ) : IsProper (ρ γ) Z' Z' := AnalyticGerms₂.proper_mk (h.stable γ) fun _ le c =>
  ⟨_, c.image (Pt.continuous_comap (ρ γ⁻¹)), ((h.stable _).mono_left le).image_subset, fun _ m => ⟨_, m.2, by rw [act_act, mul_inv_cancel, act_one]⟩⟩

theorem chain_map (h : IsProper f Z' Z) : deRhamComplex.Chain Z k φ → deRhamComplex.Chain Z' k (AlexanderSpanierDeRhamCochain.map f φ) := fun ⟨d, r, K, le, c, n⟩ =>
  ⟨AlexanderSpanierDeRhamCochain.deg_map d, fun _ m => AlexanderSpanierDeRhamCochain.reg_map (r _ (h.maps m)), _, Set.inter_subset_left, h.compact K le c, fun _ m => AlexanderSpanierDeRhamCochain.null_map (n _ ⟨h.maps m.1, fun k => m.2 ⟨m.1, k⟩⟩)⟩

variable [IsTopologicalGroup Γ] [CompactSpace Γ]
local instance instFintypeQuotientSubgroup_artinConjecture (N : OpenSubgroup Γ) : Fintype (Γ ⧸ N.1) := .ofFinite _

variable (ρ) in
def mean (N : OpenSubgroup Γ) : AlexanderSpanierDeRhamCochain p S →+ AlexanderSpanierDeRhamCochain p S :=
  .mk' (fun ψ => (Fintype.card (Γ ⧸ N.1) : ℂ_[p])⁻¹ • ∑ q : Γ ⧸ N.1, AlexanderSpanierDeRhamCochain.map (ρ q.out) ψ) fun _ _ => by simp only [map_add, Finset.sum_add_distrib, smul_add]
theorem mean_apply (N) : mean ρ N ψ = (Fintype.card (Γ ⧸ N.1) : ℂ_[p])⁻¹ • ∑ q : Γ ⧸ N.1, AlexanderSpanierDeRhamCochain.map (ρ q.out) ψ := rfl
theorem mean_sub (N χ) : mean ρ N ψ - χ = (Fintype.card (Γ ⧸ N.1) : ℂ_[p])⁻¹ • ∑ q : Γ ⧸ N.1, (AlexanderSpanierDeRhamCochain.map (ρ q.out) ψ - χ) := by
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ_[p], Finset.card_univ, inv_smul_smul₀ (by simp)]; rfl
theorem exact_mean (N) {χ} (h : ∀ γ, deRhamComplex.Exact Z' k (AlexanderSpanierDeRhamCochain.map (ρ γ) ψ - χ)) : deRhamComplex.Exact Z' k (mean ρ N ψ - χ) := by
  rw [mean_sub]; exact .smul (Finset.sum_induction _ _ (fun _ _ => Cx.Exact.add) .zero fun _ _ => h _) _

variable [TotallyDisconnectedSpace Γ]
theorem exists_mean (h : IsAction ρ Z') (sp : IsSpace Z') (c : deRhamComplex.Closed Z' k ψ) :
    ∃ N, (∀ γ, deRhamComplex.Exact Z' k (AlexanderSpanierDeRhamCochain.map (ρ γ) (mean ρ N ψ) - mean ρ N ψ)) ∧ ∀ M ≤ N, deRhamComplex.Exact Z' k (mean ρ M ψ - mean ρ N ψ) := by
  obtain ⟨N, fix⟩ := exists_open (h.smooth sp c)
  let E : Submodule ℂ_[p] (AlexanderSpanierDeRhamCochain p S) := ⟨⟨⟨{a | deRhamComplex.Exact Z' k a}, Cx.Exact.add⟩, Cx.Exact.zero⟩, fun c _ h => Cx.Exact.smul h c⟩
  have eq {a b} : deRhamComplex.Exact Z' k (a - b) ↔ E.mkQ a = E.mkQ b := (Submodule.Quotient.eq E).symm
  have key {a b : Γ} (e : (a : Γ ⧸ N.1) = b) : E.mkQ (AlexanderSpanierDeRhamCochain.map (ρ b) ψ) = E.mkQ (AlexanderSpanierDeRhamCochain.map (ρ a) ψ) := by
    have := Cx.Exact.map (fix _ (QuotientGroup.eq.1 e)) (proper_act h a)
    rwa [map_sub, AlexanderSpanierDeRhamCochain.map_map, show (ρ a).comp (ρ _) = _ from (map_mul ρ ..).symm, mul_inv_cancel_left, eq] at this
  refine ⟨N, fun γ => ?_, fun M le => ?_⟩ <;> simp only [eq, mean_apply, map_smul, map_sum]
  · refine congrArg _ (Fintype.sum_equiv (MulAction.toPerm γ) _ _ fun q => ?_)
    rw [AlexanderSpanierDeRhamCochain.map_map, show (ρ γ).comp (ρ _) = _ from (map_mul ρ ..).symm]
    exact key ((QuotientGroup.out_eq' _).trans (MulAction.Quotient.mk_smul_out N.1 γ q).symm)
  · let e := Subgroup.quotientEquivProdOfLE (show M.1 ≤ N.1 from le)
    have := Finite.of_surjective _ (Prod.snd_surjective.comp e.surjective)
    have := Fintype.ofFinite (N.1 ⧸ M.1.subgroupOf N.1)
    rw [Fintype.sum_equiv e _ (fun q => E.mkQ (AlexanderSpanierDeRhamCochain.map (ρ q.1.out) ψ)) fun q =>
      key (b := q.out) ((QuotientGroup.out_eq' _).trans (congrArg (e · |>.1) (QuotientGroup.out_eq' q).symm)), Fintype.card_congr e, Fintype.sum_prod_type_right]
    simp only [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_smul]
    congr 1; simp; field_simp

theorem compare (h : IsCover ρ f Z' Z) (c : deRhamComplex.Closed Z k φ) (ch : deRhamComplex.Chain Z' (k - 1) ψ) (n : deRhamComplex.NullOn Z' (AlexanderSpanierDeRhamCochain.map f φ - deRhamComplex.d ψ)) :
    ∃ b, deRhamComplex.Chain Z (k - 1) b ∧ deRhamComplex.NullOn Z (φ - deRhamComplex.d b) ∧ ∃ s : List _, deRhamComplex.Exact Z' (k - 1) (s.foldr (mean ρ · ·) ψ - AlexanderSpanierDeRhamCochain.map f b) := by
  have ct := Pt.continuous_comap f
  let P := SoftComplexes.image Z isSoft_deRham continuous_id
  let Q := SoftComplexes.image Z' isSoft_deRham ct
  have t : P.Hom Q (AlexanderSpanierDeRhamCochain.map f).toLinearMap.toAddMonoidHom := ⟨chain_map h.isProper, fun _ n y m => AlexanderSpanierDeRhamCochain.null_map (n _ ⟨h.maps m.1, m.2⟩),
    fun _ _ => SoftComplexes.meq (zero_mem _) (sub_eq_zero.2 (AlexanderSpanierDeRhamCochain.D_map ..)).symm⟩
  have hE (N) : Q.Hom Q (mean ρ N) := by
    refine ⟨fun {j a} m => ?_, fun _ n y m => AlexanderSpanierDeRhamCochain.null_smul (sum_mem fun _ _ => AlexanderSpanierDeRhamCochain.null_map (n _ ⟨h.stable _ m.1, (act_base h ..).trans m.2⟩)) _,
      fun {_ a} _ _ => SoftComplexes.meq (zero_mem _) (sub_eq_zero.2 (show AlexanderSpanierDeRhamCochain.D _ = mean ρ N (AlexanderSpanierDeRhamCochain.D a) by simp only [mean_apply, map_smul, map_sum, AlexanderSpanierDeRhamCochain.D_map])).symm⟩
    obtain ⟨d, r, K, le, c, n⟩ := (Q.C j).sum_mem (t := .univ) fun (q : Γ ⧸ N.1) _ => chain_map (proper_act h.toIsAction q.out) m
    exact ⟨AlexanderSpanierDeRhamCochain.deg_smul d _, fun y m => AlexanderSpanierDeRhamCochain.reg_smul (r y m) _, K, le, c, fun y m => AlexanderSpanierDeRhamCochain.null_smul (n y m) _⟩
  have bd {x j a} (m : a ∈ Q.C j) : Q.Bd x j a ↔ _ := SoftComplexes.bd_iff isSoft_deRham ct h.top m
  obtain ⟨b, m, n, s, e⟩ := compare_mean (l := atBot) t (SoftComplexes.from_zero _ _) (SoftComplexes.from_zero _ _) hE
    (fun N a => sub_eq_zero.1 (by rw [mean_sub]; simp [AlexanderSpanierDeRhamCochain.map_map, h.fix])) (fun x j a cy e => by
      by_cases hx : x ∈ Z
      swap; exact ⟨0, zero_mem _, by rintro y ⟨m, rfl⟩; exact (hx m).elim⟩
      have q : Z ∩ id ⁻¹' {x} = {x} := by simpa
      rw [SoftComplexes.bd_iff _ _ h.base cy.1, q]
      exact fibre_inj h hx (q ▸ SoftComplexes.of_cyc cy) ((bd (t.mem cy.1)).1 e))
    (fun x j a cy ne => by
      have hx : x ∈ Z := by_contra fun n => ne (by rintro y ⟨m, rfl⟩; exact (n (h.maps m)).elim)
      obtain ⟨V, nb, cl, le⟩ := exists_mem_nhds_isClosed_subset ((Q.supp (Q.d_mem cy.1)).isClosed.compl_mem_nhds (not_not.2 cy.2))
      have W : ClosedIn (above f Z' V) Z' := ⟨_, cl.preimage ct, rfl⟩
      have sub {y} (m : y ∈ V) : ClosedIn (above f Z' {y}) (above f Z' V) :=
        ⟨_, (isClosed_singleton (x := y)).preimage ct, by rw [above, above, Set.inter_assoc, ← Set.preimage_inter, Set.inter_singleton_of_mem m]⟩
      obtain ⟨N, inv, st⟩ := exists_mean (ρ := ρ) (Z' := above f Z' V) ⟨fun γ y m => ⟨h.stable γ m.1, Set.mem_preimage.2 (act_base h y γ ▸ m.2)⟩, fun K le => h.cont K fun _ m => (le m).1⟩
        (h.top.closedIn W) ⟨SoftComplexes.chain_res cy.1 W, fun y m => of_not_not (le m.2) y ⟨m.1, rfl⟩⟩
      have cy' : Q.Cyc x j (mean ρ N a) := ⟨(hE N).mem cy.1, SoftComplexes.meq (add_mem ((hE N).d x cy.1) ((hE N).null (Q.d_mem cy.1) cy.2))⟩
      obtain ⟨b, c, e⟩ := fibre_surj h hx (SoftComplexes.of_cyc cy') fun γ => (inv γ).restrict (sub (mem_of_mem_nhds nb))
      obtain ⟨b', m, n⟩ := SoftComplexes.lift isSoft_deRham h.base (by simpa) c.1
      have m' := sub_mem cy'.1 (t.mem m)
      refine ⟨N, b', ⟨m, ?_⟩, (bd m').2 (SoftComplexes.exact_congr e m'.deg fun y m => SoftComplexes.meq (neg_mem (AlexanderSpanierDeRhamCochain.null_map (n _ m.2))) (by simp)),
        ((eventually_le_atBot N).prod_mk nb).mono fun z m => (bd (sub_mem ((hE _).mem cy.1) cy'.1)).2 ((st _ m.1).restrict (sub m.2))⟩
      exact fun y m => show deRhamComplex.d b' ∈ _ from SoftComplexes.meq (sub_mem (c.2 y m.2) (isSoft_deRham.d_null _ _ (n y m.2))))
    c.1 ch fun _ => ⟨fun y m => c.2 y m.1, fun y m => n y m.1⟩
  exact ⟨b, m, SoftComplexes.null_fibres.1 n, s, SoftComplexes.of_ex _ ct ((Q.C _).sub_mem (s.foldrRecOn _ (motive := (· ∈ Q.C _)) ch fun _ m N _ => (hE N).mem m) (t.mem m)).deg e⟩
end Desc
end ArtinSoluble.L.BerkovichSpaces
