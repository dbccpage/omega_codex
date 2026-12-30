import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.FunctionRings

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw
namespace P
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {S : Set (Fin n → ℂ)} {O : Set ℂ}

lemma lift_form (H : (Fin n → ℂ) → MP Φ.ι ℂ) (h1 : ∀ d, (fun y => (H y).coeff d) ∈ Φ.Reg) (e : ℕ) : ∃ G : MP Φ.ι (LL Φ S O), G.IsHomogeneous e ∧
    ∀ y (ψ : LL Φ S O →+* ℂ), (H y).IsHomogeneous e → (∀ h k, ψ ⟨_, reg_mem (h := h) k⟩ = h y) → MvPolynomial.map ψ G = H y := by
  classical
  have hd : ∀ d : Φ.ι →₀ ℕ, d ∈ Finset.finsuppAntidiag Finset.univ e ↔ d.degree = e := fun d => by
    simp [Finsupp.degree_eq_sum]
  refine ⟨∑ d ∈ Finset.finsuppAntidiag Finset.univ e, MvPolynomial.monomial d ⟨_, reg_mem (h1 d)⟩,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun d h => MvPolynomial.isHomogeneous_monomial _ ((hd d).1 h), fun y ψ h2 h3 => ?_⟩
  simp only [map_sum, MvPolynomial.map_monomial, fun d => h3 _ (h1 d)]
  refine Eq.trans (Finset.sum_subset (fun d h => (hd d).2 (by_contra fun c => MvPolynomial.mem_support_iff.1 h (h2.coeff_eq_zero c)))
    fun d _ h => ?_).symm (H y).as_sum.symm
  rw [MvPolynomial.notMem_support_iff.1 h, map_zero]

lemma aeval_at {L : Type} [CommRing L] [Algebra L (Tot Φ S → ℂ)] (G : MP Φ.ι L) (w : Tot Φ S) :
    MvPolynomial.aeval (fun i => (xx Φ S i : Tot Φ S → ℂ)) G w =
      MvPolynomial.eval (fun i => Φ.Ψ i w.1.2 w.1.1 0) (MvPolynomial.map ((Pi.evalRingHom (fun _ : Tot Φ _ => ℂ) w).comp (algebraMap L _)) G) := by
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.map_aeval _ (Pi.evalRingHom (fun _ : Tot Φ _ => ℂ) w) G

variable [Fact l.Prime] {Z : Lin n g} {c : Fin g → ℕ} (hK : Stk) (hD : DerRow) (hR : RelRow) (h1 : SiegelFamiliesDef1) (h2 : SiegelFamiliesDef2)
  (hS : Std Φ Z c) (hF : Φ.Fam l) (hT : S ⊆ Φ.T)
include hK hR hS hF hT in
lemma rel2 {τ} (hτ : τ ∈ S) (φ : LL Φ S O →+* ℂ) (hφ : ∀ h k, φ ⟨_, reg_mem (h := h) k⟩ = h τ) : Rel2 (xx Φ S) (rs hτ) φ := by
  intro r F a b
  rw [map_restrict_coordinates_eq] at b
  refine Submodule.span_mono ?_ (hR K₀ n g Φ Z c l hS hF τ (hT hτ) r F a (frm_zero hK hS hF (hT hτ) fun w => ?_))
  · rintro _ ⟨H, rfl, k1, k2⟩
    obtain ⟨G, g1, g2⟩ := lift_form (S := S) (O := O) H k1 (2 ^ r)
    refine ⟨G, g1, funext fun w => ?_, (g2 τ φ (k2 τ (hT hτ)).1 hφ).symm⟩
    have := k2 _ (hT w.2.1)
    rw [aeval_at, g2 _ _ this.1 fun _ _ => rfl]
    exact (ev_psi this.1 _ _).2 (congrFun this.2 _)
  · have := (aeval_at F w).symm.trans (congrFun b w)
    rw [show (Pi.evalRingHom (fun _ : Tot Φ _ => ℂ) w).comp (algebraMap ℂ (Tot Φ {τ} → ℂ)) = RingHom.id ℂ from rfl, MvPolynomial.map_id, show w.1.1 = τ from w.2.1] at this
    exact (ev_psi a _ _).1 this
include hD h1 h2 hS hF in
lemma coh_pt {τ} (hτ : τ ∈ Φ.T) : CohA Φ {τ} Set.univ := by
  obtain ⟨A, X, h⟩ := ((hD K₀ n g Φ Z c l hS hF Set.univ).2.2 τ hτ).1
  have := h1 K₀ n g Φ Z c l hS hF τ hτ A X h
  exact (coh_iff h).1 ⟨this.1, this.2, h2 K₀ n g Φ Z c l hS hF τ hτ A X h⟩

lemma up0 {ι R : Type} [Fintype ι] [LinearOrder ι] [CommRing R] {L : Subring R} {x : ι → Rˣ} : Up L x 0 fun _ => 1 := fun s c => by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 c
  rw [coboundary_singleton]; exact mem1.2 (one_mem _)
lemma up1 {ι R : Type} [Fintype ι] [LinearOrder ι] [CommRing R] {L : Subring R} {x : ι → Rˣ} {v : ι → R}
    (h : ∀ i j, v i - v j ∈ chB L (uu x) {i, j}) : Up L x 1 (c1 v) := fun s c => by
  obtain ⟨i, j, k, rfl⟩ := card_two c
  rw [coboundary_pair _ k, c1_one, c1_one, ← neg_sub]; exact neg_mem (mem2.2 (h i j))

include hK hD hR h1 h2 hS hF hT in
theorem coh_K {K : IntermediateField ℚ ℂ} (hle : K₀ ≤ K) (hz : FunctionRingCondition Φ S K) (fl : ∀ s, (Subring.inclusion (le_chartRing (LL Φ S K) (uu (xx Φ S)) s)).Flat)
    (pt : ∀ φ : LL Φ S K →+* ℂ, (∀ c k, φ ⟨_, cst_mem (c := c) k⟩ = c) → ∃ τ ∈ S, ∀ h k, φ ⟨_, reg_mem (h := h) k⟩ = h τ) : CohA Φ S K := by
  letI : LinearOrder Φ.ι := LinearOrder.lift' _ (Fintype.equivFin Φ.ι).injective
  haveI : Nonempty Φ.ι := ⟨Φ.o⟩
  obtain ⟨f, ft, hf⟩ := fin_type (Φ := Φ) (S := S) (O := K) (algebraMap K ℂ) Subtype.range_coe.symm fun x h _ => hle h
  haveI := noeth ft
  have key : ∀ (τ' : Type) [Fintype τ'] r (η : τ' → Finset Φ.ι → Tot Φ S → ℂ), (∀ k, Up (LL Φ S K) (xx Φ S) r (η k)) →
      (∀ τ (h : τ ∈ S), Sp (LL Φ {τ} Set.univ) (xx Φ {τ}) r fun k s => rs h (η k s)) → Sp (LL Φ S K) (xx Φ S) r η := by
    intro τ' _ r η a b
    refine spans_family_of_forall_maximal fl fun m hm => ?_
    obtain ⟨φ, rfl, e⟩ := ex_pt (algebraMap K ℂ) f ft m hm
    have e' : ∀ c k, φ ⟨_, cst_mem (c := c) k⟩ = c := fun c k => (congrArg φ (Subtype.ext (hf ⟨c, k⟩).symm)).trans (e ⟨c, k⟩)
    obtain ⟨τ, hτ, hφ⟩ := pt φ e'
    refine fibre (fun ⟨y, hy⟩ => ?_) hm (rel2 hK hR hS hF hT hτ φ hφ) mem_pt a (by rw [map_restrict_coordinates_eq]; exact b τ hτ)
    let u := (rs hτ).comp (LL Φ S K).subtype
    let v := (algebraMap ℂ (Tot Φ {τ} → ℂ)).comp φ
    show u ⟨y, hy⟩ = v ⟨y, hy⟩
    induction hy using Subring.closure_induction with
    | mem _ h =>
      obtain ⟨c, h, rfl⟩ | ⟨h, k, rfl⟩ := h
      · exact funext fun w => (e' c h).symm
      · exact funext fun w => (congrArg h (show w.1.1 = τ from w.2.1)).trans (hφ h k).symm
    | zero => exact (map_zero u).trans (map_zero v).symm
    | one => exact (map_one u).trans (map_one v).symm
    | add _ _ p q a b => exact (map_add u ⟨_, p⟩ ⟨_, q⟩).trans ((congrArg₂ (· + ·) a b).trans (map_add v ⟨_, p⟩ ⟨_, q⟩).symm)
    | neg _ p a => exact (map_neg u ⟨_, p⟩).trans ((congrArg (- ·) a).trans (map_neg v ⟨_, p⟩).symm)
    | mul _ _ p q a b => exact (map_mul u ⟨_, p⟩ ⟨_, q⟩).trans ((congrArg₂ (· * ·) a b).trans (map_mul v ⟨_, p⟩ ⟨_, q⟩).symm)
  refine ⟨sp0.1 (key _ _ _ (fun _ => up0) fun τ h => sp0.2 (coh_pt hD h1 h2 hS hF (hT h)).1),
    (sp1 _).1 (key _ _ _ (fun k => up1 fun i j => hz i j k) fun τ h => ?_),
    ind_pull (T := S) (fun τ => rs τ.2) (fun τ => LL Φ {τ.1} Set.univ) (fun τ => BB Φ {τ.1} Set.univ) (fun τ x h => map_restrict_baseRing_le τ.2 ⟨x, h, rfl⟩)
      (fun τ s x h => map_restrict_chartRing_le τ.2 s ⟨x, h, rfl⟩) (fun x h => funext fun w => congrFun (h ⟨w.1.1, w.2.1⟩) ⟨w.1, rfl, w.2.2⟩)
      fun τ => (coh_pt hD h1 h2 hS hF (hT τ.2)).2.2⟩
  simp only [c1, map_sum]
  exact (sp1 _).2 (coh_pt hD h1 h2 hS hF (hT h)).2.1
end P

theorem hqRow_of (hK : Stk) (hB : BrgRow) (hD : DerRow) (hR : RelRow) (hL : FlRow) (h1 : SiegelFamiliesDef1) (h2 : SiegelFamiliesDef2) : SiegelFamiliesDef3 := by
  intro K₀ n g Φ Z c l _ hS hF K hle hfin
  obtain ⟨⟨M, hM, fl⟩, fl'⟩ := hL K₀ n g Φ Z c l hS hF K hle hfin
  have hd := hD K₀ n g Φ Z c l hS hF K
  refine ⟨⟨1, one_ne_zero, fun _ _ _ A X h => (P.coh_iff h).2 ?_⟩, fun z hz hf => ⟨1, one_ne_zero, fun _ _ _ A X h => (P.coh_iff h).2 ?_⟩⟩
  · refine P.coh_K hK hD hR h1 h2 hS hF le_rfl hle (P.zt h (hd.2.1 A X h)) (P.flat_inclusion_chartRing h (fl M hM dvd_rfl A X h)) fun φ e => ?_
    have hb := hB K₀ n g Φ hF.b_dvd.2.1
    let pl : RegK Φ K₀ →+* (Tot Φ Φ.T → ℂ) := (Pi.ringHom fun w => Pi.evalRingHom _ ⟨w.1.1, w.2.1⟩).comp (RegK Φ K₀).subtype
    have : ∀ f, pl f ∈ P.LL Φ Φ.T K := fun f => by
      obtain ⟨h, k, e⟩ := (hb f).1 f.2
      exact (show (fun w => h w.1.1) = pl f from funext fun w => (e ⟨w.1.1, w.2.1⟩).symm) ▸ P.reg_mem k
    obtain ⟨τ, hτ⟩ := hS.full (φ.comp (pl.codRestrict _ this)) fun f a ha k =>
      (congrArg φ (Subtype.ext (funext fun w => congrFun k _))).trans (e a (hle ha))
    exact ⟨τ, τ.2, fun h k => hτ ⟨fun τ => h τ, (hb _).2 ⟨h, k, fun _ => rfl⟩⟩⟩
  · obtain ⟨M, hM, fl⟩ := fl' z hz hf
    refine P.coh_K hK hD hR h1 h2 hS hF (Set.singleton_subset_iff.2 hz) hle (P.zt h ((hd.2.2 z hz).2 A X h)) (P.flat_inclusion_chartRing h (fl M hM dvd_rfl A X h))
      fun φ e => ⟨z, rfl, fun h k => ?_⟩
    exact (congrArg φ (Subtype.ext (funext fun w => congrArg h (show w.1.1 = z from w.2.1)))).trans (e _ (hf (MumfordTateTateForms.LG.LevelRing.Z.reg_fld Φ z k)))

end MumfordTateTateForms.LG.LevelRing
