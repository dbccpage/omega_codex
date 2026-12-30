import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {G : Type} [Group G] {X N : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup N] [Module ℂ N]
  {π : Representation ℂ G X} {σ : Representation ℂ G N}
def Img (π : Representation ℂ G X) (σ : Representation ℂ G N) : Set (Submodule ℂ X) :=
  {R | ∃ φ : N →ₗ[ℂ] X, EqOn σ π ⊤ φ ∧ R = LinearMap.range φ}
theorem img_inf (hσ : Irred σ) {φ : N →ₗ[ℂ] X} (hφ : EqOn σ π ⊤ φ) {P : Submodule ℂ X} (hP : Inv π P) :
    LinearMap.range φ ≤ P ∨ LinearMap.range φ ⊓ P = ⊥ := by
  rcases hσ.2 _ (hφ.comap hP) with h | h
  · right
    rw [eq_bot_iff]
    rintro x ⟨⟨n, rfl⟩, hx⟩
    have : n ∈ P.comap φ := hx
    rw [h] at this
    simp [(Submodule.mem_bot ℂ).1 this]
  · left
    rintro _ ⟨n, rfl⟩
    have : n ∈ P.comap φ := by rw [h]; trivial
    exact this
theorem inv_sup {A B : Submodule ℂ X} (hA : Inv π A) (hB : Inv π B) : Inv π (A ⊔ B) := fun g x hx => by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]; exact Submodule.add_mem_sup (hA g a ha) (hB g b hb)
theorem inv_range {φ : N →ₗ[ℂ] X} (hφ : EqOn σ π ⊤ φ) : Inv π (LinearMap.range φ) := by
  rintro g _ ⟨n, rfl⟩; exact ⟨σ g n, hφ g n trivial⟩
theorem disj_step {P F R : Submodule ℂ X} (h1 : P ⊓ F = ⊥) (h2 : R ⊓ (P ⊔ F) = ⊥) : P ⊓ (F ⊔ R) = ⊥ := by
  rw [eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  obtain ⟨f, hf, r, hr, rfl⟩ := Submodule.mem_sup.1 hx'
  have hr0 : r ∈ R ⊓ (P ⊔ F) := ⟨hr, by
    have : r = (f + r) - f := by abel
    rw [this]; exact Submodule.sub_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hf)⟩
  rw [h2, Submodule.mem_bot] at hr0
  subst hr0
  rw [add_zero] at hx ⊢
  have : f ∈ P ⊓ F := ⟨hx, hf⟩
  rwa [h1] at this
theorem compl_ext (hσ : Irred σ) (hX : sSup (Img π σ) = ⊤) {P Q : Submodule ℂ X} (hP : Inv π P)
    (hQ : Inv π Q) (hPQ : P ⊓ Q = ⊥) : ∃ F, Inv π F ∧ Q ≤ F ∧ IsCompl P F := by
  obtain ⟨F, hQF, hF⟩ := zorn_le_nonempty₀ {F : Submodule ℂ X | Inv π F ∧ P ⊓ F = ⊥} (fun c hc hch y hy => by
    have hd : DirectedOn (· ≤ ·) c := hch.directedOn
    refine ⟨sSup c, ⟨fun g x hx => ?_, ?_⟩, fun z hz => le_sSup hz⟩
    · obtain ⟨B, hB, hx⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hd).1 hx
      exact le_sSup hB ((hc hB).1 g x hx)
    · rw [eq_bot_iff]
      rintro x ⟨hx, hx'⟩
      obtain ⟨B, hB, hx'⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hd).1 hx'
      have : x ∈ P ⊓ B := ⟨hx, hx'⟩
      rwa [(hc hB).2] at this) Q ⟨hQ, hPQ⟩
  refine ⟨F, hF.1.1, hQF, disjoint_iff.2 hF.1.2, codisjoint_iff.2 ?_⟩
  by_contra hne
  have : ∃ R ∈ Img π σ, ¬ R ≤ P ⊔ F := by
    by_contra h'
    simp only [not_exists, not_and, not_not] at h'
    exact hne (top_le_iff.1 (hX ▸ sSup_le h'))
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hR⟩ := this
  have h2 := (img_inf hσ hφ (inv_sup hP hF.1.1)).resolve_left hR
  have := hF.2 ⟨inv_sup hF.1.1 (inv_range hφ), disj_step hF.1.2 h2⟩ le_sup_left
  exact hR ((le_sup_right.trans this).trans le_sup_right)
theorem proj_eq {R F : Submodule ℂ X} (h : IsCompl R F) (hR : Inv π R) (hF : Inv π F) (g) (x : X) :
    R.projection F h (π g x) = π g (R.projection F h x) := by
  have e := Submodule.projection_add_projection_eq_self h x
  conv_lhs => rw [← e]
  rw [map_add, map_add, Submodule.projection_apply_of_mem_left h (hR g _ (Submodule.projection_apply_mem _ _)),
    Submodule.projection_apply_of_mem_right h (hF g _ (Submodule.projection_apply_mem _ _)), add_zero]
theorem sup_img {𝒟 : Set (X →ₗ[ℂ] X)}
    (hD : ∀ U : Submodule ℂ X, Inv π U → (∀ D ∈ 𝒟, ∀ x ∈ U, D x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hc : ∀ D ∈ 𝒟, ∀ g x, D (π g x) = π g (D x)) {φ : N →ₗ[ℂ] X} (hφ : EqOn σ π ⊤ φ) (h0 : φ ≠ 0) :
    sSup (Img π σ) = ⊤ := by
  refine (hD _ (fun g x hx => ?_) (fun D hD' x hx => ?_)).resolve_left fun h => h0 ?_
  · have : sSup (Img π σ) ≤ (sSup (Img π σ)).comap (π g) := sSup_le fun R hR => by
      obtain ⟨ψ, hψ, rfl⟩ := hR
      rintro _ ⟨n, rfl⟩
      rw [Submodule.mem_comap, ← hψ g n trivial]
      exact Submodule.mem_sSup_of_mem (⟨ψ, hψ, rfl⟩ : LinearMap.range ψ ∈ Img π σ) (LinearMap.mem_range_self ψ _)
    exact this hx
  · have : sSup (Img π σ) ≤ (sSup (Img π σ)).comap D := sSup_le fun R hR => by
      obtain ⟨ψ, hψ, rfl⟩ := hR
      rintro _ ⟨n, rfl⟩
      have hE : EqOn σ π ⊤ (D ∘ₗ ψ) := fun g y _ => by
        simp only [LinearMap.comp_apply, hψ g y trivial, hc D hD']
      exact Submodule.mem_sSup_of_mem (⟨D ∘ₗ ψ, hE, rfl⟩ : LinearMap.range (D ∘ₗ ψ) ∈ Img π σ) (LinearMap.mem_range_self _ n)
    exact this hx
  · refine LinearMap.ext fun n => ?_
    have := Submodule.mem_sSup_of_mem (S := Img π σ) (⟨φ, hφ, rfl⟩ : LinearMap.range φ ∈ Img π σ) (LinearMap.mem_range_self φ n)
    rw [h] at this
    simpa using this
theorem inv_bot : Inv π ⊥ := fun g x hx => by
  rw [Submodule.mem_bot] at hx ⊢; simp [hx]
theorem quo_of (hσ : Irred σ) (hX : sSup (Img π σ) = ⊤) {M : Submodule ℂ X} (hM : Inv π M) (h0 : M ≠ ⊥) :
    ∃ T : X →ₗ[ℂ] N, M.map T = ⊤ ∧ EqOn π σ ⊤ T := by
  obtain ⟨C, hC, -, hMC⟩ := compl_ext hσ hX hM inv_bot (by simp)
  have : ∃ R ∈ Img π σ, ¬ R ≤ C := by
    by_contra h'
    simp only [not_exists, not_and, not_not] at h'
    have hC' : C = ⊤ := top_le_iff.1 (hX ▸ sSup_le h')
    have := hMC.inf_eq_bot
    rw [hC', inf_top_eq] at this
    exact h0 this
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hR⟩ := this
  have hRC := (img_inf hσ hφ hC).resolve_left hR
  obtain ⟨F, hF, hCF, hRF⟩ := compl_ext hσ hX (inv_range hφ) hC hRC
  have hφ0 : φ ≠ 0 := fun e => hR (by simp [e])
  have hinj : Function.Injective φ := hφ.inj hσ hφ0
  let e := LinearEquiv.ofInjective φ hinj
  let T : X →ₗ[ℂ] N := e.symm.toLinearMap ∘ₗ (LinearMap.range φ).projectionOnto F hRF
  have hT : EqOn π σ ⊤ T := fun g x _ => by
    apply e.injective
    apply Subtype.ext
    have h1 := hφ g (e.symm ((LinearMap.range φ).projectionOnto F hRF x)) trivial
    simp only [T, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      Submodule.coe_projectionOnto_apply]
    change _ = φ _
    rw [h1, proj_eq hRF (inv_range hφ) hF]
    congr 1
    have := congrArg Subtype.val (e.apply_symm_apply ((LinearMap.range φ).projectionOnto F hRF x))
    change φ _ = _ at this
    rw [this]; rfl
  refine ⟨T, ?_, hT⟩
  rcases hσ.2 _ (hT.map hM le_top) with h | h
  · exfalso
    have hMF : M ≤ F := fun m hm => by
      have h2 : T m = 0 := by
        have := Submodule.mem_map_of_mem (f := T) hm
        rw [h] at this; exact (Submodule.mem_bot ℂ).1 this
      have h3 : (LinearMap.range φ).projectionOnto F hRF m = 0 := by
        simpa [T] using h2
      exact (Submodule.projectionOnto_apply_eq_zero_iff hRF).1 h3
    have hFt : F = ⊤ := top_le_iff.1 (hMC.sup_eq_top ▸ sup_le hMF hCF)
    have := hRF.inf_eq_bot
    rw [hFt, inf_top_eq] at this
    exact hR (by rw [this]; exact bot_le)
  · exact h
end InducedModule.IsotypicModuleQuotient
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {X : Type} [AddCommGroup X] [Module ℂ X]
  {π : Representation ℂ G X} {J : Subgroup G} (hs : Smooth π) (hJ : IsCompact (J : Set G))
def Zav : Submodule ℂ X := ⨅ g : G, LinearMap.ker (ej hs hJ ∘ₗ π g)
theorem mem_Zav {x} : x ∈ Zav hs hJ ↔ ∀ g, ej hs hJ (π g x) = 0 := by
  simp [Zav, Submodule.mem_iInf]
include hs hJ in
theorem exists_fixed_ne_zero_of_invariant {𝒟 : Set (X →ₗ[ℂ] X)}
    (hD : ∀ U : Submodule ℂ X, Inv π U → (∀ D ∈ 𝒟, ∀ x ∈ U, D x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hc : ∀ D ∈ 𝒟, ∀ g x, D (π g x) = π g (D x)) {x₀} (hx₀ : x₀ ∈ fx π J) (h0 : x₀ ≠ 0)
    {U : Submodule ℂ X} (hU : Inv π U) (hU0 : U ≠ ⊥) : ∃ y ∈ U, y ∈ fx π J ∧ y ≠ 0 := by
  have hZ : Zav hs hJ = ⊥ := by
    refine (hD _ (fun g x hx => ?_) (fun D hD' x hx => ?_)).resolve_right fun h => ?_
    · rw [mem_Zav] at hx ⊢
      intro g'
      rw [← pi_mul]; exact hx _
    · rw [mem_Zav] at hx ⊢
      intro g
      have e : EqOn π π ⊤ D := fun g y _ => hc D hD' g y
      rw [← hc D hD', ← e.ej hs hJ hs, hx g, map_zero]
    · have : x₀ ∈ Zav hs hJ := h ▸ trivial
      rw [mem_Zav] at this
      have := this 1
      rw [map_one, Module.End.one_apply, ej_eq_self_of_mem_fx hs hJ hx₀] at this
      exact h0 this
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
  have : u ∉ Zav hs hJ := by rw [hZ]; simpa using hu0
  rw [mem_Zav] at this
  obtain ⟨g, hg⟩ := not_forall.1 this
  exact ⟨_, ej_mem_of_invariant hs hJ (fun j _ x hx => hU j x hx) (hU g u hu), ej_mem_fx hs hJ _, hg⟩
include hs hJ in
theorem exists_irr {𝒟 : Set (X →ₗ[ℂ] X)}
    (hD : ∀ U : Submodule ℂ X, Inv π U → (∀ D ∈ 𝒟, ∀ x ∈ U, D x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hc : ∀ D ∈ 𝒟, ∀ g x, D (π g x) = π g (D x)) {x₀} (hx₀ : x₀ ∈ fx π J) (h0 : x₀ ≠ 0)
    (hfd : FiniteDimensional ℂ ↥(gen π {x₀} ⊓ fx π J)) :
    ∃ W : Submodule ℂ X, ∃ hW : Inv π W, W ≤ gen π {x₀} ∧ Irred (sub π W hW) := by
  classical
  have hM0 : gen π {x₀} ≠ ⊥ := fun h => h0 (by
    have := mem_gen' (π := π) (Set.mem_singleton x₀); rw [h] at this; simpa using this)
  have fd : ∀ U ≤ gen π {x₀}, FiniteDimensional ℂ ↥(U ⊓ fx π J) := fun U hU =>
    Submodule.finiteDimensional_of_le (inf_le_inf_right _ hU)
  have ex : ∃ d, ∃ U, Inv π U ∧ U ≤ gen π {x₀} ∧ U ≠ ⊥ ∧ Module.finrank ℂ ↥(U ⊓ fx π J) = d :=
    ⟨_, _, gen_inv _, le_rfl, hM0, rfl⟩
  obtain ⟨U, hU, hUM, hU0, hd⟩ := Nat.find_spec ex
  obtain ⟨y, hyU, hyf, hy0⟩ := exists_fixed_ne_zero_of_invariant hs hJ hD hc hx₀ h0 hU hU0
  have hWU : gen π ↑(U ⊓ fx π J) ≤ U := gen_le hU fun z hz => hz.1
  refine ⟨gen π ↑(U ⊓ fx π J), gen_inv _, hWU.trans hUM,
    ⟨⟨⟨y, mem_gen' (show y ∈ (↑(U ⊓ fx π J) : Set X) from ⟨hyU, hyf⟩)⟩, 0, fun e => hy0 (congrArg Subtype.val e)⟩⟩,
    fun B hB => ?_⟩
  have hB' : Inv π (B.map (gen π ↑(U ⊓ fx π J)).subtype) := by
    rintro g _ ⟨z, hz, rfl⟩; exact ⟨_, hB g z hz, rfl⟩
  by_cases e : B.map (gen π ↑(U ⊓ fx π J)).subtype = ⊥
  · left
    rw [eq_bot_iff]
    intro z hz
    have : (z : X) ∈ B.map (gen π ↑(U ⊓ fx π J)).subtype := ⟨z, hz, rfl⟩
    rw [e] at this
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext ((Submodule.mem_bot ℂ).1 this))
  · right
    have hB'W : B.map (gen π ↑(U ⊓ fx π J)).subtype ≤ gen π ↑(U ⊓ fx π J) := Submodule.map_subtype_le _ _
    have h1 := Nat.find_min' ex ⟨_, hB', hB'W.trans (hWU.trans hUM), e, rfl⟩
    have h2 : B.map (gen π ↑(U ⊓ fx π J)).subtype ⊓ fx π J ≤ U ⊓ fx π J := inf_le_inf_right _ (hB'W.trans hWU)
    haveI := fd U hUM
    have h4 := Submodule.eq_of_le_of_finrank_le h2 (by omega)
    have h5 : gen π ↑(U ⊓ fx π J) ≤ B.map (gen π ↑(U ⊓ fx π J)).subtype := gen_le hB' fun z hz => by
      rw [← h4] at hz; exact hz.1
    rw [eq_top_iff]
    intro z _
    obtain ⟨w, hw, hwz⟩ := h5 z.2
    have : w = z := Subtype.ext hwz
    exact this ▸ hw
end InducedModule.IsotypicModuleQuotient
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {G : Type} [Group G] {E P : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup P] [Module ℂ P]
  {τ : Representation ℂ G E} {σ : Representation ℂ G P} {V₀ V₁ : Submodule ℂ E}
def SubquotientPreimage (V₀ V₁ : Submodule ℂ E) (N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)) : Submodule ℂ E :=
  (N'.comap (V₀.comap V₁.subtype).mkQ).map V₁.subtype
theorem mem_subquotientPreimage {N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)} {n : E} :
    n ∈ SubquotientPreimage V₀ V₁ N' ↔ ∃ h : n ∈ V₁, (V₀.comap V₁.subtype).mkQ ⟨n, h⟩ ∈ N' := by
  constructor
  · rintro ⟨⟨x, hx⟩, h, rfl⟩; exact ⟨hx, h⟩
  · rintro ⟨h, h'⟩; exact ⟨⟨n, h⟩, h', rfl⟩
theorem mem_V₁ {N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)} {n : E} (h : n ∈ SubquotientPreimage V₀ V₁ N') : n ∈ V₁ :=
  (mem_subquotientPreimage.1 h).1
def PartialImageSum {s : ℕ} (α : Fin s → P →ₗ[ℂ] E) (I : Submodule ℂ P) (i : ℕ) : Submodule ℂ E :=
  ⨆ (l : Fin s) (_ : l.val < i), I.map (α l)
theorem cls_eq {N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)} {C : Submodule ℂ E}
    (hC : SubquotientPreimage V₀ V₁ N' ⊓ C ≤ V₀) {n n' : E} (hn : n ∈ SubquotientPreimage V₀ V₁ N') (hn' : n' ∈ SubquotientPreimage V₀ V₁ N') (h : n - n' ∈ C) :
    (V₀.comap V₁.subtype).mkQ ⟨n, mem_V₁ hn⟩ = (V₀.comap V₁.subtype).mkQ ⟨n', mem_V₁ hn'⟩ := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact hC ⟨Submodule.sub_mem _ hn hn', h⟩
section pick
variable {N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)} {C D : Submodule ℂ E} (α₀ : P →ₗ[ℂ] E)
open Classical in
def pick (D C : Submodule ℂ E) (α₀ : P →ₗ[ℂ] E) (F : P) : E := if h : ∃ n ∈ D, α₀ F - n ∈ C then h.choose else 0
theorem pick_mem (F : P) : pick D C α₀ F ∈ D := by
  unfold pick; split_ifs with h
  · exact h.choose_spec.1
  · exact D.zero_mem
theorem pick_sub {F : P} (hF : α₀ F ∈ D ⊔ C) : α₀ F - pick D C α₀ F ∈ C := by
  have h : ∃ n ∈ D, α₀ F - n ∈ C := by
    obtain ⟨d, hd, c, hc, e⟩ := Submodule.mem_sup.1 hF
    exact ⟨d, hd, by rw [← e, add_sub_cancel_left]; exact hc⟩
  unfold pick; rw [dif_pos h]; exact h.choose_spec.2
variable (hD : D ≤ SubquotientPreimage V₀ V₁ N') (hC : SubquotientPreimage V₀ V₁ N' ⊓ C ≤ V₀)
variable (C) in
def componentClass (F : P) : V₁ ⧸ V₀.comap V₁.subtype := (V₀.comap V₁.subtype).mkQ ⟨pick D C α₀ F, mem_V₁ (hD (pick_mem α₀ F))⟩
include hC in
theorem componentClass_eq_mkQ {F : P} (hF : α₀ F ∈ D ⊔ C) {n} (hn : n ∈ D) (h : α₀ F - n ∈ C) :
    componentClass C α₀ hD F = (V₀.comap V₁.subtype).mkQ ⟨n, mem_V₁ (hD hn)⟩ :=
  cls_eq hC (hD (pick_mem α₀ F)) (hD hn) (by
    have := Submodule.sub_mem _ h (pick_sub α₀ hF)
    rwa [sub_sub_sub_cancel_left] at this)
variable (C) in
theorem componentClass_mem (F : P) : componentClass C α₀ hD F ∈ N' := (mem_subquotientPreimage.1 (hD (pick_mem α₀ F))).2
variable (C) in
include hC in
def tz (B : Submodule ℂ P) (hB : ∀ F ∈ B, α₀ F ∈ D ⊔ C) : B →ₗ[ℂ] N' where
  toFun F := ⟨componentClass C α₀ hD F, componentClass_mem C α₀ hD F⟩
  map_add' F F' := by
    apply Subtype.ext
    have h1 := pick_sub α₀ (hB _ F.2)
    have h2 := pick_sub α₀ (hB _ F'.2)
    have e := componentClass_eq_mkQ α₀ hD hC (F := (F + F' : B)) (hB _ (F + F').2) (D.add_mem (pick_mem α₀ F) (pick_mem α₀ F'))
      (by rw [Submodule.coe_add, map_add, add_sub_add_comm]; exact C.add_mem h1 h2)
    have e' : componentClass C α₀ hD (↑F + ↑F') = _ := e
    show componentClass C α₀ hD (↑F + ↑F') = componentClass C α₀ hD ↑F + componentClass C α₀ hD ↑F'
    rw [e', componentClass, componentClass, ← map_add]; rfl
  map_smul' c F := by
    apply Subtype.ext
    have h1 := pick_sub α₀ (hB _ F.2)
    have e := componentClass_eq_mkQ α₀ hD hC (F := (c • F : B)) (hB _ (c • F).2) (D.smul_mem c (pick_mem α₀ F))
      (by rw [Submodule.coe_smul, map_smul, ← smul_sub]; exact C.smul_mem c h1)
    have e' : componentClass C α₀ hD (c • ↑F) = _ := e
    show componentClass C α₀ hD (c • ↑F) = c • componentClass C α₀ hD ↑F
    rw [e', componentClass, ← map_smul]; rfl
end pick
def qR (h0 : Inv τ V₀) (h1 : Inv τ V₁) : Representation ℂ G (V₁ ⧸ V₀.comap V₁.subtype) :=
  quo (sub τ V₁ h1) _ fun g x hx => h0 g x.1 hx
theorem qR_mk (h0 : Inv τ V₀) (h1 : Inv τ V₁) (g) (n : E) (hn : n ∈ V₁) :
    qR h0 h1 g ((V₀.comap V₁.subtype).mkQ ⟨n, hn⟩) = (V₀.comap V₁.subtype).mkQ ⟨τ g n, h1 g n hn⟩ := rfl
theorem invariant_subquotientPreimage (h0 : Inv τ V₀) (h1 : Inv τ V₁) {N'} (hN : Inv (qR h0 h1) N') : Inv τ (SubquotientPreimage V₀ V₁ N') := fun g n hn => by
  obtain ⟨h, h'⟩ := mem_subquotientPreimage.1 hn
  exact mem_subquotientPreimage.2 ⟨h1 g n h, by rw [← qR_mk h0 h1 g n h]; exact hN g _ h'⟩
theorem inv_inf {A B : Submodule ℂ E} (hA : Inv τ A) (hB : Inv τ B) : Inv τ (A ⊓ B) :=
  fun g x hx => ⟨hA g x hx.1, hB g x hx.2⟩
theorem inv_Asum_of_equivariant {s} {α : Fin s → P →ₗ[ℂ] E} {I : Submodule ℂ P} (hI : Inv σ I)
    (hα : ∀ l g, ∀ F ∈ I, α l (σ g F) = τ g (α l F)) (i : ℕ) : Inv τ (PartialImageSum α I i) := fun g x hx => by
  have : PartialImageSum α I i ≤ (PartialImageSum α I i).comap (τ g) := iSup₂_le fun l hl => by
    rintro _ ⟨F, hF, rfl⟩
    rw [Submodule.mem_comap, ← hα l g F hF]
    exact Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem hl ⟨_, hI g F hF, rfl⟩)
  exact this hx
theorem Asum_zero_eq_bot {s} (α : Fin s → P →ₗ[ℂ] E) (I : Submodule ℂ P) : PartialImageSum α I 0 = ⊥ :=
  eq_bot_iff.2 (iSup₂_le fun l hl => absurd hl (Nat.not_lt_zero _))
theorem Asum_succ_eq_sup_map {s} (α : Fin s → P →ₗ[ℂ] E) (I : Submodule ℂ P) {j : ℕ} (hj : j < s) :
    PartialImageSum α I (j + 1) = PartialImageSum α I j ⊔ I.map (α ⟨j, hj⟩) := by
  refine le_antisymm (iSup₂_le fun l hl => ?_) (sup_le (iSup₂_le fun l hl => ?_) ?_)
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
    · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun (l : Fin s) (_ : l.val < j) => I.map (α l)) l h le_rfl)
    · have : l = ⟨j, hj⟩ := Fin.ext h
      subst this; exact le_sup_right
  · exact le_iSup₂_of_le (f := fun (l : Fin s) (_ : l.val < j + 1) => I.map (α l)) l (Nat.lt_succ_of_lt hl) le_rfl
  · exact le_iSup₂_of_le (f := fun (l : Fin s) (_ : l.val < j + 1) => I.map (α l)) ⟨j, hj⟩ (Nat.lt_succ_self j) le_rfl
end InducedModule.IsotypicModuleQuotient
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {G : Type} [Group G] {E P : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup P] [Module ℂ P]
  {τ : Representation ℂ G E} {σ : Representation ℂ G P} {V₀ V₁ : Submodule ℂ E}
theorem exists_inv_equivariant_map_eq_top {s} (α : Fin s → P →ₗ[ℂ] E) {I : Submodule ℂ P} (hI : Inv σ I)
    (hα : ∀ l g, ∀ F ∈ I, α l (σ g F) = τ g (α l F)) (h0 : Inv τ V₀) (h1 : Inv τ V₁)
    {N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)} (hN : Inv (qR h0 h1) N') (hirr : Irred (sub _ N' hN))
    (hcov : N' ≤ ((PartialImageSum α I s).comap V₁.subtype).map (V₀.comap V₁.subtype).mkQ) :
    ∃ A ≤ I, Inv σ A ∧ ∃ T : P →ₗ[ℂ] N', A.map T = ⊤ ∧ ∀ g, ∀ F ∈ A, T (σ g F) = sub _ N' hN g (T F) := by
  classical
  have ex : ∃ i, ¬ SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I i ≤ V₀ := by
    have := hirr.1
    obtain ⟨n', hn'⟩ := exists_ne (0 : N')
    obtain ⟨b, hb, hbn⟩ := hcov n'.2
    refine ⟨s, fun h => hn' (Subtype.ext ?_)⟩
    have hbN : (b : E) ∈ SubquotientPreimage V₀ V₁ N' := mem_subquotientPreimage.2 ⟨b.2, by rw [hbn]; exact n'.2⟩
    have := h ⟨hbN, hb⟩
    rw [← hbn]
    exact (Submodule.Quotient.mk_eq_zero _).2 this
  set i := Nat.find ex with hi
  have hi0 : i ≠ 0 := fun e => Nat.find_spec ex (by rw [← hi, e, Asum_zero_eq_bot]; simp)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hi0
  have hjs : j < s := by
    have := Nat.find_min' ex (m := s) (by
      obtain ⟨k, hk⟩ := ex
      exact fun h => hk (le_trans (inf_le_inf_left _ (iSup₂_le fun l _ =>
        le_iSup₂_of_le (f := fun (l : Fin s) (_ : l.val < s) => I.map (α l)) l l.2 le_rfl)) h))
    omega
  have hC : SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I j ≤ V₀ := not_not.1 (Nat.find_min ex (by omega))
  have hDi : ¬ SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1) ≤ V₀ := by
    have := Nat.find_spec ex; rw [← hi, hj] at this; exact this
  obtain ⟨α₀, hα₀⟩ : ∃ f, f = α ⟨j, hjs⟩ := ⟨_, rfl⟩
  have hα' : ∀ g, ∀ F ∈ I, α₀ (σ g F) = τ g (α₀ F) := hα₀ ▸ hα _
  have hNt := invariant_subquotientPreimage h0 h1 hN
  have hDinv : Inv τ (SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1)) := inv_inf hNt (inv_Asum_of_equivariant hI hα (j + 1))
  have hD : SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1) ≤ SubquotientPreimage V₀ V₁ N' := inf_le_left
  have hB : ∀ F ∈ I ⊓ ((SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1)) ⊔ PartialImageSum α I j).comap α₀,
      α₀ F ∈ (SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1)) ⊔ PartialImageSum α I j := fun F hF => hF.2
  obtain ⟨T, hT⟩ := LinearMap.exists_extend (tz (PartialImageSum α I j) α₀ hD hC _ hB)
  have hTF : ∀ F (hF : F ∈ I ⊓ ((SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1)) ⊔ PartialImageSum α I j).comap α₀),
      (T F : V₁ ⧸ V₀.comap V₁.subtype) = componentClass (PartialImageSum α I j) α₀ hD F := fun F hF =>
    congrArg Subtype.val (LinearMap.congr_fun hT ⟨F, hF⟩)
  have hBinv : Inv σ (I ⊓ ((SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1)) ⊔ PartialImageSum α I j).comap α₀) := fun g F hF =>
    ⟨hI g F hF.1, by
      show σ g F ∈ Submodule.comap α₀ _
      rw [Submodule.mem_comap, hα' g F hF.1]; exact inv_sup hDinv (inv_Asum_of_equivariant hI hα j) g _ hF.2⟩
  have heq : ∀ g, ∀ F ∈ I ⊓ ((SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1)) ⊔ PartialImageSum α I j).comap α₀,
      T (σ g F) = sub _ N' hN g (T F) := fun g F hF => by
    apply Subtype.ext
    rw [hTF _ (hBinv g F hF)]
    show _ = qR h0 h1 g (T F : V₁ ⧸ V₀.comap V₁.subtype)
    rw [hTF F hF]
    have hp := pick_mem (D := SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1)) (C := PartialImageSum α I j) α₀ F
    rw [componentClass_eq_mkQ α₀ hD hC (hB _ (hBinv g F hF)) (hDinv g _ hp)
      (by rw [hα' g F hF.1, ← map_sub]; exact inv_Asum_of_equivariant hI hα j g _ (pick_sub α₀ (hB F hF)))]
    rfl
  refine ⟨_, inf_le_left, hBinv, T, ?_, heq⟩
  obtain ⟨n, ⟨hnN, hnA⟩, hn0⟩ := SetLike.not_le_iff_exists.1 hDi
  have hnA' := hnA
  rw [Asum_succ_eq_sup_map α I hjs, ← hα₀] at hnA'
  obtain ⟨c, hc, _, ⟨F, hFI, rfl⟩, hcn⟩ := Submodule.mem_sup.1 hnA'
  have hsub : α₀ F - n = -c := by rw [← hcn]; abel
  have hFB : F ∈ I ⊓ ((SubquotientPreimage V₀ V₁ N' ⊓ PartialImageSum α I (j + 1)) ⊔ PartialImageSum α I j).comap α₀ := ⟨hFI, by
    show F ∈ Submodule.comap α₀ _
    have : α₀ F = n + -c := by rw [← hcn]; abel
    rw [Submodule.mem_comap, this]; exact Submodule.add_mem_sup ⟨hnN, hnA⟩ (neg_mem hc)⟩
  have hTn : (T F : V₁ ⧸ V₀.comap V₁.subtype) = (V₀.comap V₁.subtype).mkQ ⟨n, mem_V₁ hnN⟩ := by
    rw [hTF F hFB]
    exact componentClass_eq_mkQ α₀ hD hC (hB F hFB) ⟨hnN, hnA⟩ (by rw [hsub]; exact neg_mem hc)
  rcases hirr.2 (Submodule.map T _) (by rintro g _ ⟨F', hF', rfl⟩; exact ⟨_, hBinv g F' hF', heq g F' hF'⟩) with h | h
  · exfalso; apply hn0
    have h2 : T F = 0 := by
      have := Submodule.mem_map_of_mem (f := T) hFB; rw [h] at this; exact (Submodule.mem_bot ℂ).1 this
    have h3 := congrArg Subtype.val h2
    rw [hTn, Submodule.mkQ_apply, ZeroMemClass.coe_zero] at h3
    exact (Submodule.Quotient.mk_eq_zero (V₀.comap V₁.subtype) (x := ⟨n, mem_V₁ hnN⟩)).1 h3
  · exact h
end InducedModule.IsotypicModuleQuotient
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac
variable {G : Type} [Group G] {E P : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup P] [Module ℂ P]
  {τ : Representation ℂ G E} {σ : Representation ℂ G P} {V₀ V₁ : Submodule ℂ E}
theorem lift_of (h0 : Inv τ V₀) (h1 : Inv τ V₁) {N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)}
    (hN : Inv (qR h0 h1) N') [Nontrivial N'] : ∃ T : N' →ₗ[ℂ] E, (∃ y, T y ∉ V₀) ∧
      ∀ y, T y ∈ V₁ ∧ ∀ g, T (sub _ N' hN g y) - τ g (T y) ∈ V₀ := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (V₀.comap V₁.subtype).mkQ
    (Submodule.range_mkQ _)
  have hs' : ∀ x, (V₀.comap V₁.subtype).mkQ (s x) = x := fun x => LinearMap.congr_fun hs x
  refine ⟨V₁.subtype ∘ₗ s ∘ₗ N'.subtype, ?_, fun y => ⟨(s y).2, fun g => ?_⟩⟩
  · obtain ⟨y, hy⟩ := exists_ne (0 : N')
    refine ⟨y, fun h => hy (Subtype.ext ?_)⟩
    rw [← hs' y]
    exact (Submodule.Quotient.mk_eq_zero _).2 h
  · have e : (V₀.comap V₁.subtype).mkQ (s (sub _ N' hN g y) - sub τ V₁ h1 g (s y)) = 0 := by
      rw [map_sub, hs']
      show qR h0 h1 g (y : V₁ ⧸ V₀.comap V₁.subtype) - qR h0 h1 g ((V₀.comap V₁.subtype).mkQ (s y)) = 0
      rw [hs', sub_self]
    rw [Submodule.mkQ_apply] at e
    exact (Submodule.Quotient.mk_eq_zero (V₀.comap V₁.subtype) (x := s (sub _ N' hN g y) - sub τ V₁ h1 g (s y))).1 e
theorem exists_equivariant_surjection_subquotient (h0 : Inv τ V₀) (h1 : Inv τ V₁) {N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)}
    (hN : Inv (qR h0 h1) N') (hirr : Irred (sub _ N' hN)) {𝒟 : Set ((V₁ ⧸ V₀.comap V₁.subtype) →ₗ[ℂ] (V₁ ⧸ V₀.comap V₁.subtype))}
    (hD : ∀ U, Inv (qR h0 h1) U → (∀ D ∈ 𝒟, ∀ x ∈ U, D x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hc : ∀ D ∈ 𝒟, ∀ g x, D (qR h0 h1 g x) = qR h0 h1 g (D x)) {α : P →ₗ[ℂ] E} {I : Submodule ℂ P}
    (hI : Inv σ I) (hα : ∀ g, ∀ F ∈ I, α (σ g F) = τ g (α F)) (hαV : I.map α ≤ V₁) (hα0 : ¬ I.map α ≤ V₀) :
    ∃ T : P →ₗ[ℂ] N', I.map T = ⊤ ∧ ∀ g, ∀ F ∈ I, T (σ g F) = sub _ N' hN g (T F) := by
  have := hirr.1
  have hX := sup_img hD hc (φ := N'.subtype) (σ := sub _ N' hN) (fun g y _ => rfl) (fun e => by
    obtain ⟨y, hy⟩ := exists_ne (0 : N'); exact hy (Subtype.ext (LinearMap.congr_fun e y)))
  have hM : Inv (qR h0 h1) (((I.map α).comap V₁.subtype).map (V₀.comap V₁.subtype).mkQ) := by
    rintro g _ ⟨x, ⟨F, hF, e⟩, rfl⟩
    exact ⟨sub τ V₁ h1 g x, ⟨σ g F, hI g F hF, by
      show α (σ g F) = τ g x.1
      rw [hα g F hF, e]; rfl⟩, rfl⟩
  obtain ⟨_, ⟨F₀, hF₀, rfl⟩, he⟩ := SetLike.not_le_iff_exists.1 hα0
  have hM0 : ((I.map α).comap V₁.subtype).map (V₀.comap V₁.subtype).mkQ ≠ ⊥ := fun h => he (by
    have := Submodule.mem_map_of_mem (f := (V₀.comap V₁.subtype).mkQ)
      (show (⟨α F₀, hαV ⟨F₀, hF₀, rfl⟩⟩ : V₁) ∈ (I.map α).comap V₁.subtype from ⟨F₀, hF₀, rfl⟩)
    rw [h, Submodule.mem_bot, Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.mk_eq_zero (V₀.comap V₁.subtype) (x := ⟨α F₀, hαV ⟨F₀, hF₀, rfl⟩⟩)).1 this)
  obtain ⟨T', hT'M, hT'⟩ := quo_of hirr hX hM hM0
  obtain ⟨T, hT⟩ := LinearMap.exists_extend
    (T' ∘ₗ (V₀.comap V₁.subtype).mkQ ∘ₗ LinearMap.codRestrict V₁ (α ∘ₗ I.subtype) (fun F => hαV ⟨F, F.2, rfl⟩))
  have hTF : ∀ F (hF : F ∈ I), T F = T' ((V₀.comap V₁.subtype).mkQ ⟨α F, hαV ⟨F, hF, rfl⟩⟩) := fun F hF =>
    LinearMap.congr_fun hT ⟨F, hF⟩
  refine ⟨T, eq_top_iff.2 fun y _ => ?_, fun g F hF => ?_⟩
  · obtain ⟨_, ⟨x, ⟨F, hF, e⟩, rfl⟩, rfl⟩ : y ∈ Submodule.map T' _ := by rw [hT'M]; trivial
    refine ⟨F, hF, ?_⟩
    rw [hTF F hF]
    congr 2
    exact Subtype.ext e
  · rw [hTF _ (hI g F hF), hTF F hF, ← hT' g _ trivial, qR_mk h0 h1 g _ (hαV ⟨F, hF, rfl⟩)]
    congr 2
    exact Subtype.ext (hα g F hF)
end InducedModule.IsotypicModuleQuotient
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {E P : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup P] [Module ℂ P] {τ : Representation ℂ G E} {σ : Representation ℂ G P}
def SmV (τ : Representation ℂ G E) : Submodule ℂ E where
  carrier := {x | ∀ᶠ g in 𝓝 (1 : G), τ g x = x}
  zero_mem' := Eventually.of_forall fun g => map_zero _
  add_mem' := fun h h' => (h.and h').mono fun g e => by rw [map_add, e.1, e.2]
  smul_mem' := fun c _ h => h.mono fun g e => by rw [map_smul, e]
theorem smooth_of {S : Submodule ℂ E} (hS : Inv τ S) (h : S ≤ SmV τ) : Smooth (sub τ S hS) :=
  smooth_iff.2 fun x => (h x.2).mono fun g e => Subtype.ext e
theorem Asum_le_SmV_of_equivariant {s} {α : Fin s → P →ₗ[ℂ] E} {I : Submodule ℂ P} (hI : I ≤ SmV σ)
    (hα : ∀ l g, ∀ F ∈ I, α l (σ g F) = τ g (α l F)) (i : ℕ) : PartialImageSum α I i ≤ SmV τ :=
  iSup₂_le fun l _ => by
    rintro _ ⟨F, hF, rfl⟩
    exact (hI hF).mono fun g e => by rw [← hα l g F hF, e]
theorem finiteDimensional_Asum_inf_fx {s} {α : Fin s → P →ₗ[ℂ] E} {I : Submodule ℂ P} (hI : Inv σ I) (hIs : I ≤ SmV σ)
    (hα : ∀ l g, ∀ F ∈ I, α l (σ g F) = τ g (α l F)) {J : Subgroup G} (hJ : IsCompact (J : Set G))
    (hfd : FiniteDimensional ℂ (fx (sub σ I hI) J)) : FiniteDimensional ℂ ↥(PartialImageSum α I s ⊓ fx τ J) := by
  have hS : Inv τ (PartialImageSum α I s) := inv_Asum_of_equivariant hI hα s
  have hsS := smooth_of hS (Asum_le_SmV_of_equivariant hIs hα s)
  have hsI := smooth_of hI hIs
  let αS : Fin s → I →ₗ[ℂ] PartialImageSum α I s := fun l => LinearMap.codRestrict _ (α l ∘ₗ I.subtype)
    (fun F => Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem l.2 ⟨F, F.2, rfl⟩))
  have eS : ∀ l, EqOn (sub σ I hI) (sub τ _ hS) ⊤ (αS l) := fun l g F _ => Subtype.ext (hα l g F.1 F.2)
  have key : PartialImageSum α I s ≤ ((⨆ l, (fx (sub σ I hI) J).map (αS l)).comap (ej hsS hJ)).map (PartialImageSum α I s).subtype :=
    iSup₂_le fun l hl => by
      rintro _ ⟨F, hF, rfl⟩
      refine ⟨αS l ⟨F, hF⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, ← (eS l).ej hsI hJ hsS]
      exact Submodule.mem_iSup_of_mem l ⟨_, ej_mem_fx hsI hJ _, rfl⟩
  have hle : PartialImageSum α I s ⊓ fx τ J ≤ (⨆ l, (fx (sub σ I hI) J).map (αS l)).map (PartialImageSum α I s).subtype := by
    rintro b ⟨hb, hbf⟩
    obtain ⟨b', hb', rfl⟩ := key hb
    refine ⟨b', ?_, rfl⟩
    have : ej hsS hJ b' = b' := ej_eq_self_of_mem_fx hsS hJ (fun j hj => Subtype.ext (hbf j hj))
    rw [SetLike.mem_coe, Submodule.mem_comap, this] at hb'; exact hb'
  exact Submodule.finiteDimensional_of_le hle
end InducedModule.IsotypicModuleQuotient
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac Filter Topology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {E P : Type} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup P] [Module ℂ P] {τ : Representation ℂ G E} {σ : Representation ℂ G P} {V₀ V₁ : Submodule ℂ E}
theorem master (h0 : Inv τ V₀) (h1 : Inv τ V₁) (hlt : V₀ < V₁) (hV₁ : V₁ ≤ SmV τ) {I : Submodule ℂ P}
    (hI : Inv σ I) (hIs : I ≤ SmV σ)
    (hJ : ∀ f ∈ V₁, ∃ J : Subgroup G, IsCompact (J : Set G) ∧ (∀ j ∈ J, τ j f = f) ∧
      FiniteDimensional ℂ (fx (sub σ I hI) J))
    {𝒟 : Set ((V₁ ⧸ V₀.comap V₁.subtype) →ₗ[ℂ] (V₁ ⧸ V₀.comap V₁.subtype))}
    (hD : ∀ U, Inv (qR h0 h1) U → (∀ D ∈ 𝒟, ∀ x ∈ U, D x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hc : ∀ D ∈ 𝒟, ∀ g x, D (qR h0 h1 g x) = qR h0 h1 g (D x))
    (hcov : ∀ f ∈ V₁, ∃ s, ∃ α : Fin s → P →ₗ[ℂ] E, (∀ l g, ∀ F ∈ I, α l (σ g F) = τ g (α l F)) ∧
      f ∈ PartialImageSum α I s) :
    ∃ (N' : Submodule ℂ (V₁ ⧸ V₀.comap V₁.subtype)) (hN : Inv (qR h0 h1) N'), Irred (sub _ N' hN) ∧
      Smooth (sub _ N' hN) ∧
      ∃ A ≤ I, Inv σ A ∧ ∃ T : P →ₗ[ℂ] N', A.map T = ⊤ ∧ ∀ g, ∀ F ∈ A, T (σ g F) = sub _ N' hN g (T F) := by
  obtain ⟨f, hf1, hf0⟩ := SetLike.exists_of_lt hlt
  obtain ⟨J, hJc, hJf, hfd⟩ := hJ f hf1
  obtain ⟨s, α, hα, hfS⟩ := hcov f hf1
  have hs1 : Smooth (sub τ V₁ h1) := smooth_of h1 hV₁
  have hsX : Smooth (qR h0 h1) := smooth_quo hs1 _
  have hx₀ : (V₀.comap V₁.subtype).mkQ ⟨f, hf1⟩ ∈ fx (qR h0 h1) J := fun j hj => by
    rw [qR_mk]; congr 2; exact hJf j hj
  have h0' : (V₀.comap V₁.subtype).mkQ ⟨f, hf1⟩ ≠ 0 := fun e => hf0
    ((Submodule.Quotient.mk_eq_zero (V₀.comap V₁.subtype) (x := ⟨f, hf1⟩)).1 (by rwa [Submodule.mkQ_apply] at e))
  have hB : Inv (sub τ V₁ h1) ((PartialImageSum α I s).comap V₁.subtype) := fun g x hx => inv_Asum_of_equivariant hI hα s g _ hx
  have hgen : gen (qR h0 h1) {(V₀.comap V₁.subtype).mkQ ⟨f, hf1⟩} ≤
      ((PartialImageSum α I s).comap V₁.subtype).map (V₀.comap V₁.subtype).mkQ :=
    gen_le ((eqOn_mkQ _).map hB le_top) (by
      rintro _ rfl; exact ⟨⟨f, hf1⟩, hfS, rfl⟩)
  have fdS := finiteDimensional_Asum_inf_fx hI hIs hα hJc hfd
  have hle : gen (qR h0 h1) {(V₀.comap V₁.subtype).mkQ ⟨f, hf1⟩} ⊓ fx (qR h0 h1) J ≤
      (((PartialImageSum α I s).comap V₁.subtype) ⊓ fx (sub τ V₁ h1) J).map (V₀.comap V₁.subtype).mkQ := by
    rintro y ⟨hy, hyf⟩
    have e : EqOn (sub τ V₁ h1) (qR h0 h1) ((PartialImageSum α I s).comap V₁.subtype) (V₀.comap V₁.subtype).mkQ :=
      fun g x _ => eqOn_mkQ _ g x trivial
    obtain ⟨x, hxB, hxf, rfl⟩ := e.fx hs1 hJc hB hsX hyf (hgen hy)
    exact ⟨x, ⟨hxB, hxf⟩, rfl⟩
  have h2 : (((PartialImageSum α I s).comap V₁.subtype) ⊓ fx (sub τ V₁ h1) J).map V₁.subtype ≤ PartialImageSum α I s ⊓ fx τ J := by
    rintro _ ⟨x, ⟨hx, hxf⟩, rfl⟩
    exact ⟨hx, fun j hj => congrArg Subtype.val (hxf j hj)⟩
  have := Submodule.finiteDimensional_of_le h2
  have := LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective V₁.subtype Subtype.val_injective
    (((PartialImageSum α I s).comap V₁.subtype) ⊓ fx (sub τ V₁ h1) J)).symm
  have hfdX := Submodule.finiteDimensional_of_le hle
  obtain ⟨N', hN, hNle, hirr⟩ := exists_irr hsX hJc hD hc hx₀ h0' hfdX
  exact ⟨N', hN, hirr, smooth_sub hsX hN, exists_inv_equivariant_map_eq_top α hI hα h0 h1 hN hirr (hNle.trans hgen)⟩
end InducedModule.IsotypicModuleQuotient
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl cj)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient)
open AutomorphicRepComparison.LocalComponent (IsLocalCommutingOperator isLocalCommutingOperator_rightTranslate op_lie comm_12 differentiableAt_realPlace_exp dC dJ rtF)
open LocalHarmonicAnalysis.Jac (Inv sub quo)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def localRightTranslationRep (v : Pl K) : Representation ℂ (GLv (Fin n) v) (Fa K n) where
  toFun g := AutomorphicRepresentationsGL.Loc.rtL (finitePlaceEmbeddingGL v g)
  map_one' := LinearMap.ext fun f => funext fun x => by simp [AutomorphicRepresentationsGL.Loc.rtL]
  map_mul' a b := LinearMap.ext fun f => funext fun x => by simp [AutomorphicRepresentationsGL.Loc.rtL, mul_assoc]
theorem localRightTranslationRep_apply (g) (f : Fa K n) : localRightTranslationRep v g f = rt (finitePlaceEmbeddingGL v g) f := rfl
theorem stable_of_operators_and_local_translates {W V S : Submodule ℂ (Fa K n)} (hW : IsAdelicLieCompactSubmodule W) (hV : IsAdelicLieCompactSubmodule V) (hWV : W ≤ V) (hsm : ∀ φ ∈ V, RankinSelbergTheory.Sm φ)
    (hop : ∀ o, IsLocalCommutingOperator W V v o → ∀ φ ∈ S, o φ ∈ S) (hrt : ∀ g, ∀ φ ∈ S, rt (finitePlaceEmbeddingGL v g) φ ∈ S) : IsAdelicLieCompactSubmodule S := by
  intro φ hφ
  have L : ∀ {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (X : Matrix (Fin n) (Fin n) 𝕜), (∀ x, (j x).2 = 1) →
      (∀ a ∈ V, ∀ g, DifferentiableAt ℝ (fun t : ℝ => a (g * j (matrixExpGL X t))) 0) → (∀ a ∈ V, lieDerivativeAlong j X a ∈ V) →
      (∀ a ∈ W, lieDerivativeAlong j X a ∈ W) → lieDerivativeAlong j X φ ∈ S := fun j X a b c d =>
    hop _ (op_lie (v := v) j X a b c d) φ hφ
  refine ⟨⟨fun w X => L _ X (fun _ => rfl) (fun a h => differentiableAt_realPlace_exp (hsm a h) w X) (fun a h => (hV a h).1.1 w X)
      (fun a h => (hW a h).1.1 w X), fun w => ⟨fun X => L _ X (fun _ => rfl) (fun a h => dC (hsm a h) w X)
      (fun a h => ((hV a h).1.2 w).1 X) (fun a h => ((hW a h).1.2 w).1 X), fun X => L _ X (fun _ => rfl)
      (fun a h => dJ (hsm a h) w X) (fun a h => ((hV a h).1.2 w).2 X) (fun a h => ((hW a h).1.2 w).2 X)⟩⟩,
    fun k hk => ?_, fun h => ?_⟩
  · exact hop _ (isLocalCommutingOperator_rightTranslate (fun g => comm_12 rfl (AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst v g)) (fun a ha => (hV a ha).2.1 k hk)
      (fun a ha => (hW a ha).2.1 k hk)) φ hφ
  · set b := LocalHarmonicAnalysis.NumberFieldFlath.cA v ((1, h) : GK K n) with hb
    set a : GK K n := (1, h) * (finitePlaceEmbeddingGL v b)⁻¹ with ha
    have a1 : a = (1, a.2) := Prod.ext (by simp [ha, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) rfl
    have am : a ∈ (LocalHarmonicAnalysis.NumberFieldFlath.cA (n := n) v).ker := by
      rw [MonoidHom.mem_ker, ha, map_mul, map_inv, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self, ← hb, mul_inv_cancel]
    have e : ((1, h) : GK K n) = a * finitePlaceEmbeddingGL v b := by rw [ha, inv_mul_cancel_right]
    have ak : ∀ g, a * finitePlaceEmbeddingGL v g = finitePlaceEmbeddingGL v g * a := fun g => (LocalHarmonicAnalysis.NumberFieldFlath.isLocalProductRight_finitePlace v).comm ⟨a, am⟩ g
    rw [e, AutomorphicRepresentationsGL.Loc.rightTranslate_mul_eq]
    refine hop _ (isLocalCommutingOperator_rightTranslate ak (fun f hf => ?_) (fun f hf => ?_)) _ (hrt b φ hφ)
    · rw [a1]; exact (hV f hf).2.2 _
    · rw [a1]; exact (hW f hf).2.2 _
end InducedModule.IsotypicModuleQuotient
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.IsotypicModuleQuotient
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin Pl cj)
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient)
open AutomorphicRepComparison.LocalComponent (IsLocalCommutingOperator rtF)
open LocalHarmonicAnalysis.Jac (Inv sub quo)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {V₀ V₁ : Submodule ℂ (Fa K n)}
def opL {o : Fa K n → Fa K n} (ho : IsLocalCommutingOperator V₀ V₁ v o) : V₁ →ₗ[ℂ] V₁ where
  toFun a := ⟨o a, ho.mv a a.2⟩
  map_add' a b := Subtype.ext (ho.add _ a.2 _ b.2)
  map_smul' c a := Subtype.ext (ho.smul c _ a.2)
def SubquotientOperator {o : Fa K n → Fa K n} (ho : IsLocalCommutingOperator V₀ V₁ v o) :
    (V₁ ⧸ V₀.comap V₁.subtype) →ₗ[ℂ] (V₁ ⧸ V₀.comap V₁.subtype) :=
  Submodule.mapQ _ _ (opL ho) (fun a ha => ho.mw _ ha)
def SubquotientOperatorSet (V₀ V₁ : Submodule ℂ (Fa K n)) (v : Pl K) :
    Set ((V₁ ⧸ V₀.comap V₁.subtype) →ₗ[ℂ] (V₁ ⧸ V₀.comap V₁.subtype)) :=
  {D | ∃ o, ∃ ho : IsLocalCommutingOperator V₀ V₁ v o, D = SubquotientOperator ho}
theorem dop_comm_of_inv (h0 : Inv (localRightTranslationRep (n := n) v) V₀) (h1 : Inv (localRightTranslationRep v) V₁) :
    ∀ D ∈ SubquotientOperatorSet V₀ V₁ v, ∀ g x, D (qR h0 h1 g x) = qR h0 h1 g (D x) := by
  rintro _ ⟨o, ho, rfl⟩ g x
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (opL ho (sub (localRightTranslationRep v) V₁ h1 g a)) =
    Submodule.Quotient.mk (sub (localRightTranslationRep v) V₁ h1 g (opL ho a))
  congr 1
  exact Subtype.ext (ho.comm g a a.2)
theorem dop_irreducible_of_irrS (hI : IsIrreducibleAdelicSubquotient V₀ V₁) (hsm : ∀ φ ∈ V₁, RankinSelbergTheory.Sm φ) (h0 : Inv (localRightTranslationRep (n := n) v) V₀)
    (h1 : Inv (localRightTranslationRep v) V₁) : ∀ U, Inv (qR h0 h1) U → (∀ D ∈ SubquotientOperatorSet V₀ V₁ v, ∀ x ∈ U, D x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U hU hDU
  obtain ⟨hW, hV, hlt, hmin⟩ := hI
  have hS : IsAdelicLieCompactSubmodule ((U.comap (V₀.comap V₁.subtype).mkQ).map V₁.subtype) := stable_of_operators_and_local_translates (v := v) hW hV hlt.le hsm
    (fun o ho φ hφ => by
      obtain ⟨a, ha, rfl⟩ := hφ
      exact ⟨opL ho a, hDU _ ⟨o, ho, rfl⟩ _ ha, rfl⟩)
    (fun g φ hφ => by
      obtain ⟨a, ha, rfl⟩ := hφ
      exact ⟨sub (localRightTranslationRep v) V₁ h1 g a, hU g _ ha, rfl⟩)
  have h1' : V₀ ≤ (U.comap (V₀.comap V₁.subtype).mkQ).map V₁.subtype := fun a ha =>
    ⟨⟨a, hlt.le ha⟩, by
      show (V₀.comap V₁.subtype).mkQ ⟨a, hlt.le ha⟩ ∈ U
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 (show (⟨a, hlt.le ha⟩ : V₁) ∈ V₀.comap V₁.subtype from ha)]
      exact zero_mem _, rfl⟩
  have h2' : (U.comap (V₀.comap V₁.subtype).mkQ).map V₁.subtype ≤ V₁ := by
    rintro _ ⟨a, _, rfl⟩; exact a.2
  rcases hmin _ hS h1' h2' with e | e
  · left
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have : (a : Fa K n) ∈ (U.comap (V₀.comap V₁.subtype).mkQ).map V₁.subtype := ⟨a, hx, rfl⟩
    rw [e] at this
    exact (Submodule.mem_bot ℂ).2 ((Submodule.Quotient.mk_eq_zero _).2 this)
  · right
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have : (a : Fa K n) ∈ (U.comap (V₀.comap V₁.subtype).mkQ).map V₁.subtype := by rw [e]; exact a.2
    obtain ⟨b, hb, hba⟩ := this
    rw [show b = a from Subtype.ext hba] at hb
    exact hb
end InducedModule.IsotypicModuleQuotient
end
end
