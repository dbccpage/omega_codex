import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.ParabolicSubgroups
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.CentralCharacter
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB
section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {A : Submodule ℂ V} {T : V →ₗ[ℂ] W}
theorem EqOn.adm_of_inj (e : EqOn π τ ⊤ T) (hi : Function.Injective T) (h : Admis τ) : Admis π :=
  ⟨smooth_iff.2 fun x => (smooth_iff.1 h.1 (T x)).mono fun g hg => hi (by rw [e g x trivial, hg]),
   fun J hJ => let ⟨B, a, b⟩ := h.2 J hJ
    ⟨B.comap T, FiniteDimensional.of_injective (T.restrict (p := B.comap T) (q := B) fun _ h => h)
      fun x y h => Subtype.ext (hi (congrArg Subtype.val h)),
      fun ξ hξ => b _ fun j hj => by rw [← e j ξ trivial, hξ j hj]⟩⟩
theorem ind_smooth {L : Subgroup G} (U : Subgroup G) (σ : Representation ℂ L W) : Smooth (parabolicInducedRepresentation₂ U σ) :=
  smooth_iff.2 fun f => (show ∀ᶠ g in 𝓝 (1 : G), rt g f.1 = f.1 from f.2.1.mem_nhds (by ext; simp)).mono
    fun _ h => Subtype.ext h
def frob (hs : Smooth π) {L U : Subgroup G} {σ : Representation ℂ L W} {q : V →ₗ[ℂ] W} (h : IsParabolicModuleMap π U σ q) :
    V →ₗ[ℂ] ind U σ where
  toFun x := ⟨fun g => q (π g x), smooth_of_eventually_rightTranslate_eq ((smooth_iff.1 hs x).mono fun j e => by
    ext g; simp [pi_mul, e]), fun l u hu g => by simp only [pi_mul, h.1, h.2 u hu]⟩
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp
theorem frob_eq (hs : Smooth π) {L U : Subgroup G} {σ : Representation ℂ L W} {q : V →ₗ[ℂ] W}
    (h : IsParabolicModuleMap π U σ q) : EqOn π (parabolicInducedRepresentation₂ U σ) ⊤ (frob hs h) := fun g x _ =>
  Subtype.ext (funext fun a => (congrArg q (pi_mul a g x)).symm)
theorem frob_ne (hs : Smooth π) {L U : Subgroup G} {σ : Representation ℂ L W} {q : V →ₗ[ℂ] W}
    (h : IsParabolicModuleMap π U σ q) (h0 : q ≠ 0) : frob hs h ≠ 0 := fun e => h0 (LinearMap.ext fun x => by
  simpa [frob] using congrFun (congrArg Subtype.val (LinearMap.congr_fun e x)) 1)
def ev1 {L : Subgroup G} (U : Subgroup G) (σ : Representation ℂ L W) : ind U σ →ₗ[ℂ] W :=
  LinearMap.proj 1 ∘ₗ (ind U σ).subtype
theorem evalOne_isParabolicModuleMap {L : Subgroup G} (U : Subgroup G) (σ : Representation ℂ L W) : IsParabolicModuleMap (parabolicInducedRepresentation₂ U σ) U σ (ev1 U σ) :=
  ⟨fun l f => (congrArg f.1 (by simp)).trans (f.2.2 l 1 (one_mem _) 1),
   fun u hu f => (congrArg f.1 (by simp)).trans ((f.2.2 1 u hu 1).trans (by simp; rfl))⟩
end
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν : ι → ℤ} {m : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {A : Submodule ℂ V} {T : V →ₗ[ℂ] W}
namespace JD
@[simp] theorem jac_mk (l : D.L μ) (x : V) :
    D.jac π μ l (Submodule.Quotient.mk x) = Submodule.Quotient.mk (π l x) := rfl
theorem jac_smooth (hs : Smooth π) : Smooth (D.jac π μ) := smooth_unnormalizedJacquetModule hs _
theorem jac_pmap : IsParabolicModuleMap π (D.U μ) (D.jac π μ) (cv π (D.U μ)).mkQ :=
  ⟨fun _ _ => rfl, fun u hu x => (Submodule.Quotient.eq _).2 (action_sub_mem_coinvariantsKer hu x)⟩
theorem exists_mem_fixedVectors_congruence (hs : Smooth π) (x : V) : ∃ m, 0 < m ∧ x ∈ fx π (D.J m) := D.exists_J (smooth_iff.1 hs x)
theorem fixedVectors_congruence_mono {m m'} (h : m ≤ m') : fx π (D.J m) ≤ fx π (D.J m') := fun x hx j hj => hx j (D.J_anti h hj)
theorem compact_apply_mem_fixed {k} (hk : k ∈ D.K) {x} (h : x ∈ fx π (D.J m)) : π k x ∈ fx π (D.J m) := fun j hj => by
  have := h _ (D.J_conj (inv_mem hk) hj)
  rw [inv_inv, pi_mul, pi_mul] at this
  rw [← pi_inv' (π := π) k (π j _), this]
theorem adm_iff : Admis π ↔ Smooth π ∧ ∀ m, 0 < m → FiniteDimensional ℂ (fx π (D.J m)) :=
  ⟨fun h => ⟨h.1, fun m _ => fd_adm h (D.J_open m)⟩, fun h => ⟨h.1, fun J hJ =>
    let ⟨m, a, b⟩ := D.exists_J (hJ.mem_nhds J.one_mem); ⟨_, h.2 m a, fun ξ e j hj => e j (b j hj)⟩⟩⟩
include D in
theorem admissible_of_subquotient (h : Admis π) (s : SubQ π τ) : Admis τ := by
  obtain ⟨A, T, hA, hT, e⟩ := s
  refine D.adm_iff.2 ⟨e.smooth hT h.1, fun m hm => ?_⟩
  have := fd_adm h (D.J_open m)
  refine Submodule.finiteDimensional_of_le (S₂ := (fx π (D.J m)).map T) fun y hy => ?_
  obtain ⟨x, -, a, b⟩ := e.fx h.1 (D.J_cpt m) hA (e.smooth hT h.1) hy (by simp [hT])
  exact ⟨x, a, b⟩
theorem pmap_gen (h : μ ∈ D.Λ) {σ : Representation ℂ (D.L μ) W} {q} (hq : IsParabolicModuleMap π (D.U μ) σ q) {S : Set V}
    (hS : ∀ k ∈ D.K, ∀ x ∈ S, π k x ∈ S) {x} (hx : x ∈ gen π S) : q x ∈ gen σ (q '' S) := by
  refine gen_le' (A := (gen σ (q '' S)).comap q) (fun g x hx => ?_) hx
  obtain ⟨p, k, hp, hk, rfl⟩ := D.iwa μ h g
  obtain ⟨u, hu, l, hl, rfl, -⟩ := D.dec h hp
  rw [Submodule.mem_comap, pi_mul, pi_mul, hq.2 u hu, hq.1 ⟨l, hl⟩]
  exact mem_gen (Set.mem_image_of_mem q (hS k hk x hx)) _
theorem jac_gen (h : μ ∈ D.Λ) {S : Set V} (hS : ∀ k ∈ D.K, ∀ x ∈ S, π k x ∈ S) (hg : gen π S = ⊤) :
    gen (D.jac π μ) ((cv π (D.U μ)).mkQ '' S) = ⊤ := eq_top_iff.2 fun y _ => by
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
  exact D.pmap_gen h D.jac_pmap hS (by simp [hg])
theorem jac_fg (h : μ ∈ D.Λ) (hs : Smooth π) (hf : IsFinitelyGeneratedRep π) : IsFinitelyGeneratedRep (D.jac π μ) := by
  obtain ⟨S, hS⟩ := hf
  let S' := ⋃ x ∈ (S : Set V), (fun g => π g x) '' D.K
  have fin : S'.Finite := S.finite_toSet.biUnion fun x _ => orb_fin hs D.K_cpt x
  refine ⟨(fin.image (cv π (D.U μ)).mkQ).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  refine D.jac_gen h (fun k hk y hy => ?_) (top_le_iff.1 (hS ▸ gen_le (gen_inv _) fun x hx => mem_gen' ?_))
  · obtain ⟨x, hx, k', hk', rfl⟩ := Set.mem_iUnion₂.1 hy
    exact Set.mem_iUnion₂.2 ⟨x, hx, k * k', mul_mem hk hk', pi_mul _ _ _⟩
  · exact Set.mem_iUnion₂.2 ⟨x, hx, 1, one_mem _, by simp⟩
theorem trans (h : μ ∈ D.Λ) {lam : ι → ℤ} (h1 : ∀ a b, μ a < μ b → lam a < lam b)
    (h2 : ∀ a b, μ a = μ b → (lam a ≤ lam b ↔ ν a ≤ ν b)) (x : V) : x ∈ cv π (D.U lam) ↔
      Submodule.Quotient.mk x ∈ cv (D.jac π μ) ((D.levi μ h).U ν) := by
  have hU : D.U μ ≤ D.U lam := fun u hu => mem_unipotentRadicalGL.2 fun a b e =>
    mem_unipotentRadicalGL.1 hu a b (not_lt.1 fun e' => by have := h1 _ _ e'; omega)
  constructor
  · intro hx
    refine coinvariantsKer_le₂ (S := (cv (D.jac π μ) ((D.levi μ h).U ν)).comap (cv π (D.U μ)).mkQ) (fun w hw ξ => ?_) hx
    obtain ⟨u, hu, l, hl, e, e1, -⟩ := D.dec h (p := w) fun a b e => D.U_le _ hw a b (h1 a b e)
    rw [Submodule.mem_comap, map_sub, e, pi_mul, D.jac_pmap.2 u hu, D.jac_pmap.1 ⟨l, hl⟩]
    refine action_sub_mem_coinvariantsKer (π := D.jac π μ) (a := ⟨l, hl⟩) (show D.φ l ∈ unipotentRadicalGL ν _ from mem_unipotentRadicalGL.2 fun a b hab => ?_) _
    rw [e1, ← leviPartMatrix_one (μ := μ)]; simp only [leviPartMatrix, of_apply]; split_ifs with e'
    exacts [mem_unipotentRadicalGL.1 hw a b ((h2 a b e').2 hab), rfl]
  · intro hx
    have : cv (D.jac π μ) ((D.levi μ h).U ν) ≤ (cv π (D.U lam)).map (cv π (D.U μ)).mkQ := coinvariantsKer_le₂ fun l hl y => by
      obtain ⟨ξ, rfl⟩ := Submodule.mkQ_surjective _ y
      refine ⟨_, action_sub_mem_coinvariantsKer (a := l.1) (mem_unipotentRadicalGL.2 fun a b hab => ?_) ξ, rfl⟩
      by_cases e : μ a = μ b
      · exact mem_unipotentRadicalGL.1 hl a b ((h2 a b e).1 hab)
      · rw [mem_weightLeviGL.1 l.2 a b e, one_apply_ne fun e' => e (by rw [e'])]
    obtain ⟨y, hy, e⟩ := this hx
    have := add_mem (cv_mono hU ((Submodule.Quotient.eq _).1 e.symm)) hy
    simpa using this
theorem exists_cusp_jac [Nontrivial V] : ∃ μ, ∃ h : μ ∈ D.Λ, cv π (D.U μ) ≠ ⊤ ∧ (D.levi μ h).Cusp (D.jac π μ) := by
  have ne : ∃ n, ∃ μ, ∃ h : μ ∈ D.Λ, cv π (D.U μ) ≠ ⊤ ∧ (D.levi μ h).rk = n :=
    ⟨_, 0, zero_mem _, by
      rw [D.U_zero, le_bot_iff.1 (coinvariantsKer_le₂ (S := ⊥) fun a ha ξ => by simp_all)]; exact bot_ne_top, rfl⟩
  classical
  obtain ⟨μ, h, h0, e⟩ := Nat.find_spec ne
  refine ⟨μ, h, h0, fun ν hν c => by_contra fun hc => ?_⟩
  obtain ⟨N, hN⟩ := exists_big ν
  have hl : N • μ + ν ∈ D.Λ := add_mem (nsmul_mem h N) hν
  have h2 : ∀ a b, μ a = μ b → ((N • μ + ν) a ≤ (N • μ + ν) b ↔ ν a ≤ ν b) := fun a b e => by simp [e]
  refine Nat.find_min ne (m := (D.levi _ hl).rk) (e ▸ ((D.levi μ h).rk_levi hν c).trans_le' ?_) ⟨_, hl, fun h' => hc ?_, rfl⟩
  · refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter] at hx ⊢
    have e : μ x.1 = μ x.2 := by
      rcases lt_trichotomy (μ x.1) (μ x.2) with e | e | e
      exacts [absurd hx.2.2 (hN μ _ _ e).ne, e, absurd hx.2.2 (hN μ _ _ e).ne']
    exact ⟨hx.1, ⟨hx.2.1, e⟩, le_antisymm ((h2 _ _ e).1 hx.2.2.le) ((h2 _ _ e.symm).1 hx.2.2.ge)⟩
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact (D.trans h (hN μ) h2 x).1 (h' ▸ Submodule.mem_top)
variable {D} in
theorem Cusp.cuspidal_of_subquotient (h : D.Cusp π) (hs : Smooth π) (s : SubQ π τ) : D.Cusp τ := fun μ hμ c => eq_top_iff.2 fun y _ => by
  obtain ⟨A, T, hA, hT, e⟩ := s
  obtain ⟨x, hx, rfl⟩ : y ∈ A.map T := by simp [hT]
  exact (e.sub hA).cv _ ((D.exh hμ).inter hs hA (x := ⟨x, hx⟩) (by simp [h μ hμ c]))
theorem cusp_cpt (hs : Smooth π) (h : D.Cusp π) : D.Cpt π := fun m x => by
  have H : ∀ y : V, ∀ᶠ k : ℕ in atTop, ∀ ν ∈ D.Λ, ¬ D.Cen ν → ∀ μ ∈ D.Λ, D.Gap ν μ k →
      π (D.t μ) y ∈ cv π (D.J (m + 1)) := fun y => by
    have : ∀ T : ι × ι → Prop, ∀ᶠ k : ℕ in atTop, ∀ ν ∈ D.Λ, ¬ D.Cen ν → (fun x => ν x.2 < ν x.1) = T →
        ∀ μ ∈ D.Λ, D.Gap ν μ k → π (D.t μ) y ∈ cv π (D.J (m + 1)) := fun T => by
      by_cases e : ∃ ν ∈ D.Λ, ¬ D.Cen ν ∧ (fun x => ν x.2 < ν x.1) = T
      · obtain ⟨ν, hν, c, rfl⟩ := e
        obtain ⟨J, a, b, d⟩ := (D.exh hν).cv (π := π) (x := y) (by simp [h ν hν c])
        obtain ⟨k, hk⟩ := D.shrink b a m.succ_pos
        filter_upwards [eventually_ge_atTop k] with k' hk' ν' _ _ e μ hμ g
        refine action_mem_coinvariantsKer_of_conj (hk μ hμ fun a b r e' => le_trans (by exact_mod_cast hk') (g a b r ?_)) d
        exact (congrFun e (a, b)).mpr e'
      · exact Eventually.of_forall fun k ν hν c e' => absurd ⟨ν, hν, c, e'⟩ e
    exact (eventually_all.2 this).mono fun k hk ν hν c => hk _ ν hν c rfl
  obtain ⟨N, hN⟩ := ((eventually_all_finite (orb_fin hs D.K_cpt x)).2 fun y _ => H y).exists
  obtain ⟨S, hS, hc⟩ := D.cone N
  refine ⟨D.K * (D.t '' S) * D.K, (D.K_cpt.mul (S.finite_toSet.image _).isCompact).mul D.K_cpt, fun g hg => ?_⟩
  obtain ⟨k, hk, μ, hμ, k', hk', rfl⟩ := D.cartan g
  rcases hc μ hμ with ⟨s, hs, c⟩ | ⟨ν, hν, c, g⟩
  · have h1 := sub_mem hμ (hS s hs)
    refine ⟨μ - s, h1, c, _, ⟨k, hk, _, ⟨s, hs, rfl⟩, rfl⟩, k', hk', ?_⟩
    have : D.t μ = D.t s * D.t (μ - s) := by rw [← D.t_add (hS s hs) h1]; simp
    rw [this, eq_mul_inv_iff_mul_eq]; simp only [mul_assoc, D.t_cen h1 c]
  · refine absurd ?_ hg
    rw [pi_mul, pi_mul]
    exact action_mem_coinvariantsKer_of_conj (fun a ha => D.J_conj hk ha) (cv_mono (D.J_anti m.le_succ) (hN _ ⟨k', hk', rfl⟩ ν hν c μ hμ g))
theorem cpt_adm (hs : Smooth π) (hf : IsFinitelyGeneratedRep π) (h : D.Cpt π)
    (hc : ∀ μ ∈ D.Λ, D.Cen μ → ∃ c : ℂ, π (D.t μ) = c • 1) : Admis π := D.adm_iff.2 ⟨hs, fun m _ => by
  obtain ⟨S, hS⟩ := hf
  choose C hC using h m
  let X := ⋃ x ∈ (S : Set V), (fun g => π g x) '' C x
  have fin : X.Finite := S.finite_toSet.biUnion fun x _ => orb_fin hs (hC x).1 x
  have := FiniteDimensional.span_of_finite ℂ fin
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ X).map (ej hs (D.J_cpt m))) fun y hy => ?_
  rw [← ej_eq_self_of_mem_fx hs (D.J_cpt m) hy]
  refine gen_le' (π := π) (S := S) (A := Submodule.comap (ej hs (D.J_cpt m))
    ((Submodule.span ℂ X).map (ej hs (D.J_cpt m)))) (fun g x hx => ?_) (show y ∈ _ by simp [hS])
  rw [Submodule.mem_comap]
  by_cases e : π g x ∈ cv π (D.J m)
  · rw [ej_eq_zero_of_mem_cv _ _ e]; exact zero_mem _
  · obtain ⟨μ, hμ, c, hg⟩ := (hC x).2 g e
    obtain ⟨c, e'⟩ := hc μ hμ c
    refine ⟨_, ?_, rfl⟩
    have : π g x = c • π (g * (D.t μ)⁻¹) x := by
      rw [← inv_mul_cancel_right g (D.t μ), pi_mul, e']; simp
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_iUnion₂.2 ⟨x, hx, _, hg, rfl⟩))⟩
include D in
theorem schur (hs : Smooth π) (hi : Irred π) (T : Module.End ℂ V) (hT : ∀ h, T * π h = π h * T) :
    ∃ c : ℂ, T = c • 1 := have := D.sc; WhittakerFunctionals.schur_gen π hs hi T hT
theorem cen_scalar (hs : Smooth π) (hi : Irred π) (μ) (h : μ ∈ D.Λ) (c : D.Cen μ) : ∃ c : ℂ, π (D.t μ) = c • 1 :=
  D.schur hs hi _ fun g => by rw [← map_mul, ← map_mul, D.t_cen h c]
theorem cusp_adm (hs : Smooth π) (hi : Irred π) (h : D.Cusp π) : Admis π :=
  D.cpt_adm hs (irr_fg hi) (D.cusp_cpt hs h) (D.cen_scalar hs hi)
theorem ind_adm (h : μ ∈ D.Λ) {σ : Representation ℂ (D.L μ) W} (ha : Admis σ) : Admis (parabolicInducedRepresentation₂ (D.U μ) σ) :=
  D.adm_iff.2 ⟨ind_smooth _ _, fun m _ => by
    obtain ⟨S, hS, hc⟩ := cover_cosets (D.J_open m) D.K_cpt
    have := fd_adm ha ((D.levi μ h).J_open m)
    let E : fx (parabolicInducedRepresentation₂ (D.U μ) σ) (D.J m) →ₗ[ℂ] (S → fx σ ((D.levi μ h).J m)) := LinearMap.pi fun k =>
      LinearMap.codRestrict _ (LinearMap.proj k.1 ∘ₗ (ind (D.U μ) σ).subtype ∘ₗ Submodule.subtype _) fun f l hl => by
        have h1 := f.1.2.2 l 1 (one_mem _) k.1
        have h2 := congrFun (congrArg Subtype.val (f.2 _ (D.J_conj (inv_mem (hS _ k.2)) hl))) k.1
        exact h1.symm.trans (Eq.trans (congrArg f.1.1 (by simp [levi, mul_assoc])) h2)
    refine FiniteDimensional.of_injective E ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
    refine Subtype.ext (Subtype.ext (funext fun g => ?_))
    obtain ⟨p, k, hp, hk, rfl⟩ := D.iwa μ h g
    obtain ⟨l, hl, -, -, hu⟩ := D.exists_lev h hp
    obtain ⟨s, hs, hj⟩ := hc k hk
    have h1 := f.1.2.2 ⟨l, hl⟩ _ (D.conj_mem_unipotentRadical₂ μ _ (inv_mem (D.L_le μ hl)) _ hu) k
    have h2 := congrFun (congrArg Subtype.val (f.2 _ hj)) s
    have h3 : f.1.1 s = 0 := congrArg Subtype.val (congrFun hf ⟨s, hs⟩)
    have h4 : f.1.1 k = 0 := Eq.trans (congrArg f.1.1 (by simp)) (h2.trans h3)
    rw [h4, map_zero] at h1
    exact Eq.trans (congrArg f.1.1 (by simp [mul_assoc])) h1⟩
theorem exists_supp (hs : Smooth π) (hi : Irred π) : ∃ μ, ∃ h : μ ∈ D.Λ, ∃ (B : Submodule ℂ (V ⧸ cv π (D.U μ)))
    (hB : Inv (D.jac π μ) B), Smooth (quo _ B hB) ∧ Irred (quo _ B hB) ∧ (D.levi μ h).Cusp (quo _ B hB) ∧
    IsParabolicModuleMap π (D.U μ) (quo _ B hB) (B.mkQ ∘ₗ (cv π (D.U μ)).mkQ) := by
  have := hi.1
  obtain ⟨μ, h, h0, hc⟩ := D.exists_cusp_jac (π := π)
  have := Submodule.Quotient.nontrivial_iff.2 h0
  obtain ⟨B, hB, hi'⟩ := exists_max (D.jac_fg h hs (irr_fg hi))
  exact ⟨μ, h, B, hB, smooth_quo (D.jac_smooth hs) hB, hi',
    hc.cuspidal_of_subquotient (D.jac_smooth hs) ⟨⊤, _, inv_top, by simp, eqOn_mkQ hB⟩, fun _ _ => rfl,
    fun u hu x => congrArg B.mkQ (D.jac_pmap.2 u hu x)⟩
include D in
theorem irr_adm (hs : Smooth π) (hi : Irred π) : Admis π := by
  obtain ⟨μ, h, B, hB, a, b, c, d⟩ := D.exists_supp hs hi
  refine (frob_eq hs d).adm_of_inj ((frob_eq hs d).inj hi (frob_ne hs d fun e => ?_))
    (D.ind_adm h ((D.levi μ h).cusp_adm a b c))
  have := b.1
  obtain ⟨y, hy⟩ := exists_ne (0 : _ ⧸ B)
  obtain ⟨x, rfl⟩ := (B.mkQ_surjective.comp (Submodule.mkQ_surjective _)) y
  exact hy (LinearMap.congr_fun e x)
end JD
end LocalHarmonicAnalysis.Jac
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Jac.JD
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB Classical
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v ι G) {μ ν : ι → ℤ} {m : ℕ}
def Sat (p : ι → Prop) : Prop := ∀ a b, D.r a b → (p a ↔ p b)
def bm (p : ι → Prop) (g : G) : Matrix {a // p a} {a // p a} (Fv F v) := (D.φ g).val.submatrix Subtype.val Subtype.val
variable {p : ι → Prop} [DecidablePred p]
theorem saturatedBlock_mul (h : D.Sat p) (g g' : G) : D.bm p (g * g') = D.bm p g * D.bm p g' := Matrix.ext fun a b => by
  simp only [bm, submatrix_apply, map_mul, Units.val_mul, mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype p, Finset.sum_eq_zero
    (s := (Finset.univ : Finset {b // ¬ p b})) fun c _ => by
      rw [D.blk g a c fun r => c.2 ((h _ _ r).1 a.2), zero_mul], add_zero]
theorem saturatedBlock_one : D.bm p 1 = 1 := by simp [bm, submatrix_one _ Subtype.val_injective]
def bn (p : ι → Prop) [DecidablePred p] (g : G) : ℝ := ‖(D.bm p g).det‖
theorem blockNorm_mul (h : D.Sat p) (g g' : G) : D.bn p (g * g') = D.bn p g * D.bn p g' := by
  simp [bn, D.saturatedBlock_mul h]
theorem blockNorm_one : D.bn p 1 = 1 := by simp [bn, saturatedBlock_one]
theorem bn_eq_one_of_mem_K (h : D.Sat p) {k} (hk : k ∈ D.K) : D.bn p k = 1 := by
  have H : ∀ k ∈ D.K, D.bn p k ≤ 1 := fun k hk => IsIntegralMatrix₃.det fun a b => (mem_integralGLSubgroup.1 hk).1 _ _
  have h1 := D.blockNorm_mul h k k⁻¹
  rw [mul_inv_cancel, blockNorm_one] at h1
  have h2 := H k hk; have h3 := H _ (inv_mem hk)
  have h4 : 0 ≤ D.bn p k := norm_nonneg _
  nlinarith
theorem bn_torus_eq_zpow (h : μ ∈ D.Λ) : D.bn p (D.t μ) = qv v ^ (-∑ a : {a // p a}, μ a) := by
  rw [bn, bm, D.φ_t h, uniformizerTorus_val, submatrix_diagonal _ _ Subtype.val_injective, det_diagonal, norm_prod,
    ← Finset.sum_neg_distrib]
  simp only [Function.comp, norm_unif_zpow]
  induction (Finset.univ : Finset {a // p a}) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (residueCard_ne_zero₄ v)]
theorem sat_r (a) : D.Sat (D.r a) := fun _ _ r => ⟨fun h => D.r.trans h r, fun h => D.r.trans h (D.r.symm r)⟩
theorem bn_cartan_eq_zpow (h : D.Sat p) {k k'} (hk : k ∈ D.K) (hk' : k' ∈ D.K) (hμ : μ ∈ D.Λ) :
    D.bn p (k * D.t μ * k') = qv v ^ (-∑ a : {a // p a}, μ a) := by
  rw [D.blockNorm_mul h, D.blockNorm_mul h, D.bn_eq_one_of_mem_K h hk, D.bn_eq_one_of_mem_K h hk', D.bn_torus_eq_zpow hμ, one_mul, mul_one]
theorem exists_ord (a g) : ∃ k : ℤ, D.bn (D.r a) g = qv v ^ (-k) :=
  let ⟨_, a1, _, a2, _, a3, e⟩ := D.cartan g; ⟨_, e ▸ D.bn_cartan_eq_zpow (D.sat_r a) a1 a3 a2⟩
theorem q_inj {a b : ℤ} (h : qv v ^ (-a) = qv v ^ (-b)) : a = b :=
  neg_injective (zpow_right_injective₀ (residueCard_pos₃ v) (one_lt_residueCard₇ v).ne' h)
def NN (ι : Type) [Fintype ι] : ℕ := (Fintype.card ι).factorial
theorem NN_pos : 0 < NN ι := Nat.factorial_pos _
def co (a : ι) : ℕ := NN ι / Fintype.card {b // D.r a b}
theorem co_mul (a : ι) : D.co a * Fintype.card {b // D.r a b} = NN ι := Nat.div_mul_cancel
  (Nat.dvd_factorial (Fintype.card_pos_iff.2 ⟨⟨a, D.r.refl a⟩⟩) (Fintype.card_subtype_le _))
theorem co_ne (a : ι) : D.co a ≠ 0 := fun h => (NN_pos (ι := ι)).ne' (by rw [← D.co_mul a, h, zero_mul])
def avg (μ : ι → ℤ) (a : ι) : ℤ := D.co a * ∑ b : {b // D.r a b}, μ b
def hc (g : G) (a : ι) : ℤ := D.co a * (D.exists_ord a g).choose
theorem hc_eq {g a} {k : ℤ} (h : D.bn (D.r a) g = qv v ^ (-k)) : D.hc g a = D.co a * k := by
  rw [hc, q_inj ((D.exists_ord a g).choose_spec.symm.trans h)]
theorem hc_mul (g g' : G) : D.hc (g * g') = D.hc g + D.hc g' := funext fun a => by
  obtain ⟨k, e⟩ := D.exists_ord a g; obtain ⟨k', e'⟩ := D.exists_ord a g'
  rw [Pi.add_apply, D.hc_eq e, D.hc_eq e', D.hc_eq (k := k + k') (by
    rw [D.blockNorm_mul (D.sat_r a), e, e', neg_add, zpow_add₀ (residueCard_ne_zero₄ v)]), mul_add]
theorem hc_cartan {k k'} (hk : k ∈ D.K) (hk' : k' ∈ D.K) (hμ : μ ∈ D.Λ) : D.hc (k * D.t μ * k') = D.avg μ :=
  funext fun a => D.hc_eq (D.bn_cartan_eq_zpow (D.sat_r a) hk hk' hμ)
theorem hc_t (hμ : μ ∈ D.Λ) : D.hc (D.t μ) = D.avg μ := by simpa using D.hc_cartan (one_mem _) (one_mem _) hμ
theorem avg_zero : D.avg 0 = 0 := funext fun a => by simp [avg]
theorem hc_K {k} (hk : k ∈ D.K) : D.hc k = 0 := by
  simpa [t_zero, avg_zero] using D.hc_cartan hk (one_mem _) (zero_mem _)
theorem hc_inv (g : G) : D.hc g⁻¹ = -D.hc g :=
  eq_neg_of_add_eq_zero_left (by rw [← hc_mul, inv_mul_cancel, D.hc_K (one_mem _)])
theorem avg_cen (μ) : D.Cen (D.avg μ) := fun a b r => by
  have : D.r a = D.r b := funext fun c => propext ⟨D.r.trans (D.r.symm r), D.r.trans r⟩
  simp only [avg, co]; congr!
theorem avg_mem (hμ : μ ∈ D.Λ) : D.avg μ ∈ D.Λ := by
  rcases D.sym with e | ⟨s, h1, h2⟩
  · simp [e]
  · refine (h1 _).2 fun a => ?_
    let e : {b // D.r a b} ≃ {b // D.r (s a) b} := s.subtypeEquiv fun b => (h2 a b).symm
    rw [avg, avg, co, co, ← Fintype.card_congr e, ← e.sum_comp, ← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun b _ => (h1 μ).1 hμ b.1)
theorem avg_of_cen (c : D.Cen μ) : D.avg μ = NN ι • μ := funext fun a => by
  rw [avg, Finset.sum_congr rfl fun (b : {b // D.r a b}) _ => (c a b b.2).symm, ← D.co_mul a]
  simp [mul_assoc]
theorem avg_add (μ ν) : D.avg (μ + ν) = D.avg μ + D.avg ν := funext fun a => by
  simp [avg, Finset.sum_add_distrib, mul_add]
theorem hc_mem (g : G) : D.hc g ∈ D.Λ ∧ D.Cen (D.hc g) :=
  let ⟨_, a1, _, a2, _, a3, e⟩ := D.cartan g; e ▸ D.hc_cartan a1 a3 a2 ▸ ⟨D.avg_mem a2, D.avg_cen _⟩
def G0 : Subgroup G where
  carrier := {g | D.hc g = 0}
  one_mem' := D.hc_K (one_mem _)
  mul_mem' := fun {a b} ha hb => by simp_all [hc_mul]
  inv_mem' := fun {a} ha => by simp_all [hc_inv]
theorem mem_G0 {g} : g ∈ D.G0 ↔ D.hc g = 0 := Iff.rfl
theorem K_le_G0 : D.K ≤ D.G0 := fun _ => D.hc_K
theorem blockNorm_eq_one_of_mem (h : D.Sat p) {g} (hg : g ∈ D.G0) : D.bn p g = 1 := by
  obtain ⟨k, a1, μ, a2, k', a3, rfl⟩ := D.cartan g
  rw [mem_G0, D.hc_cartan a1 a3 a2] at hg
  have h0 : ∀ a, ∑ b : {b // D.r a b}, μ b = 0 := fun a => by
    simpa [avg, D.co_ne a] using congrFun hg a
  rw [D.bn_cartan_eq_zpow h a1 a3 a2, ← Finset.sum_subtype (Finset.univ.filter p) (by simp),
    ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk D.r) (t := Finset.univ) (by simp), Finset.sum_eq_zero, neg_zero,
    zpow_zero]
  rintro ⟨a⟩ -
  by_cases e : p a
  · rw [← h0 a]
    refine Finset.sum_subtype _ (fun b => ?_) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun x => D.r.symm (Quotient.exact x.2), fun x => ⟨(h _ _ x).1 e, Quotient.sound (D.r.symm x)⟩⟩
  · refine Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact absurd ((h _ _ (Quotient.exact hb.2)).1 hb.1) e
theorem fibre {C : Set G} (hC : IsCompact C) (x : ι → ℤ) : ∃ C', IsCompact C' ∧ ∀ g, D.hc g = x →
    (∃ μ ∈ D.Λ, D.Cen μ ∧ g * (D.t μ)⁻¹ ∈ C) → g ∈ C' := by
  obtain ⟨S, -, hS⟩ := cover_cosets D.K_open hC
  have fin : {μ : ι → ℤ | NN ι • μ ∈ (fun s => x - D.hc s) '' S}.Finite :=
    (S.finite_toSet.image _).preimage (fun a _ b _ e => smul_right_injective _ (NN_pos (ι := ι)).ne' e)
  refine ⟨C * (D.t '' _), hC.mul (fin.image D.t).isCompact, ?_⟩
  rintro g rfl ⟨μ, h, c, hg⟩
  obtain ⟨s, hs, e⟩ := hS _ hg
  refine ⟨_, hg, _, ⟨μ, ⟨s, hs, ?_⟩, rfl⟩, by simp⟩
  have := D.hc_K e
  rw [hc_mul, hc_mul, hc_inv, hc_inv, D.hc_t h, D.avg_of_cen c] at this
  linear_combination this
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
def HasUnitaryCentralScalars (π : Representation ℂ G V) : Prop := ∀ μ ∈ D.Λ, D.Cen μ → ∃ c : ℂ, ‖c‖ = 1 ∧ π (D.t μ) = c • 1
theorem exists_tw [Nontrivial V] (h : ∀ μ ∈ D.Λ, D.Cen μ → ∃ c : ℂ, π (D.t μ) = c • 1) :
    ∃ χ : G →* ℂˣ, (∀ g ∈ D.G0, χ g = 1) ∧ D.HasUnitaryCentralScalars (tw π χ) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  choose c hc using fun g => h _ (D.hc_mem g).1 (D.hc_mem g).2
  have c0 : ∀ g, c g ≠ 0 := fun g e => hx (pi_eq_zero.1 (by rw [hc g, e]; simp))
  have cm : ∀ g g', c (g * g') = c g * c g' := fun g g' => smul_left_injective ℂ hx (by
    have := hc (g * g')
    rw [hc_mul, D.t_add (D.hc_mem g).1 (D.hc_mem g').1, map_mul, hc, hc] at this
    simpa [smul_smul, mul_comm] using (LinearMap.congr_fun this x).symm)
  have c1 : ∀ g ∈ D.G0, c g = 1 := fun g hg => smul_left_injective ℂ hx (by
    have := hc g
    rw [D.mem_G0.1 hg, t_zero, map_one] at this
    simpa using (LinearMap.congr_fun this x).symm)
  let e : ℝ := -((NN ι : ℝ))⁻¹
  have n0 : ∀ g, ((‖c g‖ ^ e : ℝ) : ℂ) ≠ 0 := fun g => by
    exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.2 (c0 g)) e).ne'
  refine ⟨⟨⟨fun g => Units.mk0 _ (n0 g), Units.ext (by simp [c1 1 (one_mem _)])⟩, fun g g' => Units.ext (by
    simp [cm, Real.mul_rpow])⟩, fun g hg => Units.ext (by simp [c1 g hg]), fun μ hμ z => ?_⟩
  obtain ⟨d, hd⟩ := h μ hμ z
  have : c (D.t μ) = d ^ NN ι := smul_left_injective ℂ hx (by
    have := hc (D.t μ)
    rw [D.hc_t hμ, D.avg_of_cen z, D.t_nsmul hμ, map_pow, hd] at this
    simpa [smul_pow] using (LinearMap.congr_fun this x).symm)
  have d0 : 0 < ‖d‖ := norm_pos_iff.2 fun e => c0 _ (by rw [this, e, zero_pow (NN_pos (ι := ι)).ne'])
  refine ⟨(‖c (D.t μ)‖ ^ e : ℝ) * d, ?_, LinearMap.ext fun y => by simp [hd, smul_smul]⟩
  have hN : (NN ι : ℝ) ≠ 0 := by exact_mod_cast (NN_pos (ι := ι)).ne'
  rw [norm_mul, Complex.norm_real, this, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul d0.le, mul_neg,
    mul_inv_cancel₀ hN, Real.rpow_neg_one, norm_inv, norm_norm, inv_mul_cancel₀ d0.ne']
end LocalHarmonicAnalysis.Jac.JD
end
end
