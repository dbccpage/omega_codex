import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SupercuspidalFiniteness
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinBlocks.CommutingNilpotents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
open NumberField Matrix Module
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinSoluble.X.A12.SupercuspidalFiniteness
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac

section indep
variable {G : Type} [Group G]

theorem iso_of_rel {V W N : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup N]
    [Module ℂ N] {π : Representation ℂ G V} {τ : Representation ℂ G W} (hπ : SymplecticTransfer.Irred π) (hτ : SymplecticTransfer.Irred τ)
    (p : N →ₗ[ℂ] V) (q : N →ₗ[ℂ] W) (st : ∀ g a, ∃ b, p b = π g (p a) ∧ q b = τ g (q a))
    (hk : ∀ a, p a = 0 → q a = 0) (a₀ : N) (h₀ : q a₀ ≠ 0) : ∃ e : V ≃ₗ[ℂ] W, ∀ g a, τ g (e a) = e (π g a) := by
  have hp : LinearMap.range p = ⊤ := by
    refine (hπ.2 _ ?_).resolve_left fun h => h₀ (hk _ (by rw [LinearMap.range_eq_bot.1 h]; rfl))
    rintro g _ ⟨a, rfl⟩
    exact (st g a).imp fun _ h => h.1
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective hp
  have hs' : ∀ y, p (s y) = y := LinearMap.congr_fun hs
  obtain ⟨T, hT⟩ : ∃ T : V →ₗ[ℂ] W, ∀ a, T (p a) = q a :=
    ⟨q ∘ₗ s, fun a => by simpa [sub_eq_zero] using hk (s (p a) - a) (by simp [hs'])⟩
  have eq : ∀ g y, τ g (T y) = T (π g y) := fun g y => by
    obtain ⟨b, h1, h2⟩ := st g (s y)
    rw [← hs' y, ← h1, hT, hT, h2]
  have T0 : T ≠ 0 := fun h => h₀ (by rw [← hT, h]; rfl)
  refine ⟨LinearEquiv.ofBijective T ⟨LinearMap.ker_eq_bot.1 ?_, LinearMap.range_eq_top.1 ?_⟩, eq⟩
  · refine (hπ.2 _ fun g y hy => ?_).resolve_right fun h => T0 (LinearMap.ker_eq_top.1 h)
    rw [LinearMap.mem_ker] at hy ⊢
    rw [← eq, hy, map_zero]
  · refine (hτ.2 _ ?_).resolve_left fun h => T0 (LinearMap.range_eq_bot.1 h)
    rintro g _ ⟨y, rfl⟩
    exact ⟨_, (eq g y).symm⟩

theorem indep {ι : Type} {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ G (V i)) (hi : ∀ i, SymplecticTransfer.Irred (π i))
    (hne : ∀ i j (e : V i ≃ₗ[ℂ] V j), (∀ g a, π j g (e a) = e (π i g a)) → i = j)
    (l : ∀ i, V i →ₗ[ℂ] ℂ) (hl : ∀ i, l i ≠ 0) (s : Finset ι) (y : ∀ i, V i)
    (h : ∀ g, ∑ i ∈ s, l i (π i g (y i)) = 0) : ∀ i ∈ s, y i = 0 := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simp
  | insert j s hj ih =>
    let N : Submodule ℂ (∀ i, V i) := ⨅ g, LinearMap.ker (∑ i ∈ insert j s, l i ∘ₗ π i g ∘ₗ LinearMap.proj i)
    have mem : ∀ z, z ∈ N ↔ ∀ g, ∑ i ∈ insert j s, l i (π i g (z i)) = 0 := fun z => by simp [N]
    have h1 : ∀ i ∈ s, y i = 0 := fun i his => by_contra fun h0 => by
      obtain ⟨e, he⟩ := iso_of_rel (hi j) (hi i) (LinearMap.proj j ∘ₗ N.subtype) (LinearMap.proj i ∘ₗ N.subtype)
        (fun g a => ⟨⟨fun i => π i g (a.1 i), (mem _).2 fun k => by simpa using (mem _).1 a.2 (k * g)⟩, rfl, rfl⟩)
        (fun a (ha : a.1 j = 0) => ih a.1 (fun g => by simpa [Finset.sum_insert hj, ha] using (mem _).1 a.2 g) i his)
        ⟨y, (mem _).2 h⟩ h0
      exact hj (hne _ _ e he ▸ his)
    refine (Finset.forall_mem_insert _ _ _).2 ⟨?_, h1⟩
    have h2 : y j ∈ ⨅ g, LinearMap.ker (l j ∘ₗ π j g) := (Submodule.mem_iInf _).2 fun g => by
      have := h g
      rwa [Finset.sum_insert hj, Finset.sum_eq_zero fun i hi => by simp [h1 i hi], add_zero] at this
    rcases (hi j).2 (⨅ g, LinearMap.ker (l j ∘ₗ π j g)) (fun g z hz => (Submodule.mem_iInf _).2 fun k => by
      simpa using (Submodule.mem_iInf _).1 hz (k * g)) with e | e
    · rwa [e] at h2
    · exact absurd (LinearMap.ext fun z => by
        simpa using (Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := z))) 1) (hl j)
end indep

section unif
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (D : JD v (Fin n) G) {m : ℕ}

theorem supp (hT : D.Λ = ⊤) (hm : 0 < m) : ∃ C : Set G, IsCompact C ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V), SymplecticTransfer.Smooth π → SymplecticTransfer.Irred π → D.Cusp π → ∀ x ∈ fx π (D.J m), ∀ g,
      π g x ∉ cv π (D.J m) → ∃ μ, D.Cen μ ∧ g * (D.t μ)⁻¹ ∈ C := by
  obtain ⟨N, hN⟩ := D.dim_bd hT hm
  obtain ⟨S, hS, hc⟩ := D.cone (N + 1)
  refine ⟨_, (D.K_cpt.mul (S.finite_toSet.image D.t).isCompact).mul D.K_cpt, fun V _ _ π hs hi cu x hx g h => ?_⟩
  have all : ∀ μ, μ ∈ D.Λ := fun μ => by simp [hT]
  obtain ⟨k, hk, μ, hμ, k', hk', rfl⟩ := D.cartan g
  rcases hc μ hμ with ⟨s, hs, c⟩ | ⟨ν, -, c, gp⟩
  · refine ⟨μ - s, c, _, ⟨k, hk, _, ⟨s, hs, rfl⟩, rfl⟩, k', hk', ?_⟩
    have : D.t μ = D.t s * D.t (μ - s) := by rw [← D.t_add (all _) (all _)]; simp
    rw [this, eq_mul_inv_iff_mul_eq]; simp only [mul_assoc, D.t_cen (all _) c]
  refine absurd ?_ h
  have := fd_adm (D.irr_adm hs hi) (D.J_open m)
  obtain ⟨a₀, b₀, r₀, e₀⟩ : ∃ a b, D.r a b ∧ ν b < ν a := by
    by_contra! h; exact c fun a b r => le_antisymm (h a b r) (h b a (D.r.symm r))
  let ν' : Fin n → ℤ := fun a => if ν a₀ ≤ ν a then 1 else 0
  have g' : ∀ a b, D.r a b → ν' b < ν' a → (N : ℤ) + 1 ≤ μ a - μ b := fun a b r e => by
    simpa using gp a b r (by simp only [ν'] at e; split_ifs at e <;> omega)
  have nil := D.Uop_nil hs cu hm (all ν') fun c => by have := c _ _ r₀; simp [ν', e₀.not_ge] at this
  have z : D.Uop hs m ν' ^ (N + 1) = 0 := by
    have := (D.Uop hs m ν').aeval_self_charpoly
    rw [(LinearMap.isNilpotent_iff_charpoly _).1 nil, map_pow, Polynomial.aeval_X] at this
    exact pow_eq_zero_of_le ((hN V π hs hi cu).trans (Nat.le_succ N)) this
  have e : ∀ a, ((N + 1) • ν') a = ((N : ℤ) + 1) * ν' a := fun a => by simp
  have v1 : ∀ a, ν' a = 0 ∨ ν' a = 1 := fun a => by simp only [ν']; split_ifs <;> simp
  have : D.Uop hs m μ = 0 := by
    rw [show μ = (N + 1) • ν' + (μ - (N + 1) • ν') by abel, D.Uop_add' hs hm (all _) (all _) hμ (fun a b r h => ?_)
      fun a b r h => ?_, D.Uop_pow hs hm (all _), z, zero_mul]
    · have := g' b a (D.r.symm r)
      rw [e, e] at h; rcases v1 a with x | x <;> rcases v1 b with y | y <;> simp only [x, y] at h this <;> omega
    · have := g' a b r
      simp only [Pi.sub_apply, e] at h
      rcases v1 a with x | x <;> rcases v1 b with y | y <;> simp only [x, y] at h this <;> omega
  rw [pi_mul, pi_mul]
  exact action_mem_coinvariantsKer_of_conj (fun a ha => D.J_conj hk ha) ((ej_eq_zero_iff_mem_cv hs (D.J_cpt m)).1
    (congrArg Subtype.val (LinearMap.congr_fun this ⟨_, D.compact_apply_mem_fixed hk' hx⟩)))

theorem count (hT : D.Λ = ⊤) (hm : 0 < m) : ∃ M : ℕ, ∀ (r : ℕ) (V : Fin r → Type) [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (π : ∀ i, Representation ℂ G (V i)), (∀ i, SymplecticTransfer.Smooth (π i)) → (∀ i, SymplecticTransfer.Irred (π i)) →
    (∀ i, D.Cusp (π i)) → (∀ i, ∃ x ∈ fx (π i) (D.J m), x ≠ 0) →
    (∀ μ, D.Cen μ → ∃ c : ℂ, ∀ i a, π i (D.t μ) a = c • a) →
    (∀ i j (e : V i ≃ₗ[ℂ] V j), (∀ g a, π j g (e a) = e (π i g a)) → i = j) → r ≤ M := by
  obtain ⟨C, hC, hsup⟩ := supp D hT hm
  obtain ⟨T, -, hT⟩ := cover_cosets (D.J_open m) hC
  refine ⟨T.card, fun r V _ _ π hs hi cu hx cen hne => ?_⟩
  choose x hx x0 using hx
  have : ∀ i, ∃ l : V i →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ y ∈ cv (π i) (D.J m), l y = 0 := fun i => by
    obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℂ (x i)).1 (x0 i))
    refine ⟨l ∘ₗ ej (hs i) (D.J_cpt m), fun h => hl ?_, fun y hy => by simp [ej_eq_zero_of_mem_cv (hs i) _ hy]⟩
    simpa [ej_eq_self_of_mem_fx (hs i) _ (hx i)] using LinearMap.congr_fun h (x i)
  choose l l0 hl using this
  have li : LinearIndependent ℂ fun i (t : T) => l i (π i t.1 (x i)) := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    refine (smul_eq_zero.1 (indep π hi hne l l0 Finset.univ (fun i => c i • x i) (fun g => ?_) i
      (Finset.mem_univ _))).resolve_right (x0 i)
    by_cases h : ∃ μ, D.Cen μ ∧ g * (D.t μ)⁻¹ ∈ C
    · obtain ⟨μ, hμ, hg⟩ := h
      obtain ⟨t, ht, hj⟩ := hT _ hg
      obtain ⟨z, hz⟩ := cen μ hμ
      have e : ∀ i, π i g (x i) = z • π i t (x i) := fun i => by
        rw [show g = t * (t⁻¹ * (g * (D.t μ)⁻¹)) * D.t μ by group, pi_mul, hz, map_smul, pi_mul, hx i _ hj]
      have h0 : ∑ i, c i * l i (π i t (x i)) = 0 := by simpa using congrFun hc ⟨t, ht⟩
      simp only [map_smul, e, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum, h0, mul_zero]
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp [hl i _ (not_not.1 (mt (hsup _ (π i) (hs i) (hi i) (cu i) _ (hx i) g) h))]
  simpa using li.fintype_card_le_finrank
end unif

theorem cen_eq (x : LocalCorrespondence.LF) {n : ℕ} {μ : Fin n → ℤ} (h : (glD x.v (Fin n)).Cen μ) :
    ∃ z : x.Kˣ, (glD x.v (Fin n)).t μ = RamanujanSelberg.blockScalarDiagonal n z := by
  obtain ⟨k, hk⟩ : ∃ k, ∀ a, μ a = k := by
    rcases isEmpty_or_nonempty (Fin n) with e | ⟨⟨b⟩⟩
    exacts [⟨0, e.elim⟩, ⟨μ b, fun a => h a b trivial⟩]
  refine ⟨SymplecticTransfer.unif x.v ^ k, ((glD x.v (Fin n)).φ_t (μ := μ) trivial).trans (Units.ext ?_)⟩
  simp [tG, RamanujanSelberg.blockScalarDiagonal, hk]

theorem mem_KOne_of_mem_principalCongruenceSubgroup (x : LocalCorrespondence.LF) {n e : ℕ} {k : x.G n} (h : k ∈ PrincipalCongruenceSubgroupGL x.v (Fin n) e) : k ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup x n e := by
  refine ⟨by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact principalCongruenceSubgroupGL_le₄ e h, fun a b _ => ?_⟩
  simpa [SymplecticTransfer.qv, LocalCorrespondence.LF.q] using h.1 a b

theorem sc {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (h : σ.SC) : AutomorphicRepresentationsGL.SCusp σ.rp := by
  rintro c ⟨b, hb⟩ y
  refine Submodule.span_mono ?_ ((h (c.val + 1) (by omega) (by omega)).ge (Submodule.mem_top (x := y)))
  rintro _ ⟨u, a, rfl⟩
  refine ⟨RamanujanSelberg.uni u, SymplecticTransfer.mem_unipotentRadicalGL.2 fun i j hij => ?_, a, rfl⟩
  have : ¬ (i.val < c.val + 1 ∧ c.val + 1 ≤ j.val) := by beta_reduce at hij; split_ifs at hij <;> omega
  simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, of_apply, dif_neg this, add_zero]

theorem scFinU : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform := fun x n e => by
  obtain ⟨M, hM⟩ := count (glD x.v (Fin n)) rfl e.succ_pos
  refine ⟨M, fun ω r σ h hne => hM r (fun i => (σ i).V) (fun i => (σ i).π) (fun i => (σ i).smooth)
    (fun i => (LocalCorrespondence.GenericIrreducibleCharacters.good (σ i)).2) (fun i => AutomorphicRepresentationsGL.Red.cusp_fin (sc (σ i) (h i).1))
    (fun i => ?_) (fun μ c => ?_) fun i j f hf => hne i j ⟨f, by simpa using hf⟩⟩
  · obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 (h i).2.2
    refine ⟨y, fun k hk => ?_, y0⟩
    simp only [WeilDeligneDictionary.fixed, Submodule.mem_iInf] at hy
    exact sub_eq_zero.1 (hy k (mem_KOne_of_mem_principalCongruenceSubgroup x (principalCongruenceSubgroupGL_anti e.le_succ hk)))
  · obtain ⟨z, hz⟩ := cen_eq x c
    exact ⟨ω z, fun i a => by rw [hz]; exact (h i).2.1 z a⟩
end ArtinSoluble.X.A12.SupercuspidalFiniteness

namespace ArtinSoluble.X.A12
theorem supercuspidalFinitenessUniform_holds : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessUniform := SupercuspidalFiniteness.scFinU
theorem supercuspidalFiniteness_holds : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFiniteness := fun x n e ω => (supercuspidalFinitenessUniform_holds x n e).imp fun _ h => h ω
theorem supercuspidalFinitenessOfLLC_holds : ArtinGalois.BaseChangeLemmaOfInputs.SupercuspidalFinitenessOfLLC := fun _ _ => supercuspidalFinitenessUniform_holds
end ArtinSoluble.X.A12
