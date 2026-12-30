import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.HilbertFunctionDifferences

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter
section
variable {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {B : Subring R}
  {I : Type} {x : I → R} {p : Ideal R} {N M P : Type} [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
  [Module.Finite R N] [Module.Finite R M] [Module.Finite R P]

theorem hf_hs (hp : p = Ideal.span (Set.range x)) (S : Finset I) : ∀ (F G : p.Filtration M), F.Stable → G ≤ F →
    (∀ n, hfF B (M ⧸ G.N n)) → (∀ i ∉ S, ∀ n, ∀ m ∈ F.N n, x i • m ∈ G.N (n + 1)) →
    hfD S.card (fun n => hfR B (M ⧸ G.N n) - hfR B (M ⧸ F.N n)) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro F G ⟨k, hk⟩ hle _ h
    refine eventually_atTop.2 ⟨k + 1, fun n hn => ?_⟩
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : G.N (n + 1) = F.N (n + 1) := by
      refine le_antisymm (hle _) ?_
      rw [← hk n (by omega)]
      refine Submodule.smul_le.2 fun r hr m hm => ?_
      rw [hp] at hr
      induction hr using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i (by simp) n m hm
      | zero => simp
      | add a b _ _ h1 h2 => rw [add_smul]; exact add_mem h1 h2
      | smul a b _ h1 => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ _ h1
    simp only
    rw [this, sub_self]
  | insert i S hi ih =>
    intro F G hF hle hG h
    have hx : x i ∈ p := hp ▸ Ideal.subset_span ⟨i, rfl⟩
    let f : M →ₗ[R] M := LinearMap.lsmul R M (x i)
    let F1 : p.Filtration M := ⟨fun n => F.N n ⊓ (G.N (n + 1)).comap f,
      fun n => inf_le_inf (F.mono n) (Submodule.comap_mono (G.mono _)),
      fun n => Submodule.smul_le.2 fun r hr m hm => ⟨F.smul_le n (Submodule.smul_mem_smul hr hm.1), by
        have := G.smul_le _ (Submodule.smul_mem_smul hr (show f m ∈ G.N (n + 1) from hm.2))
        rwa [← map_smul] at this⟩⟩
    let F2 : p.Filtration M := ⟨fun n => F.N (n + 1), fun n => F.mono _, fun n => F.smul_le _⟩
    let G2 : p.Filtration M := ⟨fun n => G.N (n + 1) ⊔ (F.N n).map f,
      fun n => sup_le_sup (G.mono _) (Submodule.map_mono (F.mono _)),
      fun n => by
        rw [Submodule.smul_sup, ← Submodule.map_smul'']
        exact sup_le_sup (G.smul_le _) (Submodule.map_mono (F.smul_le _))⟩
    have hG1 : G ≤ F1 := fun n m hm => ⟨hle n hm, G.smul_le n (Submodule.smul_mem_smul hx hm)⟩
    have h1 := ih F1 G (hF.of_le fun n => inf_le_left) hG1 hG (fun j hj n m hm => by
      by_cases e : j = i
      · subst e; exact hm.2
      · exact h j (by simp [e, hj]) n m hm.1)
    have h2 := ih F2 G2 (hF.of_le fun n => F.mono n) (fun n => sup_le (hle _) (by
        rintro _ ⟨m, hm, rfl⟩
        exact F.smul_le n (Submodule.smul_mem_smul hx hm)))
      (fun n => hfF_le le_sup_left (hG _)) (fun j hj n m hm => by
      by_cases e : j = i
      · subst e; exact Submodule.mem_sup_right ⟨m, hm, rfl⟩
      · exact Submodule.mem_sup_left (h j (by simp [e, hj]) _ m hm))
    rw [Finset.card_insert_of_notMem hi]
    have := hfD_lin _ (-1) 1 h1 h2 (k := fun n => (hfR B (M ⧸ G.N (n + 1)) - hfR B (M ⧸ F.N (n + 1))) -
      (hfR B (M ⧸ G.N n) - hfR B (M ⧸ F.N n))) (Eventually.of_forall fun n => by
        have := hfK f (G.N (n + 1)) (F.N n) (hG _) (hfF_le (hG1 n) (hG n))
        simp only [F1, F2, G2]
        omega)
    simpa [hfD] using this

variable (B p M) in
def hfL (n : ℕ) : ℤ := hfR B (M ⧸ (p ^ n • ⊤ : Submodule R M))

omit [IsDomain R] [IsNoetherianRing R] [Module.Finite R M] in
theorem hf_cm (n : ℕ) : (p ^ (n + 1) • ⊤ : Submodule R M).comap (p ^ n • ⊤ : Submodule R M).subtype = p • ⊤ ∧
    (p ^ (n + 1) • ⊤ : Submodule R M) ⊔ LinearMap.range (p ^ n • ⊤ : Submodule R M).subtype = p ^ n • ⊤ := by
  have e : (p ^ (n + 1) • ⊤ : Submodule R M) = p • (p ^ n • ⊤ : Submodule R M) := by
    rw [pow_succ', mul_smul]
  constructor
  · apply Submodule.map_injective_of_injective (Submodule.injective_subtype _)
    rw [Submodule.map_comap_subtype, Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype,
      e, inf_eq_right.2 Submodule.smul_le_right]
  · rw [Submodule.range_subtype, e, sup_eq_right.2 Submodule.smul_le_right]

variable (hB : Function.Bijective fun b : B => Ideal.Quotient.mk p b)
include hB
omit [IsDomain R] in
theorem hf_fin (n : ℕ) : hfF B (M ⧸ (p ^ n • ⊤ : Submodule R M)) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul]; exact hfF_sub
  | succ n ih =>
    refine hfF_ex ?_ ?_ _ _ (Submodule.factor_surjective _) (hf_seq (p ^ n • ⊤ : Submodule R M).subtype _).2
    · rw [(hf_cm n).1]; exact (hf_top hB).1
    · rw [(hf_cm n).2]; exact ih

theorem hfL_succ (n : ℕ) : hfL B p M (n + 1) = hfL B p M n + Module.finrank (R ⧸ p)
    (↥(p ^ n • ⊤ : Submodule R M) ⧸ (p • ⊤ : Submodule R ↥(p ^ n • ⊤ : Submodule R M))) := by
  have := hfK0 (p ^ n • ⊤ : Submodule R M).subtype _ (hf_fin hB (n + 1))
  rwa [(hf_cm n).1, (hf_cm n).2, (hf_top hB).2] at this

variable [Fintype I] (hp : p = Ideal.span (Set.range x))
include hp
variable (M) in
theorem hfL_ex : ∃ c, 0 ≤ c ∧ hfD (Fintype.card I) (hfL B p M) c := by
  let F := p.stableFiltration (⊤ : Submodule R M)
  have := hf_hs (B := B) hp Finset.univ F ⟨fun n => F.N (n + 1), fun n => F.mono _, fun n => F.smul_le _⟩
    (p.stableFiltration_stable _) (fun n => F.mono n) (fun n => hf_fin hB _) (by simp)
  obtain ⟨c, hc⟩ := hfD_ex (Fintype.card I) (f := hfL B p M) this
  refine ⟨c, not_lt.1 fun h => ?_, hc⟩
  obtain ⟨n, hn⟩ := (hfD_neg _ hc h).exists
  exact absurd hn (not_lt.2 (Int.natCast_nonneg _))

theorem hfL_add (f : N →ₗ[R] M) (g : M →ₗ[R] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : Function.Exact f g) {a b : ℤ} (ha : hfD (Fintype.card I) (hfL B p N) a)
    (hb : hfD (Fintype.card I) (hfL B p P) b) : hfD (Fintype.card I) (hfL B p M) (a + b) := by
  let F0 := p.stableFiltration (⊤ : Submodule R M)
  let F : p.Filtration N := ⟨fun n => (F0.N n).comap f, fun n => Submodule.comap_mono (F0.mono n),
    fun n => Submodule.smul_le.2 fun r hr m hm => by
      have := F0.smul_le _ (Submodule.smul_mem_smul hr (show f m ∈ F0.N n from hm))
      rwa [← map_smul] at this⟩
  have hF : F.Stable := by
    obtain ⟨k, hk⟩ := (p.stableFiltration_stable (⊤ : Submodule R M)).inter_left
      (F' := p.trivialFiltration (LinearMap.range f))
    refine ⟨k, fun n hn => Submodule.map_injective_of_injective hf ?_⟩
    rw [Submodule.map_smul'']
    simp only [F, Submodule.map_comap_eq]
    exact hk n hn
  have h1 := hf_hs (B := B) hp Finset.univ F (p.stableFiltration ⊤) hF (fun n => by
      change (p ^ n • ⊤ : Submodule R N) ≤ (p ^ n • ⊤ : Submodule R M).comap f
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact smul_mono_right _ le_top) (fun n => hf_fin hB _) (by simp)
  have h2 := hfD_lin _ 1 1 ha hb (Eventually.of_forall fun _ => rfl)
  have := hfD_lin _ 1 (-1) h2 h1 (k := hfL B p M) (Eventually.of_forall fun n => by
    have e1 := hfK0 f _ (hf_fin (M := M) hB n)
    have e2 := hfK0 g _ (hf_fin (M := P) hB n)
    have e3 : (p ^ n • ⊤ : Submodule R P) = (p ^ n • ⊤ : Submodule R M).map g := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 hg]
    rw [LinearMap.range_eq_top.2 hg, sup_top_eq, hfR_sub (N := P ⧸ ⊤)] at e2
    have e4 : (p ^ n • ⊤ : Submodule R P).comap g = p ^ n • ⊤ ⊔ LinearMap.range f := by
      rw [e3, Submodule.comap_map_eq, h.linearMap_ker_eq]
    rw [e4] at e2
    change _ = _ + -1 * (hfL B p N n - hfR B (N ⧸ (p ^ n • ⊤ : Submodule R M).comap f))
    unfold hfL
    omega)
  simpa using this

theorem hfL_rank (h1 : hfD (Fintype.card I) (hfL B p R) 1) :
    hfD (Fintype.card I) (hfL B p M) (Module.finrank R M : ℕ) := by
  have z : ∀ (N : Type) [AddCommGroup N] [Module R N] [Subsingleton N],
      hfD (Fintype.card I) (hfL B p N) 0 := fun N _ _ _ =>
    hfD_congr (hfD_zero _) (Eventually.of_forall fun n => hfR_sub)
  induction ‹Module.Finite R M› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N => simpa [Module.finrank_zero_of_subsingleton] using z N
  | exact N₁ N₂ N₃ f g hf hg hfg h₁ h₃ =>
    rw [hf_ex R f g hf hg hfg, add_comm]
    push_cast
    exact hfL_add hB hp f g hf hg hfg h₁ h₃
  | quotient N q f =>
    by_cases hq : q.1 = ⊥
    · have e : R ≃ₗ[R] N := (f.trans (Submodule.quotEquivOfEqBot _ hq)).symm
      have := hfL_add hB hp e.toLinearMap (0 : N →ₗ[R] PUnit) e.injective
        (Function.surjective_to_subsingleton _) ((e.toLinearMap.exact_zero_iff_surjective _).2 e.surjective) h1 (z _)
      simpa [← e.finrank_eq] using this
    · obtain ⟨a, ha, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
      let s : R →ₗ[R] R := LinearMap.lsmul R R a
      have hs : Function.Injective s := fun u v h => mul_left_cancel₀ h0 h
      have hle : LinearMap.range s ≤ q.1 := by
        rintro _ ⟨u, rfl⟩; exact q.1.mul_mem_right u ha
      let g : (R ⧸ LinearMap.range s) →ₗ[R] N := f.symm.toLinearMap ∘ₗ Submodule.factor hle
      have hg : Function.Surjective g := f.symm.surjective.comp (Submodule.factor_surjective hle)
      obtain ⟨c, c0, hc⟩ := hfL_ex N hB hp
      obtain ⟨b, b0, hb⟩ := hfL_ex (LinearMap.ker g) hB hp
      have e1 := hfL_add hB hp _ g (Submodule.injective_subtype _) hg g.exact_subtype_ker_map hb hc
      have e2 := hfD_uniq _ h1 (hfL_add hB hp s _ hs (Submodule.mkQ_surjective _) s.exact_map_mkQ_range h1 e1)
      have e3 := hf_ex R s _ hs (Submodule.mkQ_surjective _) s.exact_map_mkQ_range
      have e4 := hf_ex R _ g (Submodule.injective_subtype _) hg g.exact_subtype_ker_map
      have : ((Module.finrank R N : ℕ) : ℤ) = c := by omega
      rwa [this]

open scoped Classical in
omit hp in
theorem hfL_one (V : Finset I → ℕ → Ideal R) (v0 : ∀ n, V ∅ n = p ^ n) (v1 : ∀ n, V Finset.univ (n + 1) = p)
    (v2 : ∀ T i n, V (insert i T) n = V T n ⊔ Ideal.span {x i})
    (v3 : ∀ T i n r, i ∉ T → (x i * r ∈ V T (n + 1) ↔ r ∈ V T n)) :
    hfD (Fintype.card I) (hfL B p R) 1 := by
  have fin : ∀ T n, hfF B (R ⧸ V T n) := by
    intro T n
    induction T using Finset.induction_on with
    | empty => have := hf_fin (M := R) hB n; rwa [smul_eq_mul, Ideal.mul_top, ← v0] at this
    | insert i T _ ih => exact hfF_le (by rw [v2]; exact le_sup_left) ih
  have key : ∀ S : Finset I, hfD S.card (fun n => hfR B (R ⧸ V Sᶜ n)) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine eventually_atTop.2 ⟨1, fun n hn => ?_⟩
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only
      rw [Finset.compl_empty, v1]
      have := (LinearEquiv.ofBijective ((p.mkQ.restrictScalars B) ∘ₗ Algebra.linearMap B R) hB).finrank_eq
      rw [Module.finrank_self] at this
      unfold hfR
      exact_mod_cast this.symm
    | insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi]
      refine hfD_congr (r := S.card) (hfD_succ _ ih) (Eventually.of_forall fun n => ?_)
      have := hfK0 (LinearMap.lsmul R R (x i)) _ (fin (insert i S)ᶜ (n + 1))
      have e1 : Submodule.comap (LinearMap.lsmul R R (x i)) (V (insert i S)ᶜ (n + 1)) = V (insert i S)ᶜ n :=
        Submodule.ext fun r => v3 _ i n r (by simp)
      have e2 : V (insert i S)ᶜ (n + 1) ⊔ LinearMap.range (LinearMap.lsmul R R (x i)) = V Sᶜ (n + 1) := by
        have : Sᶜ = insert i (insert i S)ᶜ := by
          ext j; by_cases j = i <;> simp [*]
        rw [this, v2]
        congr 1
        ext r
        simp [Ideal.mem_span_singleton, Dvd.dvd, eq_comm]
      rw [e1, e2] at this
      simp only
      omega
  refine hfD_congr (key Finset.univ) (Eventually.of_forall fun n => ?_)
  unfold hfL
  rw [Finset.compl_univ, v0, smul_eq_mul, Ideal.mul_top]

theorem hf_abs (h1 : hfD (Fintype.card I) (hfL B p R) 1) (d : ℕ) (h : ∀ n, d ∣ Module.finrank (R ⧸ p)
    (↥(p ^ n • ⊤ : Submodule R M) ⧸ (p • ⊤ : Submodule R ↥(p ^ n • ⊤ : Submodule R M)))) :
    d ∣ Module.finrank R M := by
  refine Int.natCast_dvd_natCast.1 (hfD_dvd _ _ (hfL_rank hB hp h1) fun n => ?_)
  induction n with
  | zero => unfold hfL; rw [pow_zero, one_smul, hfR_sub]; exact dvd_zero _
  | succ n ih => rw [hfL_succ hB]; exact dvd_add ih (Int.natCast_dvd_natCast.2 (h n))
end
end ProPGrothendieck.VirtuallySolubleAction
