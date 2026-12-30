import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function LinearMap
open Polynomial (cyclotomic_prime_pow_eq_geom_sum aeval_X)
variable {p : ℕ} [Fact p.Prime] {G A E X U W : Type} [Group G] [Group A] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup X] [Module ℚ_[p] X] [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup W] [Module ℚ_[p] W]
def Cy.pb (C : Cy p A E) (π : G →* A) (H : Subgroup G) (h : ∀ σ ∈ C.H, ∃ γ ∈ H, π γ = σ) : Cy p G E where
  H := H
  I := C.I.comap π
  t := C.t ∘ π
  q := C.q
  anticommutingUnits := ⟨fun i => ⟨(C.anticommutingUnits.1 i).1, fun σ m => (C.anticommutingUnits.1 i).2 _ m⟩, C.anticommutingUnits.2⟩
  mul := ⟨by simp [C.mul.1], fun σ m σ' m' => by simp [C.mul.2 _ m _ m']⟩
  rb M _ _ _ g n j a := by
    choose! f f1 f2 using h
    exact C.rb M (g ∘ f) n j fun σ m => ⟨(a _ (f1 σ m)).1, fun i => ((a _ (f1 σ m)).2 i).trans (by rw [Function.comp_apply, f2 σ m])⟩
theorem lq_inj {z : End ℚ_[p] X} (h : z ^ p = 1) {v : X} (m : v ∈ (z - 1).range) (e : z v = v) : v = 0 := by
  have a : (∑ i ∈ Finset.range p, z ^ i) v = (p : ℚ_[p]) • v := by
    simp [LinearMap.sum_apply, fun i => (End.pow_apply z i v).trans (iterate_fixed e i), Nat.cast_smul_eq_nsmul]
  obtain ⟨x, rfl⟩ := m
  rw [← End.mul_apply, geom_sum_mul, h, sub_self] at a
  exact (smul_eq_zero.1 a.symm).resolve_left (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
theorem lq_so (s5 : S5) (p2 : p ≠ 2) (C : Cy p G E) (ρ : G →* End ℚ_[p] X) (ι : U →ₗ[ℚ_[p]] X) (i1 : Injective ι) (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (id : IndependenceExtendsToPadics L) (lq : ∀ j ∈ L, ∀ i, C.q i ∘ₗ j ∈ L)
    (hH : ∀ γ ∈ C.H, ∃ g : End ℚ_[p] U, (∀ v, ι (g v) = ρ γ (ι v)) ∧ ∀ j ∈ L, j ∘ₗ g = C.t γ ∘ₗ j) (hI : ∀ γ ∈ C.I, ∃ g : End ℚ_[p] U, (∀ v, ι (g v) = ρ γ (ι v)) ∧ ∀ j ∈ L, C.t γ⁻¹ ∘ₗ j ∘ₗ g ∈ L)
    {S : Set G} {d : G} {m N : ℕ} (s1 : S ⊆ C.I) (s2 : d ∈ S) (td : ∀ n : ℤ, C.t (d ^ n) = 1) (dn : ρ (d ^ p ^ m) ^ p = 1) (dc : ∀ γ, Commute (ρ γ) (ρ d)) {j : U →ₗ[ℚ_[p]] E} (j1 : j ∈ L) (j0 : j ≠ 0)
    (j2 : ∀ v, ρ (d ^ p ^ m) (ι v) = ι v → j v = 0) (γ : Fin N → S) (tl : ∀ i i', i ≠ i' → ∃ σ ∈ C.I, σ ^ N ∈ S ∧ ∃ a : Fin N → ℕ, ¬ a i ≡ a i' [MOD p ^ (m + 1)] ∧
      ∀ s δ, δ = d ^ a s * (γ s * σ ^ N * (γ s).1⁻¹) → δ ∈ C.I → ∀ v v', ι v' = ρ δ (ι v) → j v' = C.t δ (j v))
    [FiniteDimensional ℚ_[p] W] (i : W →ₗ[ℚ_[p]] U) (i2 : Injective i) (g : G → End ℚ_[p] W) (hg : ∀ γ, γ ∈ C.H ∨ γ ∈ C.I → ∀ v, ι (i (g γ v)) = ρ γ (ι (i v)))
    (hr : ∀ u, u ∈ i.range ↔ ι u ∈ (ρ (d ^ p ^ m) - 1).range) (rk : finrank ℚ_[p] W ≤ N * (p ^ m * (p - 1))) :
    C.DeterminantHypotheses g (Submodule.span _ {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ i}) S d m N := by
  have ii := i1.comp i2
  have dI := s1 s2
  have g1 : g 1 = 1 := LinearMap.ext fun v => ii (by simp [hg 1 (.inr C.I.one_mem)])
  have gm : ∀ σ ∈ C.I, ∀ σ' ∈ C.I, g (σ * σ') = g σ * g σ' := fun σ a σ' b => LinearMap.ext fun v => ii (by simp [hg _ (.inr a), hg _ (.inr b), hg _ (.inr (mul_mem a b))])
  have gp : ∀ n, g (d ^ n) = g d ^ n := fun n => by
    induction n with
    | zero => simpa using g1
    | succ n k => rw [pow_succ, gm _ (pow_mem dI _) _ dI, k, pow_succ]
  have zI := pow_mem dI (p ^ m)
  have zi : Injective ⇑(g (d ^ p ^ m) - 1) := (injective_iff_map_eq_zero _).2 fun v e => ii ((lq_inj dn ((hr _).1 ⟨v, rfl⟩) (by rw [← hg _ (.inr zI), show g _ v = v from sub_eq_zero.1 e])).trans (by simp))
  obtain ⟨z, z1, z2⟩ := hI _ zI
  obtain ⟨e, he⟩ : ∃ e : U →ₗ[ℚ_[p]] W, ∀ u, i (e u) = z u - u := ⟨(LinearEquiv.ofInjective i i2).symm.toLinearMap ∘ₗ (z - 1).codRestrict i.range fun u => (hr _).2 ⟨ι u, by simp [z1]⟩,
    fun u => congrArg Subtype.val ((LinearEquiv.ofInjective i i2).apply_symm_apply _)⟩
  have es : ∀ w, ∃ v, e (i v) = w := fun w => let ⟨v, o⟩ := injective_iff_surjective.1 zi w; ⟨v, o ▸ ii (by simp [he, z1, hg _ (.inr zI)])⟩
  have cm : ∀ γ (f : End ℚ_[p] U), γ ∈ C.H ∨ γ ∈ C.I → (∀ v, ι (f v) = ρ γ (ι v)) → i ∘ₗ g γ = f ∘ₗ i := fun γ f a b => LinearMap.ext fun v => i1 ((hg γ a v).trans (b _).symm)
  have mem : ∀ x, x ∈ Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L, ∃ _ : Fin 1, x = j ∘ₗ i} ↔ ∃ j ∈ L, x = j ∘ₗ i := fun x => ⟨fun o => Submodule.span_induction (fun _ ⟨j, a, _, b⟩ => ⟨j, a, b⟩) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ _ _ ⟨a, b, rfl⟩ ⟨c, f, rfl⟩; exact ⟨_, add_mem b f, rfl⟩) (by rintro c _ _ ⟨a, b, rfl⟩; exact ⟨_, L.smul_mem c b, rfl⟩) o, fun ⟨j, a, b⟩ => Submodule.subset_span ⟨j, a, 0, b⟩⟩
  refine ⟨p2, ⟨inferInstance, fun σ a => ?_, g1, gm⟩, ⟨s1, s2, by simpa using td 1, ?_, fun σ a => LinearMap.ext fun v => ii ?_⟩, rk, ⟨s5 p 1 E U W L (fun _ => i) (fun _ => e) id ?_ fun j a _ _ => ?_, fun x o σ a => ?_, fun x o => ?_⟩,
    j ∘ₗ i, (mem _).2 ⟨j, j1, rfl⟩, fun o => j0 (LinearMap.ext fun u => ?_), γ, fun k k' n => ?_⟩
  · have : Injective (g σ) := fun v w o => ii (((Group.isUnit σ).map ρ |> (End.isUnit_iff _).1).1 (by rw [Function.comp_apply, Function.comp_apply, ← hg _ (.inl a), ← hg _ (.inl a), o]))
    exact ⟨this, injective_iff_surjective.1 this⟩
  · refine LinearMap.ext fun v => zi ?_
    rw [cyclotomic_prime_pow_eq_geom_sum Fact.out, ← End.mul_apply]
    simp only [map_sum, map_pow, aeval_X, ← gp (p ^ m), mul_geom_sum, LinearMap.zero_apply, map_zero]
    rw [gp, ← pow_mul, ← gp]
    exact sub_eq_zero.2 (ii ((hg _ (.inr (pow_mem dI _)) v).trans (by rw [pow_mul, map_pow, dn]; rfl)))
  · simpa [hg _ (.inr a), hg _ (.inr dI)] using LinearMap.congr_fun (dc σ).eq _
  · exact eq_top_iff.2 fun w _ => let ⟨v, o⟩ := es w; Submodule.mem_iSup_of_mem 0 ⟨_, o⟩
  · have := sub_mem (z2 j a) a
    rw [← zpow_natCast, ← zpow_neg, td] at this
    convert this using 1
    exact LinearMap.ext fun u => by simp [he]
  · obtain ⟨j, b, rfl⟩ := (mem x).1 o
    obtain ⟨f, f1, f2⟩ := hH σ a
    rw [LinearMap.comp_assoc, cm σ f (.inl a) f1, ← LinearMap.comp_assoc, f2 j b, LinearMap.comp_assoc]
  · obtain ⟨j, b, rfl⟩ := (mem x).1 o
    refine ⟨fun k => (mem _).2 ⟨_, lq j b k, rfl⟩, fun σ a => ?_⟩
    obtain ⟨f, f1, f2⟩ := hI σ a
    exact (mem _).2 ⟨_, f2 j b, by rw [LinearMap.comp_assoc, cm σ f (.inr a) f1]; rfl⟩
  · obtain ⟨v, b⟩ := es (e u)
    have := j2 (u - i v) (by rw [← z1, ← sub_eq_zero, ← map_sub, ← he, map_sub, b]; simp)
    rwa [map_sub, show j (i v) = 0 from LinearMap.congr_fun o v, sub_zero] at this
  · obtain ⟨σ, a, b, c, f, h⟩ := tl k k' n
    refine ⟨σ, a, b, c, f, fun s δ o => LinearMap.ext fun v => ?_⟩
    have : δ ∈ C.I := o ▸ mul_mem (pow_mem dI _) (mul_mem (mul_mem (s1 (γ s).2) (pow_mem a _)) (inv_mem (s1 (γ s).2)))
    exact h s δ o this _ _ (hg δ (.inr this) v)
theorem exists_ne_zero_comp_proj_mem (s4 : S4) (s5 : S5) {C : Cy p G E} {g : G → End ℚ_[p] X} {L S d m N} (so : C.DeterminantHypotheses g L S d m N) [FiniteDimensional ℚ_[p] U] {r : ℕ} (L' : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E)) (id : IndependenceExtendsToPadics L')
    (lq : ∀ j ∈ L', ∀ i, C.q i ∘ₗ j ∈ L') (Ψ : Submodule ℚ_[p] (X →ₗ[ℚ_[p]] Fin r → U)) (n0 : Ψ ≠ ⊥) (h : ∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ ∧ ∀ i, (∀ v, (∀ j ∈ L', j (ψ v i) = 0) → ψ v i = 0) ∧ ∀ j ∈ L', j ∘ₗ proj i ∘ₗ ψ ∈ C.EquivariantMaps₂ g)
    (hB : ∀ γ ∈ insert 1 S, ∃ B : Fin r → Fin r → End ℚ_[p] U, (∀ i k, ∀ j ∈ L', C.t γ⁻¹ ∘ₗ j ∘ₗ B i k ∈ L') ∧ (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ k, B i k (ψ v k)) ∧ ∀ y k, (fun i => B i k y) ∈ ⨆ ψ ∈ Ψ, ψ.range) :
    ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ j ∈ L', ∀ i, j ∘ₗ proj i ∘ₗ ψ ∈ L := by
  obtain ⟨W, hW⟩ : ∃ W, W = ⨆ ψ ∈ Ψ, ψ.range := ⟨_, rfl⟩
  have mw : ∀ ψ ∈ Ψ, ∀ v, ψ v ∈ W := fun ψ a v => hW ▸ Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem a ⟨v, rfl⟩)
  have top : ∀ T : Submodule ℚ_[p] W, (∀ ψ a v, ⟨_, mw ψ a v⟩ ∈ T) → T = ⊤ := fun T o => eq_top_iff.2 fun w _ => by
    obtain ⟨w', a, b⟩ := (hW.le.trans (iSup₂_le fun ψ a => by rintro _ ⟨v, rfl⟩; exact ⟨_, o ψ a v, rfl⟩) : W ≤ T.map W.subtype) w.2
    exact Subtype.ext b ▸ a
  rw [← hW] at hB
  have : ∀ γ, ∃ e : Fin r → U →ₗ[ℚ_[p]] W, γ ∈ insert 1 S → (∀ i k, ∀ j ∈ L', C.t γ⁻¹ ∘ₗ j ∘ₗ (proj i ∘ₗ W.subtype) ∘ₗ e k ∈ L') ∧ ∀ ψ a v, ⟨_, mw ψ a (g γ v)⟩ = ∑ k, e k (ψ v k) := fun γ => by
    by_cases o : γ ∈ insert 1 S
    · obtain ⟨B, a, b, c⟩ := hB γ o
      exact ⟨fun k => (LinearMap.pi fun i => B i k).codRestrict W (c · k), fun _ => ⟨a, fun ψ n v => Subtype.ext (funext fun i => (b ψ n v i).trans (by simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl))⟩⟩
    · exact ⟨0, fun n => (o n).elim⟩
  choose e he using this
  let c : (X →ₗ[ℚ_[p]] W) →ₗ[ℚ_[p]] X →ₗ[ℚ_[p]] Fin r → U := llcomp _ _ _ _ W.subtype
  have gen : ∀ j ∈ L', ∀ i, j ∘ₗ proj i ∘ₗ W.subtype ∈ Submodule.span (RationalSubfieldOfPadics p) {x | ∃ j ∈ L', ∃ i, x = j ∘ₗ proj i ∘ₗ W.subtype} := fun j a i => Submodule.subset_span ⟨j, a, i, rfl⟩
  obtain ⟨ψ, a, b, f⟩ := s4 p G E X C g L S d m N so W (fun γ => ∑ k, e γ k ∘ₗ proj k ∘ₗ W.subtype) _ (Ψ.comap c)
    (s5 p r E U W L' (fun i => proj i ∘ₗ W.subtype) (e 1) id (top _ fun ψ a v => by
        have := (he 1 (.inl rfl)).2 ψ a v
        simp only [so.ac.2.2.1, End.one_apply] at this
        exact this ▸ sum_mem fun k _ => Submodule.mem_iSup_of_mem k ⟨_, rfl⟩) fun j a i k => by simpa only [inv_one, C.mul.1, End.one_eq_id, LinearMap.id_comp] using (he 1 (.inl rfl)).1 i k j a)
    (fun o => n0 (eq_bot_iff.2 fun ψ a => LinearMap.ext fun v => funext fun i => ((h ψ a).2 i).1 v fun j b => LinearMap.congr_fun (o.le (gen j b i)) ⟨_, mw ψ a v⟩))
    (fun x o => by
      induction o using Submodule.span_induction with
      | mem _ o =>
        obtain ⟨j, a, i, rfl⟩ := o
        refine ⟨fun k => gen _ (lq j a k) i, fun σ s => ?_⟩
        exact Set.mem_of_eq_of_mem (LinearMap.ext fun w => by simp) (sum_mem fun k (_ : k ∈ Finset.univ) => gen _ ((he σ (.inr s)).1 i k j a) k)
      | zero => simp
      | add _ _ _ _ a b => exact ⟨fun k => by simpa only [SetLike.mem_coe, comp_add] using add_mem (a.1 k) (b.1 k), fun σ s => by simpa only [SetLike.mem_coe, comp_add, add_comp] using add_mem (a.2 σ s) (b.2 σ s)⟩
      | smul t _ _ a => exact ⟨fun k => by simpa only [SetLike.mem_coe, Subfield.smul_def, comp_smul] using Submodule.smul_mem _ t (a.1 k), fun σ s => by
          simpa only [SetLike.mem_coe, Subfield.smul_def, comp_smul, smul_comp] using Submodule.smul_mem _ t (a.2 σ s)⟩)
    (top _ fun ψ a v => Submodule.mem_iSup_of_mem (ψ.codRestrict W (mw ψ a)) (Submodule.mem_iSup_of_mem a ⟨v, rfl⟩))
    fun ψ a => ⟨(h _ a).1, fun σ s => LinearMap.ext fun v => ((he σ (.inr s)).2 _ a v).trans (by simp [c]), fun x o σ s => by
      induction o using Submodule.span_induction with
      | mem _ o => obtain ⟨j, b, i, rfl⟩ := o; exact ((h _ a).2 i).2 j b σ s
      | zero => simp
      | add _ _ _ _ a b => simp only [add_comp, comp_add, a, b]
      | smul t _ _ a => simp only [Subfield.smul_def, smul_comp, comp_smul, a]⟩
  exact ⟨_, a, fun o => b (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun o v)), fun j n i => f _ (gen j n i)⟩
end ProPGrothendieck.AbsoluteGenusZero.N
