import Mathlib

open Filter Topology
namespace MumfordTateTateForms.LG.LevelRing.S
section
variable {L Λ : Type} [CommRing L] [CommRing Λ] (ρ : L →+* Λ) (q : ℕ) (hs : ∀ (N : ℕ) x, ∃ x', (q : Λ) ^ N ∣ x - ρ x')
include hs
theorem ext_fun {M : Type} [AddCommGroup M] (P : ℕ → AddSubgroup M) (hc : ∀ u : ℕ → M, (∀ N, u (N + 1) - u N ∈ P N) → ∃ m, ∀ N, m - u N ∈ P N)
    (f : L →+ M) (hf : ∀ N x, (q : Λ) ^ N ∣ ρ x → f x ∈ P N) : ∃ g : Λ → M, ∀ N x x', (q : Λ) ^ N ∣ x - ρ x' → g x - f x' ∈ P N := by
  choose a ha using hs
  have k : ∀ N x y y', (q : Λ) ^ N ∣ x - ρ y → (q : Λ) ^ N ∣ x - ρ y' → f y - f y' ∈ P N := fun N x y y' h h' => by
    rw [← map_sub]
    refine hf N _ ?_
    have := h'.sub h
    rwa [sub_sub_sub_cancel_left, ← map_sub] at this
  choose g hg using fun x => hc (fun N => f (a N x)) fun N => k N x _ _ ((pow_dvd_pow _ N.le_succ).trans (ha _ x)) (ha N x)
  exact ⟨g, fun N x x' h => by simpa using add_mem (hg x N) (k N x _ _ (ha N x) h)⟩

theorem ext_ring {M : Type} [NormedCommRing M] [IsUltrametricDist M] [CompleteSpace M] {r : ℝ} (r0 : 0 < r) (r1 : r < 1) (f : L →+* M)
    (hf : ∀ N x, (q : Λ) ^ N ∣ ρ x → ‖f x‖ ≤ r ^ N) : ∃ g : Λ →+* M, (∀ x, g (ρ x) = f x) ∧ ∀ x, ‖g x‖ ≤ 1 := by
  let P : ℕ → AddSubgroup M := fun N =>
    { carrier := {m | ‖m‖ ≤ r ^ N}
      add_mem' := fun a b => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
      zero_mem' := by simp [r0.le]
      neg_mem' := fun a => by simpa using a }
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1
  have z : ∀ m : M, (∀ N, m ∈ P N) → m = 0 := fun m h => norm_le_zero_iff.1 (ge_of_tendsto' t h)
  have pm : ∀ N a b, a ∈ P 0 → b ∈ P N → a * b ∈ P N := fun N a b ha hb =>
    (norm_mul_le a b).trans ((mul_le_of_le_one_left (norm_nonneg _) (by simpa [P] using ha)).trans hb)
  obtain ⟨g, hg⟩ := ext_fun ρ q hs P (fun u hu => by
    obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := u) r 1 r1 fun N => by
      rw [one_mul, dist_comm, dist_eq_norm]; exact hu N)
    refine ⟨m, fun N => le_of_tendsto (hm.sub_const (u N)).norm ((eventually_ge_atTop N).mono fun k hk => ?_)⟩
    induction k, hk using Nat.le_induction with
    | base => simp [r0.le]
    | succ k hk ih =>
      have : u (k + 1) - u k ∈ P N := le_trans (hu k) (pow_le_pow_of_le_one r0.le r1.le hk)
      have := (P N).add_mem this ih
      rwa [sub_add_sub_cancel] at this) f.toAddMonoidHom hf
  replace hg : ∀ N x x', (q : Λ) ^ N ∣ x - ρ x' → g x - f x' ∈ P N := hg
  have g0 : ∀ x, g x ∈ P 0 := fun x => by simpa using hg 0 x 0 (by simp)
  have g1 : ∀ x, g (ρ x) = f x := fun x => sub_eq_zero.1 (z _ fun N => hg N _ _ (by simp))
  refine ⟨RingHom.mk' ⟨⟨g, by simpa using g1 1⟩, fun x y => sub_eq_zero.1 (z _ fun N => ?_)⟩ fun x y => sub_eq_zero.1 (z _ fun N => ?_),
    g1, fun x => show ‖g x‖ ≤ 1 by simpa [P] using g0 x⟩ <;> obtain ⟨x', hx⟩ := hs N x <;> obtain ⟨y', hy⟩ := hs N y
  · have := sub_mem (sub_mem (hg N (x * y) (x' * y') (by
      convert (hy.mul_left x).add (hx.mul_left (ρ y')) using 1; rw [map_mul]; ring)) (pm N _ _ (g0 x) (hg N y y' hy)))
      (pm N _ _ (g0 (ρ y')) (hg N x x' hx))
    show g (x * y) - g x * g y ∈ P N
    convert this using 1
    rw [g1, map_mul]; ring
  · have := sub_mem (sub_mem (hg N (x + y) (x' + y') (by convert hx.add hy using 1; rw [map_add]; ring)) (hg N y y' hy)) (hg N x x' hx)
    show g (x + y) - (g x + g y) ∈ P N
    convert this using 1
    rw [map_add]; ring

omit hs in
theorem mem_pow (N : ℕ) (x : Λ) : x ∈ (Ideal.span {(q : Λ)} ^ N • ⊤ : Submodule Λ Λ) ↔ (q : Λ) ^ N ∣ x := by
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
variable [IsAdicComplete (Ideal.span {(q : Λ)}) Λ]
omit hs in
theorem haus (x : Λ) (h : ∀ N, (q : Λ) ^ N ∣ x) : x = 0 :=
  IsHausdorff.haus (I := Ideal.span {(q : Λ)}) inferInstance x fun N => SModEq.zero.2 ((mem_pow q N x).2 (h N))
theorem add_ext (h : Λ →+ Λ) (h0 : ∀ x, h (ρ x) = 0) (x) : h x = 0 := haus q _ fun N => by
  obtain ⟨x', c, e⟩ := hs N x
  rw [sub_eq_iff_eq_add.1 e, map_add, h0, add_zero, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  exact dvd_mul_right _ _
theorem ext_der (I : Ideal L) (hI : ∀ N x, (q : Λ) ^ N ∣ ρ x ↔ x ∈ I ^ N) (δ : Derivation ℤ L L) :
    ∃ D : Derivation ℤ Λ Λ, ∀ x, D (ρ x) = ρ (δ x) := by
  have hδ : ∀ N, ∀ x ∈ I ^ (N + 1), δ x ∈ I ^ N := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
      rw [δ.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ ha) (by rw [pow_succ']; exact Ideal.mul_mem_mul hb (ih a ha))
  obtain ⟨g, hg⟩ := ext_fun ρ q hs (fun N => (Ideal.span {(q : Λ) ^ (N - 1)}).toAddSubgroup) (fun u hu => by
    simp only [Submodule.mem_toAddSubgroup, Ideal.mem_span_singleton] at hu ⊢
    obtain ⟨m, hm⟩ := IsPrecomplete.prec (I := Ideal.span {(q : Λ)}) inferInstance (f := fun N => u (N + 1)) (fun {a b} hab => by
      rw [SModEq.sub_mem, mem_pow]
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have := ih.sub ((pow_dvd_pow _ hk).trans (hu (k + 1)))
        convert this using 1; ring)
    refine ⟨m, fun N => ?_⟩
    cases N with
    | zero => simp
    | succ N => exact (mem_pow q N _).1 (SModEq.sub_mem.1 (hm N).symm))
    (ρ.toAddMonoidHom.comp δ.toLinearMap.toAddMonoidHom) fun N x h => by
      cases N with
      | zero => simp
      | succ N => exact Ideal.mem_span_singleton.2 ((hI N _).2 (hδ N x ((hI _ _).1 h)))
  replace hg : ∀ N x x', (q : Λ) ^ (N + 1) ∣ x - ρ x' → (q : Λ) ^ N ∣ g x - ρ (δ x') := fun N x x' h =>
    Ideal.mem_span_singleton.1 (hg (N + 1) x x' h)
  have g1 : ∀ x, g (ρ x) = ρ (δ x) := fun x => sub_eq_zero.1 (haus q _ fun N => hg N _ _ (by simp))
  let G : Λ →+ Λ := AddMonoidHom.mk' g fun x y => sub_eq_zero.1 (haus q _ fun N => by
    obtain ⟨x', hx⟩ := hs (N + 1) x
    obtain ⟨y', hy⟩ := hs (N + 1) y
    convert ((hg N (x + y) (x' + y') (by convert hx.add hy using 1; rw [map_add]; ring)).sub (hg N y y' hy)).sub (hg N x x' hx) using 1
    rw [map_add, map_add]; ring)
  have G1 : ∀ x, G (ρ x) = ρ (δ x) := g1
  let H : Λ → Λ →+ Λ := fun x => AddMonoidHom.mk' (fun y => G (x * y) - (x * G y + y * G x)) fun a b => by
    rw [mul_add, map_add, map_add]; ring
  have H1 : ∀ x y, H x y = G (x * y) - (x * G y + y * G x) := fun _ _ => rfl
  have H2 : ∀ x y, H (ρ x) y = 0 := fun x => add_ext ρ q hs _ fun y => by
    rw [H1, ← map_mul, G1, G1, G1, δ.leibniz]; simp
  refine ⟨Derivation.mk' G.toIntLinearMap fun x y => sub_eq_zero.1 (add_ext ρ q hs (H x) (fun y => ?_) y), g1⟩
  rw [← H2 y x, H1, H1, mul_comm x]; ring
end

theorem compl (L : Type) [CommRing L] [IsNoetherianRing L] (I : Ideal L) (q : ℕ) (hq : (q : L) ∈ I) (hI : ∀ c ∈ I, ∃ s, s - 1 ∈ I ∧ (q : L) ∣ s * c) :
    ∃ (Λ : Type) (_ : CommRing Λ) (ρ : L →+* Λ), ρ.Flat ∧ IsAdicComplete (Ideal.span {(q : Λ)}) Λ ∧ (∀ (N : ℕ) x, ∃ x', (q : Λ) ^ N ∣ x - ρ x') ∧
      (∀ N x, (q : Λ) ^ N ∣ ρ x ↔ x ∈ I ^ N) ∧ ∀ s, s - 1 ∈ I → IsUnit (ρ s) := by
  have fg : I.FG := IsNoetherian.noetherian I
  let Λ := AdicCompletion I L
  let ρ := algebraMap L Λ
  have c1 : IsAdicComplete I Λ := AdicCompletion.isAdicComplete fg
  have c2 : IsAdicComplete (I.map ρ) Λ := (IsAdicComplete.map_algebraMap_iff ..).2 c1
  have u : ∀ s, s - 1 ∈ I → IsUnit (ρ s) := fun s h => Ideal.isUnit_of_sub_one_mem_jacobson_bot _
    (IsAdicComplete.le_jacobson_bot (I.map ρ) (by simpa using Ideal.mem_map_of_mem ρ h))
  have e : I.map ρ = Ideal.span {(q : Λ)} := le_antisymm (Ideal.map_le_iff_le_comap.2 fun c hc => by
      obtain ⟨s, h1, h2⟩ := hI c hc
      have := map_dvd ρ h2
      rw [map_natCast, map_mul, (u s h1).dvd_mul_left] at this
      exact Ideal.mem_span_singleton.2 this)
    ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using Ideal.mem_map_of_mem ρ hq))
  have k : ∀ N (x : Λ), (q : Λ) ^ N ∣ x ↔ AdicCompletion.eval I L N x = 0 := fun N x => by
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← e, ← Ideal.map_pow, ← LinearMap.mem_ker,
      ← AdicCompletion.pow_smul_top_eq_ker_eval fg, Ideal.smul_top_eq_map]
    rfl
  have v : ∀ N x, AdicCompletion.eval I L N (ρ x) = Submodule.Quotient.mk x := fun N x => rfl
  refine ⟨Λ, inferInstance, ρ, RingHom.flat_algebraMap_iff.2 inferInstance, e ▸ c2, fun N x => ?_, fun N x => ?_, u⟩
  · obtain ⟨x', h⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I L N x)
    exact ⟨x', by rw [k, map_sub, v, h, sub_self]⟩
  · rw [k, v, Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top]

end MumfordTateTateForms.LG.LevelRing.S
