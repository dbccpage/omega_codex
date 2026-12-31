import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.GenerationVanishing

namespace ArthurParameters.Spectator.Round.Plane

open Function Module Filter Line Matrix

variable {k K ι : Type} [Field k] [CommRing K] [Algebra k K] {c d : ℕ} {P : Plane k K c} {i : Chart} {x z : K} {L M N : P.Line}

variable (P) in
theorem eventually_van : ∀ᶠ j : ℤ in atTop, ∀ m : ℤ, (j • P.h₁ + m • P.h₂).Van := by
  filter_upwards [eventually_forall_ge_atTop.2 P.large_w] with j large m x h
  obtain ⟨n, h⟩ := (tendsto_natCast_atTop_atTop.eventually (clear_E h)).exists
  obtain ⟨z, hz, e⟩ := large_pow (F := (P.S · m)) w_up (fun _ _ l _ h => P.mono h) (large · · m) n n _ h
  refine ⟨z, mem_E.2 fun β => ?_, mem_E.2 fun β => ?_⟩ <;> rw [twist_on]
  · simpa using P.mem_O (i := (.fin, β)) (a := 0) (b := 0) (j := j) (m := m) hz (by ok) (by cases β <;> ok)
  · simpa [smul_sub] using P.mem_O (i := (.inf, β)) (a := -n) (b := 0) (j := j) (m := m) e (by ok) (by cases β <;> ok)

variable (P) in
noncomputable def ring (i : Chart) : Subalgebra k K := ((0 : P.Line) i).toSubalgebra one_mem fun _ _ a b => mul_mem a b

theorem exists_finite_of (A : Subalgebra k K) (v : Fin 2 → A) (T : Finset K) (u : Kˣ)
    (H : ∀ W : Submodule k K, (T : Set K) ⊆ W → (∀ i, ∀ n : ℕ, ∀ x ∈ W, (v i).1 ^ n * x ∈ W) → ∀ x ∈ A, u * x ∈ W) : ∃ φ : MvPolynomial (Fin 2) k →+* A, φ.Finite := by
  let φ := MvPolynomial.aeval (R := k) v
  have hv (i) : ∃ b, φ b = v i := ⟨.X i, MvPolynomial.aeval_X ..⟩
  suffices ∀ (B : Type) [CommRing B] [Algebra k B] [IsNoetherianRing B] (φ : B →ₐ[k] A), (∀ i, ∃ b, φ b = v i) → φ.toRingHom.Finite from ⟨_, this _ φ hv⟩
  intro B _ _ _ φ hv
  let _ := φ.toRingHom.toAlgebra
  let _ := (A.val.comp φ).toRingHom.toAlgebra
  have : IsScalarTower k B K := .of_algebraMap_eq fun c => ((A.val.comp φ).commutes c).symm
  let W := Submodule.span B (T : Set K)
  have mem := H (W.restrictScalars k) Submodule.subset_span fun i n x m =>
    let ⟨b, e⟩ := hv i; by simpa [e] using (show (φ (b ^ n)).1 * x ∈ W from W.smul_mem (b ^ n) m)
  let f : A →ₗ[B] W :=
    { toFun x := ⟨u * x, mem x x.2⟩
      map_add' x y := Subtype.ext (mul_add u.1 x y)
      map_smul' b x := Subtype.ext (mul_left_comm u.1 (φ b) x) }
  exact Module.Finite.of_injective f fun _ _ e => Subtype.ext (u.isUnit.mul_right_injective congr(($e).1))

theorem exists_finite (h₁ : i.1 ≠ .both) (h₂ : i.2 ≠ .both) : ∃ φ : MvPolynomial (Fin 2) k →+* P.ring i, φ.Finite := by
  obtain ⟨α, β⟩ := i
  have o (α : Side) : α.Ok (1 - α.gen 2) 0 0 := by cases α <;> simp
  have hw : (P.w ^ (1 - α.gen 2)).1 ∈ (0 : P.Line) (α, β) := Line.cast (w_on (o α))
  have hy : (P.y ^ (1 - β.gen 2)).1 ∈ (0 : P.Line) (α, β) := Line.cast (y_on (o β))
  obtain ⟨j, van⟩ := P.eventually_van.exists
  obtain ⟨T, hT⟩ := Module.Finite.iff_fg.1 (inferInstance : Module.Finite k ((c + 1 : ℤ) • P.h₂ + (j + 1) • P.h₁).Γ)
  refine exists_finite_of _ ![⟨_, hw⟩, ⟨_, hy⟩] T (P.w ^ α.gen (j + 1) * P.y ^ β.gen (c + 1)) fun W sub H x (m : x ∈ (0 : P.Line) _) => ?_
  have stable {α : Side} (n : α ≠ .both) {u : Kˣ} (H : ∀ n : ℕ, ∀ x ∈ W, (u ^ (1 - α.gen 2)).1 ^ n * x ∈ W) (a x) (o : α.Ok a 0 0) (m : x ∈ W) : u ^ a • x ∈ W := by
    rw [show a = (1 - α.gen 2) * a.natAbs by cases α <;> simp only [Side.gen, Side.Ok, ne_eq, not_true] at n o ⊢ <;> omega, _root_.zpow_mul, zpow_natCast]
    exact H _ x m
  have one := ((c + 1 : ℤ) • P.h₂).pencil.generated (α := α) (j := j) ((van (c + 1)).cast (add_comm ..)) (hT.ge.trans (Submodule.span_le.2 sub)) (stable h₁ (H 0))
  have o (α : Side) (j) : α.Ok (α.gen j) 0 j := by cases α <;> simp
  exact (((j + 1) • P.h₁).pencil₂ α).generated (α := β) (j := c) ((relGen₁ (j + 1)).rel rfl α) (by rw [add_comm]; exact one) (stable h₂ (H 1))
    (mul_mem (mul_mem (w_on (o α (j + 1))) (y_on (o β (c + 1))) rfl) m)

theorem height_le (h₁ : i.1 ≠ .both) (h₂ : i.2 ≠ .both) (p : PrimeSpectrum (P.ring i)) : Order.height p ≤ 2 := by
  obtain ⟨φ, h⟩ := P.exists_finite h₁ h₂
  let _ := φ.toAlgebra
  have : Module.Finite _ _ := h
  have := (Order.height_le_krullDim p).trans <| Order.krullDim_le_of_strictMono (PrimeSpectrum.comap φ) fun p _ l =>
    Ideal.IsIntegral.under_lt_under (R := MvPolynomial (Fin 2) k) (I := p.asIdeal) l
  exact WithBot.coe_le_coe.1 (this.trans (show ringKrullDim (MvPolynomial (Fin 2) k) ≤ _ by simp))

theorem noetherian (h₁ : i.1 ≠ .both) (h₂ : i.2 ≠ .both) : IsNoetherianRing (P.ring i) :=
  let ⟨φ, h⟩ := P.exists_finite h₁ h₂
  let _ := φ.toAlgebra
  have : Module.Finite _ _ := h
  .of_finite (MvPolynomial (Fin 2) k) _

def Line.zeros (L : P.Line) (s : K) (i : Chart) : Ideal (P.ring i) where
  carrier := {r | ∃ σ ∈ (-L) i, s * σ = r}
  zero_mem' := ⟨0, zero_mem _, mul_zero _⟩
  add_mem' := fun ⟨_, a, e⟩ ⟨_, b, f⟩ => ⟨_, add_mem a b, by simp [mul_add, e, f]⟩
  smul_mem' := fun r _ ⟨_, a, e⟩ => ⟨_, mul_mem (r.2 : _ ∈ (0 : P.Line) i) a, by simp [mul_left_comm s, e]⟩

def Codim (d : ℕ) (J : ∀ i, Ideal (P.ring i)) : Prop := ∀ i : Chart, i.1 ≠ .both → i.2 ≠ .both → ∀ p : PrimeSpectrum _, J i ≤ p.asIdeal → d ≤ Order.height p

theorem Codim.step {J J' : ∀ i, Ideal (P.ring i)} (h : Codim d J) (H : ∀ i : Chart, i.1 ≠ .both → i.2 ≠ .both → ∀ p ∈ (J i).minimalPrimes, ¬J' i ≤ p) :
    Codim (d + 1) (J ⊔ J') := fun i a b p l => by
  obtain ⟨q, m, le⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans l)
  refine le_trans ?_ (Order.height_add_one_le (show ⟨q, m.1.1⟩ < p from lt_of_le_not_ge le fun e => H i a b q m ((le_sup_right.trans l).trans e)))
  push_cast
  exact add_le_add (h i a b ⟨q, m.1.1⟩ m.1.2) le_rfl

theorem codim_zero : Codim (P := P) 0 ⊥ := by simp [Codim]

theorem codim_unit {j : ℤ} (h : x ∈ P.S j j) (u : IsUnit x) : Codim 1 ((j • P.h₁ + j • P.h₂).zeros x) :=
  bot_sup_eq (Line.zeros (P := P) _ x) ▸ codim_zero.step fun (α, β) _ _ p m l => by
    have o (α : Side) : α.Ok (-α.gen j) j 0 := by cases α <;> simp
    have t : _ ∈ (-(j • P.h₁ + j • P.h₂)) (α, β) := mul_mem (w_on (o α)) (y_on (o β))
    refine notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (l (x := ⟨_, (mul_mem (mem_Γ.1 (S_le_Γ h rfl) _) t : _ ∈ (0 : P.Line) _)⟩) ⟨_, t, rfl⟩) m ?_
    exact mem_nonZeroDivisors_of_injective (f := (P.ring _).val) Subtype.val_injective (u.mul (.mul (Units.isUnit _) (Units.isUnit _))).mem_nonZeroDivisors

structure Spans [Fintype ι] (g : ι → P.Line) (s : ι → K) : Prop where
  mem (a) : s a ∈ (g a).Γ
  one (i : Chart) : ∃ σ : ι → K, (∀ a, σ a ∈ (-g a) i) ∧ s ⬝ᵥ σ = 1

section
variable [Infinite k]

theorem Codim.exists {J : ∀ i, Ideal (P.ring i)} (h : Codim d J) (g : L.Gen) : ∃ s ∈ L.Γ, Codim (d + 1) (J ⊔ L.zeros s) := by
  let T := Σ i : {i : Chart // i.1 ≠ .both ∧ i.2 ≠ .both}, (J i).minimalPrimes
  have (i : {i : Chart // i.1 ≠ .both ∧ i.2 ≠ .both}) : Finite (J i).minimalPrimes :=
    have := P.noetherian i.2.1 i.2.2; Ideal.finite_minimalPrimes_of_isNoetherianRing _ (J i)
  obtain ⟨s, H⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun t : T => ((t.2.1.restrictScalars k).map (P.ring t.1).val.toLinearMap / (-L) t.1).comap L.Γ.subtype) fun t e => by
      obtain ⟨r, m, e⟩ := Submodule.le_div_iff_mul_le.1 (Submodule.comap_subtype_eq_top.1 e) (g _)
      obtain rfl : r = 1 := Subtype.ext e
      exact t.2.2.1.1.one_notMem m
  exact ⟨s, s.2, h.step fun i a b p m l => H ⟨⟨i, a, b⟩, p, m⟩ fun σ hσ =>
    ⟨⟨_, (mul_mem (mem_Γ.1 s.2 i) hσ : _ ∈ (0 : P.Line) i)⟩, l ⟨σ, hσ, rfl⟩, rfl⟩⟩

theorem Codim.spans (h : Codim 1 (L.zeros x)) (hx : x ∈ L.Γ) (a : M.Gen) (b : N.Gen) : ∃ s t, Spans ![L, M, N] ![x, s, t] := by
  obtain ⟨s, hs, h⟩ := h.exists a
  obtain ⟨t, ht, h⟩ := h.exists b
  refine ⟨s, t, fun a => by fin_cases a <;> assumption, fun i' => ?_⟩
  obtain ⟨i, a, b, l⟩ : ∃ i : Chart, i.1 ≠ .both ∧ i.2 ≠ .both ∧ (i.1 = i'.1 ∨ i'.1 = .both) ∧ (i.2 = i'.2 ∨ i'.2 = .both) := by revert i'; decide
  have : 1 ∈ L.zeros x i ⊔ M.zeros s i ⊔ N.zeros t i := (Ideal.eq_top_iff_one _).1 <| by_contra fun n =>
    let ⟨p, m, l⟩ := Ideal.exists_le_maximal _ n
    absurd ((h i a b ⟨p, m.isPrime⟩ l).trans (height_le a b _)) (by decide)
  simp only [Submodule.mem_sup] at this
  obtain ⟨_, ⟨_, ⟨u, hu, e₁⟩, _, ⟨v, hv, e₂⟩, rfl⟩, _, ⟨w, hw, e₃⟩, e⟩ := this
  exact ⟨![u, v, w], fun a => res (i := i) (by fin_cases a <;> assumption) l, by simpa [e₁, e₂, e₃, add_assoc] using congr(($e).1)⟩

theorem exists_spans (g : L.Gen) (a : M.Gen) (b : N.Gen) : ∃ s, Spans ![L, M, N] s :=
  let ⟨x, hx, h⟩ := codim_zero.exists g
  let ⟨_, _, h⟩ := (bot_sup_eq (L.zeros x) ▸ h).spans hx a b
  ⟨_, h⟩

end

section
variable (g : Fin 3 → P.Line) (s : Fin 3 → K) (L : P.Line) (A : P.Line → Submodule k K)

def Exact₀ : Prop := ∀ x ∈ A L, ∃ v : Fin 3 → K, (∀ a, v a ∈ A (L - g a)) ∧ s ⬝ᵥ v = x

def Exact₁ : Prop := ∀ v : Fin 3 → K, (∀ a, v a ∈ A (L - g a)) → s ⬝ᵥ v = 0 → ∃ u : Fin 3 → K, (∀ a, u a ∈ A (L - g 0 - g 1 - g 2 + g a)) ∧ s ⨯₃ u = v

end

variable {I : Ideal K}

def Line.within (L : P.Line) (I : Ideal K) (i : Chart) : Submodule k K := L i ⊓ I.restrictScalars k

theorem mul_within (hx : x ∈ L i) (hz : z ∈ M.within I i) (e : L + M = N := by lines) : x * z ∈ N.within I i := ⟨mul_mem hx hz.1 e, I.mul_mem_left _ hz.2⟩

theorem within_mul (hx : x ∈ L.within I i) (hz : z ∈ M i) (e : L + M = N := by lines) : x * z ∈ N.within I i := ⟨mul_mem hx.1 hz e, I.mul_mem_right _ hx.2⟩

theorem cross_eq (u v : Fin 3 → K) (a) : (u ⨯₃ v) a = u (a + 1) * v (a + 2) - u (a + 2) * v (a + 1) := by fin_cases a <;> rfl

theorem sub_three (L : P.Line) (g : Fin 3 → P.Line) (a) : L - g 0 - g 1 - g 2 = L - g a - g (a + 1) - g (a + 2) := by
  match a with | 0 | 1 | 2 => simp only [Fin.reduceAdd] <;> abel

namespace Spans

variable {g : Fin 3 → P.Line} {s : Fin 3 → K} (h : Spans g s)

include h

theorem exact₀ (L : P.Line) (i) : Exact₀ g s L (·.within I i) := fun x m =>
  let ⟨σ, hσ, e⟩ := h.one i; ⟨x • σ, fun a => within_mul m (hσ a), by simp [e]⟩

theorem exact₁ (L : P.Line) (i) : Exact₁ g s L (·.within I i) := fun v m z => by
  obtain ⟨σ, hσ, e⟩ := h.one i
  have : s ⨯₃ (v ⨯₃ σ) = v := (cross_cross_eq_smul_sub_smul' s v σ).trans (by simp only [e, (dotProduct_comm v s).trans z, one_smul, zero_smul, sub_zero])
  refine ⟨_, fun a => ?_, this⟩
  simp only [cross_eq, sub_three L g a]
  exact Submodule.sub_mem _ (within_mul (m (a + 1)) (hσ (a + 2))) (within_mul (m (a + 2)) (hσ (a + 1)))

theorem cross_mem {u : Fin 3 → K} (m : ∀ a, u a ∈ (L - g 0 - g 1 - g 2 + g a).within I i) (a) : (s ⨯₃ u) a ∈ (L - g a).within I i := by
  have H (a) := mem_Γ.1 (h.mem a) i
  rw [sub_three L g a] at m
  rw [cross_eq]
  exact sub_mem (mul_within (H _) (m _)) (mul_within (H _) (m _))

theorem exact₁_E {α} (r : Glues fun β => (L - g 0 - g 1 - g 2).within I (α, β)) : Exact₁ g s L fun L => sec fun β => L.within I (α, β) := fun v m z => by
  obtain ⟨u, hu, e⟩ := h.exact₁ L (α, .fin) v (fun a => (m a).1) z
  obtain ⟨u', hu', e'⟩ := h.exact₁ L (α, .inf) v (fun a => (m a).2) z
  obtain ⟨σ, hσ, one⟩ := h.one (α, .both)
  have eq := cross_cross_eq_smul_sub_smul' σ s (u - u')
  rw [map_sub, e, e', sub_self, map_zero, one, one_smul] at eq
  have both {L : P.Line} {β x} (h : x ∈ L.within I (α, β)) : x ∈ L.within I (α, .both) := ⟨res h.1 ⟨le_rfl, Side.le_both _⟩, h.2⟩
  obtain ⟨t, f, l⟩ := r (σ ⬝ᵥ (u - u')) <| sum_mem fun a _ => mul_within (hσ a) (sub_mem (both (hu a)) (both (hu' a)))
  refine ⟨u - t • s, fun a => ⟨sub_mem (hu a) (within_mul f (mem_Γ.1 (h.mem a) _)), ?_⟩, by simp [e]⟩
  refine Set.mem_of_eq_of_mem ?_ (add_mem (hu' a) (within_mul l (mem_Γ.1 (h.mem a) _)))
  replace eq := congrFun eq a
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at eq ⊢
  linear_combination eq

omit h in
theorem glue {A : P.Line → Side → Submodule k K} (le : ∀ {L α x}, x ∈ A L α → x ∈ A L .both)
    (cross : ∀ α (u : Fin 3 → K), (∀ a, u a ∈ A (L - g 0 - g 1 - g 2 + g a) α) → ∀ a, (s ⨯₃ u) a ∈ A (L - g a) α) (h₀ : ∀ α, Exact₀ g s L (A · α))
    (h₁ : Exact₁ g s L (A · .both)) (van : ∀ a, Glues (A (L - g 0 - g 1 - g 2 + g a))) : Exact₀ g s L fun L => sec (A L) := fun x m => by
  obtain ⟨v, hv, e⟩ := h₀ _ x m.1
  obtain ⟨v', hv', e'⟩ := h₀ _ x m.2
  obtain ⟨u, hu, eq⟩ := h₁ (v - v') (fun a => sub_mem (le (hv a)) (le (hv' a))) (by simp [e, e'])
  choose t f l using fun a => van a _ (hu a)
  refine ⟨v - s ⨯₃ t, fun a => ⟨sub_mem (hv a) (cross _ t f a), ?_⟩, by simp [e]⟩
  simpa [eq, ← add_sub_assoc] using add_mem (hv' a) (cross _ (u - t) l a)

theorem exact₀_within {α} (r' : ∀ a, Glues fun β => (L - g 0 - g 1 - g 2 + g a).within I (α, β)) :
    Exact₀ g s L fun L => sec fun β => L.within I (α, β) :=
  glue (A := fun L β => L.within I (α, β)) (fun h => ⟨res h.1 ⟨le_rfl, Side.le_both _⟩, h.2⟩) (fun _ _ => h.cross_mem) (fun _ => h.exact₀ _ _) (h.exact₁ _ _) r'

theorem exact₀_inf (r : ∀ α, Glues fun β => (L - g 0 - g 1 - g 2).within I (α, β)) (r' : ∀ a α, Glues fun β => (L - g 0 - g 1 - g 2 + g a).within I (α, β))
    (v : ∀ a, Glues fun α => (L - g 0 - g 1 - g 2 + g a).E α ⊓ I.restrictScalars k) : Exact₀ g s L (·.Γ ⊓ I.restrictScalars k) := by
  have e (M : Side → Submodule k K) : sec M ⊓ I.restrictScalars k = sec (M · ⊓ I.restrictScalars k) := inf_inf_distrib_right ..
  simp only [Γ, E, e] at v ⊢
  exact glue (A := fun L α => sec fun β => L.within I (α, β)) (fun m => ⟨⟨res m.1.1 ⟨Side.le_both _, le_rfl⟩, m.1.2⟩, res m.2.1 ⟨Side.le_both _, le_rfl⟩, m.2.2⟩)
    (fun _ _ m a => ⟨h.cross_mem (fun a => (m a).1) a, h.cross_mem (fun a => (m a).2) a⟩) (fun α => h.exact₀_within (r' · α)) (h.exact₁_E (r _)) v

theorem exact₀_E (r' : ∀ a, (L - g 0 - g 1 - g 2 + g a).Rel) (α) : Exact₀ g s L (·.E α) := by
  have := h.exact₀_within (L := L) (I := ⊤) (α := α)
  simp only [Line.within, Submodule.restrictScalars_top, inf_top_eq] at this
  exact this (r' · α)

theorem exact₀_Γ (r : (L - g 0 - g 1 - g 2).Rel) (r' : ∀ a, (L - g 0 - g 1 - g 2 + g a).Rel) (v : ∀ a, (L - g 0 - g 1 - g 2 + g a).Van) : Exact₀ g s L Γ := by
  have := h.exact₀_inf (L := L) (I := ⊤)
  simp only [Line.within, Submodule.restrictScalars_top, inf_top_eq] at this
  exact this r r' v

end Spans

namespace Line

variable [Infinite k]

theorem Gen.spans (g : L.Gen) : ∃ s : Fin 3 → K, Spans (fun _ => L) s :=
  (exists_spans g g g).imp fun _ h => by convert h with a; fin_cases a <;> rfl

theorem Van.add (v : M.Van) (g : L.Gen) (r : (M - L - L - (c : ℤ) • P.h₂).RelGen) (e : M + L = N := by lines) : N.Van := fun x m => by
  subst e
  obtain ⟨s, h⟩ := g.spans
  obtain ⟨u, hu, rfl⟩ := h.exact₀_E (L := M + L) (fun _ => (r.add g.relGen rfl).rel) _ x m
  simp only [add_sub_cancel_right] at hu
  choose t f l using fun a => v _ (hu a)
  exact ⟨s ⬝ᵥ t, sum_mem fun a _ => mul_E (Γ_le_E (h.mem a)) (f a), dotProduct_sub s u t ▸ sum_mem fun a _ => mul_E (Γ_le_E (h.mem a)) (l a)⟩

theorem exists_van (L : P.Line) : ∃ n : ℤ, ∀ j ≥ n, ∀ m ≥ n, (L + j • P.h₁ + m • P.h₂).Van := by
  obtain ⟨n, g, g', v, l⟩ := (L.eventually_gen.and ((-L).eventually_gen.and (P.eventually_van.and (eventually_ge_atTop 0)))).exists
  exact ⟨5 * n + c, fun j _ m _ => ((v (m - n)).add g ((g'.smul 2).relGen.mono (-3 * n) (m - 5 * n - c)) rfl).mono (j - 2 * n)⟩

theorem eventually_van (L : P.Line) : ∀ᶠ j : ℤ in atTop, (L + j • P.h₁).Van := by
  obtain ⟨n, h⟩ := L.exists_van
  obtain ⟨j, h⟩ := ((h n le_rfl _ (le_max_left n 0)).eventually (L := L + n • P.h₁) fun α x m =>
    mul_one x ▸ mul_E m (Γ_le_E (S_le_Γ (P.one le_rfl (le_max_right n 0)) rfl))).exists
  exact eventually_atTop.2 ⟨n + j, fun i _ => h.mono (i - n - j)⟩

end Line

theorem Spans.eventually [Infinite k] {g : Fin 3 → P.Line} {s : Fin 3 → K} (h : Spans g s) : ∃ n : ℤ, ∀ j ≥ n, ∀ m ≥ n, Exact₀ g s (j • P.h₁ + m • P.h₂) Γ := by
  have (L : P.Line) : ∀ᶠ x : ℤ × ℤ in atTop, (L + x.1 • P.h₁ + x.2 • P.h₂).Rel ∧ (L + x.1 • P.h₁ + x.2 • P.h₂).Van := by
    obtain ⟨n, v⟩ := L.exists_van
    obtain ⟨l, g⟩ := L.eventually_gen.exists
    exact eventually_atTop_prod_self.2 ⟨max n (l + c), fun j m _ _ => ⟨(g.relGen.mono (j - l) (m - l - c) (by omega) rfl).rel, v j (by omega) m (by omega)⟩⟩
  obtain ⟨n, H⟩ := eventually_atTop_prod_self.1 ((this (-g 0 - g 1 - g 2)).and (eventually_all.2 fun a => this (-g 0 - g 1 - g 2 + g a)))
  exact ⟨n, fun j a m b => h.exact₀_Γ (H j m a b).1.1.cast (fun i => ((H j m a b).2 i).1.cast) fun i => ((H j m a b).2 i).2.cast⟩

end ArthurParameters.Spectator.Round.Plane
