import Mathlib
namespace ArtinSoluble.R.Local
variable {p : ℕ} [hp : Fact p.Prime] {Γ W : Type} [Group Γ] [AddCommGroup W]

def toZModRepresentation {R : Type} [Ring R] [Module R W] (p : ℕ) [Module (ZMod p) W] (ρ : Representation R Γ W) :
    Representation (ZMod p) Γ W where
  toFun g := (ρ g).toAddMonoidHom.toZModLinearMap p
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

section
variable [Module (ZMod p) W] (ρ : Representation (ZMod p) Γ W) (N : Subgroup Γ) [hN : N.Normal] [N.FiniteIndex]
  (hNp : ∀ g : Γ, ∃ n, g ^ p ^ n ∈ N)

omit [N.FiniteIndex] in
theorem fixed_smul {w : W} (hw : ∀ n ∈ N, ρ n w = w) (g : Γ) : ∀ n ∈ N, ρ n (ρ g w) = ρ g w := by
  intro n hn
  have := congrArg (ρ g) (hw _ (hN.conj_mem' n hn g))
  simpa using this

include hNp
theorem exists_fixed (T : Submodule (ZMod p) W) (hT : ∀ g, ∀ w ∈ T, ρ g w ∈ T) {w : W} (hwT : w ∈ T) (h0 : w ≠ 0)
    (hw : ∀ n ∈ N, ρ n w = w) : ∃ a ∈ T, a ≠ 0 ∧ ∀ g, ρ g a = a := by
  let A := Submodule.span (ZMod p) (Set.range fun g => ρ g w)
  have hfin : (Set.range fun g => ρ g w).Finite := by
    refine (Set.finite_range fun g : Γ ⧸ N => ρ g.out w).subset ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
    exact ⟨g, by simp [hn, hw n n.2]⟩
  have : Module.Finite (ZMod p) A := Module.Finite.span_of_finite _ hfin
  have : Finite A := Module.finite_of_finite (ZMod p)
  have hA : ∀ g, A ≤ A.comap (ρ g) := fun g => Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, by simp⟩)
  have hAT : A ≤ T := Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact hT h w hwT)
  have hAN : ∀ n ∈ N, A ≤ LinearMap.eqLocus (ρ n) LinearMap.id := fun n hn => Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩; exact fixed_smul ρ N hw h n hn)
  letI : MulAction Γ A :=
    { smul g a := ⟨ρ g a, hA g a.2⟩
      one_smul a := Subtype.ext (show ρ 1 a = a by simp)
      mul_smul g h a := Subtype.ext (show ρ (g * h) a = ρ g (ρ h a) by simp) }
  let P := (MulAction.toPermHom Γ A).range
  have hP : IsPGroup p P := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨n, hn⟩ := hNp g
    refine ⟨n, Subtype.ext ?_⟩
    change MulAction.toPermHom Γ A g ^ p ^ n = 1
    rw [← map_pow]; ext a; exact hAN _ hn a.2
  have hd : p ∣ Nat.card A := by
    let a : A := ⟨w, Submodule.subset_span ⟨1, by simp⟩⟩
    have : addOrderOf a = p := addOrderOf_eq_prime (ZModModule.char_nsmul_eq_zero p a)
      fun h => h0 (congrArg Subtype.val h)
    exact (dvd_of_eq this.symm).trans (addOrderOf_dvd_natCard a)
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hd (a := 0) (by
    rintro ⟨_, g, rfl⟩; exact Subtype.ext (map_zero (ρ g)))
  exact ⟨b, hAT b.2, fun h => hb0 (Subtype.ext h.symm), fun g => congrArg Subtype.val (hb ⟨_, g, rfl⟩)⟩

theorem unipotent_induction (S : Submodule (ZMod p) W) (hS : ∀ g, ∀ w ∈ S, ρ g w ∈ S)
    (step : ∀ w, (∀ n ∈ N, ρ n w = w) → (∀ g, ρ g w - w ∈ S) → w ∈ S) {w : W} (hw : ∀ n ∈ N, ρ n w = w) :
    w ∈ S := by
  by_contra h
  let F : Submodule (ZMod p) W := ⨅ n ∈ N, LinearMap.eqLocus (ρ n) LinearMap.id
  have hF : ∀ w, w ∈ F ↔ ∀ n ∈ N, ρ n w = w := by simp [F]
  obtain ⟨_, ⟨a, ha, rfl⟩, h0, hf⟩ := exists_fixed (ρ.quotient S hS) N hNp (F.map S.mkQ)
    (by rintro g _ ⟨a, ha, rfl⟩; exact ⟨ρ g a, (hF _).2 (fixed_smul ρ N ((hF _).1 ha) g), rfl⟩)
    (w := S.mkQ w) ⟨w, (hF _).2 hw, rfl⟩ (by simpa using h) (fun n hn => congrArg S.mkQ (hw n hn))
  exact h0 ((Submodule.Quotient.mk_eq_zero S).2 (step a ((hF _).1 ha) fun g => (Submodule.Quotient.eq S).1 (hf g)))

theorem coboundary_subgroup
    (H1 : ∀ x : Γ → W, (∀ a b, x (a * b) = x a + ρ a (x b)) → (∀ n ∈ N, x n = 0) → ∃ q, ∀ g, x g = ρ g q - q)
    (U : Subgroup Γ) (hU : N ≤ U) (x : Γ → W) (hx : ∀ a ∈ U, ∀ b ∈ U, x (a * b) = x a + ρ a (x b))
    (hx0 : ∀ n ∈ N, x n = 0) : ∃ q, ∀ g ∈ U, x g = ρ g q - q := by
  let I := ρ.invariants
  obtain ⟨π, hπ⟩ := I.subtype.exists_leftInverse_of_injective I.ker_subtype
  have hπ' : ∀ a : I, π a = a := fun a => LinearMap.congr_fun hπ a
  let F : Submodule (ZMod p) W := ⨅ n ∈ N, LinearMap.eqLocus (ρ n) LinearMap.id
  have hF : ∀ w, w ∈ F ↔ ∀ n ∈ N, ρ n w = w := by simp [F]
  have hFs : ∀ g, ∀ w ∈ F, ρ g w ∈ F := fun g w h => (hF _).2 (fixed_smul ρ N ((hF _).1 h) g)
  let Φ : W →ₗ[ZMod p] Γ → I := LinearMap.pi fun g => π ∘ₗ ρ g
  have hΦ : ∀ w g, Φ w g = π (ρ g w) := fun _ _ => rfl
  have hΦs : ∀ w g h, Φ (ρ h w) g = Φ w (g * h) := by simp [hΦ]
  let σ : Representation (ZMod p) Γ (Γ → I) :=
    { toFun h := LinearMap.funLeft _ _ (· * h)
      map_one' := by ext; simp
      map_mul' a b := by ext; simp [mul_assoc] }
  have hσ : ∀ h φ g, σ h φ g = φ (g * h) := fun _ _ _ => rfl
  have inj : ∀ w ∈ F, ∀ w' ∈ F, (∀ g, Φ w g = Φ w' g) → w = w' := by
    intro w hw w' hw' e
    by_contra h
    obtain ⟨a, ha, h0, hf⟩ := exists_fixed ρ N hNp (LinearMap.ker Φ)
      (fun g w h => funext fun k => (hΦs w k g).trans (congrFun h _)) (w := w - w')
      (by simp [funext e]) (sub_ne_zero.2 h) ((hF _).1 (sub_mem hw hw'))
    have h1 : π a = 0 := by simpa [hΦ] using congrFun ha 1
    exact h0 (congrArg Subtype.val ((hπ' ⟨a, hf⟩).symm.trans h1))
  have surj : ∀ φ, (∀ n ∈ N, σ n φ = φ) → φ ∈ F.map Φ := by
    intro φ
    refine unipotent_induction σ N hNp _ ?_ ?_
    · rintro g _ ⟨w, hw, rfl⟩; exact ⟨ρ g w, hFs g w hw, funext fun k => hΦs w k g⟩
    · intro φ hφ h
      choose y hy e using h
      have e' : ∀ h g, Φ (y h) g = φ (g * h) - φ g := fun h g => congrFun (e h) g
      have hy0 : ∀ n ∈ N, y n = 0 := fun n hn => inj _ (hy n) _ (zero_mem _) (by simp [e, hφ n hn])
      obtain ⟨q, hq⟩ := H1 y (fun a b => inj _ (hy _) _ (add_mem (hy _) (hFs _ _ (hy _))) (by
        intro g; simp [hΦs, e', mul_assoc])) hy0
      refine ⟨q + (φ 1 - Φ q 1 : I), add_mem ((hF _).2 fun n hn => ?_) ((hF _).2 fun n _ => (φ 1 - Φ q 1).2 n), ?_⟩
      · rw [← sub_eq_zero, ← hq, hy0 n hn]
      · funext g
        have := e' g 1
        simp only [hq, map_sub, Pi.sub_apply, hΦs, one_mul] at this
        rw [map_add, Pi.add_apply, hΦ (φ 1 - Φ q 1 : I), (φ 1 - Φ q 1).2 g, hπ', eq_add_of_sub_eq this]; abel
  let s : Γ → Γ := fun g => (g : Γ ⧸ U).out
  have hs : ∀ g, (s g)⁻¹ * g ∈ U := fun g => QuotientGroup.eq.1 (Quotient.out_eq' _)
  let φ : Γ → I := fun g => Φ (x ((s g)⁻¹ * g)) (s g)
  have hφ : ∀ u ∈ U, ∀ g, φ (g * u) = φ g + Φ (x u) g := by
    intro u hu g
    have : s (g * u) = s g := congrArg Quotient.out (QuotientGroup.mk_mul_of_mem g hu)
    simp only [φ, this]
    rw [← mul_assoc, hx _ (hs g) u hu, map_add, Pi.add_apply, hΦs, mul_inv_cancel_left]
  obtain ⟨q, hq, e⟩ := surj φ fun n hn => funext fun g => by simp [hσ, hφ n (hU hn), hx0 n hn]
  refine ⟨q, fun u hu => inj _ ((hF _).2 fun n hn => ?_) _ (sub_mem (hFs _ _ hq) hq) fun g => ?_⟩
  · have h1 := hx n (hU hn) u hu
    have h2 := hx u hu _ (hU (hN.conj_mem' n hn u))
    rw [hx0 _ (hN.conj_mem' n hn u), mul_assoc, mul_inv_cancel_left, h1, hx0 n hn] at h2
    simpa using h2
  · simp [hΦs, e, hφ u hu]
end
end ArtinSoluble.R.Local
