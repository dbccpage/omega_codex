import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.SemilinearStatements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
noncomputable section
variable {G : Type} [Group G] {S : Type} [CommRing S] {W : Subgroup G} {θ : G →* (S ≃+* S)}

def inducedSemilinearModule (κ : W →* Sˣ) (n : ℕ) : Submodule S (G → Fin n → S) where
  carrier := {f : G → Fin n → S | ∀ (w : W) (g : G) (i : Fin n), (κ w : S) * f (w * g) i = f g i}
  add_mem' := fun {a b} ha hb w g i => by
    simp only [Pi.add_apply]
    rw [mul_add, ha w g i, hb w g i]
  zero_mem' := fun w g i => by simp
  smul_mem' := fun c a ha w g i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm, ha w g i]

variable {κ : W →* Sˣ}

theorem ringAutAction_mul_apply (θ : G →* (S ≃+* S)) (a b : G) (x : S) : θ (a * b) x = θ a (θ b x) := by
  rw [map_mul]
  rfl

def inducedSemilinearAction (hc : Cro W θ κ) (n : ℕ) : G →* AddMonoid.End (inducedSemilinearModule κ n) where
  toFun y := AddMonoidHom.mk' (fun f : inducedSemilinearModule κ n => ⟨fun g i => θ y (f.1 (y⁻¹ * g) i), fun w g i => by
      have hw : y⁻¹ * (w : G) * y⁻¹⁻¹ ∈ W := hc.1.conj_mem _ w.2 _
      have h1 := hc.2.2 y ⟨_, hw⟩ w (by simp [mul_assoc])
      have h2 := f.2 ⟨_, hw⟩ (y⁻¹ * g) i
      have h3 : y⁻¹ * (w : G) * y⁻¹⁻¹ * (y⁻¹ * g) = y⁻¹ * (w * g) := by simp [mul_assoc]
      change (κ w : S) * θ y (f.1 (y⁻¹ * (w * g)) i) = θ y (f.1 (y⁻¹ * g) i)
      rw [← h2, map_mul, h1]
      exact congrArg (fun x : G => (κ w : S) * θ y (f.1 x i)) h3.symm⟩)
    (fun a b => Subtype.ext (funext fun g => funext fun i => map_add (θ y) _ _))
  map_one' := AddMonoidHom.ext fun f => Subtype.ext (funext fun g => funext fun i => by
    change θ 1 (f.1 (1⁻¹ * g) i) = f.1 g i
    rw [map_one, inv_one, one_mul]
    rfl)
  map_mul' a b := AddMonoidHom.ext fun f => Subtype.ext (funext fun g => funext fun i => by
    change θ (a * b) (f.1 ((a * b)⁻¹ * g) i) = θ a (θ b (f.1 (b⁻¹ * (a⁻¹ * g)) i))
    rw [ringAutAction_mul_apply, mul_inv_rev, mul_assoc])

theorem tau_semilinear (hc : Cro W θ κ) (n : ℕ) : IsSemilinearAction₂ W θ κ (inducedSemilinearAction hc n) := by
  refine ⟨fun y a f => Subtype.ext (funext fun g => funext fun i => map_mul (θ y) _ _),
    fun w f => Subtype.ext (funext fun g => funext fun i => ?_)⟩
  change θ w (f.1 ((w : G)⁻¹ * g) i) = (κ w : S) * f.1 g i
  rw [hc.2.1 w w.2, ← f.2 w ((w : G)⁻¹ * g) i, mul_inv_cancel_left]
  rfl

def inducedModuleCosetEval (κ : W →* Sˣ) (n : ℕ) : inducedSemilinearModule κ n →ₗ[S] ((G ⧸ W) × Fin n → S) where
  toFun f x := f.1 x.1.out x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mul_inv_mem_of_normal_of_mk_eq (hn : W.Normal) {g g' : G} (h : (g : G ⧸ W) = g') : g' * g⁻¹ ∈ W :=
  hn.mem_comm (QuotientGroup.eq.1 h)

theorem inducedModuleCosetEval_bijective (hn : W.Normal) (n : ℕ) : Function.Bijective (inducedModuleCosetEval κ n) := by
  have hr : ∀ g : G, (g : G ⧸ W).out * g⁻¹ ∈ W := fun g => mul_inv_mem_of_normal_of_mk_eq hn (QuotientGroup.out_eq' _).symm
  constructor
  · rw [injective_iff_map_eq_zero]
    intro f hf
    refine Subtype.ext (funext fun g => funext fun i => ?_)
    have h1 := f.2 ⟨_, hr g⟩ g i
    have h2 : f.1 (g : G ⧸ W).out i = 0 := congrFun hf ((g : G ⧸ W), i)
    rw [inv_mul_cancel_right, h2, mul_zero] at h1
    exact h1.symm
  · intro a
    refine ⟨⟨fun g i => (κ ⟨_, hr g⟩ : S) * a ((g : G ⧸ W), i), fun w g i => ?_⟩, funext fun x => ?_⟩
    · have e : (((w : G) * g : G) : G ⧸ W) = g :=
        QuotientGroup.eq.2 (hn.mem_comm (by simpa using w.2))
      have e2 : (⟨_, hr g⟩ : W) = ⟨_, hr (w * g)⟩ * w := Subtype.ext (by simp [e, mul_assoc])
      change (κ w : S) * ((κ ⟨_, hr (w * g)⟩ : S) * a ((((w : G) * g : G) : G ⧸ W), i)) =
        (κ ⟨_, hr g⟩ : S) * a ((g : G ⧸ W), i)
      rw [e2, map_mul, Units.val_mul, congrArg (fun q : G ⧸ W => a (q, i)) e]
      ring
    · have e2 : (⟨_, hr x.1.out⟩ : W) = 1 := Subtype.ext (by simp)
      change (κ ⟨_, hr x.1.out⟩ : S) * a ((x.1.out : G ⧸ W), x.2) = a x
      rw [e2, map_one, Units.val_one, one_mul, QuotientGroup.out_eq']

theorem exists_equivariant_surjective_from_induced (hc : Cro W θ κ) (hi : W.index ≠ 0) (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M]
    (τ : G →* AddMonoid.End M) (hτ : IsSemilinearAction₂ W θ κ τ) :
    ∃ (n : ℕ) (Φ : inducedSemilinearModule κ n →ₗ[S] M), Function.Surjective Φ ∧
      ∀ (y : G) (f : inducedSemilinearModule κ n), Φ (inducedSemilinearAction hc n y f) = τ y (Φ f) := by
  classical
  haveI := hc.1
  haveI : Finite (G ⧸ W) := Nat.finite_of_card_ne_zero hi
  letI := Fintype.ofFinite (G ⧸ W)
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := S) (M := M)
  have tm : ∀ (a b : G) (x : M), τ (a * b) x = τ a (τ b x) := fun a b x => by
    rw [map_mul]
    rfl
  let s : inducedSemilinearModule κ n → G → M := fun f g => ∑ i : Fin n, f.1 g i • τ g (m i)
  have hs : ∀ (f : inducedSemilinearModule κ n) (g g' : G), (g : G ⧸ W) = g' → s f g' = s f g := by
    intro f g g' h
    obtain ⟨w, rfl⟩ : ∃ w : W, g' = w * g := ⟨⟨_, mul_inv_mem_of_normal_of_mk_eq hc.1 h⟩, by simp⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tm, hτ.2 w, smul_smul, mul_comm, f.2 w g i]
  let Φ : inducedSemilinearModule κ n →ₗ[S] M :=
    { toFun := fun f => ∑ q : G ⧸ W, s f q.out
      map_add' := fun a b => by
        simp only [s, Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        simp only [s, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  have heq : ∀ (y : G) (f : inducedSemilinearModule κ n), Φ (inducedSemilinearAction hc n y f) = τ y (Φ f) := by
    intro y f
    change ∑ q : G ⧸ W, s (inducedSemilinearAction hc n y f) q.out = τ y (∑ q : G ⧸ W, s f q.out)
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft ((y⁻¹ : G) : G ⧸ W)) _ _ fun q => ?_
    rw [hs f (y⁻¹ * q.out) _ (by simp), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hτ.1, ← tm, mul_inv_cancel_left]
    rfl
  refine ⟨n, Φ, ?_, heq⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hm, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨f, hf⟩ := (inducedModuleCosetEval_bijective (κ := κ) hc.1 n).2 (Pi.single ((1 : G ⧸ W), i) 1)
  have hv : ∀ (q : G ⧸ W) (j : Fin n), f.1 q.out j = if q = 1 then if j = i then 1 else 0 else 0 := by
    intro q j
    have h1 : f.1 q.out j = _ := congrFun hf (q, j)
    rw [h1, Pi.single_apply]
    simp only [Prod.mk.injEq, ite_and]
  have h2 : Φ f = τ (1 : G ⧸ W).out (m i) := by
    change ∑ q : G ⧸ W, ∑ j : Fin n, f.1 q.out j • τ q.out (m j) = _
    rw [Finset.sum_eq_single (1 : G ⧸ W) (fun q _ hq => by simp [hv, hq]) (by simp)]
    simp [hv]
  refine ⟨inducedSemilinearAction hc n ((1 : G ⧸ W).out)⁻¹ f, ?_⟩
  rw [heq, h2, ← tm, inv_mul_cancel, map_one]
  rfl

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
