import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.TateTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Dimension
section

open Module
open PerfectRingCohomology.CrystallineLiftingDimension (count DD)

namespace TotallyRealModularity.H.d
section
variable {F A B V ι : Type} [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup V] [Module F V] (j : A →ₗ[F] B) (T : ι → B →ₗ[F] B)
def WW : Submodule F ((ι → A) × B) where
  carrier := {w | ∀ g, w.2 - T g w.2 = j (w.1 g)}
  add_mem' := fun {x y} hx hy g => by
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, ← hx g, ← hy g]
    abel
  zero_mem' := fun g => by simp
  smul_mem' := fun c x hx g => by
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, map_smul, ← hx g, smul_sub]

theorem finrank_add_le_of_twisted_action [Module.Finite F A] [Module.Finite F V] (Z : Submodule F (ι → A)) [Module.Finite F Z]
    (D : Submodule F B) [Module.Finite F D] (Φ : B →ₗ[F] B) (β : B →ₗ[F] V) (u : ι → A →ₗ[F] A)
    (hZ : ∀ x Y, (∀ g, Y - T g Y = j (x g)) → x ∈ Z) (hD : ∀ Y, (∀ g, T g Y = Y) → Y ∈ D)
    (inj : Function.Injective j) (Tj : ∀ g x, T g (j x) = j (u g x)) (ΦT : ∀ g Y, Φ (T g Y) = T g (Φ Y))
    (Φj : ∀ x, Φ (j x) = j x) (βj : ∀ x, β (j x) = 0)
    (S : ∀ d v, ∃ Y, Φ Y = Y + d ∧ β Y = v ∧
      ∀ g, Φ (Y - T g Y) = Y - T g Y → ∃ x, Y - T g Y = j x) :
    finrank F A + finrank F V ≤ finrank F Z := by
  let κ : WW j T →ₗ[F] (ι → A) := LinearMap.fst _ _ _ ∘ₗ (WW j T).subtype
  let α : WW j T →ₗ[F] WW j T :=
    (LinearMap.prod 0 ((Φ - LinearMap.id) ∘ₗ LinearMap.snd _ _ _ ∘ₗ (WW j T).subtype)).codRestrict _
      fun w g => by
        have h1 := congrArg Φ (w.2 g)
        rw [map_sub, ΦT, Φj, ← w.2 g] at h1
        change Φ w.1.2 - w.1.2 - T g (Φ w.1.2 - w.1.2) = j 0
        rw [map_sub, map_zero, ← sub_eq_zero.2 h1]
        abel
  let β' : WW j T →ₗ[F] V := β ∘ₗ LinearMap.snd _ _ _ ∘ₗ (WW j T).subtype
  have ext : ∀ w : WW j T, w.1.2 = 0 → w = 0 := fun w h => Subtype.ext (Prod.ext
    (funext fun g => inj (by rw [← w.2 g, h]; simp)) h)
  have kd : ∀ w, κ w = 0 → ∀ g, T g w.1.2 = w.1.2 := fun w hw g => by
    have h := w.2 g
    rw [show w.1.1 = 0 from hw, Pi.zero_apply, map_zero, sub_eq_zero] at h
    exact h.symm
  have : Module.Finite F (LinearMap.ker κ) :=
    .of_injective ((LinearMap.snd _ _ _ ∘ₗ (WW j T).subtype ∘ₗ
      (LinearMap.ker κ).subtype).codRestrict D fun w => hD _ (kd w.1 w.2))
      ((injective_iff_map_eq_zero _).2 fun w h => Subtype.ext (ext w.1 (congrArg Subtype.val h)))
  have le : LinearMap.range κ ≤ Z := fun _ ⟨w, e⟩ => e ▸ hZ _ _ w.2
  have := Submodule.finiteDimensional_of_le le
  have : Module.Finite F (WW j T) := by
    have := Module.Finite.equiv κ.quotKerEquivRange.symm
    exact Module.Finite.of_submodule_quotient (LinearMap.ker κ)
  let ψ : A →ₗ[F] WW j T := (LinearMap.prod (LinearMap.pi fun g => LinearMap.id - u g) j).codRestrict _
    fun x g => by
      change j x - T g (j x) = j (x - u g x)
      rw [map_sub, Tj]
  have ψi : Function.Injective ψ := fun x y h => inj (congrArg (fun w => w.1.2) h)
  have e : LinearMap.range ψ ≤ LinearMap.ker (α.prod β') := by
    rintro _ ⟨x, rfl⟩
    exact Prod.ext (ext _ (sub_eq_zero.2 (Φj x))) (βj x)
  have h1 := Submodule.finrank_mono e
  have h2 := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj ψi] at h1
  have := (count κ α β' fun _ => rfl).2.2 fun d v hd => by
    obtain ⟨Y, h1, h2, h3⟩ := S d.1.2 v
    choose x hx using fun g => h3 g (by rw [map_sub, ΦT, h1, map_add, kd d hd]; abel)
    exact ⟨⟨(x, Y), hx⟩, Subtype.ext (Prod.ext hd.symm (sub_eq_of_eq_add' h1)), h2⟩
  omega
end

variable {F A B T G ι V : Type} [Field F] [Ring A] [Ring B] [Ring T] [Algebra F A] [Algebra F B]
  [Algebra F T] [Group G] [AddCommGroup V] [Module F V]
  {H N : Subgroup G} {a : A →ₐ[F] B} {σ : G → B →ₐ[F] B} {r : G → Aˣ} {P : B}
structure TwistedActionSetup (H N : Subgroup G) (a : A →ₐ[F] B) (σ : G → B →ₐ[F] B) (r : G → Aˣ) (P : B) : Prop where
  le : N ≤ H
  nm : ∀ s, ∀ u ∈ N, s⁻¹ * u * s ∈ N
  mul : ∀ g h x, σ (g * h) x = σ g (σ h x)
  σa : ∀ g x, σ g (a x) = a x
  hom : ∀ g ∈ H, ∀ h ∈ H, r (g * h) = r g * r h
  hP : P ∈ DD N a σ r
  lc : ∀ X Y, P * X = P * Y → X = Y
  inj : ∀ x y, a x * P = a y * P → x = y
  col : ∀ X ∈ DD N a σ r, ∃ x, (∀ u ∈ N, σ u x = x) ∧ X = P * x
theorem TwistedActionSetup.act (s : TwistedActionSetup H N a σ r P) {g h} (hg : g ∈ H) (hh : h ∈ H) (Y) :
    a (r (g * h)) * σ (g * h) Y = a (r g) * σ g (a (r h) * σ h Y) := by
  rw [s.hom g hg h hh, s.mul, Units.val_mul, map_mul, map_mul, s.σa, mul_assoc]
theorem TwistedActionSetup.exC (s : TwistedActionSetup H N a σ r P) : ∃ C : G → Bˣ, ∀ g ∈ H, a (r g) * σ g P = P * C g ∧
    (∀ u ∈ N, σ u (C g) = C g ∧ σ u ((C g)⁻¹ : Bˣ) = ((C g)⁻¹ : Bˣ)) ∧ (g ∈ N → C g = 1) ∧
    ∀ h ∈ H, C (g * h) = C g * Units.map (σ g : B →* B) (C h) := by
  have : ∀ g, ∃ x, g ∈ H → (∀ u ∈ N, σ u x = x) ∧ a (r g) * σ g P = P * x := fun g => by
    by_cases hg : g ∈ H
    · refine (s.col (a (r g) * σ g P) fun u hu => ?_).imp fun _ h _ => h
      rw [← s.act (s.le hu) hg, show u * g = g * (g⁻¹ * u * g) by group,
        s.act hg (s.le (s.nm g u hu)), s.hP _ (s.nm g u hu)]
    · exact ⟨0, fun h => (hg h).elim⟩
  choose x hx using this
  have m : ∀ g ∈ H, ∀ h ∈ H, x (g * h) = x g * σ g (x h) := fun g hg h hh => s.lc _ _ (by
    rw [← (hx _ (mul_mem hg hh)).2, s.act hg hh, (hx _ hh).2, map_mul, ← mul_assoc, (hx _ hg).2, mul_assoc])
  have o : ∀ g ∈ N, x g = 1 := fun g hg => s.lc _ _ (by rw [← (hx _ (s.le hg)).2, s.hP g hg, mul_one])
  have : ∀ g, ∃ C : Bˣ, g ∈ H → C = x g := fun g => by
    by_cases hg : g ∈ H
    · refine ⟨⟨x g, σ g (x g⁻¹), ?_, ?_⟩, fun _ => rfl⟩
      · rw [← m g hg _ (inv_mem hg), mul_inv_cancel, o 1 (one_mem _)]
      · have := congrArg (σ g) (m _ (inv_mem hg) g hg)
        rw [inv_mul_cancel, o 1 (one_mem _), map_one, map_mul, ← s.mul, mul_inv_cancel,
          (hx g hg).1 1 (one_mem _)] at this
        exact this.symm
    · exact ⟨1, fun h => (hg h).elim⟩
  choose C hC using this
  refine ⟨C, fun g hg => ⟨hC g hg ▸ (hx g hg).2, fun u hu => ?_, fun h => Units.ext ((hC g hg).trans (o g h)),
    fun h hh => Units.ext ?_⟩⟩
  · have e : σ u (C g) = C g := hC g hg ▸ (hx g hg).1 u hu
    exact ⟨e, Units.eq_inv_of_mul_eq_one_left (by rw [← e, ← map_mul]; simp)⟩
  · change _ = (C g).val * σ g (C h)
    rw [hC g hg, hC h hh, hC _ (mul_mem hg hh), m g hg h hh]

theorem tw_ge [Module.Finite F A] [Module.Finite F V] [Module.Finite F (DD N a σ r)] (s : TwistedActionSetup H N a σ r P)
    (Z : Submodule F (H → A)) [Module.Finite F Z]
    (hZ : ∀ x : H → A, (∀ g h : H, x (g * h) = x g + r g * x h * ((r g)⁻¹ : Aˣ)) →
      (∃ Y, ∀ g : N, Y - a (r g) * σ g Y = a (x ⟨g, s.le g.2⟩) * P) → x ∈ Z)
    (φ : B →ₐ[F] B) (c : G → B →ₐ[F] T) (A0 : Bˣ) (γ : ι → G) (β : B →ₗ[F] V) (Fx : Subring T)
    (φa : ∀ x, φ (a x) = a x) (σφ : ∀ g x, σ g (φ x) = φ (σ g x))
    (cσ : ∀ s g x, c s (σ g x) = c (s * g) x) (φP : φ P = P * A0)
    (cov : ∀ s, ∃ i, ∃ g ∈ H, s = γ i * g) (uq : ∀ i i', ∀ g ∈ H, γ i = γ i' * g → i = i')
    (ker : ∀ Z, φ Z = Z * A0 → (∀ s, ∃ X, c s Z = X * c s P) → ∃ x, Z = a x * P)
    (cF : ∀ s x, (∀ u ∈ N, σ u x = x) → c s x ∈ Fx) (β0 : ∀ x, β (a x * P) = 0)
    (β1 : ∀ v, ∃ y : ι → T, (∀ i, y i ∈ Fx) ∧
      ∀ Y, (∀ i, ∃ X, c (γ i) Y = c (γ i) P * y i + X * c (γ i) P) → β Y = v)
    (S : ∀ d (y : G → T), (∀ s, y s ∈ Fx) → (∀ s, ∀ u ∈ N, y (s * u) = y s) →
      ∃ Y, φ Y = (Y + d) * A0 ∧ ∀ s, ∃ X, c s Y = c s P * y s + X * c s P) :
    finrank F A + finrank F V ≤ finrank F Z := by
  obtain ⟨C, hC⟩ := s.exC
  let L : H → B →ₗ[F] B := fun g =>
    LinearMap.mulRight F (C g)⁻¹.val ∘ₗ LinearMap.mulLeft F (a (r g)) ∘ₗ (σ g).toLinearMap
  have hT : ∀ g Y, L g Y = a (r g) * σ g Y * (C g)⁻¹.val := fun _ _ => rfl
  let j : A →ₗ[F] B := LinearMap.mulRight F P ∘ₗ a.toLinearMap
  have hj : ∀ x, j x = a x * P := fun _ => rfl
  let Φ : B →ₗ[F] B := LinearMap.mulRight F A0⁻¹.val ∘ₗ φ.toLinearMap
  have hΦ : ∀ x, Φ x = φ x * A0⁻¹.val := fun _ => rfl
  have ri : ∀ g, a ((r g)⁻¹ : Aˣ) * a (r g) = 1 := fun g => by rw [← map_mul]; simp
  have gP : ∀ g ∈ H, σ g P = a ((r g)⁻¹ : Aˣ) * (P * C g) := fun g hg => by
    rw [← (hC g hg).1, ← mul_assoc, ri, one_mul]
  have Tj : ∀ (g : H) x, L g (j x) = j (r g * x * ((r g)⁻¹ : Aˣ)) := fun g x => by
    simp only [hT, hj, map_mul, s.σa, gP g g.2, mul_assoc, Units.mul_inv, mul_one]
  have TN : ∀ (g : N) Y, L ⟨g, s.le g.2⟩ Y = a (r g) * σ g Y := fun g Y => by
    rw [hT, (hC _ (s.le g.2)).2.2.1 g.2]; simp
  refine finrank_add_le_of_twisted_action j L Z (DD N a σ r) Φ β
    (fun g => LinearMap.mulRight F ((r g)⁻¹ : Aˣ).val ∘ₗ LinearMap.mulLeft F (r g).val)
    (fun x Y h => hZ x (fun g g' => s.inj _ _ ?_) ⟨Y, fun g => TN g Y ▸ h _⟩)
    (fun Y h g hg => (TN ⟨g, hg⟩ Y).symm.trans (h _)) s.inj Tj (fun g Y => ?_)
    (fun x => by rw [hΦ, hj, map_mul, φa, φP, ← mul_assoc, Units.mul_inv_cancel_right]) β0 fun d v => ?_
  · have : L (g * g') Y = L g (L g' Y) := by
      simp only [hT, Subgroup.coe_mul, s.act g.2 g'.2, (hC _ g.2).2.2.2 _ g'.2, mul_inv_rev, map_mul,
        Units.val_mul, mul_assoc]
      rfl
    rw [← hj, ← hj, map_add, ← Tj, ← h, ← h, ← h, this, map_sub]
    abel
  · have e : A0 * Units.map (φ : B →* B) (C g) = C g * Units.map (σ g : B →* B) A0 :=
      Units.ext (s.lc _ _ (by
        have := congrArg φ (hC g g.2).1
        rw [map_mul, φa, ← σφ, φP, map_mul, ← mul_assoc, (hC g g.2).1, map_mul, φP, mul_assoc,
          mul_assoc] at this
        exact this.symm))
    have e := congrArg (fun u => u⁻¹.val) e
    simp only [mul_inv_rev, Units.val_mul] at e
    simp only [hΦ, hT, map_mul, φa, σφ, mul_assoc]
    exact congrArg (fun t => _ * (_ * t)) e
  · obtain ⟨y, y1, y2⟩ := β1 v
    choose ix g hg e using cov
    let D : G → G → Tˣ := fun s g => Units.map (c s : B →* T) (C g)
    let w : G → T := fun s => (D (γ (ix s)) (g s))⁻¹.val * y (ix s) * D (γ (ix s)) (g s)
    have hw : ∀ i, ∀ h ∈ H, w (γ i * h) = (D (γ i) h)⁻¹.val * y i * D (γ i) h := fun i h hh => by
      have e1 := e (γ i * h)
      have e2 : i = ix (γ i * h) := uq _ _ (g (γ i * h) * h⁻¹) (mul_mem (hg _) (inv_mem hh))
        (by rw [← mul_assoc, ← e1]; group)
      simp only [w]
      rw [← e2] at e1 ⊢
      rw [← mul_left_cancel e1]
    have Dm : ∀ s, ∀ g ∈ H, ∀ h ∈ H, D s (g * h) = D s g * D (s * g) h := fun s g hg h hh =>
      Units.ext (by simp [D, (hC g hg).2.2.2 h hh, cσ])
    have D1 : ∀ s, ∀ g ∈ N, D s g = 1 := fun t g hg => by simp [D, (hC g (s.le hg)).2.2.1 hg]
    have wm : ∀ s, ∀ h ∈ H, w (s * h) = (D s h)⁻¹.val * w s * D s h := fun t h hh => by
      conv_lhs => rw [e t, mul_assoc, hw _ _ (mul_mem (hg _) hh), Dm _ _ (hg _) _ hh, ← e t]
      simp only [w, mul_inv_rev, Units.val_mul, mul_assoc]
    obtain ⟨Y, h1, h2⟩ := S d w (fun t => mul_mem (mul_mem (cF _ _ fun u hu => ((hC _ (hg t)).2.1 u hu).2)
      (y1 _)) (cF _ _ fun u hu => ((hC _ (hg t)).2.1 u hu).1))
      fun t u hu => by rw [wm t u (s.le hu), D1 t u hu]; simp
    refine ⟨Y, by rw [hΦ, h1, Units.mul_inv_cancel_right], y2 Y fun i => ?_,
      fun k hk => ker _ (by rwa [hΦ, Units.mul_inv_eq_iff_eq_mul] at hk) fun t => ?_⟩
    · have := hw i 1 (one_mem _)
      rw [mul_one, D1 _ _ (one_mem _), inv_one, Units.val_one, one_mul, mul_one] at this
      exact this ▸ h2 (γ i)
    · obtain ⟨X, hX⟩ := h2 t
      obtain ⟨X', hX'⟩ := h2 (t * k)
      have q : c t (a (r k)) * c t (a ((r k)⁻¹ : Aˣ)) = 1 := by rw [← map_mul, ← map_mul]; simp
      refine ⟨X - c t (a (r k)) * X' * c t (a ((r k)⁻¹ : Aˣ)), ?_⟩
      rw [map_sub, hT, map_mul, map_mul, cσ, hX, hX', wm t k k.2, ← cσ, gP k k.2, map_mul, map_mul]
      change _ - _ * (_ * (_ * (D t k).val) * _ + _ * (_ * (_ * (D t k).val))) * (D t k)⁻¹.val = _
      simp only [sub_mul, mul_add, add_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
      rw [← mul_assoc (c t (a (r k).val)), q, one_mul]
      abel
end TotallyRealModularity.H.d
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Module Matrix.GeneralLinearGroup PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension

namespace TotallyRealModularity.H.d
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB
variable {P Q : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))} {c : ℕ} {ρ : Γ p → GL (Fin n) (OE F)}
  {H : Subgroup (Γ p)}
def PCr (le : F.fixingSubgroup ≤ H) (ρ : Γ p → GL (Fin n) (OE F))
    (P : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))) (x : H → Matrix (Fin n) (Fin n) F) : Prop :=
  (∀ g h : H, x (g * h) = x g + (rF ρ g).val * x h * (rF ρ g)⁻¹.val) ∧
    (fun g : F.fixingSubgroup => x ⟨g, le g.2⟩) ∈ CR F.fixingSubgroup ρ P

theorem le_finrank_potCrystalline_cocycles (le : F.fixingSubgroup ≤ H)
    (hH : ∀ γ : Γ p, ∀ u ∈ F.fixingSubgroup, γ⁻¹ * u * γ ∈ F.fixingSubgroup)
    (iP : Inv F.fixingSubgroup ρ P) (PQ : P * Q = tB p (OE F) ^ c • 1)
    (ht : IsHodgeTateLocal F.fixingSubgroup (toL ρ)) (hom : Hom H ρ)
    {ι : Type} [Fintype ι] (γ : ι → Γ p) (cov : ∀ s, ∃ i, ∃ g ∈ H, s = γ i * g)
    (uq : ∀ i i', ∀ g ∈ H, γ i = γ i' * g → i = i') (μ : ι → Multiset ℤ)
    (hμ : ∀ i, HasHT F.fixingSubgroup (toL ρ) (γ i) (μ i))
    (Z : Submodule F (H → Matrix (Fin n) (Fin n) F)) [Module.Finite F Z] (hZ : ∀ x, PCr le ρ P x → x ∈ Z) :
    n ^ 2 + ∑ i, PerfectRingCohomology.inv (μ i) ≤ finrank F Z := by
  classical
  have hK : FiniteDimensional ℚ_[p] F := inferInstance
  have hO := integers_isCoefficientRing F
  have tz := pow_mem (max _ hO).t_nzd c
  have I := iv' p _ F (PointClosedness.ffO (E := F) inferInstance) hK
  obtain ⟨A0, φP, -⟩ := I.phi n c ρ P Q iP PQ
  choose lam G M g1 g2 g3 g4 using fun i =>
    shape (γ i) (hH _) iP PQ ht fun a ha b hb => hom a (le ha) b (le hb)
  choose l l1 l2 using ex_l F
  have := periodInvariants_finite hK hH iP PQ
  let U : ι → Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)) →ₗ[F] Matrix (Fin n) (Fin n) (BdRPlus p) := fun i =>
    LinearMap.mulRight F (G i).val ∘ₗ LinearMap.mulLeft F (M i)⁻¹.val ∘ₗ (cF F (γ i)).mapMatrix.toLinearMap
  have hU : ∀ i Y, U i Y = (M i)⁻¹.val * Y.map (cF F (γ i)) * (G i).val := fun _ _ => rfl
  let J := Σ i : ι, {ab : Fin n × Fin n // (lam i ab.1 : ℤ) < lam i ab.2}
  let β : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)) →ₗ[F] (J → F) := LinearMap.pi fun x =>
    l (lam x.1 x.2.1.1) ∘ₗ Matrix.entryLinearMap F _ x.2.1.1 x.2.1.2 ∘ₗ U x.1
  have lk : ∀ a b (κ : F) u, a < b → PadicHodge.Z.tD p ^ b ∣ u - PadicHodge.Z.tD p ^ a * fD p κ → l a u = κ :=
    fun a b κ u h e => by
      have := l2 a _ ((pow_dvd_pow _ h).trans e)
      rw [map_sub, mul_comm, show fD p κ * PadicHodge.Z.tD p ^ a = κ • PadicHodge.Z.tD p ^ a from rfl, map_smul, l1,
        smul_eq_mul, mul_one] at this
      exact sub_eq_zero.1 this
  have UP : ∀ i (X : Matrix (Fin n) (Fin n) (BdRPlus p)) a b, PadicHodge.Z.tD p ^ lam i b ∣
      ((M i)⁻¹.val * (X * P.map (cF F (γ i))) * (G i).val) a b := fun i X a b => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_diagonal]
    exact dvd_mul_left _ _
  have s : TwistedActionSetup H F.fixingSubgroup (mA F n) (fun g => (gF F g).mapMatrix) (rF ρ) P :=
    ⟨le, hH, fun g h x => Matrix.ext fun i j => σB_mul g h _,
      fun g x => Matrix.ext fun i j => (gF F g).commutes _,
      fun g hg h hh => by rw [rF, hom g hg h hh, map_mul]; rfl,
      fun g hg => by rw [mA_rF]; exact iP g hg, fun X Y => matrix_left_cancel_of_mul_eq_smul_one tz PQ, fun x y e => by
        have : mA F n x = mA F n y := right_cancel tz PQ e
        ext1 i j
        refine Subtype.ext ((fD p).injective ?_)
        rw [← cF_aF 1, ← cF_aF 1]
        exact congrArg _ (congrFun (congrFun this i) j), fun X hX => by
        obtain ⟨r, r1, r2⟩ := exists_eq_mul_of_invariant hO I iP PQ (X := X) fun g hg => by rw [← mA_rF]; exact hX g hg
        exact ⟨r, fun u hu => Matrix.ext fun i j => (I.fix _ (r1 i j)).2.2 u hu, r2⟩⟩
  let Fx : Subring (Matrix (Fin n) (Fin n) (BdRPlus p)) :=
    ⨅ u : F.fixingSubgroup, (σDp u.1).mapMatrix.eqLocus (RingHom.id _)
  have hF : ∀ y, y ∈ Fx ↔ ∀ u ∈ F.fixingSubgroup, y.map (σDp u) = y := fun y =>
    Subring.mem_iInf.trans Subtype.forall
  refine le_trans (le_of_eq ?_) (tw_ge s Z (fun x h1 h2 => hZ x ⟨h1, (mem_trivializableCocycles _ _ _ _ _).2 h2⟩)
    (fF F).mapMatrix (fun s => (cF F s).mapMatrix) A0 γ β Fx
    (fun x => Matrix.ext fun i j => (fF F).commutes _)
    (fun g x => Matrix.ext fun i j => σB_φB g _) (fun s g x => Matrix.ext fun i j => cF_gB s g _) φP cov uq
    (eq_map_mul_periodMatrix_of_frobenius PQ φP) (fun t x hx => (hF _).2 fun u hu => Matrix.ext fun i j =>
      (cF_gB_conj hu t _).symm.trans (congrArg (cF F t) (congrFun (congrFun (hx _ (hH t u hu)) i) j)))
    (fun Y => funext fun x => ?_) (fun v => ?_) fun d y y1 y2 => exists_matrix_frobenius_eq_and_component_eq PQ φP d y fun u hu t => by
      rw [show u * t = t * (t⁻¹ * u * t) by group, y2 _ _ (hH t u hu), (hF _).1 (y1 t) u hu])
  · rw [finrank_matrix, finrank_pi, Fintype.card_sigma, finrank_self, Fintype.card_fin, mul_one, _root_.sq]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← inv_map fun a => (lam i a : ℤ)]
    exact congrArg PerfectRingCohomology.inv (Multiset.ext.2 fun a => (hμ i a).trans (g4 i a).symm)
  · refine l2 _ _ ((pow_dvd_pow _ (by exact_mod_cast x.2.2)).trans (?_ : _ ∣ U x.1 _ _ _))
    rw [hU, Matrix.map_mul]
    exact UP _ _ _ _
  · let V : ι → Matrix (Fin n) (Fin n) (BdRPlus p) := fun i => .of fun a b =>
      fD p (if h : (lam i a : ℤ) < lam i b then v ⟨i, (a, b), h⟩ else 0 : F)
    refine ⟨fun i => (G i).val * V i * (G i)⁻¹.val, fun i => (hF _).2 fun u hu => ?_,
      fun Y y2 => funext fun ⟨i, ⟨a, b⟩, h⟩ => ?_⟩
    · rw [Matrix.map_mul, Matrix.map_mul, g1 _ u hu]
      congr 2
      · ext a b
        exact (galois_algClosureToBdRPlus u _).trans (congrArg (fD p)
          ((IntermediateField.mem_fixingSubgroup_iff _ _).1 hu _ (Subtype.prop _)))
      · refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
        rw [← g1 _ u hu, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    obtain ⟨X, hX⟩ := y2 i
    replace hX : Y.map (cF F (γ i)) = P.map (cF F (γ i)) * ((G i).val * V i * (G i)⁻¹.val) + X * P.map (cF F (γ i)) := hX
    refine lk _ (lam i b) _ _ (by exact_mod_cast h) ?_
    change _ ∣ U i Y a b - _
    rw [hU, hX, mul_add, add_mul, Matrix.add_apply, add_sub_right_comm]
    refine dvd_add (dvd_of_eq ?_ |> (dvd_zero _).trans) (UP _ _ _ _)
    simp only [← Matrix.mul_assoc]
    rw [Units.inv_mul_cancel_right, Matrix.mul_assoc _ _ (G i).val, g2, Units.inv_mul_cancel_left,
      Matrix.diagonal_mul, eq_comm, sub_eq_zero]
    simp only [V, Matrix.of_apply, dif_pos h]

omit [FiniteDimensional ℚ_[p] F] in
theorem toE_injective : Function.Injective (toE F) :=
  fun _ _ h => Subtype.ext (congrArg (fun x : F => (x : Qp p)) h)
omit [FiniteDimensional ℚ_[p] F] in
theorem scaleM {ι : Type} [Finite ι] (X : ι → Matrix (Fin n) (Fin n) F) :
    ∃ m : ℕ, ∀ i, (p : F) ^ m • X i ∈ (toE F).toRingHom.mapMatrix.range := by
  choose k a ha using fun i : ι × Fin n × Fin n => exists_OE_coe_eq_pow_mul (X i.1 i.2.1 i.2.2)
  obtain ⟨m, hm⟩ := (Set.finite_range k).bddAbove
  refine ⟨m, fun i => ⟨.of fun b c => p ^ (m - k (i, b, c)) * a (i, b, c), Matrix.ext fun b c => ?_⟩⟩
  have : toE F (a (i, b, c)) = (p : F) ^ k (i, b, c) * X i b c := Subtype.ext ((ha _).trans (by simp))
  change toE F (_ * _) = _ * _
  rw [map_mul, map_pow, map_natCast, this, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hm ⟨_, rfl⟩)]
omit [FiniteDimensional ℚ_[p] F] in
theorem map_snd_eq_cocycle_mul (ρ : Γ p → GL (Fin n) (IntegerDualNumber F)) (g) : ((ρ g).val.map fun a => toE F (sD F a)) =
    firstOrderDeformationCocycle ρ g * (rF (psh (yD F).toRingHom ρ) g).val := (Units.inv_mul_cancel_right _ _).symm
omit [FiniteDimensional ℚ_[p] F] in
theorem GL_ext {X Y : GL (Fin n) (IntegerDualNumber F)} (h : map (yD F).toRingHom X = map (yD F).toRingHom Y)
    (h' : (X.val.map fun a => toE F (sD F a)) = Y.val.map fun a => toE F (sD F a)) : X = Y :=
  Units.ext (Matrix.ext fun i j => integerDualNumber_ext F (congrArg (fun u => u.val i j) h)
    (toE_injective (congrFun (congrFun h' i) j)))

omit [FiniteDimensional ℚ_[p] F] in
theorem exD (τ : Γ p → GL (Fin n) (OE F)) (a' : Γ p → Matrix (Fin n) (Fin n) (OE F)) :
    ∃ ρ : Γ p → GL (Fin n) (IntegerDualNumber F), psh (yD F).toRingHom ρ = τ ∧ ∀ g, firstOrderDeformationCocycle ρ g = (a' g).map (toE F) := by
  let ε := eN F
  have εε : ε * ε = 0 := eN_mul_self F
  let ρ : Γ p → GL (Fin n) (IntegerDualNumber F) := fun g => ⟨1 + ε • (a' g).map (integerDualNumberInl F), _, unit_eps εε _,
    mul_eq_one_comm.1 (unit_eps εε _)⟩ * map (integerDualNumberInl F).toRingHom (τ g)
  have hρ : ∀ g, (ρ g).val = (τ g).val.map (integerDualNumberInl F) + ε • (a' g * (τ g).val).map (integerDualNumberInl F) := fun g => by
    rw [Matrix.map_mul, ← Matrix.smul_mul, Units.val_mul, add_mul, one_mul]; rfl
  have s1 : psh (yD F).toRingHom ρ = τ := funext fun g => Units.ext (Matrix.ext fun i j => by
    change yD F ((ρ g).val i j) = _
    rw [hρ]; simp [ε, yD_oD, yD_eN])
  have s2 : ∀ g i j, sD F ((ρ g).val i j) = (a' g * (τ g).val) i j := fun g i j => by
    rw [hρ, Matrix.add_apply, Matrix.smul_apply, map_add, smul_eq_mul, sD_mul]
    simp [ε, yD_oD, yD_eN, sD_o, sD_e]
  refine ⟨ρ, s1, fun g => ?_⟩
  rw [firstOrderDeformationCocycle, s1, Units.mul_inv_eq_iff_eq_mul]
  exact (Matrix.ext fun i j => congrArg (toE F) (s2 g i j)).trans (Matrix.map_mul (f := toE F))
omit [FiniteDimensional ℚ_[p] F] in
theorem map_mul_of_cocycle {ρ : Γ p → GL (Fin n) (IntegerDualNumber F)} {τ} (s1 : psh (yD F).toRingHom ρ = τ) {g g'}
    (hom : τ (g * g') = τ g * τ g')
    (hc : firstOrderDeformationCocycle ρ (g * g') = firstOrderDeformationCocycle ρ g + (rF τ g).val * firstOrderDeformationCocycle ρ g' * (rF τ g)⁻¹.val) :
    ρ (g * g') = ρ g * ρ g' := by
  refine GL_ext ?_ ?_
  · rw [map_mul _ (ρ g)]
    exact (congrFun s1 _).trans (hom.trans (by rw [← s1]))
  · have := S_mul (f := (toE F).toRingHom.comp (yD F).toRingHom)
      (S := (toE F).toRingHom.toAddMonoidHom.comp (sD F).toAddMonoidHom)
      (fun t t' => by simp [sD_mul]) (ρ g).val (ρ g').val
    refine Eq.trans ?_ this.symm
    change _ = (rF (psh (yD F).toRingHom ρ) g).val * ((ρ g').val.map fun a => toE F (sD F a)) +
      ((ρ g).val.map fun a => toE F (sD F a)) * (rF (psh (yD F).toRingHom ρ) g').val
    have e : rF τ (g * g') = rF τ g * rF τ g' := by rw [rF, hom, map_mul]; rfl
    rw [map_snd_eq_cocycle_mul, map_snd_eq_cocycle_mul, map_snd_eq_cocycle_mul, s1, hc, e, add_comm]
    simp only [Units.val_mul, add_mul, mul_assoc, Units.inv_mul_cancel_left]

theorem ofP {τ : Γ p → GL (Fin n) (OE F)} (le : F.fixingSubgroup ≤ H)
    (iP : Inv F.fixingSubgroup τ P) (PQ : P * Q = tB p (OE F) ^ c • 1) (hom : Hom H τ) (ct : IsPadicContinuousAtOne H τ)
    {x} (hx : PCr le τ P x) :
    ∃ (N h : ℕ) (ρ : Γ p → GL (Fin n) (IntegerDualNumber F)), psh (yD F).toRingHom ρ = τ ∧ IsCrystallineWithBasis F.fixingSubgroup ρ h ∧
      IsCrystallineWithBasis F.fixingSubgroup τ h ∧ Hom H ρ ∧ IsPadicContinuousAtOne H ρ ∧ ∀ g : H, firstOrderDeformationCocycle ρ g = (p : F) ^ N • x g := by
  classical
  have : Finite (Γ p ⧸ F.fixingSubgroup) := Subgroup.quotient_finite_of_isOpen _ F.fixingSubgroup_isOpen
  let π : H → Γ p ⧸ F.fixingSubgroup := fun g => QuotientGroup.mk g.1
  obtain ⟨m, hm⟩ := scaleM fun q => x (Function.invFun π q)
  obtain ⟨N, h, ρ₁, r1, r2, r3, -, r5, r6⟩ := exists_deformation_of_crystalline_cocycle iP PQ
    (fun k => (ct k).imp fun U u => ⟨u.1, fun g a b => u.2 g a (le b)⟩)
    (Submodule.smul_mem _ ((p : F) ^ m) hx.2)
  have : ∀ g : H, (p : F) ^ (N + m) • x g ∈ (toE F).toRingHom.mapMatrix.range := fun g => by
    let g₀ := Function.invFun π (π g)
    have hu : g₀.1⁻¹ * g.1 ∈ F.fixingSubgroup :=
      QuotientGroup.eq.1 (Function.invFun_eq (f := π) ⟨g, rfl⟩)
    have e : x g = _ := (congrArg x (mul_inv_cancel_left g₀ g).symm).trans (hx.1 g₀ ⟨_, le hu⟩)
    have e' : firstOrderDeformationCocycle ρ₁ (g₀.1⁻¹ * g.1) = (p : F) ^ N • (p : F) ^ m • x ⟨_, le hu⟩ := r6 ⟨_, hu⟩
    rw [e, pow_add, mul_smul, smul_add, smul_add, ← Matrix.smul_mul, ← Matrix.smul_mul,
      ← Matrix.mul_smul, ← Matrix.mul_smul, ← e']
    refine add_mem ?_ (mul_mem (mul_mem ⟨(τ g₀).val, rfl⟩ (mul_mem ⟨(ρ₁ _).val.map (sD F), rfl⟩
      ⟨(psh (yD F).toRingHom ρ₁ _)⁻¹.val, rfl⟩)) ⟨(τ g₀)⁻¹.val, rfl⟩)
    obtain ⟨b, hb⟩ := hm (π g)
    refine ⟨(p : OE F) ^ N • b, ?_⟩
    rw [← hb]; ext1 i j; simp
  choose a a1 using this
  obtain ⟨ρ, s1, s2⟩ := exD τ fun g => if h : g ∈ H then a ⟨g, h⟩ else 0
  have s3 : ∀ g : H, firstOrderDeformationCocycle ρ g = (p : F) ^ (N + m) • x g := fun g => by
    rw [s2, dif_pos g.2]; exact a1 g
  have s4 : ∀ g ∈ F.fixingSubgroup, ρ g = ρ₁ g := fun g hg =>
    GL_ext (congrFun (s1.trans r1.symm) g) (by
      rw [map_snd_eq_cocycle_mul, map_snd_eq_cocycle_mul, s1, r1, s3 ⟨g, le hg⟩, r6 ⟨g, hg⟩, pow_add, mul_smul]; rfl)
  refine ⟨N + m, h, ρ, s1, ?_, r3, fun g hg g' hg' => map_mul_of_cocycle s1 (hom g hg g' hg') ?_, fun k => ?_, s3⟩
  · obtain ⟨P', Q', i, e⟩ := r2
    exact ⟨P', Q', fun g hg => s4 g hg ▸ i g hg, e⟩
  · rw [s3 ⟨g, hg⟩, s3 ⟨g', hg'⟩, s3 ⟨g * g', mul_mem hg hg'⟩, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    exact congrArg _ (hx.1 ⟨g, hg⟩ ⟨g', hg'⟩)
  · obtain ⟨U, u1, u2⟩ := r5 k
    exact ⟨U ⊓ F.fixingSubgroup, u1.inter F.fixingSubgroup_isOpen, fun g hg _ =>
      s4 g hg.2 ▸ u2 g hg.1 hg.2⟩
end
end TotallyRealModularity.H.d
end
section

open scoped Matrix
open IsLocalRing Ideal PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.PointClosedness CharactersWithLocalConditions AutomorphyLiftingStatement LarsenPink Module PerfectRingCohomology PerfectRingCohomology.CrystallineLiftingDimension

namespace TotallyRealModularity.H.d
noncomputable section
attribute [local instance] padicIntAlgebra₂
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PadicCoeffField p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {ρ : Rep n R.R}
  {ρb : Rep n (kl p)} {P : Ideal Zb} {j : Qb →+* Qp p} {k k' : Fld} {h : LocalLiftingRing.HodgeTateWeightFamily p}

theorem keyA (t : LocalLiftingRing.At p k P) (fd : FiniteDimensional ℚ_[p] E) (u : LocalLiftingRing.IsUniv E (loc k P) ρb R ρ)
    (hj : Ind j P) (z : FiniteExtensionPoint R) (fd' : FiniteDimensional ℚ k') (kk : k ≤ k') (gd : z.Gd ρ j k k' P h)
    (le : z.F.fixingSubgroup ≤ localGaloisComap j k P) {a : ℤ} {h₀ : ℕ} {ρ' : Γ p → GL (Fin n) (IntegerDualNumber z.F)}
    (ey : psh (yD z.F).toRingHom ρ' = psh z.x.toRingHom (BreuilKisin.tw (-a) (rG j ρ)))
    (c1 : IsCrystallineWithBasis z.F.fixingSubgroup ρ' h₀) (c2 : IsCrystallineWithBasis z.F.fixingSubgroup (psh (yD z.F).toRingHom ρ') h₀)
    (c3 : Hom (localGaloisComap j k P) ρ') (c4 : IsPadicContinuousAtOne (localGaloisComap j k P) ρ') :
    ∃ D ∈ Der (xF z) (DerivationVanishingSet R (CrystallineQuotientIdeal R ρ k k' P h)), ∀ g ∈ localGaloisComap j k P, ∀ b c,
      D ((BreuilKisin.tw (-a) (rG j ρ) g).val b c) = toE z.F (sD _ ((ρ' g).val b c)) := by
  have := t.1
  have := z.fd
  obtain ⟨A, _, _, oA, ρA, a1, a2, a3, a4, a5, a6⟩ :=
    BreuilKisin.loc (rg p) (fn p) (tat p) (fPt p) (art (fn p) (iv' p)) z.F n h₀ _ _ _ _ _ ρ' z.fd (isOpen_localGaloisSubgroup hj k)
      z.F.fixingSubgroup_isOpen le (integerDualNumber_thickening z.F) c3 c4 (admS_imp_adm1 c1) c2
  have inv : ∀ g, cz (a : ℤ) g * cz (-a) g = (1 : ℤ_[p]) := fun g => by
    rw [← cyclotomicZPow_add, add_neg_cancel, cyclotomicZPow_zero]
  have ey' : ∀ g b c, yD _ ((ρ' g).val b c) = z.x ((BreuilKisin.tw (-a) (rG j ρ) g).val b c) := fun g b c =>
    congrArg (fun u => (u g).val b c) ey
  obtain ⟨F₀, f1, f2, f3⟩ := ext_A t fd u hj z oA a1 (hom_tw a2 a) (isPadicContinuousAtOne_tw a3 a) fun g hg b c => by
    have := (a4 g hg b c).mul_left (algebraMap ℤ_[p] A (cz a g))
    rw [ey', tw_val_apply, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, mul_sub, ← mul_assoc, ← map_mul,
      inv, map_one, one_mul] at this
    rw [tw_val_apply]; exact this
  obtain ⟨F, F1, F2, F3⟩ := a6 (FieldDualNumber z.F) (FieldDualNumber z.F) (RingHom.id _) ((oB _).comp (toE _).toRingHom) (integerToFieldDualNumber _)
    (by simpa using (IsUnit.mk0 (p : z.F) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)).map (oB _))
    Function.surjective_id (fun b hb => (show b = 0 from hb).symm ▸ IsNilpotent.zero)
    (RingHom.ext fun x => (qB_oD _ x).symm)
  have F1' : ∀ x, F (oA x) = oB _ (toE _ x) := fun x => DFunLike.congr_fun F1 x
  have f1' : ∀ x, F₀ (oR R x) = oA (inc z.le x) := fun x => DFunLike.congr_fun f1 x
  have e : ∀ g ∈ localGaloisComap j k P, ∀ b c,
      F (F₀ ((BreuilKisin.tw (-a) (rG j ρ) g).val b c)) = integerToFieldDualNumber _ ((ρ' g).val b c) := fun g hg b c => by
    have e1 : F₀ ((rG j ρ g).val b c) = (BreuilKisin.tw a ρA g).val b c :=
      congrArg (fun u => u.val b c) (f3 g hg)
    rw [tw_val_apply, map_mul, e1, tw_val_apply, AlgHom.commutes, ← mul_assoc, ← map_mul, mul_comm (cz _ _), inv,
      map_one, one_mul]
    exact congrArg (fun u => u.val b c) (F3 g hg)
  have y1 : ∀ r, yB _ (F (F₀ r)) = xF z r :=
    uniq (F := (yB _).comp F) (F' := (toE z.F).toRingHom) (o := (toE z.F).toRingHom) (f := F₀.toRingHom)
      (f' := z.x.toRingHom) fd u hj z.fd (by
        obtain ⟨m, b, hb⟩ := F2
        refine ⟨m, fun i => yB _ (b i), fun x => (hb x).imp fun c e => ?_⟩
        rw [RingHom.comp_apply, e, map_sum]
        simp only [map_mul]; rfl) ⟨1, fun _ => 1, fun x => ⟨fun _ => x, by simp⟩⟩ f2 z.nil
      (fun x => by
        change yB _ (F (F₀ _)) = toE _ (z.x _)
        rw [f1', F1']
        exact congrArg (toE _) (DFunLike.congr_fun z.comp x).symm)
      fun g hg b c => by
        change yB _ (F (F₀ _)) = toE _ (z.x _)
        rw [← tw_tw a (rG j ρ), tw_val_apply, map_mul, map_mul, map_mul, map_mul, map_mul, e g hg, ← ey',
          AlgHom.commutes, AlgHom.commutes, ← oA.commutes, F1']
        rfl
  refine ⟨fun r => sB _ (F (F₀ r)), ⟨fun b c => by simp only [map_mul, fieldDualNumber_snd_mul, y1], ?_,
    fun b c => by simp only [map_add]⟩, fun g hg b c => congrArg (sB _) (e g hg b c)⟩
  rintro r (⟨o, rfl⟩ | hr)
  · beta_reduce; rw [f1', F1']; rfl
  · have : F₀ r = 0 := by_contra fun c => by
      obtain ⟨E', l, x, x1, x2, x3, -, x4⟩ := a5 _ c
      refine x3 ((mem_IS t fd u hj fd' kk).1 hr ⟨E', z.le.trans l, x1, x.comp F₀,
        AlgHom.ext fun s => (congrArg x (f1' s)).trans (DFunLike.congr_fun x2 _)⟩ ?_)
      have s := (SL.tw_iff a _).1 gd
      rw [← psh_tw _ z.x.commutes, ← ey] at s
      have s' := s.like (locH_anti₂ kk) x4
      rw [← tw_tw (-a) (psh x.toRingHom ρA), neg_neg, ← psh_tw _ x.commutes a] at s'
      exact ((SL.tw_iff a _).2 s').congr (locH_anti₂ kk) fun g hg =>
        congrArg (fun u => Matrix.GeneralLinearGroup.map (OE E').val.toRingHom
          (Matrix.GeneralLinearGroup.map x.toRingHom u)) (f3 g hg)
    beta_reduce; rw [this, map_zero, map_zero]

theorem finDer (z : FiniteExtensionPoint R) (I : Ideal R.R) : Module.Finite z.F (Der (xF z) (DerivationVanishingSet R I)) := by
  have := z.fd
  obtain ⟨m, e, he⟩ := exists_finite_family_derivation_eq_sum z.x (toE z.F).toRingHom (algebraMap_mem_derivationVanishingSet I)
  let f : Der (xF z) (DerivationVanishingSet R I) →ₗ[z.F] (Fin m → z.F) :=
    { toFun := fun D i => D.1 (e i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine .of_injective f ((injective_iff_map_eq_zero _).2 fun D h0 => Subtype.ext (funext fun r => ?_))
  obtain ⟨c, hc⟩ := he r
  rw [hc _ D.2]
  exact Finset.sum_eq_zero fun i _ => by rw [show D.1 (e i) = 0 from congrFun h0 i, mul_zero]

theorem derGe (S : UniversalLiftingRingData k P E ρb R ρ) (hj : Ind j P) (fd' : FiniteDimensional ℚ k') (kk : k ≤ k') (z : FiniteExtensionPoint R)
    (hz : CrystallineQuotientIdeal R ρ k k' P h ≤ RingHom.ker z.x) (le : z.F.fixingSubgroup ≤ localGaloisComap j k' P)
    (nm : ∀ γ : Γ p, ∀ u ∈ z.F.fixingSubgroup, γ⁻¹ * u * γ ∈ z.F.fixingSubgroup) :
    dm n k P h ≤ finrank z.F (Der (xF z) (DerivationVanishingSet R (CrystallineQuotientIdeal R ρ k k' P h))) := by
  obtain ⟨t, fd, L, u⟩ := S
  have := t.1
  have := z.fd
  have le' := le.trans (locH_anti₂ kk)
  have C := cl' n p k k' P E ρb R ρ h t fd L u kk fd'
  have gd : z.Gd ρ j k k' P h := by
    obtain ⟨σ, hσ⟩ := ((LocalLiftingRing.ptInt p E R z.pt fd).2.2 n _ ρb ρ u.1).1
    exact (z.iff hj t.1 fd' kk hσ).1 ((C.1.pts _ σ hσ).1 (z.ker ▸ hz))
  obtain ⟨a, h₀, hc⟩ := C.2 j hj
  obtain ⟨c1, c2⟩ := hc _ z.x.toRingHom (ffO z.fd) z.nil hz
  obtain ⟨Pm, Q, iP, PQ⟩ := BreuilKisin.sq (rg p) (fn p) _ n _ _ _ (ffO z.fd) inferInstance (isOpen_localGaloisSubgroup hj k') c1 c2
  have sl := (SL.tw_iff a _).1 gd
  have hom := hom_tw (hom_psh_rG_of_isHom z.x.toRingHom (j := j) u.1.hom) (-a)
  have cts := isPadicContinuousAtOne_tw (Cts_psh_rG z.x.toRingHom (j := j) u.1.cont z.nil) (-a)
  rw [← psh_tw _ z.x.commutes] at iP sl hom cts
  have iP' : BreuilKisin.Inv z.F.fixingSubgroup _ Pm := fun g hg => iP g (le hg)
  have rs := (local_properties_restrict_iso (local_admissibility_laws p) (ρ' := toL (psh z.x.toRingHom (BreuilKisin.tw (-a) (rG j ρ)))) (X := 1)
    z.F.fixingSubgroup_isOpen le' (fun _ _ => by simp)).2.2.2.1 ((local_admissibility_laws p).hodgeTateOfDeRham _ _ _ sl.2.1)
  have := (finEmb (p := p) (P := P) t.1).fintype
  choose γ hγ using fun τ : Emb p k P => exists_gal hj.max hj (ext_spec τ.2).1
  let ρt := BreuilKisin.tw (-a) (rG j ρ)
  let Ψ : Der (xF z) (DerivationVanishingSet R (CrystallineQuotientIdeal R ρ k k' P h)) →ₗ[z.F] (localGaloisComap j k P → Matrix (Fin n) (Fin n) z.F) :=
    { toFun := fun D g => (ρt g).val.map D.1 * (rF (psh z.x.toRingHom ρt) g)⁻¹.val
      map_add' := fun D D' => funext fun g => by rw [Pi.add_apply, ← add_mul]; rfl
      map_smul' := fun c D => funext fun g => by rw [Pi.smul_apply, ← Matrix.smul_mul]; rfl }
  have := finDer z (CrystallineQuotientIdeal R ρ k k' P h)
  have key := le_finrank_potCrystalline_cocycles le' nm iP' PQ rs.1 hom γ
    (fun s => by
      let τ : Emb p k P := ⟨((s : Qp p →+* Qp p).comp j).comp k.val.toRingHom, _, Ind.gal hj s, fun _ => rfl⟩
      refine ⟨τ, (γ τ)⁻¹ * s, (mem_localSubgroup_iff₃ hj).2 fun b => (γ τ).symm_apply_eq.2 ?_, by group⟩
      rw [hγ, (ext_spec τ.2).2]; rfl)
    (fun τ τ' g hg e => Subtype.ext (RingHom.ext fun b => by
      rw [← (ext_spec τ.2).2, ← (ext_spec τ'.2).2, ← hγ, ← hγ, e, AlgEquiv.mul_apply,
        (mem_localSubgroup_iff₃ hj).1 hg])) _ (fun τ => (rs.2 _ _).1 (sl.2.2 (γ τ))) (LinearMap.range Ψ) fun x hx => by
      obtain ⟨N, h₁, ρ', r1, r2, r3, r4, r5, r6⟩ := ofP le' iP' PQ hom cts hx
      obtain ⟨D, hD, e⟩ := keyA t fd u hj z fd' kk gd le' r1 r2 (r1 ▸ r3) r4 r5
      have p0 : (p : z.F) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine (Submodule.smul_mem_iff _ p0).1 ⟨⟨D, hD⟩, funext fun g => ?_⟩
      rw [Pi.smul_apply, ← r6, firstOrderDeformationCocycle, r1]
      exact congrArg (· * _) (Matrix.ext (e g g.2))
  refine le_trans (le_of_eq ?_) (key.trans Ψ.finrank_range_le)
  rw [dm, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ((inv_shift _ _).trans ?_).symm)
  exact congrArg (fun s => PerfectRingCohomology.inv (h s)) (RingHom.ext (hγ τ))

theorem exBig (z : FiniteExtensionPoint R) {H : Subgroup (Γ p)} (o : IsOpen (H : Set (Γ p))) : ∃ z' : FiniteExtensionPoint R, z'.pt = z.pt ∧
    z'.F.fixingSubgroup ≤ H ∧ ∀ γ : Γ p, ∀ u ∈ z'.F.fixingSubgroup, γ⁻¹ * u * γ ∈ z'.F.fixingSubgroup := by
  obtain ⟨K, hK, rfl⟩ := (trans p).fixed _ o
  have := z.fd
  let F : PadicCoeffField p := IntermediateField.normalClosure ℚ_[p] (z.F ⊔ K : PadicCoeffField p) (Qp p)
  have l : z.F ⊔ K ≤ F := IntermediateField.le_normalClosure _
  have nF : F.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois F).2 IsGalois.mk
  exact ⟨⟨F, z.le.trans (le_sup_left.trans l), inferInstance, (inc (le_sup_left.trans l)).comp z.x,
    AlgHom.ext fun a => congrArg (inc (le_sup_left.trans l)) (DFunLike.congr_fun z.comp a)⟩, rfl,
    IntermediateField.fixingSubgroup_le (le_sup_right.trans l), fun γ u hu => nF.conj_mem' u hu γ⟩

theorem tanGe (S : UniversalLiftingRingData k P E ρb R ρ) (kk : k ≤ k') (fd' : FiniteDimensional ℚ k') {I}
    (q : LocalLiftingRing.IsQuot (loc k P) R ρ (D.S k k' P h) I) {y} (hy : y ∈ PolarisedDeformation.V R I) :
    dm n k P h ≤ finrank (Ql p) (PolarisedDeformation.Tan R I y) := by
  obtain rfl : I = CrystallineQuotientIdeal R ρ k k' P h := le_antisymm (fun _ hr => mem_sInf.2 (by
    rintro _ ⟨x, σ, a, s, rfl⟩
    exact (q.pts x σ a).2 s hr)) (IS_le S.fd S.univ.1 q)
  obtain ⟨j, hj⟩ := exists_ind S.at'.2.1 S.at'.2.2
  obtain ⟨z₀, rfl⟩ := exists_finiteExtensionPoint_pt_eq S.at' S.fd S.univ y
  obtain ⟨z, e, le, nm⟩ := exBig z₀ (isOpen_localGaloisSubgroup hj k')
  rw [← e] at hy ⊢
  have := z.fd
  have := finDer z (CrystallineQuotientIdeal R ρ k k' P h)
  obtain ⟨m, e, he⟩ := exists_finite_family_derivation_eq_sum z.x (OE z.F).val.toRingHom (algebraMap_mem_derivationVanishingSet (CrystallineQuotientIdeal R ρ k k' P h))
  rw [tanDer]
  refine (derGe S hj fd' kk z (hy.trans z.ker.le) le nm).trans (finrank_derivations_baseChange _ _ e fun r => ?_).ge
  obtain ⟨c, hc⟩ := he r
  exact ⟨fun i => toE _ (c i), hc⟩
end
end TotallyRealModularity.H.d
end
