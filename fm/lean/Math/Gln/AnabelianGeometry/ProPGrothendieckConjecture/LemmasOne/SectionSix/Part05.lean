import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionOne.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Lemmas

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} (Λ : Lw b a ε k)
theorem r_q : (∀ e, Λ.Y.I 0 (Λ.Y.I 1 e) = -Λ.Y.I 1 (Λ.Y.I 0 e)) ∧ ∃ m : Fin 2 → ℤ, ∀ i, m i ≠ 0 ∧ ∀ e, Λ.Y.I i (Λ.Y.I i e) = m i • e := by
  refine Exists.elim Λ.Y.tt.2.1.2.2.2.1 fun m y => Exists.elim y fun n z => ?_
  have u := r_q0 Λ.Y.β Λ.Y.be.1 (fun s => Λ.Y.I s) Λ.Y.I' Λ.Y.tt.2.2
  exact ⟨u.1 Λ.Y.tt.2.1.2.2.1, ![m, n], Fin.forall_fin_two.2 ⟨⟨z.1, u.2 0 m z.2.2.1⟩, z.2.1, u.2 1 n z.2.2.2⟩⟩
theorem r_pi (x) : Λ.E.V.π x = ((ε : ℤ) * l) ^ Λ.f • x := by
  obtain ⟨h1, h2, h3, h4⟩ := legendre_parameter_rationality Λ.E
  exact (hC3 l Λ.f k Λ.ρ Λ.R Λ.E.K ℚ_[l] (Fin 0) Λ.P Λ.E.D Λ.E.C Λ.E.V _ ε Fin.elim0 h3 h1 h2 h4 (hG4 l Λ.f 0 k Λ.ρ Λ.R Ω κ Ω Λ.B Λ.P b a ε Λ.E Λ.Y).1 linearIndependent_empty_type).1 x
set_option maxHeartbeats 800000 in
theorem r_B {x : End ℚ_[l] Λ.E.toSv.Z} (h : x ∈ AddSubgroup.closure {1, Λ.Y.I 0, Λ.Y.I 1, Λ.Y.I 0 * Λ.Y.I 1}) (i) : x * Λ.Y.I i ∈ AddSubgroup.closure {1, Λ.Y.I 0, Λ.Y.I 1, Λ.Y.I 0 * Λ.Y.I 1} := by
  have c := (r_q Λ).1
  refine Exists.elim (r_q Λ).2 fun m hm => ?_
  have c' : Λ.Y.I 1 * Λ.Y.I 0 = -(Λ.Y.I 0 * Λ.Y.I 1) := LinearMap.ext fun e => (neg_eq_iff_eq_neg.1 (c e).symm :)
  have s : ∀ i, Λ.Y.I i * Λ.Y.I i = m i • 1 := fun i => LinearMap.ext (hm i).2
  exact r_B0 Λ.Y.I m c' s h i
variable {Λ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ} {S : Sv Λ.P r} (X : ModelInDiscsAtInfinity M τ S.C)
theorem comp_mem_rationalPullbacks {j} (h : j ∈ RationalPullbacks Λ.Y X) (i) : j ∘ₗ Λ.Y.I i ∈ RationalPullbacks Λ.Y X :=
  ⟨fun z => (h.1 _).trans (congrArg j ((r_pi Λ (Λ.Y.I i z)).trans ((map_zsmul (Λ.Y.I i) _ z).symm.trans (congrArg (Λ.Y.I i) (r_pi Λ z).symm)))), fun x o => (h.2 x o).imp fun N n => ⟨n.1, r_B Λ n.2 i⟩⟩
theorem r_th (γ z) : Λ.P.θ (S.V.lg γ z) = po (S.C.co (lg0 S z)) γ := ((S.V.pe γ).2 z).2.1
theorem r_h {x : S.K} (h : S.C.h x = x) (o : ∀ γ ∈ S.D.Γ, po (S.C.co x) γ = 0) : x = 0 := by
  obtain ⟨u, v⟩ := (S.C.ft x).2.2.2.1 h
  rw [← h]
  exact (((S.C.sp x).2.2.2.2.1).1 ((S.C.ft x).2.1.2 (funext fun γ => (em _).elim (o γ) (v γ)))).1
theorem projection_log_eq_log (z) : S.C.h (lg0 S z) = lg0 S z := by
  obtain ⟨x, -, n, -, e⟩ := (((hN1 S.K S.C.toCe).2.2 1 zero_le_one).1 _).1 (z.1 0).2
  rw [show lg0 S z = _ from (congrArg S.V.L e).trans (S.V.md.2.2.1 _ (by simpa [U1] using n))]
  exact splitting_h_h S.C _
theorem r_e0 {e} (h : Λ.P.θ (Λ.E.V.lg (0, 0) e) = 0) : lg0 Λ.E.toSv e = 0 := r_h (projection_log_eq_log e) fun γ o => by
  rw [(legendre_parameter_rationality Λ.E).2.2.1, Finset.mem_singleton] at o
  rw [o]; exact (r_th _ _).symm.trans h
theorem r_k1 (sr : M.ActsWithinComponentClasses k τ) (bl : ∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) {j} (h : j ∈ InducedHomLattice X Λ.E) (o : ∀ z, S.at z 0 = 0 → j z = 0) : j = 0 := by
  obtain ⟨n, u, u', N, bl⟩ := bl
  obtain ⟨_, _, _, _, _, -, -, -, w⟩ := hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X n u u' N bl
  refine (hK1 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X sr).2.2 j ?_ (w j h).2.2.1 o
  obtain ⟨U⟩ := hY0 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X
  clear o w
  induction h using AddSubgroup.closure_induction with
  | mem x m => obtain ⟨i, v, m⟩ := m; exact ((hU0 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X U i v).2.2 x m).1
  | zero => exact ⟨1, one_pos, 0, one_pos, fun _ _ _ => zero_mem _⟩
  | add x y _ _ p q =>
    obtain ⟨⟨s, s0, t, t1, p⟩, s', s1, t', t2, q⟩ := And.intro p q
    exact ⟨min s s', lt_min s0 s1, max t t', max_lt t1 t2, fun z n m => add_mem (ringClassFiltration_mono _ (le_max_left _ _) (p z n (ringClassFiltration_mono _ (min_le_left _ _) m)))
      (ringClassFiltration_mono _ (le_max_right _ _) (q z n (ringClassFiltration_mono _ (min_le_right _ _) m)))⟩
  | neg x _ p => obtain ⟨s, s0, t, t1, p⟩ := p; exact ⟨s, s0, t, t1, fun z n m => neg_mem (p z n m)⟩
set_option maxHeartbeats 1600000 in
theorem r_sep (nl : TorsionRankAndQuaternionAction) (up : PullbacksCommuteWithFrobenius) (p0 : P0) (bl : ∃ n u u' N, IsRationalDualBasisFamily (n := n) M k τ a u u' N) {j₀} (h : j₀ ∈ InducedHomLattice X Λ.E) (j0 : j₀ ≠ 0) (e) (o : ∀ j ∈ RationalPullbacks Λ.Y X, ∀ γ, Λ.P.θ (S.V.lg γ (j e)) = 0) : e = 0 := by
  have k1 : ∀ (c₀ c₁ : k.1) (A B : Λ.R), Λ.P.θ (Λ.P.al c₀ * A + Λ.P.al c₁ * B) = c₀ * Λ.P.θ A + c₁ * Λ.P.θ B := fun c₀ c₁ A B => by
    rw [map_add, map_mul, map_mul, (Λ.P.cs _).1, (Λ.P.cs _).1]
  have k2 : ∀ (c₀ c₁ : k.1) (A B : Λ.R), c₀ = 0 → c₁ = 0 → Λ.P.al c₀ * A + Λ.P.al c₁ * B = 0 := fun c₀ c₁ A B u v => by
    rw [u, v, map_zero, zero_mul, zero_mul, add_zero]
  have k3 : ∀ (c₀ c₁ : k.1) (A B : ℂ_[l]), c₁ = 0 → c₀ * A + c₁ * B = 0 → c₀ * A = 0 := fun c₀ c₁ A B u v => by simpa [u] using v
  have k4 : ∀ N c₀ c₁ d₀ d₁ A B C : ℂ_[l], N ≠ 0 → c₁ ≠ 0 → N * C = d₀ * A + d₁ * B → c₀ * A + c₁ * B = 0 → C = (d₀ * c₁ - d₁ * c₀) / (N * c₁) * A := fun N c₀ c₁ d₀ d₁ A B C N1 c2 u v => by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero N1 c2)]
    linear_combination c₁ * u + d₁ * v
  refine Exists.elim (nl l Ω κ b a ε k Λ).2.1 fun e₀ e1 => ?_
  have e0 := e1.1
  replace e1 := e1.2
  replace nl := (nl l Ω κ b a ε k Λ).2.2
  replace p0 := fun w => p0 l Ω κ b a ε k Λ F M τ r S X w bl
  refine Exists.elim bl fun n bl => Exists.elim bl fun u bl => Exists.elim bl fun u' bl => Exists.elim bl fun N bl => ?_
  have N0 : N ≠ 0 := ((bl (X.w 0).1).1).1.ne'
  refine Exists.elim (hU4 l Λ.f r k Λ.ρ Λ.R Ω κ F Λ.B Λ.P b a ε Λ.E Λ.Y M τ S X n u u' N bl) fun x w => Exists.elim w fun y w => Exists.elim w fun d w => Exists.elim w fun J w => Exists.elim w fun J' w0 => ?_
  have w1 := w0.1
  have w := w0.2.2.2
  have tf : ∀ {V : Type} [AddCommGroup V] [Module ℚ_[l] V] (v : V), N • v = 0 → v = 0 := fun v q => (smul_eq_zero_iff_right (Nat.cast_ne_zero.2 N0 : (N : ℚ_[l]) ≠ 0)).1 ((Nat.cast_smul_eq_nsmul _ _ _).trans q)
  have hs : Nonempty (Σ i, Fin (n i)) := by_contra fun q => j0 (tf _ ((w _ h).1.trans (Finset.sum_eq_zero fun s _ => (q ⟨s⟩).elim)))
  refine Nonempty.elim hs fun s => ?_
  have lu : J' s ∈ RationalPullbacks Λ.Y X := ⟨(up l Ω κ b a ε k Λ F M τ r S X).1 _ _ _ _ (w1 s).1 (w1 s).2.1, fun j m => (w j m).2.2.2 s⟩
  have jj : ∀ z, J s (J' s z) = N • z := fun z => LinearMap.congr_fun (((w1 s).2.2.2.1 s).trans (if_pos rfl)) z
  let L := Λ.P.θ.toAddMonoidHom.comp (Λ.E.V.lg (0, 0))
  have L0 : ∀ z, lg0 Λ.E.toSv z = 0 → L z = 0 := fun z q => (r_th _ _).trans (by rw [q, map_zero]; rfl)
  have hi : ∃ i, ∀ d : k.1, ∃ e, lg0 _ e = 0 ∧ Λ.E.V.lg (0, 0) (Λ.Y.I i e) ≠ Λ.P.al d * Λ.E.V.lg (0, 0) e := by
    by_contra! q
    have : ∀ i z, lg0 Λ.E.toSv z = 0 → lg0 Λ.E.toSv (Λ.Y.I i z) = 0 := fun i z t => Exists.elim (q i) fun d g => r_e0 ((congrArg Λ.P.θ (g z t)).trans ((map_mul Λ.P.θ _ _).trans (mul_eq_zero_of_right _ (L0 z t))))
    exact e0 (nl _ e1 (fun i => this i _ e1) (this _ _ (this _ _ e1)))
  refine Exists.elim hi fun i hi => ?_
  have g : ∃ γ, S.V.lg γ (J' s e₀) ≠ 0 := by
    by_contra! q
    refine e0 (tf _ ?_)
    exact (jj e₀).symm.trans ((congrArg (J s) ((hC2 l Λ.f r k Λ.ρ Λ.R S.K Λ.P S.D S.C S.V (J' s e₀)).2 (fun n => ((hD2 l Ω κ F b M k r S.D S.K τ S.C X).1 n).imp fun _ t => ⟨t.1, fun y u v => (t.2 y u v).1⟩) q)).trans (map_zero (J s)))
  refine Exists.elim g fun γ g => ?_
  refine Exists.elim (p0 _ (.inl ⟨_, lu, γ, rfl⟩) i hi) fun c hc => ?_
  have hc' := fun t => p0 _ (.inr ⟨_, (w _ (AddSubgroup.subset_closure ⟨_, _, (w1 s).2.2.1⟩)).2.1 t, _, lu, rfl⟩) i hi
  refine Exists.elim (Classical.axiomOfChoice hc') fun c' hc' => ?_
  let H := {e | ∀ j ∈ RationalPullbacks Λ.Y X, ∀ γ, Λ.P.θ (S.V.lg γ (j e)) = 0}
  have st : ∀ t, ∀ e ∈ H, Λ.Y.I t e ∈ H := fun t e q j m => q _ (comp_mem_rationalPullbacks X m t)
  have f1 : ∀ e ∈ H, c 0 * L e + c 1 * L (Λ.Y.I i e) = 0 := fun e q =>
    (k1 (c 0) (c 1) (Λ.E.V.lg (0, 0) e) (Λ.E.V.lg (0, 0) (Λ.Y.I i e))).symm.trans ((congrArg Λ.P.θ (hc e)).symm.trans (q _ lu γ))
  have f2 : ∀ t e, N * L (Λ.Y.I t e) = c' t 0 * L e + c' t 1 * L (Λ.Y.I i e) := fun t e => by
    have u : Λ.E.V.lg (0, 0) (Λ.Y.I t (J s (J' s e))) = _ := hc' t e
    have v : L (Λ.Y.I t (J s (J' s e))) = N * L (Λ.Y.I t e) :=
      (congrArg L ((congrArg (Λ.Y.I t) (jj e)).trans (map_nsmul (Λ.Y.I t) N e))).trans ((map_nsmul L N (Λ.Y.I t e)).trans (nsmul_eq_mul N _))
    exact v.symm.trans ((congrArg Λ.P.θ u).trans (k1 (c' t 0) (c' t 1) (Λ.E.V.lg (0, 0) e) (Λ.E.V.lg (0, 0) (Λ.Y.I i e))))
  have f3 : ∀ e ∈ H, L e = 0 := by
    by_cases c1 : c 1 = 0
    · exact fun e q => (mul_eq_zero.1 (k3 _ _ _ _ c1 (f1 e q))).resolve_left fun z => g ((hc e₀).trans (k2 _ _ _ _ (Subtype.ext z) c1))
    have ac := (r_q Λ).1
    refine Exists.elim (r_q Λ).2 fun m hm => ?_
    have c2 : (c 1 : ℂ_[l]) ≠ 0 := fun z => c1 (Subtype.ext z)
    have N1 : (N : ℂ_[l]) ≠ 0 := Nat.cast_ne_zero.2 N0
    refine r_ac L (fun t => Λ.Y.I t) m (fun t => (c' t 0 * c 1 - c' t 1 * c 0) / (N * c 1)) H (fun t => ⟨(hm t).1, fun e q => ⟨st t e q, (hm t).2 e, ?_⟩⟩) ac
    exact k4 _ _ _ _ _ _ _ _ N1 c2 (f2 t e) (f1 e q)
  exact nl e (r_e0 (f3 e o)) (fun t => r_e0 (f3 _ (st t e o))) (r_e0 (f3 _ (st 0 _ (st 1 e o))))
end ProPGrothendieck.ProPGrothendieckLemmas
