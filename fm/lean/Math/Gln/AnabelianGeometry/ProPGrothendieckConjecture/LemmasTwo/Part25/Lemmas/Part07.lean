import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.EquivariantMapsBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.OperatorCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.LinearFunctional

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.S
open Module Function Filter ProPGrothendieck.AbsoluteGenusZero.N
theorem fitting_decomposition_exists {k A : Type} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A] (F : End k A) (x : A) :
    ∃ (n : ℕ) (x₀ y : A), (F ^ (n + 1)) x₀ = 0 ∧ x = x₀ + (F ^ (n + 1)) y := by
  obtain ⟨n, hn, n1⟩ := (F.eventually_isCompl_ker_pow_range_pow.and (eventually_ge_atTop 1)).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' n1
  obtain ⟨x₀, h0, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 (hn.sup_eq_top ▸ Submodule.mem_top : x ∈ _)
  exact ⟨n, x₀, y, h0, e.symm⟩
section
variable {p : ℕ} [Fact p.Prime] {G E M : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup M] [Module ℚ_[p] M] {C : Cy p G E} {g : G → End ℚ_[p] M}
  {L : Submodule (RationalSubfieldOfPadics p) (M →ₗ[ℚ_[p]] E)} {S : Set G} {d δ : G} {m N : ℕ}
theorem t3_inv (h : δ ∈ C.I) : C.t δ * C.t δ⁻¹ = 1 ∧ C.t δ⁻¹ * C.t δ = 1 :=
  ⟨by rw [← C.mul.2 _ h _ (inv_mem h), mul_inv_cancel, C.mul.1], by rw [← C.mul.2 _ (inv_mem h) _ h, inv_mul_cancel, C.mul.1]⟩
theorem t3_fix (so : C.DeterminantHypotheses g L S d m N) (hS : S = {d, δ}) (ex : ∃ j ∈ L, j ≠ 0 ∧ j ∘ₗ g δ = C.t δ ∘ₗ j) : ∀ j ∈ C.EquivariantMaps₂ g, j ∘ₗ g δ = C.t δ ∘ₗ j := by
  obtain ⟨-, -, hD, -, -, hs, -⟩ := s1_holds p G E M C g L S d m N so _ rfl
  have δI : δ ∈ C.I := so.dk.1 (hS ▸ Or.inr rfl)
  have dI : d ∈ C.I := so.dk.1 so.dk.2.1
  set D := Submodule.span ℚ_[p] (L : Set (M →ₗ[ℚ_[p]] E))
  have kq : ∀ i, ∀ j ∈ D, C.q i ∘ₗ j ∈ D := fun i =>
    show D ≤ D.comap (LinearMap.llcomp ℚ_[p] M E E (C.q i)) from Submodule.span_le.2 fun x hx => Submodule.subset_span ((so.la.2.2 x hx).1 i)
  have kt : ∀ σ ∈ C.I, ∀ j ∈ D, C.t σ⁻¹ ∘ₗ j ∘ₗ g σ ∈ D := fun σ hσ =>
    show D ≤ D.comap (LinearMap.llcomp ℚ_[p] M E E (C.t σ⁻¹) ∘ₗ LinearMap.lcomp ℚ_[p] E (g σ)) from
      Submodule.span_le.2 fun x hx => Submodule.subset_span ((so.la.2.2 x hx).2 σ hσ)
  let N₀ : Submodule ℚ_[p] (M →ₗ[ℚ_[p]] E) :=
    { carrier := {j | j ∈ D ∧ j ∘ₗ g δ = C.t δ ∘ₗ j}
      add_mem' := fun a b => ⟨D.add_mem a.1 b.1, by rw [LinearMap.add_comp, LinearMap.comp_add, a.2, b.2]⟩
      zero_mem' := ⟨D.zero_mem, by rw [LinearMap.zero_comp, LinearMap.comp_zero]⟩
      smul_mem' := fun c _ a => ⟨D.smul_mem c a.1, by rw [LinearMap.smul_comp, LinearMap.comp_smul, a.2]⟩ }
  have t1 : C.t d⁻¹ = 1 := by
    have := (t3_inv dI).1
    rwa [so.dk.2.2.1, one_mul] at this
  have kp : C.IsStableMapSet g S N₀ := fun j hj => ⟨fun i => ⟨kq i j hj.1, (congrArg (C.q i ∘ₗ ·) hj.2).trans (congrArg (· ∘ₗ j) ((C.anticommutingUnits.1 i).2 δ δI).eq.symm)⟩, fun σ hσ => by
    rw [hS] at hσ
    obtain rfl | rfl := hσ
    · refine ⟨kt _ dI j hj.1, ?_⟩
      simp only [t1, End.one_eq_id, LinearMap.id_comp]
      exact (congrArg (j ∘ₗ ·) (so.dk.2.2.2.2 δ δI).eq.symm).trans (congrArg (· ∘ₗ g σ) hj.2)
    · have : C.t σ⁻¹ ∘ₗ j ∘ₗ g σ = j := by
        rw [hj.2]
        exact (congrArg (· ∘ₗ j) (t3_inv δI).2).trans (LinearMap.id_comp j)
      rw [this]
      exact hj⟩
  obtain ⟨j, hj, j0, e⟩ := ex
  have hN := (hs N₀ (fun j h => h.1) kp).resolve_left fun h => j0 ((Submodule.mem_bot _).1 (h.le (⟨Submodule.subset_span hj, e⟩ : j ∈ N₀)))
  exact fun j hj => (hN.ge (hD.ge hj) : j ∈ N₀).2
end
open LinearMap in
theorem t3_holds : T3 := by
  intro p _ G E M _ _ _ _ _ C g L S d m N so δ hS ex U _ _ _ r L' Ψ W B idp fd lq n0 h hB h1 hδ
  obtain ⟨-, -, hD, -⟩ := s1_holds p G E M C g L S d m N so _ rfl
  have fx := t3_fix so hS ex
  have δS : δ ∈ S := hS ▸ Or.inr rfl
  obtain ⟨ti, ti'⟩ := t3_inv (so.dk.1 δS)
  obtain ⟨β, hβ⟩ : ∃ β : G → End ℚ_[p] (Fin r → U), ∀ γ w i, β γ w i = ∑ k, B γ i k (w k) := ⟨fun γ => LinearMap.pi fun i => ∑ k, B γ i k ∘ₗ proj k, fun γ w i => by simp⟩
  obtain ⟨W₀, hW⟩ : ∃ W₀, W₀ = ⨆ ψ ∈ Ψ, ψ.range := ⟨_, rfl⟩
  rw [← hW] at hB
  have mw : ∀ ψ ∈ Ψ, ∀ v, ψ v ∈ W₀ := fun ψ a v => hW ▸ Submodule.mem_iSup_of_mem ψ (Submodule.mem_iSup_of_mem a ⟨v, rfl⟩)
  have ind : ∀ T : Submodule ℚ_[p] (Fin r → U), (∀ ψ ∈ Ψ, ∀ v, ψ v ∈ T) → W₀ ≤ T := fun T o => hW.le.trans (iSup₂_le fun ψ a => by rintro _ ⟨v, rfl⟩; exact o ψ a v)
  have top : ∀ T : Submodule ℚ_[p] W₀, (∀ ψ a v, ⟨_, mw ψ a v⟩ ∈ T) → T = ⊤ := fun T o => eq_top_iff.2 fun w _ => by
    obtain ⟨w', a, b⟩ := ind (T.map W₀.subtype) (fun ψ a v => ⟨_, o ψ a v, rfl⟩) w.2
    exact Subtype.ext b ▸ a
  have bψ : ∀ γ ∈ insert 1 S, ∀ ψ ∈ Ψ, ∀ v, β γ (ψ v) = ψ (g γ v) := fun γ o ψ a v => funext fun i => (hβ _ _ _).trans ((hB γ o).2.1 ψ a v i).symm
  have bZ : ∀ a, β 1 a ∈ W₀ ⊔ W := fun a => by
    rw [show β 1 a = ∑ k, fun i => B 1 i k (a k) from funext fun i => by rw [hβ, Finset.sum_apply]]
    exact sum_mem fun k _ => (hB 1 (.inl rfl)).2.2.2 _ k
  have bW₀ : ∀ γ ∈ insert 1 S, ∀ a ∈ W₀, β γ a ∈ W₀ := fun γ o => ind (W₀.comap (β γ)) fun ψ a v => by
    rw [Submodule.mem_comap, bψ γ o ψ a]
    exact mw ψ a _
  have P1 : ∀ a ∈ W₀ ⊔ W, β 1 a = a := show W₀ ⊔ W ≤ eqLocus (β 1) LinearMap.id from
    sup_le (ind _ fun ψ a v => (bψ 1 (.inl rfl) ψ a v).trans (by rw [so.ac.2.2.1]; rfl)) fun w a => funext fun i => (hβ 1 w i).trans (h1 w a i)
  obtain ⟨s, hs⟩ : ∃ s : Fin r → U →ₗ[ℚ_[p]] Fin r → U, s = fun i => single ℚ_[p] (fun _ => U) i := ⟨_, rfl⟩
  have sm : ∀ (x : (Fin r → U) →ₗ[ℚ_[p]] E) a, ∑ i, (x ∘ₗ s i) (a i) = x a := fun x a => by
    simp only [hs, LinearMap.comp_apply, coe_single, ← map_sum, Finset.univ_sum_single]
  have bs : ∀ γ k u i, β γ (s k u) i = B γ i k u := fun γ k u i => by
    rw [hβ, Finset.sum_eq_single k (fun b _ hb => by simp [hs, Pi.single_eq_of_ne hb]) (by simp)]
    simp [hs]
  have ps : ∀ j ∈ L', ∀ i k, j ∘ₗ proj i ∘ₗ s k ∈ L' := fun j a i k => by
    by_cases e : i = k
    · exact Set.mem_of_eq_of_mem (LinearMap.ext fun u => by simp [hs, e]) a
    · exact Set.mem_of_eq_of_mem (LinearMap.ext fun u => by simp [hs, Pi.single_eq_of_ne e]) L'.zero_mem
  obtain ⟨Λ, mΛ⟩ : ∃ Λ : Submodule (RationalSubfieldOfPadics p) ((Fin r → U) →ₗ[ℚ_[p]] E), ∀ x, x ∈ Λ ↔ ∀ i, x ∘ₗ s i ∈ L' :=
    ⟨⨅ i, L'.comap ((lcomp ℚ_[p] E (s i)).restrictScalars (RationalSubfieldOfPadics p)), fun x => Submodule.mem_iInf _⟩
  have gen : ∀ j ∈ L', ∀ i, j ∘ₗ proj i ∈ Λ := fun j a i => (mΛ _).2 (ps j a i)
  have opΛ : ∀ γ ∈ insert 1 S, ∀ x ∈ Λ, C.t γ⁻¹ ∘ₗ x ∘ₗ β γ ∈ Λ := fun γ o x hx => (mΛ _).2 fun k =>
    Set.mem_of_eq_of_mem (LinearMap.ext fun u => by
      change C.t γ⁻¹ (x (β γ (s k u))) = _
      rw [← sm x, map_sum, LinearMap.sum_apply]
      simp only [bs, LinearMap.comp_apply]) (sum_mem fun i (_ : i ∈ Finset.univ) => (hB γ o).1 i k _ ((mΛ x).1 hx i))
  have o1 : ∀ x ∈ Λ, x ∘ₗ β 1 ∈ Λ := fun x hx => by simpa only [inv_one, C.mul.1, End.one_eq_id, LinearMap.id_comp] using opΛ 1 (.inl rfl) x hx
  have idΛ : IndependenceExtendsToPadics Λ := fun n x hx => s5_holds p r E U (Fin r → U) L' (fun i => proj i) s idp (by rw [hs]; exact iSup_range_single _ _) ps n x fun i => by
    rw [show x i = ∑ k, (x i ∘ₗ s k) ∘ₗ proj k from LinearMap.ext fun a => by rw [LinearMap.sum_apply]; exact (sm _ a).symm]
    exact sum_mem fun k _ => Submodule.subset_span ⟨_, (mΛ _).1 (hx i) k, k, rfl⟩
  have : FiniteDimensional (RationalSubfieldOfPadics p) Λ := Module.Finite.of_injective
    (LinearMap.pi fun i => ((lcomp ℚ_[p] E (s i)).restrictScalars (RationalSubfieldOfPadics p)).restrict (p := Λ) (q := L') fun x hx => (mΛ x).1 hx i) fun x y e =>
      Subtype.ext (LinearMap.ext fun a => by
        rw [← sm x.1, ← sm y.1]
        exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (congrArg Subtype.val (congrFun e i)) _)
  have eqΛ : ∀ x ∈ Λ, ∀ ψ ∈ Ψ, x ∘ₗ ψ ∈ C.EquivariantMaps₂ g := fun x hx ψ a => hD.le (by
    rw [show x ∘ₗ ψ = ∑ i, (x ∘ₗ s i) ∘ₗ proj i ∘ₗ ψ from LinearMap.ext fun v => by rw [LinearMap.sum_apply]; exact (sm x (ψ v)).symm]
    exact sum_mem fun i _ => hD.ge (((h ψ a).2 i).2 _ ((mΛ x).1 hx i)))
  obtain ⟨F, hF⟩ : ∃ F : End (RationalSubfieldOfPadics p) Λ, ∀ x a, (F x).1 a = C.t δ⁻¹ (x.1 (β δ a)) - x.1 a :=
    ⟨((llcomp ℚ_[p] _ E E (C.t δ⁻¹) ∘ₗ lcomp ℚ_[p] E (β δ) - LinearMap.id).restrictScalars (RationalSubfieldOfPadics p)).restrict fun x hx => Λ.sub_mem (opΛ δ (.inr δS) x hx) hx, fun _ _ => rfl⟩
  have ka : ∀ (n : ℕ) (x : Λ), (F ^ n) x = 0 → ∀ w ∈ W, x.1 w = 0 := fun n => by
    induction n with
    | zero =>
      intro x hx w _
      rw [show x = 0 from hx]
      rfl
    | succ n ih =>
      intro x hx w hw
      have e := ih (F x) (by rwa [pow_succ] at hx)
      refine (sm x.1 w).symm.trans (hδ (fun i => ⟨_, Submodule.subset_span ((mΛ _).1 x.2 i)⟩) (fun w hw => ?_) w hw)
      change ∑ i, (x.1 ∘ₗ s i) (∑ k, B δ i k (w k)) = C.t δ (∑ i, (x.1 ∘ₗ s i) (w i))
      simp only [← hβ]
      rw [sm, sm, ← sub_eq_zero.1 ((hF x w).symm.trans (e w hw))]
      exact (LinearMap.congr_fun ti _).symm
  have kb : ∀ z : Λ, ∀ ψ ∈ Ψ, ∀ v, (F z).1 (ψ v) = 0 := fun z ψ a v => by
    rw [hF, bψ δ (.inr δS) ψ a, show z.1 (ψ (g δ v)) = C.t δ (z.1 (ψ v)) from LinearMap.congr_fun (fx _ (eqΛ _ z.2 ψ a)) v]
    exact sub_eq_zero.2 (LinearMap.congr_fun ti' _)
  let K : Submodule ℚ_[p] ((Fin r → U) →ₗ[ℚ_[p]] E) :=
    { carrier := {x | (∀ w ∈ W, x w = 0) ∧ ∀ a, x (β 1 a) = x a}
      add_mem' := fun a b => ⟨fun w o => by rw [LinearMap.add_apply, a.1 w o, b.1 w o, add_zero], fun w => by rw [LinearMap.add_apply, LinearMap.add_apply, a.2, b.2]⟩
      zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
      smul_mem' := fun c _ a => ⟨fun w o => by rw [LinearMap.smul_apply, a.1 w o, smul_zero], fun w => by rw [LinearMap.smul_apply, LinearMap.smul_apply, a.2]⟩ }
  have mK : ∀ x : (Fin r → U) →ₗ[ℚ_[p]] E, (∀ w ∈ W, x w = 0) → x ∘ₗ β 1 ∈ K := fun x z =>
    ⟨fun w o => (congrArg x (P1 w (Submodule.mem_sup_right o))).trans (z w o), fun a => congrArg x (P1 _ (bZ a))⟩
  let ρ := lcomp ℚ_[p] E W₀.subtype
  obtain ⟨L₀, m0⟩ : ∃ L₀ : Submodule (RationalSubfieldOfPadics p) (W₀ →ₗ[ℚ_[p]] E), ∀ x, x ∈ L₀ ↔ ∃ y, (y ∈ Λ ∧ y ∈ K) ∧ y ∘ₗ W₀.subtype = x :=
    ⟨(Λ ⊓ K.restrictScalars (RationalSubfieldOfPadics p)).map (ρ.restrictScalars (RationalSubfieldOfPadics p)), fun _ => Iff.rfl⟩
  have in0 : ∀ x ∈ Λ, (∀ w ∈ W, x w = 0) → x ∘ₗ W₀.subtype ∈ L₀ := fun x hx z =>
    (m0 _).2 ⟨_, ⟨o1 x hx, mK x z⟩, LinearMap.ext fun a => congrArg x (P1 _ (Submodule.mem_sup_left a.2))⟩
  have key : ∀ x ∈ Λ, x ∘ₗ W₀.subtype ∈ L₀ := fun x hx => by
    obtain ⟨n, x₀, y, e0, e⟩ := fitting_decomposition_exists F ⟨x, hx⟩
    rw [pow_succ', End.mul_apply] at e
    refine Set.mem_of_eq_of_mem (y := x₀.1 ∘ₗ W₀.subtype) (LinearMap.ext fun a => ind (eqLocus x x₀.1) (fun ψ b v => ?_) a.2) (in0 _ x₀.2 (ka _ _ e0))
    exact (LinearMap.congr_fun (congrArg Subtype.val e) (ψ v)).trans ((congrArg (x₀.1 (ψ v) + ·) (kb _ ψ b v)).trans (add_zero _))
  have id0 : IndependenceExtendsToPadics L₀ := fun n x hx li => by
    choose y hy e using fun i => (m0 _).1 (hx i)
    obtain rfl : x = ρ ∘ y := (funext e).symm
    refine (idΛ n y (fun i => (hy i).1) (LinearIndependent.of_comp (ρ.restrictScalars (RationalSubfieldOfPadics p)) li)).map (Submodule.disjoint_def.2 fun z a b => LinearMap.ext fun u => ?_)
    have k : z ∈ K := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hy i).2) a
    exact (k.2 u).symm.trans ((sup_le (fun w o => LinearMap.congr_fun (mem_ker.1 b) ⟨w, o⟩) k.1 : W₀ ⊔ W ≤ ker z) (bZ u))
  have : ∀ γ, ∃ e : End ℚ_[p] W₀, γ ∈ S → ∀ a, (e a).1 = β γ a.1 := fun γ => by
    by_cases o : γ ∈ S
    · exact ⟨(β γ).restrict (bW₀ γ (.inr o)), fun _ _ => rfl⟩
    · exact ⟨0, fun n => (o n).elim⟩
  choose g' hg using this
  let c : (M →ₗ[ℚ_[p]] W₀) →ₗ[ℚ_[p]] M →ₗ[ℚ_[p]] Fin r → U := llcomp _ _ _ _ W₀.subtype
  obtain ⟨ψ, a, b, f⟩ := s4_of s1_holds p G E M C g L S d m N so W₀ g' L₀ (Ψ.comap c) id0
    (fun o => n0 (eq_bot_iff.2 fun ψ a => LinearMap.ext fun v => funext fun i => ((h ψ a).2 i).1 v fun j b => LinearMap.congr_fun (o.le (key _ (gen j b i))) ⟨_, mw ψ a v⟩))
    (fun x o => by
      obtain ⟨y, hy, rfl⟩ := (m0 x).1 o
      exact ⟨fun i => key (C.q i ∘ₗ y) ((mΛ _).2 fun k => lq _ ((mΛ y).1 hy.1 k) i), fun σ o =>
        Set.mem_of_eq_of_mem (y := (C.t σ⁻¹ ∘ₗ y ∘ₗ β σ) ∘ₗ W₀.subtype) (LinearMap.ext fun u => congrArg (fun w => C.t σ⁻¹ (y w)) (hg σ o u)) (key _ (opΛ σ (.inr o) y hy.1))⟩)
    (top _ fun ψ a v => Submodule.mem_iSup_of_mem (ψ.codRestrict W₀ (mw ψ a)) (Submodule.mem_iSup_of_mem a ⟨v, rfl⟩))
    fun ψ a => ⟨(h _ a).1, fun σ o => LinearMap.ext fun v => Subtype.ext ((bψ σ (.inr o) _ a v).symm.trans (hg σ o _).symm), fun x o => by
      obtain ⟨y, hy, rfl⟩ := (m0 x).1 o
      exact eqΛ y hy.1 _ a⟩
  exact ⟨_, a, fun o => b (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun o v)), fun j n i => f _ (key _ (gen j n i))⟩
end ProPGrothendieck.MotivicMarkedExtensions.S
