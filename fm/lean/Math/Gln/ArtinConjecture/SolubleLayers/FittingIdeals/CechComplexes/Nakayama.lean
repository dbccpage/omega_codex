import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.FixedVectors
noncomputable section
namespace ArtinSoluble.R.Glue
open Function
variable {S Υ A B C : Type} [CommRing S] [Group Υ] [Fintype Υ] [AddCommGroup A] [Module S A]
  [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C] {v : S} {p : ℕ} [Fact p.Prime]

structure Nice (v : S) (A : Type) [AddCommGroup A] [Module S A] : Prop where
  sum : ∀ a : ℕ → A, ∃ x : ℕ → A, ∀ n, x n = a n + v • x (n + 1)
  sep : ∀ x : ℕ → A, (∀ n, x n = v • x (n + 1)) → x 0 = 0
  tf : ∀ x : A, v • x = 0 → x = 0
  nat : ∀ n : ℕ, n ≠ 0 → ∀ x : A, n • x = 0 → x = 0

theorem Nice.retract (h : Nice v B) (i : A →ₗ[S] B) (r : B →ₗ[S] A) (e : ∀ x, r (i x) = x) : Nice v A where
  sum a := by
    obtain ⟨x, hx⟩ := h.sum (i ∘ a)
    exact ⟨r ∘ x, fun n => by simpa [e] using congrArg r (hx n)⟩
  sep x hx := by simpa [e] using congrArg r (h.sep (i ∘ x) fun n => by simpa using congrArg i (hx n))
  tf x hx := by simpa [e] using congrArg r (h.tf (i x) (by simpa using congrArg i hx))
  nat n hn x hx := by simpa [e] using congrArg r (h.nat n hn (i x) (by simpa using congrArg i hx))

theorem Nice.pi {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)] (h : ∀ i, Nice v (M i)) :
    Nice v (∀ i, M i) where
  sum a := by
    choose x hx using fun i => (h i).sum (a · i)
    exact ⟨fun n i => x i n, fun n => funext fun i => hx i n⟩
  sep x hx := funext fun i => (h i).sep (x · i) fun n => congrFun (hx n) i
  tf x hx := funext fun i => (h i).tf _ (congrFun hx i)
  nat n hn x hx := funext fun i => (h i).nat n hn _ (congrFun hx i)

theorem Nice.prod (h : Nice v A) (k : Nice v B) : Nice v (A × B) where
  sum a := by
    obtain ⟨x, hx⟩ := h.sum fun n => (a n).1
    obtain ⟨y, hy⟩ := k.sum fun n => (a n).2
    exact ⟨fun n => (x n, y n), fun n => Prod.ext (hx n) (hy n)⟩
  sep x hx := Prod.ext (h.sep (fun n => (x n).1) fun n => congrArg Prod.fst (hx n))
    (k.sep (fun n => (x n).2) fun n => congrArg Prod.snd (hx n))
  tf x hx := Prod.ext (h.tf _ (congrArg Prod.fst hx)) (k.tf _ (congrArg Prod.snd hx))
  nat n hn x hx := Prod.ext (h.nat n hn _ (congrArg Prod.fst hx)) (k.nat n hn _ (congrArg Prod.snd hx))

theorem Nice.isAddTorsionFree (h : Nice v A) : IsAddTorsionFree A :=
  ⟨fun n hn x y e => sub_eq_zero.1 (h.nat n hn _ (by simpa [smul_sub, sub_eq_zero] using e))⟩

theorem Nice.approx (hA : Nice v A) (hB : Nice v B) (α : A →ₗ[S] B) (K : Set B)
    (h : ∀ b ∈ K, ∃ a, ∃ b' ∈ K, b = α a + v • b') {b} (hb : b ∈ K) : ∃ a, α a = b := by
  choose! a t ht e using h
  obtain ⟨x, hx⟩ := hA.sum fun n => a (t^[n] b)
  refine ⟨x 0, sub_eq_zero.1 (hB.sep (fun n => α (x n) - t^[n] b) fun n => ?_)⟩
  have := e _ (Set.MapsTo.iterate (f := t) ht n hb)
  rw [iterate_succ_apply', hx n, map_add, map_smul]
  linear_combination (norm := module) -this

theorem norm_apply (ρ : Representation S Υ A) (x) : ρ.norm x = ∑ g, ρ g x := by simp [Representation.norm]

theorem map_norm {ρ : Representation S Υ A} {σ : Representation S Υ B} {F : Type} [FunLike F A B]
    [AddMonoidHomClass F A B] (α : F) (h : ∀ g x, α (ρ g x) = σ g (α x)) (x) : α (ρ.norm x) = σ.norm (α x) := by
  simp [norm_apply, h]

theorem onto_of_norms (hΥ : IsPGroup p Υ) (ρ : Representation S Υ A) (σ : Representation S Υ B)
    (hA : ∀ x : A, p • x = 0) (hB : ∀ x : B, p • x = 0) (α : A →ₗ[S] B) (hα : ∀ g x, α (ρ g x) = σ g (α x))
    (h : ∀ b, (∀ g, σ g b = b) → ∃ a, α (ρ.norm a) = b) (b : B) : ∃ a, α a = b ∧ (σ.norm b = 0 → ρ.norm a = 0) := by
  have : Module (ZMod p) A := AddCommGroup.zmodModule hA
  have : Module (ZMod p) B := AddCommGroup.zmodModule hB
  obtain ⟨s, hs⟩ : ∃ s : B →+ A, ∀ b, (∃ a, α (ρ.norm a) = b) → α (ρ.norm (s b)) = b := by
    let φ := (α ∘ₗ ρ.norm).toAddMonoidHom.toZModLinearMap p
    obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
    obtain ⟨s, rfl⟩ := s.exists_extend
    exact ⟨s, fun b hb => congrArg Subtype.val (LinearMap.congr_fun hs ⟨b, hb⟩)⟩
  obtain ⟨t, ht, ht'⟩ : ∃ t : B →+ A, (∀ g x, t (σ g x) = ρ g (t x)) ∧ ∀ b, (∀ g, σ g b = b) → α (t b) = b := by
    refine ⟨.mk' (fun b => ∑ g, ρ g (s (σ g⁻¹ b))) (by simp [Finset.sum_add_distrib]), fun g x => ?_, fun b hb => ?_⟩
    · simp only [AddMonoidHom.mk'_apply, map_sum]
      exact (Fintype.sum_equiv (.mulLeft g) _ _ (by simp)).symm
    · simpa only [AddMonoidHom.mk'_apply, hb, norm_apply] using hs b (h b hb)
  obtain ⟨T, hT⟩ : ∃ T : Module.End (ZMod p) B, ∀ b, T b = b - α (t b) :=
    ⟨(AddMonoidHom.id B - α.toAddMonoidHom.comp t).toZModLinearMap p, fun _ => rfl⟩
  have hTn (n : ℕ) g b : (T ^ n) (σ g b) = σ g ((T ^ n) b) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ', ih, hT, ht, hα]
  have nil : ∀ᶠ n : ℕ in Filter.atTop, (T ^ n) b = 0 := by
    refine Local.unipotent_induction (Local.toZModRepresentation p σ) ⊥ hΥ
      { carrier := {b | ∀ᶠ n : ℕ in Filter.atTop, (T ^ n) b = 0}
        zero_mem' := .of_forall fun _ => map_zero _
        add_mem' := fun x y => (Filter.Eventually.and x y).mono fun n e => by simp [e]
        smul_mem' := fun c _ x => Filter.Eventually.mono x fun n e => by simp [e] }
      (fun g w hw => Filter.Eventually.mono hw fun n e => (hTn n g w).trans (by simp [e])) (fun w _ hw => ?_) (w := b) (by simp)
    obtain ⟨n, hn : ∀ g, (T ^ n) (σ g w - w) = 0⟩ := (Filter.eventually_all.2 hw).exists
    refine Filter.eventually_atTop.2 ⟨n + 1, fun k hk => Module.End.pow_map_zero_of_le hk ?_⟩
    rw [pow_succ', Module.End.mul_apply, hT, ht' _ (by simpa [hTn, sub_eq_zero] using hn), sub_self]
  obtain ⟨n, hn⟩ := nil.exists
  clear nil
  induction n generalizing b with
  | zero => exact ⟨0, by simpa using hn.symm, by simp⟩
  | succ n ih =>
    obtain ⟨a, e, e'⟩ := ih (T b) hn
    refine ⟨a + t b, by simp [e, hT], fun k => ?_⟩
    have : ρ.norm (t b) = 0 := by rw [← map_norm t ht, k, map_zero]
    rw [map_add, this, add_zero, e']
    rw [hT, map_sub, k, ← map_norm α hα, this]; simp

theorem exists_quot (v : S) (ρ : Representation S Υ A) : ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module S Q)
    (σ : Representation S Υ Q) (π : A →ₗ[S] Q), Surjective π ∧ (∀ x, π x = 0 ↔ ∃ y, v • y = x) ∧
      ∀ g x, π (ρ g x) = σ g (π x) :=
  ⟨_, _, _, ρ.quotient (LinearMap.range (LinearMap.lsmul S A v)) fun g _ ⟨y, e⟩ => ⟨ρ g y, by simp [← e]⟩,
    Submodule.mkQ _, Submodule.mkQ_surjective _, fun _ => Submodule.Quotient.mk_eq_zero _, fun _ _ => rfl⟩

variable (Υ v) in
structure Obj where
  (M M' : Type)
  [add : AddCommGroup M]
  [add' : AddCommGroup M']
  [mod : Module S M]
  [mod' : Module S M']
  ρ : Representation S Υ M
  ν : M →ₗ[S] M'
  nice : Nice v M
  ind : ∃ θ : M →ₗ[S] M, ∀ x, ∑ g, ρ g (θ (ρ g⁻¹ x)) = x
  surj : Surjective ν
  ker : ∀ x, ν x = 0 ↔ ∃ y, v • y = ρ.norm x

attribute [instance] Obj.add Obj.add' Obj.mod Obj.mod'

structure Mor (X Y : Obj Υ v) where
  f : X.M →ₗ[S] Y.M
  f' : X.M' →ₗ[S] Y.M'
  equiv : ∀ g x, f (X.ρ g x) = Y.ρ g (f x)
  comm : ∀ x, Y.ν (f x) = f' (X.ν x)

variable {X Y Z : Obj Υ v}

def Mor.Lifts (α : Mor X Y) : Prop := ∀ x, α.f' x = 0 → ∃ y, α.f y = 0 ∧ X.ν y = x

theorem Obj.ν_ρ (g x) : X.ν (X.ρ g x) = X.ν x := by
  rw [← sub_eq_zero, ← map_sub, X.ker]; exact ⟨0, by simp⟩

theorem devissage (hΥ : IsPGroup p Υ) (hp : v ∣ p) (α : Mor X Y) (β : Mor Y Z) (h0 : ∀ x, β.f (α.f x) = 0)
    (ex : ∀ y, β.f' y = 0 → ∃ x, α.f' x = y) : (∀ y, β.f y = 0 → ∃ x, α.f x = y) ∧ α.Lifts := by
  have key y (hy : β.f y = 0) : ∃ x y', y = α.f x + v • y' ∧ (Y.ν y = 0 → X.ν x = 0) := by
    obtain ⟨A, _, _, ρ, π, sπ, kπ, eπ⟩ := exists_quot v X.ρ
    obtain ⟨B, _, _, σ, ϖ, sϖ, kϖ, eϖ⟩ := exists_quot v Y.ρ
    obtain ⟨c, hc⟩ := hp
    let K := (LinearMap.ker β.f).map ϖ
    let τ := σ.subrepresentation K fun g _ ⟨y, (hy : _ = _), e⟩ => ⟨Y.ρ g y, by simp [β.equiv, hy], by simp [← e, eϖ]⟩
    obtain ⟨a, ha⟩ : ∃ a : A →ₗ[S] K, ∀ x, (a (π x)).1 = ϖ (α.f x) :=
      ⟨(LinearMap.ker π).liftQ ((ϖ ∘ₗ α.f).codRestrict K fun x => ⟨_, h0 x, rfl⟩) (fun x hx => by
        obtain ⟨y, rfl⟩ := (kπ x).1 hx
        exact Subtype.ext ((kϖ _).2 ⟨α.f y, by simp⟩)) ∘ₗ (π.quotKerEquivOfSurjective sπ).symm.toLinearMap,
        fun x => by simp; rfl⟩
    obtain ⟨x, e, e'⟩ := onto_of_norms hΥ ρ τ
      (sπ.forall.2 fun x => by rw [← map_nsmul, kπ]; exact ⟨c • x, by rw [smul_smul, ← hc, Nat.cast_smul_eq_nsmul]⟩)
      (by
        rintro ⟨_, x, _, rfl⟩
        exact Subtype.ext ((map_nsmul ϖ p x).symm.trans ((kϖ _).2 ⟨c • x, by rw [smul_smul, ← hc, Nat.cast_smul_eq_nsmul]⟩)))
      a (fun g => sπ.forall.2 fun x => Subtype.ext (by
        change _ = σ g (a (π x)).1
        rw [← eπ, ha, ha, α.equiv, eϖ]))
      (by
        rintro ⟨_, y, hy : _ = _, rfl⟩ inv
        obtain ⟨θ, hθ⟩ := Y.ind
        have e : ϖ (Y.ρ.norm (θ y)) = ϖ y := by
          conv_rhs => rw [← hθ y]
          simp only [norm_apply, map_sum, eϖ]
          refine Finset.sum_congr rfl fun g _ => congrArg _ (Eq.symm ?_)
          obtain ⟨z, hz⟩ := (kϖ (Y.ρ g⁻¹ y - y)).1 (by rw [map_sub, eϖ, sub_eq_zero]; exact congrArg Subtype.val (inv _))
          rw [← sub_eq_zero, ← map_sub, ← map_sub, ← hz, kϖ]; exact ⟨θ z, by simp⟩
        obtain ⟨z, hz⟩ := (kϖ _).1 ((map_sub ϖ _ _).trans (sub_eq_zero.2 e))
        obtain ⟨x, hx⟩ := ex (Y.ν (θ y)) (by
          rw [← β.comm, Z.ker, ← map_norm β.f β.equiv]; exact ⟨β.f z, by simpa [hy] using congrArg β.f hz⟩)
        obtain ⟨x, rfl⟩ := X.surj x
        rw [← α.comm, ← sub_eq_zero, ← map_sub, Y.ker, ← kϖ, map_sub, map_sub, sub_eq_zero] at hx
        exact ⟨π x, Subtype.ext (by rw [← map_norm π eπ, ha, map_norm α.f α.equiv, hx]; exact e)⟩) ⟨ϖ y, y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := sπ x
    obtain ⟨y', hy'⟩ := (kϖ (y - α.f x)).1 (by rw [map_sub, ← ha, e, sub_self])
    refine ⟨x, y', by simp [hy'], fun k => ?_⟩
    rw [Y.ker, ← kϖ, map_norm ϖ eϖ] at k
    rw [X.ker, ← kπ, map_norm π eπ]
    exact e' (Subtype.ext ((map_norm (ρ := τ) (σ := σ) K.subtype (fun _ _ => rfl) _).trans k))
  have cl {y x y'} (hy : β.f y = 0) (e : y = α.f x + v • y') : β.f y' = 0 := Z.nice.tf _ (by simpa [e, h0] using hy)
  have E y (hy : β.f y = 0) : ∃ x, α.f x = y := X.nice.approx Y.nice α.f {y | β.f y = 0} (fun y hy => by
    obtain ⟨x, y', e, -⟩ := key y hy
    exact ⟨x, y', cl hy e, e⟩) hy
  refine ⟨E, X.surj.forall.2 fun x hx => ?_⟩
  obtain ⟨x', y', e, e'⟩ := key _ (h0 x)
  obtain ⟨z, rfl⟩ := E y' (cl (h0 x) e)
  refine ⟨x - x' - v • z, by simp [e], ?_⟩
  rw [map_sub, map_sub, e' (by rw [α.comm, hx]), (X.ker (v • z)).2 ⟨X.ρ.norm z, by simp⟩]; simp

end ArtinSoluble.R.Glue
