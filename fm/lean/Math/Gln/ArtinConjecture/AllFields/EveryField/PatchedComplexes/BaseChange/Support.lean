import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Chains
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedBaseChange.QuotientComplexes
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx
open An.KosBC (Comm)
variable {p N : ℕ} [Fact p.Prime] {K R R' H W W' M M' ι : Type} [Group H] [Field K] [NumberField K] [CommRing R] [CommRing R'] {φ : R →+* R'}
  [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R' W'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']

theorem univ_cut {w : W →ₛₗ[φ] W'} {Ψ : OrdinaryCoefficientSystem N K R W} {Ψ' : OrdinaryCoefficientSystem N K R' W'} (v : Ψ.Valid) (v' : Ψ'.Valid) (h : IsChange w Ψ Ψ') 
    (nl : ∀ s (a : Ψ'.sub s), a.1 ∈ Ψ'.null s → ∃ θ : Ψ'.sub s →ₗ[R'] Ψ'.sub s, θ a = a ∧
      ∀ f ∈ Ψ.sub s, ∀ x : Ψ'.sub s, x.1 = w ∘ f → ∃ g ∈ Ψ.sub s, g ∈ Ψ.null s ∧ (θ x).1 = w ∘ g)
    (ex : ∀ s, IsFunctionBaseChange w (Ψ.sub s) (Ψ'.sub s)) : Univ (change w Ψ Ψ') := by
  choose c U e using fun s => (ex s).ex
  refine ⟨fun g => ?_, fun g g' k => LinearMap.congr_fun (Sys.hom_ext fun s _ f m =>
    (U s).ext (g ∘ₗ (Ψ'.isCo_of.lin s).lm) (g' ∘ₗ (Ψ'.isCo_of.lin s).lm) (fun f => ?_) ⟨f, m⟩)⟩
  swap
  · have := k (Ψ.of s f.1)
    rwa [h.of f.2, ← e] at this
  choose G hG using fun s => (U s).lift (g.comp (Ψ.isCo_of.lin s).lm)
  have ev {s f} (m : f ∈ Ψ.sub s) {x} (k : Subtype.val x = w ∘ f) : G s x = g (Ψ.of s f) := by
    rw [show x = c s ⟨f, m⟩ from Subtype.ext (by rw [k, e]), hG]; rfl
  have zero {s} (z : ∀ f, Ψ.of s f = 0) : ∀ x, G s x = 0 := (U s).ext (G s) 0 fun f => by simp [ev f.2 (e s f), z]
  have co : Ψ'.IsCo fun s f => if m : f ∈ Ψ'.sub s then G s ⟨f, m⟩ else 0 := by
    refine ⟨by simp [zero fun _ => Sys.of_nil], fun s => ⟨fun a m b m' => ?_, fun r a m => ?_⟩, fun s a m n => ?_, fun γ s a m m' => ?_⟩
    · rw [dif_pos m, dif_pos m', dif_pos (add_mem m m'), ← map_add]; rfl
    · rw [dif_pos m, dif_pos (Submodule.smul_mem _ r m), ← map_smul]; rfl
    · rw [dif_pos m]
      obtain ⟨θ, fix, k⟩ := nl s ⟨a, m⟩ n
      rw [← fix]
      refine (U s).ext (G s ∘ₗ θ) 0 (fun f => ?_) _
      obtain ⟨y, m, n, q⟩ := k _ f.2 _ (e s f)
      exact (ev m q).trans ((congrArg g (Sys.of_null n)).trans g.map_zero)
    rw [dif_pos m, dif_pos m']
    refine (U s).ext (G _ ∘ₗ ((v'.lin γ).mk' _).restrict (v'.sub_act γ s)) (G s) (fun f => ?_) ⟨a, m⟩
    rw [ev f.2 (e s f), ← v.of_act γ f.2, h.act]
    exact ev (h.act ▸ v.sub_act γ s _ f.2) ((congrArg (Ψ'.ρ γ) (e s f)).trans (h.eqv γ _).symm)
  refine ⟨Ψ'.desc fun s f => if m : f ∈ Ψ'.sub s then G s ⟨f, m⟩ else 0, fun x => ?_⟩
  induction x using Sys.Ch.ind with
  | of s f m => rw [h.of m, co.desc_of (h.sub s f m), dif_pos (h.sub s f m), ev m rfl]
  | add x y a b => simp only [map_add, a, b]

variable (X : Side p K) {S : Set (Pl K)} {A : Set (Pos K)} {𝔅 : Set (GA K N × H × R)} {𝔅' : Set (GA K N × H × R')}

theorem cut_mem {V : Rep.{0} R H} {V' : Rep.{0} R' H} (un : ∀ b ∈ 𝔅', IsUnit b.2.2) (ex : ∀ b ∈ 𝔅, ∃ r, (b.1, b.2.1, r) ∈ 𝔅') {f g} (m : f ∈ coef S (cong p K N) (indSub 𝔅 V)) (m' : g ∈ coef S (cong p K N) (indSub 𝔅' V')) :
    (fun a => if g a = 0 then 0 else f a) ∈ coef S (cong p K N) (indSub 𝔅 V) := by
  have one {f g} (m : f ∈ indSub 𝔅 V) (m' : g ∈ indSub 𝔅' V') : (fun a => if g a = 0 then 0 else f a) ∈ indSub 𝔅 V := by
    obtain ⟨a, c, C, k, e⟩ := m
    refine ⟨fun b h x => ?_, (c.and m'.2.1).mono fun _ h _ => by simp [h.1, h.2], C, k, fun x h => by simp [e x h]⟩
    have : g (x * b.1) = 0 ↔ g x = 0 := by obtain ⟨r, h⟩ := ex b h; rw [← m'.1 _ h x, (un _ h).smul_eq_zero, map_eq_zero_iff _ (V'.ρ.apply_bijective _).1]
    by_cases z : g x = 0 <;> simp [this, z, a b h]
  obtain ⟨a, b, c, C, k, e⟩ := m
  exact ⟨fun x => one (a x) (m'.1 x), fun u h _ => by simp [b u h, m'.2.1 u h], (c.and m'.2.2.1).mono fun _ h _ => by simp [h.1, h.2], C, k, fun x h => by simp [e x h]⟩

section
variable (hA : X.IsSupp S A) (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (off' : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅') (un' : ∀ b ∈ 𝔅', IsUnit b.2.2)
  (ex : ∀ b ∈ 𝔅, ∃ r, (b.1, b.2.1, r) ∈ 𝔅')
include hA off off' un' ex

theorem isChange {V V' w} (h : IsInducedBaseChange (φ := φ) 𝔅 𝔅' V V' w) :
    IsChange w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A) ∧ Univ (change w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A)) := by
  have k := isFunctionBaseChange_sum (w := w) QuotientGroup.mk (indSub 𝔅 V) _ (indSub 𝔅' V') _ h (ExactFreeChains.exists_lattices p V off) (ExactFreeChains.exists_lattices p V' off')
  have ch : IsChange w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A) :=
    ⟨rfl, fun _ _ => rfl, fun _ f m => k.mem m, fun _ f z => mem_vanish.2 fun a m => by simp [mem_vanish.1 z a m]⟩
  have (g : coef S (cong p K N) (indSub 𝔅' V')) : ∃ θ : Module.End R' (coef S (cong p K N) (indSub 𝔅' V')), ∀ f a, (θ f).1 a = if g.1 a = 0 then 0 else f.1 a :=
    ⟨⟨⟨fun f => ⟨_, cut_mem un' (fun b m => ⟨b.2.2, m⟩) f.2 g.2⟩, fun _ _ => by ext; simp [ite_add_ite]⟩, fun _ _ => by ext; simp⟩, fun _ _ => rfl⟩
  refine ⟨ch, univ_cut X.valid_sys X.valid_sys ch (fun s g n => ?_) fun _ => k⟩
  obtain ⟨θ, e⟩ := this g
  exact ⟨θ, Subtype.ext (funext fun a => (e g a).trans (ite_eq_right_iff.2 Eq.symm)), fun f m x q => ⟨_, cut_mem (V := V) (V' := V') un' ex m g.2, fun a m => if_pos (n a m),
    funext fun a => (e x a).trans ((if_congr .rfl w.map_zero.symm (congrFun q a)).trans (apply_ite w _ _ _).symm)⟩⟩

theorem exists_chains {V V' w} (h : IsInducedBaseChange (φ := φ) 𝔅 𝔅' V V' w) : ∃ m : SemilinearChainMap₂ φ ((chains X S 𝔅 A).obj V) ((chains X S 𝔅' A).obj V'), m.IsUniversalChainMap ∧
    (∀ T : Oper N R X S, m.IsCommutingSemilinearSquare m ((T.nat 𝔅 A).app V) (((T.push φ S).nat 𝔅' A).app V')) ∧ IsChange w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A) ∧
    Val X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (change w (sysOf X S 𝔅 V A) (sysOf X S 𝔅' V' A)) m := by
  obtain ⟨ch, U⟩ := isChange X hA off off' un' ex h
  obtain ⟨m, U, e⟩ := exists_sc X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (ch.isHom X.valid_sys X.valid_sys) U
  exact ⟨m, U, sq_on X ⟨V, indSub 𝔅 V, A, hA⟩ ⟨V', indSub 𝔅' V', A, hA⟩ w ch m e, ch, e⟩

theorem isOver_tot [IsSt p R] (un : ∀ b ∈ 𝔅, IsUnit b.2.2) {V V'} (b : ComplexBaseChangeData φ V V') (h : ∀ a, IsInducedBaseChange 𝔅 𝔅' _ _ (b.η a).f) {top} (z : ∀ a > top, Limits.IsZero (V.X a))
    (f : ι → (V ⟶ V)) (f' : ι → (V' ⟶ V')) (c : ∀ a, Comm b b (f a) (f' a)) :
    IsOver φ top ((tot (chains X S 𝔅 A)).obj V) ((tot (chains X S 𝔅' A)).obj V')
      (Sum.elim (fun T : Oper N R X S => (totMap (T.nat 𝔅 A)).app V) fun a => (tot _).map (f a))
      (Sum.elim (fun T => (totMap ((T.push φ S).nat 𝔅' A)).app V') fun a => (tot _).map (f' a)) := by
  choose m U op ch e using fun a => exists_chains X hA off off' un' ex (h a)
  have nat (i j) (g : V.X i ⟶ V.X j) (g' : V'.X i ⟶ V'.X j) (k : ∀ v, (b.η j).f (g.hom v) = g'.hom ((b.η i).f v)) :
      (m i).IsCommutingSemilinearSquare (m j) ((chains X S 𝔅 A).map g) ((chains X S 𝔅' A).map g') := by
    have G := isMap_sysOf X S 𝔅 g (le_refl A)
    have G' := isMap_sysOf X S 𝔅' g' (le_refl A)
    have key (x) : (sysOf X S 𝔅' _ A).map (sysOf X S 𝔅' _ A) id (g'.hom ∘ ·) (change (b.η i).f (sysOf X S 𝔅 _ A) _ x) =
        change (b.η j).f (sysOf X S 𝔅 _ A) _ (Sys.map _ _ id (g.hom ∘ ·) x) := by
      induction x using Sys.Ch.ind' with
      | zero => simp only [map_zero]
      | add x y a b => simp only [map_add, a, b]
      | of s ne f m =>
        rw [(ch i).of m, G.map_of m, G'.map_of ((ch i).sub s f m), (ch j).of (G.sub s ne f m)]
        exact congrArg _ (funext fun a => (k (f a)).symm)
    exact (e i).sq (e j) (isHom_sysOf X S 𝔅 g le_rfl) (isHom_sysOf X S 𝔅' g' le_rfl) key
  obtain ⟨M, U, h₁, h₂⟩ := exists_tot V V' m (fun a => (U a).univ) fun i j => nat i j _ _ (b.d i j)
  refine ⟨⟨projective_tot fun a => ExactFreeChains.free_chains X off un (h a).free, fun j l => ModuleCat.subsingleton_of_isZero (isZero_tot fun a b e => ?_)⟩, M, U,
    Sum.rec (fun T => h₁ _ _ (op · T)) fun a => h₂ _ _ fun i => nat i i _ _ (c a i)⟩
  by_cases k : a > top
  exacts [Tot.isZero_obj (z a k), ModuleCat.isZero_iff_subsingleton.2 (ExactFreeChains.nonpos X (indSub 𝔅 (V.X a)) b (by omega))]
end

theorem isOver_ps [IsSt p R] [Algebra ℤ_[p] R] [Algebra ℤ_[p] R'] (hA : X.IsSupp S A) {δ : Fin N → (Af K)ˣ →* Rˣ} {δ' : Fin N → (Af K)ˣ →* R'ˣ}
    (h : IsChar p S δ) (e : ∀ i a, δ' i (part S a) = φ (δ i (part S a))) :
    IsOver φ 0 (functionChainComplex X S (X.principalSeriesAt R S δ) A) (functionChainComplex X S (X.principalSeriesAt R' S δ') A) (fun T : Oper N R X S => T.on _ _) fun T => (T.push φ S).on _ _ := by
  obtain ⟨w, k⟩ := principalSeries_baseChange X h.lev.1 h.nil h.smooth φ e
  have I : IsInducedBaseChange (psRel X S δ) (psRel X S δ') (.trivial R Unit R) (.trivial R' Unit R') φ.toSemilinearMap := ⟨w.f, k⟩
  obtain ⟨m, U, op, -⟩ := exists_chains X hA (ExactFreeChains.off_ps X δ) (ExactFreeChains.off_ps X δ') (fun _ ⟨_, _, e⟩ => ⟨_, e.symm⟩) (fun _ ⟨t, h, _⟩ => ⟨((X.wt S δ' t)⁻¹).val, t, h, rfl⟩) I
  obtain ⟨E, c⟩ := chains_ps (X := X) (S := S) (A := A) (W := R) (δ := δ)
  obtain ⟨E', c'⟩ := chains_ps (X := X) (S := S) (A := A) (W := R') (δ := δ')
  exact .congr ⟨⟨fun j => @Module.Projective.of_free _ _ _ _ _ (ExactFreeChains.free_chains X (ExactFreeChains.off_ps X δ) (fun _ ⟨_, _, e⟩ => ⟨_, e.symm⟩) I.free j),
    ExactFreeChains.nonpos X _⟩, m, U.univ, op⟩ E E' c fun _ => c' _

end ArtinAllFields.EF.Sh.PatchedBaseChange.QuotientComplexes
