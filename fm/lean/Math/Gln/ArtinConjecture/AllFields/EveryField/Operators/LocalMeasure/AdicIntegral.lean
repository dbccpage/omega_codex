import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
variable {X Y B B' W ι : Type} [TopologicalSpace X] [TopologicalSpace Y] [CommRing B] [CommRing B'] [AddCommGroup W] [Module B W] {I : Ideal B} {J : Ideal B'}
  {f g : X → B} {m m' : Set X → B} {n : Set Y → B} {O U : Set X}

namespace LocalMeasure
theorem smooth_iff : IsLocallyConstant (Ideal.Quotient.mk I ∘ f) ↔ ∀ x, ∀ᶠ y in 𝓝 x, f y - f x ∈ I := by
  simp [IsLocallyConstant.iff_eventually_eq, Ideal.Quotient.eq]

variable (I) in
theorem eq_of_sub [IsHausdorff I B] {x y : B} (h : ∀ e, x - y ∈ I ^ e) : x = y :=
  (IsHausdorff.eq_iff_smodEq (I := I)).2 fun n => by simpa [SModEq.sub_mem] using h n

variable (I) in
theorem eq_of_mk [IsHausdorff I B] {x y : B} (h : ∀ e, Ideal.Quotient.mk (I ^ e) x = Ideal.Quotient.mk (I ^ e) y) : x = y :=
  eq_of_sub I fun e => Ideal.Quotient.eq.1 (h e)

variable (I) in
theorem exists_lim [c : IsPrecomplete I B] (x : ℕ → B) (h : ∀ a b, a ≤ b → x a - x b ∈ I ^ a) : ∃ y, ∀ e, x e - y ∈ I ^ e := by
  simpa [SModEq.sub_mem] using c.prec (f := x) fun {a b} l => by simpa [SModEq.sub_mem] using h a b l

variable (I) in
theorem krull [IsNoetherianRing B] [IsAdicComplete I B] {𝔞 : Ideal B} {x : B} (h : ∀ e, x ∈ 𝔞 ⊔ I ^ e) : x ∈ 𝔞 := by
  refine (Submodule.Quotient.mk_eq_zero 𝔞).1 ((Submodule.mem_bot B).1
    ((I.iInf_pow_smul_eq_bot_of_le_jacobson (M := B ⧸ 𝔞) (IsAdicComplete.le_jacobson_bot I)).le ((Submodule.mem_iInf _).2 fun e => ?_)))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h e)
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero 𝔞).2 ha, zero_add, ← mul_one b, ← smul_eq_mul, Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem_smul hb trivial

theorem isSchwartz_induction₂ [T2Space X] {f : X → W} (h : IsSch O f) {P : (X → W) → Prop}
    (add : ∀ f g, IsSch O f → IsSch O g → P f → P g → P fun x => f x + g x) (ite : ∀ U w, IsTest O U → P fun y => if y ∈ U then w else 0) : P f :=
  (h.induction (P := fun f => IsSch O f ∧ P f) ⟨.zero, by simpa [Pi.zero_def] using ite ∅ 0 .empty⟩ (fun f g a b => ⟨a.1.add b.1, add f g a.1 b.1 a.2 b.2⟩)
    fun U _ t => ⟨.ite t _, ite U _ t⟩).2

variable [T2Space X] [T2Space Y] {Φ : X × Y → W}

theorem cpt_right (h : HasCompactSupport Φ) (x) : HasCompactSupport fun y => Φ (x, y) :=
  .intro (h.image continuous_snd) fun _ n => not_not.1 fun k => n ⟨_, subset_tsupport _ k, rfl⟩

theorem cpt_curry (h : HasCompactSupport Φ) : HasCompactSupport fun x y => Φ (x, y) :=
  .intro (h.image continuous_fst) fun _ n => funext fun _ => not_not.1 fun k => n ⟨_, subset_tsupport _ k, rfl⟩

theorem isSchwartz_prodMk_right (h : IsSch .univ Φ) (x) : IsSch .univ fun y => Φ (x, y) := ⟨h.smooth.comp_continuous (by fun_prop), cpt_right h.compact x, by simp⟩

theorem isSchwartz_curry (h : IsSch .univ Φ) : IsSch .univ fun x y => Φ (x, y) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, cpt_curry h.compact, by simp⟩
  have := (h.compact.image continuous_snd).eventually_forall_of_forall_eventually (x₀ := x) (P := fun a y => Φ (a, y) = Φ (x, y)) fun y _ => by
    filter_upwards [h.smooth.eventually_eq (x, y), ((isSchwartz_prodMk_right h x).smooth.comp_continuous continuous_snd).eventually_eq (x, y)] with z a b using a.trans b.symm
  refine this.mono fun a k => funext fun y => (em _).elim (k y) fun n => ?_
  have z (x) : Φ (x, y) = 0 := not_not.1 fun k => n ⟨_, subset_tsupport _ k, rfl⟩
  rw [z, z]

theorem isSchwartz_integ (d : IsDist .univ n) (h : IsSch .univ Φ) : IsSch .univ fun x => integ n fun y => Φ (x, y) := (isSchwartz_curry h).comp _ (integ_zero d.empty)

theorem integ_comm (d : IsDist .univ m) (d' : IsDist .univ n) (h : IsSch .univ Φ) :
    (integ m fun x => integ n fun y => Φ (x, y)) = integ n fun y => integ m fun x => Φ (x, y) := by
  have c := isSchwartz_curry h
  have s (v) (k : v ∈ c.finite.toFinset) : IsSch .univ v := by obtain ⟨x, rfl⟩ := c.finite.mem_toFinset.1 k; exact isSchwartz_prodMk_right h x
  rw [integ_comp d c (integ n) (integ_zero d'.empty), funext fun y => integ_comp d c (· y) rfl, integ_sum d' fun v k => (s v k).const_smul _]
  exact Finset.sum_congr rfl fun v k => (integ_smul d' (s v k) _).symm
end LocalMeasure
open LocalMeasure

namespace IsCont
theorem of_near (c : HasCompactSupport f) (h : ∀ e x, ∀ᶠ y in 𝓝 x, f y - f x ∈ I ^ e) : IsCont I f := ⟨c, fun e => smooth_iff.2 (h e)⟩
theorem near (h : IsCont I f) (e x) : ∀ᶠ y in 𝓝 x, f y - f x ∈ I ^ e := smooth_iff.1 (h.smooth e) x
theorem isSchwartz_quotient_pow (h : IsCont I f) (e) : IsSch .univ (Ideal.Quotient.mk (I ^ e) ∘ f) := ⟨h.smooth e, h.compact.comp_left (map_zero _), by simp⟩
theorem of_isSchwartz (h : IsSch O f) : IsCont I f := ⟨h.compact, fun _ => h.smooth.comp _⟩
theorem of_cc (h : ArtinSoluble.L.Loc.IsCc f) : IsCont I f := ⟨h.compact, fun _ => h.smooth.comp _⟩
theorem zero : IsCont I fun _ : X => 0 := .of_isSchwartz (O := .univ) .zero
theorem add (h : IsCont I f) (k : IsCont I g) : IsCont I fun x => f x + g x := ⟨h.1.add k.1, fun e => (h.2 e).add (k.2 e)⟩
theorem neg (h : IsCont I f) : IsCont I fun x => -f x := ⟨h.1.neg, fun e => (h.2 e).neg⟩
theorem sub (h : IsCont I f) (k : IsCont I g) : IsCont I fun x => f x - g x := ⟨h.1.sub k.1, fun e => (h.2 e).sub (k.2 e)⟩
theorem mul_left (h : IsCont I f) (k : ∀ e, IsLocallyConstant (Ideal.Quotient.mk (I ^ e) ∘ g)) : IsCont I fun x => g x * f x :=
  ⟨h.1.mul_left, fun e => (k e).mul (h.2 e)⟩
theorem const_mul (h : IsCont I f) (b : B) : IsCont I fun x => b * f x := h.mul_left fun _ => .const _
theorem mul_const (h : IsCont I f) (b : B) : IsCont I fun x => f x * b := by simpa [mul_comm] using h.const_mul b

theorem sum {s : Finset ι} {f : ι → X → B} (h : ∀ i ∈ s, IsCont I (f i)) : IsCont I fun x => ∑ i ∈ s, f i x := by
  simpa only [Finset.sum_fn] using Finset.sum_induction f (IsCont I) (fun _ _ => add) zero h

theorem precomp (h : IsCont I f) {e : Y → X} (he : IsClosedEmbedding e) : IsCont I fun y => f (e y) :=
  ⟨h.1.comp_isClosedEmbedding he, fun n => (h.2 n).comp_continuous he.continuous⟩

theorem translate [Group X] [IsTopologicalGroup X] (h : IsCont I f) (a b : X) : IsCont I fun x => f (a * x * b) :=
  h.precomp ((Homeomorph.mulLeft a).trans (.mulRight b)).isClosedEmbedding

protected theorem map (h : IsCont I f) (φ : B →+* B') (le : I ≤ J.comap φ) : IsCont J fun x => φ (f x) :=
  of_near (h.1.comp_left φ.map_zero) fun e x => (h.near e x).mono fun _ k => map_sub φ .. ▸ J.le_comap_pow φ e (Ideal.pow_right_mono le e k)

theorem approx (h : IsCont I f) (e : ℕ) : ∃ g : X → B, IsSch (support f) g ∧ (∀ x, f x - g x ∈ I ^ e) ∧ ∀ x, g x = 0 ∨ g x ∈ Set.range f := by
  let φ (v : B ⧸ I ^ e) : B := if v = 0 then 0 else if h : ∃ x, v = Ideal.Quotient.mk _ (f x) then f h.choose else 0
  have s := (h.isSchwartz_quotient_pow e).comp φ (if_pos rfl)
  refine ⟨_, ⟨s.1, s.2, fun x => mt fun k => by simp [φ, k]⟩, fun x => ?_, fun x => ?_⟩ <;> simp only [φ] <;> split_ifs with a b
  exacts [Ideal.Quotient.eq.1 a, Ideal.Quotient.eq.1 b.choose_spec, (b ⟨x, rfl⟩).elim, .inl rfl, .inr ⟨_, rfl⟩, .inl rfl]

theorem induction [T2Space X] (h : IsCont I f) (e : ℕ) {P : (X → B) → Prop} (small : ∀ g, IsCont I g → (∀ x, g x ∈ I ^ e) → P g)
    (add : ∀ f g, IsCont I f → IsCont I g → P f → P g → P fun x => f x + g x) (ite : ∀ U b, IsTest (support f) U → P fun y => if y ∈ U then b else 0) : P f := by
  obtain ⟨g, s, k, -⟩ := h.approx e
  simpa using add _ g (h.sub (.of_isSchwartz s)) (.of_isSchwartz s) (small _ (h.sub (.of_isSchwartz s)) k) (isSchwartz_induction₂ s (fun f g a b => add f g (.of_isSchwartz a) (.of_isSchwartz b)) ite)

theorem right [T2Space X] [T2Space Y] {Φ : X × Y → B} (h : IsCont I Φ) (x) : IsCont I fun y => Φ (x, y) := ⟨cpt_right h.1 x, fun e => (isSchwartz_prodMk_right (h.isSchwartz_quotient_pow e) x).1⟩
theorem swap {Φ : X × Y → B} (h : IsCont I Φ) : IsCont I fun z : Y × X => Φ (z.2, z.1) := h.precomp (Homeomorph.prodComm Y X).isClosedEmbedding
end IsCont

variable (d : IsDist .univ m)

theorem adic_image {e : Y → X} (he : Surjective e) (m : Set X → B) (f : X → B) : (adic I (fun U => m (e '' U)) fun y => f (e y)) = adic I m f := by
  unfold adic; congr! 4
  exact integ_image he m (Ideal.Quotient.mk _ ∘ f)

theorem adic_congr (h : IsCont I f) (e : ∀ U, IsTest (support f) U → m U = m' U) : adic I m f = adic I m' f := by
  unfold adic; congr! 4
  exact integ_congr (h.isSchwartz_quotient_pow _) fun U t s => e U (t.of_sub (s.trans (support_comp_subset (map_zero _) f)))

include d

theorem LocalMeasure.mk_integ (s : IsSch O g) (k : ∀ x, f x - g x ∈ I) : Ideal.Quotient.mk I (integ m g) = integ m (Ideal.Quotient.mk I ∘ f) :=
  ((congrArg _ (funext fun x => Ideal.Quotient.eq.2 (k x))).trans (integ_map d (s.mono O.subset_univ) I.mkQ)).symm

variable [IsAdicComplete I B]

theorem mk_adic (h : IsCont I f) (e : ℕ) : Ideal.Quotient.mk (I ^ e) (adic I m f) = integ m (Ideal.Quotient.mk (I ^ e) ∘ f) := by
  refine Classical.epsilon_spec (p := fun y => ∀ e, Ideal.Quotient.mk (I ^ e) y = integ m (Ideal.Quotient.mk (I ^ e) ∘ f)) ?_ e
  choose g s k _ using h.approx
  exact (exists_lim I (fun e => integ m (g e)) fun a b l => Ideal.Quotient.eq.1 ((mk_integ d (s a) (k a)).trans
    (mk_integ d (s b) fun x => Ideal.pow_le_pow_right l (k b x)).symm)).imp fun y h e => (Ideal.Quotient.eq.2 (h e)).symm.trans (mk_integ d (s e) (k e))

theorem adic_sub_integ (h : IsCont I f) (s : IsSch O g) {e : ℕ} (k : ∀ x, f x - g x ∈ I ^ e) : adic I m f - integ m g ∈ I ^ e :=
  Ideal.Quotient.eq.1 ((mk_adic d h e).trans (mk_integ d s k).symm)

theorem adic_eq_integ (s : IsSch O f) : adic I m f = integ m f := eq_of_sub I fun _ => adic_sub_integ d (.of_isSchwartz s) s (by simp)
theorem adic_zero : (adic I m fun _ => 0) = 0 := (adic_eq_integ (O := .univ) d .zero).trans (integ_zero d.empty)

theorem adic_ite [T2Space X] (t : IsTest O U) (b : B) : (adic I m fun x => if x ∈ U then b else 0) = m U * b :=
  (adic_eq_integ d (.ite t b)).trans (integ_ite d.empty U b)

theorem adic_add (h : IsCont I f) (k : IsCont I g) : (adic I m fun x => f x + g x) = adic I m f + adic I m g := eq_of_mk I fun e => by
  rw [map_add, mk_adic d h, mk_adic d k, mk_adic d (h.add k)]; exact integ_add d (h.isSchwartz_quotient_pow e) (k.isSchwartz_quotient_pow e)

theorem adic_sub (h : IsCont I f) (k : IsCont I g) : (adic I m fun x => f x - g x) = adic I m f - adic I m g := by
  rw [eq_sub_iff_add_eq, ← adic_add d (h.sub k) k]; simp

theorem adic_const_mul (h : IsCont I f) (b : B) : (adic I m fun x => b * f x) = b * adic I m f := eq_of_mk I fun e => by
  rw [map_mul, mk_adic d h, mk_adic d (h.const_mul b)]; exact (integ_smul d (h.isSchwartz_quotient_pow e) b).trans (Algebra.smul_def ..)

theorem adic_mul_const (h : IsCont I f) (b : B) : (adic I m fun x => f x * b) = adic I m f * b := by simpa [mul_comm] using adic_const_mul d h b

theorem adic_sum {s : Finset ι} {f : ι → X → B} (h : ∀ i ∈ s, IsCont I (f i)) : (adic I m fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, adic I m (f i) := by
  induction s using Finset.induction with
  | empty => exact adic_zero d
  | insert a s n i => rw [Finset.forall_mem_insert] at h; simp only [Finset.sum_insert n, adic_add d h.1 (.sum h.2), i h.2]

theorem adic_mem_pow (h : IsCont I f) {e : ℕ} (k : ∀ x, f x ∈ I ^ e) : adic I m f ∈ I ^ e := by
  simpa [integ_zero d.empty] using adic_sub_integ (O := .univ) (e := e) d h .zero (by simpa)

theorem adic_mem [IsNoetherianRing B] (h : IsCont I f) {𝔞 : Ideal B} (k : ∀ x, f x ∈ 𝔞) : adic I m f ∈ 𝔞 := krull I fun e => by
  obtain ⟨g, s, a, b⟩ := h.approx e
  refine Submodule.mem_sup.2 ⟨_, integ_mem d.empty s fun x => ?_, _, adic_sub_integ d h s a, add_sub_cancel ..⟩
  obtain z | ⟨y, z⟩ := b x
  exacts [z ▸ zero_mem _, z ▸ k y]

theorem map_adic [IsAdicComplete J B'] (h : IsCont I f) (φ : B →+* B') (le : I ≤ J.comap φ) : φ (adic I m f) = adic J (fun U => φ (m U)) fun x => φ (f x) :=
  eq_of_sub J fun e => by
    obtain ⟨g, s, k, -⟩ := h.approx e
    have l {x y} (k : x - y ∈ I ^ e) : φ x - φ y ∈ J ^ e := map_sub φ .. ▸ J.le_comap_pow φ e (Ideal.pow_right_mono le e k)
    have := adic_sub_integ (m := fun U => φ (m U)) (d.map φ.toAddMonoidHom) (h.map φ le) (s.comp φ φ.map_zero) fun x => l (k x)
    rw [show (integ (fun U => φ (m U)) fun x => φ (g x)) = φ _ from integ_mapₛₗ d (s.mono (Set.subset_univ _)) φ.toSemilinearMap] at this
    simpa using sub_mem (l (adic_sub_integ d h s k)) this

theorem map_adic_of_nil (h : IsCont I f) (φ : B →+* B') {e : ℕ} (le : I ^ e ≤ RingHom.ker φ) : φ (adic I m f) = integ (fun U => φ (m U)) fun x => φ (f x) := by
  obtain ⟨g, s, k, -⟩ := h.approx e
  have l {x y} (k : x - y ∈ I ^ e) : φ x = φ y := (RingHom.sub_mem_ker_iff φ).1 (le k)
  rw [l (adic_sub_integ d h s k), funext fun x => l (k x)]
  exact (integ_mapₛₗ d (s.mono (Set.subset_univ _)) φ.toSemilinearMap).symm

variable [T2Space X] [T2Space Y] {Φ : Y × X → B}

theorem isCont_adic (h : IsCont I Φ) : IsCont I fun y => adic I m fun x => Φ (y, x) := ⟨(cpt_curry h.1).comp_left (g := adic I m) (adic_zero d), fun e => by
  simpa only [comp_def, mk_adic d (h.right _)] using (isSchwartz_integ d (h.isSchwartz_quotient_pow e)).1⟩

theorem adic_comm (d' : IsDist .univ n) (h : IsCont I Φ) : (adic I n fun y => adic I m fun x => Φ (y, x)) = adic I m fun x => adic I n fun y => Φ (y, x) :=
  eq_of_mk I fun e => by
    rw [mk_adic d' (isCont_adic d h), mk_adic d (isCont_adic d' h.swap)]
    simpa only [comp_def, mk_adic d (h.right _), mk_adic d' (h.swap.right _)] using integ_comm d' d (h.isSchwartz_quotient_pow e)

end ArtinAllFields.EF.Op
