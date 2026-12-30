import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.OperatorPushforward
noncomputable section
open scoped ArtinAllFields.Cx.Lc ArtinAllFields.Cx.Tr Classical Pointwise
namespace ArtinAllFields.EF.Sh.ExactFreeChains
open CategoryTheory MonoidalCategory Function Topology Ch _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {K R H W W' : Type} [Group H] [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W']
  (X : Side p K) {S T : Set (Pl K)} {A : Set (Pos K)} {𝔅 : Set (GA K N × H × R)} {π : Submodule R (GA K N → W)} {π' : Submodule R (GA K N → W')}

variable (p S) in
def Rest (f : GA K N → W) : Prop := (∀ u ∈ cong p K N, ∀ a, f (a * part Sᶜ u) = f a) ∧ (∀ᶠ x in 𝓝 1, ∀ a, f (x * a) = f a) ∧
  ∃ C, IsCompact C ∧ ∀ a, part Sᶜ a ∉ C → f a = 0

theorem Rest.comp {f : GA K N → W} (h : Rest p S f) (w : W →ₗ[R] W') : Rest p S (w ∘ f) :=
  let ⟨b, c, C, k, e⟩ := h
  ⟨fun u h x => congrArg w (b u h x), c.mono fun _ h x => congrArg w (h x), C, k, fun x h => by simp [e x h]⟩

theorem mem_coef_ind (cc : ∃ C, IsCompact C ∧ ∀ g, ∃ b ∈ 𝔅, g * b.1 ∈ C) {V : Rep.{0} R H} {f : GA K N → V} :
    f ∈ coef S (cong p K N) (indSub 𝔅 V) ↔ (∀ b ∈ 𝔅, ∀ a, b.2.2 • V.ρ b.2.1 (f (a * part S b.1)) = f a) ∧ Rest p S f := by
  obtain ⟨C, c, cc⟩ := cc
  refine and_congr_left fun r => ⟨fun h b m a => by simpa using (h a).1 b m 1, fun h a => ⟨fun b m g => by simpa [mul_assoc] using h b m (a * part S g), ?_,
    C, c, fun g n => let ⟨b, m, k⟩ := cc g; (n b m k).elim⟩⟩
  have := (BorelIwasawa.coef_left (R := R) (π := ⊤) (f := f) ⟨fun _ => trivial, r⟩ a).2.2.1
  filter_upwards [((Lc.continuous_part S).tendsto' 1 1 (map_one _)).eventually this] with x e g
  rw [map_mul]; exact e _

theorem mem_coef_id {V : Rep.{0} R (GA K N)} {f : GA K N → V} :
    f ∈ coef S (cong p K N) (indSub (idRel N R S) V) ↔ (∀ a x, V.ρ (part S x) (f (a * part S x)) = f a) ∧ Rest p S f := by
  rw [mem_coef_ind (𝔅 := idRel N R S) ⟨{1}, isCompact_singleton, fun g => ⟨(g⁻¹, part S g⁻¹, 1), ⟨rfl, rfl⟩, mul_inv_cancel g⟩⟩]
  exact and_congr_left' ⟨fun h a x => by simpa using h (x, part S x, 1) ⟨rfl, rfl⟩ a, fun h b m a => by rw [← m.1, m.2, one_smul, h]⟩

theorem isSupp_of (hA : A = ∅ ∨ A = .univ) : X.IsSupp S A := by obtain rfl | rfl := hA <;> exact fun _ h _ _ => h
theorem mem_alive_of_mem_alive (hA : A = ∅ ∨ A = .univ) {s} {a : GA K N} (h : a ∈ X.alive A s) (b) : b ∈ X.alive A s :=
  have k : ∀ I J, I ∈ A → J ∈ A := by obtain rfl | rfl := hA <;> simp
  fun F sh => (h F sh).imp_right (.imp_right (k _ _))

section
variable {Γ I A₁ A₂ A₃ A₄ : Type} [Group Γ] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] [AddCommGroup A₃] [Module R A₃] [AddCommGroup A₄] [Module R A₄]
  {Φ₁ : Sys R Γ I A₁} {Φ₂ : Sys R Γ I A₂} {Φ₃ : Sys R Γ I A₃} {Φ₄ : Sys R Γ I A₄}

theorem square {a b c e} (ha : Φ₁.IsMap Φ₂ id id a) (hb : Φ₂.IsMap Φ₄ id id b) (hc : Φ₁.IsMap Φ₃ id id c) (he : Φ₃.IsMap Φ₄ id id e)
    (v₁ : Φ₁.Valid) (v₂ : Φ₂.Valid) (v₃ : Φ₃.Valid) (v₄ : Φ₄.Valid) (h : ∀ s, ∀ f ∈ Φ₁.sub s, b (a f) = e (c f)) :
    v₁.isDifferentialGraded₂.toHom v₂.isDifferentialGraded₂ (Sys.map _ _ id a) ≫ v₂.isDifferentialGraded₂.toHom v₄.isDifferentialGraded₂ (Sys.map _ _ id b) =
      v₁.isDifferentialGraded₂.toHom v₃.isDifferentialGraded₂ (Sys.map _ _ id c) ≫ v₃.isDifferentialGraded₂.toHom v₄.isDifferentialGraded₂ (Sys.map _ _ id e) := by
  rw [← IsDifferentialGraded.toHom_comp _ _ _ (ha.isHom v₁ v₂) (hb.isHom v₂ v₄), ← IsDifferentialGraded.toHom_comp _ _ _ (hc.isHom v₁ v₃) (he.isHom v₃ v₄)]
  refine congrArg _ (Sys.hom_ext fun s ne f m => ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ha.map_of m, hc.map_of m, hb.map_of (ha.sub s ne f m), he.map_of (hc.sub s ne f m), h s f m]

theorem bijective_map {a} (ha : Φ₁.IsMap Φ₂ id id a) (v₁ : Φ₁.Valid) (v₂ : Φ₂.Valid) (inj : ∀ s, ∀ f ∈ Φ₁.sub s, a f ∈ Φ₂.null s → f ∈ Φ₁.null s)
    (surj : ∀ s, ∀ g ∈ Φ₂.sub s, ∃ f ∈ Φ₁.sub s, a f = g) : Bijective (Φ₁.map Φ₂ id a) := by
  refine ⟨?_, fun x => LinearMap.mem_range.1 ?_⟩
  · rw [← LinearMap.ker_eq_bot, ha.ker v₁ v₂, Submodule.span_eq_bot]
    rintro _ ⟨s, f, m, n, rfl⟩; exact Sys.of_null (inj s f m n)
  induction x using Sys.Ch.ind with
  | add _ _ a b => exact add_mem a b
  | of s g n => obtain ⟨f, m, rfl⟩ := surj s g n; exact ⟨_, by simpa using ha.map_of m⟩
end

variable (S T A π π') in
structure Same (w : W →ₗ[R] W') : Prop where
  sub : ∀ f ∈ coef S (cong p K N) π, w ∘ f ∈ coef T (cong p K N) π'
  inj : ∀ s, ∀ f ∈ coef S (cong p K N) π, (∀ a ∈ X.alive A s, w (f a) = 0) → ∀ a ∈ X.alive A s, f a = 0
  surj : ∀ g ∈ coef T (cong p K N) π', ∃ f ∈ coef S (cong p K N) π, w ∘ f = g

namespace Same
variable {X} {w : W →ₗ[R] W'}

theorem isMap (h : Same X S T A π π' w) : (X.sys (coef S (cong p K N) π) A).IsMap (X.sys (coef T (cong p K N) π') A) id id (w ∘ ·) :=
  ⟨fun _ _ => rfl, fun _ _ => .of_comb (by intros; ext; simp), fun _ _ _ _ _ => rfl, fun _ _ => h.sub,
    fun s _ f _ n => mem_vanish.2 fun a m => by simp [mem_vanish.1 n a (by simpa using m)]⟩

theorem isHom (h : Same X S T A π π' w) : IsHom 0 ((X.sys (coef S (cong p K N) π) A).map (X.sys (coef T (cong p K N) π') A) id (w ∘ ·)) :=
  h.isMap.isHom X.valid_sys X.valid_sys

def iso (h : Same X S T A π π' w) : functionChainComplex X S π A ≅ functionChainComplex X T π' A :=
  @asIso _ _ _ _ _ (isIso_toHom _ _ h.isHom (bijective_map h.isMap X.valid_sys X.valid_sys h.inj fun _ => h.surj))

theorem iso_hom (h : Same X S T A π π' w) : h.iso.hom = IsDifferentialGraded.toHom _ _ (Sys.map _ _ id (w ∘ ·)) := rfl

theorem carries (h : Same X S S A π π' w) (Z : Oper N R X S) : Z.on π A ≫ h.iso.hom = h.iso.hom ≫ Z.on π' A := by
  by_cases hA : X.IsSupp S A
  · have e : locOp (N := N) S (fun f => w (f 1)) = (w ∘ ·) := by ext; simp [locOp]
    rw [Oper.on, Oper.on, dif_pos hA, dif_pos hA]
    exact (Z.2 ⟨W, π, A, hA⟩ ⟨W', π', A, hA⟩ _ ⟨fun f => w (f 1), e ▸ h.isMap, by simp only [locMap, e]; rfl⟩).symm
  · simp [Oper.on, hA]

theorem carries_push (h : Same X S T A π π' w) (le : T ⊆ S) (hA : X.IsSupp T A) (Z : Oper N R X S) :
    Z.on π A ≫ h.iso.hom = h.iso.hom ≫ (Z.push (.id R) T).on π' A := by
  have hS : X.IsSupp S A := fun I m I' s => hA I m I' fun v hv => s v (le hv)
  let C : X.Coef N R S := ⟨W, π, A, hS⟩
  let C' : X.Coef N R T := ⟨W', π', A, hA⟩
  have k : IsChange w (sy C) (sy C') := ⟨rfl, fun _ _ => rfl, fun _ => h.sub, fun s f n a m => (congrArg w (n a m)).trans w.map_zero⟩
  have e : change w (sy C) (sy C') = Sys.map _ _ id (w ∘ ·) :=
    Sys.hom_ext fun s _ f m => (k.of m).trans (by simpa only [List.map_id] using (h.isMap.map_of (s := s) m).symm)
  have := Z.ov_ch_push_ch (.id R) le C C' w k
  erw [e] at this
  rw [Oper.on, Oper.on, dif_pos hA, dif_pos hS, ← Oper.toHom_chainMap, ← Oper.toHom_chainMap]
  exact (IsDifferentialGraded.toHom_comp _ _ _ (Z.isHom_zero_operator_ch C) h.isHom).symm.trans
    (.trans (congrArg _ (LinearMap.ext fun x => (this x).symm)) (IsDifferentialGraded.toHom_comp _ _ _ h.isHom (Oper.isHom_zero_operator_ch _ C')))
end Same

theorem ind_congr (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) {V} (u : indSub 𝔅 V) {a b} (e : part S a = part S b) : u.1 a = u.1 b := by
  have k (a) : u.1 a = u.1 (part S a) := by simpa [part_mul_compl] using u.2.1 _ (off a) (part S a)
  rw [k a, e, ← k]

theorem same_ind (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (hA : A = ∅ ∨ A = .univ) (V : Rep.{0} R H) :
    Same X S S A (indSub (idRel N R S) ((ind 𝔅).obj V)) (indSub 𝔅 V) (LinearMap.proj 1 ∘ₗ (indSub 𝔅 V).subtype) := by
  have key {F} (m : F ∈ coef S (cong p K N) (indSub (idRel N R S) ((ind 𝔅).obj V))) (a x) : (F (a * part S x)).1 1 = (F a).1 x := by
    rw [← (mem_coef_id.1 m).1 a x]; exact ind_congr off (F _) (b := (part S x)⁻¹ * x) (by simp [part_part])
  refine ⟨fun F m => ⟨fun a => ?_, Rest.comp m.2 _⟩, fun s F m z a ha => Subtype.ext (funext fun x => (key m a x).symm.trans (z _ (mem_alive_of_mem_alive X hA ha _))), ?_⟩
  · convert (F a).2 using 1; exact funext (key m a)
  rintro f ⟨m, b, c, C, k, e⟩
  refine ⟨fun a => ⟨_, m a⟩, mem_coef_id.2 ⟨fun a x => ?_, fun u hu a => ?_, c.mono fun x h a => ?_, C, k, fun a n => ?_⟩, by ext; simp⟩ <;>
    refine Subtype.ext (funext fun g => ?_)
  · exact congrArg f (by simp [part_part, mul_assoc] : a * part S x * part S ((part S x)⁻¹ * g) = a * part S g)
  · exact (congrArg f (by rw [Tr.eq_iff S]; simp [part_part])).trans (b u hu _)
  · exact (congrArg f (mul_assoc ..)).trans (h _)
  · exact e _ (by simpa [part_part])

theorem chains_ind (off : ∀ b, (part Sᶜ b, 1, 1) ∈ 𝔅) (hA : A = ∅ ∨ A = .univ) : ∃ e : ind 𝔅 ⋙ chains X S (idRel N R S) A ≅ chains X S 𝔅 A,
    Carries e.hom (fun Z : Oper N R X S => Functor.whiskerLeft _ (Z.nat _ A)) fun Z => Z.nat 𝔅 A :=
  ⟨NatIso.ofComponents (fun V => (same_ind X off hA V).iso) fun {V V'} f =>
    square (isMap_sysOf X S _ ((ind 𝔅).map f) le_rfl) (same_ind X off hA V').isMap (same_ind X off hA V).isMap (isMap_sysOf X S _ f le_rfl)
      X.valid_sys X.valid_sys X.valid_sys X.valid_sys fun _ _ _ => rfl, fun Z => NatTrans.ext (funext fun V => (same_ind X off hA V).carries Z)⟩

variable [Algebra ℤ_[p] R] (S A) (δ : Fin N → (Af K)ˣ →* Rˣ)

variable (W) in
theorem coef_ps : coef S (cong p K N) (indSub (psRel X S δ) (.trivial R Unit W)) = X.ps W S δ := by
  have mem {b t} (h : X.IsTri b t) : (b, (), ((X.wt S δ t)⁻¹).val) ∈ psRel X S δ := ⟨_, BorelIwasawa.isTri_part X h S, by rw [BorelIwasawa.wt_part]⟩
  ext f
  rw [mem_coef_ind ⟨_, Lc.isCompact_cong (p := 1), fun g => let ⟨b, m, k⟩ := BorelIwasawa.iwasawa g; ⟨_, mem (BorelIwasawa.isTri_tor X ⟨b, m⟩), k⟩⟩]
  refine and_congr_left' ⟨fun h x b t k a => ?_, fun h b ⟨t, k, e⟩ a => ?_⟩
  · dsimp only
    rw [← h _ (mem k) (x * part S a)]; simp [smul_smul, mul_assoc, part_part]
  · have := h a _ t k 1
    simp only [one_mul, part_part, Set.inter_self, map_one, mul_one] at this
    simp [e, this, smul_smul]

variable (W) in
theorem same_ps : Same X S S A (indSub (psRel X S δ) (.trivial R Unit W)) (X.principalSeriesAt W S δ) .id :=
  ⟨fun _ m => (coef_ps W X S δ).le m, fun _ _ _ z => z, fun g m => ⟨g, (coef_ps W X S δ).ge m, rfl⟩⟩

variable (W) in
theorem _root_.ArtinAllFields.EF.Sh.chains_ps : ∃ e : (chains X S (psRel X S δ) A).obj (.trivial R Unit W) ≅ functionChainComplex X S (X.principalSeriesAt W S δ) A,
    Carries e.hom (fun Z : Oper N R X S => (Z.nat _ A).app _) fun Z => Z.on _ A := ⟨_, (same_ps W X S A δ).carries⟩
end ArtinAllFields.EF.Sh.ExactFreeChains
