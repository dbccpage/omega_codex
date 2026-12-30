import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.CyclicWords.FrameRelations
noncomputable section
namespace ArtinAllFields.EisensteinLadder.Four
variable {n : ℕ} {L Γ α : Type} [Field L] [Monoid Γ]

def sub (K : Subfield L) (X : Set Γ) : Subalgebra K (MonoidAlgebra L Γ) := Algebra.adjoin K (wd L '' X)

theorem wd_mem {K : Subfield L} {X : Set Γ} {g} (h : g ∈ X) : wd L g ∈ sub K X := Algebra.subset_adjoin ⟨g, h, rfl⟩

theorem sub_lin {K : Subfield L} {X : Set Γ} (φ : MonoidAlgebra L Γ →ₗ[L] L) (N : Submodule K L)
    (h : ∀ g ∈ Submonoid.closure X, φ (wd L g) ∈ N) {a} (ha : a ∈ sub K X) : φ a ∈ N := by
  have : Subalgebra.toSubmodule (sub K X) ≤ N.comap (φ.restrictScalars K) := by
    rw [sub, Algebra.adjoin_eq_span, Submodule.span_le, ← MonoidHom.map_mclosure]
    rintro _ ⟨g, hg, rfl⟩; exact h g hg
  exact this ha

def line (K : Subfield L) : Submodule K L where
  carrier := K
  zero_mem' := K.zero_mem
  add_mem' := K.add_mem
  smul_mem' c _ h := K.mul_mem c.2 h

namespace Frame
section
variable {x : ConeRepresentation n Γ L} {f : Full n → Γ} (F : Frame x f) {K : Subfield L} {X : Set Γ}

theorem sub_form (e : Γ → L) (N : Submodule K L)
    (H : ∀ g ∈ Submonoid.closure X, ∀ h ∈ Submonoid.closure X, F.form e g h ∈ N) {a b} (ha : a ∈ sub K X)
    (hb : b ∈ sub K X) : lin e (F.z a * F.z b) ∈ N :=
  sub_lin (lin e ∘ₗ LinearMap.mulRight L (F.z b) ∘ₗ F.z) N
    (fun g hg => sub_lin (lin e ∘ₗ LinearMap.mulLeft L (F.z (wd L g)) ∘ₗ F.z) N (H g hg) hb) ha

theorem sec_mem (hX : ∀ c, f c ∈ X) {y} (h : ∀ c, F.b.repr y c ∈ K) : F.sec y ∈ sub K X := by
  rw [sec_apply]
  exact sum_mem fun c _ => (sub K X).smul_mem (wd_mem (hX c)) ⟨_, h c⟩
end

variable {x : ConeRepresentation n (FreeMonoid α) L} {f : Full n → FreeMonoid α} (F : Frame x f) (e : FreeMonoid α → L)

def p0 : MonoidAlgebra L (FreeMonoid α) →ₐ[L] MonoidAlgebra L (FreeMonoid α) :=
  alg (FreeMonoid.lift fun a => F.sec (x (.of a)))
@[simp] theorem p0_of (a : α) : F.p0 (wd L (.of a)) = F.sec (x (.of a)) := by simp [p0]

theorem alg_p0 (a) : alg x (F.p0 a) = alg x a := by
  induction a using wd_ind with
  | w g => induction g using FreeMonoid.inductionOn' with
    | one => simp
    | _ a w ih => simp [ih]
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]

theorem p0_wd_mem {K : Subfield L} {X} (hX : ∀ c, f c ∈ X) (w : FreeMonoid α)
    (h : ∀ a ∈ w.toList, ∀ c, F.b.repr (x (.of a)) c ∈ K) : F.p0 (wd L w) ∈ sub K X := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp
  | _ a w ih =>
    rw [map_mul, map_mul, p0_of]
    exact mul_mem (F.sec_mem hX (h a (by simp))) (ih fun b hb => h b (by simp [hb]))

theorem p0_mem (a) : F.p0 a ∈ sub (⊤ : Subfield L) (Set.range f) := by
  induction a using wd_ind with
  | w g => exact F.p0_wd_mem Set.mem_range_self g fun _ _ _ => trivial
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a ha => rw [map_smul]; exact Subalgebra.smul_mem _ ha ⟨c, trivial⟩

def wordLinearFunctional : List α → Cone n (0 : L) →ₗ[L] L
  | [] => 0
  | a :: w => lin e ∘ₗ LinearMap.mulLeft L (F.z (wd L (.of a))) ∘ₗ F.sec ∘ₗ LinearMap.mulLeft L (x (.ofList w)) +
      wordLinearFunctional w ∘ₗ LinearMap.mulRight L (x (.of a))

def tau : MonoidAlgebra L (FreeMonoid α) →ₗ[L] Cone n (0 : L) →ₗ[L] L := lin fun w => F.wordLinearFunctional e w.toList

@[simp] theorem tau_one : F.tau e 1 = 0 := by rw [← map_one (wd L), tau, lin_wd]; rfl
theorem tau_cons (a w m) : F.tau e (wd L (.of a * w)) m =
    lin e (F.z (wd L (.of a)) * F.sec (x w * m)) + F.tau e (wd L w) (m * x (.of a)) := by
  rw [tau, lin_wd, lin_wd]; rfl

theorem tau_wd (g h m) :
    F.tau e (wd L (g * h)) m = F.tau e (wd L g) (x h * m) + F.tau e (wd L h) (m * x g) := by
  induction g using FreeMonoid.inductionOn' generalizing m with
  | one => simp
  | _ a w ih => rw [mul_assoc, tau_cons, tau_cons, ih]; simp only [map_mul, mul_assoc, add_assoc]

theorem tau_mul (a b) : F.tau e (a * b) 1 = F.tau e a (alg x b) + F.tau e b (alg x a) := by
  induction a using wd_ind with
  | w g => induction b using wd_ind with
    | w h => rw [← map_mul, tau_wd]; simp
    | add a b ha hb => simp [mul_add, ha, hb]; ring
    | smul c a ha => simp [ha]; ring
  | add a b ha hb => simp [add_mul, ha, hb]; ring
  | smul c a ha => simp [ha]; ring

theorem rest_mem {𝒟 : Fields L} (he : IsTrace e)
    (hloc : ∀ g h, Local 𝒟 x (Set.range g ∪ Set.range h) (pairing (full x) e g h))
    {X : Set (FreeMonoid α)} (hX : ∀ c, f c ∈ X) (w : FreeMonoid α) (h : ∀ a ∈ w.toList, .of a ∈ X)
    (y) (hy : y ∈ sub (loc 𝒟 x X) X) :
    lin e ((wd L w - F.p0 (wd L w)) * y) - F.tau e (wd L w) (alg x y) ∈ loc 𝒟 x X := by
  induction w using FreeMonoid.inductionOn' generalizing y with
  | one => simp
  | _ a w ih =>
    have ha := h a (by simp)
    have hw : ∀ b ∈ w.toList, .of b ∈ X := fun b hb => h b (by simp [hb])
    have h1 := ih hw _ (mul_mem hy (wd_mem ha))
    have h2 : lin e (F.z (wd L (.of a)) * F.z (F.p0 (wd L w) * y)) ∈ loc 𝒟 x X :=
      F.sub_form e (line (loc 𝒟 x X)) (fun g hg h hh => F.form_mem hloc hX hg hh) (wd_mem ha)
        (mul_mem (F.p0_wd_mem hX w fun b hb => F.repr_mem hX (Submonoid.subset_closure (hw b hb))) hy)
    rw [← mul_assoc, lin_comm he] at h1
    convert add_mem h1 h2 using 1
    rw [tau_cons]
    simp only [map_mul, z_apply, alg_p0, alg_wd, p0_of, mul_sub, sub_mul, map_sub, mul_assoc]
    ring
end Frame

theorem normalised (𝒟 : Fields L) (x : ConeRepresentation n (FreeMonoid α) L) {f : Full n → FreeMonoid α}
    (hf : frameDet (full x) f ≠ 0) {e : FreeMonoid α → L} (he : IsTrace e)
    (hloc : ∀ g h, Local 𝒟 x (Set.range g ∪ Set.range h) (pairing (full x) e g h)) :
    ∃ e' : FreeMonoid α → L, IsTrace e' ∧ pairing (full x) e' = pairing (full x) e ∧
      ∀ w, Local 𝒟 x (Set.range f ∪ FreeMonoid.of '' {a | a ∈ w.toList}) (e' w) := by
  obtain ⟨F⟩ := nonempty_frame hf
  have hπ : ∀ K : Subfield L, ∃ π : L →+ L, (∀ s, π s + s ∈ K) ∧ (∀ s ∈ K, π s = 0) ∧
      ∀ c ∈ K, ∀ s, π (c * s) = c * π s := fun K => by
    obtain ⟨π, h⟩ := (line K).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    let ρ : L →ₗ[K] L := (line K).subtype ∘ₗ π - LinearMap.id
    refine ⟨ρ.toAddMonoidHom, fun s => ?_, fun s hs => ?_, fun c hc s => ρ.map_smul ⟨c, hc⟩ s⟩
    · show (π s).1 - s + s ∈ K
      rw [sub_add_cancel]; exact (π s).2
    · exact sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun h ⟨s, hs⟩))
  obtain ⟨π, π1, π2, π3⟩ := hπ (loc 𝒟 x (Set.range f))
  have hπe : IsTrace (π ∘ e) := fun g h => congrArg π (he g h)
  obtain ⟨E, hE⟩ : ∃ E : MonoidAlgebra L (FreeMonoid α) →ₗ[L] L,
      ∀ a, E a = lin e a + lin (π ∘ e) (F.p0 a) - F.tau e a 1 :=
    ⟨lin e + lin (π ∘ e) ∘ₗ F.p0.toLinearMap - (F.tau e).flip 1, fun _ => rfl⟩
  refine ⟨fun w => E (wd L w), fun g h => ?_, ?_, fun w => ?_⟩
  · simp only [hE, map_mul, F.tau_mul]
    rw [lin_comm he, lin_comm hπe]; ring
  · ext g h
    have h1 := pairing_eq x (lin e) g h
    simp only [lin_wd] at h1
    have h2 := F.sub_form (π ∘ e) ⊥ (fun g hg h hh => ?_) (F.p0_mem (relationElement x g)) (F.p0_mem (relationElement x h))
    · simp only [F.z_apply, F.alg_p0, alg_relationElement, map_zero, sub_zero, Submodule.mem_bot] at h2
      rw [pairing_eq, h1, hE, F.tau_mul, map_mul F.p0, h2]
      simp [alg_relationElement]
    · have := π2 _ (F.form_mem hloc Set.mem_range_self hg hh)
      simpa only [Submodule.mem_bot, F.form_eq, map_sub, map_sum, Function.comp,
        fun c => π3 _ (F.repr_mem Set.mem_range_self hg c),
        fun c => π3 _ (F.repr_mem Set.mem_range_self hh c)] using this
  · set X := Set.range f ∪ FreeMonoid.of '' {a | a ∈ w.toList}
    have hX : ∀ c, f c ∈ X := fun c => .inl ⟨c, rfl⟩
    have hw : ∀ a ∈ w.toList, .of a ∈ X := fun a ha => .inr ⟨a, ha, rfl⟩
    have h1 := F.rest_mem e he hloc hX w hw 1 (one_mem _)
    have h2 : lin (π ∘ e) (F.p0 (wd L w)) + lin e (F.p0 (wd L w)) ∈ loc 𝒟 x X := by
      refine sub_lin (lin (π ∘ e) + lin e) (line (loc 𝒟 x X)) (fun g _ => ?_)
        (F.p0_wd_mem hX w fun b hb => F.repr_mem hX (Submonoid.subset_closure (hw b hb)))
      rw [LinearMap.add_apply, lin_wd, lin_wd]
      exact fun ξ hξ H => π1 (e g) ξ hξ fun g hg => H g (.inl hg)
    show E (wd L w) ∈ loc 𝒟 x X
    convert add_mem h1 h2 using 1
    simp only [hE, mul_one, map_one, map_sub]; ring

end ArtinAllFields.EisensteinLadder.Four
