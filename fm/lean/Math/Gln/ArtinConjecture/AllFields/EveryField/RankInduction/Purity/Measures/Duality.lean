import Gln.ArtinConjecture.AllFields.EveryField.Operators.BoundedChains.ThetaCoefficient
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Duality.CharacterTwist
noncomputable section
namespace ArtinAllFields.EF.Op.BoundedChains
open Ch _root_.ArtinAllFields.Cx Lc
open Sh (Oper)
variable {p N M M' : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] {X : Side p K} {S : Set (Pl K)} {𝒜 : Set (Pos K)} {Z Z' : Oper N R X S}

theorem isSupp (hA : 𝒜 = ∅ ∨ 𝒜 = .univ) : X.IsSupp S 𝒜 := by obtain rfl | rfl := hA <;> exact fun _ h _ _ => h

variable (M Z) in
def IsFarOnAllSupports : Prop := ∀ 𝒜 hA, Ops.Far (X := X) (S := S) (𝒜 := 𝒜) (fun W _ _ π => Z.ch ⟨W, π, 𝒜, isSupp hA⟩) M

theorem IsFarOnAllSupports.zero : IsFarOnAllSupports M (0 : Oper N R X S) := fun _ _ => ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0, by simp [Ops.Natural], by simp [Ops.Natural],
  fun _ _ _ _ => ⟨.zero, fun _ _ => rfl, fun _ _ _ => zero_mem _, by simp⟩⟩

theorem IsFarOnAllSupports.null (h : IsFarOnAllSupports M Z') (n : (Z - Z').Null) : IsFarOnAllSupports M Z := fun 𝒜 hA => by
  obtain ⟨T, H, nT, nH, h⟩ := h 𝒜 hA
  obtain ⟨G, nG, k⟩ := Sh.Oper.null_sub.1 n
  refine ⟨T, fun W _ _ π => G ⟨W, π, 𝒜, isSupp hA⟩ + H W π, nT, fun W W' _ _ _ _ π π' w m x => ?_, fun W _ _ π => ?_⟩
  · have := nG ⟨W, π, 𝒜, isSupp hA⟩ ⟨W', π', 𝒜, isSupp hA⟩ fun f => w (f 1)
    rw [show locOp (N := N) S (fun f => w (f 1)) = (w ∘ ·) by ext; simp [locOp]] at this
    simp only [LinearMap.add_apply, map_add]
    exact congrArg₂ _ (LinearMap.congr_fun (this (TestVectors₂.isMap_pt w m) (TestVectors₂.isMap_pt w m)) x) (nH W W' π π' w m x)
  · obtain ⟨a, b, c, e⟩ := h W π
    obtain ⟨c', e'⟩ := k ⟨W, π, 𝒜, isSupp hA⟩
    refine ⟨a, b, fun _ _ m => add_mem (c' m) (c m), fun x => ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add, add_add_add_comm, ← e, ← e']
    exact (sub_add_sub_cancel ..).symm

theorem Ops.Far.conj {T T' : Ops X N R S 𝒜} (h : T.Far M) (σ : ∀ (W : Type) [AddCommGroup W] [Module R W], Submodule R (GA K N → W) → Submodule R (GA K N → W))
    (F : ∀ (W : Type) [AddCommGroup W] [Module R W] (π), (X.sys (coef S (cong p K N) π) 𝒜).Ch ≃ₗ[R] (X.sys (coef S (cong p K N) (σ W π)) 𝒜).Ch)
    (nat : ∀ (W W' : Type) [AddCommGroup W] [Module R W] [AddCommGroup W'] [Module R W'] (π π') (w : W →ₗ[R] W'),
      (∀ f ∈ coef S (cong p K N) π, w ∘ f ∈ coef S (cong p K N) π') → (∀ f ∈ coef S (cong p K N) (σ W π), w ∘ f ∈ coef S (cong p K N) (σ W' π')) ∧
      ∀ x, F W' π' (Sys.map _ _ id (w ∘ ·) x) = Sys.map _ _ id (w ∘ ·) (F W π x))
    (iso : ∀ (W : Type) [AddCommGroup W] [Module R W] (π), IsHom 0 (F W π) ∧ IsHom 0 (F W π).symm ∧ Bdd X M' _ ≤ (Bdd X M _).comap (F W π).1 ∧
      ∀ x, F W π (T' W π x) = T W _ (F W π x)) : T'.Far M' := by
  obtain ⟨T₁, H, nT, nH, h⟩ := h
  have k {H : Ops X N R S 𝒜} (n : H.Natural) : Ops.Natural fun W _ _ π => (F W π).symm.1 ∘ₗ H W _ ∘ₗ (F W π).1 := fun W W' _ _ _ _ π π' w m x => by
    obtain ⟨m, e⟩ := nat W W' π π' w m
    apply (F W' π').injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.apply_symm_apply, n _ _ _ _ w m]
  refine ⟨_, _, k nT, k nH, fun W _ _ π => ?_⟩
  obtain ⟨a, b, c, e⟩ := h W (σ W π)
  obtain ⟨f, f', bd, eq⟩ := iso W π
  refine ⟨f'.comp (a.comp f), fun x m => (F W π).symm.map_eq_zero_iff.2 (b (bd m)), fun _ _ m => by simpa using f'.deg (c (f.deg m)), fun x => (F W π).injective ?_⟩
  simp only [map_sub, map_add, LinearMap.comp_apply, LinearEquiv.coe_coe, ← f.comm, LinearEquiv.apply_symm_apply, eq, e]

open DualOperator in
variable (N X) in
theorem exists_flip [Algebra ℤ_[p] R] (nil : IsNilpotent (p : R)) (ne : M ≠ 0) : ∃ M' ≠ 0, ∀ S, IsLev p S → ∀ Z : Oper N R X S, IsFarOnAllSupports M' Z → IsFarOnAllSupports M Z.flip := by
  obtain ⟨M', ne, sm⟩ := hasBasis_cong.eventually_iff.1 ((near_one (N := N) (X := X) (isClassFn_epsPow X ⟨finite_wild p K, le_rfl⟩ nil (1 - N))).and (cong_nhds ne))
  refine ⟨M', ne, fun S lev Z h 𝒜 hA => ?_⟩
  have c := isClassFn_epsPow X lev nil (1 - N)
  have su : Supp (N := N) rfl X 𝒜 𝒜 := by obtain rfl | rfl := hA; exacts [supp_empty rfl X, supp_univ rfl X]
  have fc := Z.flip_comm
  generalize ep p K R (1 - N) = χ at c sm fc
  generalize Z.flip = Z' at fc ⊢
  have ex (W : Type) (_ : AddCommGroup W) (_ : Module R W) (π : Submodule R (GA K N → W)) :
      ∃ F : (X.sys (coef S (cong p K N) π) 𝒜).Ch ≃ₗ[R] (X.sys (coef S (cong p K N) (tsub X S χ (fn rfl π))) 𝒜).Ch, IsHom 0 F ∧ IsHom 0 F.symm ∧
        (∀ x, F (Z'.ch ⟨W, π, 𝒜, isSupp hA⟩ x) = Z.ch ⟨W, _, 𝒜, isSupp hA⟩ (F x)) ∧
        ∀ s, ∀ f ∈ coef S (cong p K N) π, F (Sys.of _ s f) = Sys.of _ (s.map (vx rfl)) (tf X χ fun a => f (dl rfl a)) := by
    have e := sys_sys (S := S) (π := π) su
    have t := tw_tsub X (fn rfl π) c
    have pack {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module R A] [Module R B] [Module R C] [DifferentialGrading A] [DifferentialGrading B] [DifferentialGrading C]
        {f : A →ₗ[R] B} {g : B →ₗ[R] C} {f' g'} (a : IsHom 0 f) (b : IsHom 0 g) (a' : IsHom 0 (f' : B → A)) (b' : IsHom 0 (g' : C → B))
        (l : ∀ x, f' (f x) = x) (r : ∀ x, f (f' x) = x) (l' : ∀ x, g' (g x) = x) (r' : ∀ x, g (g' x) = x) :
        ∃ F : A ≃ₗ[R] C, IsHom 0 F ∧ IsHom 0 F.symm ∧ ⇑F = g ∘ₗ f := ⟨⟨g ∘ₗ f, f' ∘ g', fun _ => by simp [l, l'], fun _ => by simp [r, r']⟩, b.comp a, a'.comp b', rfl⟩
    have r := map_twistFun_inv_map_twistFun X.valid_sys (t.symm.sys 𝒜)
    rw [inv_inv] at r
    obtain ⟨F, a, b, k⟩ := pack (isHom_D e X.valid_sys) ((t.sys 𝒜).isHom X.valid_sys X.valid_sys) (isHom_D (sys_symm e) X.valid_sys) ((t.symm.sys 𝒜).isHom X.valid_sys X.valid_sys)
      (D_D e) (D_D (sys_symm e)) (map_twistFun_inv_map_twistFun X.valid_sys (t.sys 𝒜) (t.symm.sys 𝒜)) (r (t.sys 𝒜))
    refine ⟨F, a, b, ?_, fun s f m => by rw [k, LinearMap.comp_apply, D_of e m, TestVectors₂.map_of (t.sys 𝒜) (comp_groupDual_mem_coef rfl m)]⟩
    have := fc ⟨W, π, 𝒜, isSupp hA⟩ (isSupp hA) su t
    rwa [k]
  choose F hom hom' eq of using ex
  have mem {W : Type} [AddCommGroup W] [Module R W] {π : Submodule R (GA K N → W)} {f} :
      (tf X χ fun a => f (dl rfl a)) ∈ coef S (cong p K N) (tsub X S χ (fn rfl π)) ↔ f ∈ coef S (cong p K N) π := by rw [(tw_tsub X _ c).mem, ← fn_coef]; simp
  refine (h 𝒜 hA).conj _ F (fun W W' _ _ _ _ π π' w m => ?_) fun W _ _ π => ⟨hom .., hom' .., Submodule.span_le.2 ?_, eq W _ _ π⟩
  · have k (f : GA K N → W) : w ∘ tf X χ (fun a => f (dl rfl a)) = tf X χ fun a => (w ∘ f) (dl rfl a) := funext fun _ => w.map_smul _ _
    refine (and_iff_left_of_imp fun m' x => ?_).2 fun f mf => ?_
    swap
    · obtain ⟨f, rfl⟩ : ∃ g : GA K N → W, tf X χ (fun a => g (dl rfl a)) = f := ⟨fun a => tf X χ⁻¹ f (dl rfl a), by simp [tf_tf_inv_cancel]⟩
      rw [k]; exact mem.2 (m _ (mem.1 mf))
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of s f mf => rw [TestVectors₂.map_of (TestVectors₂.isMap_pt w m) mf, of _ _ _ _ s f mf, of _ _ _ _ s _ (m f mf), TestVectors₂.map_of (TestVectors₂.isMap_pt w m') (mem.2 mf), k]
  · rintro _ ⟨s, f, m, rfl, b⟩
    refine Submodule.subset_span ⟨_, _, mem.2 m, (of _ _ _ _ s f m).symm, fun u mu wu => ?_⟩
    obtain ⟨fix, fr⟩ := b (dl rfl u) (dl_mem_cong rfl (sm mu).2) (by rw [← dl_part_comm, wu])
    exact ⟨fun a => by simp only [twistFun_apply, map_mul, fix, (sm mu).1, one_mul], List.forall_mem_map.2 fun j mj => by simpa [dl_emb_comm] using dl_mem_cong rfl (fr j mj)⟩

end ArtinAllFields.EF.Op.BoundedChains
