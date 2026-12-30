import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.KrullLinearEquations
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.KrullChainMapExtension
open Filter Function CategoryTheory CyclicPatchedModules
open Submodule.Quotient (mk)
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {X Y Z : CyclicPatchedModules.Cx A} {u : A} {c i j : ℤ} {k : ℕ} {ε : Aˣ}

abbrev Tot (X : CyclicPatchedModules.Cx A) : Type := ∀ i, X.X i
def tot (c : ℤ) (F : Mat X Y) : Tot X →ₗ[A] Tot Y := .pi fun j => F (j - c) j ∘ₗ .proj _
def th (f : X ⟶ Y) : Tot X →ₗ[A] Tot Y := .pi fun j => (f.f j).hom ∘ₗ .proj _
abbrev dT (X : CyclicPatchedModules.Cx A) := tot 1 (dif X)
def ent (F : Tot X →ₗ[A] Tot Y) : Mat X Y := fun i j => .proj j ∘ₗ F ∘ₗ .single A (X.X ·) i
def sgn (c : ℤ) : Aˣ := c.negOnePow.map (Int.castRingHom A)

theorem sgn_smul (x : M) : (sgn c : Aˣ).1 • x = c.negOnePow • x := Int.cast_smul_eq_zsmul A _ x
theorem tot_apply (h : i + c = j) (F : Mat X Y) (x) : tot c F x j = F i j (x i) := by obtain rfl := eq_sub_of_add_eq h; rfl
@[simp] theorem th_apply (f : X ⟶ Y) (x) : th f x i = f.f i (x i) := rfl
@[simp] theorem ent_apply (F : Tot X →ₗ[A] Tot Y) (x) : ent F i j x = F (Pi.single i x) j := rfl

theorem th_single (f : X ⟶ Y) (x) : th f (Pi.single i x) = Pi.single i (f.f i x) :=
  funext fun j => by obtain rfl | n := eq_or_ne j i <;> simp [*]

theorem dT_pi_single (x) : dT X (Pi.single i x) = Pi.single (i + 1) (dif X i _ x) := funext fun j => by
  obtain ⟨j, rfl⟩ : ∃ l, l + 1 = j := ⟨_, sub_add_cancel ..⟩
  rw [tot_apply rfl]
  obtain rfl | n := eq_or_ne j i <;> simp [*]

theorem chn_one_th (f : X ⟶ Y) : CommutesUpToUnit 1 (dT X) (dT Y) (th f) := fun _ => (funext fun _ => hom_dif f _ _ _).trans (one_smul A (dT Y (th f _))).symm

theorem chn_sgn_tot_of_isCh {F : Mat X Y} (h : IsChainMapMod ⊥ c F) : CommutesUpToUnit (sgn c) (dT X) (dT Y) (tot c F) := fun x => funext fun j => by
  have := h.entry (j - 1 - c) (j - c) (j - 1) j
  rw [Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at this
  rw [sgn_smul, tot_apply (sub_add_cancel j c), tot_apply (i := j - 1 - c) (by omega)]
  exact LinearMap.congr_fun this _

theorem mem_nulls {f} : f ∈ nulls X Y ⊥ i j ↔ ∃ (a : X.X i →ₗ[A] Y.X (j - 1)) (b : X.X (i + 1) →ₗ[A] Y.X j), ∀ x, f x = dif Y _ _ (a x) + b (dif X _ _ x) :=
  exists₂_congr fun a b => by rw [Submodule.bot_smul, Submodule.mem_bot, sub_sub, sub_eq_zero, LinearMap.ext_iff]; rfl

variable {F : Tot X →ₗ[A] Tot Y}

theorem null_tot (h : ∀ j, ∃ i, ∃ f ∈ nulls X Y ⊥ i j, ∀ x, F x j = f (x i)) : F ∈ null (dT X) (dT Y) := by
  have H (l j) (e : l = j - 1) : ∃ (a : Tot X →ₗ[A] Y.X l) (b : Tot X →ₗ[A] Y.X j), ∀ x, F x j = dif Y l j (a x) + b (dT X x) := by
    subst e
    obtain ⟨i, f, m, e⟩ := h j
    obtain ⟨a, b, k⟩ := mem_nulls.1 m
    exact ⟨a ∘ₗ .proj _, b ∘ₗ .proj _, fun x => by simp [e, k, tot_apply (rfl : i + 1 = _)]⟩
  choose! a b H using H
  exact ⟨.pi fun l => a l (l + 1), .pi fun j => b (j - 1) j, fun x => funext fun j => by simp [H _ j rfl, tot_apply (sub_add_cancel j 1)]⟩

variable (u X Y) in
def weak : Submodule A (Tot X →ₗ[A] Tot Y) where
  carrier := {F | ∀ i j, ent F i j ∈ sat u (nulls X Y ⊥ i j)}
  zero_mem' _ _ := zero_mem _
  add_mem' a b i j := by simpa only [ent, LinearMap.add_comp, LinearMap.comp_add] using add_mem (a i j) (b i j)
  smul_mem' c _ a i j := Submodule.smul_mem _ c (a i j)

theorem mem_weak (h : F ∈ sat u (null (dT X) (dT Y))) : F ∈ weak X Y u := fun i j => Eventually.mono h fun m ⟨a, b, h⟩ =>
  mem_nulls.2 ⟨ent a _ _, ent b _ _, fun x => (congrFun (h (Pi.single i x)) j).trans (by rw [dT_pi_single]; rfl)⟩

theorem mem_weak' (h : F ∈ null (dT X) (dT Y)) : F ∈ weak X Y u := mem_weak (mem_sat 0 (Submodule.smul_mem _ _ h))

structure FiniteComplexModel (u : A) (k : ℕ) (X : CyclicPatchedModules.Cx A) where
  P : ModuleCat.{0} A
  fin : Module.Finite A P
  d : P →ₗ[A] P
  s : Tot X →ₗ[A] P
  r : P →ₗ[A] Tot X
  hs : CommutesUpToUnit 1 (dT X) d s
  hr : CommutesUpToUnit 1 d (dT X) r
  z : X ⟶ X
  rs : ∀ x, r (s x) = th z x + u ^ k • x
  nz : ∀ i, (z.f i).hom ∈ sat u (nulls X X ⊥ i i)
  T : Finset ℤ
  rT : ∀ x, ∀ i ∉ T, r x i = 0
  sT : ∀ x y, (∀ i ∈ T, x i = y i) → s x = s y

attribute [instance] FiniteComplexModel.fin

namespace FiniteComplexModel
variable (m : FiniteComplexModel u k X) (n : FiniteComplexModel u k Y)

theorem cut (T : Finset ℤ) : ∃ ν ∈ sat u (null (dT X) (dT X)), ∀ x i, ν x i = if i ∈ T then m.z.f i (x i) else 0 := by
  refine ⟨.pi fun i => (if i ∈ T then (m.z.f i).hom else 0) ∘ₗ .proj i, (T.eventually_all.2 fun i _ => m.nz i).mono fun e h =>
    null_tot fun i => ⟨i, u ^ e • if i ∈ T then (m.z.f i).hom else 0, ?_, fun _ => rfl⟩, fun x i => ?_⟩ <;> by_cases l : i ∈ T <;> simp [*]

theorem weak_pre (h : CommutesUpToUnit ε (dT X) (dT Y) F) : F ∘ₗ th m.z ∈ weak X Y u := fun i j => by
  obtain ⟨ν, l, e⟩ := m.cut {i}
  convert mem_weak (h.post' l) i j using 1
  ext x
  exact congrArg (F · j) (funext fun l => by by_cases l = i <;> simp [*] : th m.z (Pi.single i x) = ν (Pi.single i x))

theorem weak_post (h : CommutesUpToUnit ε (dT X) (dT Y) F) : th n.z ∘ₗ F ∈ weak X Y u := fun i j => by
  obtain ⟨ν, l, e⟩ := n.cut {j}
  convert mem_weak (h.pre' l) i j using 1
  ext x; simp [e]

theorem sat_r (f : X ⟶ Y) : th n.z ∘ₗ th f ∘ₗ m.r ∈ sat u (null m.d (dT Y)) := by
  obtain ⟨ν, l, e⟩ := n.cut m.T
  convert ((chn_one_th f).comp m.hr).pre' l using 1
  ext x i; by_cases h : i ∈ m.T <;> simp [e, h, m.rT]

theorem sat_s (f : X ⟶ Y) : n.s ∘ₗ th f ∘ₗ th m.z ∈ sat u (null (dT X) n.d) := by
  obtain ⟨ν, l, e⟩ := m.cut n.T
  convert (n.hs.comp (chn_one_th f)).post' l using 1
  exact LinearMap.ext fun x => n.sT (th f (th m.z x)) (th f (ν x)) fun i h => by simp [e, h]

end FiniteComplexModel

def PowerHomotopicFiniteRank (u : A) (X : CyclicPatchedModules.Cx A) (T : Finset ℤ) : Prop :=
  ∀ i, ∃ (k : ℕ) (f : X.X i →ₗ[A] X.X i), u ^ k • .id - f ∈ nulls X X ⊥ i i ∧ (LinearMap.range f).FG ∧ (i ∉ T → f = 0)

variable [IsNoetherianRing A] {T : Finset ℤ}

theorem PowerHomotopicFiniteRank.on (h : PowerHomotopicFiniteRank u X T) (S : Finset ℤ) : ∃ (k : ℕ) (z : X ⟶ X), (∀ i, (z.f i).hom - u ^ k • .id ∈ nulls X X ⊥ i i) ∧
    ∀ i ∈ S, (LinearMap.range (z.f i).hom).FG ∧ (i ∉ T → (z.f i).hom = 0) := by
  induction S using Finset.induction with
  | empty => exact ⟨0, 𝟙 _, by simp, by simp⟩
  | insert i S _ ih =>
    obtain ⟨k, z, nz, fin⟩ := ih
    obtain ⟨l, f, m, fg, zero⟩ := h i
    obtain ⟨w, rfl, nw⟩ : ∃ w : X ⟶ X, (w.f i).hom = f ∧ ∀ i, u ^ l • .id - (w.f i).hom ∈ nulls X X ⊥ i i := by
      obtain ⟨a, b, e⟩ := mem_nulls.1 m
      obtain ⟨H, rfl, rfl⟩ : ∃ H : ∀ i j, X.X i ⟶ X.X j, (H _ _).hom = a ∧ (H _ _).hom = b :=
        ⟨Pi.single i (Pi.single (i - 1) (ModuleCat.ofHom a)) + Pi.single (i + 1) (Pi.single i (ModuleCat.ofHom b)), by simp, by simp⟩
      have E (j x) : ((Homotopy.nullHomotopicMap H).f j).hom x = dif X _ _ ((H j (j - 1)).hom x) + (H (j + 1) j).hom (dif X _ _ x) := by
        rw [Homotopy.nullHomotopicMap_f (k₂ := j - 1) (k₀ := j + 1) (by simp) rfl, add_comm (_ ≫ _)]; rfl
      exact ⟨u ^ l • 𝟙 _ - Homotopy.nullHomotopicMap H, by ext x; simp [E, ← e], fun j => mem_nulls.2 ⟨(H _ _).hom, (H _ _).hom, by simp [E]⟩⟩
    refine ⟨k + l, z ≫ w, fun j => ?_, (Finset.forall_mem_insert ..).2 ⟨⟨fg.of_le (LinearMap.range_comp_le_range (z.f i).hom (w.f i).hom), fun n => by simp [zero n]⟩,
      fun j m => ⟨?_, fun n => by simp [(fin j m).2 n]⟩⟩⟩
    · convert sub_mem (Submodule.smul_mem _ (u ^ l) (nz j)) ((isCh_zero_mat z).pre_nulls (nw j) j) using 1
      ext; simp; module
    · simpa [LinearMap.range_comp] using (fin j m).1.map (w.f j).hom

theorem PowerHomotopicFiniteRank.trunc (h : PowerHomotopicFiniteRank u X T) : ∃ (k : ℕ) (e : X ⟶ X), (∀ i, (e.f i).hom - u ^ k • .id ∈ sat u (nulls X X ⊥ i i)) ∧
      (∀ i ∈ T, (LinearMap.range (e.f i).hom).FG) ∧ ∀ i ∉ T, e.f i = 0 := by
    obtain ⟨k, z, nz, fin⟩ := h.on (T.biUnion fun i => .Icc (i - 1) (i + 1))
    simp only [Finset.mem_biUnion, Finset.mem_Icc] at fin
    have eq (i) (m : ∃ j ∈ T, j - 1 ≤ i ∧ i ≤ j + 1) : (if i ∈ T then z.f i else 0) = z.f i := ite_eq_left_iff.2 fun n => ModuleCat.hom_ext ((fin i m).2 n).symm
    refine ⟨k, ⟨fun i => if i ∈ T then z.f i else 0, fun i j (e : i + 1 = j) => ?_⟩, fun i => ?_, fun i m => ?_, fun i n => if_neg n⟩
    · by_cases m : i ∈ T ∨ j ∈ T
      · obtain m | m := m <;> rw [eq i ⟨_, m, by omega⟩, eq j ⟨_, m, by omega⟩, z.comm]
      · rw [not_or] at m; simp [m]
    · by_cases m : i ∈ T
      · exact mem_sat 0 (by simpa [m] using nz i)
      obtain ⟨l, f, n, -, z⟩ := h i
      rw [z m, sub_zero] at n
      simpa [m] using Submodule.smul_mem _ (u ^ k) (mem_sat l n)
    · simpa [m] using (fin i ⟨i, m, by omega⟩).1

theorem fg_th {e : X ⟶ X} (fg : ∀ i ∈ T, (LinearMap.range (e.f i).hom).FG) (zero : ∀ i ∉ T, e.f i = 0) : (LinearMap.range (th e)).FG := by
    refine (Submodule.fg_finset_sup T _ fun i m => (fg i m).map (.single A (X.X ·) i)).of_le ?_
    rintro _ ⟨x, rfl⟩
    rw [show th e x = ∑ i ∈ T, Pi.single i (e.f i (x i)) from funext fun i => by by_cases m : i ∈ T <;> simp [m, zero], Finset.sup_eq_iSup]
    exact Submodule.sum_mem_biSup fun i _ => ⟨_, ⟨_, rfl⟩, rfl⟩

theorem PowerHomotopicFiniteRank.eventually_nonempty_finiteModel (h : PowerHomotopicFiniteRank u X T) : ∀ᶠ k in atTop, Nonempty (FiniteComplexModel u k X) := by
  obtain ⟨k, e, ne, fg, zero⟩ := h.trunc
  have fin := fg_th fg zero
  refine eventually_atTop.2 ⟨k, fun l le => ?_⟩
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨.of A (LinearMap.range (th e)), .of_fg fin, (dT X).restrict (by rintro _ ⟨x, rfl⟩; exact ⟨_, (chn_one_th e).eq x⟩), (th e).rangeRestrict,
    u ^ l • Submodule.subtype _, fun x => Subtype.ext (by simpa using chn_one_th e x), fun x => by simp, u ^ l • (e - u ^ k • 𝟙 _), fun x => funext fun i => ?_,
    fun i => by simpa using Submodule.smul_mem _ (u ^ l) (ne i), T, ?_, fun x y h => Subtype.ext (funext fun i => ?_)⟩
  · simp; module
  · rintro ⟨_, x, rfl⟩ i n; simp [zero i n]
  · by_cases m : i ∈ T <;> simp [m, zero, h]

omit [IsNoetherianRing A] in
theorem mem_of_eq {N : Type} [AddCommGroup N] [Module A N] {B : Submodule A (M →ₗ[A] N)} {f g : M →ₗ[A] N} (h : f ∈ B) (e : ∀ x, g x = f x) : g ∈ B :=
  LinearMap.ext e ▸ h

theorem solve_tot {ι : Type} [Finite ι] {𝔭 : Ideal A} (mem : u ∈ 𝔭) {X Y : ι → CyclicPatchedModules.Cx A} (m : ∀ a, FiniteComplexModel u k (X a)) (n : ∀ a, FiniteComplexModel u k (Y a))
    {Z : ℕ → ι → CyclicPatchedModules.Cx A} (q : ∀ e a, Y a ⟶ Z e a) (su : ∀ e a, Surjective (th (q e a))) (ker : ∀ e a x, th (q e a) x = 0 → ∃ y, u ^ e • y = x)
    {t : ∀ e a, Tot (X a) →ₗ[A] Tot (Z e a)} (ch : ∀ e a, CommutesUpToUnit ε (dT _) (dT _) (t e a)) {δ : ℕ → A} (hδ : ∀ e, δ e ∉ 𝔭)
    {o γ} (hγ : CommutesUpToUnit ε (dT (X o)) (dT (Y o)) γ) (ho : ∀ e, t e o - δ e • th (q e o) ∘ₗ γ ∈ null (dT _) (dT _)) :
    ∃ d ∉ 𝔭, ∃ T : ∀ a, Tot (X a) →ₗ[A] Tot (Y a), (∀ a, CommutesUpToUnit ε (dT _) (dT _) (T a)) ∧ T o - (d * (u ^ k) ^ 3) • γ ∈ weak _ _ u ∧
      ∀ a b f g, (∀ e, ∃ g', q e a ≫ g' = g ≫ q e b ∧ t e b ∘ₗ th f - th g' ∘ₗ t e a ∈ null (dT _) (dT _)) → T b ∘ₗ th f - th g ∘ₗ T a ∈ weak _ _ u := by
  have ex (e a b) (F : Tot (Y a) →ₗ[A] (n b).P) : ∃ G : _ →ₗ[A] QuotSMulTop (u ^ e) (n b).P, ∀ x, G (th (q e a) x) = mk (F x) :=
    desc (su e a) (Submodule.mkQ _ ∘ₗ F) fun x h => (ker e a x h).elim fun y h => mk_zero.2 ⟨F y, by rw [← h, map_smul]⟩
  choose π hπ using ex
  have cπ (e a) : CommutesUpToUnit 1 (dT _) (QuotSMulTop.map _ (n a).d) (π e a a (n a).s) := (su e a).forall.2 fun x => by
    simp [← (chn_one_th (q e a)).eq, hπ, (n a).hs.eq]
  obtain ⟨d, hd, τ, H⟩ := solve_maps mem (fun j a => bif j then (m a).d else 0) (fun j a => bif j then (n a).d else 0) hδ
    fun e a => π e a a (n a).s ∘ₗ t e a ∘ₗ (m a).r
  simp only [Bool.forall_bool, cond_true, cond_false, map_zero, null_zero] at H
  have cτ (a) : CommutesUpToUnit ε (m a).d (n a).d (τ a) := fun x => by
    simpa [sub_eq_zero] using H.1 a a (m a).d (ε.1 • (n a).d) 0 (fun e x => by simp [(m a).hr.eq, ch e a _, (cπ e a).eq]) x
  have cT (a) := (n a).hr.comp ((cτ a).comp (m a).hs)
  refine ⟨d, hd, fun a => u ^ k • (n a).r ∘ₗ τ a ∘ₗ (m a).s, fun a x => ?_, ?_, fun a b f g h => ?_⟩
  · simp only [LinearMap.smul_apply, cT a x, map_smul, one_mul, mul_one]; exact smul_comm ..
  · have := H.2 o o .id 0 ((n o).s ∘ₗ γ ∘ₗ (m o).r) fun e => mem_of_eq ((cπ e o).post ((m o).hr.pre (ho e))) (by simp [hπ])
    refine mem_of_eq (Submodule.smul_mem _ (u ^ k) (add_mem (mem_weak' ((n o).hr.post ((m o).hs.pre this))) (Submodule.smul_mem _ d
      (add_mem ((n o).weak_post (hγ.comp (chn_one_th (m o).z))) (Submodule.smul_mem _ (u ^ k) (add_mem ((n o).weak_post hγ) ((m o).weak_pre hγ))))))) fun x => ?_
    simp [FiniteComplexModel.rs]; module
  obtain ⟨l, h1, α, β, h2⟩ := (Eventually.and ((m a).sat_r (m b) f) ((n a).sat_s (n b) g)).exists
  have := H.2 a b (u ^ l • (m b).s ∘ₗ th f ∘ₗ (m a).r) (u ^ l • (n b).s ∘ₗ th g ∘ₗ (n a).r) 0 fun e => by
    obtain ⟨g', sq, h⟩ := h e
    replace sq (x) : th g' (th (q e a) x) = th (q e b) (th g x) := congrArg (th · x) sq
    have G : π e a b (u ^ l • (n b).s ∘ₗ th g ∘ₗ th (n a).z) ∈ null (dT _) (QuotSMulTop.map _ (n b).d) :=
      ⟨π e a b α, π e a b β, (su e a).forall.2 fun x => by rw [← (chn_one_th (q e a)).eq, hπ, hπ, hπ, h2]; rfl⟩
    refine mem_of_eq (sub_mem (add_mem ((cπ e b).post ((ch e b).post h1)) (Submodule.smul_mem _ (u ^ l * u ^ k) ((cπ e b).post ((m a).hr.pre h))))
      ((m a).hr.pre ((ch e a).pre G))) fun x => ?_
    obtain ⟨y, hy⟩ := su e a (t e a ((m a).r x))
    simp [FiniteComplexModel.rs, ← hy, sq, hπ]; module
  replace this : τ b ∘ₗ (m b).s ∘ₗ th f ∘ₗ (m a).r - (n b).s ∘ₗ th g ∘ₗ (n a).r ∘ₗ τ a ∈ sat u (null (m a).d (n b).d) :=
    mem_sat l (mem_of_eq this (by simp [smul_sub]))
  refine mem_of_eq (add_mem (sub_mem (mem_weak ((n b).hr.post' ((m a).hs.pre' this))) ((m a).weak_pre ((cT b).comp (chn_one_th f))))
    ((n b).weak_post ((chn_one_th g).comp (cT a)))) fun x => ?_
  simp [FiniteComplexModel.rs]; module

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.KrullChainMapExtension
