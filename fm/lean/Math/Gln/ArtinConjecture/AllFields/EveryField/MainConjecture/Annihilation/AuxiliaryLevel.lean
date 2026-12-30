import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElementDefs
import Gln.ArtinConjecture.AllFields.Monodromy.Lemmas
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.Annihilation
open ArtinSoluble Lines
open ArtinSoluble.C.Lev (IsHom isHom_dir)
open ArtinSoluble.C.Lev renaming Zero → Van
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {X Q S T : F.Lev} {R : Set (Place p)} {γ η : F.G → ℤ_[p]} {w u : Place p}

variable (X Q S) in
def Tm : Submodule ℤ_[p] (F.G → ℤ_[p]) where
  carrier := {γ | IsHom (K := F.K) S.set γ ∧ (∀ w ∈ X, Van (K := F.K) γ w.D) ∧ ∀ w ∈ Q, Van (K := F.K) γ w.I}
  zero_mem' := ⟨(C.Lev.homs F.K _ _).zero_mem, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  add_mem' a b := ⟨(C.Lev.homs F.K _ _).add_mem a.1 b.1, fun w h g k => by simp [a.2.1 w h g k, b.2.1 w h g k],
    fun w h g k => by simp [a.2.2 w h g k, b.2.2 w h g k]⟩
  smul_mem' r _ a := ⟨(C.Lev.homs F.K _ _).smul_mem r a.1, fun w h g k => by simp [a.2.1 w h g k], fun w h g k => by simp [a.2.2 w h g k]⟩

theorem tm_le_tm_of_le (h : S ≤ T) : Tm X Q S ≤ Tm X Q T := fun _ a => ⟨a.1.mono h, a.2⟩

theorem exists_cl (h : IsHom (K := F.K) S.set γ) : ∃ l : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p], γ = fun g => (l (S.toCl g)).toAdd :=
  (Aux.exists_cl h.hom h.unr).imp fun l e => funext fun g => ((congrArg l (cl_coe g)).symm.trans (e g g.2)).symm

theorem mem_tameKer {g} : S.toCl g ∈ tameKer X.set Q.set S ↔ ∀ γ ∈ Tm X Q S, γ g = 0 := by
  simp only [tameKer, Subgroup.mem_iInf]
  refine ⟨fun h γ m => ?_, fun h l t => h _ ⟨isHom_dir l, t.1, t.2⟩⟩
  obtain ⟨l, rfl⟩ := exists_cl m.1
  exact h l ⟨m.2.1, m.2.2⟩

theorem tameKer_top : tameKer X.set Q.set S = ⊤ ↔ Tm X Q S = ⊥ := by
  rw [Subgroup.eq_top_iff', Submodule.eq_bot_iff]
  exact ⟨fun h γ m => funext fun g => mem_tameKer.1 (h _) γ m, fun h g => S.toCl_out g ▸ mem_tameKer.2 fun γ m => congrFun (h γ m) _⟩

theorem moves (h : γ ∈ Tm X Q S) (ne : γ ≠ 0) : ¬ Van (K := F.K) γ (epsKer p) := fun e => by
  have a : IsHom (K := F.K) X.setᶜ γ := h.1.shrink fun w _ m g hg => h.2.1 w (not_not.1 m) g (w.I_le_D hg)
  have := a.coe.eq_zero E.v_mem (not_not.2 (X.isLevel.pPlaces_subset E.v_mem)) fun g hg => congrArg Subtype.val (e g hg)
  exact ne (funext fun g => Subtype.ext (congrFun this g))

theorem not_prime (hw : w ∉ S) (hu : u ∈ S) : u ∉ w.prime F.G := by
  rintro ⟨g, hg, rfl⟩
  exact hw (inv_smul_smul g w ▸ S.isLevel.stable g⁻¹ (inv_mem hg) _ hu)

theorem van_smul (a : IsHom (K := F.K) R γ) {k} (hk : k ∈ F.G) (z : Van (K := F.K) γ (k • w).D) : Van (K := F.K) γ w.D := fun g hg => by
  simpa [a.mul, a.inv] using z (⟨k, hk⟩ * g * ⟨k, hk⟩⁻¹) (Place.conj_mem_D_smul.2 hg)

theorem mem_tm_of_vanishing (l : X ⊔ Q ≤ S) (a : IsHom (K := F.K) T.set γ) (h : ∀ w ∈ S, Van (K := F.K) γ w.D) : γ ∈ Tm X Q T :=
  ⟨a, fun w m => h w (l (.inl m)), fun w m g hg => h w (l (.inr m)) g (w.I_le_D hg)⟩

theorem eventually_ne {a b : ℤ_[p]} (h : a ≠ 0 ∨ b ≠ 0) : ∀ᶠ n : ℕ in .cofinite, n • b + a ≠ 0 := by
  obtain rfl | ne := eq_or_ne b 0
  · exact .of_forall fun _ => by simpa using h
  · exact (Function.Injective.tendsto_cofinite (f := fun n : ℕ => n • b + a) fun _ _ => by simp [ne]).eventually (Filter.eventually_cofinite_ne 0)

theorem exists_generic {M : Submodule ℤ_[p] (F.G → ℤ_[p])} (P : (F.G → ℤ_[p]) → Prop)
    (o : ∀ γ ∈ M, ∀ δ ∈ M, P γ → ∀ᶠ n : ℕ in .cofinite, P (n • δ + γ)) (ne : ∃ γ ∈ M, P γ) {σ : Type} (s : Finset σ) (g : σ → F.G)
    (h : ∀ i ∈ s, ∃ δ ∈ M, δ (g i) ≠ 0) : ∃ γ ∈ M, P γ ∧ ∀ i ∈ s, γ (g i) ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simpa using ne
  | cons j s _ ih =>
    simp only [Finset.forall_mem_cons] at h ⊢
    obtain ⟨γ, m, a, b⟩ := ih h.2
    obtain ⟨δ, m', c⟩ := h.1
    obtain ⟨n, h⟩ := ((o γ m δ m' a).and ((eventually_ne (a := γ (g j)) (.inr c)).and
      (s.eventually_all.2 fun i hi => eventually_ne (b := δ (g i)) (.inl (b i hi))))).exists
    exact ⟨_, add_mem (nsmul_mem m' n) m, h⟩

def plus (S : F.Lev) (h : IsPrimeSet F.G R) : F.Lev := ⟨S.set ∪ R, S.isLevel.union h⟩

structure Frees (T : F.Lev) (η : F.G → ℤ_[p]) (R : Set (Place p)) : Prop where
  set : IsPrimeSet F.G R
  new : ∀ w ∈ T, w ∉ R
  deep : ∀ w ∈ R, w.IsDeep F.G
  ne : ∀ w ∈ R, ¬ Van (K := F.K) η w.D
  onto : Aux.Onto F.G ℤ_[p] T.set R

theorem exists_frees (h : IsHom (K := F.K) T.set η) (ne : ¬ Van (K := F.K) η (epsKer p)) : ∃ R, Frees T η R := by
  obtain ⟨N, -, hN⟩ := h.zeros
  obtain ⟨R, a, d, o⟩ := Aux.exists_onto (K := F.K) F.odd (E.complex.mono F.le) T.isLevel
    (Aux.Generates.compl (M := N) fun le => ne fun g hg => (hN g).1 (le ⟨g.2, hg⟩))
  refine ⟨R, a.primeSet, fun _ h => Set.disjoint_left.1 a.disjoint h, d, fun w hw z => ?_, o⟩
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K w
  obtain ⟨x, hx, xK, e⟩ := a.cl_frob hw hφ
  obtain ⟨l, rfl⟩ := exists_cl h
  have e := e _ subset_rfl
  rw [cl_of_mem hφ.1, cl_of_mem xK] at e
  exact hx ((hN ⟨x, xK⟩).2 ((congrArg l e.symm).trans (z ⟨φ, hφ.1⟩ hφ.mem_D)))

namespace Frees
variable (h : Frees T η R)
include h

theorem deepLE (S : F.Lev) : S.DeepLE (plus S h.set) := ⟨fun _ => .inl, fun w a b => h.deep w (Or.resolve_left a b)⟩

theorem extend (hw : w ∈ T) (f : ↥(w.D ⊓ F.G) →ₜ* Multiplicative ℤ_[p]) : ∃ δ, IsHom (K := F.K) (R ∪ w.prime F.G) δ ∧
    (∀ (g : F.G) (hg : ↑g ∈ w.D), δ g = (f ⟨g, hg, g.2⟩).toAdd) ∧ ∀ u ∈ T, u ∉ w.prime F.G → Van δ u.D := by
  obtain ⟨G, a, b, c⟩ := Aux.Onto.exists_char (K := F.K) h.onto (fun _ : Unit => w) (fun _ => hw) (fun _ _ _ _ _ => rfl) fun _ => f
  exact ⟨fun g => (G g).toAdd, ⟨map_mul G, G.continuous, fun u hu => c u (hu <| .inl ·) fun _ => (hu <| .inr ·)⟩, a (), fun u hu n => b u hu fun _ => n⟩

theorem unr (hw : w ∈ T) {φ : F.G} (hφ : w.IsFrob F.G φ) :
    ∃ δ : F.G → ℤ_[p], IsHom (K := F.K) R δ ∧ δ φ = 1 ∧ ∀ u ∈ T, u ∉ w.prime F.G → Van (K := F.K) δ u.D := by
  obtain ⟨l, hl⟩ := Aux.Onto.frob_basis (K := F.K) h.onto (fun _ : Unit => w) _ (fun _ => hφ) (fun _ => hw) (fun _ _ _ _ _ => rfl) subset_rfl
  have k := isHom_dir (K := F.K) (ContinuousMonoidHom.comp ⟨.mk' (fun x => .ofAdd (x.toAdd ())) fun _ _ => rfl,
    continuous_apply (A := fun _ : Unit => ℤ_[p]) ()⟩ l)
  obtain ⟨δ, a, b, c⟩ := h.extend hw (k.hom.comp ⟨Subgroup.inclusion inf_le_right, continuous_subtype_val.subtype_mk _⟩)
  refine ⟨δ, a.shrink fun u m n => a.prime_I (m.resolve_left n) fun g hg => (b g (w.I_le_D hg)).trans (k.unr w (h.new w hw) g hg),
    (b φ hφ.mem_D).trans ?_, c⟩
  exact congrFun ((congrArg l (cl_coe φ)).symm.trans (hl ())) ()

theorem exists_tameHom_not_vanishing (l : X ⊔ Q ≤ T) (S : F.Lev) (hw : w ∈ T) (hX : w ∉ X) : ∃ δ ∈ Tm X Q (plus S h.set), ¬ Van (K := F.K) δ w.D := by
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K w
  obtain ⟨δ, a, b, c⟩ := h.unr hw (φ := ⟨φ, hφ.1⟩) hφ
  exact ⟨δ, ⟨a.mono fun _ => .inr, fun u hu => c u (l (.inl hu)) (not_prime hX hu), fun u hu => a.unr u (h.new u (l (.inr hu)))⟩,
    fun z => one_ne_zero (b.symm.trans (z _ hφ.mem_D))⟩

theorem coord {q : Marked p} (d : q.IsDeep F.G) (hw : q.w ∈ T) (x y : ℤ_[p]) : ∃ δ : F.G → ℤ_[p], IsHom (K := F.K) (T.set ∪ R) δ ∧
    δ (inK F.G q.τ) = x ∧ δ (inK F.G q.φ) = y ∧ ∀ u ∈ T, u ∉ q.w.prime F.G → Van (K := F.K) δ u.D := by
  obtain ⟨f, hf⟩ := Aux.AuxiliaryPrimeExistence₃.exists_tau_char (K := F.K) d
  obtain ⟨α, a₁, a₂, a₃⟩ := h.extend hw f
  obtain ⟨β, b₁, b₂, b₃⟩ := h.unr hw (φ := inK F.G q.φ) (by rw [inK_of_mem d.isFrob.1]; exact d.isFrob)
  have a : α (inK F.G q.τ) = 1 := by rw [inK_of_mem (K := F.G) d.isTau.1.2]; exact (a₂ _ (q.w.I_le_D d.isTau.1.1)).trans (hf _)
  have b : β (inK F.G q.τ) = 0 := b₁.tau_eq d (h.new _ hw)
  refine ⟨x • α + (y - x * α (inK F.G q.φ)) • β, (C.Lev.homs F.K _ _).add_mem (Submodule.smul_mem _ _ (a₁.mono ?_))
    (Submodule.smul_mem _ _ (b₁.mono fun _ => .inr)), by simp [a, b], by simp [b₂], fun u m n g hg => by simp [a₃ u m n g hg, b₃ u m n g hg]⟩
  rintro _ (m | ⟨g, hg, rfl⟩)
  exacts [.inr m, .inl (T.isLevel.stable g hg _ hw)]

end Frees

theorem isFrob (v : F.Prime) : v.place.IsFrob F.G (Gal.frob v) :=
  Classical.epsilon_spec (p := fun g : F.G => v.place.IsFrob F.G g) ((Place.exists_isFrob F.K _).elim fun φ h => ⟨⟨φ, h.1⟩, h⟩)

theorem visibleExtension_step (d : S.DeepLE T)
    (h : ∀ w ∈ T, w ∉ S → ∃ γ, IsHom (K := F.K) S.set γ ∧ (γ ∈ Tm X Q S ∨ Tm X Q S = ⊥) ∧ ¬ Van γ w.D) : IsVisibleExtension X.set Q.set S T := by
  refine .single ⟨d, fun v hv => ?_⟩
  rw [Finset.mem_sdiff, T.mem_primes, S.mem_primes] at hv
  obtain ⟨γ, a, b, c⟩ := h _ hv.1 hv.2
  have ne := mt (a.frob (isFrob v) (a.unr _ hv.2)) c
  refine ⟨fun o => ?_, fun m => tameKer_top.2 (b.resolve_left fun b => ne (mem_tameKer.1 m γ b))⟩
  obtain ⟨l, rfl⟩ := exists_cl a
  exact ne (l.toMonoidHom.isOfFinOrder o).eq_one'

theorem deepLE_of_isVisibleExtension {X Q} (h : IsVisibleExtension X Q S T) : S.DeepLE T := by
  induction h with
  | refl => exact .refl _
  | tail _ b a => exact ⟨a.le.trans b.1.le, fun w x y => (em _).elim (a.deep w · y) (b.1.deep w x)⟩

variable (l : X ⊔ Q ≤ S)
include l

theorem exists_first : ∃ T, IsVisibleExtension X.set Q.set S T ∧ ∃ γ ∈ Tm X Q T, ∃ z ∈ inertiaOff F.G S.set, γ z ≠ 0 := by
  obtain ⟨η, a, b, c⟩ : ∃ η, IsHom (K := F.K) S.set η ∧ (η ∈ Tm X Q S ∨ Tm X Q S = ⊥) ∧ ¬ Van η (epsKer p) := by
    by_cases h : Tm X Q S = ⊥
    · obtain ⟨l, g, a, b⟩ := C.Lev.exists_dir_epsKer F.odd F.le S.isLevel
      exact ⟨_, isHom_dir l, .inr h, fun z => b (z g a)⟩
    · obtain ⟨γ, m, ne⟩ := (Submodule.ne_bot_iff _).1 h
      exact ⟨γ, m.1, .inl m, moves m ne⟩
  obtain ⟨g, hg, ne⟩ := not_forall₂.1 c
  obtain ⟨q, o, -, -, n, e, ε, -⟩ := chebotarev S.isLevel.1 g.2 Set.countable_empty
  have hw : q.w ∉ S := by simpa using n 1
  have d : q.IsDeep F.G := ⟨o, (o.isFrob.isDeep_iff o.moving.not_mem_pPlaces).2 (ε.trans hg)⟩
  have nq : ¬ Van η q.w.D := fun z => ne <| by
    obtain ⟨l, rfl⟩ := exists_cl a
    have := (cl_coe (g⁻¹ * ⟨_, o.isFrob.mem⟩)).symm.trans (cl_eq_one_of_mem_ramKer e)
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact (congrArg l this).trans (z _ o.isFrob.mem_D)
  obtain ⟨R, h⟩ := exists_frees (T := S.add q.w) (a.mono fun _ => .inl) c
  obtain ⟨δ, d₁, d₂, -, d₃⟩ := h.coord d (S.mem_add_self _) 1 0
  have key : ∀ w ∈ plus (S.add q.w) h.set, w ∉ S → w.IsDeep F.G ∧ ¬ Van η w.D := by
    rintro w ((m | ⟨k, hk, rfl⟩) | m) n
    exacts [(n m).elim, ⟨d.deep.smul hk, mt (van_smul a hk) nq⟩, ⟨h.deep w m, h.ne w m⟩]
  exact ⟨plus (S.add q.w) h.set, visibleExtension_step ⟨fun _ m => .inl (.inl m), fun w m n => (key w m n).1⟩ fun w m n => ⟨η, a, b, (key w m n).2⟩, δ,
    mem_tm_of_vanishing l d₁ fun u hu => d₃ u (.inl hu) (not_prime hw hu), inK F.G q.τ,
    ⟨q.w, hw, by rw [inK_of_mem (K := F.G) d.isTau.1.2]; exact d.isTau.1.1⟩, d₂.trans_ne one_ne_zero⟩

theorem exists_both (ne : Tm X Q S ≠ ⊥) (d : S.DeepLE T) : ∃ T', IsVisibleExtension X.set Q.set S T' ∧ IsVisibleExtension X.set Q.set T T' := by
  obtain ⟨γ, m, ne⟩ := (Submodule.ne_bot_iff _).1 ne
  obtain ⟨R, h⟩ := exists_frees (tm_le_tm_of_le d.le m).1 (moves m ne)
  have v : ∀ {S}, γ ∈ Tm X Q S → IsVisibleExtension X.set Q.set S (plus S h.set) := fun m =>
    visibleExtension_step (h.deepLE _) fun w a b => ⟨γ, m.1, .inl m, h.ne w (Or.resolve_left a b)⟩
  refine ⟨plus T h.set, .trans (v m) (visibleExtension_step ⟨fun _ => Or.imp_left (d.le ·), fun w a b => d.deep w (Or.resolve_right a (b <| .inr ·)) (b <| .inl ·)⟩
    fun w a b => ?_), v (tm_le_tm_of_le d.le m)⟩
  obtain ⟨δ, m, ne⟩ := h.exists_tameHom_not_vanishing (l.trans d.le) S (Or.resolve_right a (b <| .inr ·)) fun x => b (.inl (l (.inl x)))
  exact ⟨δ, m.1, .inl m, ne⟩

theorem exists_regular (m : η ∈ Tm X Q S) {z} (ne : η z ≠ 0) :
    ∃ T, S.DeepLE T ∧ ∃ γ ∈ Tm X Q T, γ z ≠ 0 ∧ ∀ w ∈ T, w ∉ X → ¬ Van (K := F.K) γ w.D := by
  obtain ⟨R, h⟩ := exists_frees m.1 (moves m fun e => ne (congrFun e z))
  have m := tm_le_tm_of_le (h.deepLE S).le m
  obtain ⟨n, v, hv⟩ := (plus S h.set).isLevel.toIsPrimeSet.exists_reps
  have : ∀ i : {i // v i ∉ X}, ∃ δ ∈ Tm X Q (plus S h.set), ¬ Van (K := F.K) δ (v i).D := fun i =>
    Or.elim (hv.mem i) (h.exists_tameHom_not_vanishing l S · i.2) fun a => ⟨η, m, h.ne _ a⟩
  simp only [Van, not_forall] at this
  choose δ hδ g hg nz using this
  obtain ⟨γ, m, a, b⟩ := exists_generic (fun γ => γ z ≠ 0) (fun γ _ δ _ h => eventually_ne (.inl h)) ⟨η, m, ne⟩ .univ g fun i _ => ⟨_, hδ i, nz i⟩
  refine ⟨_, h.deepLE S, γ, m, a, fun w hw hX z => ?_⟩
  obtain ⟨i, k, hk, rfl⟩ := hv.surj w hw
  exact b ⟨i, mt (X.isLevel.stable k hk _) hX⟩ (Finset.mem_univ _) (van_smul m.1 hk z _ (hg _))

end ArtinAllFields.EF.MC.Annihilation
