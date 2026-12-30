import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Solenoid.AbstractTrace
noncomputable section
open scoped Classical
open Function Set Filter Topology
namespace ArtinAllFields.EF.Op.Bd.Sol
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Bd.Sol
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K (map_cob)
variable {p g : ℕ} {R R' G G' I J L Q B B' 𝒜 𝒜' : Type} [CommRing R] [CommRing R'] [Group G] [Group G'] [TopologicalSpace L] [TopologicalSpace Q]
  [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R' B'] {𝔉 : Fib G I}

theorem exists_add' (v : 𝔉.Valid) {ρ : Representation R G B} {S : Submodule R B} {ρ' : Representation R' G B'} {S' : Submodule R' B'}
    (st : ∀ γ, ∀ b ∈ S, ρ γ b ∈ S) (st' : ∀ γ, ∀ b ∈ S', ρ' γ b ∈ S') (T : B →+ B') (mem : ∀ b ∈ S, T b ∈ S')
    (eqv : ∀ γ b, T (ρ γ b) = ρ' γ (T b)) : ∃ F : (𝔉.sys (fun γ => ρ γ) S).Ch →+ (𝔉.sys (fun γ => ρ' γ) S').Ch,
      (∀ s, ∀ a ∈ S, F (Sys.of _ s a) = Sys.of _ s (T a)) ∧ ∀ x, F (d x) = d (F x) := by
  have key (s : List I) (a : B) (m : a ∈ S) (t : List I) : Fn.co 𝔉 ρ' S' (Sys.of _ s (T a)) t = T (Fn.co 𝔉 ρ S (Sys.of _ s a) t) := by
    by_cases o : 𝔉.ok s
    · rw [Fn.co_of v (Fn.mem_sub.2 ⟨m, fun _ => o⟩), Fn.co_of v (Fn.mem_sub.2 ⟨mem a m, fun _ => o⟩)]
      by_cases e : ∃ γ, s.map (𝔉.act γ) = t
      · obtain ⟨γ, rfl⟩ := e
        simp only [Fn.gen_mv v, apply_ite T, eqv, map_zero]
      · simp only [Fn.gen_off e, map_zero]
    have {R B : Type} [CommRing R] [AddCommGroup B] [Module R B] (ρ : Representation R G B) (S : Submodule R B) (a : B) : (𝔉.sys (fun γ => ρ γ) S).of s a = 0 := by
      obtain rfl | n := eq_or_ne a 0
      exacts [Sys.of_zero, Sys.of_eq_zero (.inr (.inl fun m => o ((Fn.mem_sub.1 m).2 n)))]
    simp [this]
  have (x : (𝔉.sys (fun γ => ρ γ) S).Ch) : ∃ y, ∀ t, Fn.co 𝔉 ρ' S' y t = T (Fn.co 𝔉 ρ S x t) := by
    induction x using Sys.Ch.ind with
    | of s a m => exact ⟨_, key s a (Fn.mem_sub.1 m).1⟩
    | add x y a b => obtain ⟨x, a⟩ := a; obtain ⟨y, b⟩ := b; exact ⟨x + y, by simp [a, b]⟩
  obtain ⟨F, e⟩ : ∃ F : (𝔉.sys (fun γ => ρ γ) S).Ch →+ (𝔉.sys (fun γ => ρ' γ) S').Ch, ∀ s, ∀ a ∈ S, F (Sys.of _ s a) = Sys.of _ s (T a) := by
    choose F e using this
    exact ⟨.mk' F fun x y => Fn.co_inj v st' (funext (by simp [e])), fun s a m => Fn.co_inj v st' (funext fun t => (e _ t).trans (key s a m t).symm)⟩
  refine ⟨F, e, Sys.Ch.ind (fun s a m => ?_) fun x y a b => by simp only [map_add, a, b]⟩
  have k := Fn.mem_sub.1 m
  rw [e s a k.1, (Fn.valid_sys v st).d_of m, (Fn.valid_sys v st').d_of (Fn.mem_sub.2 ⟨mem a k.1, fun n => k.2 (ne_zero_of_map n)⟩), map_cob]
  simp only [e _ a k.1]

def HasTr (𝔉 : Fib G I) (𝔊 : Fib G' J) (π : I → J) (mv : G' →* Equiv.Perm L) (g : ℕ) (f : List 𝒜 → List I → ℤ) (f' : List 𝒜' → List J → ℤ) (ℓ' : L → 𝒜')
    (ℓ : L × Q → 𝒜) (τ : List I → L → Set Q → R) (a : R) : Prop :=
  ∃ y, 𝔉.cls f ℓ (cup g (fun s => (sy R 𝔊 mv).of (s.map π)) (fi τ)) (fun _ => (1 : R)) = a • 𝔊.cls f' ℓ' (sy R 𝔊 mv).of (fun _ => 1) + d y

variable [hp : Fact p.Prime]

theorem smooth_algebraMap [Algebra ℤ_[p] R] (nil : IsNilpotent (p : R)) : IsLocallyConstant (algebraMap ℤ_[p] R) := by
  obtain ⟨k, e⟩ := nil
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-k))] with y h
  obtain ⟨c, h⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 h))
  rw [← sub_eq_zero, ← map_sub, h]; simp [e]

variable [T2Space L] [T2Space Q] [AddCommGroup Q] {q : G →* G'} {mv : G' →* Equiv.Perm L} {aff : G →* Equiv.Perm Q} {t : Fin g → q.ker} {V : Set Q}
  {𝔊 : Fib G' J} {π : I → J} {α : G →* Equiv.Perm 𝒜} {α' : G' →* Equiv.Perm 𝒜'} {D : ℕ} {good : Set 𝒜} {good' : Set 𝒜'} {f : List 𝒜 → List I → ℤ}
  {f' : List 𝒜' → List J → ℤ} {ℓ' : L → 𝒜'} (A : Rad p q mv aff t V) (M : Retr 𝔉 𝔊 q π) (hf : 𝔉.IsFund (D + g) α good f) (hf' : 𝔊.IsFund D α' good' f')
  (lab' : IsProperLabelling mv α' good' ℓ')
include A M hf hf' lab'

theorem HasTr.map {ℓ} {τ : List I → L → Set Q → R} {a} (h : HasTr 𝔉 𝔊 π mv g f f' ℓ' ℓ τ a) (F : Fam 𝔉 q mv aff τ) (lab : IsProperLabelling (tot q mv aff) α good ℓ) (φ : R →+* R') :
    HasTr 𝔉 𝔊 π mv g f f' ℓ' ℓ (fun s m U => φ (τ s m U)) (φ a) := by
  have v := hf.valid
  have W : (sy R 𝔊 mv).Valid := Fn.valid_sys hf'.valid (rep_mem A.cL)
  obtain ⟨T, o, b⟩ := exists_add' hf'.valid (rep_mem (R := R) A.cL) (rep_mem (R := R') A.cL) (φ.toAddMonoidHom.compLeft L)
    (fun h m => mem_Sc.2 ((mem_Sc.1 m).comp φ φ.map_zero)) fun _ _ => rfl
  obtain ⟨y, e⟩ := h
  rw [← hf.desc_cls lab.soft (lab.const 1) ((F.isCocycle M.mor g).isCo (A.valid v) W (Sys.isCo_of _)), lab'.smul_cls hf'.toIsFam] at e
  rw [HasTr, lab'.smul_cls hf'.toIsFam]
  refine ⟨T y, .trans (.symm ?_) ((congrArg T e).trans ((map_add _ _ _).trans (congrArg₂ _ ?_ (b y))))⟩
  · have m := (Fn.isCh_topCycle_and_del_eq_zero lab.soft hf.toIsFam (lab.const (1 : R))).1.mixed
    refine (m.map_chainOfFun v (T.comp (Sys.cap _ _ π g (fi τ)).toAddMonoidHom)).trans (congrArg 𝔉.sum (funext fun s => ?_))
    refine (congrArg T ((F.isCocycle M.mor g).cap_of (A.valid v) W (m.sub s))).trans ((o _ _ (F.mem _ (m.mem s))).trans (congrArg (Sys.of _ _) (funext fun y => ?_)))
    let _ := φ.toAlgebra
    refine (integ_map (F.dist _ y) (slice (m.mem s) y) (Algebra.linearMap R R')).symm.trans ?_
    simp only [Fn.topCycle, map_zsmul, Algebra.linearMap_apply, map_one]; rfl
  · have m := (Fn.isCh_topCycle_and_del_eq_zero lab'.soft hf'.toIsFam (lab'.const a)).1.mixed
    refine (m.map_chainOfFun hf'.valid T).trans (congrArg 𝔊.sum (funext fun r => ?_))
    exact (o r _ (m.mem r)).trans (congrArg _ (funext fun y => map_zsmul φ _ _))

theorem free [SecondCountableTopology L] [Nonempty L] (hom : ∀ m m' : L, ∃ e : L ≃ₜ L, e m = m' ∧ ∀ γ y, e (mv γ y) = mv γ (e y)) (i : I) :
    ∃ u : ℤ_[p]ˣ, ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], IsNilpotent (p : R) → ∀ (τ : List I → L → Set Q → R) ℓ, Fam 𝔉 q mv aff τ →
      (∀ m, torus (fun γ : q.ker => 𝔉.act γ) i t (τ · m V) = 1) → IsProperLabelling (tot q mv aff) α good ℓ → HasTr 𝔉 𝔊 π mv g f f' ℓ' ℓ τ (algebraMap _ R u.val) := by
  let 𝒞 : Set (Set ℤ_[p]ˣ) := {C | ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℤ_[p] R) (τ : List I → L → Set Q → R), IsNilpotent (p : R) ∧ Fam 𝔉 q mv aff τ ∧
    (∀ m, torus (fun γ : q.ker => 𝔉.act γ) i t (τ · m V) = 1) ∧
    C = (algebraMap ℤ_[p] R ∘ Units.val) ⁻¹' {a | ∀ ℓ, IsProperLabelling (tot q mv aff) α good ℓ → HasTr 𝔉 𝔊 π mv g f f' ℓ' ℓ τ a}}
  suffices (⋂₀ 𝒞).Nonempty from this.imp fun u h R a c nil τ ℓ F per => h _ ⟨R, a, c, τ, nil, F, per, rfl⟩ ℓ
  obtain e | ne := 𝒞.eq_empty_or_nonempty
  · simp [e]
  have := ne.to_subtype
  have cl : ∀ C ∈ 𝒞, IsClosed C := by
    rintro _ ⟨R, _, _, τ, nil, -, -, rfl⟩
    exact ⟨(smooth_algebraMap nil).comp_continuous Units.continuous_val _ᶜ⟩
  refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed ?_ ?_ (fun C h => (cl C h).isCompact) cl
  · rintro _ ⟨R, _, _, τ, ⟨k, e⟩, F, per, rfl⟩ _ ⟨R', _, _, τ', ⟨k', e'⟩, F', per', rfl⟩
    have F₂ : Fam 𝔉 q mv aff fun s m U => (τ s m U, τ' s m U) :=
      ⟨fun s m U U' a b c => Prod.ext (F.dist s m U U' a b c) (F'.dist s m U U' a b c), fun s U u => (F.smooth s U u).prodMk (F'.smooth s U u),
        fun s m U u => Prod.ext ((map_cob (AddMonoidHom.fst R R') ..).trans (F.closed s m U u)) ((map_cob (AddMonoidHom.snd R R') ..).trans (F'.closed s m U u)),
        fun γ s m U u => Prod.ext (F.eqv γ s m U u) (F'.eqv γ s m U u)⟩
    exact ⟨_, ⟨R × R', inferInstance, inferInstance, _, ⟨k + k', by ext <;> simp [pow_add, e, e']⟩, F₂,
      fun m => Prod.ext ((Kron.map_kuhn _ _ (AddMonoidHom.fst R R')).trans (per m)) ((Kron.map_kuhn _ _ (AddMonoidHom.snd R R')).trans (per' m)), rfl⟩,
      fun u h ℓ l => (h ℓ l).map A M hf hf' lab' F₂ l (.fst R R'), fun u h ℓ l => (h ℓ l).map A M hf hf' lab' F₂ l (.snd R R')⟩
  · rintro _ ⟨R, _, _, τ, nil, F, per, rfl⟩
    refine (A.main nil isUnit_one M hf hf' lab' hom i).imp fun u h ℓ l => ?_
    rw [comp_apply, Algebra.algebraMap_eq_smul_one]; exact h τ ℓ F per l

end ArtinAllFields.EF.Op.Bd.Sol
