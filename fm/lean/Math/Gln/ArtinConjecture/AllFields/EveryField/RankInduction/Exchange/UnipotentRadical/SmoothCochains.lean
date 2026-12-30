import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.SmoothCochainsDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
open Topology Filter Function _root_.ArtinAllFields.Ch
open Sh (IsSmoothRep)
open _root_.ArtinAllFields.Cx.StandardResolution₂ (LC)
open ArtinSoluble.Z.K (cob_map cob_cons cob_congr cob_add cob_sub)
variable {p k : ℕ} {R Q N V V' B : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [AddCommGroup N] [TopologicalSpace V] [MulAction Q V]
  [TopologicalSpace V'] [MulAction Q V'] [AddCommGroup B] [Module R B] {ν : AddChar N Q} {X X' Y Y' : Rep.{0} R Q}
open ArtinSoluble.Z.K (prism map_prism prism_mem cob_prism)

variable (X Y) in
abbrev Eqv (f : X →ₗ[R] Y) : Prop := ∀ q x, f (X.ρ q x) = Y.ρ q (f x)

theorem prism_move {I J I' J' : Type} {f g : I → J} (f' g' : I' → J') (α : I' → I) (β : J' → J) (a : ∀ i, f (α i) = β (f' i)) (b : ∀ i, g (α i) = β (g' i))
    (c : List J → B) (s) : prism f g c (List.map α s) = prism f' g' (fun t => c (t.map β)) s := by
  induction s generalizing c <;> simp [prism, comp_def, *]

theorem prism_plus {I J : Type} (f g : I → J) (c c' : List J → B) (s) : prism f g (fun t => c t + c' t) s = prism f g c s + prism f g c' s := by
  rw [← sub_eq_iff_eq_add, ← ArtinSoluble.Z.K.prism_sub]; simp

theorem prism_null {I J : Type} {f g : I → J} {c : List J → B} {s : List I} (h : ∀ t, t.length = s.length + 1 → c t = 0) : prism f g c s = 0 :=
  prism_mem (S := (⊥ : AddSubgroup B)) fun t _ => h t

theorem cob_trunc {I : Type} (c : List I → B) (s) : cob (fun t => if t.length = k then c t else 0) s = if s.length = k + 1 then cob c s else 0 := by
  split_ifs
  exacts [cob_congr fun _ _ _ => if_pos (by omega), (cob_congr fun _ _ _ => if_neg (by omega)).trans ArtinSoluble.Z.K.cob_zero]

namespace IsCoch
section
variable {φ ψ : X → List V → Y} (c : IsCoch k X Y φ)
include c

def lin : X →ₗ[R] List V → Y := ⟨⟨φ, fun x y => funext (c.add x y)⟩, fun r x => funext (c.smul r x)⟩

@[simp] theorem lin_apply (x) : c.lin x = φ x := rfl

theorem zero (s) : φ 0 s = 0 := congrFun c.lin.map_zero s

theorem pre {f} (e : Eqv X' X f) : IsCoch k X' Y fun x => φ (f x) :=
  ⟨by simp [c.add], by simp [c.smul], fun _ => c.nil _, fun _ => c.len _, fun _ => c.lc _, fun q x => e q x ▸ c.eqv q _⟩

theorem post {f} (e : Eqv Y Y' f) : IsCoch k X Y' fun x s => f (φ x s) :=
  ⟨by simp [c.add], by simp [c.smul], by simp [c.nil], fun x s l => by simp [c.len x s l], fun x T _ l => (c.lc x T l).comp f, fun q x s => by rw [c.eqv, e]⟩

theorem sub (e : IsCoch k X Y ψ) : IsCoch k X Y fun x s => φ x s - ψ x s :=
  ⟨by simp [c.add, e.add, add_sub_add_comm], by simp [c.smul, e.smul, smul_sub], by simp [c.nil, e.nil], fun x s l => by simp [c.len x s l, e.len x s l],
    fun x T _ l => (c.lc x T l).sub (e.lc x T l), by simp [c.eqv, e.eqv]⟩

protected theorem cob : IsCoch (k + 1) X Y fun x => cob (φ x) :=
  ⟨fun x y s => by rw [funext (c.add x y), cob_add], fun r x s => by rw [funext (c.smul r x)]; exact (lin_cob (.lsmul R Y r) _ s).symm, fun _ => rfl,
    fun x s l => (cob_congr fun t _ _ => c.len x t (by omega)).trans ArtinSoluble.Z.K.cob_zero, fun x => (c.lc x).cob, by simp [cob_map, c.eqv, lin_cob]⟩

theorem frames (i : C(V', V)) (hi : ∀ (q : Q) v, i (q • v) = q • i v) : IsCoch k X Y fun x s => φ x (List.map i s) :=
  ⟨by simp [c.add], by simp [c.smul], c.nil, fun x s l => c.len x _ (by simpa), fun x T _ l => by simpa [comp_def] using c.lc x T (l.map i.comp),
    by simp [← c.eqv, comp_def, hi]⟩

theorem prism_lin {I : Type} (f g : I → V) (s) : IsLinearMap R fun x => prism f g (φ x) s :=
  ⟨fun x y => by rw [funext (c.add x y), prism_plus], fun r x => by rw [funext (c.smul r x)]; exact (map_prism (LinearMap.lsmul R Y r) ..).symm⟩

end

theorem isBd_of_frames {φ : X → List V → Y} (c : IsCoch (k + 1) X Y φ) (cl : ∀ x s, cob (φ x) s = 0) (i : C(V', V)) (r : C(V, V'))
    (hi : ∀ (q : Q) v, i (q • v) = q • i v) (hr : ∀ (q : Q) v, r (q • v) = q • r v) (b : IsBd k X Y fun x s => φ x (List.map i s)) : IsBd k X Y φ := by
  obtain ⟨ψ, a, e⟩ := b
  have P : IsCoch k X Y fun x => prism id (i ∘ r) (φ x) := by
    refine ⟨fun x y s => (c.prism_lin _ _ s).1 x y, fun r x s => (c.prism_lin _ _ s).2 r x, fun _ => rfl,
      fun x s l => prism_null fun t _ => c.len x t (by omega), fun x T _ l => ?_, fun q x s => ?_⟩
    · have : IsLocallyConstant _ := prism_mem (S := ArtinAllFields.Cx.StandardResolution₂.lcs Y T) (f := id) (g := (i.comp r).comp) (s := l) fun t _ _ => c.lc x T t
      convert this using 2 with y
      exact (prism_move (f := id) (g := i ∘ r) id (i.comp r).comp (fun f : C(T, V) => f y) (fun f : C(T, V) => f y) (fun _ => rfl) (fun _ => rfl) _ l).trans
        (map_prism (Pi.evalAddMonoidHom (fun _ => Y) y) _ _ (fun (t : List C(T, V)) y => φ x (t.map (· y))) l).symm
    · rw [prism_move id (i ∘ r) _ (q • ·), map_prism] <;> simp [c.eqv, hi, hr]
  refine ⟨_, (a.frames r hr).sub P, fun x s => ?_⟩
  rw [cob_sub, ← cob_map, ← e, cob_prism, prism_null fun t _ => cl x t]
  simp

variable {φ : X → List Q → Y} (c : IsCoch k X Y φ) (l : IsLevi ν Y)
include c l

theorem res_of (s x) : res ν φ (Sys.of _ s x) = φ x (s.map ν) := by
  refine Sys.IsCo.desc_of (η := fun s x => φ x (s.map ν)) ⟨c.nil, fun _ => ⟨by simp [c.add], by simp [c.smul]⟩, by simp [c.zero], fun t s x _ _ => ?_⟩ trivial
  simpa [comp_def, ν.map_add_eq_mul, l.triv] using c.eqv (ν t.toAdd) x (s.map ν)

theorem res_d (cl : ∀ x s, cob (φ x) s = 0) (w) : res ν φ (d w) = 0 := by
  induction w using Sys.Ch.ind with
  | add x y a b => simp [a, b]
  | of s x m => simpa only [valid.d_of m, lin_cob, c.res_of l, cob_map] using cl x (s.map ν)

theorem res_act (h : IsRad p ν) (cl : ∀ x s, cob (φ x) s = 0) (q) {w} (z : d w = 0) : res ν φ (h.act X q w) = Y.ρ q (res ν φ w) := by
  have co : (sys ν X).IsCo fun s x => prism (q * ν ·) (ν ∘ h.conj q) (φ (X.ρ q x)) s := by
    refine ⟨fun _ => rfl, fun s => ⟨by simp [(c.prism_lin _ _ s).1], by simp [(c.prism_lin _ _ s).2]⟩,
      fun s => by simp [(c.prism_lin _ _ s).map_zero], fun t s x _ _ => ?_⟩
    rw [prism_move (q * ν ·) (ν ∘ h.conj q) _ (ν (h.conj q t.toAdd) • ·),
      show X.ρ q ((sys ν X).ρ t x) = X.ρ (ν (h.conj q t.toAdd)) (X.ρ q x) by simp [h.ν_conj]]
    · simp only [c.eqv, l.triv]
    all_goals simp [h.ν_conj, ν.map_add_eq_mul, mul_assoc]
  have e (w) : res ν φ (h.act X q w) - Y.ρ q (res ν φ w) = (sys ν X).desc (fun s x => prism (q * ν ·) (ν ∘ h.conj q) (φ (X.ρ q x)) s) (d w) := by
    induction w using Sys.Ch.ind with
    | add x y a b => simp only [map_add, ← a, ← b]; abel
    | of s x m =>
      rw [co.desc_d valid m, cob_prism, prism_null fun t _ => cl _ t, h.act_of, c.res_of l, c.res_of l, ← c.eqv]
      simp [comp_def]
  rw [← sub_eq_zero, e, z, map_zero]

end IsCoch

theorem lc_bind {A C : Type} {a : V → A} {F : A → V → C} (h : IsLocallyConstant a) (k : ∀ x, IsLocallyConstant (F x)) : IsLocallyConstant fun v => F (a v) v :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun v => ((h.eventually_eq v).and ((k (a v)).eventually_eq v)).mono fun _ e => by rw [e.1, e.2]

variable (R V B) in
def lcs : Submodule R (List V → B) where
  carrier := {c | LC c}
  zero_mem' _ _ _ := .const 0
  add_mem' a b T _ l := (a T l).add (b T l)
  smul_mem' r _ a T _ l := (a T l).comp (r • ·)

variable [IsTopologicalGroup Q]

theorem lc_orbit (sm : IsSmoothRep X) (x) : IsLocallyConstant (X.ρ · x) := (IsLocallyConstant.iff_eventually_eq _).2 fun q => by
  simpa using ((continuous_mul_const q⁻¹).tendsto' q 1 (by simp)).eventually (sm (X.ρ q x))

theorem exists_eqv (k) (a : IsSmoothRep X) (b : IsSmoothRep Y) (u : X →ₗ[R] List Q → Y) (lc : ∀ x, LC (u x)) : ∃ ψ, IsCoch k X Y ψ ∧
    ∀ s : List Q, ∃ q, ∀ x, ψ x s = if s = [] ∨ s.length ≠ k then 0 else Y.ρ q (u (X.ρ q⁻¹ x) (s.map (q⁻¹ • ·))) := by
  refine ⟨fun x s => if s = [] ∨ s.length ≠ k then 0 else Y.ρ (s.headD 1) (u (X.ρ (s.headD 1)⁻¹ x) (s.map ((s.headD 1)⁻¹ • ·))),
    ⟨by intros; split_ifs <;> simp, by simp, by simp, fun _ _ l => if_pos (.inr l), ?_, ?_⟩, fun s => ⟨_, fun _ => rfl⟩⟩
  · rintro x T _ (_ | ⟨f, l⟩)
    · exact .const 0
    by_cases e : l.length + 1 = k
    · simpa [e, comp_def] using lc_bind (lc_bind ((lc_orbit a x).comp_continuous f.continuous.inv) fun x => lc x T ((f :: l).map (f⁻¹ * ·)))
        fun y => (lc_orbit b y).comp_continuous f.continuous
    · exact .of_constant _ (by simp [e])
  · rintro q x (_ | ⟨g, s⟩)
    · simp
    by_cases e : s.length + 1 = k <;> simp [e, comp_def, mul_assoc]

theorem IsCoch.lift [Module.Projective R X] {φ : X → List Q → Y} (c : IsCoch k X Y φ) (a : IsSmoothRep X) (b : IsSmoothRep Y') {g} (e : Eqv Y' Y g) (su : Surjective g) :
    ∃ ψ, IsCoch k X Y' ψ ∧ ∀ x s, g (ψ x s) = φ x s := by
  choose σ hσ using su
  obtain ⟨u, hu⟩ := Module.projective_lifting_property ((g.compLeft (List Q)).restrict (p := lcs R Q Y') (q := lcs R Q Y) fun _ m T _ l => (m T l).comp g)
    (c.lin.codRestrict (lcs R Q Y) c.lc) fun f => ⟨⟨σ ∘ f.1, fun T _ l => (f.2 T l).comp σ⟩, Subtype.ext (funext fun _ => hσ _)⟩
  have hu (x s) : g (((lcs R Q Y').subtype ∘ₗ u) x s) = φ x s := congr(($hu x).1 s)
  refine (exists_eqv k a b ((lcs R Q Y').subtype ∘ₗ u) fun x => (u x).2).imp fun ψ => .imp_right fun h x s => ?_
  obtain ⟨q, h⟩ := h s
  rw [h]
  split_ifs with n
  · rw [map_zero]; exact (n.elim (· ▸ c.nil x) (c.len x s)).symm
  · rw [e, hu, c.eqv]; simp

omit [IsTopologicalGroup Q] in
theorem IsCoch.of_injective {φ : X → List V → Y'} (c : IsCoch k X Y' φ) {j} (e : Eqv Y Y' j) (i : Injective j) (m : ∀ x s, ∃ y, j y = φ x s) :
    ∃ ψ, IsCoch k X Y ψ ∧ ∀ x s, j (ψ x s) = φ x s := by
  have h (x s) := invFun_eq (m x s)
  exact ⟨fun x s => invFun j (φ x s), ⟨fun _ _ _ => i (by rw [map_add, h, h, h, c.add]), fun _ _ _ => i (by rw [map_smul, h, h, c.smul]),
    fun _ => i (by rw [h, c.nil, map_zero]), fun x s l => i (by rw [h, c.len x s l, map_zero]), fun x T _ l => (c.lc x T l).comp (invFun j),
    fun _ _ _ => i (by rw [e, h, h, c.eqv])⟩, h⟩

theorem IsCoch.extend {φ : X → List Q → Y} (c : IsCoch k X Y φ) (a : IsSmoothRep X') (b : IsSmoothRep Y) {j} (e : Eqv X X' j) (r : X' →ₗ[R] X) (hr : ∀ x, r (j x) = x) :
    ∃ ψ, IsCoch k X' Y ψ ∧ ∀ x, ψ (j x) = φ x := by
  refine (exists_eqv k a b (c.lin ∘ₗ r) fun _ => c.lc _).imp fun ψ => .imp_right fun h x => funext fun s => ?_
  obtain ⟨q, h⟩ := h s
  rw [h]
  split_ifs with n
  · exact (n.elim (· ▸ c.nil x) (c.len x s)).symm
  · rw [← e, LinearMap.comp_apply, hr, c.lin_apply, c.eqv]; simp

theorem IsCoch.exists_cover {φ : X → List Q → Y} (c : IsCoch (k + 2) X Y φ) (h : IsRad p ν) (sm : IsSmoothRep X) (cl : ∀ x s, cob (φ x) s = 0) :
    ∃ X' f, IsSmoothRep X' ∧ Eqv X' X f ∧ Surjective f ∧ IsBd (k + 1) X' Y fun x => φ (f x) := by
  let F : X →ₗ[R] stdSub Y (k + 2) := c.lin.codRestrict _ fun x => ⟨c.len x, c.lc x, (sm x).mono fun g e s => by simpa [e] using c.eqv g x s⟩
  let S := LinearMap.eqLocus (F ∘ₗ .fst R X _) ((cobMap Y (k + 1)).toLinearMap ∘ₗ .snd R X _)
  have mem {z} : z ∈ S ↔ ∀ s, φ z.1 s = cob z.2.1 s := Subtype.ext_iff.trans funext_iff
  have st (q) : S ≤ S.comap (X.ρ.prod (stdRho Y (k + 1)) q) := fun z m => mem.2 fun s => by
    change φ (X.ρ q z.1) s = cob (fun t => Y.ρ q (z.2.1 (t.map (q⁻¹ * ·)))) s
    rw [← lin_cob, ← cob_map, ← mem.1 m, ← c.eqv]; simp
  refine ⟨.of (Representation.subrepresentation _ S st), .fst R X _ ∘ₗ S.subtype, fun z => ?_, fun _ _ => rfl, fun x => ?_, fun z => z.1.2.1,
    ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun z => IsStd.len z.1.2.2 _ (by simp), fun z => IsStd.len z.1.2.2, fun z => IsStd.lc z.1.2.2,
      fun q z s => (stdRho_apply Y _ q z.1.2 _).trans (by simp)⟩, fun z => mem.1 z.2⟩
  · filter_upwards [sm z.1.1, IsStd.sm z.1.2.2] with g a b
    exact Subtype.ext (Prod.ext a (Subtype.ext (funext fun s => (b (s.map (g⁻¹ * ·))).symm.trans (by simp))))
  · obtain ⟨U, o, cp⟩ := h.compact
    obtain ⟨s, t, e⟩ := contr_std Y (k + 1) o cp
    have := e (F x)
    rw [show ((dS (k + 1 + 1)).app Y).hom.toLinearMap (F x) = 0 from Subtype.ext (funext (cl x)), map_zero, add_zero] at this
    exact ⟨⟨(x, s (F x)), this.symm⟩, rfl⟩

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
