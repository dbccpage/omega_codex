import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.CupProduct
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.UniversalTrace
import Gln.ArtinConjecture.AllFields.Chains.Fibration
noncomputable section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Bd.Loc
open Ch ArtinAllFields.Cx Lc
open Kron (IsTest IsDist Site kuhn)
open ArtinSoluble.Z.K (map_cob cob_map)
variable {p g : ℕ} [Fact p.Prime] {R G Γ Γ' Λ X Y Q H : Type} [CommRing R] [Group G] [Group Γ] [Group Γ'] [MulAction G Λ] [TopologicalSpace Y]
  [TopologicalSpace X]

variable (R G Λ Y) in
structure GSpace where
  act : G → Y → Y
  one : ∀ y, act 1 y = y
  mul : ∀ γ δ y, act γ (act δ y) = act (γ * δ) y
  cont : ∀ γ, Continuous (act γ)
  χ : G →* R
  supp : List Λ → Set Y
  mono : ∀ {t s}, t ⊆ s → supp t ⊆ supp s
  eqv : ∀ γ s y, act γ y ∈ supp (List.map (γ • ·) s) → y ∈ supp s

namespace GSpace
variable (E : GSpace R G Λ Y) (f : Γ →* G)

def homeo (γ : G) : Y ≃ₜ Y := ⟨⟨E.act γ, E.act γ⁻¹, fun _ => by simp [E.mul, E.one], fun _ => by simp [E.mul, E.one]⟩, E.cont _, E.cont _⟩

@[simps] def sys : Sys R Γ (Γ × Λ) (Y → R) :=
  ⟨fun γ v => (γ * v.1, f γ • v.2), fun γ h y => E.χ (f γ) * h (E.act (f γ)⁻¹ y), fun _ => SchwartzSubmodule R Y, fun s => vanish R R (E.supp (s.map Prod.snd))⟩

theorem valid : (E.sys f).Valid where
  act_one := by simp
  act_mul := by simp [mul_assoc, mul_smul]
  free := by simp +contextual
  lin _ := ⟨fun _ _ => by ext; simp [mul_add], fun _ _ => by ext; simp [mul_left_comm]⟩
  ρ_one _ := by ext; simp [E.one]
  ρ_mul _ _ _ := by ext; simp [E.mul, mul_assoc]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ le _ h y m := h y (E.mono (List.map_subset _ le) m)
  sub_act γ _ _ h := (IsSch.precomp h (E.homeo (f γ)⁻¹).isClosedEmbedding).const_smul (E.χ (f γ))
  null_act γ s a h y m := mul_eq_zero_of_right _ (h _ (E.eqv (f γ) _ _ (by simpa [E.mul, E.one, comp_def] using m)))

instance [T2Space Y] [SecondCountableTopology Y] : Module.Projective R (E.sys f).Ch := (E.valid f).projective fun _ _ => projective_schwartz_quotient_vanish _

variable (X) in
structure AmbientSpace₂ where
  ι : Y → X
  emb : IsClosedEmbedding ι
  act : G → X → X
  homeo : ∀ γ, IsHomeomorph (act γ)
  comm : ∀ γ y, act γ (ι y) = ι (E.act γ y)

namespace AmbientSpace₂
variable {E} (A : E.AmbientSpace₂ X)

def site : Site (Γ × Λ) X R :=
  ⟨fun _ => True, .univ, fun s => A.ι '' E.supp (s.map Prod.snd), Set.range fun γ => (fun v => (γ * v.1, f γ • v.2), A.act (f γ), E.χ (f γ))⟩

theorem mor (i : Γ' →* Γ) : Kron.AffineCocycles.Mor (A.site (f.comp i)) (A.site f) (Prod.map i id) id where
  homeo := .id
  dom := subset_rfl
  allowed := id
  supp _ _ _ m := by simpa [site, comp_def] using m
  sym := by rintro _ ⟨γ, rfl⟩; exact ⟨_, ⟨i γ, rfl⟩, rfl, fun _ => rfl, by simp⟩

theorem mem_image (γ y U) : A.ι (E.act γ y) ∈ A.act γ '' U ↔ A.ι y ∈ U := by rw [← A.comm, (A.homeo γ).injective.mem_set_image]

def gen (s : List (Γ × Λ)) (U : Set X) : (E.sys f).Ch := Sys.of _ s (ind R (A.ι ⁻¹' U))

variable [T2Space Y] {f}

theorem mem {U : Set X} (t : IsTest .univ U) (s) : ind R (A.ι ⁻¹' U) ∈ (E.sys f).sub s := ind_mem (test_pre A.emb t)

theorem d_gen (l : (E.sys f).Ch →ₗ[R] R) (s) {U} (t : IsTest .univ U) : l (d (A.gen f s U)) = cob (fun s => l (A.gen f s U)) s :=
  (congrArg l ((E.valid f).d_of (A.mem t s))).trans (map_cob ..)

theorem cochain (l : (E.sys f).Ch →ₗ[R] R) : (A.site f).IsCochain fun s U => l (A.gen f s U) where
  nil := by ext; simp [gen]
  dist s _ U U' t t' j := by
    simp only [gen]
    rw [← map_add, ← ((E.sys f).isCo_of.lin s).add _ (A.mem t s) _ (A.mem t' s)]
    exact congrArg (fun a => l (Sys.of _ s a)) (Set.indicator_union_of_disjoint (j.preimage A.ι) (1 : Y → R))
  supp s U _ _ j := (congrArg l (Sys.of_null fun y m => if_neg fun k => Set.disjoint_left.1 j k ⟨y, m, rfl⟩)).trans l.map_zero
  sym := by
    rintro _ ⟨γ, rfl⟩ s U _ t
    simp only [gen]
    rw [← (E.valid f).of_act γ (A.mem t s), ← smul_eq_mul, ← map_smul, ← ((E.sys f).isCo_of.lin _).smul _ _ (A.mem (test_image (A.homeo _) t) _)]
    refine congrArg (fun a => l (Sys.of _ _ a)) (funext fun y => congrArg (_ * ·) (if_congr ?_ rfl rfl))
    simpa only [E.mul, mul_inv_cancel, E.one, Set.mem_preimage] using A.mem_image (f γ) (E.act (f γ)⁻¹ y) U

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]

theorem ext (l m : (E.sys f).Ch →ₗ[R] R) (h : ∀ s U, IsTest .univ U → l (A.gen f s U) = m (A.gen f s U)) : ∀ x, l x = m x := by
  refine LinearMap.congr_fun (Sys.hom_ext fun s _ a ha => ?_)
  have : SchwartzSubmodule R Y ≤ ((LinearMap.eqLocus l m).comap ((E.sys f).isCo_of.lin s).lm).map (Submodule.subtype _) := schwartz_le_of_ind_mem fun U t => by
    obtain ⟨V, v, rfl⟩ := exists_test_pre A.emb.isInducing t
    exact ⟨⟨_, A.mem v s⟩, h s V v, rfl⟩
  obtain ⟨a, k, rfl⟩ := this ha
  exact k

theorem exists_form {c} (h : (A.site f).IsCochain c) : ∃ l : (E.sys f).Ch →ₗ[R] R, ∀ s U, IsTest .univ U → l (A.gen f s U) = c s U := by
  have ex : ∀ a ∈ SchwartzSubmodule R Y, ∃ b : X → R, IsSch .univ b ∧ b ∘ A.ι = a := schwartz_le_of_ind_mem (N := (SchwartzSubmodule R X).map (LinearMap.funLeft R R A.ι)) fun U t => by
    obtain ⟨V, v, rfl⟩ := exists_test_pre A.emb.isInducing t
    exact ⟨_, ind_mem v, rfl⟩
  have d (s) : IsDist .univ (c s) := h.dist s trivial
  obtain ⟨η, hη⟩ : ∃ η : _ → (Y → R) → R, ∀ s, ∀ a ∈ SchwartzSubmodule R Y, ∀ b : X → R, IsSch .univ b → (∀ y ∈ E.supp (List.map Prod.snd s), a y = b (A.ι y)) →
      η s a = integ (c s) b := by
    choose! x sch e using ex
    refine ⟨fun s a => integ (c s) (x a), fun s a m b hb k => integ_eq_on (d s) (h.supp s · trivial) (sch a m) hb ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (congrFun (e a m) y).trans (k y hy)
  have co : (E.sys f).IsCo fun s a => if s = [] then 0 else η s a := by
    refine .of_comb (E.valid f) (by simp) fun s ne γ r a b x k => ?_
    have mx := k.mem (E.valid f)
    obtain ⟨ma, mb, z, -, hz, rfl⟩ := k
    obtain ⟨a, sa, rfl⟩ := ex a ma
    obtain ⟨b, sb, rfl⟩ := ex b mb
    let e := (A.homeo (f γ)).homeomorph
    have sx := (sa.const_smul r).add sb
    rw [if_neg (by simpa), if_neg ne, if_neg ne, hη s _ ma a sa fun _ _ => rfl, hη s _ mb b sb fun _ _ => rfl,
      hη _ _ mx _ ((sx.precomp e.symm.isClosedEmbedding).const_smul (E.χ (f γ))), ← integ_smul (d s) sa, ← integ_add (d s) (sa.const_smul r) sb]
    · exact integ_move e.surjective (dist_image e.isHomeomorph (d _)) _ (h.sym _ ⟨γ, rfl⟩ s · trivial) sx (by simp)
    · intro y m
      have z : E.χ (f γ) * z (E.act (f γ)⁻¹ y) = 0 := (E.valid f).null_act γ s z hz y m
      have : e.symm (A.ι y) = A.ι (E.act (f γ)⁻¹ y) := e.symm_apply_eq.2 (.trans (by simp [E.mul, E.one]) (A.comm _ _).symm)
      simp [this, mul_add, z]
  refine ⟨_, fun s U t => (co.desc_of (A.mem t s)).trans ?_⟩
  split
  · simp [*, h.nil]
  · exact (hη s _ (A.mem (f := f) t s) _ (IsSch.ite t 1) fun _ _ => rfl).trans ((integ_ite (d s).empty U 1).trans (mul_one _))

theorem exists_closed {c} (h : (A.site f).IsCochain c) (cl : Kron.AffineCocycles.Closed (A.site f) c) :
    ∃ l : (E.sys f).Ch →ₗ[R] R, (∀ x, l (d x) = 0) ∧ ∀ s U, IsTest .univ U → l (A.gen f s U) = c s U := by
  obtain ⟨l, hl⟩ := A.exists_form h
  exact ⟨l, A.ext (l ∘ₗ Sys.D _) 0 fun s U t => (A.d_gen l s t).trans (by simp only [hl _ U t]; exact cl s U trivial t), hl⟩

end AmbientSpace₂
end GSpace

variable [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [Group H] [DistribMulAction H Q] [ContinuousConstSMul H Q]

variable (R G Λ Y Q H) in
structure AffineBundleData extends GSpace R G Λ Y where
  lin : G →* H
  χ' : H →* R
  σ : G → Y → Q
  σ_cont : ∀ γ, Continuous (σ γ)
  σ_mul : ∀ γ δ y, σ (γ * δ) y = σ γ (act δ y) + lin γ • σ δ y

namespace AffineBundleData
variable (B : AffineBundleData R G Λ Y Q H)

def total : GSpace R G Λ (Y × Q) where
  act γ z := (B.act γ z.1, B.σ γ z.1 + B.lin γ • z.2)
  one z := by simp [B.one, show B.σ 1 z.1 = 0 by simpa [B.one] using B.σ_mul 1 1 z.1]
  mul _ _ _ := by simp [B.mul, B.σ_mul, mul_smul, add_assoc]
  cont γ := by have := B.cont γ; have := B.σ_cont γ; fun_prop
  χ := B.χ * B.χ'.comp B.lin
  supp s := {z | z.1 ∈ B.supp s}
  mono le _ m := B.mono le m
  eqv γ s z := B.eqv γ s z.1

def fr (y : Y) (γ : G) : Q × H := (B.σ γ (B.act γ⁻¹ y), B.lin γ)

variable (p) in
structure Kills (φ : G →* G) (Γ : Subgroup G) : Prop where
  act : ∀ γ, B.act (φ γ) = B.act γ
  smul : ∀ γ (l : Λ), φ γ • l = γ • l
  χ : ∀ γ, B.χ (φ γ) = B.χ γ
  lin : ∀ γ, B.lin (φ γ) = B.lin γ
  comm : ∀ γ δ, φ γ = 1 → φ δ = 1 → γ * δ = δ * γ
  free : ∀ γ, φ γ = 1 → γ ^ p = 1 → γ = 1
  div : ∀ γ ∈ Γ, φ γ = 1 → ∃ δ ∈ Γ, φ δ = 1 ∧ δ ^ p = γ
  dense : ∀ y, Dense {q | ∃ γ ∈ Γ, φ γ = 1 ∧ B.σ γ y = q}

variable [TopologicalSpace H] {tr : List (Q × H) → Set Q → R} {φ : G →* G} {Γ Γ' L : Subgroup G} {e : Q →+ Fin g → ℚ_[p]}

variable (tr) in
def cap (s : List (Γ × Λ)) (a : Y × Q → R) (y : Y) : R := integ (tr (s.map fun v => B.fr y v.1)) fun q => a (y, q)

theorem homeo_aff (x : Q) (h : H) : IsHomeomorph (x + h • ·) := ((Homeomorph.smul h).trans (.addLeft x)).isHomeomorph

variable {B} (h : IsTr g B.χ' tr)
include h

theorem fr_eqv {I : Type} (v : I → G) (s : List I) (γ y) {U} (t : IsTest .univ U) :
    B.χ' (B.lin γ) * tr (s.map fun i => B.fr (B.act γ y) (γ * v i)) ((B.σ γ y + B.lin γ • ·) '' U) = tr (s.map fun i => B.fr y (v i)) U := by
  rw [← h.eqv (B.σ γ y) (B.lin γ) _ U t]
  simp [comp_def, fr, B.σ_mul, B.mul, B.one]

theorem fr_smooth {I : Type} (v : I → G) (s : List I) {U} (t : IsTest .univ U) : IsLocallyConstant fun y => tr (s.map fun i => B.fr y (v i)) U :=
  h.smooth s (fun i y => B.fr y (v i)) (fun _ => ((B.σ_cont _).comp (B.cont _)).prodMk continuous_const) t

variable [T2Space Y] [T2Space Q]

theorem along_eqv (A : B.total.AmbientSpace₂ X) {I : Type} (v : I → G) (s : List I) (γ y) {U} (t : IsTest .univ U) :
    B.total.χ γ * tr (s.map fun i => B.fr (B.act γ y) (γ * v i)) {q | A.ι (B.act γ y, q) ∈ A.act γ '' U} =
      B.χ γ * tr (s.map fun i => B.fr y (v i)) {q | A.ι (y, q) ∈ U} := by
  rw [← fr_eqv h v s γ y (U := {q | A.ι (y, q) ∈ U}) (test_slice (test_pre A.emb t) y), ← mul_assoc]
  have k := homeo_aff (B.σ γ y) (B.lin γ)
  congr 2
  exact Set.ext (k.surjective.forall.2 fun q => (A.mem_image γ (y, q) U).trans (k.injective.mem_set_image (s := {q | A.ι (y, q) ∈ U})).symm)

theorem isCocycle (k : B.Kills p φ Γ) (q : Γ →* L) (hq : ∀ γ, (q γ).1 = φ γ) :
    (B.total.sys Γ.subtype).IsCocycle (B.sys L.subtype) q (Prod.map q id) g (B.cap tr) where
  act γ v := by simp [hq, k.smul]
  lin _ _ := ⟨fun _ a _ b => funext fun y => integ_add (h.dist _) (isSchwartz_slice_of_t2 a y) (isSchwartz_slice_of_t2 b y),
    fun r _ a => funext fun y => integ_smul (h.dist _) (isSchwartz_slice_of_t2 a y) r⟩
  eqv γ s _ a m := funext <| (B.homeo γ).surjective.forall.2 fun y => by
    show B.cap tr _ _ (B.act γ y) = B.χ (q γ) • B.cap tr s a (B.act (q γ).1⁻¹ (B.act γ y))
    rw [hq, k.χ, ← map_inv, k.act, B.mul, inv_mul_cancel, B.one, cap, cap, ← integ_smul (h.dist _) (isSchwartz_slice_of_t2 m y), List.map_map]
    have o := homeo_aff (B.σ γ y) (B.lin γ)
    refine integ_move o.surjective (dist_image o (h.dist _)) _ (fun U t => fr_eqv h (fun v : Γ × Λ => v.1.1) s γ y t)
      ((isSchwartz_slice_of_t2 m y).const_smul _) fun x => ?_
    show B.χ γ * B.χ' (B.lin γ) * a (B.total.act γ.1⁻¹ (B.total.act γ (y, x))) = _
    rw [B.total.mul, inv_mul_cancel, B.total.one, smul_eq_mul, smul_eq_mul]; ring
  sub _ s _ _ _ m := isSchwartz_fibreIntegral (fun _ => (h.dist _).empty) (fun _ => fr_smooth h (fun v : Γ × Λ => v.1.1) s) m
  null s _ _ _ a _ z y m := (congrArg _ (funext fun x => z (y, x) (by simpa [total, comp_def] using m))).trans (integ_zero (h.dist _).empty)
  closed _ s _ _ a m y _ := by
    show cob (B.cap tr · a) s y = 0
    simp only [ArtinSoluble.Z.K.cob_apply, cap]
    rw [← integ_cob (fun _ _ => h.dist _) (isSchwartz_slice_of_t2 m y)]
    exact integ_eq_zero (isSchwartz_slice_of_t2 m y) fun U t _ => (cob_map _ (tr · U) s).symm.trans (h.closed _ U t)

variable [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] [NeZero g] (ad : IsAdic p e) (nil : IsNilpotent (p : R)) (per : Period g tr 1) (k : B.Kills p φ Γ)
include ad nil per k

theorem qis (q : Γ →* L) (hq : ∀ γ, (q γ).1 = φ γ) (su : Surjective q) :
    IsQuasiIsomorphism ((B.total.sys Γ.subtype).cap (B.sys L.subtype) (Prod.map q id) g (B.cap tr)) := by
  have snd (s : List (Γ × Λ)) : (s.map (Prod.map q id)).map Prod.snd = s.map Prod.snd := by simp
  have v := B.total.valid Γ.subtype
  refine (isCocycle h k q hq).qis v (B.valid _) su (su.prodMap surjective_id)
    (fun s t e => ⟨rfl, by rw [GSpace.sys_null, ← snd, e, snd]; rfl⟩) fun s ne => ?_
  have ker (γ : Γ) : γ ∈ q.ker ↔ φ γ = 1 := by rw [← hq]; exact Subtype.ext_iff
  have one (γ : q.ker) := (ker _).1 γ.2
  have act (γ : q.ker) (y) : B.act γ y = y := by rw [← k.act, one, B.one]
  have lin (γ : q.ker) : B.lin γ = 1 := by rw [← k.lin, one, map_one]
  have comm (γ δ : q.ker) : γ * δ = δ * γ := Subtype.ext (Subtype.ext (k.comm _ _ (one γ) (one δ)))
  have : IsMulCommutative q.ker := ⟨⟨comm⟩⟩
  let τ (y) : q.ker →* Multiplicative Q := .mk' (fun γ => .ofAdd (B.σ γ y)) fun γ δ => by simp [B.σ_mul, act, lin]
  have de (y) : IsDense p fun γ : q.ker => B.σ γ y := by
    refine ⟨⟨fun γ δ (e : γ ^ p = δ ^ p) => mul_inv_eq_one.1 (Subtype.ext (Subtype.ext (k.free _ (one _) ?_))), fun γ => ?_⟩, (τ y).map_mul,
      Dense.mono (by rintro _ ⟨γ, m, o, e⟩; exact ⟨⟨⟨γ, m⟩, (ker _).2 o⟩, e⟩) (k.dense y)⟩
    · exact congrArg (·.1.1) (show (γ * δ⁻¹) ^ p = 1 by rw [Commute.mul_pow (comm _ _), e]; simp)
    · obtain ⟨δ, m, o, e⟩ := k.div _ γ.1.2 (one γ)
      exact ⟨⟨⟨δ, m⟩, (ker _).2 o⟩, Subtype.ext (Subtype.ext e)⟩
  have ρ (γ : q.ker) (a z) : (B.total.sys Γ.subtype).ρ γ a z = a (z.1, z.2 - B.σ γ z.1) := by
    show B.χ γ * B.χ' (B.lin γ) * a (B.act (γ⁻¹).1.1 z.1, (τ z.1 γ⁻¹).toAdd + B.lin (γ⁻¹).1.1 • z.2) = _
    rw [act, lin, lin, ← k.χ, one, map_inv]
    simp [τ, neg_add_eq_sub]
  have sys : IsAffSys p (((B.total.sys Γ.subtype).res q.ker.subtype).const (SchwartzSubmodule R _) ((B.total.sys Γ.subtype).null s)) (SchwartzSubmodule R Y)
      (B.supp ((s.map (Prod.map q id)).map Prod.snd)) id fun γ y => B.σ γ y :=
    { nil := nil
      valid := have w := v.res q.ker.subtype q.ker.subtype_injective
        ⟨w.act_one, w.act_mul, w.free, w.lin, w.ρ_one, w.ρ_mul, fun _ _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, w.sub_act,
          fun γ _ a z y m => (ρ γ a y).trans (z (y.1, _) m)⟩
      ρ := ρ
      sub _ := tests_schwartzSubmodule.symm
      null _ := by rw [snd]; rfl
      basis := loc_compact_Haus_tot_disc_of_zero_dim
      cut a m U c := IsSch.of_le m (LocallyConstant.indicator ⟨a, IsSch.smooth m⟩ c).2 (by simp +contextual)
      compact a m := ⟨_, IsSch.compact m, subset_tsupport a⟩
      cont _ := B.σ_cont _
      dense := de }
  have T := sys.isTrace ad (fun y t => tr (t.map fun v => B.fr y v.1)) (fun y => ⟨⟨h.deg _ (by simp), fun _ _ => h.dist _,
    fun _ U _ _ j => Set.disjoint_univ.1 j ▸ (h.dist _).empty, ?_⟩, fun _ l => h.deg _ (by simpa),
    fun t U _ u => (cob_map _ (tr · U) t).symm.trans (h.closed _ U u)⟩) (fun t _ => fr_smooth h (fun v : Γ × Λ => v.1.1) t) fun y => ?_
  · have z (t : List (Γ × Λ)) (a) (N : Submodule R (Y → R)) : (if t.length = g + 1 then N.mkQ (B.cap tr t a) else 0) = N.mkQ (B.cap tr t a) :=
      ite_eq_left_iff.2 fun l => by
        rw [show B.cap tr t a = 0 from funext fun y => by rw [cap, h.deg _ (by simpa), zero_integ]; rfl, map_zero]
    simp only [z]
    exact T
  · rintro _ ⟨γ, rfl⟩ t U _ u
    have := fr_eqv h (fun v : Γ × Λ => v.1.1) t γ y u
    simp only [act, lin, map_one, one_smul] at this
    rw [List.map_map]; exact this
  · obtain ⟨t, V, lat, mem, o⟩ := h.period ad nil per (de y).dense 1
    refine ⟨(1, (s.head ne).2), t, V, lat, fun i => vadd_coe_set (mem i), ?_⟩
    have fr (γ : q.ker) : B.fr y γ = ((τ y γ).toAdd, 1) := Prod.ext (congrArg (B.σ γ) (act γ⁻¹ y)) (lin γ)
    convert isUnit_one (M := R)
    rw [Int.cast_one, one_mul] at o
    rw [← o, torus, Kron.kuhn_map _ _ (tr · V)]
    refine congrArg _ (funext fun T => ((congrArg (B.fr y) (mul_one _)).trans (fr _)).trans ?_)
    rw [map_list_prod, List.map_map, Finset.prod_map_toList]; rfl

variable [SecondCountableTopology Y] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] (A : B.total.AmbientSpace₂ X)
  {c : List (G × Λ) → Set X → R} (co : (A.site (.id G)).IsCochain c) (cl : Kron.AffineCocycles.Closed (A.site (.id G)) c)
include co cl

theorem exact_of_exact (k' : B.Kills p φ Γ') (le : Γ' ≤ Γ) (su : ∀ γ ∈ Γ, ∃ δ ∈ Γ', φ δ = φ γ)
    (ex : (A.site Γ'.subtype).IsExact fun s => c (s.map (Prod.map Subtype.val id))) :
    (A.site Γ.subtype).IsExact fun s => c (s.map (Prod.map Subtype.val id)) := by
  have := ad.countable
  have v (Γ : Subgroup G) := B.total.valid Γ.subtype
  have w := B.valid (Γ.map φ).subtype
  let i := Subgroup.inclusion le
  let q := φ.subgroupMap Γ
  have m : (B.total.sys Γ'.subtype).IsMap (B.total.sys Γ.subtype) i (Prod.map i id) id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun s _ a _ z => by simpa [comp_def] using z⟩
  have c₁ := isCocycle h k q fun _ => rfl
  have c₂ := isCocycle h k' (q.comp i) fun _ => rfl
  have qi : IsQuasiIsomorphism ((B.total.sys Γ'.subtype).map (B.total.sys Γ.subtype) (Prod.map i id) id) := by
    refine IsQuasiIsomorphism.of_comp_left ?_ (qis h ad nil per k q (fun _ => rfl) (φ.subgroupMap_surjective Γ)) (c₁.isHom (v _) w) (m.isHom (v _) (v _))
    convert qis h ad nil per k' (q.comp i) (fun _ => rfl) (by
      rintro ⟨_, γ, hγ, rfl⟩
      obtain ⟨δ, m, e⟩ := su γ hγ
      exact ⟨⟨δ, m⟩, Subtype.ext e⟩) using 2
    refine Sys.hom_ext fun s _ a ha => ?_
    rw [LinearMap.comp_apply, m.map_of ha, c₁.cap_of (v _) w (a := id a) ha, c₂.cap_of (v _) w ha]
    unfold cap
    simp only [List.length_map, ← List.map_take, ← List.map_drop, List.map_map]; rfl
  obtain ⟨r, hr, -, H, -, hH⟩ := (qi.isEquiv (v _).isDifferentialGraded₂ (v _).isDifferentialGraded₂ (m.isHom (v _) (v _))).inv
  obtain ⟨l, ld, hl⟩ := A.exists_closed (f := Γ.subtype) ((A.mor _ Γ.subtype).cochain co) ((A.mor _ Γ.subtype).closed cl)
  obtain ⟨b, hb, eb⟩ := ex
  obtain ⟨n, hn⟩ := A.exists_form hb
  have key := A.ext (l ∘ₗ (B.total.sys Γ'.subtype).map _ (Prod.map i id) id) (n ∘ₗ Sys.D _) fun s U t => by
    refine ((congrArg l (m.map_of (A.mem t s))).trans (hl _ U t)).trans (.trans ?_ (A.d_gen n s t).symm)
    simp only [hn _ U t, Kron.AffineCocycles.pull, List.map_map]
    exact eb s U trivial t
  refine ⟨_, A.cochain (n ∘ₗ r - l ∘ₗ H), fun s U _ t => (hl s U t).symm.trans (.trans ?_ (A.d_gen _ s t))⟩
  generalize A.gen Γ.subtype s U = x
  have := congrArg l (hH x)
  have key := key (r x)
  simp only [map_sub, map_add, ld, comp_apply, LinearMap.comp_apply, Sys.D_apply, hr.comm, LinearMap.sub_apply, id_eq] at this key ⊢
  linear_combination key - this

theorem rigid [Unique Y] [Nonempty Λ] : ∃ r b, (A.site Γ.subtype).IsCochain b ∧ ∀ (s : List (Γ × Λ)) U, s.length = g + 1 → IsTest .univ U →
    c (s.map (Prod.map Subtype.val id)) U = r * tr (s.map fun v => B.fr default v.1) {q | A.ι (default, q) ∈ U} + cob (b · U) s := by
  have := ad.countable
  have v := B.total.valid Γ.subtype
  have w := B.valid (Γ.map φ).subtype
  have c₁ := isCocycle h k (φ.subgroupMap Γ) fun _ => rfl
  obtain ⟨r, hr, ⟨H, -, hH⟩, -⟩ := ((qis h ad nil per k _ (fun _ => rfl) (φ.subgroupMap_surjective Γ)).isEquiv v.isDifferentialGraded₂ w.isDifferentialGraded₂ (c₁.isHom v w)).inv
  obtain ⟨l, ld, hl⟩ := A.exists_closed (f := Γ.subtype) ((A.mor _ Γ.subtype).cochain co) ((A.mor _ Γ.subtype).closed cl)
  have m (s) : 1 ∈ (B.sys (Γ.map φ).subtype).sub s := ⟨.const 1, .of_compactSpace _, Set.subset_univ _⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ∀ x (a : Y → R), l (r (Sys.of _ [x] a)) = ρ * a default := by
    obtain ⟨o⟩ : Nonempty (Γ.map φ × Λ) := inferInstance
    refine ⟨l (r (Sys.of _ [o] 1)), fun x a => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ t : R, a = t • 1 := ⟨a default, funext (Unique.forall_iff.2 (by simp))⟩
    have := ld (r (Sys.of _ [o, x] 1))
    simp only [hr.comm, w.d_of (m _), ArtinSoluble.Z.K.cob_cons, ArtinSoluble.Z.K.cob_nil, sub_zero, map_sub, sub_eq_zero] at this
    simp [((Sys.isCo_of _).lin [x]).smul a _ (m _), this, mul_comm]
  refine ⟨ρ, _, A.cochain (-(l ∘ₗ H)), fun s U n t => (hl s U t).symm.trans ?_⟩
  have key : l (r (Sys.cap _ _ (Prod.map (φ.subgroupMap Γ) id) g (B.cap tr) (A.gen Γ.subtype s U))) =
      ρ * tr (s.map fun v => B.fr default v.1) {q | A.ι (default, q) ∈ U} := by
    rw [GSpace.AmbientSpace₂.gen, c₁.cap_of v w (A.mem t s), n, Nat.sub_self, Nat.add_sub_cancel_left]
    obtain ⟨x, s, rfl⟩ := List.exists_of_length_succ s n
    exact (hρ _ _).trans (congrArg _ ((integ_ite (h.dist _).empty {q | A.ι (default, q) ∈ U} (1 : R)).trans (mul_one _)))
  rw [← A.d_gen _ s t, ← key]
  have := congrArg l (hH (A.gen Γ.subtype s U))
  simp only [map_sub, map_add, ld, comp_apply, LinearMap.comp_apply, LinearMap.neg_apply, id_eq] at this ⊢
  linear_combination -this

end AffineBundleData
end ArtinAllFields.Bd.Loc
