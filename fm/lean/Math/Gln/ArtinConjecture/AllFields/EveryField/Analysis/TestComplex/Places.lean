import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.IwahoriHecke.Action
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Completions
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.EF.An.Places
open CategoryTheory _root_.ArtinAllFields.Cx _root_.ArtinAllFields.Cx.Lc Sh Function Filter Topology
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K R : Type} [Field K] [NumberField K] (V : Places p K) [CommRing R] {M M' : ∀ u, LocalMonoidModule N R (V.𝒦 u)}

theorem π_eq (u x y) : V.π u x = V.π u y ↔ ev (V.pl u) x = ev (V.pl u) y := by simpa only [map_sub, sub_eq_zero] using V.ker u (x - y)

theorem loc_eq (u) (a b : GA K N) : V.loc u a = V.loc u b ↔ evG (V.pl u) a = evG (V.pl u) b := by
  simp only [Units.ext_iff, ← Matrix.ext_iff]; exact forall₂_congr fun _ _ => V.π_eq ..

theorem loc_part (u) (T : Set (Pl K)) (a : GA K N) : V.loc u (part T a) = if V.pl u ∈ T then V.loc u a else 1 := by
  split_ifs with h
  · rw [loc_eq]; simp [h]
  · rw [← map_one (V.loc u), loc_eq]; simp [h]

theorem exists_single (v : Pl K) : ∃ f : v.adicCompletion K →+ Af K, Continuous f ∧ ∀ x, ev v (f x) = x := by
  let g (x : v.adicCompletion K) : RestrictedProduct (fun w : Pl K => w.adicCompletion K) (fun w => w.adicCompletionIntegers K) (𝓟 {v}ᶜ) :=
    ⟨Pi.single v x, fun w (n : w ≠ v) => by simp [n]⟩
  have le : cofinite ≤ 𝓟 ({v}ᶜ : Set (Pl K)) := by simp
  exact ⟨.mk' (RestrictedProduct.inclusion _ _ le ∘ g) fun a b => Subtype.ext (Pi.single_add (f := fun w : Pl K => w.adicCompletion K) v a b),
    (RestrictedProduct.continuous_inclusion le).comp (RestrictedProduct.continuous_rng_of_principal.2 (continuous_single (A := fun w : Pl K => w.adicCompletion K) v)),
    Pi.single_eq_same (M := fun w : Pl K => w.adicCompletion K) v⟩

theorem exists_sec (u) : ∃ s : V.𝒦 u → Af K, Continuous s ∧ ∀ x, V.π u (s x) = x := by
  obtain ⟨f, c, e⟩ := exists_single (V.pl u)
  let g := (V.π u).toAddMonoidHom.comp f
  have b : Bijective g := ⟨fun a b h => by simpa only [e] using (V.π_eq u (f a) (f b)).1 h, (V.onto u).forall.2 fun x => ⟨_, (V.π_eq ..).2 (e _)⟩⟩
  have := FiniteDimensional.complete ℚ_[p] (V.𝒦 u)
  have h : IsHomeomorph g := ⟨(V.cont u).comp c, g.isOpenMap_of_sigmaCompact b.2 ((V.cont u).comp c), b⟩
  exact ⟨_, c.comp h.homeomorph.symm.continuous, h.homeomorph.apply_symm_apply⟩

theorem exists_inc (u) : ∃ s : GL (Fin N) (V.𝒦 u) → GA K N, Continuous s ∧ ∀ x, V.loc u (s x) = x := by
  obtain ⟨s, c, e⟩ := V.exists_sec u
  let a (x : Matrix (Fin N) (Fin N) (V.𝒦 u)) : ArtinAllFields.Cx.Mat K N N := 1 + idem {V.pl u} • (x.map s - 1)
  have o : V.π u (idem {V.pl u}) = 1 := by rw [← map_one (V.π u), π_eq]; simp [ev_idem]
  have h (x) : (a x).map (V.π u) = x := Matrix.ext fun _ _ => by simp [a, o, e]
  have k (x w) (n : w ≠ V.pl u) : (a x).map (ev w) = 1 := .trans (Matrix.ext fun _ _ => by simp [a, ev_idem, n, -Matrix.map_one, -map_one]) (map_one (ev w).mapMatrix)
  have m (x y) (z : x * y = 1) : a x * a y = 1 := mat_ext fun w => by
    obtain rfl | n := eq_or_ne w (V.pl u)
    · have : (a x * a y).map (V.π u) = (1 : ArtinAllFields.Cx.Mat K N N).map (V.π u) := by simp [h, z]
      exact Matrix.ext fun i j => (V.π_eq ..).1 (congrFun₂ this i j)
    · simp [k _ w n]
  have ca : Continuous a := continuous_const.add (((continuous_id.matrix_map c).sub continuous_const).const_smul (idem {V.pl u}))
  exact ⟨fun x => ⟨_, _, m _ _ x.mul_inv, m _ _ x.inv_mul⟩, Units.continuous_iff.2 ⟨ca.comp Units.continuous_val, ca.comp Units.continuous_coe_inv⟩, fun x => Units.ext (h _)⟩

theorem inc_spec (u) (g : GL (Fin N) (V.𝒦 u)) : part {V.pl u} (V.inc u g) = V.inc u g ∧ V.loc u (V.inc u g) = g := by
  obtain ⟨s, -, e⟩ := V.exists_inc (N := N) u
  exact Classical.epsilon_spec (p := fun a : GA K N => part {V.pl u} a = a ∧ V.loc u a = g) ⟨part {V.pl u} (s g), by simp [part_part], by simp [loc_part, e]⟩

@[simp] theorem loc_inc (u) (g : GL (Fin N) (V.𝒦 u)) : V.loc u (V.inc u g) = g := (V.inc_spec u g).2
theorem loc_inc_ne {u v} (n : v ≠ u) (g : GL (Fin N) (V.𝒦 u)) : V.loc v (V.inc u g) = 1 := by rw [← (V.inc_spec u g).1, loc_part, if_neg (by simpa)]
theorem loc_onto (u) : Surjective (V.loc (N := N) u) := fun g => ⟨_, V.loc_inc u g⟩

theorem inc_loc (u) (g : GA K N) : V.inc u (V.loc u g) = part {V.pl u} g := (V.inc_spec u _).1.symm.trans <| ga_ext fun w => by
  obtain rfl | n := eq_or_ne w (V.pl u)
  · simpa using (V.loc_eq ..).1 (V.loc_inc u (V.loc u g))
  · simp [n]

theorem inc_mul (u) : ∀ a b : GL (Fin N) (V.𝒦 u), V.inc u (a * b) = V.inc u a * V.inc u b :=
  (V.loc_onto u).forall₂.2 fun a b => by rw [← map_mul, inc_loc, inc_loc, inc_loc, map_mul]

theorem inc_comm {u} {b : GA K N} (h : V.loc u b = 1) (x) : V.inc u x * b = b * V.inc u x := ga_ext fun w => by
  rw [← map_one (V.loc u), loc_eq] at h
  rw [← (V.inc_spec u x).1]
  obtain rfl | n := eq_or_ne w (V.pl u) <;> simp [*]

theorem continuous_inc (u) : Continuous (V.inc (N := N) u) := by
  obtain ⟨s, c, e⟩ := V.exists_inc (N := N) u
  exact ((continuous_part {V.pl u}).comp c).congr fun x => by rw [Function.comp_apply, ← inc_loc, e]

theorem continuous_loc (u) : Continuous (V.loc (N := N) u) := Continuous.units_map _ (continuous_id.matrix_map (V.cont u))

theorem part_mem_J {b : GA K N} : part V.set b ∈ V.J N ↔ ∀ u, V.loc u b ∈ iwahoriSubgroup₈ _ N :=
  (and_iff_right (show part V.set (part V.set b) = part V.set b by simp [part_part])).trans (Subgroup.mem_iInf.trans (by simp [loc_part]))
theorem part_J (g : V.J N) : part V.set g.1 = g.1 := g.2.1
theorem loc_J (g : V.J N) : ∀ u, V.loc u g.1 ∈ iwahoriSubgroup₈ _ N := V.part_mem_J.1 ((V.part_J g).symm ▸ g.2)

theorem isCompactOpenSubgroupAt_J : IsCompactOpenSubgroupAt V.set (V.J N) := by
  have e : part V.set ⁻¹' (V.J N : Set (GA K N)) = ⋂ u, V.loc u ⁻¹' iwahoriSubgroup₈ (V.𝒦 u) N := by ext; simp [part_mem_J]
  refine ⟨?_, e ▸ isOpen_iInter_of_finite fun u => isOpen_iwahori₇.preimage (V.continuous_loc u), fun _ h => h.1⟩
  have (s : Finset V.ι) : ∃ C : Set (GA K N), IsCompact C ∧ ∀ g : V.J N, part (V.pl '' s) g.1 ∈ C := by
    induction s using Finset.induction with
    | empty => exact ⟨{1}, isCompact_singleton, by simp⟩
    | insert u s n ih =>
      obtain ⟨C, c, m⟩ := ih
      refine ⟨_, (isCompact_iwahori₅.image (V.continuous_inc u)).mul c, fun g => ⟨_, ⟨_, V.loc_J g u, V.inc_loc ..⟩, _, m g, ga_ext fun w => ?_⟩⟩
      obtain rfl | k := eq_or_ne w (V.pl u)
      · simp [n]
      · simp [k, k.symm]
  obtain ⟨C, c, m⟩ := this .univ
  refine c.of_isClosed_subset ?_ fun g h => by simpa [V.part_J ⟨g, h⟩] using m ⟨g, h⟩
  rw [J, Subgroup.coe_inf, Subgroup.coe_iInf]
  exact (isClosed_eq (continuous_part _) continuous_id).inter (isClosed_iInter fun u => isCompact_iwahori₅.isClosed.preimage (V.continuous_loc u))

variable (M) in
structure Good : Prop where
  act : ∀ u, IsAct (mon _ N) fun g => (M u).A g
  smooth : ∀ u, ∃ h, ∀ g ∈ lev _ N h, (M u).A g = 1

variable (M) in
def rt (b : GA K N) : Module.End R (GA K N → ⨂[R] u, (M u).M) :=
  .pi fun a => (PiTensorProduct.map fun u => (M u).A (V.loc u b)) ∘ₗ .proj (a * b⁻¹)

theorem rightTranslate_apply₇ (b φ a) : V.rt M b φ a = PiTensorProduct.map (fun u => (M u).A (V.loc u b)) (φ (a * b⁻¹)) := rfl

theorem rightTranslate_mul₁₂ {b c : GA K N} (h : ∀ u, (M u).A (V.loc u b * V.loc u c) = (M u).A (V.loc u c) * (M u).A (V.loc u b)) (φ) :
    V.rt M (b * c) φ = V.rt M c (V.rt M b φ) := funext fun a => by
  simp only [rightTranslate_apply₇, map_mul, h, PiTensorProduct.map_mul, mul_inv_rev, mul_assoc, Module.End.mul_apply]

namespace Good
variable {V} (h : V.Good M) {u u' : V.ι} {Δ : Submonoid (GL (Fin N) (V.𝒦 u))} {a b : IwahoriModuleEnd (V.𝒦 u) N}
include h

theorem A_one (u) : (M u).A 1 = 1 := LinearMap.ext (h.act u).one

theorem rep_apply (g) : (V.rep M).ρ g = PiTensorProduct.map fun u => (M u).A (V.loc u g.1⁻¹) := by
  refine Classical.epsilon_spec (p := fun ρ : Representation R _ _ => ∀ g : V.J N, ρ g = PiTensorProduct.map fun u => (M u).A (V.loc u g.1⁻¹))
    ⟨⟨⟨fun g => PiTensorProduct.map fun u => (M u).A (V.loc u g.1⁻¹), by simp [h.A_one]⟩, fun a b => ?_⟩, fun _ => rfl⟩ g
  simp only [← PiTensorProduct.map_mul, Subgroup.coe_mul, mul_inv_rev, map_mul]
  exact congrArg _ (funext fun u => LinearMap.ext ((h.act u).mul _ (iwahori_le_monoid (V.loc_J b⁻¹ u)) _ (iwahori_le_monoid (V.loc_J a⁻¹ u))))

theorem near_one : ∀ᶠ g in 𝓝 1, (V.rep M).ρ g = 1 := by
  have k (u) : ∀ᶠ g : V.J N in 𝓝 1, (M u).A (V.loc u g.1⁻¹) = 1 :=
    (((V.continuous_loc u).comp continuous_subtype_val.inv).tendsto' (1 : V.J N) 1 (by simp)).eventually
      (eventually_of_mem (basis_lev.mem _) (h.smooth u).choose_spec)
  exact (eventually_all.2 k).mono fun g e => by rw [h.rep_apply]; simp only [e, PiTensorProduct.map_one]

theorem isSm_rep : IsSmoothRep (V.rep M) := fun v => h.near_one.mono fun _ e => LinearMap.congr_fun e v

theorem exists_iff {φ} : (∃ f : V.ind M, f.1 = φ) ↔ (∀ b, (∀ u, V.loc u b ∈ iwahoriSubgroup₈ _ N) → V.rt M b φ = φ) ∧ (∀ᶠ x in 𝓝 1, ∀ g, φ (x * g) = φ g) ∧
    ∃ C, IsCompact C ∧ ∀ g, part V.set g ∉ C → φ g = 0 := by
  have key (b : GA K N) (k : V.J N) (e : part V.set b = k) (g) : (1 : R) • (V.rep M).ρ k (φ (g * b)) = V.rt M b⁻¹ φ g := by
    rw [h.rep_apply, ← e, one_smul]; simp [rightTranslate_apply₇, loc_part]
  constructor
  · rintro ⟨⟨f, i, s, C, c, z⟩, rfl⟩
    refine ⟨fun b m => funext fun g => ?_, s, _, (c.image (continuous_part V.set)).mul (V.isCompactOpenSubgroupAt_J (N := N)).compact,
      fun g n => z g fun b e m => n ⟨_, ⟨_, m, rfl⟩, _, b.2.1⁻¹.2, by simp [e.1]⟩⟩
    have m' : part V.set b⁻¹ ∈ V.J N := V.part_mem_J.2 (by simpa)
    simpa only [inv_inv] using (key b⁻¹ ⟨_, m'⟩ rfl g).symm.trans (i (b⁻¹, ⟨_, m'⟩, 1) ⟨rfl, rfl⟩ g)
  · rintro ⟨i, s, C, c, z⟩
    refine ⟨⟨φ, fun b e g => ?_, s, C, c, fun g n => z g (by simpa using n (g⁻¹ * part V.set g, 1, 1) (by simp [part_part]))⟩, rfl⟩
    rw [e.2]
    exact (key _ _ e.1 g).trans (congrFun (i _ (V.part_mem_J.1 (by simp [e.1]))) g)

theorem map_update_eq_rt_inc (x φ a) : PiTensorProduct.map (update (fun v => (1 : Module.End R (M v).M)) u ((M u).A x)) (φ (a * (V.inc u x)⁻¹)) = V.rt M (V.inc u x) φ a := by
  rw [rightTranslate_apply₇]; congr 2; funext v
  obtain rfl | n := eq_or_ne v u
  · simp
  · simp [n, V.loc_inc_ne n, h.A_one]

theorem isAct (hΔ : IsAct Δ fun g => (M u).A g) : IsAct Δ fun x => V.rt M (V.inc u x) := by
  refine ⟨hΔ.le, fun _ => map_add _, fun φ => funext fun a => ?_, fun x hx y hy φ => V.inc_mul u x y ▸ V.rightTranslate_mul₁₂ (fun v => ?_) φ⟩
  · rw [← map_one (V.loc u), inc_loc]; simp [rightTranslate_apply₇, h.A_one]
  · obtain rfl | n := eq_or_ne v u
    · simp only [loc_inc]; exact LinearMap.ext (hΔ.mul x hx y hy)
    · simp [V.loc_inc_ne n, h.A_one]

theorem rt_inc_mul_of_loc_eq_one {b} (e : V.loc u b = 1) (x φ) : V.rt M (V.inc u x * b) φ = V.rt M b (V.rt M (V.inc u x) φ) :=
  V.rightTranslate_mul₁₂ (fun v => by obtain rfl | n := eq_or_ne v u <;> simp [V.loc_inc_ne, h.A_one, *]) φ

theorem rightTranslate_comm₃ {b} (e : V.loc u b = 1) (x φ) : V.rt M b (V.rt M (V.inc u x) φ) = V.rt M (V.inc u x) (V.rt M b φ) := by
  rw [← h.rt_inc_mul_of_loc_eq_one e, V.inc_comm e]
  exact V.rightTranslate_mul₁₂ (fun v => by obtain rfl | n := eq_or_ne v u <;> simp [V.loc_inc_ne, h.A_one, *]) φ

theorem fixed (f : V.ind M) : ∀ x ∈ iwahoriSubgroup₈ _ N, V.rt M (V.inc u x) f.1 = f.1 := fun x m =>
  (h.exists_iff.1 ⟨f, rfl⟩).1 _ fun v => by obtain rfl | n := eq_or_ne v u <;> simp [V.loc_inc_ne, *]

theorem op_mem (hΔ : IsAct Δ fun g => (M u).A g) (ha : a ∈ IwahoriModuleEnd.ring Δ) (f : V.ind M) : ∃ g : V.ind M, g.1 = a.op (fun x => V.rt M (V.inc u x)) f.1 := by
  obtain ⟨i, s, C, c, z⟩ := h.exists_iff.1 ⟨f, rfl⟩
  refine h.exists_iff.2 ⟨fun b m => ?_, s.mono fun x e g => ?_, ?_⟩
  · have e : V.loc u (part {V.pl u}ᶜ b) = 1 := by simp [loc_part]
    rw [← part_mul_compl {V.pl u} b, ← inc_loc, h.rt_inc_mul_of_loc_eq_one e, (h.isAct hΔ).op_fixed (h.fixed f) ha _ (m u)]
    simp only [IwahoriModuleEnd.op, Finsupp.sum, map_sum, map_zsmul, h.rightTranslate_comm₃ e]
    rw [i _ fun v => by rw [loc_part]; split_ifs; exacts [m v, one_mem _]]
  · simp only [IwahoriModuleEnd.op, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, rightTranslate_apply₇, mul_assoc, e]
  · simp only [IwahoriModuleEnd.op, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, rightTranslate_apply₇]
    generalize a _ = d
    refine ⟨⋃ q ∈ d.support, (· * part V.set (V.inc u q.out⁻¹)) '' C, d.support.isCompact_biUnion fun _ _ => c.image (continuous_mul_const _),
      fun g n => Finset.sum_eq_zero fun q m => ?_⟩
    rw [z _ fun k => n (Set.mem_iUnion₂.2 ⟨q, m, _, k, by simp⟩), map_zero, zsmul_zero]

theorem hecke_eq_op_rightTranslate (hΔ : IsAct Δ fun g => (M u).A g) (ha : a ∈ IwahoriModuleEnd.ring Δ) (f) : ((V.hecke M u a).hom f).1 = a.op (fun x => V.rt M (V.inc u x)) f.1 := by
  simp only [hecke, h.map_update_eq_rt_inc]
  refine Classical.epsilon_spec (p := fun T : V.ind M ⟶ V.ind M => ∀ f, (T.hom f).1 = a.op (fun x => V.rt M (V.inc u x)) f.1) ?_ f
  obtain ⟨T, e⟩ : ∃ T : Module.End R _, ∀ φ, T φ = a.op (fun x => V.rt M (V.inc u x)) φ :=
    ⟨(a (.single ((1 : GL (Fin N) (V.𝒦 u)) : _ ⧸ iwahoriSubgroup₈ _ N) 1)).sum fun c n => n • V.rt M (V.inc u c.out⁻¹), fun _ => LinearMap.sum_apply ..⟩
  refine ⟨Rep.ofHom ⟨T.restrict fun φ m => ?_, fun g => LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)⟩, fun f => e f.1⟩
  · obtain ⟨g, k⟩ := h.op_mem hΔ ha ⟨φ, m⟩
    exact k.trans (e φ).symm ▸ g.2
  · change T (fun y => f.1 (g⁻¹ * y)) x = T f.1 (g⁻¹ * x)
    simp only [e, IwahoriModuleEnd.op, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, rightTranslate_apply₇, mul_assoc]

end Good
end ArtinAllFields.EF.An.Places
