import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Solenoid.SchwartzSoft
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Solenoid.DiagonalRetract
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Trace
import Gln.ArtinConjecture.AllFields.Chains.Fibration
import Gln.ArtinConjecture.AllFields.Chains.AcyclicCarriers
noncomputable section
open scoped Classical
open Function Set Filter Topology
namespace ArtinAllFields.Bd.Sol
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K (map_cob cob_congr cob_sub cob_map cob_zero cob_apply)
attribute [-simp] Subgroup.coe_subtype
variable {p g : ℕ} {R G G' I J L Q : Type} [CommRing R] [Group G] [Group G'] [TopologicalSpace L] [TopologicalSpace Q]

theorem exists_retract [NeZero (ringChar R)] {r : R} (u : IsUnit r) : ∃ φ : R →+ R, φ r = r ∧ ∀ x, ∃ m : ℕ, φ x = m * r := by
  let i : ZMod (ringChar R) →+ R := (AddMonoidHom.mulRight r).comp (ZMod.castHom dvd_rfl R).toAddMonoidHom
  obtain ⟨χ, e⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom i (u.mul_left_injective.comp (ZMod.castHom_injective R)) ZMod.toAddCircle
  have (x : R) : ∃ m : ℕ, ZMod.toAddCircle (m : ZMod (ringChar R)) = χ x :=
    ((AddCircle.nsmul_eq_zero_iff (u := χ x) (NeZero.pos (ringChar R))).1 (by rw [← map_nsmul]; simp)).imp fun m k => by simpa [ZMod.toAddCircle_natCast] using k.2
  choose m k using this
  have : (m r : ZMod (ringChar R)) = 1 := ZMod.toAddCircle_injective _ (by rw [k, ← e]; simp [i])
  exact ⟨i.comp (.mk' (m ·) fun x y => ZMod.toAddCircle_injective _ (by simp only [map_add, k])), (congrArg i this).trans (by simp [i]), fun x => ⟨m x, by simp [i]⟩⟩

variable (𝔉 : Fib G I) (q : G →* G') (mv : G' →* Equiv.Perm L) (aff : G →* Equiv.Perm Q)

structure Fam (τ : List I → L → Set Q → R) : Prop where
  dist : ∀ s m, IsDist .univ (τ s m)
  smooth : ∀ s U, IsTest .univ U → IsLocallyConstant (τ s · U)
  closed : ∀ s m U, IsTest .univ U → cob (τ · m U) s = 0
  eqv : ∀ γ (s : List I) m U, IsTest .univ U → τ (s.map (𝔉.act γ)) (mv (q γ) m) (aff γ '' U) = τ s m U

def fi (τ : List I → L → Set Q → R) (s : List I) (h : L × Q → R) (m : L) : R := integ (τ s m) fun w => h (m, w)

variable (p) in
structure Rad [Fact p.Prime] [AddCommGroup Q] (t : Fin g → q.ker) (V : Set Q) : Prop where
  surj : Surjective q
  cL : ∀ γ, Continuous (mv γ)
  cQ : ∀ γ, Continuous (aff γ)
  comm : ∀ γ δ : q.ker, γ * δ = δ * γ
  shift : ∀ γ : q.ker, (aff γ 0 + ·) = aff γ
  dense : IsDense p fun γ : q.ker => aff γ 0
  adic : ∃ e : Q →+ Fin g → ℚ_[p], IsAdic p e
  pos : g ≠ 0
  test : IsTest univ V
  per : ∀ j, aff (t j) '' V = V
  basis : TopologicalSpace.IsTopologicalBasis {U : Set L | IsClopen U}

variable (R) in
abbrev flat : Sys R G I (L × Q → R) := (sy R 𝔉 (tot q mv aff)).const (SchwartzSpan R _) ⊥

variable {𝔉 q mv aff} [T2Space L] [T2Space Q] {τ τ' : List I → L → Set Q → R} {h : L × Q → R} {𝔊 : Fib G' J} {π : I → J}

theorem slice (m : h ∈ SchwartzSpan R _) (y : L) : IsSch univ fun w => h (y, w) := isSch_section_of_mem_tests (Sc_prod.le m) y

namespace Fam
variable (F : Fam 𝔉 q mv aff τ)
include F

theorem lin (s) : LinOn (SchwartzSpan R _) (fi τ s) :=
  ⟨fun _ a _ b => funext fun y => integ_add (F.dist s y) (slice a y) (slice b y), fun r _ a => funext fun y => integ_smul (F.dist s y) (slice a y) r⟩

theorem box (s) (U : Set Q) (f : L → R) : fi τ s (fun z => if z.2 ∈ U then f z.1 else 0) = fun y => τ s y U * f y :=
  funext fun y => integ_ite (F.dist s y).empty U (f y)

theorem mem (s) (m : h ∈ SchwartzSpan R _) : fi τ s h ∈ SchwartzSpan R L := by
  rw [Sc_prod] at m
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨f, i, U, t, rfl⟩ := m; rw [F.box]; exact mem_Sc.2 ((mem_Sc.1 i).smul (F.smooth s U t))
  | zero => rw [(F.lin s).zero]; exact zero_mem _
  | add _ _ i j a b => rw [(F.lin s).add _ (Sc_prod.ge i) _ (Sc_prod.ge j)]; exact add_mem a b
  | smul r _ i a => rw [(F.lin s).smul r _ (Sc_prod.ge i)]; exact Submodule.smul_mem _ r a

theorem act (γ) (s : List I) (m : h ∈ SchwartzSpan R _) : fi τ (s.map (𝔉.act γ)) (rep R (tot q mv aff) γ h) = rep R mv (q γ) (fi τ s h) := by
  ext y
  obtain ⟨y, rfl⟩ := (mv (q γ)).surjective y
  change integ _ (fun w => h ((mv (q γ)).symm (mv (q γ) y), (aff γ).symm w)) = fi τ s h ((mv (q γ)).symm (mv (q γ) y))
  rw [← integ_image (aff γ).surjective]
  simp only [Equiv.symm_apply_apply]
  exact integ_congr (slice m y) fun U t _ => F.eqv γ s y U t

theorem coboundary_fibreIntegral_eq_zero (s) (m : h ∈ SchwartzSpan R _) : cob (fi τ · h) s = 0 := funext fun y =>
  (cob_apply _ _ _).trans ((integ_cob (fun t _ => F.dist t y) (slice m y)).symm.trans (integ_eq_zero (slice m y) fun U t _ => F.closed s y U t))

end Fam

theorem isCap (M : Cut.Mor 𝔉 𝔊 q π) {c : List I → (L × Q → R) → L → R} (k : ∀ s : List I, s.length = g + 1 → LinOn (SchwartzSpan R _) (c s) ∧
    ∀ h ∈ SchwartzSpan R _, c s h ∈ SchwartzSpan R L ∧ ∀ γ, c (s.map (𝔉.act γ)) (rep R (tot q mv aff) γ h) = rep R mv (q γ) (c s h)) :
    (sy R 𝔉 (tot q mv aff)).IsCap (sy R 𝔊 mv) q π g c := by
  have ne {s t : List I} (u : t ⊆ s) (l : t.length = g + 1) : s ≠ [] := by rintro rfl; simp [List.subset_nil.1 u] at l
  have nz {t : List I} {a} (l : t.length = g + 1) (n : c t a ≠ 0) : a ≠ 0 := fun e => n (e ▸ (k t l).1.zero)
  exact ⟨M.act, fun t l => ⟨fun a i b j => (k t l).1.add a (Fn.mem_sub.1 i).1 b (Fn.mem_sub.1 j).1, fun r a i => (k t l).1.smul r a (Fn.mem_sub.1 i).1⟩,
    fun γ t l a i => ((k t l).2 a (Fn.mem_sub.1 i).1).2 γ,
    fun s t u l a i => Fn.mem_sub.2 ⟨((k t l).2 a (Fn.mem_sub.1 i).1).1, fun n => M.ok s (ne u l) ((Fn.mem_sub.1 i).2 (nz l n))⟩,
    fun s t u l a i j => Fn.mem_null.2 fun n => M.bd s (ne u l) ((Fn.mem_sub.1 i).2 (nz l n)) (Fn.mem_null.1 j (nz l n))⟩

theorem Fam.isCocycle (F : Fam 𝔉 q mv aff τ) (M : Cut.Mor 𝔉 𝔊 q π) (g : ℕ) : (sy R 𝔉 (tot q mv aff)).IsCocycle (sy R 𝔊 mv) q π g (fi τ) :=
  ⟨isCap M fun s _ => ⟨F.lin s, fun _ m => ⟨F.mem s m, (F.act · s m)⟩⟩, fun _ t _ _ _ m => by rw [F.coboundary_fibreIntegral_eq_zero t (Fn.mem_sub.1 m).1]; exact zero_mem _⟩

namespace Rad
variable [hp : Fact p.Prime] [AddCommGroup Q] {t : Fin g → q.ker} {V : Set Q} (A : Rad p q mv aff t V) (v : 𝔉.Valid) (nil : IsNilpotent (p : R))
  {i : I} {r : R} (hr : IsUnit r)
include A v

theorem valid : (sy R 𝔉 (tot q mv aff)).Valid := Fn.valid_sys v (rep_mem fun γ => (A.cL _).prodMap (A.cQ γ))

theorem valid_flat : (flat R 𝔉 q mv aff).Valid :=
  { A.valid (R := R) v with
    sub_anti := fun _ _ _ _ => le_rfl
    null_anti := fun _ _ _ _ => le_rfl
    sub_act := fun γ _ => rep_mem (mv := tot q mv aff) (fun γ => (A.cL _).prodMap (A.cQ γ)) γ
    null_act := by rintro γ s a (rfl : a = 0); rfl }

include nil

theorem affSys : IsAffSys p ((flat R 𝔉 q mv aff).res q.ker.subtype) (SchwartzSpan R L) univ id fun γ _ => aff γ 0 where
  nil := nil
  valid := (A.valid_flat v).res _ Subtype.val_injective
  ρ γ h z := congrArg h ((tot q mv aff γ).symm_apply_eq.2 (Prod.ext (show z.1 = mv (q γ) z.1 by rw [γ.2, map_one]; rfl)
    ((add_sub_cancel _ _).symm.trans (congrFun (A.shift γ) _))))
  sub _ := Sc_prod
  null _ := by ext; simp [funext_iff]
  basis := A.basis
  cut _ m _ c := cut_mem m c
  compact _ m := ⟨_, (mem_Sc.1 m).compact, subset_tsupport _⟩
  cont _ := continuous_const
  dense _ := A.dense

variable (F : Fam 𝔉 q mv aff τ) (per : ∀ m, torus (fun γ : q.ker => 𝔉.act γ) i t (τ · m V) = r)
include hr F per

theorem isTrace {N : Submodule R (L → R)} (e : N = ⊥) :
    ((flat R 𝔉 q mv aff).res q.ker.subtype).IsTrace g (fun t a => if t.length = g + 1 then N.mkQ (fi τ t a) else 0) ((SchwartzSpan R L).map N.mkQ) := by
  obtain rfl : N = vanish R R univ := by ext; simp [e, funext_iff]
  have : IsMulCommutative q.ker := ⟨⟨A.comm⟩⟩
  obtain ⟨e, ad⟩ := A.adic
  have := (A.affSys v nil).isTrace ad (fun y s U => if s.length = g + 1 then τ s y U else 0)
    (fun y => ⟨⟨by ext; simp, fun s _ => ?_, fun s U _ _ n => ?_, ?_⟩, fun s l => funext fun _ => if_neg l, fun s U _ u => ?_⟩)
    (fun s U u => (F.smooth s U u).comp (if s.length = g + 1 then · else 0))
    fun y => ⟨i, t, V, A.test, fun j => by rw [A.shift, A.per], (congrArg IsUnit ((Kron.kuhn_congr fun _ l _ => if_pos l).trans (per y))).mpr hr⟩
  · convert this using 1
    ext s a; split_ifs
    · rfl
    · simp only [integ, zero_smul, finsum_zero]; rfl
  · split_ifs; exacts [F.dist s y, by simp [IsDist]]
  · rw [disjoint_univ.1 n, (F.dist s y).empty, ite_self]
  · rintro _ ⟨γ, rfl⟩ s U - u
    rw [← F.eqv γ s y U u, show q γ = 1 from γ.2, map_one, List.length_map]
    dsimp only; rw [A.shift, one_mul]; rfl
  · by_cases l : s.length = g + 2
    · exact (cob_congr fun _ _ _ => if_pos (by omega)).trans (F.closed s y U u)
    · exact (cob_congr fun _ _ _ => if_neg (by omega)).trans cob_zero

theorem kills {c : List I → (L × Q → R) → L → R} (co : ((flat R 𝔉 q mv aff).res q.ker.subtype).IsCo c) (cl : ∀ s, ∀ a ∈ SchwartzSpan R _, cob (c · a) s = 0)
    (z : ∀ f : L → R, torus (fun γ : q.ker => 𝔉.act γ) i t (c · fun z => if z.2 ∈ V then f z.1 else 0) = 0) (x) (dx : d x = 0) :
    ((flat R 𝔉 q mv aff).res q.ker.subtype).desc c x = 0 := by
  have T := A.isTrace v nil hr F per rfl
  have w := (A.affSys v nil).valid
  obtain ⟨f, m, e⟩ := Sys.Ch.ind (P := fun x => Sys.desc _ _ x ∈ (SchwartzSpan R L).map (Submodule.mkQ ⊥))
    (fun s a m => mem_of_eq_of_mem (T.desc_of m) (T.mem s a m)) (fun _ _ a b => by rw [map_add]; exact add_mem a b) x
  obtain ⟨u, inv⟩ := hr.exists_right_inv
  let a (z : L × Q) := if z.2 ∈ V then (u • f) z.1 else 0
  have m : a ∈ SchwartzSpan R _ := Sc_prod.ge (Submodule.subset_span ⟨_, Submodule.smul_mem _ u m, V, A.test, rfl⟩)
  obtain ⟨y, k⟩ := T.inj (x - torus (fun γ : q.ker => 𝔉.act γ) i t (Sys.of _ · a)) (by
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero A.pos
    rw [map_sub, dx, torus, Kron.map_kuhn, funext fun s => w.d_of (s := s) m, Kron.kuhn_cob, sub_eq_self]
    refine Finset.sum_eq_zero fun j _ => smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
    have fix : ((flat R 𝔉 q mv aff).res q.ker.subtype).ρ (t j) a = a := funext fun z => by
      have := Set.ext_iff.1 (A.per j) z.2
      rw [← A.shift, image_add_left, mem_preimage, neg_add_eq_sub] at this
      rw [(A.affSys v nil).ρ]; exact if_congr this rfl rfl
    have (S : Finset (Fin g)) : ((insert j (S.image j.succAbove)).toList.map t).prod = t j * ((S.image j.succAbove).toList.map t).prod :=
      (((Finset.toList_insert (by simp)).map t).prod_eq' (List.pairwise_of_forall A.comm)).trans List.prod_cons
    simp only [this, Subgroup.coe_mul, v.act_mul]
    rw [← Kron.kuhn_map (f := 𝔉.act (t j))]
    refine congrArg (kuhn · _) (funext fun s => ?_)
    have := ((flat R 𝔉 q mv aff).res q.ker.subtype).isCo_of.inv (t j) s a m
    rw [fix] at this; exact this m) (by
    rw [map_sub, ← e, sub_eq_zero, torus, Kron.map_kuhn, Kron.kuhn_congr fun s l _ => (T.desc_of (s := s) m).trans (if_pos l), ← Kron.map_kuhn]
    refine congrArg _ (funext fun y => ?_)
    simp only [a, Kron.kuhn_apply, F.box, Kron.kuhn_mul_const]
    rw [show kuhn _ _ = r from per y]; simp [← mul_assoc, inv])
  rw [← eq_sub_iff_add_eq.1 k, map_add, torus, Kron.map_kuhn, funext fun s => co.desc_of (s := s) m, show kuhn _ _ = _ from z (u • f), add_zero]
  clear k
  induction y using Sys.Ch.ind with
  | of s a m => exact (co.desc_d w m).trans (cl s a m)
  | add _ _ a b => rw [map_add, map_add, a, b, add_zero]

theorem htpy [SecondCountableTopology L] (w : 𝔊.Valid) (M : Cut.Mor 𝔉 𝔊 q π) (F' : Fam 𝔉 q mv aff τ')
    (per' : ∀ m, torus (fun γ : q.ker => 𝔉.act γ) i t (τ' · m V) = r) :
    Htpy R (-g) ((sy R 𝔉 (tot q mv aff)).cap (sy R 𝔊 mv) π g (fi τ)) ((sy R 𝔉 (tot q mv aff)).cap (sy R 𝔊 mv) π g (fi τ')) := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero A.pos
  have : IsMulCommutative q.ker := ⟨⟨A.comm⟩⟩
  obtain ⟨e, ad⟩ := A.adic
  have := ad.countable
  let c (s : List I) (a : L × Q → R) := fi τ s a - fi τ' s a
  have lin (s : List I) : LinOn (SchwartzSpan R _) (c s) :=
    ⟨fun a i b j => ((F.lin s).lm - (F'.lin s).lm).map_add ⟨a, i⟩ ⟨b, j⟩, fun r a i => ((F.lin s).lm - (F'.lin s).lm).map_smul r ⟨a, i⟩⟩
  have act (γ : G) (s : List I) (a) (m : a ∈ SchwartzSpan R _) : c (s.map (𝔉.act γ)) (rep R (tot q mv aff) γ a) = rep R mv (q γ) (c s a) := by
    simp only [c, F.act γ s m, F'.act γ s m, map_sub]
  have cl (s : List I) (a) (m : a ∈ SchwartzSpan R _) : cob (c · a) s = 0 := by rw [cob_sub, F.coboundary_fibreIntegral_eq_zero s m, F'.coboundary_fibreIntegral_eq_zero s m, sub_zero]
  obtain ⟨b, hb, k⟩ := Sys.IsCocycle.rigid (Φ := flat R 𝔉 q mv aff) (σ := (rep R mv).comp q) (S := SchwartzSpan R L) (g := g) (c := c) (fun γ => rep_mem A.cL _)
    ⟨⟨fun _ _ => rfl, fun s _ => lin s, fun γ s _ => act γ s, fun _ s _ _ _ m => sub_mem (F.mem s m) (F'.mem s m),
      fun _ s _ _ a _ (e : a = 0) => e ▸ (lin s).zero⟩, fun _ s _ _ => cl s⟩ (A.valid_flat v)
    (fun _ _ => have := projective (R := R) (Y := L × Q); .of_equiv (Submodule.quotEquivOfEqBot _ (SchwartzSpan R (L × Q)).ker_subtype).symm) q.ker
    (fun γ (m : q γ = 1) _ _ => by simp [m]) (fun n _ => (A.affSys v nil).exactAt ad (by omega)) (by
      refine A.kills v nil hr F per ⟨by simp, fun s => ?_, fun s a _ (e : a = 0) => by rw [e, (lin s).zero, ite_self], fun γ s a m _ => ?_⟩
        (fun s a m => ?_) fun f => ?_
      · split_ifs; exacts [lin s, ⟨by simp, by simp⟩]
      · exact if_congr (by rw [List.length_map]) ((act γ s a m).trans (by rw [γ.2, map_one]; rfl)) rfl
      · by_cases l : s.length = g + 3
        · exact (cob_congr fun _ _ _ => if_pos (by omega)).trans (cl s a m)
        · exact (cob_congr fun _ _ _ => if_neg (by omega)).trans cob_zero
      · refine (Kron.kuhn_congr fun s l _ => if_pos l).trans (funext fun y => ?_)
        simp only [torus] at per per'
        simp only [c, Kron.kuhn_sub, Pi.sub_apply, Kron.kuhn_apply, F.box, F'.box, Kron.kuhn_mul_const, per, per', sub_self]; rfl)
  exact (isCap M fun s l => ⟨hb.lin s l, fun a m => ⟨hb.sub s s (by simp) l a m, (hb.eqv · s l a m)⟩⟩).htpy (F.isCocycle M _).1 (F'.isCocycle M _).1 (A.valid v)
    (Fn.valid_sys w (rep_mem A.cL)) fun _ s _ l a m => by rw [← k s l a (Fn.mem_sub.1 m).1, sub_self]; exact zero_mem _

theorem inj (w : 𝔊.Valid) (M : Retr 𝔉 𝔊 q π) {x y} (dx : d x = 0) (e : d y = (sy R 𝔉 (tot q mv aff)).cap (sy R 𝔊 mv) π g (fi τ) x) : ∃ z, d z = x := by
  obtain ⟨M, σ, Mσ, near⟩ := M
  have sw (γ : G) (s : List (I × J)) : (s.map ((pb 𝔉 𝔊 q).act γ)).map Prod.snd = (s.map Prod.snd).map (𝔊.act (q γ)) := by simp only [List.map_map]; rfl
  have v₁ : (pb 𝔉 𝔊 q).Valid := ⟨by simp [pb, v.act_one, w.act_one], by simp [pb, v.act_mul, w.act_mul], fun γ i e => v.free γ _ (congrArg Prod.fst e),
    fun _ _ u => w.admissibleAnti₂ (List.map_subset _ u), fun _ _ u => w.bd_anti (List.map_subset _ u),
    fun γ s o => (congrArg 𝔊.ok (sw γ s)).mpr (w.admissibleAct _ _ o), fun γ s o => (congrArg 𝔊.bd (sw γ s)).mpr (w.bd_act _ _ o)⟩
  have F₁ : Fam (pb 𝔉 𝔊 q) q mv aff fun s => τ (s.map Prod.fst) := ⟨fun _ => F.dist _, fun _ => F.smooth _,
    fun s m U u => (cob_map _ (τ · m U) s).symm.trans (F.closed _ m U u), fun γ s m U u => by rw [← F.eqv γ (s.map Prod.fst) m U u]; simp only [List.map_map]; rfl⟩
  have C := F₁.isCocycle (𝔊 := 𝔊) (π := Prod.snd) ⟨fun _ _ => rfl, fun _ _ => id, fun _ _ _ => id⟩ g
  have W : (sy R 𝔊 mv).Valid := Fn.valid_sys w (rep_mem A.cL)
  have qis := C.qis (A.valid v₁) W A.surj (fun j => ⟨(i, j), rfl⟩) (fun s t e => by simp [pb, e]) fun s _ => by
    by_cases o : 𝔊.ok (s.map Prod.snd) ∧ ¬ 𝔊.bd (s.map Prod.snd)
    · rw [show (sy R (pb 𝔉 𝔊 q) (tot q mv aff)).sub s = _ from if_pos o.1, show (sy R (pb 𝔉 𝔊 q) (tot q mv aff)).null s = _ from if_neg o.2,
        show (sy R 𝔊 mv).sub _ = _ from if_pos o.1]
      exact A.isTrace (i := (i, π i)) v₁ nil hr F₁ (fun m => (Kron.kuhn_map (f := Prod.fst) (c := (τ · m V)) ..).trans (per m)) (if_neg o.2)
    rw [not_and_not_right] at o
    have z (u : List (I × J)) (a) (m : a ∈ (sy R (pb 𝔉 𝔊 q) (tot q mv aff)).sub s) :
        (if u.length = g + 1 then ((sy R 𝔊 mv).null (s.map Prod.snd)).mkQ (fi (fun s => τ (s.map Prod.fst)) u a) else 0) = 0 :=
      ite_eq_right_iff.2 fun _ => (Submodule.Quotient.mk_eq_zero _).2 (Fn.mem_null.2 fun n => o ((Fn.mem_sub.1 m).2 fun e => n (e ▸ (F₁.lin u).zero)))
    refine ⟨⟨fun _ => if_neg (by simp), fun u => ⟨fun a i b j => by rw [z u a i, z u b j, z u _ (add_mem i j), add_zero],
      fun r a i => by rw [z u a i, z u _ (Submodule.smul_mem _ r i), smul_zero]⟩, fun u a m _ => z u a m, fun _ u a i j => (z _ _ j).trans (z u a i).symm⟩,
      fun u _ => z u, fun u a m => by rw [z u a m]; exact zero_mem _, fun _ a m => (cob_congr fun u _ _ => z u a m).trans cob_zero, ?_, ?_⟩
    · rintro x - -
      refine ⟨0, (map_zero _).trans (.symm ?_)⟩
      induction x using Sys.Ch.ind with
      | of u a m => exact Sys.of_null ((Fn.mem_null (ρ := rep R (tot q mv aff)) (S := SchwartzSpan R _) (𝔉 := pb 𝔉 𝔊 q) (s := s)).2
          fun n => o (((Fn.mem_sub (ρ := rep R (tot q mv aff)) (𝔉 := pb 𝔉 𝔊 q) (s := s)).1 m).2 n))
      | add _ _ a b => rw [a, b, add_zero]
    · rintro _ ⟨a, m, rfl⟩
      exact ⟨0, map_zero _, (map_zero _).trans ((Submodule.Quotient.mk_eq_zero _).2 (Fn.mem_null.2 fun n => o ((Fn.mem_sub.1 m).2 n))).symm⟩
  have mp {I J : Type} {𝔉 : Fib G I} {𝔊 : Fib G J} {π} (M : Cut.Mor 𝔉 𝔊 id π) : (sy R 𝔉 (tot q mv aff)).IsMap (sy R 𝔊 (tot q mv aff)) id π id :=
    ⟨M.act, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl, fun s n a m => Fn.mem_sub.2 ((Fn.mem_sub.1 m).imp_right (M.ok s n ∘ ·)),
      fun s n a m k => Fn.mem_null.2 fun z => M.bd s n ((Fn.mem_sub.1 m).2 z) (Fn.mem_null.1 k z)⟩
  have up := mp (𝔉 := 𝔉) (𝔊 := pb 𝔉 𝔊 q) (π := fun i => (i, π i))
    ⟨fun γ i => Prod.ext rfl (M.act γ i), by simpa [pb, comp_def] using M.ok, by simpa [pb, comp_def] using M.bd⟩
  obtain ⟨z, k⟩ := qis.inj (Sys.map _ _ (fun i => (i, π i)) id x) y (by rw [(up.isHom (A.valid v) (A.valid v₁)).comm, dx, map_zero]) (e.trans (by
    rw [← LinearMap.comp_apply]
    refine LinearMap.congr_fun (Sys.hom_ext fun s n a m => ?_) x
    rw [LinearMap.comp_apply, up.map_of m, (F.isCocycle M g).cap_of (A.valid v) W m, C.cap_of (A.valid v₁) W (up.sub s n a m)]
    unfold fi; simp [comp_def]))
  obtain ⟨u, l⟩ := (up.htpy_retract (mp Mσ) (A.valid v) (fun _ => rfl) fun s _ a m => ⟨rfl, Fn.mem_sub.2 ((Fn.mem_sub.1 m).imp_right fun o n => (near s (o n)).1),
    fun k => Fn.mem_null.2 fun n => (near s ((Fn.mem_sub.1 m).2 n)).2 (Fn.mem_null.1 k n)⟩).cycle dx
  exact ⟨Sys.map _ _ σ id z - u, by rw [map_sub, ((mp Mσ).isHom (A.valid v₁) (A.valid v)).comm, k]; exact sub_eq_of_eq_add l⟩

omit v F per in
theorem main [Algebra ℤ_[p] R] [SecondCountableTopology L] [Nonempty L] {𝒜 𝒜' : Type} {α : G →* Equiv.Perm 𝒜} {α' : G' →* Equiv.Perm 𝒜'} {D good good' f f' ℓ'}
    (M : Retr 𝔉 𝔊 q π) (hf : 𝔉.IsFund (D + g) α good f) (hf' : 𝔊.IsFund D α' good' f') (lab' : IsProperLabelling mv α' good' ℓ')
    (hom : ∀ m m' : L, ∃ e : L ≃ₜ L, e m = m' ∧ ∀ γ y, e (mv γ y) = mv γ (e y)) (i : I) :
    ∃ u : ℤ_[p]ˣ, ∀ τ ℓ, Fam 𝔉 q mv aff τ → (∀ m, torus (fun γ : q.ker => 𝔉.act γ) i t (τ · m V) = r) → IsProperLabelling (tot q mv aff) α good ℓ →
      ∃ y, 𝔉.cls f ℓ (cup g (fun s => (sy R 𝔊 mv).of (s.map π)) (fi τ)) (fun _ => (1 : R)) = (u.val • r) • 𝔊.cls f' ℓ' (sy R 𝔊 mv).of (fun _ => 1) + d y := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact ⟨1, fun _ _ _ _ _ => ⟨0, (Module.subsingleton R _).elim _ _⟩⟩
  by_cases ex : ∃ τ ℓ, Fam 𝔉 q mv aff τ ∧ (∀ m, torus (fun γ : q.ker => 𝔉.act γ) i t (τ · m V) = r) ∧ IsProperLabelling (tot q mv aff) α good ℓ; swap
  · exact ⟨1, fun τ ℓ a b c => (ex ⟨τ, ℓ, a, b, c⟩).elim⟩
  obtain ⟨τ, ℓ, F, per, lab⟩ := ex
  have v := hf.valid
  have W : (sy R 𝔊 mv).Valid := Fn.valid_sys hf'.valid (rep_mem A.cL)
  obtain ⟨deg, cl⟩ := hf.d_cls lab.soft (lab.const (1 : R))
  have H := (F.isCocycle M.mor g).isHom (A.valid v) W
  let x := (sy R 𝔉 (tot q mv aff)).cap (sy R 𝔊 mv) π g (fi τ) (𝔉.cls f ℓ (sy R 𝔉 (tot q mv aff)).of fun _ => 1)
  obtain ⟨U, ⟨sU, eU⟩, -⟩ := hf'.top lab'.soft (x := x) (by simpa using H.deg deg) (by rw [H.comm, cl, map_zero])
  have key {τ' ℓ₁} (F' : Fam 𝔉 q mv aff τ') (per' : ∀ m, torus (fun γ : q.ker => 𝔉.act γ) i t (τ' · m V) = r) (l : IsProperLabelling (tot q mv aff) α good ℓ₁) :
      hm (𝔉.cls f ℓ₁ (cup g (fun s => (sy R 𝔊 mv).of (s.map π)) (fi τ')) fun _ => (1 : R)) = hm x := by
    rw [← hf.desc_cls l.soft (l.const 1) ((F'.isCocycle M.mor g).isCo (A.valid v) W (Sys.isCo_of _))]
    refine (hm_eq.2 ((A.htpy v nil hr F' per' hf'.valid M.mor F per).cycle (hf.d_cls l.soft (l.const (1 : R))).2)).trans ?_
    obtain ⟨y, e⟩ := (hf.cls_congr lab.soft l.soft (lab.const (1 : R))).2
    rw [hm_eq, e, map_add, ← H.comm]; exact ⟨_, rfl⟩
  have : NeZero (ringChar R) := nil.elim fun k e => ⟨ne_zero_of_dvd_ne_zero (pow_ne_zero k hp.1.ne_zero) (ringChar.dvd (by simpa))⟩
  obtain ⟨φ, fix, int⟩ := exists_retract hr
  obtain ⟨y₀⟩ := ‹Nonempty L›
  obtain ⟨k, hk⟩ := int (U y₀)
  obtain rfl : U = fun _ => k * r := funext fun y => by
    obtain ⟨e, rfl, c⟩ := hom y y₀
    obtain ⟨T, a, b⟩ := lab'.transport hf' sU φ e c
    refine (b x (hm_eq.2 eU) (Eq.trans (congrArg _ ?_) (key (τ' := fun s m U => φ (τ s (e m) U))
      ⟨fun s m U U' a b c => by simp only [F.dist s _ U U' a b c, map_add], fun s U u => ((F.smooth s U u).comp_continuous e.continuous).comp φ,
        fun s m U u => by rw [← map_cob, F.closed s _ U u, map_zero], fun γ s m U u => by rw [c, F.eqv γ s _ U u]⟩
      (fun m => (Kron.map_kuhn _ _ φ).symm.trans ((congrArg φ (per (e m))).trans fix))
      (lab.comp (e.prodCongr (.refl Q)) fun γ z => Prod.ext (c _ _) rfl))) y).symm.trans hk
    have m := (Fn.isCh_topCycle_and_del_eq_zero lab.soft hf.toIsFam (lab.const (1 : R))).1.mixed
    refine (m.map_chainOfFun v (T.comp (Sys.cap _ _ π g (fi τ)).toAddMonoidHom)).trans (congrArg 𝔉.sum (funext fun s => ?_))
    refine (congrArg T ((F.isCocycle M.mor g).cap_of (A.valid v) W (m.sub s))).trans ((a _ _ (F.mem _ (m.mem s))).trans (congrArg (Sys.of _ _) (funext fun y => ?_)))
    have S := slice (m.mem s) (e y)
    refine ((congrArg φ (S.integ_eq (F.dist _ _).empty)).trans ?_).trans (S.integ_eq (by simp only [(F.dist _ _).empty, map_zero])).symm
    refine (map_sum φ _ _).trans (Finset.sum_congr rfl fun w m => ?_)
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, n • 1 = w := (S.finite.mem_toFinset.1 m).elim fun _ e => ⟨_, e⟩
    simp only [smul_eq_mul, mul_smul_one, map_zsmul]
  have reg (a : R) (z : a * (k * r) = 0) : a = 0 := by
    obtain ⟨y, e⟩ := eU
    obtain ⟨w, e⟩ := A.inj v nil hr F per hf'.valid M (x := a • 𝔉.cls f ℓ (sy R 𝔉 (tot q mv aff)).of fun _ => 1) (y := a • y) (by rw [Sys.d_smul, cl, smul_zero]) (by
      rw [Sys.d_smul, map_smul]; change _ = a • x
      rw [e, smul_add, ← lab'.smul_cls hf'.toIsFam, smul_smul, z, zero_smul, zero_add])
    exact congrFun (lab.cls_inj hf (lab.const a) (lab.const 0) (hm_eq.2 ⟨w, by
      rw [e, ← lab.smul_cls hf.toIsFam (0 : R), zero_smul, zero_add, lab.smul_cls hf.toIsFam]⟩)) (y₀, 0)
  have unit : IsUnit (k : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 (hp.1.coprime_iff_not_dvd.2 fun ⟨j, e⟩ => by
    obtain ⟨n, z⟩ := nil
    have : (p : R) ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_right.2 fun a z => reg a (by simp [e, ← mul_assoc, z])
    exact nonZeroDivisors.ne_zero (pow_mem this n) z))
  refine ⟨unit.unit, fun τ' ℓ₁ a b c => hm_eq.1 ?_⟩
  rw [key a b c, lab'.smul_cls hf'.toIsFam, unit.unit_spec, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; exact hm_eq.2 eU

end ArtinAllFields.Bd.Sol.Rad
